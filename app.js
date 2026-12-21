/* ==========================================================================
   생활 돈·복지 계산기 — 2026년 기준
   - 외부 요청 없이 브라우저에서만 계산합니다.
   - 모든 계산 기준 상수는 아래 "2026년 기준 상수" 블록에 모아 두었습니다.
   ========================================================================== */
(function () {
  'use strict';

  /* ======================================================================
     2026년 기준 상수
     ====================================================================== */

  /* 2026년 최저임금: 시간급 10,320원 / 월 환산 2,156,880원(209시간) — 고용노동부 고시 제2025-47호 */
  var MIN_WAGE_2026 = 10320;
  var MIN_WAGE_MONTHLY_2026 = 2156880;

  /* 구직급여(실업급여) 2026.1.1. 이후 이직자 기준
     - 기초일액 상한 113,500원 × 60% = 1일 상한 68,100원 (고용보험법 시행령 제68조)
     - 1일 하한 66,048원 = 최저임금 10,320원 × 8시간 × 80% (고용보험법 제45조·제46조) */
  var UI_DAILY_CAP_2026 = 68100;
  var UI_BASE_DAILY_CAP_2026 = 113500;
  var UI_DAILY_FLOOR_8H_2026 = 66048;
  /* 고용보험법 제50조 및 별표 1 — 소정급여일수 [1년 미만, 1~3년, 3~5년, 5~10년, 10년 이상] */
  var UI_DAYS_UNDER50 = [120, 150, 180, 210, 240];
  var UI_DAYS_OVER50 = [120, 180, 210, 240, 270];

  /* 2026년 4대보험 근로자 부담 요율
     - 국민연금 4.75% (총 9.5%, 2026.7.1.~2027.6.30. 기준소득월액 410,000~6,590,000원)
     - 건강보험 3.595% (총 7.19%)
     - 장기요양보험: 근로자 몫 건강보험료 × 0.9448 / 7.19 (약 13.14%)
     - 고용보험(실업급여) 0.9% (총 1.8%) */
  var RATE = {
    pension: 0.0475,
    health: 0.03595,
    ltcRatio: 0.9448 / 7.19,
    employment: 0.009,
    incomeTax: 0.03,
    localIncomeTax: 0.10
  };
  var PENSION_BASE_MIN = 410000;
  var PENSION_BASE_MAX = 6590000;

  /* 주휴수당: 주 15시간 이상, 주휴시간 = (주 소정근로시간 ÷ 40) × 8 (최대 8시간) */
  var WEEKLY_HOLIDAY_MIN_HOURS = 15;
  var WEEKLY_HOLIDAY_MAX_HOURS = 8;

  /* 월 평균 주 수 = 365 ÷ 7 ÷ 12 ≒ 4.3452주 */
  var WEEKS_PER_MONTH = 365 / 7 / 12;

  /* 청약 가점제 (주택공급에 관한 규칙 별표 1) */
  var HOUSING_MAX = 84;

  /* ======================================================================
     공통 유틸
     ====================================================================== */

  function floor10(x) { return Math.floor((x + 1e-7) / 10) * 10; }
  function round0(x) { return Math.round(x); }
  function clamp(x, lo, hi) { return Math.min(hi, Math.max(lo, x)); }
  function isNum(v) { return typeof v === 'number' && isFinite(v); }

  var nf = new Intl.NumberFormat('ko-KR');
  function won(n) { return nf.format(Math.round(n)) + '원'; }
  function num(n) { return nf.format(Math.round(n)); }

  /* ======================================================================
     계산 로직 (순수 함수)
     ====================================================================== */

  var _taxCache = null;
  function taxTable() {
    if (_taxCache) return _taxCache;
    var T = window.TAX_TABLE_2026;
    if (!T) throw new Error('간이세액표 데이터(tax-data.js)를 불러오지 못했습니다.');
    _taxCache = {
      starts: T.starts.split(',').map(Number),
      ends: T.ends.split(',').map(Number),
      vals: T.vals.split(',').map(Number),
      cols: T.cols,
      base10m: T.base10m,
      childCredit: T.childCredit
    };
    return _taxCache;
  }

  /* 8세 이상 20세 이하 자녀 세액공제 (2026.2.27. 개정, 월 원) */
  function childCreditFor(children) {
    var c = taxTable().childCredit;
    var n = Math.max(0, Math.floor(children || 0));
    if (n <= 0) return 0;
    if (n === 1) return c.one;
    if (n === 2) return c.two;
    return c.two + (n - 2) * c.extraFromThird;
  }

  /* 2026년 근로소득 간이세액표 조회 (월급여액은 비과세·학자금 제외, 단위 원) */
  function lookupTaxTable(monthlyTaxableWon, family) {
    var tb = taxTable();
    var fam = clamp(Math.floor(family || 1), 1, 11);
    var col = fam - 1;
    var cheon = Math.floor(monthlyTaxableWon / 1000); // 천원 미만 절사
    if (cheon < 770) return 0;
    if (cheon < 10000) {
      var lo = 0, hi = tb.starts.length - 1;
      while (lo <= hi) {
        var mid = (lo + hi) >> 1;
        if (cheon < tb.starts[mid]) hi = mid - 1;
        else if (cheon >= tb.ends[mid]) lo = mid + 1;
        else return tb.vals[mid * tb.cols + col];
      }
      return 0;
    }
    /* 월급여액 10,000천원 초과 구간 산정식 (소득세법 시행령 별표 2 제6호) */
    var base = tb.base10m[col];
    var x = monthlyTaxableWon;
    if (x <= 10000000) return base;
    var M = 1000000;
    var extra;
    if (x <= 14000000) extra = (x - 10 * M) * 0.98 * 0.35 + 25000;
    else if (x <= 28000000) extra = 1397000 + (x - 14 * M) * 0.98 * 0.38;
    else if (x <= 30000000) extra = 6610600 + (x - 28 * M) * 0.98 * 0.40;
    else if (x <= 45000000) extra = 7394600 + (x - 30 * M) * 0.40;
    else if (x <= 87000000) extra = 13394600 + (x - 45 * M) * 0.42;
    else extra = 31034600 + (x - 87 * M) * 0.45;
    return base + extra;
  }

  /* 월 근로소득세 (원천징수 100% 기준, 원 단위 10원 미만 절사) */
  function calcIncomeTax(monthlyTaxableWon, family, children) {
    var raw = lookupTaxTable(monthlyTaxableWon, family) - childCreditFor(children);
    if (raw <= 0) return 0;
    return floor10(raw);
  }

  /* 2026년 4대보험 근로자 부담분 */
  function calcEmployeeInsurance(monthlyTaxableWon) {
    var w = Math.max(0, monthlyTaxableWon);
    var pensionBase = clamp(Math.floor(w / 1000) * 1000, PENSION_BASE_MIN, PENSION_BASE_MAX);
    var pension = floor10(pensionBase * RATE.pension);
    var health = floor10(w * RATE.health);
    var ltc = floor10(health * RATE.ltcRatio);
    var employment = floor10(w * RATE.employment);
    return {
      pensionBase: pensionBase,
      pension: pension,
      health: health,
      ltc: ltc,
      employment: employment,
      total: pension + health + ltc + employment
    };
  }

  /* ---------- 1. 실업급여(구직급여) 계산기 ---------- */
  function calcUnemployment(input) {
    var age = input.age;
    var disabled = !!input.disabled;
    var monthlyWage = input.monthlyWage;
    var tenureIdx = clamp(Math.floor(input.tenureIdx || 0), 0, 4);

    var senior = age >= 50 || disabled;
    var days = (senior ? UI_DAYS_OVER50 : UI_DAYS_UNDER50)[tenureIdx];

    /* 퇴직 전 3개월 월급 × 3개월 ÷ 91일 = 평균임금 일액(기초일액) */
    var dailyAvg = monthlyWage * 3 / 91;
    var baseDaily = Math.min(dailyAvg, UI_BASE_DAILY_CAP_2026);
    var rawDaily = baseDaily * 0.6;

    var daily = rawDaily;
    var bound = 'calc'; // calc | cap | floor
    if (daily >= UI_DAILY_CAP_2026) { daily = UI_DAILY_CAP_2026; bound = 'cap'; }
    else if (daily <= UI_DAILY_FLOOR_8H_2026) { daily = UI_DAILY_FLOOR_8H_2026; bound = 'floor'; }
    daily = Math.floor(daily);

    return {
      senior: senior,
      days: days,
      dailyAvg: dailyAvg,
      baseDaily: baseDaily,
      rawDaily: rawDaily,
      daily: daily,
      bound: bound,
      total: daily * days,
      monthly: daily * 30
    };
  }

  /* ---------- 2. 알바 주휴수당 & 실수령액 계산기 ---------- */
  function calcPartTime(input) {
    var wage = Math.max(0, input.hourlyWage);
    var hours = Math.max(0, input.weeklyHours);
    var taxMode = input.taxMode || 'none'; // none | freelance | insurance

    var eligible = hours >= WEEKLY_HOLIDAY_MIN_HOURS;
    var holidayHours = eligible ? Math.min(hours, 40) / 40 * 8 : 0;
    if (holidayHours > WEEKLY_HOLIDAY_MAX_HOURS) holidayHours = WEEKLY_HOLIDAY_MAX_HOURS;

    var holidayPay = Math.floor(holidayHours * wage);
    var weeklyBase = Math.floor(hours * wage);
    var weeklyPay = weeklyBase + holidayPay;
    var monthlyGross = weeklyPay * WEEKS_PER_MONTH;

    var deductions = { mode: taxMode, incomeTax: 0, localTax: 0, insurance: null, total: 0 };
    var net = monthlyGross;

    if (taxMode === 'freelance') {
      /* 사업소득 원천징수 3.3% = 소득세 3% + 지방소득세 0.3% */
      var it = floor10(monthlyGross * RATE.incomeTax);
      var lt = floor10(it * RATE.localIncomeTax);
      deductions.incomeTax = it;
      deductions.localTax = lt;
      deductions.total = it + lt;
      net = monthlyGross - deductions.total;
    } else if (taxMode === 'insurance') {
      var ins = calcEmployeeInsurance(monthlyGross);
      var it2 = calcIncomeTax(monthlyGross, 1, 0);
      var lt2 = floor10(it2 * RATE.localIncomeTax);
      deductions.insurance = ins;
      deductions.incomeTax = it2;
      deductions.localTax = lt2;
      deductions.total = ins.total + it2 + lt2;
      net = monthlyGross - deductions.total;
    }

    return {
      wage: wage,
      hours: hours,
      eligible: eligible,
      holidayHours: holidayHours,
      holidayPay: holidayPay,
      weeklyBase: weeklyBase,
      weeklyPay: weeklyPay,
      monthlyGross: monthlyGross,
      deductions: deductions,
      net: net,
      effectiveHourly: hours > 0 ? weeklyPay / hours : 0,
      belowMinimum: wage < MIN_WAGE_2026,
      overtimeHours: Math.max(0, hours - 40)
    };
  }

  /* ---------- 3. 월급·연봉 실수령액 계산기 ---------- */
  function calcSalary(input) {
    var gross = Math.max(0, input.monthlyGross);
    var wantNonTax = Math.max(0, input.nonTaxableMonthly || 0);
    var nonTax = Math.min(wantNonTax, gross);
    var taxable = Math.max(0, gross - nonTax);
    var family = clamp(Math.floor(input.family || 1), 1, 11);
    var children = Math.max(0, Math.floor(input.children || 0));
    if (gross <= 0) {
      return {
        monthlyGross: 0, nonTaxRequested: wantNonTax, nonTax: 0, taxable: 0, family: family, children: children,
        insurance: { pensionBase: 0, pension: 0, health: 0, ltc: 0, employment: 0, total: 0 },
        incomeTax: 0, localTax: 0, totalDeduction: 0, net: 0, netAnnual: 0
      };
    }

    var ins = calcEmployeeInsurance(taxable);
    var incomeTax = calcIncomeTax(taxable, family, children);
    var localTax = floor10(incomeTax * RATE.localIncomeTax);
    var total = ins.total + incomeTax + localTax;

    return {
      monthlyGross: gross,
      nonTaxRequested: wantNonTax,
      nonTax: nonTax,
      taxable: taxable,
      family: family,
      children: children,
      insurance: ins,
      incomeTax: incomeTax,
      localTax: localTax,
      totalDeduction: total,
      net: gross - total,
      netAnnual: (gross - total) * 12
    };
  }

  /* ---------- 4. 청약 가점 계산기 ---------- */
  /* 무주택기간 key: -1 = 만 30세 미만 미혼(0점), 0.5 = 1년 미만, 1.5 = 1~2년, ..., 15 = 15년 이상 */
  function housingHomelessScore(key) {
    if (key < 0) return 0;
    if (key >= 15) return 32;
    return 2 + 2 * Math.floor(key);
  }
  /* 부양가족 수(본인 제외) */
  function housingDependentsScore(n) {
    return 5 + 5 * Math.min(6, Math.max(0, Math.floor(n)));
  }
  /* 통장 가입기간 key: 0.25 = 6개월 미만, 0.75 = 6개월~1년, 1.5 = 1~2년, ..., 15 = 15년 이상 */
  function housingAccountScore(key) {
    if (key < 0.5) return 1;
    if (key >= 15) return 17;
    return 2 + Math.floor(key);
  }
  function calcHousingScore(input) {
    var h = housingHomelessScore(input.homelessKey);
    var d = housingDependentsScore(input.dependents);
    var a = housingAccountScore(input.accountKey);
    return {
      homeless: h,
      dependents: d,
      account: a,
      total: h + d + a,
      max: HOUSING_MAX
    };
  }

  /* 함수 내보내기 (검증 스크립트용) */
  window.MWCalc = {
    MIN_WAGE_2026: MIN_WAGE_2026,
    UI_DAILY_CAP_2026: UI_DAILY_CAP_2026,
    UI_DAILY_FLOOR_8H_2026: UI_DAILY_FLOOR_8H_2026,
    lookupTaxTable: lookupTaxTable,
    calcIncomeTax: calcIncomeTax,
    calcEmployeeInsurance: calcEmployeeInsurance,
    calcUnemployment: calcUnemployment,
    calcPartTime: calcPartTime,
    calcSalary: calcSalary,
    calcHousingScore: calcHousingScore
  };

  /* ======================================================================
     UI (브라우저에서만 실행)
     ====================================================================== */
  if (typeof document === 'undefined') return;

  function $(id) { return document.getElementById(id); }
  function setText(id, text) { var el = $(id); if (el) el.textContent = text; }
  function show(el, on) { if (el) el.hidden = !on; }
  function parseNum(value) {
    if (value === null || value === undefined) return NaN;
    var s = String(value).replace(/,/g, '').trim();
    if (s === '') return NaN;
    return Number(s);
  }
  function notice(el, type, text) {
    if (!el) return;
    if (!text) { el.hidden = true; el.textContent = ''; return; }
    el.className = 'notice ' + type;
    el.textContent = text;
    el.hidden = false;
  }

  /* ---------- 탭 전환 ---------- */
  var tabs = Array.prototype.slice.call(document.querySelectorAll('.tab'));
  function selectTab(tab) {
    tabs.forEach(function (t) {
      var on = t === tab;
      t.setAttribute('aria-selected', on ? 'true' : 'false');
      t.tabIndex = on ? 0 : -1;
      var panel = $(t.getAttribute('aria-controls'));
      if (panel) panel.hidden = !on;
    });
  }
  tabs.forEach(function (t, i) {
    t.addEventListener('click', function () { selectTab(t); });
    t.addEventListener('keydown', function (e) {
      var dir = e.key === 'ArrowRight' ? 1 : e.key === 'ArrowLeft' ? -1 : 0;
      if (!dir) return;
      e.preventDefault();
      var next = tabs[(i + dir + tabs.length) % tabs.length];
      selectTab(next);
      next.focus();
    });
  });

  /* ---------- 토스트 ---------- */
  var toastEl = $('toast');
  var toastTimer = null;
  function showToast(msg) {
    if (!toastEl) return;
    toastEl.textContent = msg;
    toastEl.classList.add('show');
    clearTimeout(toastTimer);
    toastTimer = setTimeout(function () { toastEl.classList.remove('show'); }, 1900);
  }

  /* ---------- 복사 ---------- */
  function copyText(text) {
    if (navigator.clipboard && navigator.clipboard.writeText) {
      navigator.clipboard.writeText(text).then(function () { showToast('결과를 복사했습니다'); })
        .catch(function () { fallbackCopy(text); });
    } else {
      fallbackCopy(text);
    }
  }
  function fallbackCopy(text) {
    try {
      var ta = document.createElement('textarea');
      ta.value = text;
      ta.setAttribute('readonly', '');
      ta.style.position = 'fixed';
      ta.style.top = '-1000px';
      document.body.appendChild(ta);
      ta.select();
      var ok = document.execCommand('copy');
      document.body.removeChild(ta);
      showToast(ok ? '결과를 복사했습니다' : '복사에 실패했습니다');
    } catch (err) {
      showToast('복사에 실패했습니다');
    }
  }

  /* ======================================================================
     1. 실업급여 계산기
     ====================================================================== */
  var UI_TENURE_LABELS = ['1년 미만', '1년 이상 ~ 3년 미만', '3년 이상 ~ 5년 미만', '5년 이상 ~ 10년 미만', '10년 이상'];
  var uiState = null;

  function updateUnemployment() {
    var age = parseNum($('ui-age').value);
    var disabled = $('ui-disabled').checked;
    var tenureIdx = Number($('ui-tenure').value);
    var wage = parseNum($('ui-wage').value);
    var nEl = $('ui-notice');

    if (!isNum(age) || !isNum(wage) || age <= 0 || wage <= 0) {
      uiState = null;
      notice(nEl, 'bad', '만 나이와 퇴직 전 3개월 월급을 입력해 주세요.');
      setText('ui-daily-num', '—'); setText('ui-days', '—'); setText('ui-total', '—'); setText('ui-monthly', '—');
      setText('ui-badge', '—'); setText('ui-basis', '입력값을 확인해 주세요.');
      return;
    }
    age = clamp(age, 15, 99);
    var r = calcUnemployment({ age: age, disabled: disabled, tenureIdx: tenureIdx, monthlyWage: wage });
    uiState = { r: r, age: age, disabled: disabled, tenureIdx: tenureIdx, wage: wage };

    setText('ui-daily-num', num(r.daily));
    setText('ui-days', r.days + '일');
    setText('ui-total', won(r.total));
    setText('ui-monthly', won(r.monthly));

    var badge = r.bound === 'cap' ? '상한액 적용' : r.bound === 'floor' ? '하한액 적용' : '기초일액 60% 적용';
    setText('ui-badge', badge);
    setText('ui-basis', '평균임금 일액 ' + won(r.dailyAvg) + ' × 60% → ' + won(r.rawDaily) + (r.bound === 'cap' ? ' (상한 68,100원)' : r.bound === 'floor' ? ' (하한 66,048원)' : ''));

    var msgs = [];
    if (!r.senior) msgs.push('50세 미만 기준 소정급여일수표를 적용했습니다.');
    if (r.bound === 'floor') msgs.push('평균임금의 60%가 하한액(2026년 1일 66,048원, 8시간 기준)보다 낮아 하한액이 적용됩니다.');
    if (r.bound === 'cap') msgs.push('평균임금의 60%가 상한액(2026년 1일 68,100원)을 넘어 상한액이 적용됩니다.');
    if (wage * 3 / 91 > UI_BASE_DAILY_CAP_2026) msgs.push('기초일액 상한(113,500원)을 적용했습니다.');
    notice(nEl, r.bound === 'floor' ? 'info' : 'info', msgs.join(' ') || '2026년 1월 1일 이후 이직자 기준으로 계산했습니다.');
  }

  /* ======================================================================
     2. 알바 주휴수당 & 실수령액 계산기
     ====================================================================== */
  var ptState = null;

  function getTaxMode() {
    var checked = document.querySelector('input[name="pt-tax"]:checked');
    return checked ? checked.value : 'none';
  }

  function updatePartTime() {
    var wage = parseNum($('pt-wage').value);
    var hours = parseNum($('pt-hours').value);
    var taxMode = getTaxMode();
    var nEl = $('pt-notice');

    if (!isNum(wage) || !isNum(hours) || wage <= 0 || hours <= 0) {
      ptState = null;
      notice(nEl, 'bad', '시급과 주 근무시간을 입력해 주세요.');
      setText('pt-net-num', '—'); setText('pt-holiday-flag', '—');
      setText('pt-holiday', '—'); setText('pt-weekly', '—'); setText('pt-monthly', '—');
      setText('pt-realhour', '—'); setText('pt-hours-monthly', '—'); setText('pt-weekly-hours', '—');
      $('pt-breakdown').innerHTML = '';
      return;
    }

    var r = calcPartTime({ hourlyWage: wage, weeklyHours: hours, taxMode: taxMode });
    ptState = { r: r, taxMode: taxMode };

    var taxLabel = taxMode === 'none' ? '세금 없음' : taxMode === 'freelance' ? '3.3% 공제' : '4대보험 공제';
    setText('pt-net-num', num(r.net));
    setText('pt-tax-badge', taxLabel);

    setText('pt-holiday-flag', r.eligible ? '주휴수당 발생' : '주휴수당 미발생');
    setText('pt-holiday', won(r.holidayPay));
    setText('pt-weekly', won(r.weeklyPay));
    setText('pt-monthly', won(r.monthlyGross));
    setText('pt-realhour', won(r.effectiveHourly));
    setText('pt-hours-monthly', (Math.round((r.holidayHours + r.hours) * WEEKS_PER_MONTH * 10) / 10) + '시간');
    setText('pt-weekly-hours', (Math.round((r.holidayHours) * 10) / 10) + '시간');

    /* 공제 내역 */
    var rows = [];
    function row(label, sub, value, cls) {
      rows.push('<li><span class="bk-label">' + label + (sub ? '<small>' + sub + '</small>' : '') +
        '</span><span class="bk-value' + (cls ? ' ' + cls : '') + '">' + value + '</span></li>');
    }
    row('주휴수당 (주)', r.eligible ? '주휴 ' + (Math.round(r.holidayHours * 10) / 10) + '시간 × 시급' : '주 15시간 미만으로 미발생', r.holidayPay > 0 ? '+' + won(r.holidayPay) : '0원', r.holidayPay > 0 ? 'plus' : '');
    row('주급 (세전)', '주 ' + r.hours + '시간 + 주휴수당', won(r.weeklyPay));
    row('월 예상 급여 (세전)', '월 평균 ' + WEEKS_PER_MONTH.toFixed(3) + '주 기준', won(r.monthlyGross));

    if (taxMode === 'freelance') {
      row('사업소득세 (3%)', '원천징수', '−' + won(r.deductions.incomeTax), 'minus');
      row('지방소득세 (0.3%)', '소득세의 10%', '−' + won(r.deductions.localTax), 'minus');
    } else if (taxMode === 'insurance') {
      var ins = r.deductions.insurance;
      row('국민연금', '4.75%', '−' + won(ins.pension), 'minus');
      row('건강보험', '3.595%', '−' + won(ins.health), 'minus');
      row('장기요양보험', '건강보험료의 13.14%', '−' + won(ins.ltc), 'minus');
      row('고용보험', '0.9%', '−' + won(ins.employment), 'minus');
      row('근로소득세', '간이세액표 · 공제대상가족 1명', '−' + won(r.deductions.incomeTax), 'minus');
      row('지방소득세', '소득세의 10%', '−' + won(r.deductions.localTax), 'minus');
    }
    if (taxMode !== 'none') {
      row('공제 합계', '', '−' + won(r.deductions.total), 'minus');
    }
    rows.push('<li class="total"><span class="bk-label">예상 월 실수령액</span><span class="bk-value">' + won(r.net) + '</span></li>');
    $('pt-breakdown').innerHTML = rows.join('');

    /* 안내 문구 */
    var msgs = [];
    var types = 'info';
    if (r.belowMinimum) {
      types = 'warn';
      msgs.push('2026년 최저임금(시간급 10,320원)보다 낮습니다. 최저임금 미달 여부를 확인해 보세요.');
    }
    if (!r.eligible) msgs.push('4주 평균 주 소정근로시간이 15시간 미만이면 주휴수당이 발생하지 않습니다.');
    if (r.overtimeHours > 0) msgs.push('주 40시간을 초과한 ' + r.overtimeHours + '시간은 연장근로로, 이 계산기에는 연장근로수당이 포함되지 않았습니다(주휴시간은 최대 8시간).');
    if (taxMode === 'insurance' && hours < 15) msgs.push('주 15시간 미만(월 60시간 미만) 단시간 근로자는 국민연금·건강보험 가입 대상에서 제외될 수 있어 실제 공제액이 달라질 수 있습니다.');
    if (taxMode === 'freelance') msgs.push('3.3%는 프리랜서·사업소득 원천징수(소득세 3% + 지방소득세 0.3%) 기준입니다. 4대보험에 가입된 근로자는 "4대보험"을 선택하세요.');
    notice(nEl, types, msgs.join(' '));
  }

  /* ======================================================================
     3. 월급·연봉 실수령액 계산기
     ====================================================================== */
  var salState = null;
  var salAmountStore = { annual: 4000, monthly: Math.round(4000 / 12 * 100) / 100 };
  var lastSalMode = 'annual';

  function getSalaryMode() {
    var checked = document.querySelector('input[name="sal-mode"]:checked');
    return checked ? checked.value : 'annual';
  }

  function onSalaryModeChange() {
    var mode = getSalaryMode();
    if (mode === lastSalMode) return;
    var cur = parseNum($('sal-amount').value);
    if (isNum(cur)) salAmountStore[lastSalMode] = cur;
    $('sal-amount').value = salAmountStore[mode];
    $('sal-amount').step = mode === 'annual' ? '10' : '1';
    lastSalMode = mode;
    updateSalary();
  }

  function updateSalary() {
    var mode = getSalaryMode();
    var amountMan = parseNum($('sal-amount').value);
    var nonTaxMan = parseNum($('sal-nontax').value);
    if (!isNum(nonTaxMan)) nonTaxMan = 0;
    var family = Number($('sal-family').value);
    var children = Number($('sal-children').value);
    var nEl = $('sal-notice');

    setText('sal-amount-label-text', mode === 'annual' ? '세전 연봉' : '세전 월급');

    if (!isNum(amountMan) || amountMan <= 0) {
      salState = null;
      notice(nEl, 'bad', '세전 연봉(또는 월급)을 입력해 주세요.');
      setText('sal-net-num', '—'); setText('sal-net-annual', '—'); setText('sal-gross-month', '—'); setText('sal-deduction-total', '—');
      $('sal-breakdown').innerHTML = '';
      return;
    }

    var amountWon = amountMan * 10000;
    var monthlyGross = mode === 'annual' ? amountWon / 12 : amountWon;
    var nonTaxMonthly = Math.max(0, nonTaxMan * 10000);
    var r = calcSalary({ monthlyGross: monthlyGross, nonTaxableMonthly: nonTaxMonthly, family: family, children: children });
    salState = { r: r, mode: mode, amountMan: amountMan, nonTaxMan: nonTaxMan };

    setText('sal-net-num', num(r.net));
    setText('sal-net-annual', won(r.netAnnual));
    setText('sal-gross-month', won(r.monthlyGross));
    setText('sal-deduction-total', won(r.totalDeduction));
    setText('sal-net-badge', '공제대상가족 ' + r.family + '명' + (r.children > 0 ? ' · 자녀 ' + r.children + '명' : ''));

    var ins = r.insurance;
    var rows = [];
    function row(label, sub, value, cls) {
      rows.push('<li><span class="bk-label">' + label + (sub ? '<small>' + sub + '</small>' : '') +
        '</span><span class="bk-value' + (cls ? ' ' + cls : '') + '">' + value + '</span></li>');
    }
    row('월 급여 (세전)', mode === 'annual' ? '연봉 ÷ 12' : '월급 기준', won(r.monthlyGross));
    if (r.nonTax > 0) row('비과세 소득', '월 기준', '−' + won(r.nonTax), 'minus');
    row('국민연금', '4.75% · 기준소득월액 ' + num(ins.pensionBase) + '원', '−' + won(ins.pension), 'minus');
    row('건강보험', '3.595%', '−' + won(ins.health), 'minus');
    row('장기요양보험', '건강보험료의 13.14%', '−' + won(ins.ltc), 'minus');
    row('고용보험', '0.9%', '−' + won(ins.employment), 'minus');
    row('근로소득세', '간이세액표 · 가족 ' + r.family + '명' + (r.children > 0 ? ' · 자녀 ' + r.children + '명' : ''), '−' + won(r.incomeTax), 'minus');
    row('지방소득세', '소득세의 10%', '−' + won(r.localTax), 'minus');
    row('공제 합계', '', '−' + won(r.totalDeduction), 'minus');
    rows.push('<li class="total"><span class="bk-label">월 실수령액</span><span class="bk-value">' + won(r.net) + '</span></li>');
    $('sal-breakdown').innerHTML = rows.join('');

    var msgs = [];
    var types = 'info';
    if (r.nonTaxRequested > r.monthlyGross) {
      types = 'warn';
      msgs.push('비과세액이 월 급여보다 커서 월 급여 전액을 비과세로 처리했습니다.');
    }
    if (r.nonTaxRequested > 200000) {
      types = 'warn';
      msgs.push('식대 등 비과세 소득은 통상 월 20만원까지 한도입니다(자가운전보조금 등 별도 항목 제외). 초과분은 과세로 처리될 수 있습니다.');
    }
    if (r.children > r.family - 1) {
      msgs.push('8~20세 자녀도 공제대상가족 수에 포함되므로, 가족 수를 자녀 수(본인 포함 ' + (r.children + 1) + '명 이상)에 맞춰 입력해 주세요.');
    }
    if (r.incomeTax === 0) msgs.push('과세대상 월급여가 낮아(770만원 미만 구간 등) 근로소득세가 0원으로 계산되었습니다.');
    notice(nEl, types, msgs.join(' '));
  }

  /* ======================================================================
     4. 청약 가점 계산기
     ====================================================================== */
  var HOUSELESS_LABELS = (function () {
    var map = { '-1': '만 30세 미만 미혼 무주택 (0점)' };
    map['0.5'] = '1년 미만';
    for (var y = 1; y < 15; y++) map[String(y + 0.5)] = y + '년 이상 ~ ' + (y + 1) + '년 미만';
    map['15'] = '15년 이상';
    return map;
  })();
  var DEP_LABELS = { '0': '0명', '1': '1명', '2': '2명', '3': '3명', '4': '4명', '5': '5명', '6': '6명 이상' };
  var ACCOUNT_LABELS = (function () {
    var map = { '0.25': '6개월 미만', '0.75': '6개월 이상 ~ 1년 미만' };
    for (var y = 1; y < 15; y++) map[String(y + 0.5)] = y + '년 이상 ~ ' + (y + 1) + '년 미만';
    map['15'] = '15년 이상';
    return map;
  })();

  var hgState = null;

  function updateHousing() {
    var homelessKey = Number($('hg-homeless').value);
    var dependents = Number($('hg-dependents').value);
    var accountKey = Number($('hg-account').value);
    var r = calcHousingScore({ homelessKey: homelessKey, dependents: dependents, accountKey: accountKey });
    hgState = { r: r, labels: {
      homeless: HOUSELESS_LABELS[String(homelessKey)],
      dependents: DEP_LABELS[String(dependents)],
      account: ACCOUNT_LABELS[String(accountKey)]
    } };

    setText('hg-total-num', String(r.total));
    setText('hg-h-score', r.homeless + '점');
    setText('hg-d-score', r.dependents + '점');
    setText('hg-a-score', r.account + '점');
    setText('hg-h-score2', r.homeless + '점');
    setText('hg-d-score2', r.dependents + '점');
    setText('hg-a-score2', r.account + '점');
    setText('hg-h-label', hgState.labels.homeless + ' / 32점');
    setText('hg-d-label', '본인 제외 ' + hgState.labels.dependents + ' / 35점');
    setText('hg-a-label', hgState.labels.account + ' / 17점');
    $('hg-h-bar').style.width = (r.homeless / 32 * 100) + '%';
    $('hg-d-bar').style.width = (r.dependents / 35 * 100) + '%';
    $('hg-a-bar').style.width = (r.account / 17 * 100) + '%';
    var rate = Math.round(r.total / r.max * 100);
    setText('hg-badge', '84점 만점의 ' + rate + '%');
  }

  /* ======================================================================
     이벤트 연결
     ====================================================================== */

  /* 실업급여 */
  ['ui-age', 'ui-disabled', 'ui-tenure', 'ui-wage'].forEach(function (id) {
    var el = $(id); if (!el) return;
    el.addEventListener('input', updateUnemployment);
    el.addEventListener('change', updateUnemployment);
  });
  $('ui-reset').addEventListener('click', function () {
    $('ui-age').value = 35; $('ui-disabled').checked = false; $('ui-tenure').value = '1'; $('ui-wage').value = 3000000;
    updateUnemployment(); showToast('입력값을 초기화했습니다');
  });
  $('ui-copy').addEventListener('click', function () {
    if (!uiState) { showToast('먼저 입력값을 확인해 주세요'); return; }
    var r = uiState.r;
    var badge = r.bound === 'cap' ? '상한액 적용' : r.bound === 'floor' ? '하한액 적용' : '기초일액 60% 적용';
    copyText('[실업급여(구직급여) 계산 결과 — 2026년 기준]\n' +
      '· 이직 당시 나이: 만 ' + uiState.age + '세' + (uiState.disabled ? ' (장애인)' : '') + '\n' +
      '· 고용보험 가입기간: ' + UI_TENURE_LABELS[uiState.tenureIdx] + '\n' +
      '· 퇴직 전 3개월 월급: ' + won(uiState.wage) + '\n' +
      '· 1일 구직급여: ' + won(r.daily) + ' (' + badge + ')\n' +
      '· 소정급여일수: ' + r.days + '일\n' +
      '· 예상 총 수령액: ' + won(r.total) + '\n' +
      '· 월 환산액(30일 기준): ' + won(r.monthly) + '\n' +
      '※ 2026년 기준 참고용 계산기');
  });

  /* 알바 */
  ['pt-wage', 'pt-hours'].forEach(function (id) {
    $(id).addEventListener('input', updatePartTime);
  });
  Array.prototype.forEach.call(document.querySelectorAll('input[name="pt-tax"]'), function (el) {
    el.addEventListener('change', updatePartTime);
  });
  $('pt-reset').addEventListener('click', function () {
    $('pt-wage').value = 10320; $('pt-hours').value = 20;
    var none = document.querySelector('input[name="pt-tax"][value="none"]'); if (none) none.checked = true;
    updatePartTime(); showToast('입력값을 초기화했습니다');
  });
  $('pt-copy').addEventListener('click', function () {
    if (!ptState) { showToast('먼저 입력값을 확인해 주세요'); return; }
    var r = ptState.r;
    var taxLabel = ptState.taxMode === 'none' ? '세금 없음' : ptState.taxMode === 'freelance' ? '3.3% 공제' : '4대보험 공제';
    copyText('[알바 주휴수당·실수령액 계산 결과 — 2026년 기준]\n' +
      '· 시급: ' + won(r.wage) + ' / 주 ' + r.hours + '시간\n' +
      '· 주휴수당: ' + won(r.holidayPay) + ' (' + (r.eligible ? '발생' : '미발생') + ')\n' +
      '· 주급(세전): ' + won(r.weeklyPay) + '\n' +
      '· 월 예상 급여(세전): ' + won(r.monthlyGross) + '\n' +
      '· 세금: ' + taxLabel + ' (공제 ' + won(r.deductions.total) + ')\n' +
      '· 예상 월 실수령액: ' + won(r.net) + '\n' +
      '※ 2026년 기준 참고용 계산기');
  });

  /* 월급 실수령액 */
  Array.prototype.forEach.call(document.querySelectorAll('input[name="sal-mode"]'), function (el) {
    el.addEventListener('change', onSalaryModeChange);
  });
  ['sal-amount', 'sal-nontax', 'sal-family', 'sal-children'].forEach(function (id) {
    var el = $(id); if (!el) return;
    el.addEventListener('input', function () {
      if (id === 'sal-amount') {
        var v = parseNum(el.value);
        if (isNum(v)) salAmountStore[getSalaryMode()] = v;
      }
      updateSalary();
    });
    el.addEventListener('change', updateSalary);
  });
  $('sal-reset').addEventListener('click', function () {
    var annual = document.querySelector('input[name="sal-mode"][value="annual"]'); if (annual) annual.checked = true;
    lastSalMode = 'annual';
    salAmountStore = { annual: 4000, monthly: Math.round(4000 / 12 * 100) / 100 };
    $('sal-amount').value = 4000; $('sal-amount').step = '10';
    $('sal-nontax').value = 20; $('sal-family').value = '1'; $('sal-children').value = '0';
    updateSalary(); showToast('입력값을 초기화했습니다');
  });
  $('sal-copy').addEventListener('click', function () {
    if (!salState) { showToast('먼저 입력값을 확인해 주세요'); return; }
    var r = salState.r;
    copyText('[월급·연봉 실수령액 계산 결과 — 2026년 기준]\n' +
      '· 세전 월 급여: ' + won(r.monthlyGross) + ' (연 ' + won(r.monthlyGross * 12) + ')\n' +
      '· 비과세: 월 ' + won(r.nonTax) + '\n' +
      '· 4대보험: ' + won(r.insurance.total) + ' (국민연금 ' + won(r.insurance.pension) + ', 건강보험 ' + won(r.insurance.health) + ', 장기요양 ' + won(r.insurance.ltc) + ', 고용보험 ' + won(r.insurance.employment) + ')\n' +
      '· 근로소득세: ' + won(r.incomeTax) + ' / 지방소득세: ' + won(r.localTax) + '\n' +
      '· 월 실수령액: ' + won(r.net) + '\n' +
      '· 연 실수령액: ' + won(r.netAnnual) + '\n' +
      '※ 2026년 기준 참고용 계산기');
  });

  /* 청약 가점 */
  ['hg-homeless', 'hg-dependents', 'hg-account'].forEach(function (id) {
    $(id).addEventListener('change', updateHousing);
  });
  $('hg-reset').addEventListener('click', function () {
    $('hg-homeless').value = '5.5'; $('hg-dependents').value = '0'; $('hg-account').value = '3.5';
    updateHousing(); showToast('입력값을 초기화했습니다');
  });
  $('hg-copy').addEventListener('click', function () {
    if (!hgState) return;
    var r = hgState.r;
    copyText('[청약 가점 계산 결과 — 2026년 기준]\n' +
      '· 무주택기간: ' + r.homeless + '점 (' + hgState.labels.homeless + ')\n' +
      '· 부양가족수: ' + r.dependents + '점 (' + hgState.labels.dependents + ')\n' +
      '· 청약통장 가입기간: ' + r.account + '점 (' + hgState.labels.account + ')\n' +
      '· 총점: ' + r.total + '점 / 84점\n' +
      '※ 2026년 기준 참고용 계산기');
  });

  /* ---------- 모달 (서비스 안내 · 개인정보처리방침 · 면책조항) ---------- */
  var modalBackdrop = $('modal-backdrop');
  var modalTitle = $('modal-title');
  var modalBody = $('modal-body');
  var lastFocused = null;

  function openModal(key) {
    var tpl = $('tpl-' + key);
    if (!tpl || !modalBackdrop) return;
    var titleEl = tpl.getAttribute('data-title') || '안내';
    modalTitle.textContent = titleEl;
    modalBody.innerHTML = tpl.innerHTML;
    lastFocused = document.activeElement;
    modalBackdrop.hidden = false;
    document.body.style.overflow = 'hidden';
    var closeBtn = modalBackdrop.querySelector('.modal-close');
    if (closeBtn) closeBtn.focus();
  }
  function closeModal() {
    if (!modalBackdrop || modalBackdrop.hidden) return;
    modalBackdrop.hidden = true;
    document.body.style.overflow = '';
    if (lastFocused && lastFocused.focus) lastFocused.focus();
  }
  Array.prototype.forEach.call(document.querySelectorAll('[data-modal]'), function (btn) {
    btn.addEventListener('click', function () { openModal(btn.getAttribute('data-modal')); });
  });
  if (modalBackdrop) {
    modalBackdrop.addEventListener('click', function (e) {
      if (e.target === modalBackdrop) closeModal();
    });
    var closeBtn = modalBackdrop.querySelector('.modal-close');
    if (closeBtn) closeBtn.addEventListener('click', closeModal);
    document.addEventListener('keydown', function (e) {
      if (e.key === 'Escape') closeModal();
    });
  }

  /* ---------- 초기 실행 ---------- */
  updateUnemployment();
  updatePartTime();
  updateSalary();
  updateHousing();
})();
