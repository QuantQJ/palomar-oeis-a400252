/-
OEIS A400252 (offset 1): "The exponent of the highest power of 2 dividing A380459(n)",
a(n) = A007814(A380459(n)).

Statement: the positions of the strict records of a(n) (n is a record when a(m) < a(n) for all
1 <= m < n; n = 1 is a record by convention) are exactly 1, the powers 2^j with j >= 1, and the
powers 3^r with r >= 3.

Definitions, following the PARI program of the entry:
* `A276086 n`: m = 1, p = 2; while n > 0: m *= p^(n mod p), n = floor(n/p), p = next prime;
* `A349394 n`: p^(e-1) if n = p^e is a prime power (e >= 1), and 0 otherwise;
* `A380459 n`: the product over the divisors d of n of A276086(d)^A349394(n/d);
* `a n`: the 2-adic valuation of A380459(n).

Lean 4.35.0, Mathlib 56a005855ea1
-/
module

public import Mathlib

@[expose] public section

namespace A400252

/-- `aux k n`: the loop of the PARI program for A276086, started at the `k`-th prime. -/
noncomputable def aux (k n : ℕ) : ℕ :=
  if h : n = 0 then 1
  else Nat.nth Nat.Prime k ^ (n % Nat.nth Nat.Prime k) * aux (k + 1) (n / Nat.nth Nat.Prime k)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (Nat.prime_nth_prime k).one_lt

noncomputable def A276086 (n : ℕ) : ℕ := aux 0 n

noncomputable def A349394 (n : ℕ) : ℕ :=
  if IsPrimePow n then n.minFac ^ (n.factorization n.minFac - 1) else 0

noncomputable def A380459 (n : ℕ) : ℕ :=
  ∏ d ∈ n.divisors, A276086 d ^ A349394 (n / d)

/-- The sequence A400252. -/
noncomputable def a (n : ℕ) : ℕ := padicValNat 2 (A380459 n)

/-- `n` is the position of a strict record. -/
def IsRecord (n : ℕ) : Prop := ∀ m, 1 ≤ m → m < n → a m < a n

/-! ### The 2-adic valuation of A276086 -/

theorem aux_odd : ∀ n k, 1 ≤ k → aux k n % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    rw [aux]
    split_ifs with h
    · rfl
    · have hp := Nat.prime_nth_prime k
      have hp2 : Nat.nth Nat.Prime k ≠ 2 := by
        intro h2
        rw [← Nat.nth_prime_zero_eq_two] at h2
        have := Nat.nth_injective Nat.infinite_setOf_prime h2
        omega
      have hodd : Nat.nth Nat.Prime k % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | h2
        · exact absurd h2 hp2
        · exact h2
      have h1 := ih (n / Nat.nth Nat.Prime k)
        (Nat.div_lt_self (Nat.pos_of_ne_zero h) hp.one_lt) (k + 1) (by omega)
      rw [Nat.mul_mod, Nat.pow_mod, hodd, h1]
      simp

theorem A276086_ne_zero (n : ℕ) : A276086 n ≠ 0 := by
  unfold A276086
  rw [aux]
  split_ifs with h
  · exact one_ne_zero
  · have h1 := aux_odd (n / Nat.nth Nat.Prime 0) 1 le_rfl
    have hp := Nat.prime_nth_prime 0
    refine mul_ne_zero (pow_ne_zero _ hp.pos.ne') ?_
    intro h0
    rw [h0] at h1
    omega

theorem val_A276086 (n : ℕ) : padicValNat 2 (A276086 n) = n % 2 := by
  unfold A276086
  rw [aux]
  split_ifs with h
  · subst h; simp
  · rw [Nat.nth_prime_zero_eq_two]
    have h1 : aux (0 + 1) (n / 2) % 2 = 1 := aux_odd (n / 2) 1 le_rfl
    have hne : aux (0 + 1) (n / 2) ≠ 0 := by
      intro h0
      rw [h0] at h1
      omega
    rw [padicValNat.mul (pow_ne_zero _ two_ne_zero) hne, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

/-! ### The weight A349394 -/

theorem w_not {d : ℕ} (h : ¬IsPrimePow d) : A349394 d = 0 := by
  unfold A349394; rw [if_neg h]

theorem w_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : A349394 (p ^ k) = p ^ (k - 1) := by
  unfold A349394
  rw [if_pos ((isPrimePow_nat_iff _).mpr ⟨p, k, hp, hk, rfl⟩), hp.pow_minFac hk.ne',
    hp.factorization_pow, Finsupp.single_eq_same]

/-! ### A formula for `a` -/

theorem a_eq (n : ℕ) : a n = ∑ d ∈ n.divisors, A349394 d * ((n / d) % 2) := by
  unfold a A380459
  rw [← Nat.factorization_def _ Nat.prime_two,
    Nat.factorization_prod (fun d _ => pow_ne_zero _ (A276086_ne_zero d)),
    Finsupp.finset_sum_apply]
  have e1 : ∀ d ∈ n.divisors, (A276086 d ^ A349394 (n / d)).factorization 2 =
      (fun e => A349394 e * ((n / e) % 2)) (n / d) := by
    intro d hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_def _ Nat.prime_two,
      val_A276086, smul_eq_mul]
    simp only []
    rw [Nat.div_div_self hdn hn]
  rw [Finset.sum_congr rfl e1]
  exact Nat.sum_div_divisors n (fun e => A349394 e * ((n / e) % 2))

/-- The sum of the weights over the divisors. -/
noncomputable def S (n : ℕ) : ℕ := ∑ d ∈ n.divisors, A349394 d

theorem a_odd (n : ℕ) (hn : n % 2 = 1) : a n = S n := by
  rw [a_eq]
  unfold S
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨c, hc⟩ := (Nat.mem_divisors.mp hd).1
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, zero_mul] at hc; omega
    · exact h
  have hq : n / d = c := by rw [hc, Nat.mul_div_cancel_left _ hd0]
  have hcodd : c % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · exfalso
      rw [hc, Nat.mul_mod, h] at hn
      simp at hn
    · exact h
  rw [hq, hcodd, mul_one]

theorem a_even (v m : ℕ) (hv : 1 ≤ v) (hm : m % 2 = 1) : a (2 ^ v * m) = 2 ^ (v - 1) := by
  have hn : 2 ^ v * m ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) (by omega)
  rw [a_eq, Finset.sum_eq_single (2 ^ v)]
  · rw [w_pow Nat.prime_two hv, Nat.mul_div_cancel_left _ (by positivity), hm, mul_one]
  · intro d hd hne
    by_cases hpp : IsPrimePow d
    · obtain ⟨c, hc⟩ := (Nat.mem_divisors.mp hd).1
      have hd0 : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · rw [h, zero_mul] at hc; exact absurd hc hn
        · exact h
      have hq : 2 ^ v * m / d = c := by rw [hc, Nat.mul_div_cancel_left _ hd0]
      rw [hq]
      rcases Nat.mod_two_eq_zero_or_one c with h | h
      · rw [h, mul_zero]
      · exfalso
        apply hne
        obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
        have hval := congrArg (padicValNat 2) hc
        have hm0 : m ≠ 0 := by omega
        have hc0 : c ≠ 0 := by omega
        rw [padicValNat.mul (pow_ne_zero _ two_ne_zero) hm0, padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (by omega), add_zero,
          padicValNat.mul (pow_ne_zero _ hp.pos.ne') hc0,
          padicValNat.eq_zero_of_not_dvd (n := c) (by omega), add_zero] at hval
        rcases hp.eq_two_or_odd with h2 | h2
        · subst h2
          rw [padicValNat.prime_pow] at hval
          rw [hval]
        · exfalso
          have hpk : p ^ k % 2 = 1 := by rw [Nat.pow_mod, h2]; simp
          rw [padicValNat.eq_zero_of_not_dvd (by omega)] at hval
          omega
    · rw [w_not hpp, zero_mul]
  · intro h
    exact absurd (Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hn⟩) h

/-! ### The sum `S` -/

theorem S_mul {x y : ℕ} (h : Nat.Coprime x y) : S (x * y) = S x + S y := by
  have key : ∀ n, S n = ∑ d ∈ n.divisors with IsPrimePow d, A349394 d := by
    intro n
    unfold S
    symm
    apply Finset.sum_filter_of_ne
    intro d _ hd
    by_contra hpp
    exact hd (w_not hpp)
  rw [key, key, key, Nat.mul_divisors_filter_prime_pow h, Finset.filter_union,
    Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow h)]

theorem geom (q e : ℕ) : q * ∑ i ∈ Finset.range e, (q + 1) ^ i + 1 = (q + 1) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ, ← ih]
    ring

theorem S_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    S (p ^ e) = ∑ i ∈ Finset.range e, p ^ i := by
  unfold S
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ']
  simp only [Function.Embedding.coeFn_mk, pow_zero]
  rw [w_not not_isPrimePow_one, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [w_pow hp (Nat.succ_pos i), Nat.succ_sub_one]

theorem S_prime_pow' {q : ℕ} (hp : (q + 1).Prime) (e : ℕ) :
    q * S ((q + 1) ^ e) + 1 = (q + 1) ^ e := by
  rw [S_prime_pow hp, geom]

theorem S_zero : S 0 = 0 := by simp [S]

theorem S_one : S 1 = 0 := by
  unfold S
  rw [Nat.divisors_one, Finset.sum_singleton, w_not not_isPrimePow_one]

theorem add_le_mul_succ {x y : ℕ} (hx : 1 < x) (hy : 1 < y) : x + y ≤ x * y + 1 := by
  nlinarith

/-- For odd `n`: `2 S(n) + 1 ≤ n`. -/
theorem S_odd_bound : ∀ n : ℕ, n % 2 = 1 → 2 * S n + 1 ≤ n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro hodd
    have hpodd : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · rw [Nat.pow_mod, h, zero_pow he.ne'] at hodd; simp at hodd
      · exact h
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have h := S_prime_pow' hp e
    have hq : 2 ≤ q := by have := hp.two_le; omega
    have := Nat.mul_le_mul_right (S ((q + 1) ^ e)) hq
    omega
  | zero => intro h; omega
  | one => intro _; rw [S_one]
  | coprime x y hx hy hxy ihx ihy =>
    intro hodd
    have hxo : x % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · rw [Nat.mul_mod, h] at hodd; simp at hodd
      · exact h
    have hyo : y % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one y with h | h
      · rw [Nat.mul_mod, h] at hodd; simp at hodd
      · exact h
    have := add_le_mul_succ hx hy
    have := ihx hxo
    have := ihy hyo
    rw [S_mul hxy]
    omega

/-- For odd `n` not divisible by 3: `4 S(n) + 1 ≤ n`. -/
theorem S_odd_bound_five : ∀ n : ℕ, n % 2 = 1 → ¬ 3 ∣ n → 4 * S n + 1 ≤ n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro hodd h3
    have hpodd : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · rw [Nat.pow_mod, h, zero_pow he.ne'] at hodd; simp at hodd
      · exact h
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact h3 (dvd_pow_self 3 he.ne')
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have h := S_prime_pow' hp e
    have hq : 4 ≤ q := by
      have := hp.two_le
      have h4 : q + 1 ≠ 4 := by
        intro h4; rw [h4] at hp; exact absurd hp (by decide)
      omega
    have := Nat.mul_le_mul_right (S ((q + 1) ^ e)) hq
    omega
  | zero => intro h; omega
  | one => intro _ _; rw [S_one]
  | coprime x y hx hy hxy ihx ihy =>
    intro hodd h3
    have hxo : x % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · rw [Nat.mul_mod, h] at hodd; simp at hodd
      · exact h
    have hyo : y % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one y with h | h
      · rw [Nat.mul_mod, h] at hodd; simp at hodd
      · exact h
    have := add_le_mul_succ hx hy
    have := ihx hxo (fun h => h3 (Dvd.dvd.mul_right h y))
    have := ihy hyo (fun h => h3 (Dvd.dvd.mul_left h x))
    rw [S_mul hxy]
    omega

/-! ### Values and bounds of `a` -/

theorem two_pow_pred (v : ℕ) (hv : 1 ≤ v) : 2 ^ v = 2 * 2 ^ (v - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

theorem a_two_pow (j : ℕ) (hj : 1 ≤ j) : a (2 ^ j) = 2 ^ (j - 1) := by
  have h := a_even j 1 hj rfl
  rwa [mul_one] at h

theorem even_decomp (n : ℕ) (hn : 1 ≤ n) (he : n % 2 = 0) :
    ∃ v m, 1 ≤ v ∧ m % 2 = 1 ∧ n = 2 ^ v * m := by
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have hm' : m % 2 = 1 := Nat.odd_iff.mp hm
  refine ⟨v, m, ?_, hm', rfl⟩
  by_contra hv
  have hv0 : v = 0 := by omega
  rw [hv0, pow_zero, one_mul] at he
  omega

theorem three_pow_odd (r : ℕ) : 3 ^ r % 2 = 1 := by
  rw [Nat.pow_mod]; simp

theorem a_three_pow (r : ℕ) : 2 * a (3 ^ r) + 1 = 3 ^ r := by
  rw [a_odd _ (three_pow_odd r)]
  exact S_prime_pow' (q := 2) Nat.prime_three r

theorem two_a_le (n : ℕ) (hn : 1 ≤ n) : 2 * a n ≤ n := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨v, m, hv, hm, rfl⟩ := even_decomp n hn he
    rw [a_even v m hv hm, ← two_pow_pred v hv]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · have := S_odd_bound n ho
    rw [a_odd n ho]
    omega

theorem pow3_not (r v : ℕ) (hr : 3 ≤ r) : 3 ^ r ≠ 2 ^ v + 1 := by
  intro h
  have h27 : 27 ≤ 3 ^ r := by
    have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) hr
    norm_num at this
    exact this
  have e : 3 ^ r = 81 ^ (r / 4) * 3 ^ (r % 4) := by
    rw [show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have h80 : 3 ^ r % 80 = 3 ^ (r % 4) % 80 := by
    rw [e, Nat.mul_mod, Nat.pow_mod]
    simp
  have hcases : 3 ^ r % 80 = 1 ∨ 3 ^ r % 80 = 3 ∨ 3 ^ r % 80 = 9 ∨ 3 ^ r % 80 = 27 := by
    rw [h80]
    have hlt : r % 4 < 4 := Nat.mod_lt _ (by norm_num)
    generalize r % 4 = s at hlt
    interval_cases s <;> norm_num
  rcases Nat.lt_or_ge v 4 with hv | hv
  · have h8 : 2 ^ v ≤ 8 := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show v ≤ 3 by omega)
      norm_num at this
      exact this
    omega
  · have h16 : 16 ∣ 2 ^ v := by
      have := pow_dvd_pow 2 hv
      norm_num at this
      exact this
    have h5 : ¬ 5 ∣ 2 ^ v := by
      intro h5
      have := Nat.prime_five.dvd_of_dvd_pow h5
      omega
    omega

/-! ### The records -/

/-- A400252: for `n ≥ 1`, `n` is the position of a strict record of `a` if and only if
`n = 1`, or `n = 2^j` with `j ≥ 1`, or `n = 3^r` with `r ≥ 3`. -/
theorem records (n : ℕ) (hn : 1 ≤ n) :
    IsRecord n ↔ n = 1 ∨ (∃ j, 1 ≤ j ∧ n = 2 ^ j) ∨ (∃ r, 3 ≤ r ∧ n = 3 ^ r) := by
  constructor
  · intro hrec
    by_cases h1 : n = 1
    · left; exact h1
    right
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · obtain ⟨v, m, hv, hm, rfl⟩ := even_decomp n hn he
      left
      by_cases hm1 : m = 1
      · exact ⟨v, hv, by rw [hm1, mul_one]⟩
      · exfalso
        have hpos : 0 < 2 ^ v := by positivity
        have hlt : 2 ^ v < 2 ^ v * m := by nlinarith [show 2 ≤ m by omega]
        have := hrec (2 ^ v) hpos hlt
        rw [a_two_pow v hv, a_even v m hv hm] at this
        omega
    · right
      obtain ⟨e, v, h3, rfl⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) 3 (by norm_num)
      have hu := three_pow_odd e
      have hvo : v % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one v with h | h
        · rw [Nat.mul_mod, h] at ho; simp at ho
        · exact h
      by_cases hv1 : v = 1
      · subst hv1
        simp only [mul_one] at hrec h1 ⊢
        rcases Nat.lt_or_ge e 3 with he3 | he3
        · exfalso
          interval_cases e
          · exact h1 (by norm_num)
          · have h2 := a_two_pow 1 le_rfl
            have h3' := a_three_pow 1
            have := hrec (2 ^ 1) (by norm_num) (by norm_num)
            norm_num at h2 h3' this
            omega
          · have h2 := a_two_pow 3 (by norm_num)
            have h3' := a_three_pow 2
            have := hrec (2 ^ 3) (by norm_num) (by norm_num)
            norm_num at h2 h3' this
            omega
        · exact ⟨e, he3, rfl⟩
      · exfalso
        have hv5 : 5 ≤ v := by omega
        have hcop : Nat.Coprime (3 ^ e) v :=
          Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3)
        have hS : a (3 ^ e * v) = S (3 ^ e) + S v := by rw [a_odd _ ho, S_mul hcop]
        have hSu : 2 * S (3 ^ e) + 1 = 3 ^ e := S_prime_pow' (q := 2) Nat.prime_three e
        have hSv := S_odd_bound_five v hvo h3
        have hu1 : 1 ≤ 3 ^ e := Nat.one_le_pow _ _ (by norm_num)
        have hprod : 2 * 3 ^ e + v ≤ 3 ^ e * v + 2 := by nlinarith
        have hbound : 4 * a (3 ^ e * v) + 1 ≤ 3 ^ e * v := by rw [hS]; omega
        have hn5 : 5 ≤ 3 ^ e * v := by nlinarith
        have hlog1 := Nat.pow_log_le_self 2 (show 3 ^ e * v ≠ 0 by omega)
        have hlog2 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (3 ^ e * v)
        have hk1 : 1 ≤ Nat.log 2 (3 ^ e * v) := by
          by_contra hk
          have hk0 : Nat.log 2 (3 ^ e * v) = 0 := by omega
          rw [hk0] at hlog2
          norm_num at hlog2
          omega
        have hp1 := two_pow_pred (Nat.log 2 (3 ^ e * v)) hk1
        have hp2 : 2 ^ (Nat.log 2 (3 ^ e * v) + 1) = 2 * 2 ^ Nat.log 2 (3 ^ e * v) := by
          rw [pow_succ]; ring
        have hlt : 2 ^ Nat.log 2 (3 ^ e * v) < 3 ^ e * v := by omega
        have := hrec _ Nat.one_le_two_pow hlt
        rw [a_two_pow _ hk1] at this
        omega
  · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨r, hr, rfl⟩)
    · intro m h1 h2; omega
    · intro m h1 h2
      have := two_a_le m h1
      have := two_pow_pred j hj
      rw [a_two_pow j hj]
      omega
    · intro m h1 h2
      have h3 := a_three_pow r
      rcases Nat.mod_two_eq_zero_or_one m with he | ho
      · obtain ⟨v, m', hv, hm', rfl⟩ := even_decomp m h1 he
        rw [a_even v m' hv hm']
        have hle : 2 ^ v ≤ 2 ^ v * m' := Nat.le_mul_of_pos_right _ (by omega)
        have hne := pow3_not r v hr
        have := two_pow_pred v hv
        omega
      · have := S_odd_bound m ho
        rw [a_odd m ho]
        omega

end A400252

#print axioms A400252.a_eq
#print axioms A400252.records
