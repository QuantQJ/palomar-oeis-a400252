module

public import Mathlib
public import OeisA400252.Proof

/-!
# The question in OEIS A400252: positions of the records

OEIS A400252 (https://oeis.org/A400252, by Antti Karttunen, Sep 22 2026; offset 1) has the name

> The exponent of the highest power of 2 dividing A380459(n).

where A380459(n) = Product_{d|n} A276086(n/d)^A349394(d), A276086 is the primorial base
exp-function and A349394(p^e) = p^(e-1) for prime powers, 0 for all other n. A comment of the
entry (unsigned; added by the author on Sep 22 2026) asks:

> Question: Does A006899\{3, 9} give the positions of records in this sequence?

A006899 is "Numbers of the form 2^i or 3^j": 1, 2, 3, 4, 8, 9, 16, 27, 32, ...

The theorem `OeisA400252.records` answers yes: for n >= 1, a(n) is larger than all earlier
terms a(1), ..., a(n-1) if and only if n = 1, or n = 2^j with j >= 1, or n = 3^r with r >= 3.

This file is `Challenge.lean` with the proof filled in. The proof is `A400252.records` of the
module `OeisA400252.Proof`, which is stated for its own copies of the definitions in the namespace
`A400252`. That module writes A380459 as in the PARI program of the entry,
Product_{d|n} A276086(d)^A349394(n/d); the first steps of the proof below show that the copies
are equal.
-/

@[expose] public section

namespace OeisA400252

/-- The loop of the PARI program for A276086 given in the entries A380459 and A400252,
`A276086(n) = { my(m=1, p=2); while(n, m *= (p^(n%p)); n = n\p; p = nextprime(1+p)); (m); }`,
started at the `k`-th prime (`Nat.nth Nat.Prime 0 = 2`): m = 1; while n > 0: m *= p^(n mod p),
n = floor(n/p), p = next prime. -/
noncomputable def aux (k n : ℕ) : ℕ :=
  if h : n = 0 then 1
  else Nat.nth Nat.Prime k ^ (n % Nat.nth Nat.Prime k) * aux (k + 1) (n / Nat.nth Nat.Prime k)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (Nat.prime_nth_prime k).one_lt

/-- A276086, "Primorial base exp-function: digits in primorial base representation of n become
the exponents of successive prime factors whose product a(n) is", computed by the PARI program
just described: the successive remainders n mod 2, then (n div 2) mod 3, then mod 5, ... are the
primorial base digits of n, and they become the exponents of 2, 3, 5, ... -/
noncomputable def A276086 (n : ℕ) : ℕ := aux 0 n

/-- A349394, name line: "a(p^e) = p^(e-1) for prime powers, a(n) = 0 for all other n". A prime
power is p^e with p prime and e >= 1 (Mathlib's `IsPrimePow`); for such n, `n.minFac` is p and
`n.factorization n.minFac` is e. -/
noncomputable def A349394 (n : ℕ) : ℕ :=
  if IsPrimePow n then n.minFac ^ (n.factorization n.minFac - 1) else 0

/-- A380459, name line: "a(n) = Product_{d|n} A276086(n/d)^A349394(d)." -/
noncomputable def A380459 (n : ℕ) : ℕ :=
  ∏ d ∈ n.divisors, A276086 (n / d) ^ A349394 d

/-- A400252 (offset 1), name line: "The exponent of the highest power of 2 dividing
A380459(n)." -/
noncomputable def a (n : ℕ) : ℕ := padicValNat 2 (A380459 n)

/-- `n` is the position of a strict record: a(m) < a(n) for all 1 <= m < n (so n = 1 is a
record). -/
def IsRecord (n : ℕ) : Prop := ∀ m, 1 ≤ m → m < n → a m < a n

/-- **Answer to the question in OEIS A400252** ("Question: Does A006899\{3, 9} give the positions
of records in this sequence?", A006899 being the numbers of the form 2^i or 3^j): yes. For
n >= 1, n is the position of a strict record if and only if n = 1, or n = 2^j with j >= 1, or
n = 3^r with r >= 3. -/
theorem records (n : ℕ) (hn : 1 ≤ n) :
    IsRecord n ↔ n = 1 ∨ (∃ j, 1 ≤ j ∧ n = 2 ^ j) ∨ (∃ r, 3 ≤ r ∧ n = 3 ^ r) := by
  have haux : ∀ x k : ℕ, aux k x = A400252.aux k x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro k
      by_cases h : x = 0
      · subst h
        rw [aux, A400252.aux]
        simp
      · rw [aux, A400252.aux, dif_neg h, dif_neg h,
          ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero h) (Nat.prime_nth_prime k).one_lt)]
  have h276 : A276086 = A400252.A276086 := funext fun x => haux x 0
  have h380 : A380459 = A400252.A380459 := by
    funext x
    unfold A380459 A400252.A380459
    rw [h276]
    refine (Nat.prod_div_divisors x
      (fun d => A400252.A276086 (x / d) ^ A349394 d)).symm.trans ?_
    refine Finset.prod_congr rfl fun d hd => ?_
    have hdx : d ∣ x := Nat.dvd_of_mem_divisors hd
    have hx : x ≠ 0 := (Nat.mem_divisors.mp hd).2
    show A400252.A276086 (x / (x / d)) ^ A400252.A349394 (x / d) = _
    rw [Nat.div_div_self hdx hx]
  have ha : a = A400252.a := by
    funext x
    unfold a A400252.a
    rw [h380]
  unfold IsRecord
  rw [ha]
  exact A400252.records n hn

end OeisA400252
