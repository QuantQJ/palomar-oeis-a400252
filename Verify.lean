module

public import Statements
public import Solution
public import OeisA400252.Proof

/-!
# Verify

Proves the statement of `Statements.lean` from the proof module and from `Solution.lean`, proves
that the definitions of `Statements.lean` agree with the copies used there, and prints the axioms.

`aux` is defined by well-founded recursion, so its copies are shown equal by induction. The proof
module writes A380459 as in the PARI program of the entry,
Product_{d|n} A276086(d)^A349394(n/d), and `Statements.lean` as in the name line,
Product_{d|n} A276086(n/d)^A349394(d); `A380459_eq` shows that the two are equal.
-/

@[expose] public section

namespace Verify

/-! ## Bridges: `Statements` and the proof module (namespace `A400252`) -/

theorem aux_eq (n : ℕ) : ∀ k, Statements.A400252.aux k n = A400252.aux k n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    by_cases h : n = 0
    · subst h
      rw [Statements.A400252.aux, A400252.aux]
      simp
    · rw [Statements.A400252.aux, A400252.aux, dif_neg h, dif_neg h,
        ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero h) (Nat.prime_nth_prime k).one_lt)]

theorem A276086_eq : Statements.A400252.A276086 = A400252.A276086 :=
  funext fun n => aux_eq n 0

theorem A349394_eq : Statements.A400252.A349394 = A400252.A349394 := rfl

/-- The name-line form `Product_{d|n} A276086(n/d)^A349394(d)` used in `Statements.lean` equals
the PARI-program form `Product_{d|n} A276086(d)^A349394(n/d)` used in the proof module. -/
theorem A380459_eq : Statements.A400252.A380459 = A400252.A380459 := by
  funext n
  unfold Statements.A400252.A380459 A400252.A380459
  rw [A276086_eq]
  refine (Nat.prod_div_divisors n
    (fun d => A400252.A276086 (n / d) ^ Statements.A400252.A349394 d)).symm.trans ?_
  refine Finset.prod_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  show A400252.A276086 (n / (n / d)) ^ A400252.A349394 (n / d) = _
  rw [Nat.div_div_self hdn hn]

theorem a_eq : Statements.A400252.a = A400252.a := by
  funext n
  unfold Statements.A400252.a A400252.a
  rw [A380459_eq]

/-! ## Bridges: `Statements` and `Solution` (namespace `OeisA400252`) -/

theorem solution_aux_eq (n : ℕ) : ∀ k, Statements.A400252.aux k n = OeisA400252.aux k n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    by_cases h : n = 0
    · subst h
      rw [Statements.A400252.aux, OeisA400252.aux]
      simp
    · rw [Statements.A400252.aux, OeisA400252.aux, dif_neg h, dif_neg h,
        ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero h) (Nat.prime_nth_prime k).one_lt)]

theorem solution_A276086_eq : Statements.A400252.A276086 = OeisA400252.A276086 :=
  funext fun n => solution_aux_eq n 0

theorem solution_A349394_eq : Statements.A400252.A349394 = OeisA400252.A349394 := rfl

theorem solution_a_eq : Statements.A400252.a = OeisA400252.a := by
  funext n
  unfold Statements.A400252.a OeisA400252.a Statements.A400252.A380459 OeisA400252.A380459
  rw [solution_A276086_eq, solution_A349394_eq]

/-! ## The statement -/

theorem A400252_records : Statements.A400252.Records := by
  unfold Statements.A400252.Records Statements.A400252.IsRecord
  rw [a_eq]
  exact A400252.records

/-- The theorem of `Solution.lean` has the type recorded in `Statements.lean`. -/
theorem solution_records : Statements.A400252.Records := by
  unfold Statements.A400252.Records Statements.A400252.IsRecord
  rw [solution_a_eq]
  exact OeisA400252.records

end Verify

#print axioms Verify.A400252_records
#print axioms Verify.solution_records
#print axioms OeisA400252.records
