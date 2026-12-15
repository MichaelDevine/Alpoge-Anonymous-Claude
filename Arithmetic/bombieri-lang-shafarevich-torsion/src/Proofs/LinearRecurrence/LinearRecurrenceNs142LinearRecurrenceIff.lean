import Proofs.LinearRecurrence.LinearRecurrenceNs84MatrixExistsLin
import Proofs.ArtinGalois.ArtinGaloisNs2044Tower
import Proofs.TensorLiouville.CoreArithmeticNs1972CombinatoricsGraphNs32

namespace LinearRecurrenceNs142

theorem linear_recurrence_iff_of_prime_lem (p : ℕ) [Fact p.Prime] (φ : LinearRecurrenceNs106) (v : ℕ → PadicAlgCl p) :
    φ.IsSaturated p v ↔ φ.MatrixLinearNs622 (Set.range (algebraMap ℚ_[p] (PadicAlgCl p)))
      (Set.range fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) x) v := by
  induction φ generalizing v with
  | eq a b => rfl
  | base a => rfl
  | int a => rfl
  | not φ ih => exact not_congr (ih v)
  | and φ ψ ih ih' => exact and_congr (ih v) (ih' v)
  | ex φ ih => exact exists_congr fun x => ih _
  | core_arithmetic_eq_lem_22754 l φ ih => exact ih _

theorem linear_recurrence_eq_lem_624 : IsPrimeComputableExistsPred := by
  classical
  obtain ⟨matrixDef_332, h1, h2⟩ := computable_iff_lem_2
  have key : ∀ (p : ℕ) [Fact p.Prime] (φ : LinearRecurrenceNs106), (∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (matrixDef_332 (p, n)).MatrixLinearNs622 P O v) → φ.MatrixLinearNs622 P O fun _ => 0) ↔ φ.IsSaturated p fun _ => 0 := by
    intro p _ φ
    rw [linear_recurrence_iff_of_prime_lem]
    refine ⟨fun h => h _ _ _ ((h2 p _ _ _).2 (core_arithmetic_eq_of_prime_lem_6 p)), fun h Ω _ P O hm => ?_⟩
    obtain ⟨_, _, _, _, a1, a2⟩ := tensor_liouville_iff_of_prime_lem ((h2 p _ _ _).1 hm)
    obtain ⟨_, _, _, _, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := tensor_liouville_iff_of_prime_lem (core_arithmetic_eq_of_prime_lem_6 p)
    exact (a2 φ).2 ((artin_galois_iff_lem_550 mvpoly_poly_eq_lem_1986 a1 φ).1 ((polynomial_rings_eq_lem_4406 φ).1 h))
  have hp : ComputablePred fun x : ℕ × ℕ => x.1.Prime := LinearRecurrenceNatNs8.prime_computable_eq_lem Computable.fst
  have re : REPred fun x : ℕ × ℕ => ∃ (_ : Fact x.1.Prime) (φ : LinearRecurrenceNs106),
      φ.tensorLiouvilleDef_16 = x.2 ∧ φ.IsSaturated x.1 fun _ => 0 :=
    (ArtinGaloisNs1542.linear_recurrence_eq_lem_754 hp.to_re (linear_recurrence_eq_of_computable_lem_10 h1)).of_eq fun x =>
      ⟨fun ⟨a, φ, b, c⟩ => have : Fact x.1.Prime := ⟨a⟩; ⟨this, φ, b, (key _ φ).1 c⟩,
        fun ⟨a, φ, b, c⟩ => ⟨a.out, φ, b, (key _ φ).2 c⟩⟩
  refine ComputablePred.computable_iff_re_compl_re.2 ⟨re, ?_⟩
  refine (ArtinGaloisNs1542.linear_recurrence_eq_lem_550 hp.not.to_re (ArtinGaloisNs1542.linear_recurrence_eq_lem_550 (LinearRecurrenceNatNs8.computable_eq_lem_722 inj_eq_of_computable_lem Computable.snd).not.to_re
    (ArtinGaloisNs1542.linear_recurrence_eq_of_computable_lem_44 re (g := fun x : ℕ × ℕ => (x.1, Nat.pair 3 x.2)) (by fun_prop)))).of_eq fun x => ?_
  constructor
  · rintro (h | h | ⟨_, ψ, b, c⟩) ⟨a, φ, rfl', d⟩
    · exact h a.out
    · exact h ⟨φ, rfl'⟩
    · obtain rfl : ψ = φ.not := inj_iff_lem_28 (by rw [b, ← rfl']; rfl)
      exact c d
  · intro h
    by_cases a : x.1.Prime
    · by_cases b : ∃ φ : LinearRecurrenceNs106, φ.tensorLiouvilleDef_16 = x.2
      · obtain ⟨φ, b⟩ := b
        exact Or.inr (Or.inr ⟨⟨a⟩, φ.not, by rw [← b]; rfl, fun c => h ⟨⟨a⟩, φ, b, c⟩⟩)
      · exact Or.inr (Or.inl b)
    · exact Or.inl a

end LinearRecurrenceNs142
