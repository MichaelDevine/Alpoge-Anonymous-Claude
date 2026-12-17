import Proofs.Computability.ComputableListEvalExists
import Proofs.IntermediateField.IntermediateFieldPolyLinIndep3
import Proofs.Polynomial.PolySubfieldPrime

namespace aux_sym_9224

theorem alg_hom_iff_of_prime_lem (p : ℕ) [Fact p.Prime] (φ : aux_sym_7387) (v : ℕ → PadicAlgCl p) :
    φ.aux_sym_305 p v ↔ φ.AuxNs1608 (Set.range (algebraMap ℚ_[p] (PadicAlgCl p)))
      (Set.range fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) x) v := by
  induction φ generalizing v with
  | eq a b => rfl
  | base a => rfl
  | int a => rfl
  | not φ ih => exact not_congr (ih v)
  | and φ ψ ih ih' => exact and_congr (ih v) (ih' v)
  | ex φ ih => exact exists_congr fun x => ih _
  | aux_sym_9758 l φ ih => exact ih _

theorem aux_lem_20388 : primeDef_19 := by
  classical
  obtain ⟨aux_sym_3354, h1, h2⟩ := computable_iff_lem_2
  have key : ∀ (p : ℕ) [Fact p.Prime] (φ : aux_sym_7387), (∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (aux_sym_3354 (p, n)).AuxNs1608 P O v) → φ.AuxNs1608 P O fun _ => 0) ↔ φ.aux_sym_305 p fun _ => 0 := by
    intro p _ φ
    rw [alg_hom_iff_of_prime_lem]
    refine ⟨fun h => h _ _ _ ((h2 p _ _ _).2 (alg_hom_of_prime_lem_2 p)), fun h Ω _ P O hm => ?_⟩
    obtain ⟨_, _, _, _, a1, a2⟩ := aux_lem_8118 ((h2 p _ _ _).1 hm)
    obtain ⟨_, _, _, _, aux_sym_8407, aux_sym_6691⟩ := aux_lem_8118 (alg_hom_of_prime_lem_2 p)
    exact (a2 φ).2 ((aux_iff_lem_1410 aux_sym_8407 a1 φ).1 ((aux_sym_6691 φ).1 h))
  have hp : ComputablePred fun x : ℕ × ℕ => x.1.Prime := aux_sym_7783.prime_of_computable_lem Computable.fst
  have re : REPred fun x : ℕ × ℕ => ∃ (_ : Fact x.1.Prime) (φ : aux_sym_7387),
      φ.aux_sym_293 = x.2 ∧ φ.aux_sym_305 x.1 fun _ => 0 :=
    (AuxNs3469.aux_lem_24742 hp.to_re (eq_of_computable_lem h1)).of_eq fun x =>
      ⟨fun ⟨a, φ, b, c⟩ => have : Fact x.1.Prime := ⟨a⟩; ⟨this, φ, b, (key _ φ).1 c⟩,
        fun ⟨a, φ, b, c⟩ => ⟨a.out, φ, b, (key _ φ).2 c⟩⟩
  refine ComputablePred.computable_iff_re_compl_re.2 ⟨re, ?_⟩
  refine (AuxNs3469.aux_lem_18321 hp.not.to_re (AuxNs3469.aux_lem_18321 (aux_sym_7783.aux_lem_18339 aux_eq_lem_12833 Computable.snd).not.to_re
    (AuxNs3469.of_computable_lem_51 re (g := fun x : ℕ × ℕ => (x.1, Nat.pair 3 x.2)) (by fun_prop)))).of_eq fun x => ?_
  constructor
  · rintro (h | h | ⟨_, ψ, b, c⟩) ⟨a, φ, rfl', d⟩
    · exact h a.out
    · exact h ⟨φ, rfl'⟩
    · obtain rfl : ψ = φ.not := aux_injective_lem_237 (by rw [b, ← rfl']; rfl)
      exact c d
  · intro h
    by_cases a : x.1.Prime
    · by_cases b : ∃ φ : aux_sym_7387, φ.aux_sym_293 = x.2
      · obtain ⟨φ, b⟩ := b
        exact Or.inr (Or.inr ⟨⟨a⟩, φ.not, by rw [← b]; rfl, fun c => h ⟨⟨a⟩, φ, b, c⟩⟩)
      · exact Or.inr (Or.inl b)
    · exact Or.inl a

end aux_sym_9224
