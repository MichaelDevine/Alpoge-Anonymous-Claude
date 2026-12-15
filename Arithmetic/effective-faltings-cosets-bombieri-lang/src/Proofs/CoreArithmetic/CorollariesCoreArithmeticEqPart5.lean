module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart3


@[expose] public section

namespace Corollaries

private theorem core_arithmetic_eq_of_computable_lem_94 (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

private theorem computable_eq_lem_142 {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) {f g : ℕ → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable₂ fun d m => f (A d (g m)) :=
  hf.comp (hA.comp Computable.fst (hg.comp Computable.snd))

theorem computable_eq_lem_524 : IsComputableEqPred42 := by
  intro A hA
  have hs : Computable szpiroIndex := (core_arithmetic_eq_of_computable_lem_94 36 40).of_eq fun _ => rfl
  have hf : Computable abelianHeightsDef_130 := (core_arithmetic_eq_of_computable_lem_94 3 7).of_eq fun _ => rfl
  have h1 : Computable₂ (abelianHeightsDef_796 A) := by
    have := computable_eq_lem_142 hA (core_arithmetic_eq_of_computable_lem_94 7 84) hs
    refine this.of_eq ?_
    intro p
    simp only [abelianHeightsDef_796]
    ring
  have h2 : Computable₂ (szpiroFieldSharpConst A) :=
    computable_eq_lem_142 hA (core_arithmetic_eq_of_computable_lem_94 7 72) hs
  have h3 : Computable₂ (abelianHeightsDef_392 A) := by
    have := computable_eq_lem_142 hA (core_arithmetic_eq_of_computable_lem_94 2 24) hf
    refine this.of_eq ?_
    intro p
    simp only [abelianHeightsDef_392]
    ring
  have h4 : Computable₂ (abelianHeightsDef_710 A) :=
    computable_eq_lem_142 hA (core_arithmetic_eq_of_computable_lem_94 2 15) hf
  refine ⟨h1, h2, h3, h4, ?_⟩
  exact ((core_arithmetic_eq_of_computable_lem_94 7 84).comp (hA.comp Computable.id (Computable.const 40))).of_eq
    fun d => by simp only [id_eq, abelianHeightsDef_520, abelianHeightsDef_796, szpiroIndex]; ring

end Corollaries
