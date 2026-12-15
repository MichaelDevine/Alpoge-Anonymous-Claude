import Proofs.CoreArithmetic.SmoothCurvePolyFinrankProd
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct470

noncomputable section
namespace Arithmetic2.SmoothCurve
open Module NumberField

def absDef_102 : AbelianHeightsStruct198 := fun _ _ _ P => sInf {h | P.PolyFinrankProdStruct h}

def IsCoreArithmeticLePred164 : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → IsAbsExistsPred194 γ n absDef_102

def IsFinrankLePred78 (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F),
  finrank ℚ F ≤ s → 2 < 2 * P.C.genus + P.degree_2 → P.C.genus + P.degree_2 ≤ s →
    absDef_102 F P ≤ (1 + 1 / (s + 1)) * P.conductor_2 + G s

theorem core_arithmetic_eq_lem_16326 (abelian_heights_prop_of_ideal_prime_lem_4 : IsCoreArithmeticLePred448) (matrix_linear_eq_lem_10600 : IsCoreArithmeticLtPred32) : IsCoreArithmeticLePred164 := by
  intro γ n hn hyp Φ
  obtain ⟨c, hc⟩ := abelian_heights_prop_of_ideal_prime_lem_4 γ (n - 1) (by omega) Φ.toAbelianHeightsNs544 _ _ _ _ _ Φ.core_arithmetic_eq_lem_17060 Φ.pos Φ.presentation
  obtain ⟨c', hc'⟩ := matrix_linear_eq_lem_10600 γ (n - 1) (by omega) Φ.toAbelianHeightsNs544 _ _ _ _ _ Φ.core_arithmetic_eq_lem_17060 Φ.pos Φ.presentation
  refine ⟨max c c', fun F _ _ P w gen hw => ?_⟩
  have low : w - c ∈ lowerBounds {h | P.PolyFinrankProdStruct h} := fun h hh => sub_le_iff_le_add.2 (hc F P w gen hw h hh)
  have h₁ : absDef_102 F P ≤ w + c' := csInf_le ⟨_, low⟩ (hc' F P w gen hw)
  have h₂ : w - c ≤ absDef_102 F P := le_csInf ⟨_, hc' F P w gen hw⟩ low
  exact abs_le.2 ⟨by linarith [le_max_left c c'], by linarith [le_max_right c c']⟩

theorem core_arithmetic_prop_lem_1974 {G : ℕ → ℕ} (all : CompleteVarieties) (abelian_heights_prop_of_ideal_prime_lem_4 : IsCoreArithmeticLePred448) (matrix_linear_eq_lem_10600 : DiscMordell G) :
    IsFinrankLePred78 G := by
  intro s F _ _ P deg hyp le
  obtain ⟨N, Φ, hΦ⟩ := all _ _ hyp
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := abelian_heights_prop_of_ideal_prime_lem_4 _ _ hyp (Φ i).toAbelianHeightsNs544 _ _ _ _ _ (Φ i).core_arithmetic_eq_lem_17060 (Φ i).pos (Φ i).presentation
  exact csInf_le ⟨w - c, fun h hh => sub_le_iff_le_add.2 (hc F P w rfl hw h hh)⟩ (matrix_linear_eq_lem_10600 s F P deg le)

end Arithmetic2.SmoothCurve
