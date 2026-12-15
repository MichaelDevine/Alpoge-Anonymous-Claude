module
public import Proofs.MatrixLinear.MatrixLinearNs24LinIndepStruct12

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

private theorem CoreArithmeticNs1076.core_arithmetic_eq_zero_lem_12 {p : ℕ} {B A : Type} [CommRing B] [CommRing A]
    {ρ : B →+* A} {h : B → A} (hh : CoreArithmeticNs1076 p ρ 0 h) (n : ℤ) : h n = 0 := by
  let G : B →+ A := AddMonoidHom.mk' h fun a b => by simp [hh.map_add]
  have : G.comp (Int.castAddHom B) = 0 := AddMonoidHom.ext_int (by simpa [G] using hh.matrix_eq_lem)
  simpa [G] using DFunLike.congr_fun this n

theorem core_arithmetic_eq_lem_3998 : IsMatrixLinearEqPred2028 := by
  intro hTK p _ B R σ _ _ _ _ _ f W F π δ hδ
  have hp := (Fact.out : p.Prime).ne_zero
  have core_arithmetic_le_lem_6836 : ∀ i, CoreArithmeticNs1076 p π 0 (F.schemesCurvesDef_286 p π i) := fun i => core_arithmetic_eq_of_prime_lem_30 π (F.part i)
  refine ⟨?_, core_arithmetic_le_lem_6836, fun j => ?_, fun i j => ?_, fun A _ _ x ε δ' prop_fld_1140 b => ?_⟩
  · convert (hδ.sum_mem_lem_8 (π W ^ p)).core_arithmetic_prop_lem_12
      (CoreArithmeticNs1076.core_arithmetic_prop_lem_8 Finset.univ (fun i => δ (f i)) 0 _ fun i _ => core_arithmetic_le_lem_6836 i) using 1
    · simp
    · rfl
  · simp [SchemesCurvesNs160.sumDef_594, SchemesCurvesNs160.schemesCurvesDef_286, F.prop_fld_942, apply_ite, zero_pow hp, mul_comm]
  · simp only [SchemesCurvesNs160.schemesCurvesDef_286, F.prop_fld_942]
    split_ifs <;> simp [zero_pow hp]
  · have hh := prop_fld_1140.core_arithmetic_prop_lem_12 ((hδ.map x).sum_mem_lem_8 ε)
    rw [map_one, mul_one, sub_self] at hh
    obtain ⟨Λ, hΛ, h_le_hyp_14610⟩ := hTK p ℤ B A (x.comp π) _ hh fun n => hh.core_arithmetic_eq_zero_lem_12 n
    have key := congrArg Λ (F.expand b)
    simp only [map_sum, hΛ, h_le_hyp_14610, RingHom.comp_apply] at key
    have hsum : ∑ i, x (π (F.part i b)) ^ p * (δ' (f i) - ε * x (δ (f i))) =
        ∑ i, δ' (f i) * x (π (F.part i b)) ^ p - ε * ∑ i, x (δ (f i)) * x (π (F.part i b)) ^ p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [SchemesCurvesNs160.sumDef_594, SchemesCurvesNs160.schemesCurvesDef_286, map_sub, map_mul, map_pow, map_sum]
    linear_combination key + hsum

end Arithmetic2.AbelianHeights.MatrixLinearNs24
