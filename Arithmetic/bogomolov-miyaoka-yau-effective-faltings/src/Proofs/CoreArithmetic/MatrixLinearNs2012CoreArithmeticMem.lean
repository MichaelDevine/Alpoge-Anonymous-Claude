import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V WithZero SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12 SchemesCurvesNs522
open scoped Classical

namespace CoreArithmeticNs2952
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem core_arithmetic_mem_lem_34 (U : ValuationSubring L) {γ : L} (h : γ ≠ 0) (κ : L) : κ / γ ∈ U ↔ U.valuation κ ≤ U.valuation γ := by
  rw [← U.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]

theorem matrix_linear_eq_lem_192 (U : ValuationSubring L) {η κ γ : L} (n : ℕ) (h : κ ≠ 0) (a : η / κ ^ n ∈ U) (b : κ / γ ∈ U) :
    η / γ ^ n ∈ U := by
  have : η / γ ^ n = η / κ ^ n * (κ / γ) ^ n := by
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ h)]
  exact this ▸ mul_mem a (pow_mem b n)

theorem abs_exists_of_inj_sum_lem [IsAlgClosed K] [CoreArithmeticNs2252 K L] {Φ : CoreArithmeticStruct470} {d : Derivation K L L} {S : SchemesCurvesNs40 Φ d} {m : ℕ}
    {y : Fin m → CoreArithmeticNs226 K L} (hy : Function.Injective y) (low : AbelianHeightsNs112 S y) (d0 : d ≠ 0) {C : CoreArithmeticNs1746 K L} (hC : SchemesCurvesNs732 d C)
    {n : ℕ} {η : L} (hη : η ∈ matrixDef_200 (n • (C + ∑ j, IsConvexMeasureExistsPred2 (y j)))) (P : CoreArithmeticNs226 K L) :
    ∃ κ ≠ 0, CoreArithmeticModelNs2 S {z | P.1 z ≤ 1} κ ∧ P.1 (η / κ ^ n) ≤ 1 := by
  obtain ⟨u1, core_arithmetic_eq_lem_20322, u0⟩ := P.artin_galois_ne_zero_lem_570
  have du := (schemes_curves_ne_zero_lem_194 d0 P core_arithmetic_eq_lem_20322).1
  have e : P.1 (d P.u) = exp (C P) := by rw [hC P, P.sum_eq_zero_lem_206 du]
  have key : ∀ κ ≠ 0, P.1 κ = exp ((C + ∑ j, IsConvexMeasureExistsPred2 (y j)) P) → P.1 (η / κ ^ n) ≤ 1 := fun κ linear_recurrence_eq_lem_476 hk => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 linear_recurrence_eq_lem_476)) _), hk, ← exp_nsmul]
    exact artin_galois_iff_lem_392.1 hη P
  by_cases hP : P ∈ Set.range y
  · obtain ⟨j, rfl⟩ := hP
    refine ⟨_, div_ne_zero du u0, low.2 j _, key _ (div_ne_zero du u0) ?_⟩
    rw [map_div₀, e, u1, ← exp_sub, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_single j (fun i _ ne => Finsupp.single_eq_of_ne (hy.ne ne).symm) (by simp)]
    simp
  · refine ⟨_, du, low.1 P _ (by rw [u1, ← exp_zero, exp_le_exp]; omega), key _ du ?_⟩
    rw [e, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun c => hP ⟨i, c.symm⟩, add_zero]

end CoreArithmeticNs2952
open CoreArithmeticNs2952

theorem abelian_heights_eq_lem_896 (h : WittSubspaceStruct58) : MatrixLinearNs2012.MatrixLinearNs1690 := by
  intro K L _ _ _ _ _ _ W hW Φ d S m x y ap hg low
  obtain ⟨matrixLinearDef_184, hs⟩ := (h.basic K L W hW).2.2.2.2 x
  have rat : ∀ V : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ V) → WittSubspaceNs42 V := fun V hV q => by
    rw [← map_ratCast (algebraMap K L)]
    exact hV _ (hW q)
  have hU : WittSubspaceNs42 (SchemesCurvesStruct118 W x) := rat _ fun a => (matrixLinearDef_184 a).2
  obtain ⟨s, γ, sU, ⟨x₀, m₀, d₀⟩, lw⟩ := h.val_fld_1886 K L Φ d S _ hU
  have d0 : d ≠ 0 := fun e => d₀ (by simp [e])
  obtain ⟨C, hC⟩ := schemes_curves_exists_lem_208 d0
  obtain ⟨Δ, good, wi, η, hη, one, all⟩ := h.val_fld_2356 K L W hW m x y d C ap hg d0 hC
  refine ⟨Δ, good, wi, ?_⟩
  have h_det_ne_zero_hyp_26 : γ ≠ 0 := (lw _ hU sU).1.1
  have sum_eq_lem_1098 : {z | x.1 z ≤ 1 ∧ x.ev z ∈ (W : Set K)} = (SchemesCurvesStruct118 W x : Set L) := Set.ext fun z => (hs z).2.1.symm
  have main : η / γ ^ 16 ∈ SchemesCurvesStruct118 W x := by
    refine h.val_fld_3486 K L W hW _ s _ matrixLinearDef_184 sU ⟨x₀, m₀, artin_galois_iff_lem_116.2 ?_⟩ (fun O o schemesCurvesDef_228 => ?_) fun V sV t mt mv => ?_
    · rintro ⟨c, rfl⟩
      exact d₀ (d.map_algebraMap c)
    · by_cases top : O = ⊤
      · exact top ▸ ValuationSubring.mem_top _
      obtain ⟨P, hP⟩ := coeff_exists_of_nat_deg_lem_2 O top o
      obtain ⟨κ, linear_recurrence_eq_lem_476, un, le⟩ := abs_exists_of_inj_sum_lem ap.2 low d0 hC hη P
      have matrix_linear_le_lem_604 : {z | P.1 z ≤ 1} = (O : Set L) := Set.ext fun z => (hP z).symm
      exact matrix_linear_eq_lem_192 O 16 linear_recurrence_eq_lem_476 ((hP _).2 le) ((core_arithmetic_mem_lem_34 O h_det_ne_zero_hyp_26 κ).2
        ((h.val_fld_2266 K L Φ d S O γ κ (lw O (rat O fun a _ => o a) schemesCurvesDef_228).1).1 (matrix_linear_le_lem_604 ▸ un)))
    · exact matrix_linear_eq_lem_192 V.V 16 (h.derive K L W hW d d0 V t mv).1 (all V t mv)
        ((core_arithmetic_mem_lem_34 _ h_det_ne_zero_hyp_26 _).2 ((lw _ (rat _ fun a => (V.above a).2) sV).2 t mt))
  rw [MatrixLinearNs364, sum_eq_lem_1098, h.val_fld_2266 K L Φ d S _ γ _ (lw _ hU sU).1,
    ← pow_le_pow_iff_left₀ zero_le zero_le (by omega : 16 ≠ 0), ← map_pow, ← map_pow _ γ]
  rw [map_div₀] at one
  rw [← eq_of_div_eq_one one]
  exact (core_arithmetic_mem_lem_34 _ (pow_ne_zero _ h_det_ne_zero_hyp_26) _).1 main

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
