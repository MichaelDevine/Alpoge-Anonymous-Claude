import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.MatrixLinear.CoreArithmeticNs50MatrixLinearLe
import Proofs.CoreArithmetic.MatrixLinearNs2190MatrixLinearNs2216

namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V IsLocalRing MatrixLinearNs2190 MatrixLinearNs706
open scoped Classical
namespace CoreArithmeticNs2744
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L}
  {d : Derivation K L L} {C : CoreArithmeticNs1746 K L} {f η h_eq_hyp_66 : L}
  [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] (h : CoreArithmeticStruct278) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem sum_eq_lem_936 (hd : d ≠ 0) (hC : SchemesCurvesNs732 d C) (ν : ArtinGaloisNs3152 W f Q) (hν : ν.IsStable) (ht : ν.ConvexMeasureAlgebraNs) :
    ∃ f' η, tot_deg_sum_prod_exists_lem W f' = tot_deg_sum_prod_exists_lem W f ∧ MatrixLinearNs2216 W Q d C f' η := by
  obtain ⟨-, ⟨c, hD, hc⟩, -⟩ := h.artin_galois_iff_of_mvpoly_poly_lem_72 K L W hW f m Q ν ht d C hd hC
  obtain ⟨c', -, hD', hc'⟩ := (h.sections K L W hW f ν.tr).2.2 c c 7
  have deg : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, (c'.E V).degree = 8 * (2 * V.g - 2 + ν.mvpolyPolyDef_276 V) := fun V hf => by
    rw [hc', map_add, map_zsmul, smul_eq_mul, hc V hf]; ring
  obtain ⟨η, f', ν', div, e, e₁, e₂, t, hV⟩ := h.poly_exists_lem_16 K L W hW f m Q ν c' fun V hf => by
    have := hν V hf
    have : 0 ≤ V.g := Int.natCast_nonneg _
    rw [deg V hf]; omega
  obtain ⟨V₀, h_step_hyp_53970⟩ := (h.closure K L W hW f ν.tr).2.1
  have val_fld_3528 : η ≠ 0 := fun z => by simpa [z] using (hV V₀ h_step_hyp_53970).1
  have d0 := schemes_curves_ne_zero_lem_158 hd ν.tr
  refine ⟨f', η * η * d f ^ 16, e, ⟨ν', t, fun V hf => ?_⟩, by simp [val_fld_3528, d0], ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := hν V hf
    have : ν.convexMeasureDef_14 V ≤ ν.mvpolyPolyDef_276 V := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [(hV V hf).2, deg V hf, (core_arithmetic_eq_lem_5568 e₁ e₂ V).1]; omega
  · rw [← div, hD', hD, witt_subspace_ne_zero_lem_262 (mul_ne_zero val_fld_3528 val_fld_3528) (pow_ne_zero _ d0), witt_subspace_ne_zero_lem_262 val_fld_3528 val_fld_3528, ← zpow_natCast, artin_galois_iff_lem_230]
    module
  · rw [mul_div_assoc, ← div_pow, map_mul, map_mul, map_pow, val_eq_lem_16 h hW hd V (e ▸ hf :) hf, (hV V (e ▸ hf)).1]
    simp

theorem core_arithmetic_mem_of_sum_lem (hd : d ≠ 0) (hC : SchemesCurvesNs732 d C) (H : MatrixLinearNs2216 W Q d C f h_eq_hyp_66) (hη : η ∈ matrixDef_200 (16 • (C + ∑ j, IsConvexMeasureExistsPred2 (Q j))))
    (hV : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, ∀ t, ConvexMeasureNs1152 K V.V t → η / d t ^ 16 ∈ V.V) (V : Comp2 L W) (hf : f ∈ V.V) {t : L}
    (ht : ConvexMeasureNs1152 K V.V t) : η / d t ^ 16 ∈ V.V := by
  by_cases c : ConvexMeasureNs1152 K V.V f
  · exact hV V c t ht
  obtain ⟨ν, core_arithmetic_prop_of_prime_lem_8, -⟩ := H.core_arithmetic_prop_of_prime_lem_8
  have ord : ∀ P : CoreArithmeticNs226 K L, P.1 f ≤ 1 → P.nat_deg_exists_lem h_eq_hyp_66 = -(16 • (C + ∑ j, IsConvexMeasureExistsPred2 (Q j))) P := fun P hP => by
    have := DFunLike.congr_fun H.div P
    rw [Finsupp.add_apply, supp_eq_lem_4, Finsupp.smul_apply 2, show (val_iff_lem_160 K f)⁻ P = (val_iff_lem_160 K f P)⁻ from rfl, supp_eq_lem_4,
      negPart_eq_zero.2 ((P.val_eq_zero_lem_16 f).2 hP), smul_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  obtain ⟨c, -, ⟨-, -, le⟩, g, u0, hu, -⟩ :=
    (h.artin_galois_iff_of_mvpoly_poly_lem_72 K L W hW f m Q ν core_arithmetic_prop_of_prime_lem_8 d C hd hC).2.2 16 h_eq_hyp_66 ⟨H.unit, ord⟩ V.V V.above c hf
  obtain ⟨-, -, -, c0, c1, -⟩ := h.closure K L W hW f ν.tr
  have d0 := pow_ne_zero 16 (schemes_curves_ne_zero_lem_158 hd ν.tr)
  have q : η / h_eq_hyp_66 ∈ V.V := artin_galois_le_lem_1992 V.above hf ((c1 _).2 ⟨(c0 _).2 fun P hP => by
    rw [map_div₀, P.sum_eq_zero_lem_206 H.ne, ord P hP, neg_neg, div_le_one₀ WithZero.exp_pos]
    exact hη P, fun V' hV' => by
    rw [← div_div_div_cancel_right₀ d0, ← V'.V.valuation_le_one_iff, map_div₀, H.unit V' hV', div_one,
      V'.V.valuation_le_one_iff]
    exact hV V' hV' f hV'⟩)
  have := log_mem_lem g (h.absDef_38 K L m Q _ c g).2.1 (U := V.V) (fun _ a => le a) (h.derive K L W hW d hd V t ht).2.1
  have := mul_mem (mul_mem q (show _ ∈ V.V from le hu)) (pow_mem this 16)
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := div_ne_zero_iff.1 u0
  rwa [div_pow, div_mul_div_cancel₀ u1, div_mul_div_cancel₀ core_arithmetic_eq_lem_20322] at this

end CoreArithmeticNs2744
open CoreArithmeticNs2744

theorem complex_analytic_prop_lem_44 (h : WittSubspaceStruct32) : MatrixLinearNs2012.CoreArithmeticNs186 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht hs d C hd hC η hη hV V t hm
  have g : CoreArithmeticStruct278 := h.toCoreArithmeticStruct278
  obtain ⟨φ, h_eq_hyp_66, e, H⟩ := sum_eq_lem_936 g hW hd hC ν hs ht
  have hV' : ∀ V ∈ tot_deg_sum_prod_exists_lem W φ, ∀ t, ConvexMeasureNs1152 K V.V t → η / d t ^ 16 ∈ V.V := fun V a t b => by
    rw [e] at a
    have := mul_mem (hV V a) (pow_mem ((V.V.valuation_le_one_iff _).1 (val_eq_lem_16 g hW hd V a b).le) 16)
    rwa [div_pow, div_mul_div_cancel₀ (pow_ne_zero 16 (schemes_curves_ne_zero_lem_158 hd ν.tr))] at this
  rcases V.V.mem_or_inv_mem φ with c | c
  · exact core_arithmetic_mem_of_sum_lem g hW hd hC H hη hV' V c hm
  · obtain ⟨ν', -⟩ := H.core_arithmetic_prop_of_prime_lem_8
    exact core_arithmetic_mem_of_sum_lem g hW hd hC (H.core_arithmetic_eq_lem_90 g hW hd hC) hη ((g.closure K L W hW φ ν'.tr).2.2.1 ▸ hV') V c hm

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
