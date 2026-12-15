import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem valDef_8 : IsMatrixLinearEqPred446 := by
  intro cl hA hm hF L Ω F _ _ _ _ _ _ t ht hg X b S M hM
  refine ⟨(hA.mean L Ω t ht).residue b, fun n v => ?_⟩
  have hz : ∀ v, X.D (M.z v) ^ n ≠ 0 := fun v => zpow_ne_zero _ (hm.vertex L Ω F t ht X b S M hM.pre v).2.2
  have fin : Module.Finite Ω (X.R n 0) := cl.val_fld_3990 Ω F _
  have hV := hM.toCoreArithmeticNs1792
  have matrix_linear_le_lem_2338 : ∀ (c : Ω) q, M.val_le_lem_110 X n v (c • q) = b.1 c * M.val_le_lem_110 X n v q := fun c q => by
    rw [ComplexAnalyticNs64.val_le_lem_110, smul_div_assoc, hV.core_arithmetic_le_lem_834]
    rfl
  have lin : ∀ (r : ℕ) (e : Fin r → F) (c : Fin r → Ω) (c' : Fin r → L), (∀ l, M.val_le_lem_110 X n v (e l) ≤ 1) →
      (∀ l, b.1 (c l - algebraMap L Ω (c' l)) < 1) →
        M.norm_le_lem_972 X n (∑ l, c l • e l) v = ∑ l, c' l • M.norm_le_lem_972 X n (e l) v := by
    intro r e c c' he hc
    have hc1 : ∀ l, M.v v (algebraMap Ω F (c l)) ≤ 1 := fun l => by
      rw [hM.ext, ← sub_add_cancel (c l) (algebraMap L Ω (c' l))]
      exact (Valuation.map_add _ _ _).trans (max_le (hc l).le (b.artin_galois_exists_lem_4 _))
    simp only [ComplexAnalyticNs64.norm_le_lem_972, Finset.sum_div, Algebra.smul_def, mul_div_assoc]
    rw [(hV.sum_eq_lem_1344 _ _ fun l _ => ?_).1]
    · exact Finset.sum_congr rfl fun l _ => by
        rw [hM.zmod_le_lem_74 _ _ _ (hc1 l) (he l), hV.core_arithmetic_eq_lem_18132 (b.artin_galois_exists_lem_4 _) (hc l)]
    · rw [map_mul]
      exact mul_le_one' (hc1 l) (he l)
  refine ⟨?_, matrix_linear_le_lem_2338, fun q hq => (hV.core_arithmetic_iff_lem_1046 hq).symm, fun hn => ?_, fun r e => ⟨fun on => ?_, lin r e⟩⟩
  · have := hM.dim (Pi.single v (X.D (M.z v) ^ n)⁻¹) _ (by simpa using hz v) fin
    convert this using 1
    funext q
    refine le_antisymm ?_ (Finset.sup_le fun i _ => ?_)
    · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ v))
      simp only [Pi.single_eq_same, ComplexAnalyticNs64.val_le_lem_110, div_eq_mul_inv, le_refl]
    · by_cases h : i = v
      · subst h
        simp only [Pi.single_eq_same, ComplexAnalyticNs64.val_le_lem_110, div_eq_mul_inv, le_refl]
      · simp [h]
  · have can := (hF L Ω F t ht hg X b S M hM).2.2.2.1 n hn
    refine ⟨?_, fun q hq => can q hq ▸ Finset.le_sup (f := fun i => M.val_le_lem_110 X n i q) (Finset.mem_univ v)⟩
    obtain ⟨r, e, he, on⟩ := hM.dim (fun i => (X.D (M.z i) ^ n)⁻¹) _
      (fun h => inv_ne_zero (hz v) (congrFun h v)) fin
    refine ⟨r, e, he, fun x => ?_⟩
    rw [can _ (sum_mem fun l _ => Submodule.smul_mem _ _ (he ▸ Submodule.subset_span ⟨l, rfl⟩)), ← on x]
    simp only [ComplexAnalyticNs64.val_le_lem_110, div_eq_mul_inv]
  · rw [Fintype.linearIndependent_iff]
    intro g hg l
    by_contra hl
    rw [← lin r e (fun l => algebraMap L Ω (g l)) g (fun l => (sum_le_lem_1328 on l).le) (fun l => by simp)] at hg
    have h1 : M.val_le_lem_110 X n v (∑ l, algebraMap L Ω (g l) • e l) ≤ 1 := by
      rw [on]
      exact Finset.sup_le fun l _ => b.artin_galois_exists_lem_4 _
    have h2 := sum_le_lem_1456 on (fun l => algebraMap L Ω (g l)) l
    rw [b.core_arithmetic_le_lem_50 hl] at h2
    exact (hV.core_arithmetic_iff_lem_1046 h1).1 (le_antisymm h1 h2) hg

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
