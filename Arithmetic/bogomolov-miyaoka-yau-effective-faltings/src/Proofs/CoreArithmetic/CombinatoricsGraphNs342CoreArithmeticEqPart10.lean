import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_11618 : IsArtinGaloisEqPred1316 := by
  intro G K hA hI hH L Ω F _ _ _ _ _ _ t hB X b S M hM j hj hinv
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV := hM.toCoreArithmeticNs1792
  choose p hp using hinv
  have h_step_hyp_19746 : Function.Injective p := fun i i' h => hM.inj (Valuation.ext fun f => by rw [← hp i, ← hp i', h])
  obtain ⟨I, hπ, -, complex_analytic_eq_lem_858, h_mem_hyp_1504, hlen, hbij, h_step_hyp_30152⟩ := hA L Ω F t hB X b S M hM S M hM j hj.1 hj.2
    (.ofBijective p (Finite.injective_iff_bijective.mp h_step_hyp_19746)) hp
  have core_arithmetic_eq_lem_15176 : ∀ i f, M.v (I.π i) (j.σ f) = M.v i f := by
    rw [hπ]
    exact hp
  obtain ⟨hn, hd⟩ := ((K.skel L S).2.2.2.2.2.2 S I).2 complex_analytic_eq_lem_858
  refine ⟨I.π, .ofBijective _ hbij, fun i => ⟨(hd i).1, core_arithmetic_eq_lem_15176 i⟩, fun β => ⟨rfl, complex_analytic_eq_lem_858 β, ?_⟩⟩
  rintro hβ m m' hm ⟨c, hc0, hc, hg, hle⟩ f
  change 2 * matrixLinearDef_900 (b.1 c) = M.mvpolyPolySuppDef (I.matrix_linear_le_of_matrix_lem_2 β) at hc
  change ArtinGaloisNs1820 b.1 m' (M.par (I.matrix_linear_le_of_matrix_lem_2 β) / _) at hg
  change ∀ a ∈ M.CoreArithmeticNs16 (I.matrix_linear_le_of_matrix_lem_2 β), _ at hle
  have hβ' := (hn β).mpr hβ
  have hv' : ∀ γ f, M.v (I.matrix_linear_le_of_matrix_lem_2 γ).1 (j.σ f) = M.v γ.1 f := fun γ => core_arithmetic_eq_lem_15176 γ.1
  have tr : ∀ x', M.Over x' (I.matrix_linear_le_of_matrix_lem_2 β) → ∃ x, M.Over x β ∧ ∀ a, x'.nat_deg_exists_lem (j.σ a) = x.nat_deg_exists_lem a := by
    intro x' h
    obtain ⟨x, rfl⟩ := (Place.bij_eq_lem_30 j).2 x'
    exact ⟨x, (h_mem_hyp_1504 x β).mp h, fun a => (hC.val_fld_4910 _ _ _ j x a).1⟩
  have hO : ∀ a ∈ M.CoreArithmeticNs16 β, j.σ a ∈ M.CoreArithmeticNs16 (I.matrix_linear_le_of_matrix_lem_2 β) := fun a ha => ⟨fun x' h => by
    obtain ⟨x, hx, e⟩ := tr x' h
    exact (ha.1 x hx).imp (fun h => by rw [h, map_zero]) fun h => e a ▸ h,
    hv' β a ▸ ha.2.1, by rw [← complex_analytic_eq_lem_858, hv']; exact ha.2.2⟩
  have x1 := (K.coord L Ω F t hB X b S M hM (I.matrix_linear_le_of_matrix_lem_2 β)).2.2.1
  have x0 := (K.coord L Ω F t hB X b S M hM β).2.2.1
  have core_arithmetic_le_lem_5742 := (hv' β _).trans x0
  have core_arithmetic_le_lem_5916 := (h_step_hyp_30152 β _ x0.le).trans (hM.par β).2.1
  have core_arithmetic_le_lem_306 : ∀ x', M.Over x' (I.matrix_linear_le_of_matrix_lem_2 β) → x'.nat_deg_exists_lem (j.σ (M.par β)) = 0 := fun x' h => by
    obtain ⟨x, hx, e⟩ := tr x' h
    exact (e _).trans ((K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx)
  have hlen' := hlen β
  generalize I.matrix_linear_le_of_matrix_lem_2 β = γ at *
  have nz : ∀ {a}, M.v γ.1 a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have u1 : M.v γ.1 (j.σ (M.par β) / M.par γ) = 1 := by rw [map_div₀, x1, core_arithmetic_le_lem_5742, div_one]
  have wittMvpolyPolyDef_84 : γ.2.nat_deg_exists_lem (M.red γ.1 (j.σ (M.par β) / M.par γ)) = 0 := by
    rw [hV.core_arithmetic_eq_lem_23342 core_arithmetic_le_lem_5742.le x1, γ.2.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 ((hV.core_arithmetic_iff_lem_1046 core_arithmetic_le_lem_5742.le).mp core_arithmetic_le_lem_5742) ((hV.core_arithmetic_iff_lem_1046 x1.le).mp x1),
      core_arithmetic_le_lem_5916, (hM.par γ).2.1, sub_self]
  have convexMeasureDef_642 := (γ.2.core_arithmetic_iff_lem_16 hC ((hV.core_arithmetic_iff_lem_1046 u1.le).mp u1) (.inr wittMvpolyPolyDef_84.ge)).mpr wittMvpolyPolyDef_84
  have l1 := γ.2.core_arithmetic_eq_lem_11278 hC (a := M.red γ.1 (j.σ (M.par β) / M.par γ)) (.inr wittMvpolyPolyDef_84.ge)
  generalize γ.2.val (M.red γ.1 (j.σ (M.par β) / M.par γ)) = l at convexMeasureDef_642 l1
  have lb := b.core_arithmetic_le_lem_50 (inv_ne_zero convexMeasureDef_642)
  have mvpolyPolyDef_976 : algebraMap L Ω l⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero convexMeasureDef_642)
  have one := K.unit L Ω F t hB X b S M hM γ (algebraMap L Ω l⁻¹ • (j.σ (M.par β) / M.par γ)) (fun x hx => by
    rw [Algebra.smul_def, x.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 mvpolyPolyDef_976, x.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 (nz core_arithmetic_le_lem_5742) (nz x1), core_arithmetic_le_lem_306 x hx,
      (K.clear L Ω F t hB X b S M hM γ).2.1 hβ' x hx, sub_self])
    (by rw [hV.core_arithmetic_le_lem_834, lb, u1, one_mul]) (by
      have := γ.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 (γ.2.artin_galois_eq_lem_1500 hC.val_fld_270 l⁻¹) l1
      rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ convexMeasureDef_642, map_one, ← hV.core_arithmetic_eq_lem_22518 lb.le u1.le] at this)
  have sum_ne_zero_of_abs_lem := (hI L Ω F t hB X b S M hM γ c m' hc0 ((hH L Ω F t hB X b S M hM γ hβ').2.1 c hc0 hc) ⟨hg, hle⟩).1 _
    one.core_arithmetic_iff_lem_306
  rw [γ.2.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (c := 1) (by simpa using (one.2 γ (.inl rfl)).2),
    map_one, map_one] at sum_ne_zero_of_abs_lem
  have g1 := (hg.tensor_liouville_prop_lem_4 (z' := algebraMap L Ω l⁻¹ • (j.σ (M.par β) / M.par γ) * (M.par γ / algebraMap Ω F c)) (by
    rw [← sub_one_mul, map_mul, hg.combinatorics_graph_eq_lem_6374, mul_one]
    exact sum_ne_zero_of_abs_lem)).schemes_curves_eq_lem_8 (e := (algebraMap L Ω l⁻¹)⁻¹) (by rw [map_inv₀, lb, inv_one])
  rw [smul_mul_assoc, inv_smul_smul₀ mvpolyPolyDef_976, div_mul_div_cancel₀ (nz x1)] at g1
  obtain ⟨c', rfl⟩ := j.τ.surjective c
  rw [(hH L Ω F t hB X b S M hM β hβ).2.2.1 m (m'.comap j.σ.toRingHom) hm
    ⟨c', fun h => hc0 (by rw [h, map_zero]), by rw [← hj.2, hc, hlen'], fun e => ?_, fun a ha => hle _ (hO a ha)⟩]
  · rfl
  · have := g1 (j.τ e)
    rwa [hj.2, ← j.comm, ← j.comm, ← map_div₀, ← map_sub] at this

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
