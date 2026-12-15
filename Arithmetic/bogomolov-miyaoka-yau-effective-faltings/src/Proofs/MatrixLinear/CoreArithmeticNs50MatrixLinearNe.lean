import Proofs.MatrixLinear.ArtinGaloisNs1648MatrixLinearEq

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V Polynomial IntermediateField IsLocalRing Module ArtinGaloisNs1648

theorem matrix_linear_ne_zero_lem_578 (h : CoreArithmeticStruct182) : IsArtinGaloisPropPred := by
  intro K L _ _ _ _ _ _ W hW f hf
  classical
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, h_le_hyp_498, h_step_hyp_49692, h_step_hyp_4530, -, -⟩ := h.closure K L W hW f hf
  obtain ⟨-, -, -, val_fld_1524, -, val_fld_1694, -, -⟩ := h.closure K L ⊤ (fun _ => trivial) f⁻¹ (ArtinGaloisNs1868.V.MatrixLinearNs398.ConvexMeasureNs1422.mk hf).core_arithmetic_eq_lem_90.tr
  have h_mem_hyp_4386 : ∀ x ∈ tendsto_eq_lem_112 (⊤ : Subring K) f⁻¹, ∃ q : K[X], IsMatrixLinearEqPred782 f⁻¹ x q := fun x hx =>
    (val_fld_1694 x hx).imp fun _ hp => hp.1
  obtain ⟨-, -, β, p, i, hβ, hp, hunit, -⟩ := h.frame K L W hW f hf
  have hb := h.basic K L W hW
  have hfc : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, f ∈ V.V := fun V hV => hV.1
  have h_step_hyp_26672 : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, Transcendental (ResidueField W) (V.zmodZmodDef f) := fun V hV =>
    ((hb.2.2.1 V).2.2.1 f).1 hV
  have h_mem_hyp_276 : ∀ m, ∀ x ∈ CombinatoricsGraphNs172 W f m, x ∈ tendsto_eq_lem_112 W.toSubring f := fun m x hx => by
    refine (h_step_hyp_49692 x).2 ⟨(h_le_hyp_498 x).2 fun Q hQ => ?_, hx.2⟩
    have e := artin_galois_exists_lem_676 linear_recurrence_eq_lem_96 Q
    rw [max_eq_left hQ, WithZero.exp_eq_one] at e
    have := (artin_galois_iff_lem_392.1 hx.1) Q
    rwa [Finsupp.smul_apply, e, smul_zero, WithZero.exp_zero] at this
  have val_fld_2014 : ∀ x ∈ tendsto_eq_lem_112 W.toSubring f, ∀ a, ∃ P : W[X], IsMatrixLinearEqPred782 f (x * β a) (P.map (algebraMap W K)) :=
    fun x hx a => by
      obtain ⟨q, hq, hqW⟩ := h_step_hyp_4530 _ (mul_mem hx (hβ a))
      obtain ⟨P, rfl⟩ := matrix_linear_eq_of_coeff_lem_6 hqW
      exact ⟨P, hq⟩
  have mvpoly_poly_eq_lem_1388 : ∀ a a', ∃ P : W[X], P.map (algebraMap W K) = p a a' := fun a a' => by
    obtain ⟨q, hq, hqW⟩ := h_step_hyp_4530 _ (mul_mem (hβ a) (hβ a'))
    obtain ⟨P, rfl⟩ := matrix_linear_eq_of_coeff_lem_6 hqW
    exact ⟨P, artin_galois_eq_lem_7958 f hf hq (hp a a')⟩
  choose p' hp' using mvpoly_poly_eq_lem_1388
  have matrix_linear_eq_lem_7668 : ∀ a a', IsMatrixLinearEqPred782 f (β a * β a') ((p' a a').map (algebraMap W K)) := fun a a' => (hp' a a').symm ▸ hp a a'
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of p').det.map (algebraMap W K) = p.det := by
    have := RingHom.map_det (mapRingHom (algebraMap W K)) (Matrix.of p')
    rw [coe_mapRingHom] at this
    rw [this]; congr 1; exact Matrix.ext fun a a' => hp' a a'
  have hD : (Matrix.of p').det.map (residue W) ≠ 0 := by
    obtain ⟨c0, -, matrix_eq_lem_2070⟩ := hunit
    intro e
    have e1 := congrArg (fun q => q.coeff i) e
    simp only [coeff_map, coeff_zero] at e1
    have e2 : (((Matrix.of p').det.coeff i : W) : K) = p.det.coeff i := by
      rw [← diff_det_eq_of_matrix_lem_6, coeff_map]; rfl
    have hu : IsUnit ((Matrix.of p').det.coeff i) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨_, matrix_eq_lem_2070⟩, Subtype.ext ?_⟩
      change ((Matrix.of p').det.coeff i : K) * (p.det.coeff i)⁻¹ = 1
      rw [e2, mul_inv_cancel₀ c0]
    exact (IsLocalRing.notMem_maximalIdeal.2 hu) ((IsLocalRing.residue_eq_zero_iff _).1 e1)
  have h_exists_hyp_358 : ∀ a, ∃ c : ℕ, β a ∈ matrixDef_200 (c • (val_iff_lem_160 K f)⁻) := fun a =>
    artin_galois_mem_lem_1124 linear_recurrence_eq_lem_96 ((h_le_hyp_498 _).1 ((h_step_hyp_49692 _).1 (hβ a)).1)
  choose c hc using h_exists_hyp_358
  set C := Finset.univ.sup c
  have hC : ∀ a, β a ∈ matrixDef_200 (C • (val_iff_lem_160 K f)⁻) := fun a => artin_galois_le_lem_3462 (fun P => by
    have h0 := (deg_le_lem_64 (k := K) linear_recurrence_eq_lem_96).tensor_liouville_le_lem_6 P
    have h1 : c a ≤ C := Finset.le_sup (Finset.mem_univ a)
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h0
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) h0) (hc a)
  obtain ⟨n₀, hn₀⟩ := IsMatrixLinearIffPred80 (C := C) (T W f β) (fun n v core_arithmetic_eq_lem_15176 a => nat_deg_le_lem_14 W f β hf val_fld_1524 h_mem_hyp_4386 hC core_arithmetic_eq_lem_15176 a)
    (fun n => core_arithmetic_le_lem_3260 W f β linear_recurrence_eq_lem_96) (fun n v core_arithmetic_eq_lem_15176 => artin_galois_mem_lem_592 W f β linear_recurrence_eq_lem_96 hfc core_arithmetic_eq_lem_15176)
  have polynomial_rings_ne_zero_of_matrix_abs_lem : ∀ n : ℕ, ∃ (r : ℕ) (e : Fin r → L),
      LinearIndependent (ResidueField W) (fun i (V : tot_deg_sum_prod_exists_lem W f) => V.1.zmodZmodDef (e i)) ∧
        ∀ x, ArtinGaloisNs544 W.toSubring e x ↔ x ∈ CombinatoricsGraphNs172 W f n := fun n => by
    obtain ⟨e, -, -, h1, h2⟩ := h.lattice K L W hW f hf (matrixDef_200 (n • (val_iff_lem_160 K f)⁻)) inferInstance
    exact ⟨_, e, h1, fun x => (h2 x).trans (artin_galois_iff_lem_266 W f).symm⟩
  have step : ∀ n, n₀ ≤ n → CombinatoricsGraphNs172 W f (n + 1) ≤ CombinatoricsGraphNs172 W f n ⊔ (CombinatoricsGraphNs172 W f n).map (matrixLinearDef_944 W f) := fun n hn => by
    obtain ⟨r, e, h1, h2⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem (n + 1)
    refine matrix_linear_le_of_lin_indep_submodule_lem_4 h2 (fun x hx => ((artin_galois_iff_lem_266 W f).1 hx).2) h1 fun x hx => ?_
    refine approx β linear_recurrence_eq_lem_96 hfc (fun w hw q hq polynomial_rings_eq_lem_1442 V hV => ?_) (hn₀ n hn) hx (val_fld_2014 x (h_mem_hyp_276 _ x hx))
    exact artin_galois_eq_zero_of_matrix_det_lem_2 β (Matrix.of p') matrix_linear_eq_lem_7668 V (hfc V hV) (h_step_hyp_26672 V hV) hD
      (fun a => ((h_step_hyp_49692 _).1 (hβ a)).2 V hV) (hw V hV) q hq polynomial_rings_eq_lem_1442
  obtain ⟨r, e₀, -, he₀⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem n₀
  refine ⟨Finset.univ.image e₀, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, -, coreArithmeticDef_1900⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    rw [← coreArithmeticDef_1900]
    exact h_mem_hyp_276 n₀ _ ((he₀ (e₀ j)).1 (submodule_iff_lem_164 W e₀ j))
  · obtain ⟨m, hm⟩ := artin_galois_mem_lem_1124 linear_recurrence_eq_lem_96 ((h_le_hyp_498 x).1 ((h_step_hyp_49692 x).1 hx).1)
    refine matrix_linear_mem_of_submodule_lem_78 (CombinatoricsGraphNs172 W f) (fun n => artin_galois_le_lem_2998 W f linear_recurrence_eq_lem_96) step (fun x hx => (he₀ x).2 hx) _ (fun j => ?_) m x
      ((artin_galois_iff_lem_266 W f).2 ⟨hm, ((h_step_hyp_49692 x).1 hx).2⟩)
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem e₀ (Finset.mem_univ j)))

end Arithmetic2.CoreArithmeticNs50
