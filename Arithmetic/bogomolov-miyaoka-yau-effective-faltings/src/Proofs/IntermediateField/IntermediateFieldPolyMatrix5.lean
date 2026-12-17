import Proofs.IntermediateField.IntermediateFieldPolySubmoduleEq5

noncomputable section
namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V Polynomial IntermediateField IsLocalRing Module AuxNs3682

theorem aux_lem_22476 (h : AuxStruct138) : auxDef_68 := by
  intro K L _ _ _ _ _ _ W hW f hf
  classical
  have aux_sym_1305 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, h_step_1769, h_step_43995, h_step_3978, -, -⟩ := h.closure K L W hW f hf
  obtain ⟨-, -, -, aux_sym_2708, -, aux_sym_2979, -, -⟩ := h.closure K L ⊤ (fun _ => trivial) f⁻¹ (aux_sym_6463.V.IntermediateFieldValuationNs10.AuxNs4528.mk hf).aux_decl_130.tr
  have h_step_56195 : ∀ x ∈ aux_sym_2147 (⊤ : Subring K) f⁻¹, ∃ q : K[X], polyTraceAevalDef f⁻¹ x q := fun x hx =>
    (aux_sym_2979 x hx).imp fun _ hp => hp.1
  obtain ⟨-, -, β, p, i, hβ, hp, hunit, -⟩ := h.frame K L W hW f hf
  have hb := h.basic K L W hW
  have hfc : ∀ V ∈ aux_decl_481 W f, f ∈ V.V := fun V hV => hV.1
  have h_step_23599 : ∀ V ∈ aux_decl_481 W f, Transcendental (ResidueField W) (V.aux_sym_27 f) := fun V hV =>
    ((hb.2.2.1 V).2.2.1 f).1 hV
  have h_step_2906 : ∀ m, ∀ x ∈ aux_sym_1595 W f m, x ∈ aux_sym_2147 W.toSubring f := fun m x hx => by
    refine (h_step_43995 x).2 ⟨(h_step_1769 x).2 fun Q hQ => ?_, hx.2⟩
    have e := exp_eq_lem_74 aux_sym_1305 Q
    rw [max_eq_left hQ, WithZero.exp_eq_one] at e
    have := (exp_iff_lem_10.1 hx.1) Q
    rwa [Finsupp.smul_apply, e, smul_zero, WithZero.exp_zero] at this
  have h_step_15908 : ∀ x ∈ aux_sym_2147 W.toSubring f, ∀ a, ∃ P : W[X], polyTraceAevalDef f (x * β a) (P.map (algebraMap W K)) :=
    fun x hx a => by
      obtain ⟨q, hq, hqW⟩ := h_step_3978 _ (mul_mem hx (hβ a))
      obtain ⟨P, rfl⟩ := poly_alg_hom_eq_of_coeff_lem hqW
      exact ⟨P, hq⟩
  have aux_sym_5871 : ∀ a a', ∃ P : W[X], P.map (algebraMap W K) = p a a' := fun a a' => by
    obtain ⟨q, hq, hqW⟩ := h_step_3978 _ (mul_mem (hβ a) (hβ a'))
    obtain ⟨P, rfl⟩ := poly_alg_hom_eq_of_coeff_lem hqW
    exact ⟨P, eq_of_poly_lem_232 f hf hq (hp a a')⟩
  choose p' hp' using aux_sym_5871
  have aux_sym_6094 : ∀ a a', polyTraceAevalDef f (β a * β a') ((p' a a').map (algebraMap W K)) := fun a a' => (hp' a a').symm ▸ hp a a'
  have aux_sym_6395 : (Matrix.of p').det.map (algebraMap W K) = p.det := by
    have := RingHom.map_det (mapRingHom (algebraMap W K)) (Matrix.of p')
    rw [coe_mapRingHom] at this
    rw [this]; congr 1; exact Matrix.ext fun a a' => hp' a a'
  have hD : (Matrix.of p').det.map (residue W) ≠ 0 := by
    obtain ⟨c0, -, aux_sym_7539⟩ := hunit
    intro e
    have e1 := congrArg (fun q => q.coeff i) e
    simp only [coeff_map, coeff_zero] at e1
    have e2 : (((Matrix.of p').det.coeff i : W) : K) = p.det.coeff i := by
      rw [← aux_sym_6395, coeff_map]; rfl
    have hu : IsUnit ((Matrix.of p').det.coeff i) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨_, aux_sym_7539⟩, Subtype.ext ?_⟩
      change ((Matrix.of p').det.coeff i : K) * (p.det.coeff i)⁻¹ = 1
      rw [e2, mul_inv_cancel₀ c0]
    exact (IsLocalRing.notMem_maximalIdeal.2 hu) ((IsLocalRing.residue_eq_zero_iff _).1 e1)
  have h_step_44777 : ∀ a, ∃ c : ℕ, β a ∈ aux_sym_2217 (c • (aux_sym_3308 K f)⁻) := fun a =>
    aux_mem_lem_2206 aux_sym_1305 ((h_step_1769 _).1 ((h_step_43995 _).1 (hβ a)).1)
  choose c hc using h_step_44777
  set C := Finset.univ.sup c
  have hC : ∀ a, β a ∈ aux_sym_2217 (C • (aux_sym_3308 K f)⁻) := fun a => aux_le_lem_9854 (fun P => by
    have h0 := (aux_lem_26630 (k := K) aux_sym_1305).aux_sym_189 P
    have h1 : c a ≤ C := Finset.le_sup (Finset.mem_univ a)
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h0
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) h0) (hc a)
  obtain ⟨n₀, hn₀⟩ := aux_sym_6678 (C := C) (T W f β) (fun n v aux_sym_6589 a => aux_sym_1176 W f β hf aux_sym_2708 h_step_56195 hC aux_sym_6589 a)
    (fun n => aux_le_lem_5015 W f β aux_sym_1305) (fun n v aux_sym_6589 => aux_mem_lem_1199 W f β aux_sym_1305 hfc aux_sym_6589)
  have aux_sym_5846 : ∀ n : ℕ, ∃ (r : ℕ) (e : Fin r → L),
      LinearIndependent (ResidueField W) (fun i (V : aux_decl_481 W f) => V.1.aux_sym_27 (e i)) ∧
        ∀ x, AuxNs1362 W.toSubring e x ↔ x ∈ aux_sym_1595 W f n := fun n => by
    obtain ⟨e, -, -, h1, h2⟩ := h.lattice K L W hW f hf (aux_sym_2217 (n • (aux_sym_3308 K f)⁻)) inferInstance
    exact ⟨_, e, h1, fun x => (h2 x).trans (aux_iff_lem_733 W f).symm⟩
  have step : ∀ n, n₀ ≤ n → aux_sym_1595 W f (n + 1) ≤ aux_sym_1595 W f n ⊔ (aux_sym_1595 W f n).map (linearMapDef_81 W f) := fun n hn => by
    obtain ⟨r, e, h1, h2⟩ := aux_sym_5846 (n + 1)
    refine le_of_submodule_lin_indep_lem_3 h2 (fun x hx => ((aux_iff_lem_733 W f).1 hx).2) h1 fun x hx => ?_
    refine approx β aux_sym_1305 hfc (fun w hw q hq aux_sym_2439 V hV => ?_) (hn₀ n hn) hx (h_step_15908 x (h_step_2906 _ x hx))
    exact eq_zero_of_poly_matrix_lem_4 β (Matrix.of p') aux_sym_6094 V (hfc V hV) (h_step_23599 V hV) hD
      (fun a => ((h_step_43995 _).1 (hβ a)).2 V hV) (hw V hV) q hq aux_sym_2439
  obtain ⟨r, e₀, -, he₀⟩ := aux_sym_5846 n₀
  refine ⟨Finset.univ.image e₀, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, -, aux_sym_7117⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    rw [← aux_sym_7117]
    exact h_step_2906 n₀ _ ((he₀ (e₀ j)).1 (aux_lem_26047 W e₀ j))
  · obtain ⟨m, hm⟩ := aux_mem_lem_2206 aux_sym_1305 ((h_step_1769 x).1 ((h_step_43995 x).1 hx).1)
    refine mem_of_submodule_lem_40 (aux_sym_1595 W f) (fun n => aux_sym_8777 W f aux_sym_1305) step (fun x hx => (he₀ x).2 hx) _ (fun j => ?_) m x
      ((aux_iff_lem_733 W f).2 ⟨hm, ((h_step_43995 x).1 hx).2⟩)
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem e₀ (Finset.mem_univ j)))

end aux_sym_5167.AuxNs99
