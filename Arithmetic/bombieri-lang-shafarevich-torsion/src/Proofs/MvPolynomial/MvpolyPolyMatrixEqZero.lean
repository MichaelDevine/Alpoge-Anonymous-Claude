import Proofs.MvPolynomial.MvpolyPolyMatrix47
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.AuxNs3998.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 aux_sym_7939)
open scoped Classical
open AuxNs (aux_sym_377 aux_sym_9762)
theorem star {e : ℕ} (ψ : aux_sym_10004.aux_sym_328 aux_sym_7787 1 e) (e0 : 0 < e) : ∃ φ : Φ →ₐ[aux_sym_7787] Φ, (∀ u, aux_sym_377 aux_sym_7787 (φ u) = e * aux_sym_377 aux_sym_7787 u) ∧
    ∃ c ≠ 0, ∀ (G : aux_sym_7951 aux_sym_7787 1) d, G.IsHomogeneous d → φ (aeval aux_decl_268 G) = c ^ d * aeval aux_decl_268 (bind₁ ψ.F G) := by
  have h := aeval_eq_of_eval_lem ψ.hom (toD ψ e0).aux_sym_8135
  have n : aeval aux_decl_268 (ψ.F 1) ≠ 0 := fun z => ψ.aux_ne_zero_lem_431 e0 (X_ne_zero 1) ((bind₁_X_right _ _).trans (eq_zero_of_aeval_lem_4 (ψ.hom 1) z))
  obtain ⟨s, hs⟩ : ∃ s, ((aeval aux_decl_268 (ψ.F 1))⁻¹ • fun i => aeval aux_decl_268 (ψ.F i)) = ![s, 1] :=
    ⟨_, funext fun i => by fin_cases i; exacts [rfl, inv_mul_cancel₀ n]⟩
  rw [← AuxNs.aux_eq_lem_14797 _ (inv_ne_zero n), hs] at h
  have t : Transcendental aux_sym_7787 s := AuxNs.aux_iff_lem_63.2 fun c z => by
    rw [z, aux_sym_4050, alg_hom_eq_zero_lem_25] at h
    exact (mul_pos (Nat.cast_pos.2 e0) aux_lt_lem_568).ne h
  obtain ⟨φ, hφ⟩ : ∃ φ : Φ →ₐ[aux_sym_7787] Φ, φ RatFunc.X = s := ⟨IsFractionRing.liftAlgHom (g := Polynomial.aeval s)
    (transcendental_iff_injective.1 t), by rw [← RatFunc.algebraMap_X]; simp [-RatFunc.algebraMap_X]⟩
  have k : ∀ u, (fun i => φ (![u, 1] i)) = ![φ u, 1] := fun u => funext fun i => by fin_cases i <;> simp
  have aux_sym_5270 : (fun i => φ (aux_decl_268 i)) = ![s, 1] := hφ ▸ k _
  have r := mul_right_cancel₀ aux_lt_lem_568.ne' ((AuxNs.aux_eq_lem_6672 φ aux_decl_268).symm.trans (aux_sym_5270 ▸ h))
  refine ⟨φ, fun u => ?_, _, inv_ne_zero n, fun G d g => ?_⟩
  · have := AuxNs.aux_eq_lem_6672 φ ![u, 1]
    rw [k, aux_sym_4050, aux_sym_4050, r] at this
    exact_mod_cast this
  · rw [AuxNs.aeval_eq_of_mvpoly_alg_hom_lem_9, aux_sym_5270, ← hs, AuxNs.aeval_eq_lem_68 g, aeval_bind₁]
theorem lin_indep_finset_eq_zero_lem (r : ℕ) (hr : 0 < r) : ∃ K : ℕ, ∀ (G : Fin (r + 1) → aux_sym_7951 aux_sym_7787 1) (D : ℕ) (T : Finset aux_sym_918),
    (∀ i, (G i).IsHomogeneous D) → ∑ i, aeval aux_decl_268 (G i) = 0 → LinearIndependent aux_sym_7787 (fun i : Fin r => aeval aux_decl_268 (G i.succ)) →
    (∀ i (a : aux_sym_918), eval a.rep (G i) = 0 → a ∈ T) → ∀ i, aux_sym_377 aux_sym_7787 (aeval aux_decl_268 (G i) / aeval aux_decl_268 (G 0)) ≤ K * (T.card + 1) := by
  refine ⟨r.choose 2 * ((AuxNs.ht aux_sym_7787 aux_decl_268).natAbs + (AuxNs.aux_sym_4076 aux_sym_7787 Φ).natAbs), fun G D T h s l z i => ?_⟩
  have hL := IsHomogeneous.prod T (fun a => aux_sym_378 a.rep) (fun _ => 1) fun a _ => aux_sym_6770 _
  rw [← Finset.card_eq_sum_ones] at hL
  have h_step_43083 := mt (eq_zero_of_aeval_lem_4 hL) (Finset.prod_ne_zero_iff.2 fun a _ z => aux_lem_3143 (u := 0) a.rep_nonzero (by simp [z, auxDef_9118]))
  have c := AuxNs.card_le_of_finset_aeval_lem hL h_step_43083 (AuxNs.of_aeval_lem_16 hL h_step_43083).toFinset fun v aux_sym_6589 => (AuxNs.of_aeval_lem_16 hL h_step_43083).mem_toFinset.1 aux_sym_6589
  have := (AuxNs.aux_le_lem_6376 (k := aux_sym_7787) _ i 0).trans (AuxNs.card_le_of_lin_indep_finset_lem (fun i => aeval aux_decl_268 (G i)) 1 hr
    (fun _ => one_ne_zero) (by simpa using s) l (AuxNs.of_aeval_lem_16 hL h_step_43083).toFinset fun v aux_sym_6589 => by
      obtain ⟨x, hx⟩ := v.aux_lem_30106 aux_ne_zero_lem_189
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep aux_sym_7787 x hx.1
      have k : ∀ i, v.aux_sym_61 (aeval aux_decl_268 (G i)) = D * v.aux_decl_853 aux_decl_268 := fun i => by
        have a : ¬ v.aux_sym_10637 (aeval aux_decl_268 (G i)) (D * v.aux_decl_853 aux_decl_268 + 1) := fun a => aux_sym_6589 ((AuxNs.of_aeval_lem_16 hL h_step_43083).mem_toFinset.2
          ((hx.aux_iff_lem_1017 hL).2 ((map_prod _ _ _).trans (Finset.prod_eq_zero (z i (.mk aux_sym_7787 x hx.1) (by
            rw [← hu, Units.smul_def, eval_lem (h i), (hx.aux_iff_lem_1017 (h i)).1 ((aux_sym_9762.aux_iff_lem_1017 (h i)).2 a), mul_zero]))
            ((aux_iff_lem_606 (Projectivization.rep_nonzero _) hx.1).2 (Projectivization.mk_rep _).symm)))))
        have b := (aux_sym_9762.aux_iff_lem_1017 (h i)).1 (v.aux_lem_30857 aux_decl_268 _)
        rw [aux_sym_9762.aux_sym_6017, not_or] at a
        have := (v.aux_iff_lem_29 a.1).1 b
        omega
      exact fun i j => (k i).trans (k j).symm)
  zify
  refine this.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  nlinarith [abs_of_pos aux_lt_lem_568, neg_abs_le (AuxNs.aux_sym_4076 aux_sym_7787 Φ), abs_nonneg (AuxNs.aux_sym_4076 aux_sym_7787 Φ), aux_lt_lem_568, Nat.cast_nonneg (α := ℤ) T.card]

end aux_sym_10004.AuxNs3998.U
