import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly4
import Proofs.Weierstrass.WeierstrassDerivationMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.WeierstrassMvpolyNs

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z

noncomputable section

def linearMapComplexFinsetDef (J : Finset (Fin 4)) : auxDef_222 J ≃ₗ[ℂ] (J → ℂ) where
  toFun v := fun i => (v : Fin 4 → ℂ) i
  invFun g := ⟨fun i => if h : i ∈ J then g ⟨i, h⟩ else 0, fun i hi => dif_neg hi⟩
  map_add' v w := rfl
  map_smul' c v := rfl
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, v.2 i hi]
  right_inv g := by
    funext i
    simp [i.2]

theorem finrank_complex_eq_of_finset_lem (J : Finset (Fin 4)) : Module.finrank ℂ (auxDef_222 J) = J.card := by
  rw [(linearMapComplexFinsetDef J).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem finrank_lin_indep_le_of_submodule_lem (J : Finset (Fin 4)) (P : Submodule ℂ (Fin 4 → ℂ)) (hP : P ≤ auxDef_222 J) :
    ∃ u : Fin J.card → Fin 4 → ℂ, Module.finrank ℂ P ≤ J.card ∧ LinearIndependent ℂ u ∧
      (∀ j, u j ∈ auxDef_222 J) ∧ ∀ j : Fin J.card, (j : ℕ) < Module.finrank ℂ P → u j ∈ P := by
  set P' : Submodule ℂ (auxDef_222 J) := P.comap (auxDef_222 J).subtype with hP'
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P'
  have ha : Module.finrank ℂ P' = Module.finrank ℂ P :=
    (Submodule.comapSubtypeEquivOfLe hP).finrank_eq
  let aux_sym_9583 := Module.finBasis ℂ P'
  let bQ := Module.finBasis ℂ Q
  let B := (aux_sym_9583.prod bQ).map (Submodule.prodEquivOfIsCompl P' Q hQ)
  have hab : Module.finrank ℂ P' + Module.finrank ℂ Q = J.card := by
    rw [← finrank_complex_eq_of_finset_lem J, Module.finrank_eq_card_basis B]
    simp
  let B' := B.reindex (finSumFinEquiv.trans (finCongr hab))
  refine ⟨fun j => ((B' j : auxDef_222 J) : Fin 4 → ℂ), ?_, ?_, fun j => (B' j).2, ?_⟩
  · rw [← ha, ← hab]
    exact Nat.le_add_right _ _
  · exact B'.linearIndependent.map' (auxDef_222 J).subtype (Submodule.ker_subtype _)
  · intro j hj
    rw [← ha] at hj
    have hj' : (finSumFinEquiv.trans (finCongr hab)).symm j = Sum.inl ⟨j, hj⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      simp
    have hmem : (B' j : auxDef_222 J) ∈ P' := by
      simp only [B', Module.Basis.reindex_apply, hj', B, Module.Basis.map_apply, Module.Basis.prod_apply,
        Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Submodule.coe_prodEquivOfIsCompl',
        Submodule.coe_zero, add_zero]
      exact (aux_sym_9583 ⟨j, hj⟩).2
    exact hmem

end

end aux_sym_8266.aux_sym_6392.WeierstrassMvpolyNs

namespace aux_sym_8266.aux_sym_6392.WeierstrassMvpolyNs

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z

theorem le_of_submodule_complex_lem_3 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (auxDef_222 J) V)
    (W : Submodule ℂ (Fin 4 → ℂ)) : W.map (proj h) ≤ auxDef_222 J := by
  rintro _ ⟨w, -, rfl⟩
  exact (Submodule.projectionOnto (auxDef_222 J) V h w).2

theorem aux_sym_5184 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (auxDef_222 J) V)
    (w : Fin 4 → ℂ) : proj h w ∈ auxDef_222 J :=
  (Submodule.projectionOnto (auxDef_222 J) V h w).2

theorem mvpoly_ring_hom_le_of_complex_lem (h_step_23673 : auxDef_10614) {l : ℂ} (Λ : AuxNs420 l) :
    aux_decl_554 Λ ≤ RingHom.ker (MvPolynomial.aeval Λ.aux_decl_421) := by
  intro b hb
  rw [RingHom.mem_ker]
  exact h_step_23673 l Λ _ (of_complex_lem_868 Λ) b hb

end aux_sym_8266.aux_sym_6392.WeierstrassMvpolyNs

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.Z aux_sym_8266.aux_sym_6392.WeierstrassMvpolyNs

theorem aux_lem_13218 : aux_sym_8266.aux_sym_6392.Z.auxDef_755 := by
  intro h_step_36355 h_step_23673 h_step_3325 h_step_38053 h_step_22631 h_step_15385 h_step_13696 h_step_27473 h_step_41528 h_step_45699 hinj aux_sym_1264 h_step_1037 l Λ D T hT F hF aux_sym_8921 h_step_17180 hβ
  obtain ⟨r, -, p, hp, hIp, hpq, e, he, c, aux_sym_7728⟩ :=
    h_step_36355 (fun r => aux_sym_7276 Λ F (r * ((144 * D) ^ 2 + 1))) (RingHom.ker (MvPolynomial.aeval Λ.aux_decl_421))
      (RingHom.ker_isPrime _)
      (fun r _ => le_of_mvpoly_complex_lem_8 Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r)))
      (by
        refine sup_le (mvpoly_ring_hom_le_of_complex_lem h_step_23673 Λ) ?_
        rw [Ideal.span_le]
        rintro b ⟨κ, hκ, rfl⟩
        exact RingHom.mem_ker.mpr (h_step_17180 κ (hκ.trans_lt hT)))
  have h_step_55579 : aux_sym_7276 Λ F (r * ((144 * D) ^ 2 + 1)) ≤ p :=
    (le_of_mvpoly_complex_lem_8 Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r))).trans hIp
  have h_step_17468 : aux_decl_554 Λ ≤ p := le_sup_left.trans h_step_55579
  have h_step_34296 : mvpolyAlgHomComplexDef_14 F ∈ p :=
    hIp (Ideal.mem_sup_right (Ideal.subset_span ⟨fun _ => 0, by simp, rfl⟩))
  have aux_sym_8036 : (aux_sym_4529 Λ p).Nonempty :=
    ⟨fun i => Λ.complexDef_473 i / 2, of_complex_lem_868 Λ, fun b hb => RingHom.mem_ker.mp (hpq hb)⟩
  refine h_step_45699 l Λ D (Stab Λ p) (h_step_3325 l Λ p F hF h_step_34296 aux_sym_8036) hβ ?_
  intro J h Γ hΓ hdist
  obtain ⟨p1, hgen⟩ := h_step_15385 l Λ p hp J Γ
  obtain ⟨u, h_step_42434, h_step_18093, h_step_29292, h_step_2345⟩ := finrank_lin_indep_le_of_submodule_lem J _ (le_of_submodule_complex_lem_3 h Λ.auxDef_13256)
  have h_step_54737 : ∀ γ ∈ Γ, γ ∈ auxDef_222 J := by
    intro γ hγ
    obtain ⟨la, -, rfl⟩ := hΓ γ hγ
    exact aux_sym_5184 h la
  refine h_step_41528 hinj l Λ D ((144 * D) ^ 2 + 1) c (sig Λ h) J u Γ p1
    (mvpolyIdealComplexDef_12 Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1) (Nat.le_add_left _ _) rfl h_step_42434 h_step_29292 h_step_18093
    h_step_54737 hdist hgen.1 (fun γ hγ i hi => (hgen.2 i hi).1 γ hγ)
    (h_step_38053 l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 aux_sym_8921) ?_
  intro γ hγ
  rw [h_step_22631 aux_sym_1264 l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 u aux_sym_8921 h_step_29292 h_step_54737 hgen γ hγ]
  exact ⟨fun f hf => h_step_13696 l Λ F ((144 * D) ^ 2 + 1) r p J h Γ p1 u hIp h_step_2345 hΓ γ hγ f hf,
    fun k => h_step_27473 h_step_1037 hinj l Λ F (r * ((144 * D) ^ 2 + 1)) c p e J h Γ p1 u hp h_step_17468 h_step_55579 he aux_sym_7728
      aux_sym_8036 rfl h_step_29292 h_step_18093 hΓ hgen γ hγ k⟩

end aux_sym_8266.aux_sym_6392

namespace aux_sym_8266.aux_sym_6392.WeierstrassMvpolyNs

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.U

theorem of_complex_lem_874 (L : PeriodPair) (c z : ℂ) (h : weierstrassComplexDef_20 L c (weierstrassComplexDef_29 L c) z ≠ 0) :
    z ∉ L.lattice ∧ (weierstrassComplexDef_29 L c).toAffine.Nonsingular (aux_sym_2846 L c z) (aux_sym_10031 L z) := by
  by_contra hc
  apply h
  simp only [weierstrassComplexDef_20, dif_neg hc]

end aux_sym_8266.aux_sym_6392.WeierstrassMvpolyNs

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.U aux_sym_8266.aux_sym_6392.WeierstrassMvpolyNs WeierstrassCurve.Affine

theorem aux_lem_20514 (h : weierstrassComplexDef_22) : aux_sym_8266.aux_sym_6392.Z.weierstrassComplexDef_14 := h

theorem aux_lem_8066 (h : weierstrassComplexDef_2) : aux_sym_8266.aux_sym_6392.Z.weierstrassComplexDef_11 := by
  intro L x y hxy
  obtain ⟨z, hz, hx⟩ := h L x
  have hsq := L.derivWeierstrassP_sq z hz
  rw [hx] at hsq
  have hfac : (PeriodPair.derivWeierstrassP L z - y) * (PeriodPair.derivWeierstrassP L z + y) = 0 := by
    linear_combination hsq - hxy
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact ⟨z, hz, hx, by linear_combination h1⟩
  · refine ⟨-z, by simpa using hz, by rw [L.weierstrassP_neg, hx], ?_⟩
    rw [L.derivWeierstrassP_neg]
    linear_combination -h1

theorem aux_lem_17922 (h : aux_sym_9513) : aux_sym_8266.aux_sym_6392.Z.weierstrassComplexDef_25 := by
  intro L a b ha hb hab aux_sym_8036
  obtain ⟨h_step_13645, aux_sym_5181, -⟩ := h L 0
  have key := h_step_13645 a b
  have Ha := of_complex_lem_874 L 0 a (fun h0 => ha ((aux_sym_5181 a).mp h0))
  have aux_sym_5258 := of_complex_lem_874 L 0 b (fun h0 => hb ((aux_sym_5181 b).mp h0))
  have Hab := of_complex_lem_874 L 0 (a + b) (fun h0 => hab ((aux_sym_5181 (a + b)).mp h0))
  have hx : aux_sym_2846 L 0 a ≠ aux_sym_2846 L 0 b := by simpa [aux_sym_2846] using aux_sym_8036
  simp only [weierstrassComplexDef_20, dif_pos Ha, dif_pos aux_sym_5258, dif_pos Hab] at key
  rw [Point.add_of_X_ne hx] at key
  simp only [Point.some.injEq] at key
  have aux_sym_5336 := key.1
  rw [slope_of_X_ne hx] at aux_sym_5336
  simp only [addX, aux_sym_2846, aux_sym_10031, weierstrassComplexDef_29] at aux_sym_5336
  have hd : PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b ≠ 0 := sub_ne_zero.mpr aux_sym_8036
  simp only [zero_div, sub_zero, zero_mul, add_zero] at aux_sym_5336
  rw [aux_sym_5336]
  field_simp
  ring

end aux_sym_8266.aux_sym_6392
