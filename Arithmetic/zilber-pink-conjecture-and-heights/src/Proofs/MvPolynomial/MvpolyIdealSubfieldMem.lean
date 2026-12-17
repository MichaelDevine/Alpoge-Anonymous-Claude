import Mathlib
import Proofs.Scheme.SchemeIntermediateFieldMvpoly
set_option autoImplicit false

open MvPolynomial

namespace aux_sym_9078.F

private lemma coeff_mem_of_mvpoly_subfield_lem {κ : Type} {K : Subfield ℂ} {P Q : MvPolynomial κ ℂ}
    (hP : ∀ m, P.coeff m ∈ K) (hQ : ∀ m, Q.coeff m ∈ K) (m : κ →₀ ℕ) : (P * Q).coeff m ∈ K := by
  classical
  rw [coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hP _) (hQ _)

private lemma coeff_prod_mem_of_mvpoly_lem {κ ι : Type} {K : Subfield ℂ} (s : Finset ι)
    (f : ι → MvPolynomial κ ℂ) (hf : ∀ i ∈ s, ∀ m, (f i).coeff m ∈ K) (m : κ →₀ ℕ) :
    (∏ i ∈ s, f i).coeff m ∈ K := by
  classical
  exact Finset.prod_induction f (fun P => ∀ m, P.coeff m ∈ K)
    (fun _ _ ha hb => coeff_mem_of_mvpoly_subfield_lem ha hb)
    (fun n => by rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]) hf m

private lemma mvpoly_complex_mem_of_subfield_lem_3 {κ : Type} (K : Subfield ℂ) (i : κ) (m : κ →₀ ℕ) :
    (X i : MvPolynomial κ ℂ).coeff m ∈ K := by
  classical
  rw [X, coeff_monomial]
  split_ifs
  exacts [one_mem _, zero_mem _]

private lemma eval_of_mvpoly_lem_5 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (a : ℂ) (y : κ → ℂ) :
    eval (fun i => a * y i) P = a ^ k * eval y P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk : ∑ i ∈ d.support, d i = k := by
    rw [← hP (Finsupp.mem_support_iff.mp hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdk]
  ring

private lemma eval_iff_of_mvpoly_complex_lem_2 {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A}
    {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (hc₀ : θ τ c₀ ≠ 0) :
    eval (aux_sym_138 θ c₀ τ) P = 0 ↔ eval (θ τ) P = 0 := by
  have h : aux_sym_138 θ c₀ τ = fun c => (θ τ c₀)⁻¹ * θ τ c := by
    funext c
    simp [aux_sym_138, div_eq_inv_mul]
  rw [h, eval_of_mvpoly_lem_5 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc₀))]

private lemma eq_of_complex_lem_428 {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A} (hc₀ : θ τ c₀ ≠ 0)
    (a b : κ) : aux_sym_138 θ c₀ τ b / aux_sym_138 θ c₀ τ a = θ τ b / θ τ a :=
  div_div_div_cancel_right₀ hc₀ _ _

private lemma of_subfield_complex_lem_4 {κ : Type} {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ}
    (h : ∀ a b, y b / y a = x b / x a) (hx : AuxNs823 E d x) : AuxNs823 E d y := by
  obtain ⟨L, hL, hd, hmem⟩ := hx
  exact ⟨L, hL, hd, fun a b => h a b ▸ hmem a b⟩

private lemma mvpoly_complex_ne_zero_lem_15 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {S : Set A} {p : A}
    (hS : aux_sym_223 X (mvpolyComplexCoeffDef_14 θ aux_sym_4014) S) (hp : p ∈ X) (hpS : p ∉ S) :
    ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧ (∀ n, F.coeff n ∈ aux_sym_4014) ∧
      (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := hS
  have hf : ∃ f ∈ T, f p ≠ 0 := by
    by_contra h
    exact hpS ⟨hp, fun f hf => not_not.mp fun hfp => h ⟨f, hf, hfp⟩⟩
  obtain ⟨f, h_step_48527, hfp⟩ := hf
  obtain ⟨m, F, h_step_1316, hFc, rfl⟩ := hT h_step_48527
  exact ⟨F, ⟨m, h_step_1316⟩, hFc, fun τ hτ => hτ.2 _ h_step_48527, hfp⟩

private lemma aux_lem_29465 : IsAlgClosed aux_sym_4014 :=
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)

end aux_sym_9078.F

theorem aux_sym_9078.F.aux_lem_993 : aux_sym_9078.F.mvpolySubfieldComplexDef → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_5953 → aux_sym_9078.F.aux_sym_918 → aux_sym_9078.F.aux_sym_3199 → aux_sym_9078.F.aux_sym_7320 → aux_sym_9078.F.aux_sym_2948 := by
  intro hS2 hK2 h_step_2971 _ hP2 _ A κ _ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hSp h_step_37224 s
  obtain ⟨c, k, h_step_54076⟩ := h_step_37224
  obtain ⟨e, he⟩ := hS2 s
  refine ⟨c * e ^ k, k, fun d p hp aux_sym_8921 => ?_⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hp (funext fun c => not_not.mp fun hc => h ⟨c, hc⟩)
  set 𝒮 : Set (Set A) := {S | aux_sym_1043 S ∧ (∃ N ≤ c * (e * d) ^ k, AuxStruct232 S N) ∧ p ∉ S}
  have hfin : 𝒮.Finite := by
    refine ((Set.finite_le_nat (c * (e * d) ^ k)).biUnion fun N _ => hSp.fin N).subset ?_
    rintro S ⟨hS, ⟨N, hN, h_step_34918⟩, -⟩
    exact Set.mem_iUnion₂.mpr ⟨N, hN, hS, h_step_34918⟩
  have hF : ∀ S ∈ 𝒮, ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧
      (∀ n, F.coeff n ∈ aux_sym_9078.F.aux_sym_4014) ∧ (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
    rintro S ⟨hS, -, hpS⟩
    obtain ⟨hsub, h_step_45035⟩ := hSp.sub S hS
    exact aux_sym_9078.F.mvpoly_complex_ne_zero_lem_15 (((h_step_2971 A κ X θ).1 S hsub.1).2.1 _ h_step_45035) hp hpS
  choose! F h_step_1316 hFc h_step_9177 h_step_34296 using hF
  obtain ⟨T, h_step_42973, h_step_18917⟩ := hM.aux_sym_4076 p hp
  set G : MvPolynomial κ ℂ := (∏ i ∈ T, MvPolynomial.X i) * ∏ S ∈ hfin.toFinset, F S with hG
  have h_step_32086 : ∀ n, G.coeff n ∈ aux_sym_9078.F.aux_sym_4014 :=
    aux_sym_9078.F.coeff_mem_of_mvpoly_subfield_lem
      (aux_sym_9078.F.coeff_prod_mem_of_mvpoly_lem _ _ fun i _ => aux_sym_9078.F.mvpoly_complex_mem_of_subfield_lem_3 _ i)
      (aux_sym_9078.F.coeff_prod_mem_of_mvpoly_lem _ _ fun S hS => hFc S (hfin.mem_toFinset.mp hS))
  have h_step_15520 : ∀ y : κ → ℂ,
      eval y G = (∏ i ∈ T, y i) * ∏ S ∈ hfin.toFinset, eval y (F S) := by
    intro y
    simp [hG, map_prod]
  set x := aux_sym_9078.F.aux_sym_138 θ c₀ p
  have hx₀ : x c₀ = 1 := div_self hc₀
  have h_step_55261 : aux_sym_9078.F.AuxNs823 (Subfield.closure (s : Set ℂ)) d x :=
    aux_sym_9078.F.of_subfield_complex_lem_4 (fun a b => aux_sym_9078.F.eq_of_complex_lem_428 hc₀ a b) aux_sym_8921
  have h_step_48548 : eval x G ≠ 0 := by
    rw [h_step_15520]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun S hS => ?_)
    · refine Finset.prod_ne_zero_iff.mpr fun i hi => div_ne_zero ?_ hc₀
      exact Finset.prod_ne_zero_iff.mp h_step_18917 i hi
    · obtain ⟨m, hm⟩ := h_step_1316 S (hfin.mem_toFinset.mp hS)
      exact fun h => h_step_34296 S (hfin.mem_toFinset.mp hS) ((aux_sym_9078.F.eval_iff_of_mvpoly_complex_lem_2 hm hc₀).1 h)
  obtain ⟨x', h_step_25252, h_step_47866, h_step_13311⟩ := he κ x c₀ d G hx₀ h_step_55261 h_step_32086 h_step_48548
  rw [h_step_15520] at h_step_47866
  have := aux_sym_9078.F.aux_lem_29465
  have h_step_8062 : aux_sym_9078.F.mvpolyComplexCoeffDef_7 θ aux_sym_9078.F.aux_sym_4014 X := (hSp.sub X hSp.top).2
  have hle : aux_sym_9078.F.aux_sym_3151 θ c₀ X ≤ aux_sym_9078.F.mvpolyIdealComplexDef_8 aux_sym_9078.F.aux_sym_4014 x :=
    le_trans (vanishingIdeal_anti_mono (Set.image_mono fun τ hτ => ⟨hτ.1.1, hτ.2⟩))
      (le_of_eq (((hP2 A κ X θ 𝒯 hM).2 h_step_8062 aux_sym_9078.F.aux_sym_4014 inferInstance p hp).2 c₀ hc₀).1)
  obtain ⟨p', h_step_34943, h_step_33847, h_step_21394⟩ :=
    (((hK2 A κ X θ 𝒯 hM).2 c₀).2 _ hle).1 x' h_step_25252 ⟨T, h_step_42973, left_ne_zero_of_mul h_step_47866⟩
  have h_step_26487 : p' ∈ X := h_step_34943.1
  have h_step_3208 : p' ∈ sp p := by
    obtain ⟨⟨h_step_18363, h_step_30821⟩, -⟩ := hSp.least p hp
    obtain ⟨hsub, h_step_45035⟩ := hSp.sub _ h_step_18363
    obtain ⟨T', hT', h_step_45597⟩ := ((h_step_2971 A κ X θ).1 _ hsub.1).2.1 _ h_step_45035
    rw [h_step_45597] at h_step_30821 ⊢
    refine ⟨h_step_26487, fun f hf => ?_⟩
    obtain ⟨m, P, h_step_35345, hPc, rfl⟩ := hT' hf
    have hPx : eval x P = 0 := (aux_sym_9078.F.eval_iff_of_mvpoly_complex_lem_2 h_step_35345 hc₀).2 (h_step_30821.2 _ hf)
    exact h_step_34943.2 P (Ideal.subset_span ⟨hPc, hPx⟩) m h_step_35345
  have h_step_26912 : aux_sym_9078.F.AuxNs823 ⊥ (e * d) (θ p') :=
    aux_sym_9078.F.of_subfield_complex_lem_4 (fun a b => by rw [← h_step_21394, aux_sym_9078.F.eq_of_complex_lem_428 h_step_33847]) h_step_13311
  obtain ⟨N, hN, h_step_37557⟩ := h_step_54076 (e * d) p' h_step_26487 h_step_26912
  have h_step_6883 : p ∈ sp p' := by
    by_contra hpn
    have hmem : sp p' ∈ 𝒮 := ⟨(hSp.least p' h_step_26487).1.1, ⟨N, hN, h_step_37557⟩, hpn⟩
    obtain ⟨m, hm⟩ := h_step_1316 _ hmem
    have hz : eval x' (F (sp p')) = 0 := by
      rw [← h_step_21394]
      exact (aux_sym_9078.F.eval_iff_of_mvpoly_complex_lem_2 hm h_step_33847).2 (h_step_9177 _ hmem p' (hSp.least p' h_step_26487).1.2)
    exact right_ne_zero_of_mul h_step_47866 (Finset.prod_eq_zero (hfin.mem_toFinset.mpr hmem) hz)
  have aux_sym_2720 : sp p' = sp p :=
    le_antisymm ((hSp.least p' h_step_26487).2 ⟨(hSp.least p hp).1.1, h_step_3208⟩)
      ((hSp.least p hp).2 ⟨(hSp.least p' h_step_26487).1.1, h_step_6883⟩)
  exact ⟨N, hN.trans_eq (by ring), aux_sym_2720 ▸ h_step_37557⟩
