import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs5516

open MvPolynomial aux_sym_5167.V.aux_sym_956

theorem aux_eq_lem_5790 (aux_sym_8707 : AuxNs1781) {L K : Type} [Field L] [Field K] [Algebra L K]
    {X : AuxNs400 L K} {y : Fin (X.M + 1) → L} {b : Fin (X.M + 1)} (hy : auxDef_6025 X y) (hb : y b ≠ 0)
    {r : K} {v v' : L} (h : AuxNs2277 X r y v) (h' : AuxNs2277 X r y v') : v = v' := by
  obtain ⟨q, ev, -, hiff⟩ := aux_sym_8707 L K X y b hy hb
  obtain ⟨h1, rfl⟩ := (hiff r v).1 h
  obtain ⟨h2, rfl⟩ := (hiff r v').1 h'
  rfl

theorem aeval_eq_of_mvpoly_lem_67 {R S : Type} [CommSemiring R] [CommSemiring S] [Algebra R S] {m : ℕ}
    {φ : MvPolynomial (Fin m) R} {e : ℕ} (hφ : φ.IsHomogeneous e) (c : S) (v : Fin m → S) :
    aeval (fun l => c * v l) φ = c ^ e * aeval v φ := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    rw [hφ.degree_eq_sum_deg_support hd]
    exact (Finset.sum_subset (Finset.subset_univ _) (by intro i _ hi; simpa using hi)).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem aeval_eq_of_derivation_lem_3 {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} (D : Derivation ℂ K K)
    (u : Fin m → K) (P : MvPolynomial (Fin m) ℂ) :
    D (aeval u P) = ∑ l, aeval u (pderiv l P) * D (u l) := by
  induction P using MvPolynomial.induction_on
  next a => simp
  next p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  next p n hp =>
    have h_step_51808 : ∀ x, aeval u (if n = x then p else 0) = if n = x then aeval u p else 0 :=
      fun x => by split_ifs <;> simp
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X,
      Pi.single_apply]
    simp [h_step_51808, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf

theorem mvpoly_complex_eq_lem_25 {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (y : Fin m → ℂ) :
    ∃ P' : (Fin m → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y => aeval y P) P' y ∧
      ∀ v, P' v = ∑ l, aeval y (pderiv l P) * v l := by
  induction P using MvPolynomial.induction_on
  next a => exact ⟨0, (hasFDerivAt_const a y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => by simp), by simp⟩
  next p q hp hq =>
    obtain ⟨p', h1, h2⟩ := hp
    obtain ⟨q', h3, h4⟩ := hq
    exact ⟨p' + q', (h1.add h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by simp),
      fun v => by simp [h2, h4, add_mul, Finset.sum_add_distrib]⟩
  next p n hp =>
    obtain ⟨p', h1, h2⟩ := hp
    refine ⟨aeval y p • ContinuousLinearMap.proj n + y n • p', ?_, fun v => ?_⟩
    · exact (h1.fun_mul (hasFDerivAt_apply n y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp)
    · have h_step_51808 : ∀ x, eval y (if n = x then p else 0) = if n = x then eval y p else 0 :=
        fun x => by split_ifs <;> simp
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, h2, pderiv_mul, pderiv_X, Pi.single_apply]
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      simp [h_step_51808, ite_mul]
      ring_nf

theorem complex_aeval_of_mvpoly_lem {m : ℕ} (P : MvPolynomial (Fin m) ℂ) {k : WithTop ℕ∞} :
    ContDiff ℂ k (fun y : Fin m → ℂ => aeval y P) := by
  induction P using MvPolynomial.induction_on
  next a => simpa using contDiff_const (c := a)
  next p q hp hq => simpa using hp.add hq
  next p n hp => simpa using hp.mul (contDiff_apply ℂ ℂ n)


theorem complex_deriv_of_derivation_lem_2 (aux_sym_8707 : AuxNs1781) {K : Type} [Field K] [Algebra ℂ K] {X : AuxNs400 ℂ K} {n : ℕ}
    {b : Fin (X.M + 1)} {D : Fin n → Derivation ℂ K K} {z : Fin n → K} {U : Set (Fin n → ℂ)}
    {W : Set (Fin (X.M + 1) → ℂ)} {ψ : (Fin n → ℂ) → Fin (X.M + 1) → ℂ} {S : Set (Fin n → ℂ)}
    {r : K} {g : (Fin n → ℂ) → ℂ} (hc : AuxStruct170 X b D z U W ψ) (hS : IsOpen S) (hSU : S ⊆ U)
    (aux_sym_6589 : ∀ w ∈ S, AuxNs2277 X r (ψ w) (g w)) {aux_sym_6643 : Fin n → ℂ} (hw0 : aux_sym_6643 ∈ S) :
    ContDiffAt ℂ 1 g aux_sym_6643 ∧ ∀ i, AuxNs2277 X (D i r) (ψ aux_sym_6643) (fderiv ℂ g aux_sym_6643 (Pi.single i 1)) := by
  obtain ⟨h_step_37209, aux_sym_989, -⟩ := hc.point aux_sym_6643 (hSU hw0)
  obtain ⟨G, H, e, hG, hH, h_step_8519, hr, -⟩ := aux_sym_6589 aux_sym_6643 hw0
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → ℂ) → ℂ, F = fun w => aeval (ψ w) G * (aeval (ψ w) H)⁻¹ :=
    ⟨_, rfl⟩
  have h_step_10895 : IsOpen (S ∩ ψ ⁻¹' {y | aeval y H ≠ 0}) :=
    (hc.smooth.continuousOn.mono hSU).isOpen_inter_preimage hS
      (isOpen_ne_fun (complex_aeval_of_mvpoly_lem H (k := 0)).continuous continuous_const)
  have hloc : g =ᶠ[nhds aux_sym_6643] F := by
    filter_upwards [h_step_10895.mem_nhds ⟨hw0, h_step_8519⟩] with w hw
    obtain ⟨aux_sym_2202, hb, -⟩ := hc.point w (hSU hw.1)
    rw [hF]
    exact aux_eq_lem_5790 aux_sym_8707 aux_sym_2202 (by rw [hb]; exact one_ne_zero) (aux_sym_6589 w hw.1)
      ⟨G, H, e, hG, hH, hw.2, hr, div_eq_mul_inv _ _⟩
  have h_step_32322 : ContDiffAt ℂ 1 ψ aux_sym_6643 := hc.smooth.contDiffAt (hc.isOpen.1.mem_nhds (hSU hw0))
  have h_step_46883 : HasFDerivAt ψ (fderiv ℂ ψ aux_sym_6643) aux_sym_6643 := (h_step_32322.differentiableAt one_ne_zero).hasFDerivAt
  have hFc : ContDiffAt ℂ 1 F aux_sym_6643 := by
    rw [hF]
    exact ((complex_aeval_of_mvpoly_lem G).comp_contDiffAt aux_sym_6643 h_step_32322).mul
      (((complex_aeval_of_mvpoly_lem H).comp_contDiffAt aux_sym_6643 h_step_32322).inv h_step_8519)
  refine ⟨hFc.congr_of_eventuallyEq hloc, fun i => ?_⟩
  obtain ⟨G', h_step_35182, h_step_30098⟩ := mvpoly_complex_eq_lem_25 G (ψ aux_sym_6643)
  obtain ⟨H', h_step_51318, h_step_51293⟩ := mvpoly_complex_eq_lem_25 H (ψ aux_sym_6643)
  have h_step_53658 := h_step_35182.comp aux_sym_6643 h_step_46883
  have h_step_34790 := h_step_51318.comp aux_sym_6643 h_step_46883
  have hinv := (hasFDerivAt_inv h_step_8519).comp aux_sym_6643 h_step_34790
  have h_step_55963 := h_step_53658.fun_mul hinv
  set h_step_36976 : Fin (X.M + 1) → ℂ := fderiv ℂ ψ aux_sym_6643 (Pi.single i 1) with hdψ
  have aux_sym_1515 : fderiv ℂ g aux_sym_6643 (Pi.single i 1) =
      (∑ l, aeval (ψ aux_sym_6643) (pderiv l G) * h_step_36976 l) * (aeval (ψ aux_sym_6643) H)⁻¹ + aeval (ψ aux_sym_6643) G *
        (-((aeval (ψ aux_sym_6643) H)⁻¹ ^ 2) * ∑ l, aeval (ψ aux_sym_6643) (pderiv l H) * h_step_36976 l) := by
    have h_step_36427 := h_step_55963.congr_of_eventuallyEq (f₁ := F) (Filter.Eventually.of_forall fun w => by
      rw [hF]; rfl)
    rw [hloc.fderiv_eq, h_step_36427.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Function.comp_apply, h_step_30098, h_step_51293, hdψ]
    ring
  obtain ⟨q, ev, -, hiff⟩ := aux_sym_8707 ℂ K X (ψ aux_sym_6643) b h_step_37209 (by rw [aux_sym_989]; exact one_ne_zero)
  have hxb := X.x_ne b
  obtain ⟨u, hu⟩ : ∃ u : Fin (X.M + 1) → K, u = fun l => X.x l / X.x b := ⟨_, rfl⟩
  have hxu : (fun l => X.x b * u l) = X.x := by
    funext l; rw [hu]; field_simp
  have hA : aeval X.x G = X.x b ^ e * aeval u G := by
    rw [← aeval_eq_of_mvpoly_lem_67 hG, hxu]
  have hB : aeval X.x H = X.x b ^ e * aeval u H := by
    rw [← aeval_eq_of_mvpoly_lem_67 hH, hxu]
  have hr' : r = aeval u G * (aeval u H)⁻¹ := by
    rw [hr, hA, hB, mul_div_mul_left _ _ (pow_ne_zero _ hxb), div_eq_mul_inv]
  have hvu : ∀ l, AuxNs2277 X (u l) (ψ aux_sym_6643) (ψ aux_sym_6643 l) := fun l =>
    ⟨MvPolynomial.X l, MvPolynomial.X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [aux_sym_989],
      by simp [hu], by simp [aux_sym_989]⟩
  have h_step_35170 : ∀ l, AuxNs2277 X (D i (u l)) (ψ aux_sym_6643) (h_step_36976 l) := fun l => by
    rw [hu]; exact hc.deriv aux_sym_6643 (hSU hw0) i l
  have hvb : AuxNs2277 X (aeval u H)⁻¹ (ψ aux_sym_6643) (aeval (ψ aux_sym_6643) H)⁻¹ := by
    refine ⟨MvPolynomial.X b ^ e, H, e, by simpa using (isHomogeneous_X ℂ b).pow e, hH, h_step_8519, ?_, ?_⟩
    · rw [map_pow, aeval_X, hB, div_mul_cancel_left₀ (pow_ne_zero _ hxb)]
    · simp [aux_sym_989]
  choose h_step_53620 h_step_22921 using fun l => (hiff _ _).1 (hvu l)
  choose h_step_23904 h_step_14986 using fun l => (hiff _ _).1 (h_step_35170 l)
  obtain ⟨hmb, h_step_19907⟩ := (hiff _ _).1 hvb
  let aux_sym_1952 : Fin (X.M + 1) → aux_decl_367 q := fun l => ⟨u l, h_step_53620 l⟩
  let dq : Fin (X.M + 1) → aux_decl_367 q := fun l => ⟨D i (u l), h_step_23904 l⟩
  let aux_sym_9084 : aux_decl_367 q := ⟨_, hmb⟩
  let E : aux_decl_367 q := (∑ l, aeval aux_sym_1952 (pderiv l G) * dq l) * aux_sym_9084 +
    aeval aux_sym_1952 G * (-(aux_sym_9084 ^ 2) * ∑ l, aeval aux_sym_1952 (pderiv l H) * dq l)
  have hcoe : ∀ P : MvPolynomial (Fin (X.M + 1)) ℂ, ((aeval aux_sym_1952 P : aux_decl_367 q) : K) = aeval u P :=
    fun P => comp_aeval_apply aux_sym_1952 (aux_decl_367 q).val P
  have aux_sym_398 : ∀ P : MvPolynomial (Fin (X.M + 1)) ℂ, ev (aeval aux_sym_1952 P) = aeval (ψ aux_sym_6643) P := by
    intro P; rw [comp_aeval_apply, show (fun l => ev (aux_sym_1952 l)) = ψ aux_sym_6643 from funext h_step_22921]
  have hE : D i r = (E : K) := by
    rw [hr', Derivation.leibniz, Derivation.leibniz_inv, aeval_eq_of_derivation_lem_3, aeval_eq_of_derivation_lem_3]
    simp only [E, smul_eq_mul]
    push_cast [hcoe]
    ring
  refine (hiff _ _).2 ⟨hE ▸ E.2, ?_⟩
  have hsub : (⟨D i r, hE ▸ E.2⟩ : aux_decl_367 q) = E := Subtype.ext hE
  rw [hsub, aux_sym_1515]
  simp only [E, map_add, map_mul, map_neg, map_pow, map_sum, aux_sym_398]
  rw [h_step_19907]
  simp only [dq, h_step_14986]

end AuxNs5516

theorem AuxNs5516 : auxDef_1852 := by
  intro aux_sym_8707 K _ _ X n b D z U W ψ S r g hc hS hSU aux_sym_6589
  exact ⟨fun w hw => (AuxNs5516.complex_deriv_of_derivation_lem_2 aux_sym_8707 hc hS hSU aux_sym_6589 hw).1.contDiffWithinAt,
    fun w hw i => (AuxNs5516.complex_deriv_of_derivation_lem_2 aux_sym_8707 hc hS hSU aux_sym_6589 hw).2 i⟩

end aux_sym_5167.AuxNs4944
