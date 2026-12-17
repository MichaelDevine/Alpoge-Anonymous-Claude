import Mathlib
import Proofs.Convex.ConvexMvpolyPoly5
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_9078.aux_sym_5475

section complexDef_202

variable {d : Type}

private lemma mvpoly_complex_lem_18 [Fintype d] {κ : Type} {D : Set (d → ℂ)} {φ : (d → ℂ) → κ → ℂ}
    (h : ∀ k, AnalyticOnNhd ℂ (fun w => φ w k) D) (R : MvPolynomial κ ℂ) :
    AnalyticOnNhd ℂ (fun w => MvPolynomial.eval (φ w) R) D := by
  simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (A := ℂ) h R

private lemma complex_of_mvpoly_poly_lem_7 [Fintype d] {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D) (hφ : AnalyticOnNhd ℂ φ D)
    (R : Polynomial (MvPolynomial κ ℂ)) : AnalyticOnNhd ℂ (fun w => aux_sym_7206 R (ξ w) (φ w)) D := by
  have expand : ∀ w, aux_sym_7206 R (ξ w) (φ w) = ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval (ξ w) (R.coeff i) * φ w ^ i := by
    intro w
    unfold aux_sym_7206
    rw [Polynomial.eval_eq_sum_range'
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    simp [Polynomial.coeff_map]
  simp_rw [expand]
  intro w hw
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (mvpoly_complex_lem_18 hξ _ w hw).mul ((hφ w hw).pow i)

private lemma complex_lem_40 [Fintype d] {D : Set (d → ℂ)} (i : d) :
    AnalyticOnNhd ℂ (fun w : d → ℂ => w i) D :=
  fun _ _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt _

private lemma mvpoly_eval_of_complex_lem_4 (n0 : aux_sym_3759) {κ : Type} {D : Set (d → ℂ)}
    {φ : (d → ℂ) → κ → ℂ} (h : ∀ k, complexDef_202 D fun w => φ w k) (R : MvPolynomial κ ℂ) :
    complexDef_202 D fun w => MvPolynomial.eval (φ w) R :=
  (n0 (d → ℂ) d D id).1 κ φ R h

private lemma of_complex_lem_425 (n0 : aux_sym_3759) (D : Set (d → ℂ)) (i : d) : complexDef_202 D fun w => w i := by
  show AuxNs1017 D id fun w => w i
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.X i)

private lemma of_mvpoly_poly_lem_4 (n0 : aux_sym_3759) {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, complexDef_202 D fun w => ξ w k) (hφ : complexDef_202 D φ)
    (R : Polynomial (MvPolynomial κ ℂ)) : complexDef_202 D fun w => aux_sym_7206 R (ξ w) (φ w) :=
  (n0 (d → ℂ) d D id).2.2.2.2.2 κ ξ φ R hξ hφ

private lemma of_complex_lem_748 (n0 : aux_sym_3759) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : complexDef_202 D φ)
    (hψ : complexDef_202 D ψ) : complexDef_202 D fun w => φ w + ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).1

private lemma of_complex_lem_955 (n0 : aux_sym_3759) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : complexDef_202 D φ)
    (hψ : complexDef_202 D ψ) : complexDef_202 D fun w => φ w * ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).2

private lemma of_complex_lem_944 (n0 : aux_sym_3759) (D : Set (d → ℂ)) (c : ℂ) : complexDef_202 D fun _ => c := by
  show AuxNs1017 D id fun _ => c
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.C c)

private lemma of_complex_lem_583 (n0 : aux_sym_3759) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : complexDef_202 D φ)
    (hψ : complexDef_202 D ψ) : complexDef_202 D fun w => φ w - ψ w := by
  simpa [sub_eq_add_neg] using of_complex_lem_748 n0 hφ (of_complex_lem_955 n0 (of_complex_lem_944 n0 D (-1)) hψ)

private lemma sum_mem_of_complex_finset_lem_5 (n0 : aux_sym_3759) {D : Set (d → ℂ)} {ι : Type} (s : Finset ι)
    {φ : ι → (d → ℂ) → ℂ} (h : ∀ i ∈ s, complexDef_202 D (φ i)) : complexDef_202 D fun w => ∑ i ∈ s, φ i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using of_complex_lem_944 n0 D 0
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact of_complex_lem_748 n0 (h b (Finset.mem_insert_self b s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma eq_zero_of_complex_lem_105 [Fintype d] (n1 : aux_sym_10678) {a : ℂ → d → ℂ} {Δ : Set ℂ} {D : Set (d → ℂ)}
    (hA : ConvexComplexStruct a Δ D) {δ : (d → ℂ) → ℂ} (han : AnalyticOnNhd ℂ δ D) (hn : complexDef_202 D δ)
    (h0 : ∀ u ∈ Δ, δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨u0, hu0⟩ := hA.ne
  exact (n1 d).1 D δ a u0 hA.fld_1737 hA.conv.isPreconnected han hn (hA.ind u0 hu0)
    (Filter.eventually_of_mem (hA.isOpen.mem_nhds hu0) fun u hu => ⟨hA.maps hu, h0 u hu⟩)

end complexDef_202

private lemma complex_deriv_eq_zero_of_norm_lem_2 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {f : E → ι → ℂ} {w z : E} (hf : DifferentiableAt ℂ f w)
    (h : ∀ i, fderiv ℂ (fun y => f y i) w z = 0) : fderiv ℂ f w z = 0 := by
  funext i
  have := congrArg (fun L : E →L[ℂ] ℂ => L z) (fderiv_apply hf i)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply] at this
  rw [← this, h i, Pi.zero_apply]

private lemma AuxNs2290.aux_ne_zero_lem_21 {d ι : Type} (Q : AuxNs2290 d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h
  have := Q.lc j
  rw [h, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

section AuxStruct121

variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : AuxNs2909 g m}
  {v1 : complexDef_360 g} {C : AuxNs4271 U v1} {α : ℂ → complexDef_360 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private lemma AuxNs153.aux_lem_2464 (X : AuxNs153 C α ρ a) (j : m ⊕ aux_sym_8611 g × aux_sym_8611 g) :
    complexDef_202 X.D fun w => Sum.elim (X.ξ w) (fun e : aux_sym_8611 g × aux_sym_8611 g => X.aux_sym_7426 w e.1 e.2) j := by
  refine ⟨X.Q.P j, X.Q.aux_ne_zero_lem_21 j, fun w hw => ?_⟩
  exact (X.aux_sym_2835 w hw).2 j

private lemma AuxNs153.complex_lem_348 (X : AuxNs153 C α ρ a) (j : m) :
    AnalyticOnNhd ℂ (fun w => X.ξ w j) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.complex_fld w hw) j

private lemma AuxNs153.complex_lem_146 (X : AuxNs153 C α ρ a) (p : aux_sym_6959 g) :
    AnalyticOnNhd ℂ (fun w => X.σ w p) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.complex_fld_6 w hw) p

private lemma AuxNs153.of_mvpoly_poly_lem_11 (n0 : aux_sym_3759) (n1 : aux_sym_10678) (X : AuxNs153 C α ρ a)
    {φ : (d1 ⊕ d2 → ℂ) → ℂ} (han : AnalyticOnNhd ℂ φ X.D) (hn : complexDef_202 X.D φ)
    {R : Polynomial (MvPolynomial d1 ℂ)} (hR : R ≠ 0)
    (h0 : ∀ u ∈ X.Δ, aux_sym_7206 R (fun i => a u (.inl i)) (φ (a u)) = 0) :
    AuxNs1017 X.D (fun w i => w (.inl i)) φ := by
  have han' := complex_of_mvpoly_poly_lem_7 (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ)
    (fun i => complex_lem_40 (Sum.inl i : d1 ⊕ d2)) han R
  have hn' := of_mvpoly_poly_lem_4 (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ) n0
    (fun i => of_complex_lem_425 n0 X.D (Sum.inl i : d1 ⊕ d2)) hn R
  exact ⟨R, hR, eq_zero_of_complex_lem_105 n1 X.aux_sym_8474 han' hn' h0⟩

private lemma AuxNs153.aux_lem_28462 (X : AuxNs153 C α ρ a) (j : m) : complexDef_202 X.D fun w => X.ξ w j := by
  simpa using X.aux_lem_2464 (.inl j)

private lemma AuxNs153.aux_lem_33429 (X : AuxNs153 C α ρ a) (k l : aux_sym_8611 g) : complexDef_202 X.D fun w => X.aux_sym_7426 w k l := by
  simpa using X.aux_lem_2464 (.inr (k, l))

private lemma AuxStruct121.aux_lem_2108 (aux_sym_3207 : mvpolyPolyComplexDef_6) (aux_sym_2544 : mvpolyPolyComplexDef_13) (X : AuxStruct121 C α ρ a) (j : m) :
    complexDef_202 X.D fun w => U.x (X.s w) j := by
  obtain ⟨u0, hu0⟩ := X.aux_sym_8474.ne
  have hT : (X.s '' X.D).Nonempty := ⟨X.s (a u0), a u0, X.aux_sym_8474.maps hu0, rfl⟩
  have h_step_17416 : AnalyticOnNhd ℂ (fun v (p : aux_sym_6959 g) => U.x v (C.f p)) C.W := fun v aux_sym_6589 =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.aux_sym_5420 v (C.sub aux_sym_6589)) (C.f p)
  have hcont : ContinuousOn (fun v => U.x v j) C.W := fun v aux_sym_6589 =>
    (analyticAt_pi_iff.1 (U.aux_sym_5420 v (C.sub aux_sym_6589)) j).continuousAt.continuousWithinAt
  obtain ⟨R, ⟨_, ⟨aux_sym_6643, hw0, rfl⟩, h_step_12408⟩, hR⟩ := aux_sym_3207 (aux_sym_6959 g) C.W (X.s '' X.D)
    (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen h_step_17416 C.aux_sym_7565 hcont (C.aux_sym_9447 j)
    (Set.image_subset_iff.2 fun w hw => (X.aux_sym_1312 w hw).1) hT
  have h_step_27256 : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.aux_sym_1312 w hw).2.2 p
  refine aux_sym_2544 (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (aux_sym_6959 g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => U.x (X.s w) j) R X.aux_sym_8474.fld_1737 X.aux_sym_8474.conv.isPreconnected
    (fun i => complex_lem_40 i)
    (fun k => ⟨X.complex_lem_348 (C.f k), X.aux_lem_28462 (C.f k)⟩) ⟨aux_sym_6643, hw0, ?_⟩ ?_
  · rw [← h_step_27256 aux_sym_6643 hw0]
    exact h_step_12408
  · intro w hw
    show aux_sym_7206 R (fun p => X.ξ w (C.f p)) (U.x (X.s w) j) = 0
    rw [← h_step_27256 w hw]
    exact hR (X.s w) ⟨w, hw, rfl⟩

private lemma AuxStruct121.aux_eq_lem_11997 (n0 : aux_sym_3759) (n1 : aux_sym_10678) (aux_sym_3207 : mvpolyPolyComplexDef_6) (aux_sym_2544 : mvpolyPolyComplexDef_13) (X : AuxStruct121 C α ρ a) :
    ∀ w ∈ X.D, U.x (X.s w) = X.ξ w := by
  intro w hw
  funext j
  have han : AnalyticOnNhd ℂ (fun w => U.x (X.s w) j - X.ξ w j) X.D := fun w hw =>
    ((analyticAt_pi_iff.1 (U.aux_sym_5420 _ (C.sub (X.aux_sym_1312 w hw).1)) j).comp (X.aux_sym_6307 w hw)).sub
      (X.complex_lem_348 j w hw)
  have hn := of_complex_lem_583 n0 (X.aux_lem_2108 aux_sym_3207 aux_sym_2544 j) (X.aux_lem_28462 j)
  refine sub_eq_zero.1 (eq_zero_of_complex_lem_105 n1 X.aux_sym_8474 han hn (fun u hu => ?_) w hw)
  simp [X.aux_sym_5600 u hu, (X.val u hu).2.1]

private lemma AuxStruct121.aux_sym_140 (n0 : aux_sym_3759) (n1 : aux_sym_10678) (hP : AuxStruct28 C α ρ a) (X : AuxStruct121 C α ρ a) :
    ∀ w ∈ X.D, (X.aux_sym_7426 w).toBlocks₁₂ = sym (X.σ w) * (X.aux_sym_7426 w).toBlocks₂₂ := by
  intro w hw
  ext i j
  have hsym : ∀ k, AnalyticOnNhd ℂ (fun w => sym (X.σ w) i k) X.D ∧
      complexDef_202 X.D fun w => sym (X.σ w) i k := by
    intro k
    by_cases h : i ≤ k
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.complex_lem_146 _, X.fld_1247 _⟩
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.complex_lem_146 _, X.fld_1247 _⟩
  have han : AnalyticOnNhd ℂ (fun w => X.aux_sym_7426 w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.aux_sym_7426 w (.inr k) (.inr j)) X.D := fun w hw =>
    (X.aux_sym_8735 _ _ w hw).sub (Finset.analyticAt_fun_sum _ fun k _ =>
      ((hsym k).1 w hw).mul (X.aux_sym_8735 _ _ w hw))
  have hn : complexDef_202 X.D fun w => X.aux_sym_7426 w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.aux_sym_7426 w (.inr k) (.inr j) :=
    of_complex_lem_583 n0 (X.aux_lem_33429 _ _) (sum_mem_of_complex_finset_lem_5 n0 _ fun k _ => of_complex_lem_955 n0 (hsym k).2 (X.aux_lem_33429 _ _))
  have hz := eq_zero_of_complex_lem_105 n1 X.aux_sym_8474 han hn (fun u hu => ?_) w hw
  · simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, sub_eq_zero] using hz
  have aux_sym_6589 : α u ∈ U.Ω := C.sub (hP.mem (X.sub hu))
  have hfl := congrArg (fun M => M i j) (C.flag (α u) aux_sym_6589)
  simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Matrix.of_apply] at hfl
  simp only [(X.val u hu).1, (X.val u hu).2.2, AuxNs4271.G, Matrix.smul_apply, smul_eq_mul]
  rw [hfl, Finset.mul_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma AuxNs153.complex_deriv_eq_zero_of_dist_lem (n0 : aux_sym_3759) (n1 : aux_sym_10678) (aux_sym_9071 : aux_sym_7669)
    (X : AuxNs153 C α ρ a) {φ : (d1 ⊕ d2 → ℂ) → ℂ} {ψ : ℂ → ℂ} (han : AnalyticOnNhd ℂ φ X.D)
    (hn : complexDef_202 X.D φ) (hψ : AuxNs1017 (ball 0 ρ) (fun u i => a u (.inl i)) ψ)
    (aux_sym_1515 : ∀ u ∈ X.Δ, φ (a u) = ψ u) :
    ∀ w ∈ X.D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0 := by
  obtain ⟨R, hR, h_step_10338⟩ := hψ
  have halg := X.of_mvpoly_poly_lem_11 n0 n1 han hn hR fun u hu => by
    rw [aux_sym_1515 u hu]
    exact h_step_10338 u (X.sub hu)
  exact aux_sym_9071.2 d1 d2 X.D φ X.aux_sym_8474.fld_1737 han halg

private lemma AuxStruct121.complex_deriv_eq_zero_lem_8 (n0 : aux_sym_3759) (n1 : aux_sym_10678) (aux_sym_9071 : aux_sym_7669) (hP : AuxStruct28 C α ρ a)
    (X : AuxStruct121 C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.σ w z = 0 :=
  complex_deriv_eq_zero_of_norm_lem_2 (X.complex_fld_6 w hw).differentiableAt fun p =>
    X.complex_deriv_eq_zero_of_dist_lem n0 n1 aux_sym_9071 (X.complex_lem_146 p) (X.fld_1247 p) (hP.dist_fld_13 p)
      (fun u hu => by simp [(X.val u hu).1]) w hw z hz

private lemma AuxStruct121.complex_deriv_eq_zero_lem_10 (n0 : aux_sym_3759) (n1 : aux_sym_10678) (aux_sym_9071 : aux_sym_7669) (hP : AuxStruct28 C α ρ a)
    (X : AuxStruct121 C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.s w z = 0 := by
  have h_step_12165 := (X.aux_sym_1312 w hw).1
  have h_step_55963 : DifferentiableAt ℂ (fun v (p : aux_sym_6959 g) => U.x v (C.f p)) (X.s w) :=
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.aux_sym_5420 _ (C.sub h_step_12165)) (C.f p)).differentiableAt
  have aux_sym_4289 : DifferentiableAt ℂ X.s w := (X.aux_sym_6307 w hw).differentiableAt
  have heq : (fun v (p : aux_sym_6959 g) => U.x v (C.f p)) ∘ X.s =ᶠ[𝓝 w] fun y p => X.ξ y (C.f p) :=
    Filter.eventually_of_mem (X.aux_sym_8474.fld_1737.mem_nhds hw) fun y hy =>
      funext fun p => (X.aux_sym_1312 y hy).2.2 p
  have h_step_6483 : DifferentiableAt ℂ (fun y (p : aux_sym_6959 g) => X.ξ y (C.f p)) w :=
    (analyticAt_pi_iff.2 fun p => X.complex_lem_348 (C.f p) w hw).differentiableAt
  have aux_sym_6647 : fderiv ℂ (fun y (p : aux_sym_6959 g) => X.ξ y (C.f p)) w z = 0 :=
    complex_deriv_eq_zero_of_norm_lem_2 h_step_6483 fun p =>
      X.complex_deriv_eq_zero_of_dist_lem n0 n1 aux_sym_9071 (X.complex_lem_348 (C.f p)) (X.aux_lem_28462 (C.f p))
        (hP.aux_sym_9447 (C.f p)) (fun u hu => by simp [(X.val u hu).2.1]) w hw z hz
  apply C.aux_sym_7565 _ h_step_12165
  rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w h_step_55963 aux_sym_4289, heq.fderiv_eq, aux_sym_6647]

end AuxStruct121

theorem aux_lem_31029 : auxDef_3551 := by
  intro n0 n1 aux_sym_3207 aux_sym_2544 aux_sym_9071 g m d1 d2 _ _ _ U v1 C α ρ a hP X w hw
  exact ⟨X.aux_eq_lem_11997 n0 n1 aux_sym_3207 aux_sym_2544 w hw, X.aux_sym_140 n0 n1 hP w hw, fun z hz =>
    ⟨X.complex_deriv_eq_zero_lem_8 n0 n1 aux_sym_9071 hP w hw z hz, X.complex_deriv_eq_zero_lem_10 n0 n1 aux_sym_9071 hP w hw z hz⟩⟩

end aux_sym_9078.aux_sym_5475
