import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticNs160
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MatrixLinearNs2372.MatrixLinearNs1428

section IsMatrixLinearEqPred582

variable {d : Type}

private lemma mvpoly_poly_analytic_eq_lem_2 [Fintype d] {κ : Type} {D : Set (d → ℂ)} {φ : (d → ℂ) → κ → ℂ}
    (h : ∀ k, AnalyticOnNhd ℂ (fun w => φ w k) D) (R : MvPolynomial κ ℂ) :
    AnalyticOnNhd ℂ (fun w => MvPolynomial.eval (φ w) R) D := by
  simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (A := ℂ) h R

private lemma analytic_eq_of_mvpoly_poly_lem_8 [Fintype d] {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D) (hφ : AnalyticOnNhd ℂ φ D)
    (R : Polynomial (MvPolynomial κ ℂ)) : AnalyticOnNhd ℂ (fun w => zmodDef_250 R (ξ w) (φ w)) D := by
  have expand : ∀ w, zmodDef_250 R (ξ w) (φ w) = ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval (ξ w) (R.coeff i) * φ w ^ i := by
    intro w
    unfold zmodDef_250
    rw [Polynomial.eval_eq_sum_range'
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    simp [Polynomial.coeff_map]
  simp_rw [expand]
  intro w hw
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (mvpoly_poly_analytic_eq_lem_2 hξ _ w hw).mul ((hφ w hw).pow i)

private lemma analytic_eq_lem [Fintype d] {D : Set (d → ℂ)} (i : d) :
    AnalyticOnNhd ℂ (fun w : d → ℂ => w i) D :=
  fun _ _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt _

private lemma mvpoly_poly_eq_lem_266 (n0 : MatrixLinearNs996) {κ : Type} {D : Set (d → ℂ)}
    {φ : (d → ℂ) → κ → ℂ} (h : ∀ k, IsMatrixLinearEqPred582 D fun w => φ w k) (R : MvPolynomial κ ℂ) :
    IsMatrixLinearEqPred582 D fun w => MvPolynomial.eval (φ w) R :=
  (n0 (d → ℂ) d D id).1 κ φ R h

private lemma mvpoly_poly_eq_lem_1296 (n0 : MatrixLinearNs996) (D : Set (d → ℂ)) (i : d) : IsMatrixLinearEqPred582 D fun w => w i := by
  show ComplexAnalyticNs22 D id fun w => w i
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.X i)

private lemma complex_analytic_eq_of_mvpoly_poly_lem_6 (n0 : MatrixLinearNs996) {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, IsMatrixLinearEqPred582 D fun w => ξ w k) (hφ : IsMatrixLinearEqPred582 D φ)
    (R : Polynomial (MvPolynomial κ ℂ)) : IsMatrixLinearEqPred582 D fun w => zmodDef_250 R (ξ w) (φ w) :=
  (n0 (d → ℂ) d D id).2.2.2.2.2 κ ξ φ R hξ hφ

private lemma complex_analytic_eq_lem_822 (n0 : MatrixLinearNs996) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : IsMatrixLinearEqPred582 D φ)
    (hψ : IsMatrixLinearEqPred582 D ψ) : IsMatrixLinearEqPred582 D fun w => φ w + ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).1

private lemma complex_analytic_eq_lem_1020 (n0 : MatrixLinearNs996) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : IsMatrixLinearEqPred582 D φ)
    (hψ : IsMatrixLinearEqPred582 D ψ) : IsMatrixLinearEqPred582 D fun w => φ w * ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).2

private lemma mvpoly_poly_eq_lem_2570 (n0 : MatrixLinearNs996) (D : Set (d → ℂ)) (c : ℂ) : IsMatrixLinearEqPred582 D fun _ => c := by
  show ComplexAnalyticNs22 D id fun _ => c
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.C c)

private lemma complex_analytic_eq_lem_650 (n0 : MatrixLinearNs996) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : IsMatrixLinearEqPred582 D φ)
    (hψ : IsMatrixLinearEqPred582 D ψ) : IsMatrixLinearEqPred582 D fun w => φ w - ψ w := by
  simpa [sub_eq_add_neg] using complex_analytic_eq_lem_822 n0 hφ (complex_analytic_eq_lem_1020 n0 (mvpoly_poly_eq_lem_2570 n0 D (-1)) hψ)

private lemma sum_mem_lem_620 (n0 : MatrixLinearNs996) {D : Set (d → ℂ)} {ι : Type} (s : Finset ι)
    {φ : ι → (d → ℂ) → ℂ} (h : ∀ i ∈ s, IsMatrixLinearEqPred582 D (φ i)) : IsMatrixLinearEqPred582 D fun w => ∑ i ∈ s, φ i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_2570 n0 D 0
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact complex_analytic_eq_lem_822 n0 (h b (Finset.mem_insert_self b s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma complex_analytic_eq_zero_of_analytic_lem [Fintype d] (n1 : WittSubspaceWeightNs10) {a : ℂ → d → ℂ} {Δ : Set ℂ} {D : Set (d → ℂ)}
    (hA : AnalyticConvexStruct a Δ D) {δ : (d → ℂ) → ℂ} (han : AnalyticOnNhd ℂ δ D) (hn : IsMatrixLinearEqPred582 D δ)
    (h0 : ∀ u ∈ Δ, δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨u0, hu0⟩ := hA.ne
  exact (n1 d).1 D δ a u0 hA.val_fld_3956 hA.conv.isPreconnected han hn (hA.ind u0 hu0)
    (Filter.eventually_of_mem (hA.isOpen.mem_nhds hu0) fun u hu => ⟨hA.maps hu, h0 u hu⟩)

end IsMatrixLinearEqPred582

private lemma deriv_eq_zero_of_diff_lem_12 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {f : E → ι → ℂ} {w z : E} (hf : DifferentiableAt ℂ f w)
    (h : ∀ i, fderiv ℂ (fun y => f y i) w z = 0) : fderiv ℂ f w z = 0 := by
  funext i
  have := congrArg (fun L : E →L[ℂ] ℂ => L z) (fderiv_apply hf i)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply] at this
  rw [← this, h i, Pi.zero_apply]

private lemma ComplexAnalyticNs60.complex_analytic_ne_zero_lem {d ι : Type} (Q : ComplexAnalyticNs60 d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h
  have := Q.lc j
  rw [h, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

section ComplexAnalyticNs64

variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : MatrixLinearNs1134 g m}
  {v1 : complexAnalyticDef_90 g} {C : ComplexAnalyticNs122 U v1} {α : ℂ → complexAnalyticDef_90 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private lemma ComplexAnalyticNs2.complex_analytic_eq_lem_70 (X : ComplexAnalyticNs2 C α ρ a) (j : m ⊕ PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) :
    IsMatrixLinearEqPred582 X.D fun w => Sum.elim (X.ξ w) (fun e : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g => X.artinGaloisDef_1108 w e.1 e.2) j := by
  refine ⟨X.Q.P j, X.Q.complex_analytic_ne_zero_lem j, fun w hw => ?_⟩
  exact (X.mvpoly_poly_exists_lem_76 w hw).2 j

private lemma ComplexAnalyticNs2.analytic_eq_lem_50 (X : ComplexAnalyticNs2 C α ρ a) (j : m) :
    AnalyticOnNhd ℂ (fun w => X.ξ w j) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.analytic_fld w hw) j

private lemma ComplexAnalyticNs2.analytic_eq_lem_16 (X : ComplexAnalyticNs2 C α ρ a) (p : complexAnalyticDef_106 g) :
    AnalyticOnNhd ℂ (fun w => X.σ w p) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.analytic_fld_4 w hw) p

private lemma ComplexAnalyticNs2.complex_analytic_eq_of_mvpoly_poly_lem_12 (n0 : MatrixLinearNs996) (n1 : WittSubspaceWeightNs10) (X : ComplexAnalyticNs2 C α ρ a)
    {φ : (d1 ⊕ d2 → ℂ) → ℂ} (han : AnalyticOnNhd ℂ φ X.D) (hn : IsMatrixLinearEqPred582 X.D φ)
    {R : Polynomial (MvPolynomial d1 ℂ)} (hR : R ≠ 0)
    (h0 : ∀ u ∈ X.Δ, zmodDef_250 R (fun i => a u (.inl i)) (φ (a u)) = 0) :
    ComplexAnalyticNs22 X.D (fun w i => w (.inl i)) φ := by
  have han' := analytic_eq_of_mvpoly_poly_lem_8 (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ)
    (fun i => analytic_eq_lem (Sum.inl i : d1 ⊕ d2)) han R
  have hn' := complex_analytic_eq_of_mvpoly_poly_lem_6 (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ) n0
    (fun i => mvpoly_poly_eq_lem_1296 n0 X.D (Sum.inl i : d1 ⊕ d2)) hn R
  exact ⟨R, hR, complex_analytic_eq_zero_of_analytic_lem n1 X.abs_ne_zero_of_mvpoly_poly_lem_22 han' hn' h0⟩

private lemma ComplexAnalyticNs2.complex_analytic_eq_lem_878 (X : ComplexAnalyticNs2 C α ρ a) (j : m) : IsMatrixLinearEqPred582 X.D fun w => X.ξ w j := by
  simpa using X.complex_analytic_eq_lem_70 (.inl j)

private lemma ComplexAnalyticNs2.complex_analytic_eq_lem_1028 (X : ComplexAnalyticNs2 C α ρ a) (k l : PolynomialRingsNs1822 g) : IsMatrixLinearEqPred582 X.D fun w => X.artinGaloisDef_1108 w k l := by
  simpa using X.complex_analytic_eq_lem_70 (.inr (k, l))

private lemma ComplexAnalyticNs64.complex_analytic_eq_lem_56 (val_fld_1828 : MvpolyPolyAnalyticStruct) (val_fld_1404 : MvpolyPolyAnalyticStruct2) (X : ComplexAnalyticNs64 C α ρ a) (j : m) :
    IsMatrixLinearEqPred582 X.D fun w => U.x (X.s w) j := by
  obtain ⟨u0, hu0⟩ := X.abs_ne_zero_of_mvpoly_poly_lem_22.ne
  have hT : (X.s '' X.D).Nonempty := ⟨X.s (a u0), a u0, X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu0, rfl⟩
  have h_analytic_hyp_8 : AnalyticOnNhd ℂ (fun v (p : complexAnalyticDef_106 g) => U.x v (C.f p)) C.W := fun v core_arithmetic_eq_lem_15176 =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 v (C.sub core_arithmetic_eq_lem_15176)) (C.f p)
  have hcont : ContinuousOn (fun v => U.x v j) C.W := fun v core_arithmetic_eq_lem_15176 =>
    (analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 v (C.sub core_arithmetic_eq_lem_15176)) j).continuousAt.continuousWithinAt
  obtain ⟨R, ⟨_, ⟨polynomial_rings_lt_lem_158, hw0, rfl⟩, h_step_hyp_14068⟩, hR⟩ := val_fld_1828 (complexAnalyticDef_106 g) C.W (X.s '' X.D)
    (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen h_analytic_hyp_8 C.artin_galois_eq_lem_7100 hcont (C.abs_eq_lem_1334 j)
    (Set.image_subset_iff.2 fun w hw => (X.matrix_linear_eventually_lem_18 w hw).1) hT
  have h_mem_hyp_2098 : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.matrix_linear_eventually_lem_18 w hw).2.2 p
  refine val_fld_1404 (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (complexAnalyticDef_106 g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => U.x (X.s w) j) R X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956 X.abs_ne_zero_of_mvpoly_poly_lem_22.conv.isPreconnected
    (fun i => analytic_eq_lem i)
    (fun k => ⟨X.analytic_eq_lem_50 (C.f k), X.complex_analytic_eq_lem_878 (C.f k)⟩) ⟨polynomial_rings_lt_lem_158, hw0, ?_⟩ ?_
  · rw [← h_mem_hyp_2098 polynomial_rings_lt_lem_158 hw0]
    exact h_step_hyp_14068
  · intro w hw
    show zmodDef_250 R (fun p => X.ξ w (C.f p)) (U.x (X.s w) j) = 0
    rw [← h_mem_hyp_2098 w hw]
    exact hR (X.s w) ⟨w, hw, rfl⟩

private lemma ComplexAnalyticNs64.complex_analytic_mem_lem_120 (n0 : MatrixLinearNs996) (n1 : WittSubspaceWeightNs10) (val_fld_1828 : MvpolyPolyAnalyticStruct) (val_fld_1404 : MvpolyPolyAnalyticStruct2) (X : ComplexAnalyticNs64 C α ρ a) :
    ∀ w ∈ X.D, U.x (X.s w) = X.ξ w := by
  intro w hw
  funext j
  have han : AnalyticOnNhd ℂ (fun w => U.x (X.s w) j - X.ξ w j) X.D := fun w hw =>
    ((analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 _ (C.sub (X.matrix_linear_eventually_lem_18 w hw).1)) j).comp (X.card_ne_zero_of_mvpoly_poly_lem w hw)).sub
      (X.analytic_eq_lem_50 j w hw)
  have hn := complex_analytic_eq_lem_650 n0 (X.complex_analytic_eq_lem_56 val_fld_1828 val_fld_1404 j) (X.complex_analytic_eq_lem_878 j)
  refine sub_eq_zero.1 (complex_analytic_eq_zero_of_analytic_lem n1 X.abs_ne_zero_of_mvpoly_poly_lem_22 han hn (fun u hu => ?_) w hw)
  simp [X.val_prod_le_lem u hu, (X.val u hu).2.1]

private lemma ComplexAnalyticNs64.complex_analytic_mem_lem (n0 : MatrixLinearNs996) (n1 : WittSubspaceWeightNs10) (hP : CoreArithmeticNs228 C α ρ a) (X : ComplexAnalyticNs64 C α ρ a) :
    ∀ w ∈ X.D, (X.artinGaloisDef_1108 w).toBlocks₁₂ = sym (X.σ w) * (X.artinGaloisDef_1108 w).toBlocks₂₂ := by
  intro w hw
  ext i j
  have hsym : ∀ k, AnalyticOnNhd ℂ (fun w => sym (X.σ w) i k) X.D ∧
      IsMatrixLinearEqPred582 X.D fun w => sym (X.σ w) i k := by
    intro k
    by_cases h : i ≤ k
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.analytic_eq_lem_16 _, X.prop_fld_968 _⟩
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.analytic_eq_lem_16 _, X.prop_fld_968 _⟩
  have han : AnalyticOnNhd ℂ (fun w => X.artinGaloisDef_1108 w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.artinGaloisDef_1108 w (.inr k) (.inr j)) X.D := fun w hw =>
    (X.convexMeasureDef_704 _ _ w hw).sub (Finset.analyticAt_fun_sum _ fun k _ =>
      ((hsym k).1 w hw).mul (X.convexMeasureDef_704 _ _ w hw))
  have hn : IsMatrixLinearEqPred582 X.D fun w => X.artinGaloisDef_1108 w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.artinGaloisDef_1108 w (.inr k) (.inr j) :=
    complex_analytic_eq_lem_650 n0 (X.complex_analytic_eq_lem_1028 _ _) (sum_mem_lem_620 n0 _ fun k _ => complex_analytic_eq_lem_1020 n0 (hsym k).2 (X.complex_analytic_eq_lem_1028 _ _))
  have hz := complex_analytic_eq_zero_of_analytic_lem n1 X.abs_ne_zero_of_mvpoly_poly_lem_22 han hn (fun u hu => ?_) w hw
  · simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, sub_eq_zero] using hz
  have core_arithmetic_eq_lem_15176 : α u ∈ U.Ω := C.sub (hP.mem (X.sub hu))
  have hfl := congrArg (fun M => M i j) (C.flag (α u) core_arithmetic_eq_lem_15176)
  simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Matrix.of_apply] at hfl
  simp only [(X.val u hu).1, (X.val u hu).2.2, ComplexAnalyticNs122.G, Matrix.smul_apply, smul_eq_mul]
  rw [hfl, Finset.mul_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma ComplexAnalyticNs2.deriv_eq_zero_of_analytic_lem_2 (n0 : MatrixLinearNs996) (n1 : WittSubspaceWeightNs10) (polynomial_rings_le_lem_1608 : ArtinGaloisNs2224)
    (X : ComplexAnalyticNs2 C α ρ a) {φ : (d1 ⊕ d2 → ℂ) → ℂ} {ψ : ℂ → ℂ} (han : AnalyticOnNhd ℂ φ X.D)
    (hn : IsMatrixLinearEqPred582 X.D φ) (hψ : ComplexAnalyticNs22 (ball 0 ρ) (fun u i => a u (.inl i)) ψ)
    (zmodDef_48 : ∀ u ∈ X.Δ, φ (a u) = ψ u) :
    ∀ w ∈ X.D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0 := by
  obtain ⟨R, hR, h_norm_le_hyp_36⟩ := hψ
  have halg := X.complex_analytic_eq_of_mvpoly_poly_lem_12 n0 n1 han hn hR fun u hu => by
    rw [zmodDef_48 u hu]
    exact h_norm_le_hyp_36 u (X.sub hu)
  exact polynomial_rings_le_lem_1608.2 d1 d2 X.D φ X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956 han halg

private lemma ComplexAnalyticNs64.deriv_eq_zero_lem_68 (n0 : MatrixLinearNs996) (n1 : WittSubspaceWeightNs10) (polynomial_rings_le_lem_1608 : ArtinGaloisNs2224) (hP : CoreArithmeticNs228 C α ρ a)
    (X : ComplexAnalyticNs64 C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.σ w z = 0 :=
  deriv_eq_zero_of_diff_lem_12 (X.analytic_fld_4 w hw).differentiableAt fun p =>
    X.deriv_eq_zero_of_analytic_lem_2 n0 n1 polynomial_rings_le_lem_1608 (X.analytic_eq_lem_16 p) (X.prop_fld_968 p) (hP.prop_fld_2358 p)
      (fun u hu => by simp [(X.val u hu).1]) w hw z hz

private lemma ComplexAnalyticNs64.deriv_eq_zero_lem_92 (n0 : MatrixLinearNs996) (n1 : WittSubspaceWeightNs10) (polynomial_rings_le_lem_1608 : ArtinGaloisNs2224) (hP : CoreArithmeticNs228 C α ρ a)
    (X : ComplexAnalyticNs64 C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.s w z = 0 := by
  have h_step_hyp_13802 := (X.matrix_linear_eventually_lem_18 w hw).1
  have h_diff_hyp_104 : DifferentiableAt ℂ (fun v (p : complexAnalyticDef_106 g) => U.x v (C.f p)) (X.s w) :=
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 _ (C.sub h_step_hyp_13802)) (C.f p)).differentiableAt
  have artin_galois_eq_lem_3870 : DifferentiableAt ℂ X.s w := (X.card_ne_zero_of_mvpoly_poly_lem w hw).differentiableAt
  have heq : (fun v (p : complexAnalyticDef_106 g) => U.x v (C.f p)) ∘ X.s =ᶠ[𝓝 w] fun y p => X.ξ y (C.f p) :=
    Filter.eventually_of_mem (X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956.mem_nhds hw) fun y hy =>
      funext fun p => (X.matrix_linear_eventually_lem_18 y hy).2.2 p
  have h_diff_hyp_14 : DifferentiableAt ℂ (fun y (p : complexAnalyticDef_106 g) => X.ξ y (C.f p)) w :=
    (analyticAt_pi_iff.2 fun p => X.analytic_eq_lem_50 (C.f p) w hw).differentiableAt
  have witt_subspace_eq_zero_lem_174 : fderiv ℂ (fun y (p : complexAnalyticDef_106 g) => X.ξ y (C.f p)) w z = 0 :=
    deriv_eq_zero_of_diff_lem_12 h_diff_hyp_14 fun p =>
      X.deriv_eq_zero_of_analytic_lem_2 n0 n1 polynomial_rings_le_lem_1608 (X.analytic_eq_lem_50 (C.f p)) (X.complex_analytic_eq_lem_878 (C.f p))
        (hP.abs_eq_lem_1334 (C.f p)) (fun u hu => by simp [(X.val u hu).2.1]) w hw z hz
  apply C.artin_galois_eq_lem_7100 _ h_step_hyp_13802
  rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w h_diff_hyp_104 artin_galois_eq_lem_3870, heq.fderiv_eq, witt_subspace_eq_zero_lem_174]

end ComplexAnalyticNs64

theorem complex_analytic_eq_lem_958 : IsComplexAnalyticEqPred100 := by
  intro n0 n1 val_fld_1828 val_fld_1404 polynomial_rings_le_lem_1608 g m d1 d2 _ _ _ U v1 C α ρ a hP X w hw
  exact ⟨X.complex_analytic_mem_lem_120 n0 n1 val_fld_1828 val_fld_1404 w hw, X.complex_analytic_mem_lem n0 n1 hP w hw, fun z hz =>
    ⟨X.deriv_eq_zero_lem_68 n0 n1 polynomial_rings_le_lem_1608 hP w hw z hz, X.deriv_eq_zero_lem_92 n0 n1 polynomial_rings_le_lem_1608 hP w hw z hz⟩⟩

end MatrixLinearNs2372.MatrixLinearNs1428
