import Proofs.MvPolynomial.MvpolyMatrixDetDefs3

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_6671.aux_sym_298
open aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475

section Closure
variable {d : Type} {D : Set (d → ℂ)}

private def matrixComplexDef_93 {n p : Type} (D : Set (d → ℂ)) (M : (d → ℂ) → Matrix n p ℂ) : Prop :=
  ∀ i j, complexDef_202 D fun w => M w i j

private theorem of_complex_lem_748 (h0 : aux_sym_3759) {φ ψ : (d → ℂ) → ℂ} (hφ : complexDef_202 D φ) (hψ : complexDef_202 D ψ) :
    complexDef_202 D fun w => φ w + ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).1

private theorem of_complex_lem_955 (h0 : aux_sym_3759) {φ ψ : (d → ℂ) → ℂ} (hφ : complexDef_202 D φ) (hψ : complexDef_202 D ψ) :
    complexDef_202 D fun w => φ w * ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).2

private theorem of_complex_lem_944 (h0 : aux_sym_3759) (z : ℂ) : complexDef_202 D fun _ => z := by
  have h := (h0 _ d D id).2.1 (MvPolynomial.C z)
  simp only [MvPolynomial.eval_C] at h
  exact h

private theorem sum_mem_of_complex_finset_lem_5 (h0 : aux_sym_3759) {κ : Type} (s : Finset κ) {f : κ → (d → ℂ) → ℂ}
    (hf : ∀ k, complexDef_202 D (f k)) : complexDef_202 D fun w => ∑ k ∈ s, f k w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using of_complex_lem_944 h0 (D := D) 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact of_complex_lem_748 h0 (hf k) ih

private theorem mvpoly_matrix_eq_lem_11 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    A.det = MvPolynomial.eval (fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ).det ∧
      ∀ i j, A.adjugate i j =
        MvPolynomial.eval (fun e : n × n => A e.1 e.2) ((mvPolynomialX n n ℂ).adjugate i j) := by
  have hX : (MvPolynomial.eval fun e : n × n => A e.1 e.2).mapMatrix (mvPolynomialX n n ℂ) = A := by
    ext i j
    simp [mvPolynomialX]
  refine ⟨?_, fun i j => ?_⟩
  · rw [RingHom.map_det, hX]
  · have h := congrFun (congrFun (RingHom.map_adjugate
      (MvPolynomial.eval fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ)) i) j
    rw [hX] at h
    rw [← h]
    rfl

private theorem of_matrix_complex_lem_103 (h0 : aux_sym_3759) {n p q : Type} [Fintype p] {A : (d → ℂ) → Matrix n p ℂ}
    {B : (d → ℂ) → Matrix p q ℂ} (hA : matrixComplexDef_93 D A) (hB : matrixComplexDef_93 D B) :
    matrixComplexDef_93 D fun w => A w * B w := by
  intro i j
  simp only [Matrix.mul_apply]
  exact sum_mem_of_complex_finset_lem_5 h0 _ fun k => of_complex_lem_955 h0 (hA i k) (hB k j)

private theorem of_matrix_complex_lem_7 (h0 : aux_sym_3759) {n p : Type} {A B : (d → ℂ) → Matrix n p ℂ}
    (hA : matrixComplexDef_93 D A) (hB : matrixComplexDef_93 D B) : matrixComplexDef_93 D fun w => A w - B w := by
  intro i j
  have h := of_complex_lem_748 h0 (hA i j) (of_complex_lem_955 h0 (of_complex_lem_944 h0 (-1)) (hB i j))
  simpa [sub_eq_add_neg] using h

private theorem sum_of_matrix_complex_lem_3 (h0 : aux_sym_3759) {κ n p : Type} [Fintype κ] {φ : κ → (d → ℂ) → ℂ}
    {B : κ → (d → ℂ) → Matrix n p ℂ} (hφ : ∀ k, complexDef_202 D (φ k)) (hB : ∀ k, matrixComplexDef_93 D (B k)) :
    matrixComplexDef_93 D fun w => ∑ k, φ k w • B k w := by
  intro i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact sum_mem_of_complex_finset_lem_5 h0 _ fun k => of_complex_lem_955 h0 (hφ k) (hB k i j)

private theorem of_matrix_det_lem_53 (h0 : aux_sym_3759) {n : Type} [Fintype n] [DecidableEq n]
    {A : (d → ℂ) → Matrix n n ℂ} (hA : matrixComplexDef_93 D A) (aux_sym_6395 : ∀ w ∈ D, (A w).det ≠ 0) :
    matrixComplexDef_93 D fun w => (A w)⁻¹ := by
  intro i j
  have hφ : ∀ e : n × n, complexDef_202 D fun w => A w e.1 e.2 := fun e => hA e.1 e.2
  have hd : complexDef_202 D fun w => (A w).det := by
    simp only [fun w => (mvpoly_matrix_eq_lem_11 (A w)).1]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hadj : complexDef_202 D fun w => (A w).adjugate i j := by
    simp only [fun w => (mvpoly_matrix_eq_lem_11 (A w)).2 i j]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hinv := (h0 _ d D id).2.2.2.1 _ hd aux_sym_6395
  have h := of_complex_lem_955 h0 hinv hadj
  simpa [Matrix.inv_def, Ring.inverse_eq_inv] using h

end Closure

section AuxStruct121
variable {g : AuxStruct92} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : AuxNs2909 g m} {v1 : complexDef_360 g}
  {C : AuxNs4271 U v1} {α : ℂ → complexDef_360 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private theorem det_complex_ne_zero_lem_6 :
    matrixDef_329 ℂ C.G C.W ∧ ∀ v ∈ C.W, (C.G v).det ≠ 0 := by
  refine ⟨fun i j v aux_sym_6589 => ?_, fun v aux_sym_6589 => ?_⟩
  · have h := ((C.complex_fld_19 v aux_sym_6589).inv (C.ne v aux_sym_6589).1).mul (C.complex_fld_14 i j v (C.sub aux_sym_6589))
    exact h
  · simp [AuxNs4271.G, (C.ne v aux_sym_6589).1, (C.ne v aux_sym_6589).2]

private theorem det_complex_ne_zero_lem_7 (X : AuxStruct121 C α ρ a) :
    matrixDef_329 ℂ (fun w => C.G (X.s w)) X.D ∧ ∀ w ∈ X.D, (C.G (X.s w)).det ≠ 0 := by
  refine ⟨fun i j w hw => ?_, fun w hw => det_complex_ne_zero_lem_6.2 _ (X.aux_sym_1312 w hw).1⟩
  exact (det_complex_ne_zero_lem_6.1 i j _ (X.aux_sym_1312 w hw).1).comp (X.aux_sym_6307 w hw)

private theorem complex_deriv_eq_lem_61 (X : AuxStruct121 C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) :
    aux_sym_1133 ℂ (fun y => C.G (X.s y)) w v = C.G (X.s w) *
      ∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) • C.B k (X.s w) := by
  have h_step_12165 := (X.aux_sym_1312 w hw).1
  have hchain : aux_sym_1133 ℂ (fun y => C.G (X.s y)) w v = aux_sym_1133 ℂ C.G (X.s w) (fderiv ℂ X.s w v) := by
    ext i j
    have hG := (det_complex_ne_zero_lem_6.1 i j _ h_step_12165).differentiableAt
    have hs := (X.aux_sym_6307 w hw).differentiableAt
    simp only [aux_sym_1133, of_apply]
    rw [show (fun y => C.G (X.s y) i j) = (fun v => C.G v i j) ∘ X.s from rfl,
      fderiv_comp w hG hs, ContinuousLinearMap.comp_apply]
  rw [hchain]
  exact C.conn _ h_step_12165 _

private theorem complex_deriv_lem_94 (X : AuxStruct121 C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) (k : aux_sym_6959 g) :
    fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) =
      fderiv ℂ (fun y => X.ξ y (C.f k)) w v := by
  have h_step_12165 := (X.aux_sym_1312 w hw).1
  have hx : DifferentiableAt ℂ (fun y => U.x y (C.f k)) (X.s w) :=
    (analyticAt_pi_iff.mp (U.aux_sym_5420 _ (C.sub h_step_12165)) (C.f k)).differentiableAt
  have hs := (X.aux_sym_6307 w hw).differentiableAt
  have heq : (fun y => U.x (X.s y) (C.f k)) =ᶠ[𝓝 w] fun y => X.ξ y (C.f k) :=
    Filter.eventually_of_mem (X.aux_sym_8474.fld_1737.mem_nhds hw) fun y hy => (X.aux_sym_1312 y hy).2.2 k
  rw [← heq.fderiv_eq, show (fun y => U.x (X.s y) (C.f k)) = (fun y => U.x y (C.f k)) ∘ X.s from rfl,
    fderiv_comp w hx hs, ContinuousLinearMap.comp_apply]

private theorem complex_deriv_eq_lem_33 (h1 : aux_sym_4540) (h2 : aux_sym_9513) [DecidableEq d1] [DecidableEq d2] (X : AuxStruct121 C α ρ a)
    (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (i : d1 ⊕ d2) :
    aux_sym_165 X.c i w = aux_sym_1133 ℂ X.aux_sym_7426 w (Pi.single i 1) * (X.aux_sym_7426 w)⁻¹ - X.aux_sym_7426 w *
      (∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w (Pi.single i 1)) •
        C.B k (X.s w)) * (X.aux_sym_7426 w)⁻¹ := by
  obtain ⟨hK, h_step_6135⟩ := det_complex_ne_zero_lem_7 X
  have hunit : IsUnit (C.G (X.s w)).det := isUnit_iff_ne_zero.mpr (h_step_6135 w hw)
  have h_step_3759 : matrixDef_329 ℂ (fun y => (C.G (X.s y))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun y => C.G (X.s y)) hK).2.2 h_step_6135
  have aux_sym_8200 := ((h1 ℂ _ X.D).1 _ _ _ X.aux_sym_7426 _ X.aux_sym_8735 h_step_3759).2 w hw (Pi.single i 1)
  have hinv := (h2 ℂ _ _ (fun y => C.G (X.s y)) w (Pi.single i 1)
    (fun p q => (hK p q).mono (Set.singleton_subset_iff.mpr hw)) (h_step_6135 w hw)).1
  have h_step_14939 : (C.G (X.s w))⁻¹ * C.G (X.s w) = 1 := Matrix.nonsing_inv_mul _ hunit
  unfold aux_sym_165 AuxStruct121.c
  rw [aux_sym_8200, hinv, complex_deriv_eq_lem_61 X w hw, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hunit]
  simp only [add_mul, mul_neg, neg_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc, h_step_14939, Matrix.one_mul, sub_eq_add_neg]

private theorem aux_lem_31965 (X : AuxStruct121 C α ρ a) :
    (∀ j, complexDef_202 X.D fun w => X.ξ w j) ∧ matrixComplexDef_93 X.D X.aux_sym_7426 := by
  have aux_sym_8036 : ∀ j, X.Q.P j ≠ 0 := by
    intro j hj
    have hlc := X.Q.lc j
    rw [hj, Polynomial.leadingCoeff_zero, zero_dvd_iff] at hlc
    exact X.Q.ne hlc
  exact ⟨fun j => ⟨X.Q.P (.inl j), aux_sym_8036 _, fun w hw => (X.aux_sym_2835 w hw).2 (.inl j)⟩,
    fun p q => ⟨X.Q.P (.inr (p, q)), aux_sym_8036 _, fun w hw => (X.aux_sym_2835 w hw).2 (.inr (p, q))⟩⟩

private theorem aux_lem_23111 (h_step_30231 : mvpolyPolyComplexDef_6) (h2b : mvpolyPolyComplexDef_13) (X : AuxStruct121 C α ρ a) (k : aux_sym_6959 g) :
    matrixComplexDef_93 X.D fun w => C.B k (X.s w) := by
  intro i j
  have h_step_39579 : AnalyticOnNhd ℂ (fun y p => U.x y (C.f p)) C.W := fun v aux_sym_6589 =>
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp (U.aux_sym_5420 v (C.sub aux_sym_6589)) (C.f p)
  have hT : X.s '' X.D ⊆ C.W := by
    rintro _ ⟨w, hw, rfl⟩
    exact (X.aux_sym_1312 w hw).1
  have h_step_9666 : (X.s '' X.D).Nonempty := by
    obtain ⟨u, hu⟩ := X.aux_sym_8474.ne
    exact ⟨_, _, X.aux_sym_8474.maps hu, rfl⟩
  obtain ⟨R, ⟨_, ⟨aux_sym_6643, hw0, rfl⟩, h_step_12408⟩, hRT⟩ := h_step_30231 (aux_sym_6959 g) C.W (X.s '' X.D)
    (fun y p => U.x y (C.f p)) (fun v => C.B k v i j) C.isOpen h_step_39579 C.aux_sym_7565
    (C.complex_fld_8 k i j).continuousOn (C.aux_sym_5550 k i j) hT h_step_9666
  have hx : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.aux_sym_1312 w hw).2.2 p
  have h_step_54810 := (aux_lem_31965 X).1
  refine h2b (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (aux_sym_6959 g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => C.B k (X.s w) i j) R X.aux_sym_8474.fld_1737 X.aux_sym_8474.conv.isPreconnected
    (fun l => analyticOnNhd_pi_iff.mp (analyticOnNhd_id (𝕜 := ℂ)) l)
    (fun p => ⟨analyticOnNhd_pi_iff.mp X.complex_fld (C.f p), h_step_54810 (C.f p)⟩) ⟨aux_sym_6643, hw0, ?_⟩ ?_
  · rw [← hx aux_sym_6643 hw0]
    exact h_step_12408
  · intro w hw
    have h := hRT (X.s w) ⟨w, hw, rfl⟩
    show aux_sym_7206 R (fun p => X.ξ w (C.f p)) (C.B k (X.s w) i j) = 0
    rw [← hx w hw]
    exact h

end AuxStruct121

theorem aux_lem_2312 : auxDef_981 := by
  intro h1 h2 h0 h_step_30231 h2b h4 g m d1 d2 _ _ _ _ _ U v1 C α ρ a X
  obtain ⟨hK, h_step_6135⟩ := det_complex_ne_zero_lem_7 X
  have h_step_12532 : ∀ w ∈ X.D, (X.aux_sym_7426 w).det ≠ 0 := fun w hw => (X.aux_sym_1312 w hw).2.1
  have h_step_3759 : matrixDef_329 ℂ (fun w => (C.G (X.s w))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun w => C.G (X.s w)) hK).2.2 h_step_6135
  obtain ⟨h_step_54810, h_step_14356⟩ := aux_lem_31965 X
  have hopen : IsOpen X.D := X.aux_sym_8474.fld_1737
  refine ⟨((h1 ℂ _ X.D).1 _ _ _ X.aux_sym_7426 _ X.aux_sym_8735 h_step_3759).1, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp [AuxStruct121.c, h_step_12532 w hw, h_step_6135 w hw]
  · intro u hu
    have hmem := X.aux_sym_8474.maps hu
    have aux_sym_6395 := h_step_6135 _ hmem
    rw [X.aux_sym_5600 u hu] at aux_sym_6395
    simp only [AuxStruct121.c, (X.val u hu).2.2, X.aux_sym_5600 u hu]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr aux_sym_6395)
  · intro i p q
    have h_step_38174 : matrixComplexDef_93 X.D fun w => aux_sym_1133 ℂ X.aux_sym_7426 w (Pi.single i 1) := fun p q =>
      h4.1 _ X.D (fun w => X.aux_sym_7426 w p q) _ hopen (X.aux_sym_8735 p q) (h_step_14356 p q)
    have h_step_37755 : ∀ k, complexDef_202 X.D fun w => fderiv ℂ (fun y => X.ξ y (C.f k)) w (Pi.single i 1) :=
      fun k => h4.1 _ X.D (fun w => X.ξ w (C.f k)) _ hopen (analyticOnNhd_pi_iff.mp X.complex_fld _)
        (h_step_54810 _)
    have key := of_matrix_complex_lem_7 h0 (of_matrix_complex_lem_103 h0 h_step_38174 (of_matrix_det_lem_53 h0 h_step_14356 h_step_12532))
      (of_matrix_complex_lem_103 h0 (of_matrix_complex_lem_103 h0 h_step_14356
        (sum_of_matrix_complex_lem_3 h0 h_step_37755 fun k => aux_lem_23111 h_step_30231 h2b X k))
        (of_matrix_det_lem_53 h0 h_step_14356 h_step_12532))
    obtain ⟨P, hP, h_step_49761⟩ := key p q
    refine ⟨P, hP, fun w hw => ?_⟩
    have h := complex_deriv_eq_lem_33 h1 h2 X w hw i
    simp only [complex_deriv_lem_94 X w hw] at h
    show aux_sym_7206 P (id w) (aux_sym_165 X.c i w p q) = 0
    rw [h]
    exact h_step_49761 w hw
  · intro w hw i hi
    rw [complex_deriv_eq_lem_33 h1 h2 X w hw i, hi]
    simp

end aux_sym_6671.aux_sym_298
