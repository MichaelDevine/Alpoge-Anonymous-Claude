import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714

namespace MatrixLinearNs1946

open MvPolynomial MatrixLinearNs2726 Filter Topology

noncomputable section

variable {ι : Type}

structure PolynomialRingsNs712 (V : ℕ → Submodule ℝ (CoreArithmeticNs2252 ι)) : Prop where
  one : ∀ d, (1 : CoreArithmeticNs2252 ι) ∈ V d
  mono : ∀ {d e : ℕ}, d ≤ e → V d ≤ V e
  mul : ∀ {d e : ℕ} {f g : CoreArithmeticNs2252 ι}, f ∈ V d → g ∈ V e → f * g ∈ V (d + e)

variable {V : ℕ → Submodule ℝ (CoreArithmeticNs2252 ι)}

theorem PolynomialRingsNs712.const (hV : PolynomialRingsNs712 V) (d : ℕ) (c : ℝ) : (fun _ : ι → ℝ => c) ∈ V d := by
  convert (V d).smul_mem c (hV.one d) using 1
  funext x; simp

def MatrixLinearNs1104 (V : ℕ → Submodule ℝ (CoreArithmeticNs2252 ι)) (d : ℕ) (F : (ι → ℝ) → ℂ) : Prop :=
  (fun x => (F x).re) ∈ V d ∧ (fun x => (F x).im) ∈ V d

theorem MatrixLinearNs1104.const (hV : PolynomialRingsNs712 V) (d : ℕ) (c : ℂ) : MatrixLinearNs1104 V d (fun _ => c) := ⟨hV.const d c.re, hV.const d c.im⟩

theorem MatrixLinearNs1104.mono (hV : PolynomialRingsNs712 V) {d e : ℕ} (h : d ≤ e) {F : (ι → ℝ) → ℂ} (hF : MatrixLinearNs1104 V d F) : MatrixLinearNs1104 V e F :=
  ⟨hV.mono h hF.1, hV.mono h hF.2⟩

theorem MatrixLinearNs1104.matrix_linear_eq_lem_206 (hV : PolynomialRingsNs712 V) {d : ℕ} {f : CoreArithmeticNs2252 ι} (hf : f ∈ V d) : MatrixLinearNs1104 V d (fun x => (f x : ℂ)) := by
  refine ⟨?_, ?_⟩
  · exact hf
  · exact hV.const d 0

theorem MatrixLinearNs1104.add {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : MatrixLinearNs1104 V d F) (hG : MatrixLinearNs1104 V d G) :
    MatrixLinearNs1104 V d (fun x => F x + G x) :=
  ⟨by convert (V d).add_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).add_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem MatrixLinearNs1104.core_arithmetic_prop_lem_12 {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : MatrixLinearNs1104 V d F) (hG : MatrixLinearNs1104 V d G) :
    MatrixLinearNs1104 V d (fun x => F x - G x) :=
  ⟨by convert (V d).sub_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).sub_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem MatrixLinearNs1104.mul (hV : PolynomialRingsNs712 V) {d e : ℕ} {F G : (ι → ℝ) → ℂ} (hF : MatrixLinearNs1104 V d F) (hG : MatrixLinearNs1104 V e G) :
    MatrixLinearNs1104 V (d + e) (fun x => F x * G x) :=
  ⟨by convert (V (d + e)).sub_mem (hV.mul hF.1 hG.1) (hV.mul hF.2 hG.2) using 1 <;> funext x <;> simp,
   by convert (V (d + e)).add_mem (hV.mul hF.1 hG.2) (hV.mul hF.2 hG.1) using 1 <;> funext x <;> simp⟩

theorem MatrixLinearNs1104.core_arithmetic_prop_lem_8 {α : Type} (s : Finset α) {d : ℕ} (F : α → (ι → ℝ) → ℂ) (h : ∀ a ∈ s, MatrixLinearNs1104 V d (F a)) :
    MatrixLinearNs1104 V d (fun x => ∑ a ∈ s, F a x) :=
  ⟨by convert (V d).sum_mem (fun a ha => (h a ha).1) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.re_sum],
   by convert (V d).sum_mem (fun a ha => (h a ha).2) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.im_sum]⟩

theorem MatrixLinearNs1104.sum_prod_mem_of_mvpoly_poly_lem (hV : PolynomialRingsNs712 V) {α : Type} [DecidableEq α] (s : Finset α) (dg : α → ℕ) (F : α → (ι → ℝ) → ℂ)
    (h : ∀ a ∈ s, MatrixLinearNs1104 V (dg a) (F a)) : MatrixLinearNs1104 V (∑ a ∈ s, dg a) (fun x => ∏ a ∈ s, F a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using MatrixLinearNs1104.const hV 0 1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp only [Finset.prod_insert ha]
    exact MatrixLinearNs1104.mul hV (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem MatrixLinearNs1104.pow (hV : PolynomialRingsNs712 V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : MatrixLinearNs1104 V d F) (m : ℕ) :
    MatrixLinearNs1104 V (d * m) (fun x => F x ^ m) := by
  induction m with
  | zero => simpa using MatrixLinearNs1104.const hV 0 1
  | succ m ih =>
    simp only [pow_succ]
    rw [Nat.mul_succ]
    exact MatrixLinearNs1104.mul hV ih hF

theorem MatrixLinearNs1104.matrixNormSumDef (hV : PolynomialRingsNs712 V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : MatrixLinearNs1104 V d F) :
    (fun x => Complex.normSq (F x)) ∈ V (2 * d) := by
  rw [two_mul]
  convert (V (d + d)).add_mem (hV.mul hF.1 hF.1) (hV.mul hF.2 hF.2) using 1
  funext x; simp [Complex.normSq_apply]

theorem MatrixLinearNs1104.eval (hV : PolynomialRingsNs712 V) {n : ℕ} (J : (ι → ℝ) → Fin n → ℂ) (matrix_eq_zero_lem_168 : ∀ k, MatrixLinearNs1104 V 4 (fun x => J x k))
    (G : MvPolynomial (Fin n) ℂ) {δ : ℕ} (hG : G.totalDegree ≤ δ) :
    MatrixLinearNs1104 V (4 * δ) (fun x => MvPolynomial.eval (J x) G) := by
  have e : (fun x => MvPolynomial.eval (J x) G) = fun x => ∑ m ∈ G.support, G.coeff m * ∏ i, J x i ^ m i := by
    funext x; exact MvPolynomial.eval_eq' (J x) G
  rw [e]
  refine MatrixLinearNs1104.core_arithmetic_prop_lem_8 _ _ fun m hm => ?_
  have h1 : MatrixLinearNs1104 V (0 + ∑ i, 4 * m i) (fun x => G.coeff m * ∏ i, J x i ^ m i) :=
    MatrixLinearNs1104.mul hV (MatrixLinearNs1104.const hV 0 _) (MatrixLinearNs1104.sum_prod_mem_of_mvpoly_poly_lem hV Finset.univ (fun i => 4 * m i) (fun i x => J x i ^ m i)
      (fun i _ => MatrixLinearNs1104.pow hV (matrix_eq_zero_lem_168 i) (m i)))
  refine MatrixLinearNs1104.mono hV ?_ h1
  rw [zero_add, ← Finset.mul_sum]
  refine Nat.mul_le_mul_left 4 (le_trans ?_ hG)
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

def mvpolyPolyDef_1384 {n : ℕ} (a : Fin n → Fin n) (z : Fin n → ℂ) (e : Fin n → Fin 2 → Fin 2 → ℝ) (i : Fin n) : ℂ :=
  (e i 0 0 : ℂ) * z (a i) + (e i 0 1 : ℂ) - z i * ((e i 1 0 : ℂ) * z (a i) + (e i 1 1 : ℂ))

def mvpolyPolyDef_250 {n : ℕ} (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ G ∈ PolynomialRingsNs1066, Complex.normSq (MvPolynomial.eval j G) + ∑ i, Complex.normSq (mvpolyPolyDef_1384 a z e i)

theorem matrix_linear_mem_of_mvpoly_poly_lem_212 (hV : PolynomialRingsNs712 V) {n δ : ℕ} (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (hG : ∀ G ∈ PolynomialRingsNs1066, G.totalDegree ≤ δ) (J Z : (ι → ℝ) → Fin n → ℂ) (E : (ι → ℝ) → Fin n → Fin 2 → Fin 2 → ℝ)
    (matrix_eq_zero_lem_168 : ∀ k, MatrixLinearNs1104 V 4 (fun x => J x k)) (IsConvexMeasureExistsPred82 : ∀ k, MatrixLinearNs1104 V 1 (fun x => Z x k))
    (hE : ∀ i r s, (fun x => E x i r s) ∈ V 1) :
    (fun x => mvpolyPolyDef_250 PolynomialRingsNs1066 a (J x) (Z x) (E x)) ∈ V (8 * δ + 6) := by
  have h1 : ∀ G ∈ PolynomialRingsNs1066, (fun x => Complex.normSq (MvPolynomial.eval (J x) G)) ∈ V (8 * δ + 6) := fun G hG' =>
    hV.mono (by omega) (MatrixLinearNs1104.matrixNormSumDef hV (MatrixLinearNs1104.eval hV J matrix_eq_zero_lem_168 G (hG G hG')))
  have h2 : ∀ i, (fun x => Complex.normSq (mvpolyPolyDef_1384 a (Z x) (E x) i)) ∈ V (8 * δ + 6) := fun i => by
    have c : ∀ r s, MatrixLinearNs1104 V 1 (fun x => (E x i r s : ℂ)) := fun r s => MatrixLinearNs1104.matrix_linear_eq_lem_206 hV (hE i r s)
    have t1 : MatrixLinearNs1104 V 3 (fun x => (E x i 0 0 : ℂ) * Z x (a i) + (E x i 0 1 : ℂ)) :=
      MatrixLinearNs1104.mono hV (by norm_num) (MatrixLinearNs1104.add (MatrixLinearNs1104.mul hV (c 0 0) (IsConvexMeasureExistsPred82 (a i))) (MatrixLinearNs1104.mono hV (by norm_num) (c 0 1)))
    have t2 : MatrixLinearNs1104 V 3 (fun x => Z x i * ((E x i 1 0 : ℂ) * Z x (a i) + (E x i 1 1 : ℂ))) :=
      MatrixLinearNs1104.mul hV (IsConvexMeasureExistsPred82 i) (MatrixLinearNs1104.add (MatrixLinearNs1104.mul hV (c 1 0) (IsConvexMeasureExistsPred82 (a i))) (MatrixLinearNs1104.mono hV (by norm_num) (c 1 1)))
    exact hV.mono (by omega) (MatrixLinearNs1104.matrixNormSumDef hV (MatrixLinearNs1104.core_arithmetic_prop_lem_12 t1 t2))
  have h3 := (V (8 * δ + 6)).add_mem ((V (8 * δ + 6)).sum_mem h1) ((V (8 * δ + 6)).sum_mem (t := Finset.univ) fun i _ => h2 i)
  convert h3 using 1
  funext x; simp [mvpolyPolyDef_250, Finset.sum_apply]


def MatrixLinearNs1980 (ι : Type) (d : ℕ) : Submodule ℝ (CoreArithmeticNs2252 ι) where
  carrier := {f | ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x F = f x}
  add_mem' := by
    rintro f g ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F + G, (totalDegree_add F G).trans (max_le hF hG), fun x => by simp [hF', hG']⟩
  zero_mem' := ⟨0, by simp, fun x => by simp⟩
  smul_mem' := by
    rintro c f ⟨F, hF, hF'⟩
    refine ⟨C c * F, (totalDegree_mul _ _).trans (by simpa using hF), fun x => ?_⟩
    simp [hF']

theorem MatrixLinearNs1980.matrixLinearDef_1292 : PolynomialRingsNs712 (MatrixLinearNs1980 ι) where
  one d := ⟨1, by simp, fun x => by simp⟩
  mono {d e} h := by
    rintro f ⟨F, hF, hF'⟩
    exact ⟨F, hF.trans h, hF'⟩
  mul {d e f g} := by
    rintro ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F * G, (totalDegree_mul F G).trans (add_le_add hF hG), fun x => by simp [hF', hG']⟩

theorem matrix_linear_mem_lem_1166 [Fintype ι] [DecidableEq ι] (L : List (CoreArithmeticNs2252 ι)) (i : ι) : (fun x : ι → ℝ => x i) ∈ W L :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem W.matrixLinearDef_1292 [Fintype ι] [DecidableEq ι] (al : ArtinGaloisStruct436) (L : List (CoreArithmeticNs2252 ι)) : PolynomialRingsNs712 (fun d => W L ^ d) where
  one d := by
    have h1 : (1 : CoreArithmeticNs2252 ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))
    simpa using Submodule.pow_mem_pow (W L) h1 d
  mono {d e} h := (al.1 ι L 0 d).1 e h
  mul {d e f g} hf hg := by
    show f * g ∈ W L ^ (d + e)
    rw [pow_add]
    exact Submodule.mul_mem_mul hf hg

theorem inj_card_abs_le_lem : ∀ k x : ℕ, MatrixLinearNs610.absDef_436 k x = MatrixLinearNs2726.absDef_436 k x
  | 0, x => rfl
  | k + 1, x => by simp only [MatrixLinearNs610.absDef_436, MatrixLinearNs2726.absDef_436, inj_card_abs_le_lem k x]

abbrev MatrixLinearNs1568 (n : ℕ) : Type := (Fin n × Fin 2 × Fin 2) ⊕ (Fin n × Fin 2)

def c₁ {n : ℕ} (i : Fin n) : MatrixLinearNs1568 n := Sum.inr (i, 0)
def c₂ {n : ℕ} (i : Fin n) : MatrixLinearNs1568 n := Sum.inr (i, 1)

def MatrixLinearNs596 (n : ℕ) : Finset (MatrixLinearNs1568 n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

def submoduleDef_176 {n : ℕ} (x : MatrixLinearNs1568 n → ℝ) : Fin n → ℂ := fun i => MatrixLinearNs610.K.mvpolyPolyDef_626 c₁ c₂ x i

def matrixDef_724 {n : ℕ} (x : MatrixLinearNs1568 n → ℝ) : Fin n → Fin 2 → Fin 2 → ℝ := fun i r s => x (Sum.inl (i, r, s))

def diffOnDiffProdDef {n : ℕ} (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) : CoreArithmeticNs2252 (MatrixLinearNs1568 n) :=
  fun x => mvpolyPolyDef_250 PolynomialRingsNs1066 a (TensorLiouvilleNs66.artinGaloisDef_534 (submoduleDef_176 x)) (submoduleDef_176 x) (matrixDef_724 x)

def IsConvexMeasureExistsPred2 {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) : MatrixLinearNs1568 n → ℝ :=
  Sum.elim (fun e => G e.1 e.2.1 e.2.2) (fun e => if e.2 = 0 then (w e.1).1 else (w e.1).2)

theorem inj_abs_lt_lem_6 (n : ℕ) : Function.Injective (Sum.elim (c₁ (n := n)) c₂) := by
  rintro (i | i) (j | j) h <;> simp [c₁, c₂, Fin.ext_iff] at h ⊢ <;> exact h

theorem card_iff_lem_46 {n : ℕ} (e : Fin n × Fin 2 × Fin 2) : (Sum.inl e : MatrixLinearNs1568 n) ∈ MatrixLinearNs596 n := by simp [MatrixLinearNs596]

theorem card_eq_lem_76 {n : ℕ} (e : Fin n × Fin 2) : (Sum.inr e : MatrixLinearNs1568 n) ∉ MatrixLinearNs596 n := by simp [MatrixLinearNs596]

theorem card_nat_deg_le_lem_18 (n : ℕ) : (MatrixLinearNs596 n).card = 4 * n := by
  rw [MatrixLinearNs596, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  ring

theorem card_eq_lem_628 (n : ℕ) : Fintype.card (MatrixLinearNs1568 n) = 6 * n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

theorem matrix_linear_eq_lem_11276 {n : ℕ} {x y : MatrixLinearNs1568 n → ℝ} (h : ∀ i, i ∉ MatrixLinearNs596 n → x i = y i) : submoduleDef_176 x = submoduleDef_176 y := by
  funext k
  simp only [submoduleDef_176, MatrixLinearNs610.K.mvpolyPolyDef_626]
  rw [h (c₁ k) (card_eq_lem_76 (k, 0)), h (c₂ k) (card_eq_lem_76 (k, 1))]

theorem matrix_linear_eq_lem_4546 {n : ℕ} (x p : MatrixLinearNs1568 n → ℝ) : submoduleDef_176 ((MatrixLinearNs596 n).piecewise x p) = submoduleDef_176 p :=
  matrix_linear_eq_lem_11276 fun i hi => Finset.piecewise_eq_of_notMem _ _ _ hi

theorem matrix_eq_lem_2944 {n : ℕ} (x p : MatrixLinearNs1568 n → ℝ) : matrixDef_724 ((MatrixLinearNs596 n).piecewise x p) = matrixDef_724 x := by
  funext i r s
  exact Finset.piecewise_eq_of_mem _ _ _ (card_iff_lem_46 _)

theorem matrix_linear_eq_of_matrix_lem_184 {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) :
    submoduleDef_176 (IsConvexMeasureExistsPred2 G w) = fun i => MatrixLinearNs610.K.coreArithmeticDef_1264 (w i).1 (w i).2 := by
  funext i
  simp [submoduleDef_176, MatrixLinearNs610.K.mvpolyPolyDef_626, IsConvexMeasureExistsPred2, c₁, c₂]

theorem abs_lt_lem_52 (h_eq_hyp_8928 : MatrixLinearNs610.K.IsMatrixLinearEqPred602) (t u : ℝ) : |(MatrixLinearNs610.K.coreArithmeticDef_1264 t u).re| < 1 ∧ 3 / 4 < (MatrixLinearNs610.K.coreArithmeticDef_1264 t u).im := by
  have h : MatrixLinearNs610.K.coreArithmeticDef_1264 t u ∈ Set.range (fun p : ℝ × ℝ => MatrixLinearNs610.K.coreArithmeticDef_1264 p.1 p.2) := ⟨(t, u), rfl⟩
  rw [h_eq_hyp_8928.2.2.2] at h
  exact h

theorem artin_galois_eq_lem_5492 {w : ℂ} (hw : 0 < w.im) : TensorLiouvilleNs66.artinGaloisDef_834 w = PolynomialRingsNs360.artinGaloisDef_834 w := by
  rw [TensorLiouvilleNs66.artinGaloisDef_834, dif_pos hw, PolynomialRingsNs360.artinGaloisDef_834, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem artin_galois_eq_lem_8444 {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : |z.re| < 1 ∧ 3 / 4 < z.im := by
  refine ⟨by linarith, ?_⟩
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h4 : 1 ≤ ‖z‖ ^ 2 := by nlinarith
  have h5 : z.re * z.re ≤ 1 / 4 := by
    have := abs_le.mp h1
    nlinarith [this.1, this.2]
  nlinarith

theorem matrix_linear_ne_lem_124 (h_eq_hyp_8928 : MatrixLinearNs610.K.IsMatrixLinearEqPred602) {n : ℕ} {x y : MatrixLinearNs1568 n → ℝ} {i : MatrixLinearNs1568 n} (hi : i ∉ MatrixLinearNs596 n) (h : x i ≠ y i) :
    submoduleDef_176 x ≠ submoduleDef_176 y := by
  intro he
  rcases i with e | ⟨k, b⟩
  · exact hi (card_iff_lem_46 e)
  · have hk := congrFun he k
    simp only [submoduleDef_176, MatrixLinearNs610.K.mvpolyPolyDef_626] at hk
    have := @h_eq_hyp_8928.2.2.1 (x (c₁ k), x (c₂ k)) (y (c₁ k), y (c₂ k)) hk
    simp only [Prod.mk.injEq] at this
    fin_cases b
    · exact h this.1
    · exact h this.2

theorem mvpoly_poly_iff_lem_132 {n : ℕ} (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) :
    mvpolyPolyDef_250 PolynomialRingsNs1066 a j z e = 0 ↔ (∀ G ∈ PolynomialRingsNs1066, MvPolynomial.eval j G = 0) ∧ ∀ i, mvpolyPolyDef_1384 a z e i = 0 := by
  have hA : 0 ≤ ∑ G ∈ PolynomialRingsNs1066, Complex.normSq (MvPolynomial.eval j G) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hB : 0 ≤ ∑ i, Complex.normSq (mvpolyPolyDef_1384 a z e i) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [mvpolyPolyDef_250, add_eq_zero_iff_of_nonneg hA hB, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp

theorem poly_eq_lem_94 (MatrixLinearNs1188 : Polynomial (Polynomial ℝ)) (t y : ℝ) :
    (MatrixLinearNs1188.map (Polynomial.mapRingHom Complex.ofRealHom)).evalEval (t : ℂ) (y : ℂ) = ((MatrixLinearNs1188.evalEval t y : ℝ) : ℂ) := by
  simp only [Polynomial.evalEval]
  have h1 : (Polynomial.C (y : ℂ)) = Polynomial.mapRingHom Complex.ofRealHom (Polynomial.C y) := by simp
  rw [h1, Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem poly_eq_lem_360 (MatrixLinearNs1188 : Polynomial (Polynomial ℝ)) (t : ℝ) :
    (MatrixLinearNs1188.map (Polynomial.mapRingHom Complex.ofRealHom)).map (Polynomial.evalRingHom (t : ℂ)) =
      (MatrixLinearNs1188.map (Polynomial.evalRingHom t)).map Complex.ofRealHom := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem matrix_linear_prop_of_mvpoly_poly_lem_282 {n : ℕ} (h_eq_hyp_8928 : MatrixLinearNs610.K.IsMatrixLinearEqPred602) (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (CoreArithmeticNs782 : Finset (Fin n)) (q : MatrixLinearNs1568 n → ℝ)
    (diff_det_eq_of_matrix_lem_6 : ∀ i, 0 < matrixDef_724 q i 0 0 * matrixDef_724 q i 1 1 - matrixDef_724 q i 0 1 * matrixDef_724 q i 1 0)
    (prop_fld_2190 : ∀ i ∈ CoreArithmeticNs782, matrixDef_724 q i 1 0 ≠ 0) (hw : ¬ IsPolyEventuallyPred4 (diffOnDiffProdDef PolynomialRingsNs1066 a) (MatrixLinearNs596 n) q) : IsPolyMatrixDetFrequentlyPred PolynomialRingsNs1066 a CoreArithmeticNs782 (submoduleDef_176 q) := by
  simp only [IsPolyEventuallyPred4, not_forall, Filter.not_eventually] at hw
  obtain ⟨H, hH⟩ := hw
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ x in 𝓝 q, ∀ i, 0 < matrixDef_724 x i 0 0 * matrixDef_724 x i 1 1 - matrixDef_724 x i 0 1 * matrixDef_724 x i 1 0 ∧
      (i ∈ CoreArithmeticNs782 → matrixDef_724 x i 1 0 ≠ 0) := by
    rw [Filter.eventually_all]
    intro i
    have hc1 : Continuous fun x : MatrixLinearNs1568 n → ℝ => matrixDef_724 x i 0 0 * matrixDef_724 x i 1 1 - matrixDef_724 x i 0 1 * matrixDef_724 x i 1 0 := by
      simp only [matrixDef_724]; fun_prop
    have norm_le_lem_26 : Continuous fun x : MatrixLinearNs1568 n → ℝ => matrixDef_724 x i 1 0 := by
      simp only [matrixDef_724]; fun_prop
    refine (continuousAt_const.eventually_lt hc1.continuousAt (diff_det_eq_of_matrix_lem_6 i)).and ?_
    by_cases hi : i ∈ CoreArithmeticNs782
    · exact (norm_le_lem_26.continuousAt.eventually_ne (prop_fld_2190 i hi)).mono fun x hx _ => hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hi
  have hcont : Continuous (submoduleDef_176 : (MatrixLinearNs1568 n → ℝ) → Fin n → ℂ) := by
    refine continuous_pi fun k => ?_
    have h1 := h_eq_hyp_8928.2.1
    have h2 : Continuous fun x : MatrixLinearNs1568 n → ℝ => (x (c₁ k), x (c₂ k)) := by fun_prop
    exact h1.comp h2
  have ht : Tendsto submoduleDef_176 (𝓝[{x | submoduleDef_176 x ≠ submoduleDef_176 q}] q) (𝓝[≠] submoduleDef_176 q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hcont.tendsto q).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun x hx => hx)
  refine ⟨fun i r s => (H (Sum.inl (i, r, s))).map (Polynomial.mapRingHom Complex.ofRealHom),
    ht.frequently (frequently_nhdsWithin_iff.mpr ((hH.and_eventually matrix_linear_eq_of_mvpoly_poly_lem_12).mono ?_))⟩
  rintro x ⟨⟨hg0, ⟨t, ht'⟩, i, hi, hxi⟩, hx⟩
  obtain ⟨h_ne_zero_hyp_1506, h_step_hyp_14068⟩ := (mvpoly_poly_iff_lem_132 PolynomialRingsNs1066 a _ _ _).mp hg0
  refine ⟨⟨fun G hG => h_ne_zero_hyp_1506 G hG, fun i => Matrix.of fun r s => ((matrixDef_724 x i r s : ℝ) : ℂ), (t : ℂ), fun k => ?_⟩,
    matrix_linear_ne_lem_124 h_eq_hyp_8928 hi hxi⟩
  refine ⟨?_, ?_, ?_, fun r s => ?_⟩
  · have hd : (Matrix.of fun r s => ((matrixDef_724 x k r s : ℝ) : ℂ)).det =
        ((matrixDef_724 x k 0 0 * matrixDef_724 x k 1 1 - matrixDef_724 x k 0 1 * matrixDef_724 x k 1 0 : ℝ) : ℂ) := by
      simp [Matrix.det_fin_two]
    rw [hd]
    exact_mod_cast (hx k).1.ne'
  · have := h_step_hyp_14068 k
    simp only [mvpolyPolyDef_1384, sub_eq_zero] at this
    simpa [Matrix.of_apply] using this
  · intro hk
    simp only [Matrix.of_apply]
    exact_mod_cast (hx k).2 hk
  · obtain ⟨h1, h2⟩ := ht' (Sum.inl (k, r, s)) (card_iff_lem_46 _)
    refine ⟨?_, ?_⟩
    · rw [poly_eq_lem_360]
      exact (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr h1
    · simp only [Matrix.of_apply, matrixDef_724]
      rw [poly_eq_lem_94, h2, Complex.ofReal_zero]

theorem matrix_linear_eq_lem_9912 (al : MatrixLinearNs2726.ArtinGaloisStruct436) (h_eq_hyp_8928 : MatrixLinearNs610.K.IsMatrixLinearEqPred602) (mvpolyPolyDef_574 : IsCardLePred72) : ArtinGaloisNs444 := by
  intro n₀ h hh n hn δ PolynomialRingsNs1066 a CoreArithmeticNs782 T MatrixLinearNs1282 h_le_hyp_6126 hT h_mem_hyp_4102 hcard
  by_contra hno
  push_neg at hno
  obtain ⟨K, hK⟩ := h_eq_hyp_8928.1
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = 8 * δ + h + 6 * n + 16 := ⟨_, rfl⟩
  have h_le_hyp_2956 : 16 ≤ S := by omega
  have h_card_hyp_88 : Fintype.card (MatrixLinearNs1568 n) ≤ S := by rw [card_eq_lem_628]; omega
  obtain ⟨L, h_step_hyp_7150, hL⟩ := hK (MatrixLinearNs1568 n) (Fin n) c₁ c₂ S (inj_abs_lt_lem_6 n) h_le_hyp_2956 h_card_hyp_88
  have hg : ∀ z : Fin n → ℂ, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ, z ∈ MatrixLinearNs1282 →
      ((∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ TensorLiouvilleNs66.IsMvpolyPolyPropPred20 PolynomialRingsNs1066 a CoreArithmeticNs782 g z) := by
    intro z
    by_cases hz : z ∈ MatrixLinearNs1282
    · obtain ⟨g, hg⟩ := h_mem_hyp_4102 z hz
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' hz⟩
  choose artinGaloisDef_1108 hgm using hg
  have hc : ∀ w : ℂ, ∃ core_arithmetic_eq_lem_19620 : ℝ × ℝ, |w.re| < 1 → 3 / 4 < w.im → MatrixLinearNs610.K.coreArithmeticDef_1264 core_arithmetic_eq_lem_19620.1 core_arithmetic_eq_lem_19620.2 = w := by
    intro w
    by_cases hw : |w.re| < 1 ∧ 3 / 4 < w.im
    · have hr : w ∈ Set.range (fun p : ℝ × ℝ => MatrixLinearNs610.K.coreArithmeticDef_1264 p.1 p.2) := by rw [h_eq_hyp_8928.2.2.2]; exact hw
      obtain ⟨core_arithmetic_eq_lem_19620, htu⟩ := hr
      exact ⟨core_arithmetic_eq_lem_19620, fun _ _ => htu⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose submoduleDef_248 hcz using hc
  have h_eq_hyp_7932 : ∀ z ∈ MatrixLinearNs1282, submoduleDef_176 (IsConvexMeasureExistsPred2 (artinGaloisDef_1108 z) fun i => submoduleDef_248 (z i)) = z := by
    intro z hz
    rw [matrix_linear_eq_of_matrix_lem_184]
    funext i
    have hb := (hgm z hz).2.2 i
    have artin_galois_eq_lem_2998 := artin_galois_eq_lem_8444 hb.1 hb.2.1 hb.2.2.1
    exact hcz (z i) artin_galois_eq_lem_2998.1 artin_galois_eq_lem_2998.2
  set P : Finset (MatrixLinearNs1568 n → ℝ) := MatrixLinearNs1282.image fun z => IsConvexMeasureExistsPred2 (artinGaloisDef_1108 z) fun i => submoduleDef_248 (z i) with h_step_hyp_50862
  have hinj : Set.InjOn (fun z => IsConvexMeasureExistsPred2 (artinGaloisDef_1108 z) fun i => submoduleDef_248 (z i)) MatrixLinearNs1282 := by
    intro z hz z' hz' he
    have := congrArg submoduleDef_176 he
    simp only at this
    rw [h_eq_hyp_7932 z hz, h_eq_hyp_7932 z' hz'] at this
    exact this
  have hP : P.card = MatrixLinearNs1282.card := Finset.card_image_of_injOn hinj
  have h_mem_hyp_906 : diffOnDiffProdDef PolynomialRingsNs1066 a ∈ W L ^ S := by
    have hV := W.matrixLinearDef_1292 al L
    have matrix_eq_zero_lem_168 : ∀ k, MatrixLinearNs1104 (fun d => W L ^ d) 4 (fun x => TensorLiouvilleNs66.artinGaloisDef_534 (submoduleDef_176 x) k) := fun k => by
      have e : (fun x => TensorLiouvilleNs66.artinGaloisDef_534 (submoduleDef_176 x) k) = fun x => PolynomialRingsNs360.artinGaloisDef_834 (MatrixLinearNs610.K.mvpolyPolyDef_626 c₁ c₂ x k) :=
        funext fun x => artin_galois_eq_lem_5492 (w := submoduleDef_176 x k) (lt_trans (by norm_num : (0 : ℝ) < 3 / 4) (abs_lt_lem_52 h_eq_hyp_8928 (x (c₁ k)) (x (c₂ k))).2)
      rw [e]
      exact ⟨(hL k).2.2.1, (hL k).2.2.2⟩
    have IsConvexMeasureExistsPred82 : ∀ k, MatrixLinearNs1104 (fun d => W L ^ d) 1 (fun x => submoduleDef_176 x k) := fun k =>
      ⟨by show (fun x => (submoduleDef_176 x k).re) ∈ W L ^ 1; rw [pow_one]; exact (hL k).1,
       by show (fun x => (submoduleDef_176 x k).im) ∈ W L ^ 1; rw [pow_one]; exact (hL k).2.1⟩
    have hE : ∀ i r s, (fun x => matrixDef_724 x i r s) ∈ (fun d => W L ^ d) 1 := fun i r s => by
      show (fun x => matrixDef_724 x i r s) ∈ W L ^ 1
      rw [pow_one]
      exact matrix_linear_mem_lem_1166 L (Sum.inl (i, r, s))
    exact hV.mono (by omega) (matrix_linear_mem_of_mvpoly_poly_lem_212 hV PolynomialRingsNs1066 a h_le_hyp_6126 (fun x => TensorLiouvilleNs66.artinGaloisDef_534 (submoduleDef_176 x)) submoduleDef_176 matrixDef_724 matrix_eq_zero_lem_168 IsConvexMeasureExistsPred82 hE)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ p : MatrixLinearNs1568 n → ℝ, ∃ F : MvPolynomial (MatrixLinearNs1568 n) ℝ, F.totalDegree ≤ S ∧
      ∀ x, MvPolynomial.eval x F = diffOnDiffProdDef PolynomialRingsNs1066 a ((MatrixLinearNs596 n).piecewise x p) := by
    intro p
    have hV := MatrixLinearNs1980.matrixLinearDef_1292 (ι := MatrixLinearNs1568 n)
    have matrix_eq_zero_lem_168 : ∀ k, MatrixLinearNs1104 (MatrixLinearNs1980 (MatrixLinearNs1568 n)) 4 (fun x => TensorLiouvilleNs66.artinGaloisDef_534 (submoduleDef_176 ((MatrixLinearNs596 n).piecewise x p)) k) := fun k => by
      simp only [matrix_linear_eq_lem_4546]
      exact MatrixLinearNs1104.const hV 4 _
    have IsConvexMeasureExistsPred82 : ∀ k, MatrixLinearNs1104 (MatrixLinearNs1980 (MatrixLinearNs1568 n)) 1 (fun x => submoduleDef_176 ((MatrixLinearNs596 n).piecewise x p) k) := fun k => by
      simp only [matrix_linear_eq_lem_4546]
      exact MatrixLinearNs1104.const hV 1 _
    have hE : ∀ i r s, (fun x => matrixDef_724 ((MatrixLinearNs596 n).piecewise x p) i r s) ∈ MatrixLinearNs1980 (MatrixLinearNs1568 n) 1 := fun i r s => by
      simp only [matrix_eq_lem_2944]
      exact ⟨X (Sum.inl (i, r, s)), by simp, fun x => by simp [matrixDef_724]⟩
    obtain ⟨F, hF, hF'⟩ := matrix_linear_mem_of_mvpoly_poly_lem_212 hV PolynomialRingsNs1066 a h_le_hyp_6126 _ _ _ matrix_eq_zero_lem_168 IsConvexMeasureExistsPred82 hE
    exact ⟨F, hF.trans (by omega), hF'⟩
  have h_mem_hyp_750 : ArtinGaloisNs2300 K S L (diffOnDiffProdDef PolynomialRingsNs1066 a) (MatrixLinearNs596 n) T P := by
    refine ⟨h_step_hyp_7150, h_mem_hyp_906, hT, matrix_linear_eq_of_mvpoly_poly_lem_444, ?_⟩
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have matrix_linear_eq_lem_13028 := h_eq_hyp_7932 z hz
    refine ⟨?_, ?_, ?_⟩
    · show mvpolyPolyDef_250 PolynomialRingsNs1066 a _ _ _ = 0
      rw [mvpoly_poly_iff_lem_132, matrix_linear_eq_lem_13028]
      refine ⟨(hgm z hz).2.1, fun i => ?_⟩
      have hr := (hgm z hz).2.2 i
      simp only [mvpolyPolyDef_1384, matrixDef_724, IsConvexMeasureExistsPred2, Sum.elim_inl, sub_eq_zero]
      exact hr.2.2.2.2.1
    · intro l hl
      rcases Finset.mem_map.mp hl with ⟨⟨i, r, s⟩, -, rfl⟩
      obtain ⟨⟨m, hm⟩, hle⟩ := (hgm z hz).1 i r s
      exact ⟨hle, m, hm⟩
    · intro p' hp'
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hp'
      refine ⟨fun _ => ?_, fun hoff => ?_⟩
      · by_contra hw
        refine hno z hz ?_
        have hd : ∀ i, 0 < matrixDef_724 ((MatrixLinearNs596 n).piecewise (IsConvexMeasureExistsPred2 (artinGaloisDef_1108 z') fun i => submoduleDef_248 (z' i)) (IsConvexMeasureExistsPred2 (artinGaloisDef_1108 z) fun i => submoduleDef_248 (z i))) i 0 0 *
            matrixDef_724 ((MatrixLinearNs596 n).piecewise (IsConvexMeasureExistsPred2 (artinGaloisDef_1108 z') fun i => submoduleDef_248 (z' i)) (IsConvexMeasureExistsPred2 (artinGaloisDef_1108 z) fun i => submoduleDef_248 (z i))) i 1 1 -
            matrixDef_724 ((MatrixLinearNs596 n).piecewise (IsConvexMeasureExistsPred2 (artinGaloisDef_1108 z') fun i => submoduleDef_248 (z' i)) (IsConvexMeasureExistsPred2 (artinGaloisDef_1108 z) fun i => submoduleDef_248 (z i))) i 0 1 *
            matrixDef_724 ((MatrixLinearNs596 n).piecewise (IsConvexMeasureExistsPred2 (artinGaloisDef_1108 z') fun i => submoduleDef_248 (z' i)) (IsConvexMeasureExistsPred2 (artinGaloisDef_1108 z) fun i => submoduleDef_248 (z i))) i 1 0 := by
          intro i
          rw [matrix_eq_lem_2944]
          have hr := (hgm z' hz').2.2 i
          have := hr.2.2.2.1
          rw [Matrix.det_fin_two] at this
          exact this
        have hc : ∀ i ∈ CoreArithmeticNs782, matrixDef_724 ((MatrixLinearNs596 n).piecewise (IsConvexMeasureExistsPred2 (artinGaloisDef_1108 z') fun i => submoduleDef_248 (z' i)) (IsConvexMeasureExistsPred2 (artinGaloisDef_1108 z) fun i => submoduleDef_248 (z i))) i 1 0 ≠ 0 := by
          intro i hi
          rw [matrix_eq_lem_2944]
          exact ((hgm z' hz').2.2 i).2.2.2.2.2 hi |>.2
        have := matrix_linear_prop_of_mvpoly_poly_lem_282 h_eq_hyp_8928 PolynomialRingsNs1066 a CoreArithmeticNs782 _ hd hc hw
        rwa [matrix_linear_eq_lem_4546, matrix_linear_eq_lem_13028] at this
      · have e : z = z' := matrix_linear_eq_lem_13028.symm.trans ((matrix_linear_eq_lem_11276 hoff).trans (h_eq_hyp_7932 z' hz'))
        subst e
        rfl
  have h_step_hyp_51620 := mvpolyPolyDef_574 8 K (MatrixLinearNs1568 n) S L (diffOnDiffProdDef PolynomialRingsNs1066 a) (MatrixLinearNs596 n) T P h_mem_hyp_750
  rw [hP, card_nat_deg_le_lem_18] at h_step_hyp_51620
  have h_step_hyp_10166 : MatrixLinearNs2726.absDef_436 (4 * n + 8 + 11) S ≤ nu_2 n₀ h δ := by
    have e : nu_2 n₀ h δ = MatrixLinearNs2726.absDef_436 (4 * n₀ + 19) (8 * δ + h + 6 * n₀ + 16) := by rw [nu_2, inj_card_abs_le_lem]
    rw [e]
    exact (al.2.2 (4 * n + 8 + 11) (4 * n₀ + 19) S (8 * δ + h + 6 * n₀ + 16)).2.1 (by omega) (by omega)
  have h_step_hyp_57022 : ((MatrixLinearNs2726.absDef_436 (4 * n + 8 + 11) S : ℕ) : ℝ) ≤ ((nu_2 n₀ h δ : ℕ) : ℝ) := Nat.cast_le.mpr h_step_hyp_10166
  have h_prime_mem_hyp_6 : T ^ (1 / (S : ℝ)) ≤ T ^ ((1 : ℝ) / h) := by
    apply Real.rpow_le_rpow_of_exponent_le hT
    apply one_div_le_one_div_of_le (by exact_mod_cast hh)
    exact Nat.cast_le.mpr (by omega)
  have h0 : (0 : ℝ) ≤ T ^ (1 / (S : ℝ)) := Real.rpow_nonneg (by linarith) _
  have h_deriv_hyp_28 : (0 : ℝ) ≤ ((nu_2 n₀ h δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul h_step_hyp_57022 h_prime_mem_hyp_6 h0 h_deriv_hyp_28
  exact absurd (lt_of_le_of_lt (le_trans h_step_hyp_51620 hm) hcard) (lt_irrefl _)
end

end MatrixLinearNs1946

theorem matrix_linear_eq_lem_9912 (al : MatrixLinearNs2726.ArtinGaloisStruct436) (h_eq_hyp_8928 : MatrixLinearNs610.K.IsMatrixLinearEqPred602) (mvpolyPolyDef_574 : IsCardLePred72) : ArtinGaloisNs444 := MatrixLinearNs1946.matrix_linear_eq_lem_9912 al h_eq_hyp_8928 mvpolyPolyDef_574

end ArtinGaloisNs1714
