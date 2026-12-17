module
public import Proofs.MvPolynomial.MvpolyMatrixDet82
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype Matrix
open scoped Nat

namespace AuxStruct121

variable {σ κ : Type}

def mvpolyMatrixDef_5 {ι : Type} (T : Finset σ) (e : ι → MvPolynomial σ ℤ) (x : σ → ℂ) : Matrix ι T ℂ :=
  Matrix.of fun i j => aeval x (pderiv (j : σ) (e i))

theorem mvpoly_matrix_eq_lem_16 [DecidableEq σ] (T : Finset σ) (e : T → MvPolynomial σ ℤ) (x : σ → ℂ) :
    aeval x (Matrix.of fun i j : T => pderiv (j : σ) (e i)).det = (mvpolyMatrixDef_5 T e x).det := by
  rw [AlgHom.map_det]
  rfl

theorem aeval_eq_zero_of_mvpoly_lem_10 [Fintype κ] {f : κ → MvPolynomial σ ℤ} {x : σ → ℂ}
    (hf : ∀ j, aeval x (f j) = 0) {F : MvPolynomial σ ℤ} (hF : F ∈ Ideal.span (Set.range f)) :
    aeval x F = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hF
  simp [map_sum, hf]

theorem mvpoly_aeval_eq_of_complex_lem_3 [Fintype κ] {c Q : κ → MvPolynomial σ ℤ} {x : σ → ℂ}
    (hQ : ∀ k, aeval x (Q k) = 0) (v : σ) :
    aeval x (pderiv v (∑ k, c k * Q k)) = ∑ k, aeval x (c k) * aeval x (pderiv v (Q k)) := by
  simp [map_sum, hQ]

theorem det_sum_eq_of_matrix_lem_4 {n m R : Type} [Fintype n] [DecidableEq n] [Fintype m] [CommRing R]
    (C : Matrix n m R) (D : Matrix m n R) :
    (C * D).det = ∑ s : n → m, (∏ i, C i (s i)) * (D.submatrix s id).det := by
  classical
  have aux_sym_10077 : C * D = fun i => ∑ k, C i k • D k := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  calc (C * D).det = Matrix.detRowAlternating (fun i => ∑ k, C i k • D k) := by rw [← aux_sym_10077]; rfl
    _ = ∑ s : n → m, Matrix.detRowAlternating (fun i => C i (s i) • D (s i)) :=
        (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap.map_sum _
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← smul_eq_mul]
        exact (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap.map_smul_univ
          (fun i => C i (s i)) (fun i => D (s i))

theorem det_ne_zero_of_mvpoly_ideal_lem [DecidableEq σ] [Fintype κ] {T : Finset σ} {f : κ → MvPolynomial σ ℤ}
    {x : σ → ℂ} (hf : ∀ j, aeval x (f j) = 0) {e : T → MvPolynomial σ ℤ}
    (he : ∀ i, e i ∈ Ideal.span (Set.range f)) (aux_sym_6395 : (mvpolyMatrixDef_5 T e x).det ≠ 0) :
    ∃ s : T → κ, (mvpolyMatrixDef_5 T (f ∘ s) x).det ≠ 0 := by
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.mp (he i)
  have hM : mvpolyMatrixDef_5 T e x = Matrix.of (fun i k => aeval x (c i k)) * mvpolyMatrixDef_5 T f x := by
    ext i j
    simp only [mvpolyMatrixDef_5, Matrix.of_apply, Matrix.mul_apply]
    rw [← hc i]
    exact mvpoly_aeval_eq_of_complex_lem_3 hf j
  rw [hM, det_sum_eq_of_matrix_lem_4] at aux_sym_6395
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_6395
  exact ⟨s, right_ne_zero_of_mul hs⟩

theorem mvpoly_ideal_ne_zero_of_det_lem [DecidableEq σ] [Fintype κ] {T : Finset σ} {f : κ → MvPolynomial σ ℤ} {x : σ → ℂ}
    (hf : ∀ j, aeval x (f j) = 0) {e : T → MvPolynomial σ ℤ} {h : MvPolynomial σ ℤ}
    (hc : auxDef_8023 (Ideal.span (Set.range f)) T e h x) {s : T → κ} (hs : (mvpolyMatrixDef_5 T (f ∘ s) x).det ≠ 0) :
    ∃ u : MvPolynomial σ ℤ, aeval x u ≠ 0 ∧ ∀ j, f j * u ∈ Ideal.span (Set.range (f ∘ s)) := by
  obtain ⟨he, hh, hx⟩ := hc
  rw [map_mul, mvpoly_matrix_eq_lem_16] at hx
  have hhx : aeval x h ≠ 0 := left_ne_zero_of_mul hx
  have h_step_26741 : (mvpolyMatrixDef_5 T e x).det ≠ 0 := right_ne_zero_of_mul hx
  have hex : ∀ i, aeval x (e i) = 0 := fun i => aeval_eq_zero_of_mvpoly_lem_10 hf (he i)
  choose a ha using fun t : T =>
    Ideal.mem_span_range_iff_exists_fun.mp (hh _ (Ideal.subset_span ⟨s t, rfl⟩))
  set A : Matrix T T (MvPolynomial σ ℤ) := Matrix.of a with hA
  have hM : aeval x h • mvpolyMatrixDef_5 T (f ∘ s) x = A.map (aeval x) * mvpolyMatrixDef_5 T e x := by
    ext t j
    have hd := mvpoly_aeval_eq_of_complex_lem_3 (c := a t) hex j
    rw [ha t] at hd
    simp only [pderiv_mul, map_add, map_mul, hf, mul_zero, zero_add] at hd
    simpa [mvpolyMatrixDef_5, Matrix.mul_apply, hA] using hd
  have hδ : aeval x A.det ≠ 0 := by
    have aux_sym_6395 := congrArg Matrix.det hM
    rw [Matrix.det_smul, Matrix.det_mul] at aux_sym_6395
    rw [AlgHom.map_det]
    intro h0
    have h_step_51736 : (A.map (aeval x)).det = 0 := h0
    rw [h_step_51736, zero_mul] at aux_sym_6395
    exact mul_ne_zero (pow_ne_zero _ hhx) hs aux_sym_6395
  have h_step_10671 : A *ᵥ e = fun t => h * f (s t) := by
    funext t
    simp only [Matrix.mulVec, dotProduct, hA, Matrix.of_apply]
    exact ha t
  have hmem : ∀ i, A.det * e i ∈ Ideal.span (Set.range (f ∘ s)) := by
    intro i
    have aux_sym_6589 : A.det * e i = (A.adjugate *ᵥ fun t => h * f (s t)) i := by
      rw [← h_step_10671, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [aux_sym_6589]
    exact Ideal.sum_mem _ fun t _ =>
      Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩))
  refine ⟨A.det * h, by rw [map_mul]; exact mul_ne_zero hδ hhx, fun j => ?_⟩
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hh _ (Ideal.subset_span ⟨j, rfl⟩))
  have hsum : f j * (A.det * h) = ∑ i, b i * (A.det * e i) := by
    rw [show f j * (A.det * h) = A.det * (h * f j) by ring, ← hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hmem i)

theorem aeval_eval_eq_of_mvpoly_lem_45 (x : σ → ℂ) (P : MvPolynomial σ ℤ) : eval x (aux_sym_1546 ℂ P) = aeval x P := by
  simp [aux_sym_1546, MvPolynomial.eval_map, MvPolynomial.aeval_def, algebraMap_int_eq]

end AuxStruct121

open AuxStruct121 in
theorem aux_sym_11021 : auxDef_11532 := by
  intro G G' hGG' h_step_10102 g σ κ _ _ _ f T x hcard hf hfx ⟨e, h, hc⟩
  have aux_sym_6395 : (mvpolyMatrixDef_5 T e x).det ≠ 0 := by
    have hx := hc.2.2
    rw [map_mul, mvpoly_matrix_eq_lem_16] at hx
    exact right_ne_zero_of_mul hx
  obtain ⟨s, hs⟩ := det_ne_zero_of_mvpoly_ideal_lem hfx hc.1 aux_sym_6395
  obtain ⟨u, h_step_54074, hu⟩ := mvpoly_ideal_ne_zero_of_det_lem hfx hc hs
  have hT : card (↥T) ≤ g + 1 := by
    have := T.card_le_univ
    simp only [Fintype.card_coe]
    omega
  obtain ⟨m, B, hBs, hAB, hB⟩ := h_step_10102 (g + 1) σ κ Unit (↥T) (Matrix.of fun j _ => f j) (f ∘ s)
    ⟨by simp only [Fintype.card_unit]; omega, fun j _ => (aux_lem_31905 σ σ g (g + 1) (f j) (f j)).1 (Nat.le_succ g) (hf j)⟩ hT
    (fun t => (aux_lem_31905 σ σ g (g + 1) (f (s t)) (f (s t))).1 (Nat.le_succ g) (hf (s t)))
  have hunit : IsUnit ((G (g + 1))! : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have aux_sym_5060 : ∀ P ∈ Ideal.span (Set.range (f ∘ s)), aux_sym_1546 ℂ P ∈ mvpolyIdealDef_4 ℂ (f ∘ s) := by
    intro P hP
    have hP' := Ideal.mem_map_of_mem (aux_sym_1546 ℂ) hP
    rwa [Ideal.map_span, ← Set.range_comp] at hP'
  obtain ⟨z, hz⟩ := hB ℂ hunit (fun _ => aux_sym_1546 ℂ u) fun j => by
    have hj := aux_sym_5060 _ (hu j)
    simpa [Matrix.mulVec, dotProduct] using hj
  have h1 := congrArg (fun v => eval x (v ())) hz
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, aeval_eval_eq_of_mvpoly_lem_45] at h1
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ h_step_54074)
  have hl' : aeval x (B () l) ≠ 0 := left_ne_zero_of_mul hl
  refine ⟨s, B () l, (aux_lem_31905 σ σ _ _ (B () l) (B () l)).1 ?_ (hBs.2 () l), fun i => Ideal.subset_span ⟨s i, rfl⟩, fun F hF => ?_, ?_⟩
  · exact hGG'.le (hGG'.1.aux_le_lem_6 (i := 1) (by simpa using hGG'.1.aux_sym_117 g)) (by norm_num)
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hF
    rw [Finset.mul_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    have hj := hAB j l
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton] at hj
    rw [show B () l * (c j * f j) = c j * (f j * B () l) by ring]
    exact Ideal.mul_mem_left _ _ hj
  · rw [map_mul, mvpoly_matrix_eq_lem_16]
    exact mul_ne_zero hl' hs

end aux_sym_5167.AuxNs2876
