import Proofs.MatrixLinear.MatrixLinearNs1388MatrixDetLin
import Proofs.MatrixLinear.MatrixLinearNs1388DetNeZero

noncomputable section
namespace Arithmetic2.V.SharpForm
open NumberField Module Matrix Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace MatrixLinearNs1388

variable {F : Type} [Field F]

def submodule_sum_iff_lem {σ X κ : Type} {s r : ℕ} (A : Matrix (Fin s) (σ ⊕ X) F) (Γ : Matrix (Fin r) σ F) (g : κ → Fin r) :
    Matrix (Fin s ⊕ κ) σ F :=
  Matrix.of (Sum.elim (fun a => A.submatrix id Sum.inl a) fun c => Γ (g c))

def matrixMatrixDef_102 {σ X κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {s : ℕ} (V : Matrix σ X F)
    (T : Matrix (Fin s ⊕ κ) σ F) (D : Matrix (Fin s) (Fin s) F) (y : κ → Fin s → F) : Matrix (Fin s ⊕ κ) X F :=
  (Matrix.fromBlocks 1 0 (Matrix.of fun c => y c ᵥ* D⁻¹) 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) *
    ((Matrix.fromBlocks D 0 0 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) * T * V)

section polynomial_rings_eq_lem_4394
variable {σ ι κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {s r : ℕ} (V : Matrix σ (σ ⊕ ι) F)
  (A : Matrix (Fin s) (σ ⊕ ι) F) (Γ : Matrix (Fin r) σ F) (g : κ → Fin r) (D : Matrix (Fin s) (Fin s) F)
  (y : κ → Fin s → F)

theorem witt_subspace_eq_lem_2796 (hA : A = A.submatrix id Sum.inl * V) (a : Fin s) :
    matrixMatrixDef_102 V (submodule_sum_iff_lem A Γ g) D y (.inl a) = (D * A) a := by
  have h : (submodule_sum_iff_lem A Γ g).submatrix Sum.inl id = A.submatrix id Sum.inl := by
    ext a i
    rfl
  rw [matrixMatrixDef_102, matrix_eq_lem_2028, h, ← hA]

theorem witt_subspace_eq_of_det_lem (hA : A = A.submatrix id Sum.inl * V) (hD : D.det ≠ 0) (c : κ) :
    matrixMatrixDef_102 V (submodule_sum_iff_lem A Γ g) D y (.inr c) = (Γ * V) (g c) + y c ᵥ* A := by
  have h : (submodule_sum_iff_lem A Γ g).submatrix Sum.inl id = A.submatrix id Sum.inl := by
    ext a i
    rfl
  have h2 : (submodule_sum_iff_lem A Γ g * V) (.inr c) = (Γ * V) (g c) := by
    ext l
    simp [submodule_sum_iff_lem, Matrix.mul_apply]
  rw [matrixMatrixDef_102, matrix_eq_lem_1806, h, ← hA, h2]
  show (Γ * V) (g c) + (y c ᵥ* D⁻¹) ᵥ* (D * A) = _
  rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD.isUnit, Matrix.one_mul]

end polynomial_rings_eq_lem_4394

theorem witt_subspace_prop_of_matrix_lem_2 {σ X κ : Type} {s : ℕ} (x : X → F) (R : Matrix (Fin s ⊕ κ) X F)
    (e : σ ≃ Fin s ⊕ κ) (I : σ → X) (P : Fin s ⊕ κ → F → Prop)
    (h1 : ∀ a t, P (.inl a) (R (.inl a) (I t) / x (I t))) (h2 : ∀ c t, P (.inr c) (R (.inr c) (I t) / x (I t))) :
    ∀ i t, P (e i) ((det_ne_zero_of_lin_indep_lem x R I).submatrix e id i t) := by
  intro i t
  show P (e i) (R (e i) (I t) / x (I t))
  generalize e i = j
  rcases j with a | c
  exacts [h1 a t, h2 c t]

theorem lin_indep_eq_of_matrix_det_lem {σ X : Type} [Fintype σ] {s : ℕ} (V : Matrix σ X F) (A₀ : Matrix (Fin s) σ F)
    (B : Fin s → X) (hB : ((A₀ * V).submatrix id B).det ≠ 0) : LinearIndependent F fun a => A₀ a := by
  have h1 : LinearIndependent F fun a => (A₀ * V).submatrix id B a :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hB.isUnit)
  refine LinearIndependent.of_comp ((LinearMap.funLeft F F B).comp (Matrix.vecMulLinear V)) ?_
  convert h1 using 1
  funext a j
  simp [Matrix.vecMulLinear, LinearMap.funLeft, Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem mvpoly_poly_submodule_exists_lem_10 {X : Type} {s : ℕ} (A : Matrix (Fin s) X F) (B : Fin s → X)
    (hB : (A.submatrix id B).det ≠ 0) (ν : X → F) : ∃ y : Fin s → F, ∀ j, (ν + y ᵥ* A) (B j) = 0 := by
  refine ⟨-((ν ∘ B) ᵥ* (A.submatrix id B)⁻¹), fun j => ?_⟩
  have h : (ν ∘ B) ᵥ* (A.submatrix id B)⁻¹ ᵥ* A.submatrix id B = ν ∘ B := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hB.isUnit, Matrix.vecMul_one]
  have h2 : ∀ z : Fin s → F, (z ᵥ* A) (B j) = (z ᵥ* A.submatrix id B) j := fun z => by
    simp [Matrix.vecMul, dotProduct]
  rw [Pi.add_apply, h2, Matrix.neg_vecMul, h]
  simp

theorem witt_subspace_ne_zero_lem_272 {σ X : Type} [Fintype σ] [DecidableEq σ] {x : X → F} {V : Matrix σ X F} {I : σ → X}
    (h : matrixDetDef_4 x V I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  apply h
  unfold matrixDetDef_4
  exact Matrix.det_eq_zero_of_column_eq_zero t fun i => by simp [h0]

variable [NumberField F]

theorem inf_place_log_eq_zero_of_fin_place_lem (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have core_arithmetic_eq_lem_15176 : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have mvpoly_poly_tot_deg_le_lem_206 := NumberField.prod_abs_eq_one hψ
  rw [hfin] at mvpoly_poly_tot_deg_le_lem_206
  have h := congrArg Real.log mvpoly_poly_tot_deg_le_lem_206
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (core_arithmetic_eq_lem_15176 v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (core_arithmetic_eq_lem_15176 v) _).ne'

theorem det_log_le_of_fin_place_matrix_lem (w : FinitePlace F) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) (R : ι → ℝ)
    (hR : ∀ i, 0 < R i) (h : ∀ i j, w (M i j) ≤ R i) (hM : M.det ≠ 0) :
    Real.log (w M.det) ≤ ∑ i, Real.log (R i) := by
  have h1 : w M.det ≤ ∏ i, R i :=
    det_prod_le_of_matrix_lem_18 w.1 (fun x y => FinitePlace.add_le w x y) M R h
  rw [← Real.log_prod (fun i _ => (hR i).ne')]
  exact Real.log_le_log (FinitePlace.pos_iff.mpr hM) h1

omit [NumberField F] in
theorem det_log_le_of_inf_place_matrix_lem (v : InfinitePlace F) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) (K : ℝ)
    (h : ∀ i j, v (M i j) ≤ Real.exp K) (hM : M.det ≠ 0) :
    Real.log (v M.det) ≤ Real.log (card ι).factorial + card ι * K := by
  have h1 : v M.det ≤ (card ι).factorial • Real.exp K ^ card ι := Matrix.det_le (abv := v.1) h
  rw [nsmul_eq_mul] at h1
  have hf : (0 : ℝ) < (card ι).factorial := by exact_mod_cast Nat.factorial_pos _
  have h2 := Real.log_le_log (InfinitePlace.pos_iff.mpr hM) h1
  rwa [Real.log_mul hf.ne' (by positivity), Real.log_pow, Real.log_exp] at h2

theorem witt_subspace_le_of_fin_place_lem_4 (w : FinitePlace F) {c z : F} {R : ℝ} (hc : c ≠ 0) (h : w (c * z) ≤ R) :
    w z ≤ (w c)⁻¹ * R := by
  have hc' : 0 < w c := FinitePlace.pos_iff.mpr hc
  rw [map_mul] at h
  rw [inv_mul_eq_div, le_div_iff₀ hc', mul_comm]
  exact h


omit [NumberField F] in
theorem witt_subspace_le_of_sum_lem_6 {s : ℕ} (a₀ : Option (Fin s)) {L : ℝ} (hL : 0 ≤ L) :
    ∑ a : Fin s, (if some a = a₀ then L else 0) ≤ L := by
  rcases a₀ with _ | a₁
  · simpa using hL
  · rw [Finset.sum_eq_single a₁ (fun b _ hb => by simp [hb]) (by simp)]
    simp

section card_le_lem_860
variable {σ ι κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] {s r : ℕ} {x : σ ⊕ ι → F}
  {V : Matrix σ (σ ⊕ ι) F} {A : Matrix (Fin s) (σ ⊕ ι) F} {Γ : Matrix (Fin r) σ F} {g : κ → Fin r}
  {e : σ ≃ Fin s ⊕ κ} {C : Matrix (Fin s) (Fin s) F}

omit [NumberField F] in
theorem det_log_le_of_matrix_lem (hA : A = A.submatrix id Sum.inl * V) (hC : C.det ≠ 0)
    (hT : ((submodule_sum_iff_lem A Γ g).submatrix e id).det ≠ 0) (v : InfinitePlace F) {Λ Λ' : ℝ} (hΛ : 0 ≤ Λ)
    (h_eq_hyp_8132 : 0 ≤ Λ') (IsConvexMeasureExistsPred82 : ∀ a l, v ((C * A) a l / x l) ≤ Real.exp Λ')
    (h_step_hyp_26672 : CombinatoricsGraphNs10 x A (Γ * V) fun t => v t ≤ Real.exp Λ) {I : σ → σ ⊕ ι} (hI : matrixDetDef_4 x V I ≠ 0) :
    Real.log (v (matrixDetDef_4 x V I)) + Real.log (v (C.det * ((submodule_sum_iff_lem A Γ g).submatrix e id).det)) ≤
      Real.log (card σ).factorial + card σ * (Λ + Λ') := by
  obtain ⟨B, hB, h_step_hyp_26672⟩ := h_step_hyp_26672
  choose y hy using fun c => mvpoly_poly_submodule_exists_lem_10 A B hB ((Γ * V) (g c))
  have hM := matrix_det_eq_lem_174 x V (submodule_sum_iff_lem A Γ g) C (Matrix.of fun c => y c ᵥ* C⁻¹) e I
  change ((det_ne_zero_of_lin_indep_lem x (matrixMatrixDef_102 V (submodule_sum_iff_lem A Γ g) C y) I).submatrix e id).det = _ at hM
  have hb : ∀ i t, v ((det_ne_zero_of_lin_indep_lem x (matrixMatrixDef_102 V (submodule_sum_iff_lem A Γ g) C y) I).submatrix e id i t) ≤ Real.exp (Λ + Λ') := by
    refine fun i t => witt_subspace_prop_of_matrix_lem_2 x _ e I (fun _ z => v z ≤ Real.exp (Λ + Λ')) (fun a t => ?_) (fun c t => ?_) i t
    · rw [witt_subspace_eq_lem_2796 V A Γ g C y hA]
      exact (IsConvexMeasureExistsPred82 a (I t)).trans (Real.exp_le_exp.mpr (by linarith))
    · rw [witt_subspace_eq_of_det_lem V A Γ g C y hA hC]
      exact (h_step_hyp_26672 (g c) (y c) (hy c) (I t)).trans (Real.exp_le_exp.mpr (by linarith))
  have coeff_ne_zero_of_val_lem : ((det_ne_zero_of_lin_indep_lem x (matrixMatrixDef_102 V (submodule_sum_iff_lem A Γ g) C y) I).submatrix e id).det ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero hC hT) hI
  have h := det_log_le_of_inf_place_matrix_lem v _ (Λ + Λ') hb coeff_ne_zero_of_val_lem
  rw [hM, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr (mul_ne_zero hC hT)).ne'
    (InfinitePlace.pos_iff.mpr hI).ne'] at h
  linarith

theorem det_log_le_of_fin_place_lem (hA : A = A.submatrix id Sum.inl * V) (hC : C.det ≠ 0)
    (hT : ((submodule_sum_iff_lem A Γ g).submatrix e id).det ≠ 0) (w : FinitePlace F) {N : ℕ} (hN : (N : F) ≠ 0) {m : F}
    (hm : m ≠ 0) (IsConvexMeasureExistsPred82 : ∀ a l, w (N * ((C * A) a l / x l)) ≤ 1) (h_step_hyp_26672 : CombinatoricsGraphNs10 x A (Γ * V) fun t => w (m * t) ≤ 1)
    {I : σ → σ ⊕ ι} (hI : matrixDetDef_4 x V I ≠ 0) :
    Real.log (w (matrixDetDef_4 x V I)) + Real.log (w (C.det * ((submodule_sum_iff_lem A Γ g).submatrix e id).det)) ≤
      -(s * Real.log (w (N : F))) - card κ * Real.log (w m) := by
  obtain ⟨B, hB, h_step_hyp_26672⟩ := h_step_hyp_26672
  choose y hy using fun c => mvpoly_poly_submodule_exists_lem_10 A B hB ((Γ * V) (g c))
  have hM := matrix_det_eq_lem_174 x V (submodule_sum_iff_lem A Γ g) C (Matrix.of fun c => y c ᵥ* C⁻¹) e I
  change ((det_ne_zero_of_lin_indep_lem x (matrixMatrixDef_102 V (submodule_sum_iff_lem A Γ g) C y) I).submatrix e id).det = _ at hM
  have hN' : 0 < w (N : F) := FinitePlace.pos_iff.mpr hN
  have hm' : 0 < w m := FinitePlace.pos_iff.mpr hm
  have hb : ∀ i t, w ((det_ne_zero_of_lin_indep_lem x (matrixMatrixDef_102 V (submodule_sum_iff_lem A Γ g) C y) I).submatrix e id i t) ≤
      Sum.elim (fun _ => (w (N : F))⁻¹) (fun _ => (w m)⁻¹) (e i) := by
    refine fun i t => witt_subspace_prop_of_matrix_lem_2 x _ e I (fun j z => w z ≤ Sum.elim (fun _ => (w (N : F))⁻¹) (fun _ => (w m)⁻¹) j)
      (fun a t => ?_) (fun c t => ?_) i t
    · simp only [Sum.elim_inl]
      rw [witt_subspace_eq_lem_2796 V A Γ g C y hA]
      exact (witt_subspace_le_of_fin_place_lem_4 w hN (IsConvexMeasureExistsPred82 a (I t))).trans_eq (mul_one _)
    · simp only [Sum.elim_inr]
      rw [witt_subspace_eq_of_det_lem V A Γ g C y hA hC]
      exact (witt_subspace_le_of_fin_place_lem_4 w hm (h_step_hyp_26672 (g c) (y c) (hy c) (I t))).trans_eq (mul_one _)
  have coeff_ne_zero_of_val_lem : ((det_ne_zero_of_lin_indep_lem x (matrixMatrixDef_102 V (submodule_sum_iff_lem A Γ g) C y) I).submatrix e id).det ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero hC hT) hI
  have h := det_log_le_of_fin_place_matrix_lem w _ _ (fun i => by rcases e i with a | c <;> simp [hN', hm']) hb coeff_ne_zero_of_val_lem
  rw [Equiv.sum_comp e (fun j => Real.log (Sum.elim (fun _ => (w (N : F))⁻¹) (fun _ => (w m)⁻¹) j)),
    Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Real.log_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [hM, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr (mul_ne_zero hC hT)).ne'
    (FinitePlace.pos_iff.mpr hI).ne'] at h
  linarith

theorem witt_subspace_prop_of_fin_place_matrix_lem (hA : A = A.submatrix id Sum.inl * V) (hC : C.det ≠ 0)
    (hT : ((submodule_sum_iff_lem A Γ g).submatrix e id).det ≠ 0) (w : FinitePlace F) {m : F} (hm : m ≠ 0)
    (h_step_hyp_26672 : CombinatoricsGraphNs10 x A (Γ * V) fun t => w (m * t) ≤ 1) {q : ℕ} (hq : (q : F) ≠ 0) {CombinatoricsGraphNs300 MatrixLinearNs2718 : ℝ} (h_deg_tot_deg_le_hyp : 1 ≤ CombinatoricsGraphNs300)
    (h_log_hyp_70 : Real.log (w (q : F))⁻¹ = MatrixLinearNs2718) (h_dvd_hyp_224 : Real.log CombinatoricsGraphNs300 ≤ MatrixLinearNs2718) (hlt : ∀ z : F, w z < 1 → w z ≤ CombinatoricsGraphNs300⁻¹)
    {U : Matrix (Fin s) (Fin s) F} {a₀ : Option (Fin s)} (hU : w U.det = 1)
    (hb : ∀ a l, (some a ≠ a₀ → w ((U * (C * A)) a l / x l) ≤ 1) ∧ w (q * ((U * (C * A)) a l / x l)) ≤ 1 ∧
      (w (x l) = 1 → w (q * ((U * (C * A)) a l / x l)) < 1))
    {I : σ → σ ⊕ ι} (hI : matrixDetDef_4 x V I ≠ 0) :
    Real.log (w (matrixDetDef_4 x V I)) + Real.log (w (C.det * ((submodule_sum_iff_lem A Γ g).submatrix e id).det)) -
      (if ∃ t, w (x (I t)) ≠ 1 then Real.log CombinatoricsGraphNs300 else 0) ≤ -(card κ * Real.log (w m)) + (MatrixLinearNs2718 - Real.log CombinatoricsGraphNs300) := by
  obtain ⟨B, hB, h_step_hyp_26672⟩ := h_step_hyp_26672
  choose y hy using fun c => mvpoly_poly_submodule_exists_lem_10 A B hB ((Γ * V) (g c))
  have h_le_hyp_6554 : U.det ≠ 0 := fun h => by simp [h] at hU
  have h_det_ne_zero_hyp_60 : (U * C).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero h_le_hyp_6554 hC
  have hM := matrix_det_eq_lem_174 x V (submodule_sum_iff_lem A Γ g) (U * C) (Matrix.of fun c => y c ᵥ* (U * C)⁻¹) e I
  change ((det_ne_zero_of_lin_indep_lem x (matrixMatrixDef_102 V (submodule_sum_iff_lem A Γ g) (U * C) y) I).submatrix e id).det = _ at hM
  have hq' : 0 < w (q : F) := FinitePlace.pos_iff.mpr hq
  have hm' : 0 < w m := FinitePlace.pos_iff.mpr hm
  have h_lt_hyp_594 : 0 < CombinatoricsGraphNs300 := by linarith
  have hb' : ∀ i t, w ((det_ne_zero_of_lin_indep_lem x (matrixMatrixDef_102 V (submodule_sum_iff_lem A Γ g) (U * C) y) I).submatrix e id i t) ≤
      Sum.elim (fun a => if some a = a₀ then (w (q : F))⁻¹ * (if ∀ t, w (x (I t)) = 1 then CombinatoricsGraphNs300⁻¹ else 1) else 1)
        (fun _ => (w m)⁻¹) (e i) := by
    refine fun i t => witt_subspace_prop_of_matrix_lem_2 x _ e I (fun j z => w z ≤ Sum.elim (fun a => if some a = a₀ then
      (w (q : F))⁻¹ * (if ∀ t, w (x (I t)) = 1 then CombinatoricsGraphNs300⁻¹ else 1) else 1) (fun _ => (w m)⁻¹) j)
      (fun a t => ?_) (fun c t => ?_) i t
    · simp only [Sum.elim_inl]
      rw [witt_subspace_eq_lem_2796 V A Γ g (U * C) y hA, Matrix.mul_assoc]
      obtain ⟨h1, h2, h3⟩ := hb a (I t)
      split_ifs with ha hu
      · exact witt_subspace_le_of_fin_place_lem_4 w hq (hlt _ (h3 (hu t)))
      · exact (witt_subspace_le_of_fin_place_lem_4 w hq h2)
      · exact h1 ha
    · simp only [Sum.elim_inr]
      rw [witt_subspace_eq_of_det_lem V A Γ g (U * C) y hA h_det_ne_zero_hyp_60]
      exact (witt_subspace_le_of_fin_place_lem_4 w hm (h_step_hyp_26672 (g c) (y c) (hy c) (I t))).trans_eq (mul_one _)
  have coeff_ne_zero_of_val_lem : ((det_ne_zero_of_lin_indep_lem x (matrixMatrixDef_102 V (submodule_sum_iff_lem A Γ g) (U * C) y) I).submatrix e id).det ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero h_det_ne_zero_hyp_60 hT) hI
  have hpos : ∀ i, 0 < Sum.elim (fun a => if some a = a₀ then (w (q : F))⁻¹ *
      (if ∀ t, w (x (I t)) = 1 then CombinatoricsGraphNs300⁻¹ else 1) else 1) (fun _ => (w m)⁻¹) (e i) := by
    intro i
    rcases e i with a | c
    · simp only [Sum.elim_inl]
      split_ifs <;> positivity
    · simpa using hm'
  have h := det_log_le_of_fin_place_matrix_lem w _ _ hpos hb' coeff_ne_zero_of_val_lem
  rw [Equiv.sum_comp e (fun j => Real.log (Sum.elim (fun a => if some a = a₀ then (w (q : F))⁻¹ *
      (if ∀ t, w (x (I t)) = 1 then CombinatoricsGraphNs300⁻¹ else 1) else 1) (fun _ => (w m)⁻¹) j)),
    Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Real.log_inv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hw : w ((det_ne_zero_of_lin_indep_lem x (matrixMatrixDef_102 V (submodule_sum_iff_lem A Γ g) (U * C) y) I).submatrix e id).det =
      w (C.det * ((submodule_sum_iff_lem A Γ g).submatrix e id).det) * w (matrixDetDef_4 x V I) := by
    rw [hM, Matrix.det_mul]
    simp only [map_mul, hU, one_mul]
  rw [hw, Real.log_mul (FinitePlace.pos_iff.mpr (mul_ne_zero hC hT)).ne' (FinitePlace.pos_iff.mpr hI).ne'] at h
  have h_log_le_hyp_352 : 0 ≤ Real.log CombinatoricsGraphNs300 := Real.log_nonneg h_deg_tot_deg_le_hyp
  have h_step_hyp_12436 : ∀ a : Fin s, Real.log (if some a = a₀ then (w (q : F))⁻¹ *
      (if ∀ t, w (x (I t)) = 1 then CombinatoricsGraphNs300⁻¹ else 1) else 1) = if some a = a₀ then
        MatrixLinearNs2718 + (if ∀ t, w (x (I t)) = 1 then -Real.log CombinatoricsGraphNs300 else 0) else 0 := by
    intro a
    split_ifs with ha hu
    · rw [Real.log_mul (inv_pos.mpr hq').ne' (inv_pos.mpr h_lt_hyp_594).ne', h_log_hyp_70, Real.log_inv]
    · rw [mul_one, h_log_hyp_70, add_zero]
    · exact Real.log_one
  simp only [h_step_hyp_12436] at h
  by_cases hu : ∀ t, w (x (I t)) = 1
  · have hs := witt_subspace_le_of_sum_lem_6 a₀ (L := MatrixLinearNs2718 + -Real.log CombinatoricsGraphNs300) (by linarith)
    simp only [hu, implies_true, ↓reduceIte] at h hs
    have h_step_hyp_59480 : ¬ ∃ t, w (x (I t)) ≠ 1 := fun ⟨t, ht⟩ => ht (hu t)
    simp only [h_step_hyp_59480, ↓reduceIte]
    linarith
  · have hs := witt_subspace_le_of_sum_lem_6 a₀ (L := MatrixLinearNs2718 + 0) (by linarith)
    simp only [hu, ↓reduceIte] at h hs
    have h_step_hyp_59480 : ∃ t, w (x (I t)) ≠ 1 := by
      by_contra h'
      push Not at h'
      exact hu h'
    simp only [h_step_hyp_59480, ↓reduceIte]
    linarith

end card_le_lem_860

end MatrixLinearNs1388

open MatrixLinearNs1388 in
theorem witt_subspace_eq_lem_1792 : MatrixLinearNs1388 := by
  intro card_le_lem_860 F σ ι _ _ _ _ _ s N Λ Λ' x V A C hN hΛ h_eq_hyp_8132 hA hC hcomp h_step_hyp_59630 a b ha hb
  obtain ⟨r, Γ, m, h_mem_hyp_2074, hm0, h_mem_hyp_494, h_step_hyp_2266, h_step_hyp_40340⟩ := hcomp
  obtain ⟨h_step_hyp_7884, h_finite_hyp_184⟩ := h_step_hyp_59630
  obtain ⟨h_step_hyp_35734, normSumDef_16, hw, hD⟩ := card_le_lem_860 F
  have hli : LinearIndependent F fun a => A.submatrix id Sum.inl a := by
    obtain ⟨B, hB, -⟩ := h_step_hyp_40340 (Classical.arbitrary _)
    rw [hA] at hB
    exact lin_indep_eq_of_matrix_det_lem V _ B hB
  obtain ⟨κ, _, _, g, e, hT⟩ := MatrixDetLinIndepStruct2 (A.submatrix id Sum.inl) Γ hli h_mem_hyp_2074
  change ((submodule_sum_iff_lem A Γ g).submatrix e id).det ≠ 0 at hT
  obtain ⟨ψ, h_step_hyp_45494⟩ : ∃ ψ, ψ = C.det * ((submodule_sum_iff_lem A Γ g).submatrix e id).det := ⟨_, rfl⟩
  have hψ : ψ ≠ 0 := h_step_hyp_45494 ▸ mul_ne_zero hC hT
  have hm : (m : F) ≠ 0 := by simpa using hm0
  have val_fld_4070 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hcard : (card σ : ℝ) = s + card κ := by
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hfin : ((Function.mulSupport fun w : FinitePlace F => w ψ) ∪
      (Function.mulSupport fun w : FinitePlace F => w (N : F)) ∪
      (Function.mulSupport fun w : FinitePlace F => w (m : F)) ∪
      ⋃ I : {I : σ → σ ⊕ ι // matrixDetDef_4 x V I ≠ 0},
        ((Function.mulSupport fun w : FinitePlace F => w (matrixDetDef_4 x V I.1)) ∪
          ⋃ t, Function.mulSupport fun w : FinitePlace F => w (x (I.1 t)))).Finite :=
    (((FinitePlace.hasFiniteMulSupport hψ).union (FinitePlace.hasFiniteMulSupport val_fld_4070)).union
      (FinitePlace.hasFiniteMulSupport hm)).union (Set.finite_iUnion fun I =>
        (FinitePlace.hasFiniteMulSupport I.2).union
          (Set.finite_iUnion fun t => FinitePlace.hasFiniteMulSupport (witt_subspace_ne_zero_lem_272 I.2 t)))
  have hout : ∀ w, w ∉ hfin.toFinset → w ψ = 1 ∧ w (N : F) = 1 ∧ w (m : F) = 1 ∧
      ∀ I, matrixDetDef_4 x V I ≠ 0 → w (matrixDetDef_4 x V I) = 1 ∧ ∀ t, w (x (I t)) = 1 := by
    intro w hw'
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or,
      not_exists, not_not] at hw'
    exact ⟨hw'.1.1.1, hw'.1.1.2, hw'.1.2, fun I hI => ⟨(hw'.2 ⟨I, hI⟩).1, (hw'.2 ⟨I, hI⟩).2⟩⟩
  unfold Arithmetic2.V.infPlaceFinPlaceDef_4
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?sub]
  case sub =>
    intro w hw'
    by_contra h_step_hyp_60128
    obtain ⟨-, -, -, hj⟩ := hout w h_step_hyp_60128
    apply hw'
    obtain ⟨h1, h2⟩ := hj (b w) (hb w)
    simp [h1, h2]
  have hinf : ∀ v : InfinitePlace F, Real.log (v (matrixDetDef_4 x V (a v))) ≤
      Real.log (card σ).factorial + card σ * (Λ + Λ') - Real.log (v ψ) := by
    intro v
    have h := det_log_le_of_matrix_lem hA hC hT v hΛ h_eq_hyp_8132 (h_step_hyp_7884 v) (h_step_hyp_40340 v) (ha v)
    rw [← h_step_hyp_45494] at h
    linarith
  have h_step_hyp_51056 : ∀ w : FinitePlace F, Real.log (w (matrixDetDef_4 x V (b w))) -
      (if ∃ i, w (x (b w i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      -Real.log (w ψ) - s * Real.log (w (N : F)) - card κ * Real.log (w (m : F)) +
        (if w (N : F) = 1 then normSumDef_16 w * Real.log (h_step_hyp_35734 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
          else 0) := by
    intro w
    obtain ⟨hnpos, zmodDef_48, hnorm, hlt⟩ := hw w
    have h_ideal_norm_ideal_le_hyp : (1 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have h0 : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]
        exact w.maximalIdeal.ne_bot
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    by_cases h_le_hyp_9900 : w (N : F) = 1
    · have := Fact.mk (h_step_hyp_35734 w).2
      have hq : ((h_step_hyp_35734 w : ℕ) : F) ≠ 0 := by exact_mod_cast (h_step_hyp_35734 w).2.ne_zero
      have hwq : w ((h_step_hyp_35734 w : ℕ) : F) = (((h_step_hyp_35734 w : ℕ) : ℝ)⁻¹) ^ normSumDef_16 w := by
        have h := zmodDef_48 ((h_step_hyp_35734 w : ℕ) : ℚ)
        rw [Rat.cast_natCast] at h
        rw [h, padicNorm.padicNorm_p_of_prime]
        push_cast
        rfl
      have polynomial_rings_eq_lem_774 : (1 : ℝ) < ((h_step_hyp_35734 w : ℕ) : ℝ) := by exact_mod_cast (h_step_hyp_35734 w).2.one_lt
      have h_lt_hyp_516 : w ((h_step_hyp_35734 w : ℕ) : F) < 1 := by
        rw [hwq]
        exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ polynomial_rings_eq_lem_774) hnpos.ne'
      obtain ⟨U, a₀, hU, h_subset_hyp_30⟩ := (h_finite_hyp_184 w).2 h_le_hyp_9900 (h_step_hyp_35734 w) (h_step_hyp_35734 w).2 h_lt_hyp_516
      have h_log_hyp_70 : Real.log (w ((h_step_hyp_35734 w : ℕ) : F))⁻¹ = normSumDef_16 w * Real.log (h_step_hyp_35734 w : ℕ) := by
        rw [hwq, ← inv_pow, inv_inv, Real.log_pow]
      have h_dvd_hyp_224 : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ normSumDef_16 w * Real.log (h_step_hyp_35734 w : ℕ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by linarith) (by exact_mod_cast hnorm)
      have h := witt_subspace_prop_of_fin_place_matrix_lem hA hC hT w hm (h_step_hyp_2266 w) hq h_ideal_norm_ideal_le_hyp h_log_hyp_70 h_dvd_hyp_224 hlt hU h_subset_hyp_30 (hb w)
      rw [← h_step_hyp_45494] at h
      simp only [h_le_hyp_9900, ↓reduceIte, Real.log_one]
      linarith
    · have h := det_log_le_of_fin_place_lem hA hC hT w val_fld_4070 hm ((h_finite_hyp_184 w).1 h_le_hyp_9900) (h_step_hyp_2266 w) (hb w)
      rw [← h_step_hyp_45494] at h
      have h_step_hyp_59480 : 0 ≤ (if ∃ i, w (x (b w i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact Real.log_nonneg h_ideal_norm_ideal_le_hyp
        · exact le_rfl
      simp only [h_le_hyp_9900, ↓reduceIte]
      linarith
  set S := hfin.toFinset
  have h_step_hyp_6248 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_eq_hyp_1662 := inf_place_log_eq_zero_of_fin_place_lem ψ hψ S fun w hw' => (hout w hw').1
  have h_dvd_hyp_62 := inf_place_log_eq_zero_of_fin_place_lem (N : F) val_fld_4070 S fun w hw' => (hout w hw').2.1
  have matrix_linear_eq_lem_7668 := inf_place_log_eq_zero_of_fin_place_lem (m : F) hm S fun w hw' => (hout w hw').2.2.1
  simp only [InfinitePlace.map_natCast] at h_dvd_hyp_62
  rw [← Finset.sum_mul, h_step_hyp_6248] at h_dvd_hyp_62
  have h_cont_hyp_126 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (m : F)) ≤ finrank ℚ F * Λ := by
    rw [← h_step_hyp_6248, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 : v (m : F) ≤ max 1 (house (m : F)) := by
      refine le_trans ?_ (le_max_right _ _)
      rw [← InfinitePlace.norm_embedding_eq]
      exact norm_embedding_le_house _ _
    exact (Real.log_le_log (InfinitePlace.pos_iff.mpr hm) h1).trans h_mem_hyp_494
  have h_mem_hyp_3828 := hD (S.filter fun w => w (N : F) = 1)
  rw [Finset.sum_filter] at h_mem_hyp_3828
  have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (matrixDetDef_4 x V (a v))) ≤
      finrank ℚ F * (Real.log (card σ).factorial + card σ * (Λ + Λ')) -
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) := by
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) *
          (Real.log (card σ).factorial + card σ * (Λ + Λ') - Real.log (v ψ)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
      _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_6248]
  have h2 := Finset.sum_le_sum fun w (_ : w ∈ S) => h_step_hyp_51056 w
  have h3 : ∑ w ∈ S, (-Real.log (w ψ) - s * Real.log (w (N : F)) - card κ * Real.log (w (m : F)) +
      (if w (N : F) = 1 then normSumDef_16 w * Real.log (h_step_hyp_35734 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
        else 0)) = -∑ w ∈ S, Real.log (w ψ) - s * ∑ w ∈ S, Real.log (w (N : F)) -
      card κ * ∑ w ∈ S, Real.log (w (m : F)) + ∑ w ∈ S, (if w (N : F) = 1 then
        normSumDef_16 w * Real.log (h_step_hyp_35734 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  have h_log_le_hyp_632 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_le_hyp_9768 : Real.log (card σ).factorial ≤ card σ * card σ := by
    rcases Nat.eq_zero_or_pos (card σ) with h0 | hpos
    · simp [h0]
    · have hle : ((card σ).factorial : ℝ) ≤ (card σ : ℝ) ^ card σ := by
        exact_mod_cast Nat.factorial_le_pow (card σ)
      calc Real.log (card σ).factorial ≤ Real.log ((card σ : ℝ) ^ card σ) :=
            Real.log_le_log (by positivity) hle
        _ = card σ * Real.log (card σ) := Real.log_pow _ _
        _ ≤ card σ * card σ := mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (Nat.cast_nonneg _)
  have hsN : (s : ℝ) * ∑ w ∈ S, Real.log (w (N : F)) = -(s * (finrank ℚ F * Real.log N)) := by
    rw [show ∑ w ∈ S, Real.log (w (N : F)) = -(finrank ℚ F * Real.log N) by linarith]
    ring
  have artin_galois_eq_lem_8704 : (card κ : ℝ) * ∑ w ∈ S, Real.log (w (m : F)) ≥ -(card κ * (finrank ℚ F * Λ)) := by
    rw [show ∑ w ∈ S, Real.log (w (m : F)) = -∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (m : F)) by
      linarith]
    nlinarith [Nat.cast_nonneg (α := ℝ) (card κ)]
  have hs : (s : ℝ) ≤ card σ := by rw [hcard]; linarith [Nat.cast_nonneg (α := ℝ) (card κ)]
  have hk : (card κ : ℝ) ≤ card σ := by rw [hcard]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have e1 : (finrank ℚ F : ℝ) * Real.log (card σ).factorial ≤ finrank ℚ F * (card σ * card σ) :=
    mul_le_mul_of_nonneg_left h_le_hyp_9768 hd
  have e2 : (s : ℝ) * (finrank ℚ F * Real.log N) ≤ card σ * (finrank ℚ F * Real.log N) :=
    mul_le_mul_of_nonneg_right hs (mul_nonneg hd h_log_le_hyp_632)
  have matrix_linear_eq_lem_9940 : (card κ : ℝ) * (finrank ℚ F * Λ) ≤ card σ * (finrank ℚ F * Λ) :=
    mul_le_mul_of_nonneg_right hk (mul_nonneg hd hΛ)
  have h4 := add_le_add h1 (h2.trans_eq h3)
  refine le_trans (le_of_eq ?_) (h4.trans ?_)
  · congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · linarith

end Arithmetic2.V.SharpForm
