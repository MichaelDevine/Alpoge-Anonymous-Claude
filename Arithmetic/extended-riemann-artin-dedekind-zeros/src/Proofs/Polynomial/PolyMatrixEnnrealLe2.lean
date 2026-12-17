module
public import Proofs.Polynomial.PolyMatrixLinearMap5
public import Proofs.Measure.MeasurePolyRingHom2
public import Proofs.Polynomial.PolyMatrixDetEq23

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs869
open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_4249.aux_sym_1256 aux_sym_10207.AuxNs1905

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem matrix_le_lem_42 (g : GL (Fin 2) K) (a : AuxStruct302 M) (e : ℕ) :
    (a.iSupProdDef e).map (matrixDef_277 (g : Matrix (Fin 2) (Fin 2) K) e) ≤
      AuxStruct302.iSupProdDef (fun e => (a e).map (matrixDef_277 (g : Matrix (Fin 2) (Fin 2) K) e)) e := by
  rw [AuxNs1519.i_sup_eq_lem_44, aux_sym_3844.i_sup_eq_of_matrix_lem]
  refine iSup_le fun x => ?_
  obtain ⟨⟨q, m⟩, hq⟩ := x
  simp only [AuxNs1519.aux_sym_7810]
  have h_step_47478 : polyMatrixCoeffDef_3 q e (e + m) * matrixDef_277 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e =
      matrixDef_277 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (e + m) *
        polyMatrixCoeffDef_3 (linearMapDef_42 m (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 0) (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 1) q) e
          (e + m) := by
    have aux_sym_8921 := poly_le_lem_142 (D := m) (poly_le_of_matrix_lem_4 (g : Matrix (Fin 2) (Fin 2) K) 0)
      (poly_le_of_matrix_lem_4 (g : Matrix (Fin 2) (Fin 2) K) 1) q
    rw [of_poly_matrix_lem_3 _ (by omega), show e + m - e = m by omega]
    have := matrix_eq_of_poly_lem_3 g⁻¹ (D := m) (u := q) hq.poly_le_lem_3
    rw [inv_inv] at this
    rw [this]
  rw [AuxNs1519.matrix_eq_lem_290, AuxStruct26.Sub.aux_eq_lem_255, h_step_47478, ← AuxStruct26.Sub.aux_eq_lem_255,
    ← AuxNs1519.matrix_eq_lem_290]
  exact AuxNs1519.le_of_poly_lem_102 (a := fun e => (a e).map (matrixDef_277 (g : Matrix (Fin 2) (Fin 2) K) e))
    (matrix_of_poly_lem_5 g hq) rfl

theorem matrix_lem_35 (g : GL (Fin 2) K) (a : AuxStruct302 M) (e : ℕ) :
    (a.iSupProdDef e).map (matrixDef_277 (g : Matrix (Fin 2) (Fin 2) K) e) =
      AuxStruct302.iSupProdDef (fun e => (a e).map (matrixDef_277 (g : Matrix (Fin 2) (Fin 2) K) e)) e := by
  refine le_antisymm (matrix_le_lem_42 g a e) ?_
  have h1 := matrix_le_lem_42 g⁻¹ (fun e => (a e).map (matrixDef_277 (g : Matrix (Fin 2) (Fin 2) K) e)) e
  have h2 : (fun e => ((a e).map (matrixDef_277 (g : Matrix (Fin 2) (Fin 2) K) e)).map
      (matrixDef_277 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e)) = a := by
    funext e
    rw [AuxStruct26.Sub.aux_eq_lem_195, ← eq_of_matrix_lem_552, ← Units.val_mul, mul_inv_cancel, Units.val_one, matrix_eq_lem_212,
      AuxStruct26.Sub.aux_lem_78]
  simp only [h2] at h1
  calc AuxStruct302.iSupProdDef (fun e => (a e).map (matrixDef_277 (g : Matrix (Fin 2) (Fin 2) K) e)) e
      = ((AuxStruct302.iSupProdDef (fun e => (a e).map (matrixDef_277 (g : Matrix (Fin 2) (Fin 2) K) e)) e).map
          (matrixDef_277 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e)).map
          (matrixDef_277 (g : Matrix (Fin 2) (Fin 2) K) e) := by
        rw [AuxStruct26.Sub.aux_eq_lem_195, ← eq_of_matrix_lem_552, ← Units.val_mul, inv_mul_cancel, Units.val_one, matrix_eq_lem_212,
          AuxStruct26.Sub.aux_lem_78]
    _ ≤ (a.iSupProdDef e).map (matrixDef_277 (g : Matrix (Fin 2) (Fin 2) K) e) := AuxStruct26.Sub.aux_lem_91 _ h1

theorem matrix_of_poly_lem_4 (α β : GL (Fin 2) K) {F G F' G' : K[X]} {δ : ℕ} (hF : F.natDegree ≤ δ)
    (hG : G.natDegree ≤ δ)
    (hF' : F' = C ((α⁻¹ : GL (Fin 2) K) 1 0) * linearMapDef_42 δ (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 0)
        (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 1) G +
      C ((α⁻¹ : GL (Fin 2) K) 1 1) * linearMapDef_42 δ (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 0)
        (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 1) F)
    (hG' : G' = C ((α⁻¹ : GL (Fin 2) K) 0 0) * linearMapDef_42 δ (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 0)
        (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 1) G +
      C ((α⁻¹ : GL (Fin 2) K) 0 1) * linearMapDef_42 δ (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 0)
        (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 1) F)
    (a : AuxStruct302 M) (e : ℕ) :
    (polyISupDef_2 F G δ a e).map (matrixDef_277 (β : Matrix (Fin 2) (Fin 2) K) e) =
      polyISupDef_2 F' G' δ (fun n => (a n).map (matrixDef_277 (α : Matrix (Fin 2) (Fin 2) K) n)) e := by
  subst hF' hG'
  simp only [polyISupDef_2, aux_sym_3844.i_sup_eq_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_195]
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    have hd := poly_le_lem_142 (D := e - (δ * (n - 1) + 1))
      (poly_le_of_matrix_lem_4 (β : Matrix (Fin 2) (Fin 2) K) 0) (poly_le_of_matrix_lem_4 (β : Matrix (Fin 2) (Fin 2) K) 1) u
    refine le_iSup_of_le n (le_iSup_of_le (linearMapDef_42 (e - (δ * (n - 1) + 1)) (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 0)
      (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 1) u) (le_iSup_of_le (by omega) (le_of_eq ?_)))
    rw [matrix_of_poly_lem α β hF hG hu]
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    have hd := poly_le_lem_142 (D := e - (δ * (n - 1) + 1))
      (poly_le_of_matrix_lem_4 ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
      (poly_le_of_matrix_lem_4 ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u
    have hu2 : (linearMapDef_42 (e - (δ * (n - 1) + 1)) (polyMatrixDef_9 ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
        (polyMatrixDef_9 ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u).natDegree + (δ * (n - 1) + 1) ≤ e := by
      omega
    refine le_iSup_of_le n (le_iSup_of_le _ (le_iSup_of_le hu2 (le_of_eq ?_)))
    rw [matrix_of_poly_lem α β hF hG hu2, matrix_eq_of_poly_lem_3 β (by omega)]


theorem aux_eq_lem_11587 [DecidableEq K] (t : OnePoint K) :
    ∃ g : GL (Fin 2) K, g • ((0 : K) : OnePoint K) = t := by
  cases t with
  | infty =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe v =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, v; 0, 1] (by simp [Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem eq_of_poly_lem_121 {ι : Type} (a : ι → ℕ) (b l : ι → OnePoint K) (f g : K[X]) :
    auxDef_1133 a ∅ b l f g = -(2 * (aux_sym_6382 f g : ℤ)) := by
  simp [auxDef_1133]

theorem finset_eq_of_poly_lem_3 (a : Unit → ℕ) (b l : Unit → OnePoint K) (f g : K[X]) :
    auxDef_1133 a Finset.univ b l f g = aux_sym_2126 (a ()) (b ()) (l ()) f g - 2 * (aux_sym_6382 f g : ℤ) := by
  simp [auxDef_1133]

theorem ne_zero_of_poly_lem_9 {f g : K[X]} (h : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g) (l : OnePoint K) :
    aux_sym_5435 l f g ≠ 0 := by
  have key : ¬ (f.natDegree = 0 ∧ g.natDegree = 0) := by
    rintro ⟨h1, h2⟩
    simp [aux_sym_6382, h1, h2] at hδ
  intro h0
  cases l with
  | infty =>
    have hf : f = 0 := h0
    subst hf
    exact key ⟨natDegree_zero, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)⟩
  | coe v =>
    have hg : g = C v * f := sub_eq_zero.1 h0
    subst hg
    have h1 := natDegree_eq_zero_of_isUnit (isCoprime_self.1 h.of_mul_right_right)
    exact key ⟨h1, Nat.le_zero.1 ((natDegree_C_mul_le v f).trans h1.le)⟩

theorem eq_of_poly_lem_144 {f g f' g' : K[X]} {b l b' l' : OnePoint K} (h : aux_sym_5435 l f g ≠ 0)
    (h' : aux_sym_5435 l' f' g' ≠ 0)
    (hc : aux_sym_2126 (aux_sym_7900 b (aux_sym_6382 f g) (aux_sym_5435 l f g) + aux_sym_7900 b' (aux_sym_6382 f' g') (aux_sym_5435 l' f' g')) b l f g =
      aux_sym_2126 (aux_sym_7900 b (aux_sym_6382 f g) (aux_sym_5435 l f g) + aux_sym_7900 b' (aux_sym_6382 f' g') (aux_sym_5435 l' f' g')) b' l' f' g') :
    aux_sym_7900 b (aux_sym_6382 f g) (aux_sym_5435 l f g) = aux_sym_7900 b' (aux_sym_6382 f' g') (aux_sym_5435 l' f' g') := by
  simp only [aux_sym_2126, h, h', ite_false] at hc
  rw [min_eq_right (by push_cast; omega), min_eq_right (by push_cast; omega)] at hc
  omega

end aux_sym_10207.AuxNs869
