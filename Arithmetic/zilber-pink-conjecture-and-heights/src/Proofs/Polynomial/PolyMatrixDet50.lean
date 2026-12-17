module

public import Proofs.Matrix.MatrixDetNnrealEq
public import Proofs.Polynomial.PolyMatrixDetIff10
public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Matrix.MatrixEnnrealEqZero2
public import Proofs.Polynomial.PolyMatrixDetSurjective2

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_1256 aux_sym_10033 AuxNs2650

open Polynomial in
def polyProdDef_13 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (s : Fin k → ℕ) : ℚ[X] :=
  ∏ v, (C (E.g v 0 0) * X + C (E.g v 0 1)) ^ s v

theorem sum_lem_180 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.polyMatrixCoeffDef_3 (polyProdDef_13 E s) e (e + ∑ v, s v)) (iInfDef_7 E s (n + 1) (e + ∑ v, s v)) =
      iInfDef_7 E s n e := by
  classical
  have hinf : ∀ X : Fin k → A.M.Sub (Fin (e + ∑ v, s v)),
      AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.polyMatrixCoeffDef_3 (polyProdDef_13 E s) e (e + ∑ v, s v)) (⨅ v, X v) =
        ⨅ v, AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.polyMatrixCoeffDef_3 (polyProdDef_13 E s) e (e + ∑ v, s v)) (X v) := by
    intro X
    ext x
    show aux_sym_47 A.M.W _ x ∈ (⨅ v, X v).1 ↔ x ∈ (⨅ v, AuxStruct26.Sub.aux_sym_254 _ (X v)).1
    rw [AuxNs777.i_inf_iff_lem, AuxNs777.i_inf_iff_lem]
    rfl
  unfold iInfDef_7
  rw [hinf]
  congr 1
  funext v
  have aux_sym_10268 : ∀ (a : ℤ) (e' : ℕ),
      auxDef_3330 E v a e' = aux_sym_118 (E.g v) (fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ))) e' := fun _ _ => rfl
  rw [aux_sym_10268, aux_sym_10268]
  have hmono : ∀ a : ℤ, Monotone fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ)) := by
    intro a i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have aux_sym_8200 : polyProdDef_13 E s =
      polyMatrixDef_9 (E.g v) 0 ^ s v * ∏ w ∈ Finset.univ.erase v, polyMatrixDef_9 (E.g w) 0 ^ s w :=
    (Finset.mul_prod_erase _ (fun w => polyMatrixDef_9 (E.g w) 0 ^ s w) (Finset.mem_univ v)).symm
  have hsum : ∑ w, s w = s v + ∑ w ∈ Finset.univ.erase v, s w :=
    (Finset.add_sum_erase _ s (Finset.mem_univ v)).symm
  have hp : (∏ w ∈ Finset.univ.erase v, polyMatrixDef_9 (E.g w) 0 ^ s w).natDegree + e ≤
      e + ∑ w ∈ Finset.univ.erase v, s w := by
    have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase v) (fun w => polyMatrixDef_9 (E.g w) 0 ^ s w)
    have h2 : ∑ w ∈ Finset.univ.erase v, (polyMatrixDef_9 (E.g w) 0 ^ s w).natDegree ≤
        ∑ w ∈ Finset.univ.erase v, s w :=
      Finset.sum_le_sum fun w _ => AuxNs1672.poly_le_of_matrix_lem_3 _ 0 _
    omega
  have hoff : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 := by
    intro w hw
    exact sub_ne_zero.mpr (E.aux_sym_6434 (Ne.symm (Finset.ne_of_mem_erase hw)))
  rw [aux_sym_8200, ← AuxNs777.eq_of_poly_lem_68 _ hp (e + ∑ w, s w), ← AuxStruct26.Sub.aux_eq_lem_255,
    eq_of_matrix_det_lem_59 (E.det v) (s v) _ (e + ∑ w ∈ Finset.univ.erase v, s w) (e + ∑ w, s w)
      (by omega),
    sum_prod_eq_of_matrix_lem (E.det v) (fun i j hij => hmono _ (Nat.add_le_add_right hij (s v))) E.g s
      (Finset.univ.erase v) hoff e _ rfl]
  congr 1
  funext j
  congr 1
  push_cast
  ring

theorem finset_sum_le_lem_7 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (iInfDef_7 E s (n + 1) (e + ∑ v, s v)) ≤
      aux_sym_3844.aux_sym_6360 (iInfDef_7 E s n e) + ∑ v, ∑ i ∈ Finset.range (s v),
        aux_sym_3844.aux_sym_6360 ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i)) := by
  classical
  have H := matrix_sum_of_det_lem (M := A.M) E.g E.det E.aux_sym_6434 s e
  dsimp only at H
  obtain ⟨-, aux_sym_5952⟩ := H
  have hq : (∏ v, polyMatrixDef_9 (E.g v) 0 ^ s v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (AuxNs1672.ne_zero_of_det_lem (E.det v))
  have aux_sym_8921 : (∏ v, polyMatrixDef_9 (E.g v) 0 ^ s v).natDegree ≤ ∑ v, s v :=
    (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun v _ => AuxNs1672.poly_le_of_matrix_lem_3 _ 0 _)
  have ht := eq_of_poly_lem_5 (M := A.M) hq e (∑ v, s v) aux_sym_8921
  have hlg := AuxNs777.eq_of_matrix_lem_145 ht aux_sym_5952 (iInfDef_7 E s (n + 1) (e + ∑ v, s v))
  have hc : AuxStruct26.Sub.aux_sym_254 (polyMatrixCoeffDef_3 (∏ v, polyMatrixDef_9 (E.g v) 0 ^ s v) e (e + ∑ v, s v))
      (iInfDef_7 E s (n + 1) (e + ∑ v, s v)) = iInfDef_7 E s n e := sum_lem_180 E s n e
  rw [hlg, hc, add_comm]
  gcongr
  set U : Fin k → ℕ → A.M.Sub Unit :=
    fun v j => (E.z v).step ((((n + 1) * (s v : ℤ) : ℤ) : ℝ) - (j : ℝ)) with hU
  have hmono : ∀ v, Monotone (U v) := by
    intro v i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hle : AuxStruct26.Sub.map (fun i j => matrixDef_76 (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
      (iInfDef_7 E s (n + 1) (e + ∑ v, s v)) ≤
      AuxNs777.iInfDef_4 (fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w)))
        (fun v => aux_sym_140 (U v) (s v)) := by
    apply AuxNs777.le_of_matrix_lem_88
    intro v
    have hsub : (Matrix.submatrix (fun i j => matrixDef_76 (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
        (fun i : Fin (s v) => (⟨v, i⟩ : Σ w, Fin (s w))) id) = matrixDef_76 (E.g v) (s v) (e + ∑ v, s v) := by
      ext i j; rfl
    rw [hsub]
    have hF : IsUnit (matrixDef_277 (E.g v) (e + ∑ v, s v)).det := (det_ne_zero_of_matrix_lem_22 (E.det v) _).isUnit
    have h_step_31635 : matrixDef_76 (E.g v) (s v) (e + ∑ v, s v) * matrixDef_277 (E.g v) (e + ∑ v, s v) =
        trunc ℚ (s v) (e + ∑ v, s v) := by
      unfold matrixDef_76
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hF, Matrix.mul_one]
    calc AuxStruct26.Sub.map (matrixDef_76 (E.g v) (s v) (e + ∑ v, s v)) (iInfDef_7 E s (n + 1) (e + ∑ v, s v))
        ≤ AuxStruct26.Sub.map (matrixDef_76 (E.g v) (s v) (e + ∑ v, s v))
            (auxDef_3330 E v ((n + 1) * s v) (e + ∑ v, s v)) := AuxStruct26.Sub.aux_lem_91 _ (iInf_le _ v)
      _ = AuxStruct26.Sub.map (trunc ℚ (s v) (e + ∑ v, s v)) (aux_sym_140 (U v) (e + ∑ v, s v)) := by
          show AuxStruct26.Sub.map _ (AuxStruct26.Sub.map (matrixDef_277 (E.g v) _) (aux_sym_140 (U v) _)) = _
          rw [AuxStruct26.Sub.aux_eq_lem_195, h_step_31635]
      _ ≤ aux_sym_140 (U v) (s v) := aux_le_lem_4695 (hmono v) _ _
  refine (aux_sym_3844.aux_le_lem_1915 hle).trans (le_of_eq ?_)
  rw [AuxNs777.sum_eq_lem_615 (f := fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w))) Function.bijective_id]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold aux_sym_140
  rw [aux_sym_10033.sum_eq_lem_866, Fin.sum_univ_eq_sum_range (fun i => aux_sym_3844.aux_sym_6360 (U v i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hU]
  congr 2
  push_cast
  ring

theorem sum_le_lem_435 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : AuxNs5809 E s W) (hk : 1 ≤ k) (n : ℤ) :
    aux_sym_3844.aux_sym_6360 (iInfDef_7 E s n (2 * ∑ v, s v + 1)) ≤ (2 * ∑ v, s v + 1) * aux_sym_3844.aux_sym_6360 (W (n - 3)) := by
  classical
  have aux_sym_5024 : ∀ (v : Fin k) (m : ℤ) (i : ℕ), i < s v →
      aux_sym_3844.aux_sym_6360 ((E.z v).step ((m : ℝ) * s v - i)) ≤ aux_sym_3844.aux_sym_6360 (W (m - 2)) := by
    intro v m i hi
    apply aux_sym_3844.aux_le_lem_1915
    have h1 : (E.z v).step ((m : ℝ) * s v - i) ≤ (E.z v).step (((m - 1 : ℤ) : ℝ) * s v) := by
      apply (E.z v).anti
      have : (i : ℝ) ≤ s v := by exact_mod_cast hi.le
      push_cast
      nlinarith
    have h2 := hW.ge v (m - 1)
    rw [show m - 1 - 1 = m - 2 by ring] at h2
    exact h1.trans h2
  have hsum : ∀ m : ℤ, n - 1 ≤ m →
      ∑ v, ∑ i ∈ Finset.range (s v), aux_sym_3844.aux_sym_6360 ((E.z v).step ((m : ℝ) * s v - i)) ≤
        (∑ v, (s v : ℝ)) * aux_sym_3844.aux_sym_6360 (W (n - 3)) := by
    intro m hm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ i ∈ Finset.range (s v), aux_sym_3844.aux_sym_6360 ((E.z v).step ((m : ℝ) * s v - i))
        ≤ ∑ i ∈ Finset.range (s v), aux_sym_3844.aux_sym_6360 (W (n - 3)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine (aux_sym_5024 v m i (Finset.mem_range.mp hi)).trans (aux_sym_3844.aux_le_lem_1915 (hW.anti (by omega)))
      _ = (s v : ℝ) * aux_sym_3844.aux_sym_6360 (W (n - 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbot : aux_sym_3844.aux_sym_6360 (iInfDef_7 E s (n - 2) 1) ≤ aux_sym_3844.aux_sym_6360 (W (n - 3)) := by
    let v0 : Fin k := ⟨0, hk⟩
    have hle : iInfDef_7 E s (n - 2) 1 ≤ auxDef_3330 E v0 ((n - 2) * s v0) 1 := iInf_le _ v0
    refine (aux_sym_3844.aux_le_lem_1915 hle).trans ?_
    unfold auxDef_3330
    rw [AuxNs777.eq_of_matrix_lem_640 (AuxNs777.eq_of_matrix_det_lem_51 (det_ne_zero_of_matrix_lem_22 (E.det v0) 1)), aux_sym_10033.sum_eq_lem_866,
      Fin.sum_univ_one]
    apply aux_sym_3844.aux_le_lem_1915
    have h2 := hW.ge v0 (n - 2)
    rw [show n - 2 - 1 = n - 3 by ring] at h2
    convert h2 using 2
    push_cast
    simp
  have h1 := finset_sum_le_lem_7 E s (n - 1) (∑ v, s v + 1)
  have h2 := finset_sum_le_lem_7 E s (n - 2) 1
  rw [show n - 1 + 1 = n by ring] at h1
  rw [show n - 2 + 1 = n - 1 by ring, show 1 + ∑ v, s v = ∑ v, s v + 1 by ring] at h2
  rw [show 2 * ∑ v, s v + 1 = ∑ v, s v + 1 + ∑ v, s v by ring]
  have h3 := hsum n (by omega)
  have h4 := hsum (n - 1) le_rfl
  push_cast at h1 h2 h3 h4 ⊢
  nlinarith

end aux_sym_9833
