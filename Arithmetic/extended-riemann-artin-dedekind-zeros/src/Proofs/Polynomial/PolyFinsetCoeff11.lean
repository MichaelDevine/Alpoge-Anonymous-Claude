module

public import Proofs.Matrix.MatrixDetNnrealEq
public import Proofs.Matrix.MatrixDetFinset21
public import Proofs.Polynomial.PolyFinsetCoeffEq3

@[expose] public section

noncomputable section
namespace aux_sym_9833
namespace AuxNs4795
open aux_sym_4249 Polynomial

section Vec
variable {A : aux_sym_279}

def polyCoeffDef_4 (e : ℕ) (Q : ℚ[X]) (y : A.M.W) : Fin e → A.M.W := fun r => Q.coeff r • y

theorem eq_of_poly_lem_152 (p : ℚ × ℚ) {Q : ℚ[X]} {e : ℕ} (hQ : Q.natDegree < e) (y : A.M.W) :
    polyCoeffDef_4 (e + 1) (polyDef_48 p * Q) y = aux_sym_47 A.M.W (aux_sym_10033.auxDef_4167 p.1 p.2 e) (polyCoeffDef_4 e Q y) := by
  funext ⟨r, hr⟩
  rw [aux_lt_lem_930]
  rcases r with _ | r
  · have he : 0 < e := by omega
    simp [polyCoeffDef_4, mul_smul, polyDef_48, he]
  · by_cases h : r + 1 < e
    · simp [polyCoeffDef_4, coeff_eq_of_poly_lem_58, add_smul, mul_smul, h]
    · simp [polyCoeffDef_4, coeff_eq_of_poly_lem_58, mul_smul, h,
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < r + 1)]

theorem poly_eq_lem_69 (y : A.M.W) : polyCoeffDef_4 1 (1 : ℚ[X]) y = fun _ => y := by
  funext r
  fin_cases r
  simp [polyCoeffDef_4]

variable {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (w : Fin k)

theorem iff_of_poly_lem_13 {e₁ e₂ : ℕ} (h : e₁ = e₂) {Q : ℚ[X]} {y : A.M.W} {b : ℤ} :
    polyCoeffDef_4 e₁ Q y ∈ (auxDef_3330 E w b e₁).1 ↔ polyCoeffDef_4 e₂ Q y ∈ (auxDef_3330 E w b e₂).1 := by
  subst h
  rfl

theorem poly_mem_lem_3 {y : A.M.W} {a : ℤ} (hy : (fun _ : Unit => y) ∈ ((E.z w).step (a : ℝ)).1) :
    polyCoeffDef_4 1 (1 : ℚ[X]) y ∈ (auxDef_3330 E w a 1).1 := by
  rw [poly_eq_lem_69, auxDef_3330, eq_of_matrix_lem_57, AuxStruct26.Sub.aux_lem_78, aux_sym_10033.aux_iff_lem_857]
  intro j
  fin_cases j
  simpa using hy

theorem mem_of_poly_lem_4 {e : ℕ} {Q : ℚ[X]} (hQ : Q.natDegree < e) {y : A.M.W} {b : ℤ}
    (hx : polyCoeffDef_4 e Q y ∈ (auxDef_3330 E w b e).1) (p : ℚ × ℚ) :
    polyCoeffDef_4 (e + 1) (polyDef_48 p * Q) y ∈ (auxDef_3330 E w b (e + 1)).1 := by
  rw [eq_of_poly_lem_152 p hQ]
  exact AuxStruct26.Sub.aux_iff_lem_16.1 (aux_le_lem_3123 E w b e p.1 p.2) (AuxStruct26.Sub.aux_sym_206.2 ⟨_, hx, rfl⟩)

theorem mem_of_poly_lem_21 {e : ℕ} {Q : ℚ[X]} (hQ : Q.natDegree < e) {y : A.M.W} {b : ℤ}
    (hx : polyCoeffDef_4 e Q y ∈ (auxDef_3330 E w b e).1) :
    polyCoeffDef_4 (e + 1) (polyDef_48 (E.g w 0 0, E.g w 0 1) * Q) y ∈ (auxDef_3330 E w (b + 1) (e + 1)).1 := by
  rw [eq_of_poly_lem_152 _ hQ]
  rw [← aux_eq_lem_4151 E w b e] at hx
  exact AuxStruct26.Sub.iff_of_matrix_lem.1 hx

theorem mem_of_poly_lem_26 {e : ℕ} {Q : ℚ[X]} (hQ : Q.natDegree < e) {y : A.M.W} {b : ℤ}
    (hx : polyCoeffDef_4 e Q y ∈ (auxDef_3330 E w b e).1) (p : ℚ × ℚ) (j : ℕ) :
    polyCoeffDef_4 (e + j) (polyDef_48 p ^ j * Q) y ∈ (auxDef_3330 E w b (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (polyDef_48 p ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (poly_le_lem_114 p j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (polyDef_48 p ^ j) (polyDef_48 p), mul_assoc, ← Nat.add_assoc]
    exact mem_of_poly_lem_4 E w hd ih p

theorem mem_of_poly_lem_12 {e : ℕ} {Q : ℚ[X]} (hQ : Q.natDegree < e) {y : A.M.W} {b : ℤ}
    (hx : polyCoeffDef_4 e Q y ∈ (auxDef_3330 E w b e).1) (j : ℕ) :
    polyCoeffDef_4 (e + j) (polyDef_48 (E.g w 0 0, E.g w 0 1) ^ j * Q) y ∈ (auxDef_3330 E w (b + j) (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (polyDef_48 (E.g w 0 0, E.g w 0 1) ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (poly_le_lem_114 _ j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (polyDef_48 _ ^ j) (polyDef_48 _), mul_assoc, ← Nat.add_assoc]
    have := mem_of_poly_lem_21 E w hd ih
    push_cast
    rwa [← add_assoc]

theorem sum_prod_mem_of_poly_lem_5 {e : ℕ} {Q : ℚ[X]} (hQ : Q.natDegree < e) {y : A.M.W} {b : ℤ}
    (hx : polyCoeffDef_4 e Q y ∈ (auxDef_3330 E w b e).1) (S : Finset (Fin k)) (q : Fin k → ℚ × ℚ) (f : Fin k → ℕ) :
    polyCoeffDef_4 (e + ∑ u ∈ S, f u) ((∏ u ∈ S, polyDef_48 (q u) ^ f u) * Q) y ∈ (auxDef_3330 E w b (e + ∑ u ∈ S, f u)).1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul]
    exact (iff_of_poly_lem_13 E w (by simp)).2 hx
  | insert a S ha ih =>
    have hd : ((∏ u ∈ S, polyDef_48 (q u) ^ f u) * Q).natDegree < e + ∑ u ∈ S, f u :=
      (natDegree_mul_le.trans (Nat.add_le_add (poly_sum_le_of_finset_lem_3 S q f) le_rfl)).trans_lt (by omega)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc]
    exact (iff_of_poly_lem_13 E w (by omega)).1 (mem_of_poly_lem_26 E w hd ih (q a) (f a))

end Vec

end AuxNs4795

end aux_sym_9833
