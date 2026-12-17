module

public import Proofs.Polynomial.PolyMatrixLinearMap6
public import Proofs.Polynomial.PolyMatrixZmod
public import Proofs.Polynomial.PolyMatrixDetEq24

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs4461

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

def auxDef_2243 (m i : ℕ) (v : Fin k) : Matrix (Fin i) (Fin (2 * F.aux_sym_7579) × Fin k) ℤ :=
  Matrix.of fun j p => if p.2 = v ∧ (p.1 : ℕ) = j + m then 1 else 0

theorem poly_lem_163 {m i : ℕ} (hmi : m + i = 2 * F.aux_sym_7579) (v : Fin k) :
    polyMatrixCoeffDef_3 ((Polynomial.X : ℤ[X]) ^ m) i (2 * F.aux_sym_7579) * auxDef_2243 F m i v =
      aux_sym_10991 ℤ (fun r : Fin (2 * F.aux_sym_7579) => (r, v)) * matrixDef_72 F m := by
  ext r p
  obtain ⟨j', v'⟩ := p
  simp only [Matrix.mul_apply, polyMatrixCoeffDef_3, auxDef_2243, aux_sym_10991, matrixDef_72, Matrix.of_apply, Matrix.diagonal_apply, ← pow_add,
    Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hr : (r : ℕ) < m + i := by have := r.2; omega
  by_cases h : m ≤ (r : ℕ)
  · rw [Finset.sum_eq_single ⟨(r : ℕ) - m, by omega⟩]
    · simp only [Fin.val_mk, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> first | rfl | omega | (exfalso; tauto) | skip
      all_goals omega
    · intro j _ hj
      rw [if_neg]
      intro h'
      exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j _
      rw [if_neg (by omega)]

theorem poly_matrix_lem_3 (b : ℕ) {m i : ℕ} (hmi : m + i = 2 * F.aux_sym_7579) (v : Fin k) :
    polyMatrixCoeffDef_3 (((F.polyFinsetProdDef_3 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b *
        (trunc ℤ b i * auxDef_2243 F m i v) =
      Matrix.of fun j p => polyMatrixCoeffDef_6 F b m (j, v) p := by
  have aux_sym_1270 : trunc ℤ b i * auxDef_2243 F m i v =
      Matrix.of fun (a : Fin b) (p : Fin (2 * F.aux_sym_7579) × Fin k) => if p.2 = v ∧ (p.1 : ℕ) = a + m then 1 else 0 := by
    ext a p
    obtain ⟨j', v'⟩ := p
    simp only [Matrix.mul_apply, trunc, auxDef_2243, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    have hj' : (j' : ℕ) < m + i := by have := j'.2; omega
    by_cases ha : (a : ℕ) < i
    · rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro h'
        exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [if_neg]
        omega
      · intro j _
        rw [if_neg (by omega)]
  rw [aux_sym_1270]
  ext j p
  obtain ⟨j', v'⟩ := p
  simp only [Matrix.mul_apply, polyMatrixCoeffDef_3, polyMatrixCoeffDef_6, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  by_cases hc : v' = v ∧ m ≤ (j' : ℕ)
  · obtain ⟨rfl, hm⟩ := hc
    rw [if_pos ⟨by simp, hm⟩]
    by_cases hb : (j' : ℕ) - m < b
    · rw [Finset.sum_eq_single ⟨(j' : ℕ) - m, hb⟩]
      · simp only [Fin.val_mk]
        rw [if_pos ⟨by simp, by omega⟩, show i = 2 * F.aux_sym_7579 - m by omega]
      · intro a _ ha
        rw [if_neg]
        intro h'
        exact ha (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_mul_X_pow', if_neg]
        have := j.2
        omega
      · intro a _
        rw [if_neg]
        intro h'
        have := a.2
        omega
  · rw [Finset.sum_eq_zero, if_neg]
    · intro h'
      exact hc ⟨h'.1.symm, h'.2⟩
    · intro a _
      rw [if_neg]
      intro h'
      exact hc ⟨h'.1, by omega⟩

theorem aux_eq_lem_12543 (b i : ℕ) : aux_sym_9362 ℚ (trunc ℤ b i) = trunc ℚ b i := by
  ext a j
  simp only [aux_sym_9362, trunc, Matrix.map_apply]
  split_ifs <;> simp

theorem aux_sym_4279 {ι κ : Type} [DecidableEq ι] (f : κ → ι) : aux_sym_9362 ℚ (aux_sym_10991 ℤ f) = aux_sym_10991 ℚ f := by
  ext a j
  simp only [aux_sym_9362, aux_sym_10991, Matrix.map_apply]
  split_ifs <;> simp

theorem poly_eq_lem_142 (m i e : ℕ) :
    aux_sym_9362 ℚ (polyMatrixCoeffDef_3 ((Polynomial.X : ℤ[X]) ^ m) i e) = polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ m) i e := by
  rw [show (Polynomial.X : ℚ[X]) ^ m = ((Polynomial.X : ℤ[X]) ^ m).map (Int.castRingHom ℚ) by simp,
    ← aux_sym_10033.eq_of_poly_ring_hom_lem_10]
  rfl

theorem aux_le_lem_5507 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * F.aux_sym_7579)
    {B : ℕ → AuxNs4727 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).AuxNs586) {t : ℕ} (ht : t < 2 * F.aux_sym_7579 / b) :
    (A.aux_sym_2528 ℓ (F.auxDef_3948 b B) ⊓ AuxStruct26.Sub.aux_sym_254 (matrixDef_225 F (t * b)) ⊥).map (polyMatrixCoeffDef_6 F b (t * b)) ≤
      F.polyDef_141 ℓ (B (2 * F.aux_sym_7579 - t * b)) b (2 * F.aux_sym_7579 - t * b) := by
  have hm : t * b + b ≤ 2 * F.aux_sym_7579 := by
    have h1 : t + 1 ≤ 2 * F.aux_sym_7579 / b := ht
    calc t * b + b = (t + 1) * b := by ring
      _ ≤ 2 * F.aux_sym_7579 / b * b := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * F.aux_sym_7579 := Nat.div_mul_le_self _ _
  have hmi : t * b + (2 * F.aux_sym_7579 - t * b) = 2 * F.aux_sym_7579 := by omega
  have h_step_21673 : 2 * F.aux_sym_7579 - (2 * F.aux_sym_7579 - t * b) = t * b := by omega
  have h_step_21305 : 2 * F.aux_sym_7579 - t * b ∈ finsetDef_414 F.aux_sym_7579 b := by
    unfold finsetDef_414
    rw [Finset.mem_image]
    refine ⟨2 * F.aux_sym_7579 / b - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.sub_mul, Nat.div_mul_cancel h_step_25814]
  letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
  have h_step_53483 : matrixDef_72 F (t * b) = 1 - matrixDef_225 F (t * b) := by
    unfold matrixDef_72 matrixDef_225
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext q
    split_ifs <;> omega
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  obtain ⟨c, hc, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  have hc1 : c ∈ (A.aux_sym_2528 ℓ (F.auxDef_3948 b B)).1 := AuxStruct26.Sub.aux_iff_lem_16.1 inf_le_left hc
  have hc0 := AuxStruct26.Sub.iff_of_matrix_lem.1 (AuxStruct26.Sub.aux_iff_lem_16.1 inf_le_right hc)
  simp only [AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot] at hc0
  have h_step_30432 : aux_sym_47 (A.pl ℓ).T.W (matrixDef_72 F (t * b)) c = c := by
    rw [h_step_53483, eq_of_matrix_lem_242, aux_sym_324, hc0, sub_zero]
  unfold AuxNs5834.polyDef_141
  rw [AuxStruct26.Sub.aux_sym_46]
  intro v
  rw [AuxStruct26.Sub.aux_sym_206]
  set i := 2 * F.aux_sym_7579 - t * b with hi
  set d := aux_sym_47 (A.pl ℓ).T.W (auxDef_2243 F (t * b) i v) c with h_step_42880
  have aux_sym_9291 : (F.auxDef_3948 b B).map (aux_sym_9362 ℚ (aux_sym_10991 ℤ fun r : Fin (2 * F.aux_sym_7579) => (r, v))) ≤ F.aux_sym_8519 b B v := by
    rw [aux_sym_4279, AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_1537.1 hx
    exact (AuxStruct26.Sub.aux_sym_46.1 hz) v
  have hd : d ∈ (A.aux_sym_2528 ℓ ((F.aux_sym_8519 b B v).aux_sym_254 (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - i)) i (2 * F.aux_sym_7579)))).1 := by
    have e1 := A.aux_sym_4424 ℓ (polyMatrixCoeffDef_3 ((Polynomial.X : ℤ[X]) ^ (t * b)) i (2 * F.aux_sym_7579)) ⊤ (F.aux_sym_8519 b B v)
    rw [top_inf_eq, poly_eq_lem_142] at e1
    rw [h_step_21673, e1, AuxStruct26.Sub.aux_eq_lem_33]
    refine ⟨?_, ?_⟩
    · have h1 : d ∈ ((A.aux_sym_2528 ℓ (F.auxDef_3948 b B)).map (auxDef_2243 F (t * b) i v)).1 := AuxStruct26.Sub.aux_sym_206.2 ⟨c, hc1, rfl⟩
      exact AuxStruct26.Sub.aux_iff_lem_16.1 ((A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone le_top)) h1
    · apply AuxStruct26.Sub.iff_of_matrix_lem.2
      rw [h_step_42880, ← aux_sym_10662, poly_lem_163 F hmi v, aux_sym_10662, h_step_30432]
      have h2 : aux_sym_47 (A.pl ℓ).T.W (aux_sym_10991 ℤ fun r : Fin (2 * F.aux_sym_7579) => (r, v)) c ∈
          ((A.aux_sym_2528 ℓ (F.auxDef_3948 b B)).map (aux_sym_10991 ℤ fun r : Fin (2 * F.aux_sym_7579) => (r, v))).1 :=
        AuxStruct26.Sub.aux_sym_206.2 ⟨c, hc1, rfl⟩
      exact AuxStruct26.Sub.aux_iff_lem_16.1 ((A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone aux_sym_9291)) h2
  refine ⟨aux_sym_47 (A.pl ℓ).T.W (trunc ℤ b i) d, ?_, ?_⟩
  · have h3 : aux_sym_47 (A.pl ℓ).T.W (trunc ℤ b i) d ∈ ((A.aux_sym_2528 ℓ ((F.aux_sym_8519 b B v).aux_sym_254
        (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - i)) i (2 * F.aux_sym_7579)))).map (trunc ℤ b i)).1 :=
      AuxStruct26.Sub.aux_sym_206.2 ⟨d, hd, rfl⟩
    have h4 := A.aux_sym_6195 ℓ (trunc ℤ b i)
      ((F.aux_sym_8519 b B v).aux_sym_254 (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - i)) i (2 * F.aux_sym_7579)))
    rw [aux_eq_lem_12543, AuxNs5834.poly_eq_lem_12 F hb h_step_25814 hB hfin v h_step_21305] at h4
    exact AuxStruct26.Sub.aux_iff_lem_16.1 h4 h3
  · rw [h_step_42880, ← aux_sym_10662, ← aux_sym_10662, Matrix.mul_assoc, poly_matrix_lem_3 F b hmi v]
    funext j
    simp only [aux_sym_9294, Matrix.of_apply]

end aux_sym_10207.aux_sym_4778.AuxNs4461
