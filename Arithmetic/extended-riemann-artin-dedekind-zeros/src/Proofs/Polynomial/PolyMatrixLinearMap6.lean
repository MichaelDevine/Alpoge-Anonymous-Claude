module

public import Proofs.Polynomial.PolyMatrixLinearMap7
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs4461

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

def matrixDef_225 (m : ℕ) : Matrix (Fin (2 * F.aux_sym_7579) × Fin k) (Fin (2 * F.aux_sym_7579) × Fin k) ℤ :=
  Matrix.diagonal fun p => if (p.1 : ℕ) < m then 1 else 0

def matrixDef_72 (m : ℕ) : Matrix (Fin (2 * F.aux_sym_7579) × Fin k) (Fin (2 * F.aux_sym_7579) × Fin k) ℤ :=
  Matrix.diagonal fun p => if m ≤ (p.1 : ℕ) then 1 else 0

def polyMatrixCoeffDef_6 (b m : ℕ) : Matrix (Fin b × Fin k) (Fin (2 * F.aux_sym_7579) × Fin k) ℤ :=
  Matrix.of fun aux_sym_10603 h_step_6238 => if aux_sym_10603.2 = h_step_6238.2 ∧ m ≤ (h_step_6238.1 : ℕ) then
    (((F.polyFinsetProdDef_3 aux_sym_10603.2).comp (Polynomial.X + Polynomial.C (F.node aux_sym_10603.2))) ^ (2 * F.aux_sym_7579 - m) *
      (Polynomial.X : ℤ[X]) ^ ((h_step_6238.1 : ℕ) - m)).coeff aux_sym_10603.1 else 0

def polyLinearMapAevalDef (Q : ℤ[X]) (a : ℤ) (j : ℕ) : ℤ[X] →ₗ[ℤ] ℤ :=
  (Polynomial.lcoeff ℤ j) ∘ₗ (Polynomial.aeval (Polynomial.X + Polynomial.C a : ℤ[X])).toLinearMap ∘ₗ
    Polynomial.divByMonicHom Q

theorem poly_coeff_eq_lem_9 (Q : ℤ[X]) (a : ℤ) (j : ℕ) (p : ℤ[X]) :
    polyLinearMapAevalDef Q a j p = ((p /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j := by
  simp only [polyLinearMapAevalDef, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.divByMonicHom_apply,
    Polynomial.lcoeff_apply, Polynomial.comp_eq_aeval]

theorem poly_coeff_eq_lem_29 (Q : ℤ[X]) (a : ℤ) (j : ℕ) {N : ℕ} (P : ℤ[X]) (hP : P.natDegree < N) :
    ∑ n : Fin N, (((Polynomial.X : ℤ[X]) ^ (n : ℕ) /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j *
      P.coeff n = ((P /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j := by
  rw [← poly_coeff_eq_lem_9]
  conv_rhs => rw [P.as_sum_range' N hP]
  rw [map_sum, Fin.sum_univ_eq_sum_range (fun n => ((((Polynomial.X : ℤ[X]) ^ n /ₘ Q).comp
    (Polynomial.X + Polynomial.C a)).coeff j * P.coeff n))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Polynomial.smul_X_eq_monomial, LinearMap.map_smul, poly_coeff_eq_lem_9, smul_eq_mul, mul_comm]

theorem poly_lem_115 : F.polyProdDef_4.Monic :=
  Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C _

theorem poly_eq_lem_51 (v : Fin k) : F.polyProdDef_4 = (Polynomial.X - Polynomial.C (F.node v)) * F.polyFinsetProdDef_3 v := by
  rw [AuxNs5834.polyProdDef_4, AuxNs5834.polyFinsetProdDef_3]
  exact (Finset.mul_prod_erase _ (fun w => Polynomial.X - Polynomial.C (F.node w)) (Finset.mem_univ v)).symm

theorem poly_lem_62 (j' : Fin (2 * F.aux_sym_7579)) (v' : Fin k) :
    ((Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ) * F.polyFinsetProdDef_3 v' ^ (2 * F.aux_sym_7579)).natDegree <
      k * (2 * F.aux_sym_7579) := by
  have hPi : (F.polyFinsetProdDef_3 v').natDegree ≤ k - 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun x _ => Polynomial.natDegree_X_sub_C (F.node x)]
    simp [Finset.card_erase_of_mem]
  have h1 : ((Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ)).natDegree ≤ (j' : ℕ) :=
    Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])
  have h2 : (F.polyFinsetProdDef_3 v' ^ (2 * F.aux_sym_7579)).natDegree ≤ 2 * F.aux_sym_7579 * (k - 1) :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hPi)
  have aux_sym_6640 : 1 ≤ k := by have := F.two_le; omega
  have e0 : ∀ r K : ℕ, 1 ≤ K → r * (K - 1) + r = K * r := by
    intro r K hK
    obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [Nat.add_sub_cancel_left]
    ring
  have e : 2 * F.aux_sym_7579 * (k - 1) + 2 * F.aux_sym_7579 = k * (2 * F.aux_sym_7579) := e0 _ _ aux_sym_6640
  have hj : (j' : ℕ) < 2 * F.aux_sym_7579 := j'.2
  calc _ ≤ (j' : ℕ) + 2 * F.aux_sym_7579 * (k - 1) := Polynomial.natDegree_mul_le.trans (add_le_add h1 h2)
    _ < k * (2 * F.aux_sym_7579) := by rw [← e, add_comm (2 * F.aux_sym_7579 * (k - 1))]; exact Nat.add_lt_add_right hj _

theorem aux_eq_lem_681 {b m : ℕ} (h : m + b ≤ 2 * F.aux_sym_7579) :
    AuxNs5681.polyMatrixCoeffDef_9 F b m * F.AuxNs51 * matrixDef_72 F m = polyMatrixCoeffDef_6 F b m := by
  ext ⟨j, v⟩ ⟨j', v'⟩
  rw [matrixDef_72, Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [AuxNs5681.polyMatrixCoeffDef_9, AuxNs5834.AuxNs51, polyMatrixCoeffDef_6, Matrix.of_apply]
  rw [poly_coeff_eq_lem_29 _ _ _ _ (poly_lem_62 F j' v')]
  by_cases hj : m ≤ (j' : ℕ)
  · simp only [hj, if_true, mul_one, and_true]
    have hm : m ≤ 2 * F.aux_sym_7579 := by omega
    have hP : (Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ) * F.polyFinsetProdDef_3 v' ^ (2 * F.aux_sym_7579) =
        F.polyProdDef_4 ^ m * ((Polynomial.X - Polynomial.C (F.node v')) ^ ((j' : ℕ) - m) *
          F.polyFinsetProdDef_3 v' ^ (2 * F.aux_sym_7579 - m)) := by
      rw [poly_eq_lem_51 F v', mul_pow, ← pow_mul_pow_sub (Polynomial.X - Polynomial.C (F.node v')) hj,
        ← pow_mul_pow_sub (F.polyFinsetProdDef_3 v') hm]
      ring
    rw [hP, Polynomial.mul_divByMonic_cancel_left _ ((poly_lem_115 F).pow m), Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    by_cases aux_sym_6589 : v = v'
    · subst aux_sym_6589
      rw [if_pos rfl, add_sub_cancel_right, mul_comm]
    · rw [if_neg aux_sym_6589]
      have hdvd : (Polynomial.X : ℤ[X]) ∣ (F.polyFinsetProdDef_3 v').comp (Polynomial.X + Polynomial.C (F.node v)) := by
        have hX : (Polynomial.X - Polynomial.C (F.node v)).comp (Polynomial.X + Polynomial.C (F.node v)) =
            (Polynomial.X : ℤ[X]) := by simp
        rw [AuxNs5834.polyFinsetProdDef_3, Polynomial.prod_comp]
        have hd : (Polynomial.X - Polynomial.C (F.node v)).comp (Polynomial.X + Polynomial.C (F.node v)) ∣
            ∏ w ∈ Finset.univ.erase v',
              (Polynomial.X - Polynomial.C (F.node w)).comp (Polynomial.X + Polynomial.C (F.node v)) :=
          Finset.dvd_prod_of_mem
            (fun w => (Polynomial.X - Polynomial.C (F.node w)).comp (Polynomial.X + Polynomial.C (F.node v)))
            (Finset.mem_erase.2 ⟨aux_sym_6589, Finset.mem_univ v⟩)
        rwa [hX] at hd
      obtain ⟨q, hq⟩ := hdvd
      have h_step_13812 : (j : ℕ) < 2 * F.aux_sym_7579 - m := by have := j.2; omega
      rw [hq, mul_pow, show ∀ A B : ℤ[X], A * (Polynomial.X ^ (2 * F.aux_sym_7579 - m) * B) =
          Polynomial.X ^ (2 * F.aux_sym_7579 - m) * (A * B) from fun A B => by ring,
        Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  · simp [hj]

end aux_sym_10207.aux_sym_4778.AuxNs4461
