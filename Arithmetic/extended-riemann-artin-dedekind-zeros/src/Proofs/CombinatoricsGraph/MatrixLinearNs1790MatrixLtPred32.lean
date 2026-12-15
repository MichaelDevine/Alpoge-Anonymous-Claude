module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs740PolyCoeffEq
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.MatrixLinearNs1790

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

def IsMatrixLtPred32 (m : ℕ) : Matrix (Fin (2 * F.MatrixLinearNs1918) × Fin k) (Fin (2 * F.MatrixLinearNs1918) × Fin k) ℤ :=
  Matrix.diagonal fun p => if (p.1 : ℕ) < m then 1 else 0

def IsMatrixLePred10 (m : ℕ) : Matrix (Fin (2 * F.MatrixLinearNs1918) × Fin k) (Fin (2 * F.MatrixLinearNs1918) × Fin k) ℤ :=
  Matrix.diagonal fun p => if m ≤ (p.1 : ℕ) then 1 else 0

def IsPolyMatrixCoeffLePred (b m : ℕ) : Matrix (Fin b × Fin k) (Fin (2 * F.MatrixLinearNs1918) × Fin k) ℤ :=
  Matrix.of fun artinGaloisDef_1574 h_step_hyp_7130 => if artinGaloisDef_1574.2 = h_step_hyp_7130.2 ∧ m ≤ (h_step_hyp_7130.1 : ℕ) then
    (((F.polyProdDef_6 artinGaloisDef_1574.2).comp (Polynomial.X + Polynomial.C (F.node artinGaloisDef_1574.2))) ^ (2 * F.MatrixLinearNs1918 - m) *
      (Polynomial.X : ℤ[X]) ^ ((h_step_hyp_7130.1 : ℕ) - m)).coeff artinGaloisDef_1574.1 else 0

def polyCoeffDef_2 (Q : ℤ[X]) (a : ℤ) (j : ℕ) : ℤ[X] →ₗ[ℤ] ℤ :=
  (Polynomial.lcoeff ℤ j) ∘ₗ (Polynomial.aeval (Polynomial.X + Polynomial.C a : ℤ[X])).toLinearMap ∘ₗ
    Polynomial.divByMonicHom Q

theorem poly_coeff_eq_lem_26 (Q : ℤ[X]) (a : ℤ) (j : ℕ) (p : ℤ[X]) :
    polyCoeffDef_2 Q a j p = ((p /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j := by
  simp only [polyCoeffDef_2, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.divByMonicHom_apply,
    Polynomial.lcoeff_apply, Polynomial.comp_eq_aeval]

theorem poly_coeff_eq_of_nat_deg_sum_lem_8 (Q : ℤ[X]) (a : ℤ) (j : ℕ) {N : ℕ} (P : ℤ[X]) (hP : P.natDegree < N) :
    ∑ n : Fin N, (((Polynomial.X : ℤ[X]) ^ (n : ℕ) /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j *
      P.coeff n = ((P /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j := by
  rw [← poly_coeff_eq_lem_26]
  conv_rhs => rw [P.as_sum_range' N hP]
  rw [map_sum, Fin.sum_univ_eq_sum_range (fun n => ((((Polynomial.X : ℤ[X]) ^ n /ₘ Q).comp
    (Polynomial.X + Polynomial.C a)).coeff j * P.coeff n))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Polynomial.smul_X_eq_monomial, LinearMap.map_smul, poly_coeff_eq_lem_26, smul_eq_mul, mul_comm]

theorem poly_eq_lem_226 : F.polyProdDef_4.Monic :=
  Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C _

theorem poly_nat_deg_lt_lem_2 (v : Fin k) : F.polyProdDef_4 = (Polynomial.X - Polynomial.C (F.node v)) * F.polyProdDef_6 v := by
  rw [WittSubspaceNs1028.polyProdDef_4, WittSubspaceNs1028.polyProdDef_6]
  exact (Finset.mul_prod_erase _ (fun w => Polynomial.X - Polynomial.C (F.node w)) (Finset.mem_univ v)).symm

theorem poly_nat_deg_lt_lem_6 (j' : Fin (2 * F.MatrixLinearNs1918)) (v' : Fin k) :
    ((Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ) * F.polyProdDef_6 v' ^ (2 * F.MatrixLinearNs1918)).natDegree <
      k * (2 * F.MatrixLinearNs1918) := by
  have hPi : (F.polyProdDef_6 v').natDegree ≤ k - 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun x _ => Polynomial.natDegree_X_sub_C (F.node x)]
    simp [Finset.card_erase_of_mem]
  have h1 : ((Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ)).natDegree ≤ (j' : ℕ) :=
    Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])
  have h2 : (F.polyProdDef_6 v' ^ (2 * F.MatrixLinearNs1918)).natDegree ≤ 2 * F.MatrixLinearNs1918 * (k - 1) :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hPi)
  have schemes_curves_mem_lem_272 : 1 ≤ k := by have := F.two_le; omega
  have e0 : ∀ r K : ℕ, 1 ≤ K → r * (K - 1) + r = K * r := by
    intro r K hK
    obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [Nat.add_sub_cancel_left]
    ring
  have e : 2 * F.MatrixLinearNs1918 * (k - 1) + 2 * F.MatrixLinearNs1918 = k * (2 * F.MatrixLinearNs1918) := e0 _ _ schemes_curves_mem_lem_272
  have hj : (j' : ℕ) < 2 * F.MatrixLinearNs1918 := j'.2
  calc _ ≤ (j' : ℕ) + 2 * F.MatrixLinearNs1918 * (k - 1) := Polynomial.natDegree_mul_le.trans (add_le_add h1 h2)
    _ < k * (2 * F.MatrixLinearNs1918) := by rw [← e, add_comm (2 * F.MatrixLinearNs1918 * (k - 1))]; exact Nat.add_lt_add_right hj _

theorem combinatorics_graph_eq_lem_198 {b m : ℕ} (h : m + b ≤ 2 * F.MatrixLinearNs1918) :
    CombinatoricsGraphPolyNs2.polyMatrixCoeffDef F b m * F.MatrixLinearNs16 * IsMatrixLePred10 F m = IsPolyMatrixCoeffLePred F b m := by
  ext ⟨j, v⟩ ⟨j', v'⟩
  rw [IsMatrixLePred10, Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [CombinatoricsGraphPolyNs2.polyMatrixCoeffDef, WittSubspaceNs1028.MatrixLinearNs16, IsPolyMatrixCoeffLePred, Matrix.of_apply]
  rw [poly_coeff_eq_of_nat_deg_sum_lem_8 _ _ _ _ (poly_nat_deg_lt_lem_6 F j' v')]
  by_cases hj : m ≤ (j' : ℕ)
  · simp only [hj, if_true, mul_one, and_true]
    have hm : m ≤ 2 * F.MatrixLinearNs1918 := by omega
    have hP : (Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ) * F.polyProdDef_6 v' ^ (2 * F.MatrixLinearNs1918) =
        F.polyProdDef_4 ^ m * ((Polynomial.X - Polynomial.C (F.node v')) ^ ((j' : ℕ) - m) *
          F.polyProdDef_6 v' ^ (2 * F.MatrixLinearNs1918 - m)) := by
      rw [poly_nat_deg_lt_lem_2 F v', mul_pow, ← pow_mul_pow_sub (Polynomial.X - Polynomial.C (F.node v')) hj,
        ← pow_mul_pow_sub (F.polyProdDef_6 v') hm]
      ring
    rw [hP, Polynomial.mul_divByMonic_cancel_left _ ((poly_eq_lem_226 F).pow m), Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    by_cases core_arithmetic_eq_lem_15176 : v = v'
    · subst core_arithmetic_eq_lem_15176
      rw [if_pos rfl, add_sub_cancel_right, mul_comm]
    · rw [if_neg core_arithmetic_eq_lem_15176]
      have hdvd : (Polynomial.X : ℤ[X]) ∣ (F.polyProdDef_6 v').comp (Polynomial.X + Polynomial.C (F.node v)) := by
        have hX : (Polynomial.X - Polynomial.C (F.node v)).comp (Polynomial.X + Polynomial.C (F.node v)) =
            (Polynomial.X : ℤ[X]) := by simp
        rw [WittSubspaceNs1028.polyProdDef_6, Polynomial.prod_comp]
        have hd : (Polynomial.X - Polynomial.C (F.node v)).comp (Polynomial.X + Polynomial.C (F.node v)) ∣
            ∏ w ∈ Finset.univ.erase v',
              (Polynomial.X - Polynomial.C (F.node w)).comp (Polynomial.X + Polynomial.C (F.node v)) :=
          Finset.dvd_prod_of_mem
            (fun w => (Polynomial.X - Polynomial.C (F.node w)).comp (Polynomial.X + Polynomial.C (F.node v)))
            (Finset.mem_erase.2 ⟨core_arithmetic_eq_lem_15176, Finset.mem_univ v⟩)
        rwa [hX] at hd
      obtain ⟨q, hq⟩ := hdvd
      have h_step_hyp_15650 : (j : ℕ) < 2 * F.MatrixLinearNs1918 - m := by have := j.2; omega
      rw [hq, mul_pow, show ∀ A B : ℤ[X], A * (Polynomial.X ^ (2 * F.MatrixLinearNs1918 - m) * B) =
          Polynomial.X ^ (2 * F.MatrixLinearNs1918 - m) * (A * B) from fun A B => by ring,
        Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  · simp [hj]

end ArtinDedekindLSeries.CoreArithmeticNs1810.MatrixLinearNs1790
