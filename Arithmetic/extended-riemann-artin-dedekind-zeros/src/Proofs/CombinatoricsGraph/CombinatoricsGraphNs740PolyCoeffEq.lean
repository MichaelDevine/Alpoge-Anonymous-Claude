module

public import Proofs.WittSubspace.CoreArithmeticNs1810Matrix852

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphNs740

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Polynomial

theorem poly_coeff_eq_of_nat_deg_sum_lem (P q : ℤ[X]) (j N : ℕ) (g : ℤ[X]) (hg : g.natDegree < N) :
    ∑ n : Fin N, ((Polynomial.X ^ (n : ℕ) /ₘ P).comp q).coeff j * g.coeff n =
      ((g /ₘ P).comp q).coeff j := by
  let L : ℤ[X] →ₗ[ℤ] ℤ :=
    (lcoeff ℤ j).comp ((compRingHom q).toIntAlgHom.toLinearMap.comp (divByMonicHom P))
  have hL : ∀ p, L p = ((p /ₘ P).comp q).coeff j := fun p => rfl
  calc ∑ n : Fin N, ((Polynomial.X ^ (n : ℕ) /ₘ P).comp q).coeff j * g.coeff n
      = ∑ n ∈ Finset.range N, L (g.coeff n • Polynomial.X ^ n) := by
        rw [Fin.sum_univ_eq_sum_range (fun n => ((Polynomial.X ^ n /ₘ P).comp q).coeff j * g.coeff n)]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_smul, hL, smul_eq_mul, mul_comm]
    _ = L (∑ n ∈ Finset.range N, g.coeff n • Polynomial.X ^ n) := (map_sum L _ _).symm
    _ = L g := by
        congr 1
        conv_rhs => rw [g.as_sum_range' N hg]
        simp only [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
    _ = ((g /ₘ P).comp q).coeff j := hL g

theorem poly_coeff_eq_zero_lem_16 {a : ℤ} {s j : ℕ} {p : ℤ[X]}
    (hp : (Polynomial.X - C a) ^ s ∣ p) (hj : j < s) : (p.comp (Polynomial.X + C a)).coeff j = 0 := by
  obtain ⟨h, rfl⟩ := hp
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, coeff_X_pow_mul',
    ite_eq_right (by omega)]

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem nat_deg_eq_lem_192 : F.polyProdDef_4.Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (F.node w)

theorem poly_nat_deg_dvd_lem (v : Fin k) : (Polynomial.X - C (F.node v)) ∣ F.polyProdDef_4 :=
  Finset.dvd_prod_of_mem (fun w => Polynomial.X - C (F.node w)) (Finset.mem_univ v)

theorem card_nat_deg_eq_lem_24 : F.polyProdDef_4.natDegree = k := by
  unfold WittSubspaceNs1028.polyProdDef_4
  rw [natDegree_prod_of_monic]
  · simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  · intro w _
    exact monic_X_sub_C _

theorem poly_nat_deg_lt_lem_12 (m c : ℕ) :
    ((F.polyProdDef_4 ^ m * Polynomial.X ^ c) %ₘ F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918)).natDegree < k * (2 * F.MatrixLinearNs1918) := by
  have IsPolyCoeffNatDegLePred6 : (F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918)).natDegree = k * (2 * F.MatrixLinearNs1918) := by
    rw [natDegree_pow, card_nat_deg_eq_lem_24]
    ring
  have hpos : 0 < k * (2 * F.MatrixLinearNs1918) :=
    Nat.mul_pos (by have := F.two_le; omega) (by have := F.prop_fld_2390; omega)
  rw [← IsPolyCoeffNatDegLePred6]
  refine natDegree_modByMonic_lt _ ((nat_deg_eq_lem_192 F).pow _) fun h => ?_
  rw [h, natDegree_one] at IsPolyCoeffNatDegLePred6
  omega

theorem combinatorics_graph_iff_lem_4 (m c : ℕ) (h : m ≤ 2 * F.MatrixLinearNs1918) :
    (F.polyProdDef_4 ^ m * Polynomial.X ^ c) %ₘ F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918) =
      F.polyProdDef_4 ^ m * (Polynomial.X ^ c - F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918 - m) *
        ((F.polyProdDef_4 ^ m * Polynomial.X ^ c) /ₘ F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918))) := by
  have hp : F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918) = F.polyProdDef_4 ^ m * F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918 - m) := by
    rw [← pow_add]
    congr 1
    omega
  rw [Polynomial.modByMonic_eq_sub_mul_div]
  generalize (F.polyProdDef_4 ^ m * Polynomial.X ^ c) /ₘ F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918) = Q
  rw [hp]
  ring

theorem poly_eq_lem_282 (m c : ℕ) (h : m ≤ 2 * F.MatrixLinearNs1918) :
    ((F.polyProdDef_4 ^ m * Polynomial.X ^ c) %ₘ F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918)) /ₘ F.polyProdDef_4 ^ m =
      Polynomial.X ^ c - F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918 - m) *
        ((F.polyProdDef_4 ^ m * Polynomial.X ^ c) /ₘ F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918)) := by
  rw [combinatorics_graph_iff_lem_4 F m c h, mul_divByMonic_cancel_left _ ((nat_deg_eq_lem_192 F).pow _)]

theorem poly_dvd_lem_2 {m c d : ℕ} (hd : d ≤ m) :
    F.polyProdDef_4 ^ d ∣ (F.polyProdDef_4 ^ m * Polynomial.X ^ c) %ₘ F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918) := by
  rcases le_or_gt m (2 * F.MatrixLinearNs1918) with h | h
  · rw [combinatorics_graph_iff_lem_4 F m c h]
    exact (pow_dvd_pow _ hd).mul_right _
  · rw [(modByMonic_eq_zero_iff_dvd ((nat_deg_eq_lem_192 F).pow _)).2 ((pow_dvd_pow _ h.le).mul_right _)]
    exact dvd_zero _

end ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphNs740

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphPolyNs2

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

def polyMatrixCoeffDef (b m : ℕ) : Matrix (Fin b × Fin k) (Fin (k * (2 * F.MatrixLinearNs1918))) ℤ :=
  Matrix.of fun artinGaloisDef_1574 n => (((Polynomial.X : ℤ[X]) ^ (n : ℕ) /ₘ F.polyProdDef_4 ^ m).comp
    (Polynomial.X + Polynomial.C (F.node artinGaloisDef_1574.2))).coeff artinGaloisDef_1574.1

def lift (m e : ℕ) : Matrix (Fin (k * (2 * F.MatrixLinearNs1918))) (Fin e) ℤ :=
  Matrix.of fun n c => ((F.polyProdDef_4 ^ m * (Polynomial.X : ℤ[X]) ^ (c : ℕ)) %ₘ F.polyProdDef_4 ^ (2 * F.MatrixLinearNs1918)).coeff n

theorem combinatorics_graph_eq_lem_4970 {b m : ℕ} (h : m + b ≤ 2 * F.MatrixLinearNs1918) (e : ℕ) :
    polyMatrixCoeffDef F b m * lift F m e = F.matrixDef_334 b e := by
  ext artinGaloisDef_1574 c
  rw [Matrix.mul_apply]
  simp only [polyMatrixCoeffDef, lift, Matrix.of_apply, WittSubspaceNs1028.matrixDef_334]
  rw [CombinatoricsGraphNs740.poly_coeff_eq_of_nat_deg_sum_lem _ _ _ _ _ (CombinatoricsGraphNs740.poly_nat_deg_lt_lem_12 F m c),
    CombinatoricsGraphNs740.poly_eq_lem_282 F m c (by omega), sub_comp, coeff_sub, X_pow_comp,
    coeff_X_add_C_pow, CombinatoricsGraphNs740.poly_coeff_eq_zero_lem_16 (s := b) ?_ artinGaloisDef_1574.1.isLt, sub_zero, mul_comm]
  exact (pow_dvd_pow_of_dvd (CombinatoricsGraphNs740.poly_nat_deg_dvd_lem F artinGaloisDef_1574.2) b).trans
    ((pow_dvd_pow _ (by omega)).mul_right _)

theorem combinatorics_graph_eq_zero_lem_484 {b m m' : ℕ} (h : m' + b ≤ m) (e : ℕ) :
    polyMatrixCoeffDef F b m' * lift F m e = 0 := by
  ext artinGaloisDef_1574 c
  rw [Matrix.mul_apply]
  simp only [polyMatrixCoeffDef, lift, Matrix.of_apply, Matrix.zero_apply]
  rw [CombinatoricsGraphNs740.poly_coeff_eq_of_nat_deg_sum_lem _ _ _ _ _ (CombinatoricsGraphNs740.poly_nat_deg_lt_lem_12 F m c)]
  obtain ⟨r, hr⟩ := CombinatoricsGraphNs740.poly_dvd_lem_2 F (c := c) h
  rw [hr, pow_add, mul_assoc, mul_divByMonic_cancel_left _ ((CombinatoricsGraphNs740.nat_deg_eq_lem_192 F).pow _)]
  exact CombinatoricsGraphNs740.poly_coeff_eq_zero_lem_16
    ((pow_dvd_pow_of_dvd (CombinatoricsGraphNs740.poly_nat_deg_dvd_lem F artinGaloisDef_1574.2) b).mul_right _) artinGaloisDef_1574.1.isLt

end ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphPolyNs2
