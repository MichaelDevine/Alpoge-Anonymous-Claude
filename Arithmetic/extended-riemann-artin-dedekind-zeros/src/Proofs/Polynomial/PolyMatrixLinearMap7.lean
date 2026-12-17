module

public import Proofs.Polynomial.PolyMatrixFinset15

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.PolyMatrixNs24

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Polynomial

theorem poly_coeff_lem (P q : ℤ[X]) (j N : ℕ) (g : ℤ[X]) (hg : g.natDegree < N) :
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

theorem poly_coeff_eq_zero_lem_11 {a : ℤ} {s j : ℕ} {p : ℤ[X]}
    (hp : (Polynomial.X - C a) ^ s ∣ p) (hj : j < s) : (p.comp (Polynomial.X + C a)).coeff j = 0 := by
  obtain ⟨h, rfl⟩ := hp
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, coeff_X_pow_mul',
    ite_eq_right (by omega)]

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem poly_lem_156 : F.polyProdDef_4.Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (F.node w)

theorem poly_lem_59 (v : Fin k) : (Polynomial.X - C (F.node v)) ∣ F.polyProdDef_4 :=
  Finset.dvd_prod_of_mem (fun w => Polynomial.X - C (F.node w)) (Finset.mem_univ v)

theorem poly_eq_lem_172 : F.polyProdDef_4.natDegree = k := by
  unfold AuxNs5834.polyProdDef_4
  rw [natDegree_prod_of_monic]
  · simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  · intro w _
    exact monic_X_sub_C _

theorem poly_lt_lem_28 (m c : ℕ) :
    ((F.polyProdDef_4 ^ m * Polynomial.X ^ c) %ₘ F.polyProdDef_4 ^ (2 * F.aux_sym_7579)).natDegree < k * (2 * F.aux_sym_7579) := by
  have aux_sym_8921 : (F.polyProdDef_4 ^ (2 * F.aux_sym_7579)).natDegree = k * (2 * F.aux_sym_7579) := by
    rw [natDegree_pow, poly_eq_lem_172]
    ring
  have hpos : 0 < k * (2 * F.aux_sym_7579) :=
    Nat.mul_pos (by have := F.two_le; omega) (by have := F.fld_2981; omega)
  rw [← aux_sym_8921]
  refine natDegree_modByMonic_lt _ ((poly_lem_156 F).pow _) fun h => ?_
  rw [h, natDegree_one] at aux_sym_8921
  omega

theorem aux_lem_280 (m c : ℕ) (h : m ≤ 2 * F.aux_sym_7579) :
    (F.polyProdDef_4 ^ m * Polynomial.X ^ c) %ₘ F.polyProdDef_4 ^ (2 * F.aux_sym_7579) =
      F.polyProdDef_4 ^ m * (Polynomial.X ^ c - F.polyProdDef_4 ^ (2 * F.aux_sym_7579 - m) *
        ((F.polyProdDef_4 ^ m * Polynomial.X ^ c) /ₘ F.polyProdDef_4 ^ (2 * F.aux_sym_7579))) := by
  have hp : F.polyProdDef_4 ^ (2 * F.aux_sym_7579) = F.polyProdDef_4 ^ m * F.polyProdDef_4 ^ (2 * F.aux_sym_7579 - m) := by
    rw [← pow_add]
    congr 1
    omega
  rw [Polynomial.modByMonic_eq_sub_mul_div]
  generalize (F.polyProdDef_4 ^ m * Polynomial.X ^ c) /ₘ F.polyProdDef_4 ^ (2 * F.aux_sym_7579) = Q
  rw [hp]
  ring

theorem poly_lem_140 (m c : ℕ) (h : m ≤ 2 * F.aux_sym_7579) :
    ((F.polyProdDef_4 ^ m * Polynomial.X ^ c) %ₘ F.polyProdDef_4 ^ (2 * F.aux_sym_7579)) /ₘ F.polyProdDef_4 ^ m =
      Polynomial.X ^ c - F.polyProdDef_4 ^ (2 * F.aux_sym_7579 - m) *
        ((F.polyProdDef_4 ^ m * Polynomial.X ^ c) /ₘ F.polyProdDef_4 ^ (2 * F.aux_sym_7579)) := by
  rw [aux_lem_280 F m c h, mul_divByMonic_cancel_left _ ((poly_lem_156 F).pow _)]

theorem poly_lem_100 {m c d : ℕ} (hd : d ≤ m) :
    F.polyProdDef_4 ^ d ∣ (F.polyProdDef_4 ^ m * Polynomial.X ^ c) %ₘ F.polyProdDef_4 ^ (2 * F.aux_sym_7579) := by
  rcases le_or_gt m (2 * F.aux_sym_7579) with h | h
  · rw [aux_lem_280 F m c h]
    exact (pow_dvd_pow _ hd).mul_right _
  · rw [(modByMonic_eq_zero_iff_dvd ((poly_lem_156 F).pow _)).2 ((pow_dvd_pow _ h.le).mul_right _)]
    exact dvd_zero _

end aux_sym_10207.aux_sym_4778.PolyMatrixNs24

namespace aux_sym_10207.aux_sym_4778.AuxNs5681

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

def polyMatrixCoeffDef_9 (b m : ℕ) : Matrix (Fin b × Fin k) (Fin (k * (2 * F.aux_sym_7579))) ℤ :=
  Matrix.of fun aux_sym_10603 n => (((Polynomial.X : ℤ[X]) ^ (n : ℕ) /ₘ F.polyProdDef_4 ^ m).comp
    (Polynomial.X + Polynomial.C (F.node aux_sym_10603.2))).coeff aux_sym_10603.1

def lift (m e : ℕ) : Matrix (Fin (k * (2 * F.aux_sym_7579))) (Fin e) ℤ :=
  Matrix.of fun n c => ((F.polyProdDef_4 ^ m * (Polynomial.X : ℤ[X]) ^ (c : ℕ)) %ₘ F.polyProdDef_4 ^ (2 * F.aux_sym_7579)).coeff n

theorem aux_eq_lem_13122 {b m : ℕ} (h : m + b ≤ 2 * F.aux_sym_7579) (e : ℕ) :
    polyMatrixCoeffDef_9 F b m * lift F m e = F.matrixDef_120 b e := by
  ext aux_sym_10603 c
  rw [Matrix.mul_apply]
  simp only [polyMatrixCoeffDef_9, lift, Matrix.of_apply, AuxNs5834.matrixDef_120]
  rw [PolyMatrixNs24.poly_coeff_lem _ _ _ _ _ (PolyMatrixNs24.poly_lt_lem_28 F m c),
    PolyMatrixNs24.poly_lem_140 F m c (by omega), sub_comp, coeff_sub, X_pow_comp,
    coeff_X_add_C_pow, PolyMatrixNs24.poly_coeff_eq_zero_lem_11 (s := b) ?_ aux_sym_10603.1.isLt, sub_zero, mul_comm]
  exact (pow_dvd_pow_of_dvd (PolyMatrixNs24.poly_lem_59 F aux_sym_10603.2) b).trans
    ((pow_dvd_pow _ (by omega)).mul_right _)

theorem aux_eq_zero_lem_1716 {b m m' : ℕ} (h : m' + b ≤ m) (e : ℕ) :
    polyMatrixCoeffDef_9 F b m' * lift F m e = 0 := by
  ext aux_sym_10603 c
  rw [Matrix.mul_apply]
  simp only [polyMatrixCoeffDef_9, lift, Matrix.of_apply, Matrix.zero_apply]
  rw [PolyMatrixNs24.poly_coeff_lem _ _ _ _ _ (PolyMatrixNs24.poly_lt_lem_28 F m c)]
  obtain ⟨r, hr⟩ := PolyMatrixNs24.poly_lem_100 F (c := c) h
  rw [hr, pow_add, mul_assoc, mul_divByMonic_cancel_left _ ((PolyMatrixNs24.poly_lem_156 F).pow _)]
  exact PolyMatrixNs24.poly_coeff_eq_zero_lem_11
    ((pow_dvd_pow_of_dvd (PolyMatrixNs24.poly_lem_59 F aux_sym_10603.2) b).mul_right _) aux_sym_10603.1.isLt

end aux_sym_10207.aux_sym_4778.AuxNs5681
