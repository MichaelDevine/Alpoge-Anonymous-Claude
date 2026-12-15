import Proofs.AbelianHeights.CurveHeightsMvpolyPoly1410
import Proofs.PolynomialRings.ExplicitBoundsMvpolyPoly462

namespace ExplicitBounds.CurveHeights
open Arithmetic2
open Polynomial D

section Helpers
variable {F : Type} [Field F]

private theorem mvpoly_poly_deriv_eq_lem_104 (i : Fin 2) (G : (ArtinGaloisNs1316 F)[X]) (k : ℕ) :
    (val_iff_lem_160 i G).coeff k = MvPolynomial.pderiv i (G.coeff k) := by
  classical
  rw [val_iff_lem_160, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hk
  · rfl
  · rw [not_not.mp hk, map_zero]

private theorem mvpoly_poly_deriv_eq_lem_144 (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i : Fin 2) :
    val_iff_lem_160 i (abelianHeightsDef_452 f n N) = C (-MvPolynomial.pderiv i (mvpolyPolyDef_1410 f n)) := by
  ext k : 1
  rw [mvpoly_poly_deriv_eq_lem_104, abelianHeightsDef_452, coeff_sub, coeff_X_pow, coeff_C, coeff_C]
  by_cases hk : k = 0
  · subst hk
    simp [show (0 : ℕ) ≠ N by omega]
  · by_cases h_le_hyp_13218 : k = N <;> simp [hk, h_le_hyp_13218, show N ≠ 0 by omega]

private theorem mvpoly_poly_deriv_eq_lem_232 (P : ArtinGaloisNs1316 F) :
    mvpolyPolyDef_462 (MvPolynomial.pderiv 1 P) = derivative (mvpolyPolyDef_462 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyDef_462]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hp, derivative_mul]
    fin_cases i <;> simp [mvpolyPolyDef_462, MvPolynomial.pderiv_X]

private theorem polynomial_rings_eq_of_nat_deg_lem {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    mvpolyPolyDef_462 (mvpolyPolyDef_1410 f n) = f := by
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F[X]) hn
      (![Polynomial.X, 1] : Fin 2 → F[X]) rfl
  rw [mvpolyPolyDef_1410, mvpolyPolyDef_462, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  have hc : ((![1, Polynomial.X] : Fin 2 → F[X]) ∘ Equiv.swap (0 : Fin 2) 1) =
      ![Polynomial.X, 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [hc]
  simpa [MvPolynomial.aeval_def] using h

private theorem mvpoly_poly_nat_deg_eq_lem_4 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    mvpolyPolyDef_1410 f n = MvPolynomial.X 0 ^ (n - f.natDegree) * mvpolyPolyDef_1410 f f.natDegree := by
  refine matrix_linear_eq_of_mvpoly_poly_lem_104 (mvpoly_poly_nat_deg_le_lem_32 f n) ?_ ?_
  · have := (MvPolynomial.isHomogeneous_X_pow (R := F) (0 : Fin 2) (n - f.natDegree)).mul
      (mvpoly_poly_nat_deg_le_lem_32 f f.natDegree)
    rwa [Nat.sub_add_cancel hn] at this
  · rw [map_mul, map_pow, polynomial_rings_eq_of_nat_deg_lem hn, polynomial_rings_eq_of_nat_deg_lem le_rfl]
    simp [mvpolyPolyDef_462]

private theorem mvpoly_poly_nat_deg_ne_zero_lem {f : F[X]} (hf : f ≠ 0) :
    MvPolynomial.eval ![0, 1] (mvpolyPolyDef_1410 f f.natDegree) ≠ 0 := by
  rw [mvpoly_poly_coeff_eq_lem_52 (mvpoly_poly_nat_deg_le_lem_32 f _), polynomial_rings_eq_of_nat_deg_lem le_rfl]
  exact leadingCoeff_ne_zero.mpr hf

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_190 {p : ArtinGaloisNs1316 F} (hp : p ≠ 0) (h : p.totalDegree = 0) :
    IsUnit p := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at hp ⊢
  exact (isUnit_iff_ne_zero.mpr fun e => hp (by rw [e, map_zero])).map MvPolynomial.C

private theorem polynomial_rings_not_of_mvpoly_poly_lem_8 [CharZero F] {f : F[X]} (hf : Squarefree f) {n : ℕ}
    (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0) {π : ArtinGaloisNs1316 F}
    (hπ : Prime π)
    (hg : π ∣ mvpolyPolyDef_1410 f n)
    (hw : π ∣ MvPolynomial.pderiv 0 (mvpolyPolyDef_1410 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (mvpolyPolyDef_1410 f n)) : False := by
  have hdn : f.natDegree ≤ n := by omega
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := hf.ne_zero
  have h_step_hyp_63120 : mvpolyPolyDef_462 (mvpolyPolyDef_1410 f n) = f := polynomial_rings_eq_of_nat_deg_lem hdn
  have h_deriv_eq_hyp_6 := congrArg mvpolyPolyDef_462 (mvpoly_poly_nat_deg_le_lem_32 f n).sum_X_mul_pderiv
  have h_step_hyp_61424 : mvpolyPolyDef_462 (MvPolynomial.X 0 : ArtinGaloisNs1316 F) = 1 := by simp [mvpolyPolyDef_462]
  have hX1 : mvpolyPolyDef_462 (MvPolynomial.X 1 : ArtinGaloisNs1316 F) = Polynomial.X := by simp [mvpolyPolyDef_462]
  have h_le_hyp_14370 : mvpolyPolyDef_462 (MvPolynomial.C β : ArtinGaloisNs1316 F) = Polynomial.C β := by simp [mvpolyPolyDef_462]
  simp only [Fin.sum_univ_two, map_add, map_mul, map_nsmul, mvpoly_poly_deriv_eq_lem_232, h_step_hyp_63120, h_step_hyp_61424, hX1,
    one_mul] at h_deriv_eq_hyp_6
  have h_step_hyp_44190 : mvpolyPolyDef_462 (MvPolynomial.pderiv 0 (mvpolyPolyDef_1410 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (mvpolyPolyDef_1410 f n)) =
          n • f + (C β - X) * derivative f := by
    rw [map_add, map_mul, mvpoly_poly_deriv_eq_lem_232, h_step_hyp_63120, h_le_hyp_14370, ← h_deriv_eq_hyp_6]
    ring
  have hunit : IsUnit (mvpolyPolyDef_462 π) := by
    have hsep : IsCoprime f (derivative f) := PerfectField.separable_iff_squarefree.mpr hf
    have matrixLinearDef_1242 : IsCoprime f (C β - X) := by
      have h1 : IsCoprime (X - C β) f := by
        refine (irreducible_X_sub_C β).coprime_iff_not_dvd.mpr ?_
        rw [dvd_iff_isRoot]
        exact hβ
      have h2 : (C β - X : F[X]) = -(X - C β) := by ring
      rw [h2]
      exact h1.symm.neg_right
    have h1 : mvpolyPolyDef_462 π ∣ f := h_step_hyp_63120 ▸ map_dvd mvpolyPolyDef_462 hg
    have h2 : mvpolyPolyDef_462 π ∣ n • f + (C β - X) * derivative f := h_step_hyp_44190 ▸ map_dvd mvpolyPolyDef_462 hw
    have h3 : mvpolyPolyDef_462 π ∣ (C β - X) * derivative f := by
      refine (dvd_add_right ?_).mp h2
      rw [nsmul_eq_mul]
      exact dvd_mul_of_dvd_right h1 _
    exact (matrixLinearDef_1242.mul_right hsep).isUnit_of_dvd' h1 h3
  have nat_deg_lt_fld_2 : π ≠ 0 := hπ.ne_zero
  have hg0 : MvPolynomial.eval ![0, 1] (mvpolyPolyDef_1410 f f.natDegree) ≠ 0 := mvpoly_poly_nat_deg_ne_zero_lem core_arithmetic_eq_zero_lem_46
  have hsplit : mvpolyPolyDef_1410 f n = MvPolynomial.X 0 ^ (n - f.natDegree) * mvpolyPolyDef_1410 f f.natDegree :=
    mvpoly_poly_nat_deg_eq_lem_4 hdn
  have h_step_hyp_33332 : MvPolynomial.X 0 ∣ π := by
    have hg' := hg
    rw [hsplit] at hg'
    rcases hπ.dvd_or_dvd hg' with h | h
    · obtain ⟨q, hq⟩ := hπ.dvd_of_dvd_pow h
      have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        exact MvPolynomial.X_ne_zero _ hq
      have htd := congrArg MvPolynomial.totalDegree hq
      rw [MvPolynomial.totalDegree_mul_of_isDomain nat_deg_lt_fld_2 polynomial_rings_eq_lem_1442, MvPolynomial.totalDegree_X] at htd
      have IsPolyCoeffNatDegLePred6 : π.totalDegree ≠ 0 := fun h0 =>
          hπ.not_isUnit (polynomial_rings_prop_of_mvpoly_poly_lem_190 nat_deg_lt_fld_2 h0)
      have h_eq_hyp_3954 : IsUnit q := polynomial_rings_prop_of_mvpoly_poly_lem_190 polynomial_rings_eq_lem_1442 (by omega)
      exact h_eq_hyp_3954.dvd_mul_right.mp (dvd_of_eq hq)
    · exfalso
      have := nat_deg_tot_deg_le_of_mvpoly_poly_lem_26 (mvpoly_poly_nat_deg_le_lem_32 f _) hg0 h
      rw [natDegree_eq_zero_of_isUnit hunit] at this
      exact hπ.not_isUnit (polynomial_rings_prop_of_mvpoly_poly_lem_190 nat_deg_lt_fld_2 (by omega))
  have heval : ∀ P : ArtinGaloisNs1316 F, MvPolynomial.X 0 ∣ P → MvPolynomial.eval ![0, 1] P = 0 := by
    rintro P ⟨q, rfl⟩
    simp
  rcases hn with hn | hn
  · have h := heval _ (h_step_hyp_33332.trans hg)
    rw [hsplit, show n - f.natDegree = 0 by omega, pow_zero, one_mul] at h
    exact hg0 h
  · have h := heval _ (h_step_hyp_33332.trans hw)
    rw [hsplit, show n - f.natDegree = 1 by omega, pow_one] at h
    apply hg0
    simpa [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply] using h

end Helpers

theorem tot_deg_eq_zero_of_deriv_nat_deg_lem {F : Type} [Field F] [CharZero F] {f : F[X]}
    (hf : Squarefree f)
    {n N : ℕ} (hN : 1 ≤ N) (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0)
    {h : ArtinGaloisNs1316 F}
    (h1 : h ∣ tensor_liouville_le_lem_2 (abelianHeightsDef_452 f n N) (derivative (abelianHeightsDef_452 f n N)))
    (h2 : h ∣ tensor_liouville_le_lem_2 (abelianHeightsDef_452 f n N) (mvpolyPolyDerivDef_68 (abelianHeightsDef_452 f n N) 1 β 0)) : h.totalDegree = 0 := by
  have h_step_hyp_18768 : (abelianHeightsDef_452 f n N).Monic := nat_deg_eq_lem_12 f n hN
  have hdim : (AdjoinRoot.powerBasis' h_step_hyp_18768).dim = N := nat_deg_le_lem_234 f n N
  have hnorm : ∀ u : ArtinGaloisNs1316 F, Algebra.norm (ArtinGaloisNs1316 F) (AdjoinRoot.of (abelianHeightsDef_452 f n N) u) = u ^ N := by
    intro u
    rw [← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap_of_basis
        (AdjoinRoot.powerBasis' h_step_hyp_18768).basis,
      Fintype.card_fin, hdim]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : AdjoinRoot.root (abelianHeightsDef_452 f n N) ^ N =
      AdjoinRoot.of (abelianHeightsDef_452 f n N) (mvpolyPolyDef_1410 f n) := by
    have h0 : AdjoinRoot.mk (abelianHeightsDef_452 f n N) (X ^ N - C (mvpolyPolyDef_1410 f n)) = 0 := AdjoinRoot.mk_self
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
  have hrN : Algebra.norm (ArtinGaloisNs1316 F) (AdjoinRoot.root (abelianHeightsDef_452 f n N)) ^ N = mvpolyPolyDef_1410 f n ^ N := by
    rw [← map_pow, witt_subspace_prop_of_mvpoly_poly_lem_138, hnorm]
  have diff_deriv_eq_lem_12 : derivative (abelianHeightsDef_452 f n N) = C (N : ArtinGaloisNs1316 F) * X ^ (N - 1) := by
    simp [abelianHeightsDef_452, derivative_X_pow]
  have h_step_hyp_54514 : tensor_liouville_le_lem_2 (abelianHeightsDef_452 f n N) (derivative (abelianHeightsDef_452 f n N)) =
      (N : ArtinGaloisNs1316 F) ^ N * Algebra.norm (ArtinGaloisNs1316 F) (AdjoinRoot.root (abelianHeightsDef_452 f n N)) ^ (N - 1) := by
    rw [tensor_liouville_le_lem_2, diff_deriv_eq_lem_12, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X, map_mul, map_pow, hnorm]
  have h_nat_deg_hyp_6 : mvpolyPolyDerivDef_68 (abelianHeightsDef_452 f n N) 1 β 0 = C (-(MvPolynomial.pderiv 0 (mvpolyPolyDef_1410 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (mvpolyPolyDef_1410 f n))) := by
    rw [mvpolyPolyDerivDef_68, mvpoly_poly_deriv_eq_lem_144 f n hN, mvpoly_poly_deriv_eq_lem_144 f n hN]
    simp only [map_one, map_zero, zero_mul, add_zero, one_mul, ← Polynomial.C_mul,
        ← Polynomial.C_add]
    congr 1
    ring
  have h_step_hyp_29408 : tensor_liouville_le_lem_2 (abelianHeightsDef_452 f n N) (mvpolyPolyDerivDef_68 (abelianHeightsDef_452 f n N) 1 β 0) =
      (-(MvPolynomial.pderiv 0 (mvpolyPolyDef_1410 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (mvpolyPolyDef_1410 f n))) ^ N := by
    rw [tensor_liouville_le_lem_2, h_nat_deg_hyp_6, AdjoinRoot.mk_C, hnorm]
  rw [h_step_hyp_54514] at h1
  rw [h_step_hyp_29408] at h2
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := hf.ne_zero
  have hg0 : mvpolyPolyDef_1410 f n ≠ 0 := mvpoly_poly_ne_zero_of_nat_deg_lem_2 core_arithmetic_eq_zero_lem_46 (by omega)
  have hr0 : Algebra.norm (ArtinGaloisNs1316 F) (AdjoinRoot.root (abelianHeightsDef_452 f n N)) ≠ 0 := by
    intro h0
    apply pow_ne_zero N hg0
    rw [← hrN, h0, zero_pow (by omega)]
  have h_le_hyp_1094 : IsUnit ((N : ArtinGaloisNs1316 F) ^ N) := by
    refine IsUnit.pow _ ?_
    rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := F)) N]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))).map _
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
    rintro rfl
    exact mul_ne_zero h_le_hyp_1094.ne_zero (pow_ne_zero _ hr0) (zero_dvd_iff.mp h1)
  suffices hu : IsUnit h by
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have polynomial_rings_eq_lem_496 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hb
      exact zero_ne_one hb
    have := congrArg MvPolynomial.totalDegree hb
    rw [MvPolynomial.totalDegree_mul_of_isDomain infPlaceFinPlaceDiscrDef polynomial_rings_eq_lem_496, MvPolynomial.totalDegree_one] at this
    omega
  by_contra hu
  obtain ⟨π, hπi, h_step_hyp_19106⟩ := WfDvdMonoid.exists_irreducible_factor hu infPlaceFinPlaceDiscrDef
  have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
  have h_step_hyp_58322 : π ∣ Algebra.norm (ArtinGaloisNs1316 F) (AdjoinRoot.root (abelianHeightsDef_452 f n N)) := by
    rcases hπ.dvd_or_dvd (h_step_hyp_19106.trans h1) with h | h
    · exact absurd (isUnit_of_dvd_unit h h_le_hyp_1094) hπ.not_isUnit
    · exact hπ.dvd_of_dvd_pow h
  have h_step_hyp_32382 : π ∣ mvpolyPolyDef_1410 f n := by
    refine hπ.dvd_of_dvd_pow (n := N) ?_
    rw [← hrN]
    exact dvd_pow h_step_hyp_58322 (by omega)
  have h_dvd_hyp_206 := dvd_neg.mp (hπ.dvd_of_dvd_pow (h_step_hyp_19106.trans h2))
  exact polynomial_rings_not_of_mvpoly_poly_lem_8 hf hn hβ hπ h_step_hyp_32382 h_dvd_hyp_206

end ExplicitBounds.CurveHeights
