import Proofs.NumberField.NumberFieldMvpolyPoly115
import Proofs.MvPolynomial.MvpolyPolyMatrix138

namespace aux_sym_4781.AuxNs1710
open aux_sym_5167
open Polynomial D

section Helpers
variable {F : Type} [Field F]

private theorem mvpoly_coeff_eq_lem_25 (i : Fin 2) (G : (AuxStruct153 F)[X]) (k : ℕ) :
    (aux_sym_3308 i G).coeff k = MvPolynomial.pderiv i (G.coeff k) := by
  classical
  rw [aux_sym_3308, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hk
  · rfl
  · rw [not_not.mp hk, map_zero]

private theorem mvpoly_eq_of_poly_lem_4 (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i : Fin 2) :
    aux_sym_3308 i (polyDef_111 f n N) = C (-MvPolynomial.pderiv i (mvpolyPolyDef_37 f n)) := by
  ext k : 1
  rw [mvpoly_coeff_eq_lem_25, polyDef_111, coeff_sub, coeff_X_pow, coeff_C, coeff_C]
  by_cases hk : k = 0
  · subst hk
    simp [show (0 : ℕ) ≠ N by omega]
  · by_cases h_step_47642 : k = N <;> simp [hk, h_step_47642, show N ≠ 0 by omega]

private theorem mvpoly_eq_lem_186 (P : AuxStruct153 F) :
    aux_sym_3584 (MvPolynomial.pderiv 1 P) = derivative (aux_sym_3584 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_3584]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hp, derivative_mul]
    fin_cases i <;> simp [aux_sym_3584, MvPolynomial.pderiv_X]

private theorem eq_of_poly_lem_84 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    aux_sym_3584 (mvpolyPolyDef_37 f n) = f := by
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F[X]) hn
      (![Polynomial.X, 1] : Fin 2 → F[X]) rfl
  rw [mvpolyPolyDef_37, aux_sym_3584, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  have hc : ((![1, Polynomial.X] : Fin 2 → F[X]) ∘ Equiv.swap (0 : Fin 2) 1) =
      ![Polynomial.X, 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [hc]
  simpa [MvPolynomial.aeval_def] using h

private theorem mvpoly_poly_eq_lem_12 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    mvpolyPolyDef_37 f n = MvPolynomial.X 0 ^ (n - f.natDegree) * mvpolyPolyDef_37 f f.natDegree := by
  refine eq_of_mvpoly_lem_57 (of_poly_lem_200 f n) ?_ ?_
  · have := (MvPolynomial.isHomogeneous_X_pow (R := F) (0 : Fin 2) (n - f.natDegree)).mul
      (of_poly_lem_200 f f.natDegree)
    rwa [Nat.sub_add_cancel hn] at this
  · rw [map_mul, map_pow, eq_of_poly_lem_84 hn, eq_of_poly_lem_84 le_rfl]
    simp [aux_sym_3584]

private theorem mvpoly_poly_ne_zero_lem_13 {f : F[X]} (hf : f ≠ 0) :
    MvPolynomial.eval ![0, 1] (mvpolyPolyDef_37 f f.natDegree) ≠ 0 := by
  rw [mvpoly_coeff_eq_lem_21 (of_poly_lem_200 f _), eq_of_poly_lem_84 le_rfl]
  exact leadingCoeff_ne_zero.mpr hf

private theorem of_mvpoly_lem_64 {p : AuxStruct153 F} (hp : p ≠ 0) (h : p.totalDegree = 0) :
    IsUnit p := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at hp ⊢
  exact (isUnit_iff_ne_zero.mpr fun e => hp (by rw [e, map_zero])).map MvPolynomial.C

private theorem of_mvpoly_poly_lem_61 [CharZero F] {f : F[X]} (hf : Squarefree f) {n : ℕ}
    (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0) {π : AuxStruct153 F}
    (hπ : Prime π)
    (hg : π ∣ mvpolyPolyDef_37 f n)
    (hw : π ∣ MvPolynomial.pderiv 0 (mvpolyPolyDef_37 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (mvpolyPolyDef_37 f n)) : False := by
  have hdn : f.natDegree ≤ n := by omega
  have aux_sym_706 : f ≠ 0 := hf.ne_zero
  have h_step_55898 : aux_sym_3584 (mvpolyPolyDef_37 f n) = f := eq_of_poly_lem_84 hdn
  have h_step_9816 := congrArg aux_sym_3584 (of_poly_lem_200 f n).sum_X_mul_pderiv
  have h_step_54353 : aux_sym_3584 (MvPolynomial.X 0 : AuxStruct153 F) = 1 := by simp [aux_sym_3584]
  have hX1 : aux_sym_3584 (MvPolynomial.X 1 : AuxStruct153 F) = Polynomial.X := by simp [aux_sym_3584]
  have h_step_51924 : aux_sym_3584 (MvPolynomial.C β : AuxStruct153 F) = Polynomial.C β := by simp [aux_sym_3584]
  simp only [Fin.sum_univ_two, map_add, map_mul, map_nsmul, mvpoly_eq_lem_186, h_step_55898, h_step_54353, hX1,
    one_mul] at h_step_9816
  have h_step_39040 : aux_sym_3584 (MvPolynomial.pderiv 0 (mvpolyPolyDef_37 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (mvpolyPolyDef_37 f n)) =
          n • f + (C β - X) * derivative f := by
    rw [map_add, map_mul, mvpoly_eq_lem_186, h_step_55898, h_step_51924, ← h_step_9816]
    ring
  have hunit : IsUnit (aux_sym_3584 π) := by
    have hsep : IsCoprime f (derivative f) := PerfectField.separable_iff_squarefree.mpr hf
    have aux_sym_8385 : IsCoprime f (C β - X) := by
      have h1 : IsCoprime (X - C β) f := by
        refine (irreducible_X_sub_C β).coprime_iff_not_dvd.mpr ?_
        rw [dvd_iff_isRoot]
        exact hβ
      have h2 : (C β - X : F[X]) = -(X - C β) := by ring
      rw [h2]
      exact h1.symm.neg_right
    have h1 : aux_sym_3584 π ∣ f := h_step_55898 ▸ map_dvd aux_sym_3584 hg
    have h2 : aux_sym_3584 π ∣ n • f + (C β - X) * derivative f := h_step_39040 ▸ map_dvd aux_sym_3584 hw
    have h3 : aux_sym_3584 π ∣ (C β - X) * derivative f := by
      refine (dvd_add_right ?_).mp h2
      rw [nsmul_eq_mul]
      exact dvd_mul_of_dvd_right h1 _
    exact (aux_sym_8385.mul_right hsep).isUnit_of_dvd' h1 h3
  have aux_sym_5293 : π ≠ 0 := hπ.ne_zero
  have hg0 : MvPolynomial.eval ![0, 1] (mvpolyPolyDef_37 f f.natDegree) ≠ 0 := mvpoly_poly_ne_zero_lem_13 aux_sym_706
  have hsplit : mvpolyPolyDef_37 f n = MvPolynomial.X 0 ^ (n - f.natDegree) * mvpolyPolyDef_37 f f.natDegree :=
    mvpoly_poly_eq_lem_12 hdn
  have h_step_29364 : MvPolynomial.X 0 ∣ π := by
    have hg' := hg
    rw [hsplit] at hg'
    rcases hπ.dvd_or_dvd hg' with h | h
    · obtain ⟨q, hq⟩ := hπ.dvd_of_dvd_pow h
      have aux_sym_2439 : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        exact MvPolynomial.X_ne_zero _ hq
      have htd := congrArg MvPolynomial.totalDegree hq
      rw [MvPolynomial.totalDegree_mul_of_isDomain aux_sym_5293 aux_sym_2439, MvPolynomial.totalDegree_X] at htd
      have aux_sym_8921 : π.totalDegree ≠ 0 := fun h0 =>
          hπ.not_isUnit (of_mvpoly_lem_64 aux_sym_5293 h0)
      have h_step_22354 : IsUnit q := of_mvpoly_lem_64 aux_sym_2439 (by omega)
      exact h_step_22354.dvd_mul_right.mp (dvd_of_eq hq)
    · exfalso
      have := mvpoly_poly_le_of_eval_lem (of_poly_lem_200 f _) hg0 h
      rw [natDegree_eq_zero_of_isUnit hunit] at this
      exact hπ.not_isUnit (of_mvpoly_lem_64 aux_sym_5293 (by omega))
  have heval : ∀ P : AuxStruct153 F, MvPolynomial.X 0 ∣ P → MvPolynomial.eval ![0, 1] P = 0 := by
    rintro P ⟨q, rfl⟩
    simp
  rcases hn with hn | hn
  · have h := heval _ (h_step_29364.trans hg)
    rw [hsplit, show n - f.natDegree = 0 by omega, pow_zero, one_mul] at h
    exact hg0 h
  · have h := heval _ (h_step_29364.trans hw)
    rw [hsplit, show n - f.natDegree = 1 by omega, pow_one] at h
    apply hg0
    simpa [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply] using h

end Helpers

theorem mvpoly_eq_zero_of_poly_eval_lem {F : Type} [Field F] [CharZero F] {f : F[X]}
    (hf : Squarefree f)
    {n N : ℕ} (hN : 1 ≤ N) (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0)
    {h : AuxStruct153 F}
    (h1 : h ∣ aux_sym_81 (polyDef_111 f n N) (derivative (polyDef_111 f n N)))
    (h2 : h ∣ aux_sym_81 (polyDef_111 f n N) (aux_sym_9992 (polyDef_111 f n N) 1 β 0)) : h.totalDegree = 0 := by
  have h_step_16576 : (polyDef_111 f n N).Monic := poly_lem_8 f n hN
  have hdim : (AdjoinRoot.powerBasis' h_step_16576).dim = N := poly_eq_lem_160 f n N
  have hnorm : ∀ u : AuxStruct153 F, Algebra.norm (AuxStruct153 F) (AdjoinRoot.of (polyDef_111 f n N) u) = u ^ N := by
    intro u
    rw [← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap_of_basis
        (AdjoinRoot.powerBasis' h_step_16576).basis,
      Fintype.card_fin, hdim]
  have aux_sym_5102 : AdjoinRoot.root (polyDef_111 f n N) ^ N =
      AdjoinRoot.of (polyDef_111 f n N) (mvpolyPolyDef_37 f n) := by
    have h0 : AdjoinRoot.mk (polyDef_111 f n N) (X ^ N - C (mvpolyPolyDef_37 f n)) = 0 := AdjoinRoot.mk_self
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
  have hrN : Algebra.norm (AuxStruct153 F) (AdjoinRoot.root (polyDef_111 f n N)) ^ N = mvpolyPolyDef_37 f n ^ N := by
    rw [← map_pow, aux_sym_5102, hnorm]
  have aux_sym_2511 : derivative (polyDef_111 f n N) = C (N : AuxStruct153 F) * X ^ (N - 1) := by
    simp [polyDef_111, derivative_X_pow]
  have h_step_48273 : aux_sym_81 (polyDef_111 f n N) (derivative (polyDef_111 f n N)) =
      (N : AuxStruct153 F) ^ N * Algebra.norm (AuxStruct153 F) (AdjoinRoot.root (polyDef_111 f n N)) ^ (N - 1) := by
    rw [aux_sym_81, aux_sym_2511, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X, map_mul, map_pow, hnorm]
  have h_step_9062 : aux_sym_9992 (polyDef_111 f n N) 1 β 0 = C (-(MvPolynomial.pderiv 0 (mvpolyPolyDef_37 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (mvpolyPolyDef_37 f n))) := by
    rw [aux_sym_9992, mvpoly_eq_of_poly_lem_4 f n hN, mvpoly_eq_of_poly_lem_4 f n hN]
    simp only [map_one, map_zero, zero_mul, add_zero, one_mul, ← Polynomial.C_mul,
        ← Polynomial.C_add]
    congr 1
    ring
  have h_step_25978 : aux_sym_81 (polyDef_111 f n N) (aux_sym_9992 (polyDef_111 f n N) 1 β 0) =
      (-(MvPolynomial.pderiv 0 (mvpolyPolyDef_37 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (mvpolyPolyDef_37 f n))) ^ N := by
    rw [aux_sym_81, h_step_9062, AdjoinRoot.mk_C, hnorm]
  rw [h_step_48273] at h1
  rw [h_step_25978] at h2
  have aux_sym_706 : f ≠ 0 := hf.ne_zero
  have hg0 : mvpolyPolyDef_37 f n ≠ 0 := ne_zero_of_poly_lem_29 aux_sym_706 (by omega)
  have hr0 : Algebra.norm (AuxStruct153 F) (AdjoinRoot.root (polyDef_111 f n N)) ≠ 0 := by
    intro h0
    apply pow_ne_zero N hg0
    rw [← hrN, h0, zero_pow (by omega)]
  have h_step_3933 : IsUnit ((N : AuxStruct153 F) ^ N) := by
    refine IsUnit.pow _ ?_
    rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := F)) N]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))).map _
  have aux_sym_8602 : h ≠ 0 := by
    rintro rfl
    exact mul_ne_zero h_step_3933.ne_zero (pow_ne_zero _ hr0) (zero_dvd_iff.mp h1)
  suffices hu : IsUnit h by
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have aux_sym_989 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hb
      exact zero_ne_one hb
    have := congrArg MvPolynomial.totalDegree hb
    rw [MvPolynomial.totalDegree_mul_of_isDomain aux_sym_8602 aux_sym_989, MvPolynomial.totalDegree_one] at this
    omega
  by_contra hu
  obtain ⟨π, hπi, h_step_16899⟩ := WfDvdMonoid.exists_irreducible_factor hu aux_sym_8602
  have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
  have h_step_51619 : π ∣ Algebra.norm (AuxStruct153 F) (AdjoinRoot.root (polyDef_111 f n N)) := by
    rcases hπ.dvd_or_dvd (h_step_16899.trans h1) with h | h
    · exact absurd (isUnit_of_dvd_unit h h_step_3933) hπ.not_isUnit
    · exact hπ.dvd_of_dvd_pow h
  have h_step_28543 : π ∣ mvpolyPolyDef_37 f n := by
    refine hπ.dvd_of_dvd_pow (n := N) ?_
    rw [← hrN]
    exact dvd_pow h_step_51619 (by omega)
  have h_step_42874 := dvd_neg.mp (hπ.dvd_of_dvd_pow (h_step_16899.trans h2))
  exact of_mvpoly_poly_lem_61 hf hn hβ hπ h_step_28543 h_step_42874

end aux_sym_4781.AuxNs1710
