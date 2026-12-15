module
public import Proofs.WittSubspace.CorollariesAbelianHeights798

public section

namespace Corollaries

open MvPolynomial

private noncomputable def mvpolyPolyDef_824 (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (mvpolyPolyMvpolyDef_292 A B i 0)

private noncomputable def mvpolyPolyDef_132 (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (mvpolyPolyMvpolyDef_292 A B i 1)

private noncomputable def mvpolyPolyDef_114 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    MvPolynomial (Fin 2) ℚ :=
  ∏ i : Fin j, mvpolyPolyDef_824 A B i ^ (a i : ℕ) * mvpolyPolyDef_132 A B i ^ (3 - (a i : ℕ))

private lemma matrix_linear_eq_lem_13946 (A B : ℤ) : mvpolyPolyDef_824 A B 0 = X 0 := by
  simp [mvpolyPolyDef_824, mvpolyPolyMvpolyDef_292]

private lemma mvpoly_poly_eq_lem_142 (A B : ℤ) : mvpolyPolyDef_132 A B 0 = X 1 := by
  simp [mvpolyPolyDef_132, mvpolyPolyMvpolyDef_292]

private lemma mvpoly_poly_eq_lem_1224 (A B : ℤ) (i : ℕ) :
    mvpolyPolyDef_824 A B (i + 1) =
      ((1 : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvpolyPolyDef_824 A B i ^ 4 * mvpolyPolyDef_132 A B i ^ 0) +
      ((-2 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvpolyPolyDef_824 A B i ^ 2 * mvpolyPolyDef_132 A B i ^ 2) +
      ((-8 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvpolyPolyDef_824 A B i ^ 1 * mvpolyPolyDef_132 A B i ^ 3) +
      ((A ^ 2 : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvpolyPolyDef_824 A B i ^ 0 * mvpolyPolyDef_132 A B i ^ 4) := by
  simp only [mvpolyPolyDef_824, mvpolyPolyDef_132, mvpolyPolyMvpolyDef_292, wittSubspaceDef_58]
  simp
  ring

private lemma mvpoly_poly_eq_lem_296 (A B : ℤ) (i : ℕ) :
    mvpolyPolyDef_132 A B (i + 1) =
      ((4 : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvpolyPolyDef_824 A B i ^ 3 * mvpolyPolyDef_132 A B i ^ 1) +
      ((4 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvpolyPolyDef_824 A B i ^ 1 * mvpolyPolyDef_132 A B i ^ 3) +
      ((4 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvpolyPolyDef_824 A B i ^ 0 * mvpolyPolyDef_132 A B i ^ 4) := by
  simp only [mvpolyPolyDef_824, mvpolyPolyDef_132, mvpolyPolyMvpolyDef_292, wittSubspaceDef_58]
  simp
  ring

private lemma mvpoly_poly_eq_lem_1246 (n : ℤ) :
    (n : MvPolynomial (Fin 2) ℚ).IsHomogeneous 0 := by
  simpa using isHomogeneous_C (Fin 2) (n : ℚ)

private lemma mvpoly_poly_prop_lem_98 {u v : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hu : u.IsHomogeneous d)
    (core_arithmetic_eq_lem_15176 : v.IsHomogeneous d) (c : ℤ) {k l : ℕ} (artin_galois_exists_lem_838 : k + l = 4) :
    ((c : MvPolynomial (Fin 2) ℚ) * (u ^ k * v ^ l)).IsHomogeneous (4 * d) := by
  have h := (mvpoly_poly_eq_lem_1246 c).mul ((hu.pow k).mul (core_arithmetic_eq_lem_15176.pow l))
  convert h using 1
  rw [← artin_galois_exists_lem_838]
  ring

private lemma matrix_linear_prop_lem_886 (A B : ℤ) (i : ℕ) :
    (mvpolyPolyDef_824 A B i).IsHomogeneous (4 ^ i) ∧ (mvpolyPolyDef_132 A B i).IsHomogeneous (4 ^ i) := by
  induction i with
  | zero =>
    rw [matrix_linear_eq_lem_13946, mvpoly_poly_eq_lem_142, pow_zero]
    exact ⟨isHomogeneous_X ℚ 0, isHomogeneous_X ℚ 1⟩
  | succ i ih =>
    obtain ⟨hu, core_arithmetic_eq_lem_15176⟩ := ih
    rw [mvpoly_poly_eq_lem_1224, mvpoly_poly_eq_lem_296, pow_succ' (4 : ℕ) i]
    refine ⟨?_, ?_⟩
    · exact (((mvpoly_poly_prop_lem_98 hu core_arithmetic_eq_lem_15176 _ (k := 4) (l := 0) rfl).add
        (mvpoly_poly_prop_lem_98 hu core_arithmetic_eq_lem_15176 _ (k := 2) (l := 2) rfl)).add
        (mvpoly_poly_prop_lem_98 hu core_arithmetic_eq_lem_15176 _ (k := 1) (l := 3) rfl)).add
        (mvpoly_poly_prop_lem_98 hu core_arithmetic_eq_lem_15176 _ (k := 0) (l := 4) rfl)
    · exact ((mvpoly_poly_prop_lem_98 hu core_arithmetic_eq_lem_15176 _ (k := 3) (l := 1) rfl).add
        (mvpoly_poly_prop_lem_98 hu core_arithmetic_eq_lem_15176 _ (k := 1) (l := 3) rfl)).add
        (mvpoly_poly_prop_lem_98 hu core_arithmetic_eq_lem_15176 _ (k := 0) (l := 4) rfl)

private lemma prime_prop_of_mvpoly_poly_lem_14 {x y : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime x y) (m : ℕ) :
    IsRelPrime (x ^ m) y := by
  induction m with
  | zero => simpa using isRelPrime_one_left
  | succ m ih => rw [pow_succ]; exact ih.mul_left h

private lemma prime_prop_of_mvpoly_poly_lem_2 {x y : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime x y) (m n : ℕ) :
    IsRelPrime (x ^ m) (y ^ n) :=
  prime_prop_of_mvpoly_poly_lem_14 (prime_prop_of_mvpoly_poly_lem_14 h.symm n).symm m

private lemma mvpoly_poly_prop_lem_200 {A B : ℤ} (hΔ : wittSubspaceDef_222 A B ≠ 0) :
    IsUnit ((4 * wittSubspaceDef_222 A B : ℤ) : MvPolynomial (Fin 2) ℚ) := by
  rw [← map_intCast (C : ℚ →+* MvPolynomial (Fin 2) ℚ)]
  refine (isUnit_iff_ne_zero.mpr ?_).map C
  exact_mod_cast mul_ne_zero four_ne_zero hΔ

private lemma prime_prop_lem_10 {A B : ℤ} (hΔ : wittSubspaceDef_222 A B ≠ 0) (i : ℕ) :
    IsRelPrime (mvpolyPolyDef_824 A B i) (mvpolyPolyDef_132 A B i) := by
  induction i with
  | zero =>
    rw [matrix_linear_eq_lem_13946, mvpoly_poly_eq_lem_142]
    exact (X_prime (i := (0 : Fin 2))).irreducible.isRelPrime_iff_not_dvd.mpr
      (by rw [X_dvd_X]; decide)
  | succ i ih =>
    intro d hU hV
    set u := mvpolyPolyDef_824 A B i
    set v := mvpolyPolyDef_132 A B i
    have h_mvpoly_poly_eq_hyp_6 : ((4 * wittSubspaceDef_222 A B : ℤ) : MvPolynomial (Fin 2) ℚ) * v ^ 7 =
        (12 * u ^ 2 * v + 16 * (A : MvPolynomial (Fin 2) ℚ) * v ^ 3) * mvpolyPolyDef_824 A B (i + 1) -
        (3 * u ^ 3 - 5 * (A : MvPolynomial (Fin 2) ℚ) * u * v ^ 2 -
          27 * (B : MvPolynomial (Fin 2) ℚ) * v ^ 3) * mvpolyPolyDef_132 A B (i + 1) := by
      rw [mvpoly_poly_eq_lem_1224, mvpoly_poly_eq_lem_296, wittSubspaceDef_222]
      push_cast
      ring
    have h_mvpoly_poly_eq_hyp_52 : ((4 * wittSubspaceDef_222 A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 7 =
        (4 * ((wittSubspaceDef_222 A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 3 -
          4 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 2 * v +
          4 * (A : MvPolynomial (Fin 2) ℚ) * (3 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            22 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 +
          12 * (B : MvPolynomial (Fin 2) ℚ) * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * mvpolyPolyDef_824 A B (i + 1) +
        ((A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 3 +
          (A : MvPolynomial (Fin 2) ℚ) * (5 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            32 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u ^ 2 * v +
          2 * (B : MvPolynomial (Fin 2) ℚ) * (13 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            96 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 -
          3 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * mvpolyPolyDef_132 A B (i + 1) := by
      rw [mvpoly_poly_eq_lem_1224, mvpoly_poly_eq_lem_296, wittSubspaceDef_222]
      push_cast
      ring
    have h_step_hyp_42908 : d ∣ v ^ 7 := (mvpoly_poly_prop_lem_200 hΔ).dvd_mul_left.mp
      (h_mvpoly_poly_eq_hyp_6 ▸ dvd_sub (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    have hdu : d ∣ u ^ 7 := (mvpoly_poly_prop_lem_200 hΔ).dvd_mul_left.mp
      (h_mvpoly_poly_eq_hyp_52 ▸ dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    exact prime_prop_of_mvpoly_poly_lem_2 ih 7 7 hdu h_step_hyp_42908

private lemma matrix_linear_ne_zero_lem_196 {A B : ℤ} (hΔ : wittSubspaceDef_222 A B ≠ 0) (i : ℕ) :
    mvpolyPolyDef_132 A B i ≠ 0 := by
  intro h0
  have hunit : IsUnit (mvpolyPolyDef_824 A B i) :=
    prime_prop_lem_10 hΔ i dvd_rfl (h0 ▸ dvd_zero _)
  have hle := totalDegree_le_of_dvd_of_isDomain hunit.dvd one_ne_zero
  rw [totalDegree_one, (matrix_linear_prop_lem_886 A B i).1.totalDegree hunit.ne_zero] at hle
  have hpos : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
  omega

private lemma core_arithmetic_eq_zero_of_sum_lem {u v a : MvPolynomial (Fin 2) ℚ} {d m k : ℕ} (huv : IsRelPrime u v)
    (core_arithmetic_eq_lem_15176 : v.IsHomogeneous d) (abs_sum_le_lem_246 : v ≠ 0) (ha : a.IsHomogeneous m) (hm : m < d)
    (hdvd : v ∣ a * u ^ k) : a = 0 := by
  have hrel : IsRelPrime v (u ^ k) := by simpa using prime_prop_of_mvpoly_poly_lem_2 huv.symm 1 k
  have h1 : v ∣ a := hrel.dvd_of_dvd_mul_right hdvd
  by_contra ha0
  have hle := totalDegree_le_of_dvd_of_isDomain h1 ha0
  rw [core_arithmetic_eq_lem_15176.totalDegree abs_sum_le_lem_246, ha.totalDegree ha0] at hle
  omega

private lemma matrix_linear_eq_zero_of_mvpoly_poly_lem_76 {u v : MvPolynomial (Fin 2) ℚ} {d m : ℕ}
    (huv : IsRelPrime u v) (core_arithmetic_eq_lem_15176 : v.IsHomogeneous d) (abs_sum_le_lem_246 : v ≠ 0) (hm : m < d)
    {a : Fin 4 → MvPolynomial (Fin 2) ℚ} (ha : ∀ e, (a e).IsHomogeneous m)
    (h : ∑ e : Fin 4, a e * (u ^ (e : ℕ) * v ^ (3 - (e : ℕ))) = 0) : ∀ e, a e = 0 := by
  have h' : a 0 * v ^ 3 + a 1 * (u * v ^ 2) + a 2 * (u ^ 2 * v) + a 3 * u ^ 3 = 0 := by
    simp [Fin.sum_univ_four] at h
    linear_combination h
  have h3 : a 3 = 0 := core_arithmetic_eq_zero_of_sum_lem (k := 3) huv core_arithmetic_eq_lem_15176 abs_sum_le_lem_246 (ha 3) hm
    ⟨-(a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2), by linear_combination h'⟩
  have g2 : a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2 = 0 := by
    have : v * (a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2) = 0 := by
      linear_combination h' - u ^ 3 * h3
    exact (mul_eq_zero.mp this).resolve_left abs_sum_le_lem_246
  have h2 : a 2 = 0 := core_arithmetic_eq_zero_of_sum_lem (k := 2) huv core_arithmetic_eq_lem_15176 abs_sum_le_lem_246 (ha 2) hm
    ⟨-(a 0 * v + a 1 * u), by linear_combination g2⟩
  have g1 : a 0 * v + a 1 * u = 0 := by
    have : v * (a 0 * v + a 1 * u) = 0 := by linear_combination g2 - u ^ 2 * h2
    exact (mul_eq_zero.mp this).resolve_left abs_sum_le_lem_246
  have h1 : a 1 = 0 := core_arithmetic_eq_zero_of_sum_lem (k := 1) huv core_arithmetic_eq_lem_15176 abs_sum_le_lem_246 (ha 1) hm
    ⟨-a 0, by linear_combination g1⟩
  have h0 : a 0 = 0 := by
    have : v * a 0 = 0 := by linear_combination g1 - u * h1
    exact (mul_eq_zero.mp this).resolve_left abs_sum_le_lem_246
  intro e
  fin_cases e
  exacts [h0, h1, h2, h3]

private lemma matrix_linear_eq_lem_11772 (A B : ℤ) (j : ℕ) (a : Fin (j + 1) → Fin 4) :
    mvpolyPolyDef_114 A B (j + 1) a = mvpolyPolyDef_114 A B j (Fin.init a) *
      (mvpolyPolyDef_824 A B j ^ (a (Fin.last j) : ℕ) * mvpolyPolyDef_132 A B j ^ (3 - (a (Fin.last j) : ℕ))) := by
  rw [mvpolyPolyDef_114, Fin.prod_univ_castSucc]
  simp [mvpolyPolyDef_114, Fin.init]

private lemma matrix_linear_prop_lem_2600 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (mvpolyPolyDef_114 A B j a).IsHomogeneous (4 ^ j - 1) := by
  induction j with
  | zero => simpa [mvpolyPolyDef_114] using isHomogeneous_one (σ := Fin 2) (R := ℚ)
  | succ j ih =>
    rw [matrix_linear_eq_lem_11772]
    obtain ⟨hu, core_arithmetic_eq_lem_15176⟩ := matrix_linear_prop_lem_886 A B j
    have h := (ih (Fin.init a)).mul ((hu.pow (a (Fin.last j) : ℕ)).mul
      (core_arithmetic_eq_lem_15176.pow (3 - (a (Fin.last j) : ℕ))))
    convert h using 1
    have he : (a (Fin.last j) : ℕ) < 4 := (a (Fin.last j)).isLt
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    rw [← mul_add, Nat.add_sub_cancel' (by omega), pow_succ]
    omega

private lemma lin_indep_prop_lem_74 {A B : ℤ} (hΔ : wittSubspaceDef_222 A B ≠ 0) (j : ℕ) :
    LinearIndependent ℚ (mvpolyPolyDef_114 A B j) := by
  induction j with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    rw [Fintype.sum_unique, mvpolyPolyDef_114, Fin.prod_univ_zero, smul_eq_zero] at hg
    convert hg.resolve_right one_ne_zero using 2
  | succ j ih =>
    rw [Fintype.linearIndependent_iff] at ih ⊢
    intro g hg
    have hsum : ∑ e : Fin 4, (∑ b : Fin j → Fin 4, g (Fin.snoc b e) • mvpolyPolyDef_114 A B j b) *
        (mvpolyPolyDef_824 A B j ^ (e : ℕ) * mvpolyPolyDef_132 A B j ^ (3 - (e : ℕ))) = 0 := by
      rw [← hg, ← (Fin.snocEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Fin.snocEquiv, matrix_linear_eq_lem_11772, Fin.init_snoc, Fin.snoc_last]
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have witt_subspace_eq_zero_lem_174 := matrix_linear_eq_zero_of_mvpoly_poly_lem_76 (prime_prop_lem_10 hΔ j) (matrix_linear_prop_lem_886 A B j).2
      (matrix_linear_ne_zero_lem_196 hΔ j) (m := 4 ^ j - 1) (by omega)
      (fun e => IsHomogeneous.sum _ _ _ fun b _ => by
        rw [smul_eq_C_mul]
        exact (matrix_linear_prop_lem_2600 A B j b).C_mul _) hsum
    intro a
    rw [← Fin.snoc_init_self a]
    exact ih (fun b => g (Fin.snoc b (a (Fin.last j)))) (witt_subspace_eq_zero_lem_174 _) (Fin.init a)

private lemma matrix_linear_eq_lem_5618 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    map (Int.castRingHom ℚ) (mvpolyPolyProdDef_4 A B j a) = mvpolyPolyDef_114 A B j a := by
  simp [mvpolyPolyProdDef_4, mvpolyPolyDef_114, mvpolyPolyDef_824, mvpolyPolyDef_132, map_prod]

theorem matrix_linear_eq_lem_10924 : IsMvpolyPolyLinIndepNeZeroPred := by
  intro A B hΔ j
  have h : (fun a : Fin j → Fin 4 => map (Int.castRingHom ℚ) (mvpolyPolyProdDef_4 A B j a)) =
      mvpolyPolyDef_114 A B j := funext (matrix_linear_eq_lem_5618 A B j)
  rw [h]
  exact lin_indep_prop_lem_74 hΔ j

end Corollaries
