module
public import Proofs.Weierstrass.WeierstrassMvpolyMatrix

public section

namespace AuxNs3019

open MvPolynomial

private noncomputable def mvpolyDef_192 (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (aux_sym_7298 A B i 0)

private noncomputable def mvpolyDef_25 (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (aux_sym_7298 A B i 1)

private noncomputable def mvpolyProdDef_4 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    MvPolynomial (Fin 2) ℚ :=
  ∏ i : Fin j, mvpolyDef_192 A B i ^ (a i : ℕ) * mvpolyDef_25 A B i ^ (3 - (a i : ℕ))

private lemma aux_eq_lem_16446 (A B : ℤ) : mvpolyDef_192 A B 0 = X 0 := by
  simp [mvpolyDef_192, aux_sym_7298]

private lemma aux_eq_lem_940 (A B : ℤ) : mvpolyDef_25 A B 0 = X 1 := by
  simp [mvpolyDef_25, aux_sym_7298]

private lemma mvpoly_lem_141 (A B : ℤ) (i : ℕ) :
    mvpolyDef_192 A B (i + 1) =
      ((1 : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvpolyDef_192 A B i ^ 4 * mvpolyDef_25 A B i ^ 0) +
      ((-2 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvpolyDef_192 A B i ^ 2 * mvpolyDef_25 A B i ^ 2) +
      ((-8 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvpolyDef_192 A B i ^ 1 * mvpolyDef_25 A B i ^ 3) +
      ((A ^ 2 : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvpolyDef_192 A B i ^ 0 * mvpolyDef_25 A B i ^ 4) := by
  simp only [mvpolyDef_192, mvpolyDef_25, aux_sym_7298, aux_sym_689]
  simp
  ring

private lemma mvpoly_lem_38 (A B : ℤ) (i : ℕ) :
    mvpolyDef_25 A B (i + 1) =
      ((4 : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvpolyDef_192 A B i ^ 3 * mvpolyDef_25 A B i ^ 1) +
      ((4 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvpolyDef_192 A B i ^ 1 * mvpolyDef_25 A B i ^ 3) +
      ((4 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvpolyDef_192 A B i ^ 0 * mvpolyDef_25 A B i ^ 4) := by
  simp only [mvpolyDef_192, mvpolyDef_25, aux_sym_7298, aux_sym_689]
  simp
  ring

private lemma mvpoly_lem_143 (n : ℤ) :
    (n : MvPolynomial (Fin 2) ℚ).IsHomogeneous 0 := by
  simpa using isHomogeneous_C (Fin 2) (n : ℚ)

private lemma mvpoly_lem_70 {u v : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hu : u.IsHomogeneous d)
    (aux_sym_6589 : v.IsHomogeneous d) (c : ℤ) {k l : ℕ} (aux_sym_8910 : k + l = 4) :
    ((c : MvPolynomial (Fin 2) ℚ) * (u ^ k * v ^ l)).IsHomogeneous (4 * d) := by
  have h := (mvpoly_lem_143 c).mul ((hu.pow k).mul (aux_sym_6589.pow l))
  convert h using 1
  rw [← aux_sym_8910]
  ring

private lemma aux_lem_12367 (A B : ℤ) (i : ℕ) :
    (mvpolyDef_192 A B i).IsHomogeneous (4 ^ i) ∧ (mvpolyDef_25 A B i).IsHomogeneous (4 ^ i) := by
  induction i with
  | zero =>
    rw [aux_eq_lem_16446, aux_eq_lem_940, pow_zero]
    exact ⟨isHomogeneous_X ℚ 0, isHomogeneous_X ℚ 1⟩
  | succ i ih =>
    obtain ⟨hu, aux_sym_6589⟩ := ih
    rw [mvpoly_lem_141, mvpoly_lem_38, pow_succ' (4 : ℕ) i]
    refine ⟨?_, ?_⟩
    · exact (((mvpoly_lem_70 hu aux_sym_6589 _ (k := 4) (l := 0) rfl).add
        (mvpoly_lem_70 hu aux_sym_6589 _ (k := 2) (l := 2) rfl)).add
        (mvpoly_lem_70 hu aux_sym_6589 _ (k := 1) (l := 3) rfl)).add
        (mvpoly_lem_70 hu aux_sym_6589 _ (k := 0) (l := 4) rfl)
    · exact ((mvpoly_lem_70 hu aux_sym_6589 _ (k := 3) (l := 1) rfl).add
        (mvpoly_lem_70 hu aux_sym_6589 _ (k := 1) (l := 3) rfl)).add
        (mvpoly_lem_70 hu aux_sym_6589 _ (k := 0) (l := 4) rfl)

private lemma of_mvpoly_lem_258 {x y : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime x y) (m : ℕ) :
    IsRelPrime (x ^ m) y := by
  induction m with
  | zero => simpa using isRelPrime_one_left
  | succ m ih => rw [pow_succ]; exact ih.mul_left h

private lemma of_mvpoly_lem_40 {x y : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime x y) (m n : ℕ) :
    IsRelPrime (x ^ m) (y ^ n) :=
  of_mvpoly_lem_258 (of_mvpoly_lem_258 h.symm n).symm m

private lemma mvpoly_lem_155 {A B : ℤ} (hΔ : aux_sym_2112 A B ≠ 0) :
    IsUnit ((4 * aux_sym_2112 A B : ℤ) : MvPolynomial (Fin 2) ℚ) := by
  rw [← map_intCast (C : ℚ →+* MvPolynomial (Fin 2) ℚ)]
  refine (isUnit_iff_ne_zero.mpr ?_).map C
  exact_mod_cast mul_ne_zero four_ne_zero hΔ

private lemma aux_lem_7298 {A B : ℤ} (hΔ : aux_sym_2112 A B ≠ 0) (i : ℕ) :
    IsRelPrime (mvpolyDef_192 A B i) (mvpolyDef_25 A B i) := by
  induction i with
  | zero =>
    rw [aux_eq_lem_16446, aux_eq_lem_940]
    exact (X_prime (i := (0 : Fin 2))).irreducible.isRelPrime_iff_not_dvd.mpr
      (by rw [X_dvd_X]; decide)
  | succ i ih =>
    intro d hU hV
    set u := mvpolyDef_192 A B i
    set v := mvpolyDef_25 A B i
    have h_step_6727 : ((4 * aux_sym_2112 A B : ℤ) : MvPolynomial (Fin 2) ℚ) * v ^ 7 =
        (12 * u ^ 2 * v + 16 * (A : MvPolynomial (Fin 2) ℚ) * v ^ 3) * mvpolyDef_192 A B (i + 1) -
        (3 * u ^ 3 - 5 * (A : MvPolynomial (Fin 2) ℚ) * u * v ^ 2 -
          27 * (B : MvPolynomial (Fin 2) ℚ) * v ^ 3) * mvpolyDef_25 A B (i + 1) := by
      rw [mvpoly_lem_141, mvpoly_lem_38, aux_sym_2112]
      push_cast
      ring
    have h_step_54992 : ((4 * aux_sym_2112 A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 7 =
        (4 * ((aux_sym_2112 A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 3 -
          4 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 2 * v +
          4 * (A : MvPolynomial (Fin 2) ℚ) * (3 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            22 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 +
          12 * (B : MvPolynomial (Fin 2) ℚ) * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * mvpolyDef_192 A B (i + 1) +
        ((A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 3 +
          (A : MvPolynomial (Fin 2) ℚ) * (5 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            32 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u ^ 2 * v +
          2 * (B : MvPolynomial (Fin 2) ℚ) * (13 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            96 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 -
          3 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * mvpolyDef_25 A B (i + 1) := by
      rw [mvpoly_lem_141, mvpoly_lem_38, aux_sym_2112]
      push_cast
      ring
    have h_step_37899 : d ∣ v ^ 7 := (mvpoly_lem_155 hΔ).dvd_mul_left.mp
      (h_step_6727 ▸ dvd_sub (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    have hdu : d ∣ u ^ 7 := (mvpoly_lem_155 hΔ).dvd_mul_left.mp
      (h_step_54992 ▸ dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    exact of_mvpoly_lem_40 ih 7 7 hdu h_step_37899

private lemma aux_ne_zero_lem_243 {A B : ℤ} (hΔ : aux_sym_2112 A B ≠ 0) (i : ℕ) :
    mvpolyDef_25 A B i ≠ 0 := by
  intro h0
  have hunit : IsUnit (mvpolyDef_192 A B i) :=
    aux_lem_7298 hΔ i dvd_rfl (h0 ▸ dvd_zero _)
  have hle := totalDegree_le_of_dvd_of_isDomain hunit.dvd one_ne_zero
  rw [totalDegree_one, (aux_lem_12367 A B i).1.totalDegree hunit.ne_zero] at hle
  have hpos : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
  omega

private lemma aux_eq_zero_lem_32 {u v a : MvPolynomial (Fin 2) ℚ} {d m k : ℕ} (huv : IsRelPrime u v)
    (aux_sym_6589 : v.IsHomogeneous d) (aux_sym_10642 : v ≠ 0) (ha : a.IsHomogeneous m) (hm : m < d)
    (hdvd : v ∣ a * u ^ k) : a = 0 := by
  have hrel : IsRelPrime v (u ^ k) := by simpa using of_mvpoly_lem_40 huv.symm 1 k
  have h1 : v ∣ a := hrel.dvd_of_dvd_mul_right hdvd
  by_contra ha0
  have hle := totalDegree_le_of_dvd_of_isDomain h1 ha0
  rw [aux_sym_6589.totalDegree aux_sym_10642, ha.totalDegree ha0] at hle
  omega

private lemma eq_zero_of_mvpoly_sum_lem_2 {u v : MvPolynomial (Fin 2) ℚ} {d m : ℕ}
    (huv : IsRelPrime u v) (aux_sym_6589 : v.IsHomogeneous d) (aux_sym_10642 : v ≠ 0) (hm : m < d)
    {a : Fin 4 → MvPolynomial (Fin 2) ℚ} (ha : ∀ e, (a e).IsHomogeneous m)
    (h : ∑ e : Fin 4, a e * (u ^ (e : ℕ) * v ^ (3 - (e : ℕ))) = 0) : ∀ e, a e = 0 := by
  have h' : a 0 * v ^ 3 + a 1 * (u * v ^ 2) + a 2 * (u ^ 2 * v) + a 3 * u ^ 3 = 0 := by
    simp [Fin.sum_univ_four] at h
    linear_combination h
  have h3 : a 3 = 0 := aux_eq_zero_lem_32 (k := 3) huv aux_sym_6589 aux_sym_10642 (ha 3) hm
    ⟨-(a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2), by linear_combination h'⟩
  have g2 : a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2 = 0 := by
    have : v * (a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2) = 0 := by
      linear_combination h' - u ^ 3 * h3
    exact (mul_eq_zero.mp this).resolve_left aux_sym_10642
  have h2 : a 2 = 0 := aux_eq_zero_lem_32 (k := 2) huv aux_sym_6589 aux_sym_10642 (ha 2) hm
    ⟨-(a 0 * v + a 1 * u), by linear_combination g2⟩
  have g1 : a 0 * v + a 1 * u = 0 := by
    have : v * (a 0 * v + a 1 * u) = 0 := by linear_combination g2 - u ^ 2 * h2
    exact (mul_eq_zero.mp this).resolve_left aux_sym_10642
  have h1 : a 1 = 0 := aux_eq_zero_lem_32 (k := 1) huv aux_sym_6589 aux_sym_10642 (ha 1) hm
    ⟨-a 0, by linear_combination g1⟩
  have h0 : a 0 = 0 := by
    have : v * a 0 = 0 := by linear_combination g1 - u * h1
    exact (mul_eq_zero.mp this).resolve_left aux_sym_10642
  intro e
  fin_cases e
  exacts [h0, h1, h2, h3]

private lemma aux_eq_lem_13927 (A B : ℤ) (j : ℕ) (a : Fin (j + 1) → Fin 4) :
    mvpolyProdDef_4 A B (j + 1) a = mvpolyProdDef_4 A B j (Fin.init a) *
      (mvpolyDef_192 A B j ^ (a (Fin.last j) : ℕ) * mvpolyDef_25 A B j ^ (3 - (a (Fin.last j) : ℕ))) := by
  rw [mvpolyProdDef_4, Fin.prod_univ_castSucc]
  simp [mvpolyProdDef_4, Fin.init]

private lemma aux_lem_33542 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (mvpolyProdDef_4 A B j a).IsHomogeneous (4 ^ j - 1) := by
  induction j with
  | zero => simpa [mvpolyProdDef_4] using isHomogeneous_one (σ := Fin 2) (R := ℚ)
  | succ j ih =>
    rw [aux_eq_lem_13927]
    obtain ⟨hu, aux_sym_6589⟩ := aux_lem_12367 A B j
    have h := (ih (Fin.init a)).mul ((hu.pow (a (Fin.last j) : ℕ)).mul
      (aux_sym_6589.pow (3 - (a (Fin.last j) : ℕ))))
    convert h using 1
    have he : (a (Fin.last j) : ℕ) < 4 := (a (Fin.last j)).isLt
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    rw [← mul_add, Nat.add_sub_cancel' (by omega), pow_succ]
    omega

private lemma lin_indep_lem_51 {A B : ℤ} (hΔ : aux_sym_2112 A B ≠ 0) (j : ℕ) :
    LinearIndependent ℚ (mvpolyProdDef_4 A B j) := by
  induction j with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    rw [Fintype.sum_unique, mvpolyProdDef_4, Fin.prod_univ_zero, smul_eq_zero] at hg
    convert hg.resolve_right one_ne_zero using 2
  | succ j ih =>
    rw [Fintype.linearIndependent_iff] at ih ⊢
    intro g hg
    have hsum : ∑ e : Fin 4, (∑ b : Fin j → Fin 4, g (Fin.snoc b e) • mvpolyProdDef_4 A B j b) *
        (mvpolyDef_192 A B j ^ (e : ℕ) * mvpolyDef_25 A B j ^ (3 - (e : ℕ))) = 0 := by
      rw [← hg, ← (Fin.snocEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Fin.snocEquiv, aux_eq_lem_13927, Fin.init_snoc, Fin.snoc_last]
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have aux_sym_6647 := eq_zero_of_mvpoly_sum_lem_2 (aux_lem_7298 hΔ j) (aux_lem_12367 A B j).2
      (aux_ne_zero_lem_243 hΔ j) (m := 4 ^ j - 1) (by omega)
      (fun e => IsHomogeneous.sum _ _ _ fun b _ => by
        rw [smul_eq_C_mul]
        exact (aux_lem_33542 A B j b).C_mul _) hsum
    intro a
    rw [← Fin.snoc_init_self a]
    exact ih (fun b => g (Fin.snoc b (a (Fin.last j)))) (aux_sym_6647 _) (Fin.init a)

private lemma aux_eq_lem_6645 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    map (Int.castRingHom ℚ) (mvpolyProdDef_2 A B j a) = mvpolyProdDef_4 A B j a := by
  simp [mvpolyProdDef_2, mvpolyProdDef_4, mvpolyDef_192, mvpolyDef_25, map_prod]

theorem aux_lem_25833 : mvpolyLinIndepDef := by
  intro A B hΔ j
  have h : (fun a : Fin j → Fin 4 => map (Int.castRingHom ℚ) (mvpolyProdDef_2 A B j a)) =
      mvpolyProdDef_4 A B j := funext (aux_eq_lem_6645 A B j)
  rw [h]
  exact lin_indep_lem_51 hΔ j

end AuxNs3019
