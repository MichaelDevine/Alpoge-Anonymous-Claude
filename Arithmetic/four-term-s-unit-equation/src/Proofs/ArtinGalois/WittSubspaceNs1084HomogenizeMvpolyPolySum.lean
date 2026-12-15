module
public import Proofs.WittSubspace.WittSubspaceNs1084MvpolyPoly1186

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs1084
open AbcStatement MvPolynomial

section Homogenize
variable {σ R : Type*} [CommRing R] (i : σ)

def mvpolyPolySumDef_48 (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ e ∈ Finset.range (p.totalDegree + 1), X i ^ (p.totalDegree - e) * homogeneousComponent e p

theorem matrix_linear_prop_of_mvpoly_poly_lem_218 (p : MvPolynomial σ R) :
    (mvpolyPolySumDef_48 i p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have matrix_linear_eq_zero_lem_1192 : e ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have h := (isHomogeneous_X_pow i (p.totalDegree - e)).mul (homogeneousComponent_isHomogeneous e p)
  rwa [Nat.sub_add_cancel matrix_linear_eq_zero_lem_1192] at h

theorem artin_galois_eq_of_mvpoly_poly_lem_86 {S : Type*} [CommRing S] [Algebra R S] (p : MvPolynomial σ R) (y : σ → S)
    (hy : y i = 1) : aeval y (mvpolyPolySumDef_48 i p) = aeval y p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp [mvpolyPolySumDef_48, map_sum, hy]

theorem mvpoly_poly_exists_lem_272 (p : MvPolynomial σ ℚ) :
    ∃ (N : ℕ) (p' : MvPolynomial σ ℤ), 0 < N ∧ map (algebraMap ℤ ℚ) p' = C (N : ℚ) * p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.den, C c.num, c.den_pos, ?_⟩
    rw [map_C, ← C_mul, mul_comm, Rat.mul_den_eq_num]
    simp
  | add p q hp hq =>
    obtain ⟨N, p', hN, hp'⟩ := hp
    obtain ⟨M, q', hM, hq'⟩ := hq
    refine ⟨N * M, C (M : ℤ) * p' + C (N : ℤ) * q', Nat.mul_pos hN hM, ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, hp', hq']
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring
  | mul_X p j hp =>
    obtain ⟨N, p', hN, hp'⟩ := hp
    exact ⟨N, p' * X j, hN, by rw [map_mul, hp', map_X, mul_assoc]⟩

end Homogenize

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_14 (P : Pair) {F : Type} [Field F] [CharZero F] {y : Fin (P.M + 1) → F}
    (hy0 : y 0 = 1) (hy : IsMvpolyPolyEqZeroPred18 P y) {p : MvPolynomial (Fin (P.M + 1)) ℚ} (hp : aeval P.x p = 0) :
    aeval y p = 0 := by
  rw [← artin_galois_eq_of_mvpoly_poly_lem_86 0 p y hy0]
  refine hy _ _ (matrix_linear_prop_of_mvpoly_poly_lem_218 0 p) ?_
  rw [artin_galois_eq_of_mvpoly_poly_lem_86 0 p P.x P.x_zero]
  exact hp

theorem mvpoly_poly_ne_zero_lem_280 (P : Pair) (a : P.K) : ∃ p q : MvPolynomial (Fin (P.M + 1)) ℚ,
    aeval P.x q ≠ 0 ∧ a * aeval P.x q = aeval P.x p := by
  have ha : a ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
    rw [P.adjoin_x]
    exact IntermediateField.mem_top
  rw [IntermediateField.mem_adjoin_range_iff] at ha
  obtain ⟨r, s, rfl⟩ := ha
  by_cases hs : aeval P.x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  · exact ⟨r, s, hs, div_mul_cancel₀ _ hs⟩

def mvpolyPolyDef_1440 (P : Pair) (q : MvPolynomial (Fin (P.M + 1)) ℚ) : Subalgebra ℚ P.K where
  carrier := {a | ∃ (n : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), a * aeval P.x q ^ n = aeval P.x p}
  mul_mem' := by
    rintro a b ⟨n, p, hp⟩ ⟨m, p', hp'⟩
    exact ⟨n + m, p * p', by rw [map_mul, ← hp, ← hp', pow_add]; ring⟩
  add_mem' := by
    rintro a b ⟨n, p, hp⟩ ⟨m, p', hp'⟩
    refine ⟨n + m, p * q ^ m + p' * q ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hp', pow_add]
    ring
  algebraMap_mem' c := ⟨0, C c, by rw [pow_zero, mul_one, aeval_C]⟩

variable (P : Pair) (q : MvPolynomial (Fin (P.M + 1)) ℚ) {F : Type} [Field F] [CharZero F]
  (y : Fin (P.M + 1) → F)

theorem mvpoly_poly_iff_lem_164 {a : P.K} : a ∈ mvpolyPolyDef_1440 P q ↔
    ∃ (n : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), a * aeval P.x q ^ n = aeval P.x p :=
  Iff.rfl

def mvpolyPolyDef_778 (a : mvpolyPolyDef_1440 P q) : F :=
  aeval y (Classical.choose (Classical.choose_spec ((mvpoly_poly_iff_lem_164 P q).mp a.2))) /
    aeval y q ^ Classical.choose ((mvpoly_poly_iff_lem_164 P q).mp a.2)

theorem artin_galois_eq_of_mvpoly_poly_lem_300 (hy0 : y 0 = 1) (hy : IsMvpolyPolyEqZeroPred18 P y) (hq : aeval y q ≠ 0) {a : P.K} {n m : ℕ}
    {p p' : MvPolynomial (Fin (P.M + 1)) ℚ} (h : a * aeval P.x q ^ n = aeval P.x p)
    (h' : a * aeval P.x q ^ m = aeval P.x p') :
    aeval y p / aeval y q ^ n = aeval y p' / aeval y q ^ m := by
  have hx : aeval P.x (p * q ^ m - p' * q ^ n) = 0 := by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← h, ← h']
    ring
  have hy' := artin_galois_eq_zero_of_mvpoly_poly_lem_14 P hy0 hy hx
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, sub_eq_zero] at hy'
  rw [div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq)]
  exact hy'

theorem artin_galois_eq_of_mvpoly_poly_lem_390 (hy0 : y 0 = 1) (hy : IsMvpolyPolyEqZeroPred18 P y) (hq : aeval y q ≠ 0) (a : mvpolyPolyDef_1440 P q) {n : ℕ}
    {p : MvPolynomial (Fin (P.M + 1)) ℚ} (h : (a : P.K) * aeval P.x q ^ n = aeval P.x p) :
    mvpolyPolyDef_778 P q y a = aeval y p / aeval y q ^ n :=
  artin_galois_eq_of_mvpoly_poly_lem_300 P q y hy0 hy hq
    (Classical.choose_spec (Classical.choose_spec ((mvpoly_poly_iff_lem_164 P q).mp a.2))) h

def abelianHeightsDef_36 (hy0 : y 0 = 1) (hy : IsMvpolyPolyEqZeroPred18 P y) (hq : aeval y q ≠ 0) : mvpolyPolyDef_1440 P q →+* F where
  toFun := mvpolyPolyDef_778 P q y
  map_one' := by
    rw [artin_galois_eq_of_mvpoly_poly_lem_390 P q y hy0 hy hq 1 (n := 0) (p := 1) (by simp)]
    simp
  map_zero' := by
    rw [artin_galois_eq_of_mvpoly_poly_lem_390 P q y hy0 hy hq 0 (n := 0) (p := 0) (by simp)]
    simp
  map_mul' a b := by
    obtain ⟨n, p, hp⟩ := (mvpoly_poly_iff_lem_164 P q).mp a.2
    obtain ⟨m, p', hp'⟩ := (mvpoly_poly_iff_lem_164 P q).mp b.2
    rw [artin_galois_eq_of_mvpoly_poly_lem_390 P q y hy0 hy hq a hp, artin_galois_eq_of_mvpoly_poly_lem_390 P q y hy0 hy hq b hp',
      artin_galois_eq_of_mvpoly_poly_lem_390 P q y hy0 hy hq (a * b) (n := n + m) (p := p * p')
        (by rw [Subalgebra.coe_mul, map_mul, ← hp, ← hp', pow_add]; ring),
      map_mul, pow_add, mul_div_mul_comm]
  map_add' a b := by
    obtain ⟨n, p, hp⟩ := (mvpoly_poly_iff_lem_164 P q).mp a.2
    obtain ⟨m, p', hp'⟩ := (mvpoly_poly_iff_lem_164 P q).mp b.2
    rw [artin_galois_eq_of_mvpoly_poly_lem_390 P q y hy0 hy hq a hp, artin_galois_eq_of_mvpoly_poly_lem_390 P q y hy0 hy hq b hp',
      artin_galois_eq_of_mvpoly_poly_lem_390 P q y hy0 hy hq (a + b) (n := n + m) (p := p * q ^ m + p' * q ^ n)
        (by rw [Subalgebra.coe_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hp', pow_add]; ring),
      div_add_div _ _ (pow_ne_zero _ hq) (pow_ne_zero _ hq), map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
    ring

theorem artin_galois_eq_lem_5744 : IsMvpolyPolyExistsPred268 := by
  classical
  intro P A hx hA
  obtain ⟨t, rfl⟩ := hA
  choose p' q' hq' hpq' using mvpoly_poly_ne_zero_lem_280 P
  have h_ideal_hyp_46 : aeval P.x (∏ a ∈ t, q' a) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => hq' a
  have hle : Algebra.adjoin ℚ (t : Set P.K) ≤ mvpolyPolyDef_1440 P (∏ a ∈ t, q' a) := by
    rw [Algebra.adjoin_le_iff]
    intro a ha
    refine (mvpoly_poly_iff_lem_164 P _).mpr ⟨1, p' a * ∏ b ∈ t.erase a, q' b, ?_⟩
    rw [pow_one, map_mul, map_prod, map_prod,
      ← Finset.mul_prod_erase t (fun b => aeval P.x (q' b)) (Finset.mem_coe.mp ha), ← mul_assoc, hpq' a]
  obtain ⟨N, Q, hN, hQ⟩ := mvpoly_poly_exists_lem_272 (∏ a ∈ t, q' a)
  have hG : ∀ {S : Type} [CommRing S] [Algebra ℚ S] (z : Fin (P.M + 1) → S), z 0 = 1 →
      aeval z (mvpolyPolySumDef_48 0 Q) = (N : S) * aeval z (∏ a ∈ t, q' a) := by
    intro S _ _ z hz
    rw [artin_galois_eq_of_mvpoly_poly_lem_86 0 Q z hz, ← aeval_map_algebraMap ℚ, hQ, map_mul, aeval_C, map_natCast]
  refine ⟨Q.totalDegree, mvpolyPolySumDef_48 0 Q, matrix_linear_prop_of_mvpoly_poly_lem_218 0 Q, ?_, ?_⟩
  · rw [hG P.x P.x_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') h_ideal_hyp_46
  · intro F _ _ y hy0 hy h_tendsto_hyp_40
    have h_step_hyp_36240 : aeval y (∏ a ∈ t, q' a) ≠ 0 := by
      rw [hG y hy0] at h_tendsto_hyp_40
      exact right_ne_zero_of_mul h_tendsto_hyp_40
    refine ⟨(abelianHeightsDef_36 P _ y hy0 hy h_step_hyp_36240).toRatAlgHom.comp (Subalgebra.inclusion hle), fun b => ?_⟩
    show mvpolyPolyDef_778 P _ y (Subalgebra.inclusion hle ⟨P.x b, hx b⟩) = y b
    rw [artin_galois_eq_of_mvpoly_poly_lem_390 P _ y hy0 hy h_step_hyp_36240 _ (n := 0) (p := X b) (by simp)]
    simp

end Arithmetic2.V.WittSubspaceNs1084
