import Proofs.AbelianHeights.AbelianHeightsNs338MvpolyPolyEq

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
namespace CombinatoricsGraphOrderNs
open Polynomial

section MatrixLinearNs824
variable {A : Type*} [CommRing A]

theorem coeff_eq_lem_104 (p : A[X]) (a : A) (k : ℕ) : (p.comp (C a * X)).coeff k =
    p.coeff k * a ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n u =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]

def mvpolyPolyDegDef (p : A[X]) (m c c' : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (m + 1),
    monomial k (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))

theorem coeff_le_lem_4 (p : A[X]) (m c c' k : ℕ) : (mvpolyPolyDegDef p m c c').coeff k =
    if k ≤ m then (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))
        else 0 := by
  simp only [mvpolyPolyDegDef, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) k]
  simp [Finset.mem_range]

theorem coeff_nat_deg_le_lem_12 (p : A[X]) (m c c' : ℕ) : (mvpolyPolyDegDef p m c c').natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by rw [coeff_le_lem_4, ite_eq_right (by omega)]

theorem coeff_nat_deg_le_lem_82 (p : A[X]) (m c c' : ℕ) : (mvpolyPolyDegDef p m c c').Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (coeff_nat_deg_le_lem_12 p m c c') (by simp [coeff_le_lem_4])

theorem combinatorics_graph_eq_of_coeff_nat_deg_lem (p : A[X]) {m c c' : ℕ} (hm : 1 ≤ m) (hc : p.coeff m = c)
    (hp : p.natDegree ≤ m) :
    (mvpolyPolyDegDef p m c c').comp (C ((c * c' : ℕ) : A) * X) =
        C ((c ^ (m - 1) * c' ^ m : ℕ) : A) * p := by
  ext k
  rw [coeff_eq_lem_104, coeff_le_lem_4, coeff_C_mul]
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = k + 1 + j := ⟨m - k - 1, by omega⟩
    rw [ite_eq_left h.le, ite_eq_right h.ne, show k + 1 + j - 1 - k =
        j by omega, show k + 1 + j - k = j + 1 by omega,
      show k + 1 + j - 1 = k + j by omega]
    push_cast; ring
  · simp only [le_refl, ite_true, hc]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; push_cast; ring
  · rw [ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)]; simp

end MatrixLinearNs824

section Order
variable {K : Type*} [Field K]

def IsCombinatoricsGraphNeZeroPred2 (g : K[X]) (z : K) : ℕ := (taylor z g).natTrailingDegree

theorem combinatorics_graph_eq_zero_lem_86 {g : K[X]} {z : K} (hg : g ≠ 0) (hz : g.eval z = 0) : 1 ≤
    IsCombinatoricsGraphNeZeroPred2 g z := by
  by_contra h
  have h0 : IsCombinatoricsGraphNeZeroPred2 g z = 0 := by omega
  have : (taylor z g).trailingCoeff = 0 := by
    rw [trailingCoeff, ← IsCombinatoricsGraphNeZeroPred2, h0, taylor_coeff_zero, hz]
  exact hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 this))

theorem nat_deg_ne_zero_lem (g : K[X]) (z : K) : IsCombinatoricsGraphNeZeroPred2 g z ≤ g.natDegree :=
  (natTrailingDegree_le_natDegree _).trans (natDegree_taylor g z).le

theorem combinatorics_graph_eq_zero_lem_188 (g : K[X]) (z : K) (hg : g ≠ 0) (hz : g.eval z = 0) :
    (hasseDeriv (IsCombinatoricsGraphNeZeroPred2 g z - 1) g).eval z = 0 := by
  rw [← taylor_coeff]
  exact coeff_eq_zero_of_lt_natTrailingDegree
      (by have := combinatorics_graph_eq_zero_lem_86 hg hz; unfold IsCombinatoricsGraphNeZeroPred2 at this ⊢; omega)

theorem deriv_ne_zero_lem_62 [CharZero K] (g : K[X]) (z : K) (hg : g ≠ 0)
    (hz : g.eval z = 0) :
    (derivative (hasseDeriv (IsCombinatoricsGraphNeZeroPred2 g z - 1) g)).eval z ≠ 0 := by
  have h1 := combinatorics_graph_eq_zero_lem_86 hg hz
  have hcomp := congrArg (fun L => L g) (hasseDeriv_comp (R := K) 1 (IsCombinatoricsGraphNeZeroPred2 g z - 1))
  simp only [LinearMap.comp_apply, hasseDeriv_one, LinearMap.smul_apply] at hcomp
  rw [hcomp, show 1 + (IsCombinatoricsGraphNeZeroPred2 g z - 1) = IsCombinatoricsGraphNeZeroPred2 g z by omega, Nat.choose_one_right, eval_smul,
    ← taylor_coeff, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ?_
  have : (taylor z g).trailingCoeff ≠ 0 :=
      fun h => hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 h))
  exact this

end Order

section ConvexMeasureNs2232
variable {σ : Type}

theorem mvpoly_poly_supp_le_lem_72 (n : ℤ) (P : MvPolynomial σ ℤ) : ExplicitBounds.mvpolyPolySuppDef_48 (MvPolynomial.C n * P) ≤
    n.natAbs * ExplicitBounds.mvpolyPolySuppDef_48 P := by
  unfold ExplicitBounds.mvpolyPolySuppDef_48
  rw [Finset.mul_sum]
  calc ∑ u ∈ (MvPolynomial.C n * P).support, ((MvPolynomial.C n * P).coeff u).natAbs
      ≤ ∑ u ∈ P.support, ((MvPolynomial.C n * P).coeff u).natAbs := by
        refine Finset.sum_le_sum_of_subset fun u hu => ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hu
        exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hu)
    _ = _ := Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]

theorem mvpoly_poly_prop_lem_318 {X b B : ℕ} (n : ℤ) (P : MvPolynomial σ ℤ) (hP : WittSubspaceNs940.ConvexMeasurePermNs X b P) (hb : b
    ≤ B)
    (hn : n.natAbs * X ^ b ≤ X ^ B) : WittSubspaceNs940.ConvexMeasurePermNs X B (MvPolynomial.C n * P) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hP.1.trans hb),
    (mvpoly_poly_supp_le_lem_72 n P).trans ((Nat.mul_le_mul_left _ hP.2).trans hn)⟩

theorem mvpoly_poly_eq_lem_1614 {X B : ℕ} (hX : 1 ≤ X) : WittSubspaceNs940.ConvexMeasurePermNs X B (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [WittSubspaceNs940.mvpolyPolySuppDef_48] using Nat.one_le_pow _ _ hX⟩

theorem matrix_eq_lem_14 {X B : ℕ} : WittSubspaceNs940.ConvexMeasurePermNs X B (0 : MvPolynomial σ ℤ) :=
    ⟨by simp, by simp [WittSubspaceNs940.mvpolyPolySuppDef_48]⟩

end ConvexMeasureNs2232

section State
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a)

def mvpolyPolyDef_836 (i : Fin r) : ℚ[X] := (S.eqn i).map (MvPolynomial.aeval S.combinatorics_graph_eq_of_finrank_lem).toRingHom

def order (i : Fin r) : ℕ := IsCombinatoricsGraphNeZeroPred2 (mvpolyPolyDef_836 S i) (mvpolyPolyDef_66 S i)

def mvpolyPolyDef_730 (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  hasseDeriv (order S i - 1) (S.eqn i)

def natDegDef_20 (i : Fin r) : ℕ := (S.eqn i).natDegree - (order S i - 1)

def natDegDef (i : Fin r) : ℕ := (S.eqn i).natDegree.choose (order S i - 1)

def prodDef_46 (i : Fin r) : ℕ := ∏ j ∈ Finset.univ.erase i, natDegDef S j

def mvpolyPolyProdDef_54 : ℕ := ∏ j, natDegDef S j

def mvpolyPolyDef_1268 (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  mvpolyPolyDegDef (mvpolyPolyDef_730 S i) (natDegDef_20 S i) (natDegDef S i) (prodDef_46 S i)

variable (i : Fin r)

theorem combinatorics_graph_ne_zero_lem_74 : mvpolyPolyDef_836 S i ≠ 0 :=
  ((S.prop_fld_488 i).1.map _).ne_zero

theorem combinatorics_graph_eq_zero_lem_176 : (mvpolyPolyDef_836 S i).eval (mvpolyPolyDef_66 S i) = 0 := by
  rw [mvpolyPolyDef_836, eval_map]; exact (S.prop_fld_488 i).2.2

theorem witt_subspace_le_of_fin_place_lem_34 : 1 ≤ order S i := combinatorics_graph_eq_zero_lem_86 (combinatorics_graph_ne_zero_lem_74 S i)
    (combinatorics_graph_eq_zero_lem_176 S i)

theorem nat_deg_le_lem_78 : order S i ≤ (S.eqn i).natDegree :=
  (nat_deg_ne_zero_lem _ _).trans ((S.prop_fld_488 i).1.natDegree_map _).le

theorem combinatorics_graph_le_lem_892 : 1 ≤ natDegDef_20 S i := by
  have := witt_subspace_le_of_fin_place_lem_34 S i; have := nat_deg_le_lem_78 S i; unfold natDegDef_20; omega

theorem mvpoly_poly_coeff_eq_lem_46 (k : ℕ) : (mvpolyPolyDef_730 S i).coeff k =
    ((k + (order S i - 1)).choose (order S i - 1) : MvPolynomial (Fin s) ℤ) * (S.eqn i).coeff
        (k + (order S i - 1)) :=
  hasseDeriv_coeff _ _ k

theorem mvpoly_poly_coeff_eq_lem_38 :
    (mvpolyPolyDef_730 S i).coeff (natDegDef_20 S i) = (natDegDef S i : MvPolynomial (Fin s) ℤ) := by
  have := witt_subspace_le_of_fin_place_lem_34 S i; have := nat_deg_le_lem_78 S i
  rw [mvpoly_poly_coeff_eq_lem_46, natDegDef_20, show (S.eqn i).natDegree - (order S i - 1) +
    (order S i - 1) = (S.eqn i).natDegree by
      omega, (S.prop_fld_488 i).1.coeff_natDegree, mul_one, natDegDef]

theorem coeff_nat_deg_le_lem_2 : (mvpolyPolyDef_730 S i).natDegree ≤ natDegDef_20 S i :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    have := witt_subspace_le_of_fin_place_lem_34 S i
    rw [mvpoly_poly_coeff_eq_lem_46, coeff_eq_zero_of_natDegree_lt (by unfold natDegDef_20 at hk; omega),
        mul_zero]

theorem mvpoly_poly_eq_zero_lem_162 :
    (mvpolyPolyDef_730 S i).eval₂ (MvPolynomial.aeval S.combinatorics_graph_eq_of_finrank_lem).toRingHom (mvpolyPolyDef_66 S i) = 0 := by
  rw [← eval_map, mvpolyPolyDef_730, ← hasseDeriv_map]
  exact combinatorics_graph_eq_zero_lem_188 _ _ (combinatorics_graph_ne_zero_lem_74 S i) (combinatorics_graph_eq_zero_lem_176 S i)

theorem mvpoly_poly_deriv_ne_zero_lem_18 :
    (derivative (mvpolyPolyDef_730 S i)).eval₂ (MvPolynomial.aeval S.combinatorics_graph_eq_of_finrank_lem).toRingHom
        (mvpolyPolyDef_66 S i) ≠ 0 := by
  rw [← eval_map, ← derivative_map, mvpolyPolyDef_730, ← hasseDeriv_map]
  exact deriv_ne_zero_lem_62 _ _ (combinatorics_graph_ne_zero_lem_74 S i) (combinatorics_graph_eq_zero_lem_176 S i)

theorem combinatorics_graph_lt_lem_206 : 0 < natDegDef S i := Nat.choose_pos (by have := nat_deg_le_lem_78 S i; omega)

theorem combinatorics_graph_lt_lem_274 : mvpolyPolyProdDef_54 S = natDegDef S i * prodDef_46 S i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem combinatorics_graph_lt_lem_760 : 0 < prodDef_46 S i := Finset.prod_pos fun j _ => combinatorics_graph_lt_lem_206 S j

end State

section Root
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a) (i : Fin r)

theorem mvpoly_poly_deriv_ne_zero_lem_34 : 0 < mvpolyPolyProdDef_54 S := Finset.prod_pos fun j _ => combinatorics_graph_lt_lem_206 S j

theorem mvpoly_poly_deriv_ne_zero_lem_8 :
    (mvpolyPolyDef_1268 S i).eval₂ (MvPolynomial.aeval S.combinatorics_graph_eq_of_finrank_lem).toRingHom
        ((mvpolyPolyProdDef_54 S : ℚ) * mvpolyPolyDef_66 S i) = 0 ∧
    (derivative (mvpolyPolyDef_1268 S i)).eval₂ (MvPolynomial.aeval S.combinatorics_graph_eq_of_finrank_lem).toRingHom
      ((mvpolyPolyProdDef_54 S : ℚ) * mvpolyPolyDef_66 S i) ≠ 0 := by
  have hc := combinatorics_graph_eq_of_coeff_nat_deg_lem (mvpolyPolyDef_730 S i) (c' := prodDef_46 S i) (combinatorics_graph_le_lem_892 S i)
    (mvpoly_poly_coeff_eq_lem_38 S i) (coeff_nat_deg_le_lem_2 S i)
  have hK : ((natDegDef S i * prodDef_46 S i : ℕ) : ℚ) = mvpolyPolyProdDef_54 S := by
    rw [combinatorics_graph_lt_lem_274 S i]
  have hN : ((natDegDef S i ^ (natDegDef_20 S i - 1) * prodDef_46 S i ^ natDegDef_20 S i : ℕ) :
      ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (combinatorics_graph_lt_lem_206 S i).ne')
        (pow_ne_zero _ (combinatorics_graph_lt_lem_760 S i).ne'))
  unfold mvpolyPolyDef_1268
  constructor
  · have h := congrArg (eval₂ (MvPolynomial.aeval S.combinatorics_graph_eq_of_finrank_lem).toRingHom (mvpolyPolyDef_66 S i)) hc
    simp only [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, mvpoly_poly_eq_zero_lem_162, mul_zero] at h
    exact h
  · intro h0
    have h := congrArg (fun p => eval₂ (MvPolynomial.aeval S.combinatorics_graph_eq_of_finrank_lem).toRingHom (mvpolyPolyDef_66 S i)
        (derivative p)) hc
    simp only [derivative_comp, derivative_C_mul] at h
    simp only [eval₂_mul, eval₂_comp, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, h0, mul_zero] at h
    exact mul_ne_zero hN (mvpoly_poly_deriv_ne_zero_lem_18 S i) h.symm

end Root

section Bounds
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a) (i : Fin r)

theorem combinatorics_graph_le_lem_2092 {X b : ℕ} (hX : 1 ≤ X) :
    X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b ≤ X ^ ((b + 2) ^ 3) := by
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hX (by nlinarith)

theorem prod_le_lem_152 (hX : 2 ≤ X) : natDegDef S i ≤ X ^ b :=
  (Nat.choose_le_two_pow _ _).trans
    ((Nat.pow_le_pow_right two_pos (S.prop_fld_488 i).2.1.1).trans (Nat.pow_le_pow_left hX b))

theorem card_coeff_prod_le_lem_6 (hX : 2 ≤ X) (hr : r ≤ b) (t : Finset (Fin r)) : ∏ j ∈ t, natDegDef S j ≤
    (X ^ b) ^ b :=
  (Finset.prod_le_pow_card t _ _ fun j _ => prod_le_lem_152 S j hX).trans
    (Nat.pow_le_pow_right (pow_pos (by omega) _)
        ((Finset.card_le_univ t).trans (by simpa using hr)))

theorem coeff_prop_lem_12 (hX : 2 ≤ X) (hr : r ≤ b) (k : ℕ) :
    WittSubspaceNs940.ConvexMeasurePermNs X ((b + 2) ^ 3) ((mvpolyPolyDef_1268 S i).coeff k) := by
  have hX1 : 1 ≤ X := by omega
  have IsPolyCoeffNatDegLePred6 := (S.prop_fld_488 i).2.1.1
  have ho := witt_subspace_le_of_fin_place_lem_34 S i
  have ho' := nat_deg_le_lem_78 S i
  rw [mvpolyPolyDef_1268, coeff_le_lem_4]
  split_ifs with h1 h2
  · exact mvpoly_poly_eq_lem_1614 hX1
  · have hk : k < natDegDef_20 S i := lt_of_le_of_ne h1 h2
    unfold natDegDef_20 at hk h1
    set e := natDegDef S i ^ (natDegDef_20 S i - 1 - k) * prodDef_46 S i ^ (natDegDef_20 S i - k)
    set M := (k + (order S i - 1)).choose (order S i - 1) * e
    have hcoeff : (mvpolyPolyDef_730 S i).coeff k * ((e : ℕ) : MvPolynomial (Fin s) ℤ) =
        MvPolynomial.C (M : ℤ) * (S.eqn i).coeff (k + (order S i - 1)) := by
      rw [mvpoly_poly_coeff_eq_lem_46]; simp only [M, map_natCast]; push_cast; ring
    rw [hcoeff]
    refine mvpoly_poly_prop_lem_318 _ _ ((S.prop_fld_488 i).2.1.2 _)
        ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)) ?_
    rw [Int.natAbs_natCast]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (combinatorics_graph_le_lem_2092 hX1)
    have h_le_hyp_11880 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    have h_diff_on_diff_hyp_6 : natDegDef_20 S i ≤ b := (Nat.sub_le _ _).trans IsPolyCoeffNatDegLePred6
    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_)
    · exact (Nat.choose_le_two_pow _ _).trans
        ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left hX b))
    · exact (Nat.pow_le_pow_left (prod_le_lem_152 S i hX) _).trans (Nat.pow_le_pow_right h_le_hyp_11880 (by omega))
    · exact (Nat.pow_le_pow_left (card_coeff_prod_le_lem_6 S hX hr _) _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ h_le_hyp_11880) (by omega))
  · exact matrix_eq_lem_14

end Bounds

end CombinatoricsGraphOrderNs

open CombinatoricsGraphOrderNs in
theorem combinatorics_graph_le_lem_1438 : CombinatoricsGraphOrderNs := by
  intro X b s r d a S hX hr
  have hX1 : 1 ≤ X := by omega
  have hB : b ≤ (b + 2) ^ 3 := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)
  have hXB : X ^ b ≤ X ^ ((b + 2) ^ 3) := Nat.pow_le_pow_right hX1 hB
  have h_le_hyp_11880 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
  have core_arithmetic_eq_lem_15176 : ∀ i, (((S.scale * (mvpolyPolyProdDef_54 S : ℤ) : ℤ) : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * a l) =
      (mvpolyPolyProdDef_54 S : ℚ) * mvpolyPolyDef_66 S i := fun i => by
    simp only [mvpolyPolyDef_66]; push_cast; ring
  let S' : WittSubspaceNs940.MatrixLinearStateNs X ((b + 2) ^ 3) s r a :=
    { left := S.left
      right := S.right
      inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans hXB, fun i j =>
          (S.inv.2.2.2 i j).trans hXB⟩
      scale := S.scale * mvpolyPolyProdDef_54 S
      prop_fld_222 := ⟨mul_ne_zero S.prop_fld_222.1 (Nat.cast_ne_zero.2 (mvpoly_poly_deriv_ne_zero_lem_34 S).ne'), by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        refine (Nat.mul_le_mul S.prop_fld_222.2 (card_coeff_prod_le_lem_6 S hX hr _)).trans
            (le_trans ?_ (combinatorics_graph_le_lem_2092 hX1))
        calc X ^ b * (X ^ b) ^ b = X ^ b * ((X ^ b) ^ b * 1) * 1 := by ring
          _ ≤ X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _
                (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ h_le_hyp_11880))))
              h_le_hyp_11880⟩
      eqn := mvpolyPolyDef_1268 S
      prop_fld_488 := fun i => ⟨coeff_nat_deg_le_lem_82 _ _ _ _,
        ⟨(coeff_nat_deg_le_lem_12 _ _ _ _).trans
            ((Nat.sub_le _ _).trans ((S.prop_fld_488 i).2.1.1.trans hB)),
          coeff_prop_lem_12 S i hX hr⟩, by rw [core_arithmetic_eq_lem_15176]; exact (mvpoly_poly_deriv_ne_zero_lem_8 S i).1⟩ }
  refine ⟨S', rfl, fun i => ?_⟩
  have := (mvpoly_poly_deriv_ne_zero_lem_8 S i).2
  rwa [← core_arithmetic_eq_lem_15176] at this

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
