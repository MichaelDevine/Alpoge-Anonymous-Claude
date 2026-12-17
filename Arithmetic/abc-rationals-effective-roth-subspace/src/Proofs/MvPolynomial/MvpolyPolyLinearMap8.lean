import Proofs.NumberField.NumberFieldMvpolyPoly112

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs4048
namespace AuxNs6170
open Polynomial

section AuxNs2077
variable {A : Type*} [CommRing A]

theorem coeff_of_poly_lem_2 (p : A[X]) (a : A) (k : ℕ) : (p.comp (C a * X)).coeff k =
    p.coeff k * a ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n u =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]

def aux_decl_337 (p : A[X]) (m c c' : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (m + 1),
    monomial k (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))

theorem coeff_le_of_poly_lem (p : A[X]) (m c c' k : ℕ) : (aux_decl_337 p m c c').coeff k =
    if k ≤ m then (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))
        else 0 := by
  simp only [aux_decl_337, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) k]
  simp [Finset.mem_range]

theorem poly_le_lem_36 (p : A[X]) (m c c' : ℕ) : (aux_decl_337 p m c c').natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by rw [coeff_le_of_poly_lem, ite_eq_right (by omega)]

theorem poly_lem_110 (p : A[X]) (m c c' : ℕ) : (aux_decl_337 p m c c').Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (poly_le_lem_36 p m c c') (by simp [coeff_le_of_poly_lem])

theorem of_poly_coeff_lem_7 (p : A[X]) {m c c' : ℕ} (hm : 1 ≤ m) (hc : p.coeff m = c)
    (hp : p.natDegree ≤ m) :
    (aux_decl_337 p m c c').comp (C ((c * c' : ℕ) : A) * X) =
        C ((c ^ (m - 1) * c' ^ m : ℕ) : A) * p := by
  ext k
  rw [coeff_of_poly_lem_2, coeff_le_of_poly_lem, coeff_C_mul]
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

end AuxNs2077

section Order
variable {K : Type*} [Field K]

def auxDef_2189 (g : K[X]) (z : K) : ℕ := (taylor z g).natTrailingDegree

theorem le_of_poly_eval_lem {g : K[X]} {z : K} (hg : g ≠ 0) (hz : g.eval z = 0) : 1 ≤
    auxDef_2189 g z := by
  by_contra h
  have h0 : auxDef_2189 g z = 0 := by omega
  have : (taylor z g).trailingCoeff = 0 := by
    rw [trailingCoeff, ← auxDef_2189, h0, taylor_coeff_zero, hz]
  exact hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 this))

theorem poly_le_lem_10 (g : K[X]) (z : K) : auxDef_2189 g z ≤ g.natDegree :=
  (natTrailingDegree_le_natDegree _).trans (natDegree_taylor g z).le

theorem eval_eq_zero_of_poly_lem_2 (g : K[X]) (z : K) (hg : g ≠ 0) (hz : g.eval z = 0) :
    (hasseDeriv (auxDef_2189 g z - 1) g).eval z = 0 := by
  rw [← taylor_coeff]
  exact coeff_eq_zero_of_lt_natTrailingDegree
      (by have := le_of_poly_eval_lem hg hz; unfold auxDef_2189 at this ⊢; omega)

theorem eval_ne_zero_of_poly_lem_11 [CharZero K] (g : K[X]) (z : K) (hg : g ≠ 0)
    (hz : g.eval z = 0) :
    (derivative (hasseDeriv (auxDef_2189 g z - 1) g)).eval z ≠ 0 := by
  have h1 := le_of_poly_eval_lem hg hz
  have hcomp := congrArg (fun L => L g) (hasseDeriv_comp (R := K) 1 (auxDef_2189 g z - 1))
  simp only [LinearMap.comp_apply, hasseDeriv_one, LinearMap.smul_apply] at hcomp
  rw [hcomp, show 1 + (auxDef_2189 g z - 1) = auxDef_2189 g z by omega, Nat.choose_one_right, eval_smul,
    ← taylor_coeff, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ?_
  have : (taylor z g).trailingCoeff ≠ 0 :=
      fun h => hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 h))
  exact this

end Order

section AuxNs6858
variable {σ : Type}

theorem mvpoly_le_lem_137 (n : ℤ) (P : MvPolynomial σ ℤ) : aux_sym_4781.mvpolyCoeffSumDef_18 (MvPolynomial.C n * P) ≤
    n.natAbs * aux_sym_4781.mvpolyCoeffSumDef_18 P := by
  unfold aux_sym_4781.mvpolyCoeffSumDef_18
  rw [Finset.mul_sum]
  calc ∑ u ∈ (MvPolynomial.C n * P).support, ((MvPolynomial.C n * P).coeff u).natAbs
      ≤ ∑ u ∈ P.support, ((MvPolynomial.C n * P).coeff u).natAbs := by
        refine Finset.sum_le_sum_of_subset fun u hu => ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hu
        exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hu)
    _ = _ := Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]

theorem mvpoly_lem_260 {X b B : ℕ} (n : ℤ) (P : MvPolynomial σ ℤ) (hP : aux_sym_8528.aux_sym_270 X b P) (hb : b
    ≤ B)
    (hn : n.natAbs * X ^ b ≤ X ^ B) : aux_sym_8528.aux_sym_270 X B (MvPolynomial.C n * P) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hP.1.trans hb),
    (mvpoly_le_lem_137 n P).trans ((Nat.mul_le_mul_left _ hP.2).trans hn)⟩

theorem mvpoly_lem_191 {X B : ℕ} (hX : 1 ≤ X) : aux_sym_8528.aux_sym_270 X B (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [aux_sym_8528.mvpolyCoeffSumDef_18] using Nat.one_le_pow _ _ hX⟩

theorem aux_lem_170 {X B : ℕ} : aux_sym_8528.aux_sym_270 X B (0 : MvPolynomial σ ℤ) :=
    ⟨by simp, by simp [aux_sym_8528.mvpolyCoeffSumDef_18]⟩

end AuxNs6858

section State
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : aux_sym_8528.AuxNs343 X b s r a)

def mvpolyPolyAevalDef_15 (i : Fin r) : ℚ[X] := (S.eqn i).map (MvPolynomial.aeval S.aux_sym_313).toRingHom

def order (i : Fin r) : ℕ := auxDef_2189 (mvpolyPolyAevalDef_15 S i) (aux_sym_530 S i)

def mvpolyPolyDef_17 (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  hasseDeriv (order S i - 1) (S.eqn i)

def polyDef_178 (i : Fin r) : ℕ := (S.eqn i).natDegree - (order S i - 1)

def polyDef_2 (i : Fin r) : ℕ := (S.eqn i).natDegree.choose (order S i - 1)

def finsetProdDef_9 (i : Fin r) : ℕ := ∏ j ∈ Finset.univ.erase i, polyDef_2 S j

def prodDef_63 : ℕ := ∏ j, polyDef_2 S j

def mvpolyPolyDef_33 (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  aux_decl_337 (mvpolyPolyDef_17 S i) (polyDef_178 S i) (polyDef_2 S i) (finsetProdDef_9 S i)

variable (i : Fin r)

theorem aux_ne_zero_lem_161 : mvpolyPolyAevalDef_15 S i ≠ 0 :=
  ((S.poly_fld_5 i).1.map _).ne_zero

theorem eval_eq_zero_lem_6 : (mvpolyPolyAevalDef_15 S i).eval (aux_sym_530 S i) = 0 := by
  rw [mvpolyPolyAevalDef_15, eval_map]; exact (S.poly_fld_5 i).2.2

theorem aux_lem_7793 : 1 ≤ order S i := le_of_poly_eval_lem (aux_ne_zero_lem_161 S i)
    (eval_eq_zero_lem_6 S i)

theorem poly_le_lem_52 : order S i ≤ (S.eqn i).natDegree :=
  (poly_le_lem_10 _ _).trans ((S.poly_fld_5 i).1.natDegree_map _).le

theorem aux_le_lem_3093 : 1 ≤ polyDef_178 S i := by
  have := aux_lem_7793 S i; have := poly_le_lem_52 S i; unfold polyDef_178; omega

theorem mvpoly_coeff_lem_3 (k : ℕ) : (mvpolyPolyDef_17 S i).coeff k =
    ((k + (order S i - 1)).choose (order S i - 1) : MvPolynomial (Fin s) ℤ) * (S.eqn i).coeff
        (k + (order S i - 1)) :=
  hasseDeriv_coeff _ _ k

theorem mvpoly_coeff_eq_lem_11 :
    (mvpolyPolyDef_17 S i).coeff (polyDef_178 S i) = (polyDef_2 S i : MvPolynomial (Fin s) ℤ) := by
  have := aux_lem_7793 S i; have := poly_le_lem_52 S i
  rw [mvpoly_coeff_lem_3, polyDef_178, show (S.eqn i).natDegree - (order S i - 1) +
    (order S i - 1) = (S.eqn i).natDegree by
      omega, (S.poly_fld_5 i).1.coeff_natDegree, mul_one, polyDef_2]

theorem poly_le_lem_11 : (mvpolyPolyDef_17 S i).natDegree ≤ polyDef_178 S i :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    have := aux_lem_7793 S i
    rw [mvpoly_coeff_lem_3, coeff_eq_zero_of_natDegree_lt (by unfold polyDef_178 at hk; omega),
        mul_zero]

theorem mvpoly_aeval_eq_zero_lem_7 :
    (mvpolyPolyDef_17 S i).eval₂ (MvPolynomial.aeval S.aux_sym_313).toRingHom (aux_sym_530 S i) = 0 := by
  rw [← eval_map, mvpolyPolyDef_17, ← hasseDeriv_map]
  exact eval_eq_zero_of_poly_lem_2 _ _ (aux_ne_zero_lem_161 S i) (eval_eq_zero_lem_6 S i)

theorem mvpoly_aeval_ne_zero_lem_28 :
    (derivative (mvpolyPolyDef_17 S i)).eval₂ (MvPolynomial.aeval S.aux_sym_313).toRingHom
        (aux_sym_530 S i) ≠ 0 := by
  rw [← eval_map, ← derivative_map, mvpolyPolyDef_17, ← hasseDeriv_map]
  exact eval_ne_zero_of_poly_lem_11 _ _ (aux_ne_zero_lem_161 S i) (eval_eq_zero_lem_6 S i)

theorem aux_lt_lem_343 : 0 < polyDef_2 S i := Nat.choose_pos (by have := poly_le_lem_52 S i; omega)

theorem aux_eq_lem_5696 : prodDef_63 S = polyDef_2 S i * finsetProdDef_9 S i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem aux_lt_lem_1268 : 0 < finsetProdDef_9 S i := Finset.prod_pos fun j _ => aux_lt_lem_343 S j

end State

section Root
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : aux_sym_8528.AuxNs343 X b s r a) (i : Fin r)

theorem aux_lt_lem_1267 : 0 < prodDef_63 S := Finset.prod_pos fun j _ => aux_lt_lem_343 S j

theorem mvpoly_aeval_ne_zero_lem_15 :
    (mvpolyPolyDef_33 S i).eval₂ (MvPolynomial.aeval S.aux_sym_313).toRingHom
        ((prodDef_63 S : ℚ) * aux_sym_530 S i) = 0 ∧
    (derivative (mvpolyPolyDef_33 S i)).eval₂ (MvPolynomial.aeval S.aux_sym_313).toRingHom
      ((prodDef_63 S : ℚ) * aux_sym_530 S i) ≠ 0 := by
  have hc := of_poly_coeff_lem_7 (mvpolyPolyDef_17 S i) (c' := finsetProdDef_9 S i) (aux_le_lem_3093 S i)
    (mvpoly_coeff_eq_lem_11 S i) (poly_le_lem_11 S i)
  have hK : ((polyDef_2 S i * finsetProdDef_9 S i : ℕ) : ℚ) = prodDef_63 S := by
    rw [aux_eq_lem_5696 S i]
  have hN : ((polyDef_2 S i ^ (polyDef_178 S i - 1) * finsetProdDef_9 S i ^ polyDef_178 S i : ℕ) :
      ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (aux_lt_lem_343 S i).ne')
        (pow_ne_zero _ (aux_lt_lem_1268 S i).ne'))
  unfold mvpolyPolyDef_33
  constructor
  · have h := congrArg (eval₂ (MvPolynomial.aeval S.aux_sym_313).toRingHom (aux_sym_530 S i)) hc
    simp only [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, mvpoly_aeval_eq_zero_lem_7, mul_zero] at h
    exact h
  · intro h0
    have h := congrArg (fun p => eval₂ (MvPolynomial.aeval S.aux_sym_313).toRingHom (aux_sym_530 S i)
        (derivative p)) hc
    simp only [derivative_comp, derivative_C_mul] at h
    simp only [eval₂_mul, eval₂_comp, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, h0, mul_zero] at h
    exact mul_ne_zero hN (mvpoly_aeval_ne_zero_lem_28 S i) h.symm

end Root

section Bounds
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : aux_sym_8528.AuxNs343 X b s r a) (i : Fin r)

theorem aux_le_lem_7144 {X b : ℕ} (hX : 1 ≤ X) :
    X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b ≤ X ^ ((b + 2) ^ 3) := by
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hX (by nlinarith)

theorem aux_le_lem_5909 (hX : 2 ≤ X) : polyDef_2 S i ≤ X ^ b :=
  (Nat.choose_le_two_pow _ _).trans
    ((Nat.pow_le_pow_right two_pos (S.poly_fld_5 i).2.1.1).trans (Nat.pow_le_pow_left hX b))

theorem prod_le_of_finset_lem_14 (hX : 2 ≤ X) (hr : r ≤ b) (t : Finset (Fin r)) : ∏ j ∈ t, polyDef_2 S j ≤
    (X ^ b) ^ b :=
  (Finset.prod_le_pow_card t _ _ fun j _ => aux_le_lem_5909 S j hX).trans
    (Nat.pow_le_pow_right (pow_pos (by omega) _)
        ((Finset.card_le_univ t).trans (by simpa using hr)))

theorem coeff_lem_22 (hX : 2 ≤ X) (hr : r ≤ b) (k : ℕ) :
    aux_sym_8528.aux_sym_270 X ((b + 2) ^ 3) ((mvpolyPolyDef_33 S i).coeff k) := by
  have hX1 : 1 ≤ X := by omega
  have aux_sym_8921 := (S.poly_fld_5 i).2.1.1
  have ho := aux_lem_7793 S i
  have ho' := poly_le_lem_52 S i
  rw [mvpolyPolyDef_33, coeff_le_of_poly_lem]
  split_ifs with h1 h2
  · exact mvpoly_lem_191 hX1
  · have hk : k < polyDef_178 S i := lt_of_le_of_ne h1 h2
    unfold polyDef_178 at hk h1
    set e := polyDef_2 S i ^ (polyDef_178 S i - 1 - k) * finsetProdDef_9 S i ^ (polyDef_178 S i - k)
    set M := (k + (order S i - 1)).choose (order S i - 1) * e
    have hcoeff : (mvpolyPolyDef_17 S i).coeff k * ((e : ℕ) : MvPolynomial (Fin s) ℤ) =
        MvPolynomial.C (M : ℤ) * (S.eqn i).coeff (k + (order S i - 1)) := by
      rw [mvpoly_coeff_lem_3]; simp only [M, map_natCast]; push_cast; ring
    rw [hcoeff]
    refine mvpoly_lem_260 _ _ ((S.poly_fld_5 i).2.1.2 _)
        ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)) ?_
    rw [Int.natAbs_natCast]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (aux_le_lem_7144 hX1)
    have h_step_42629 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    have h_step_12493 : polyDef_178 S i ≤ b := (Nat.sub_le _ _).trans aux_sym_8921
    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_)
    · exact (Nat.choose_le_two_pow _ _).trans
        ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left hX b))
    · exact (Nat.pow_le_pow_left (aux_le_lem_5909 S i hX) _).trans (Nat.pow_le_pow_right h_step_42629 (by omega))
    · exact (Nat.pow_le_pow_left (prod_le_of_finset_lem_14 S hX hr _) _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ h_step_42629) (by omega))
  · exact aux_lem_170

end Bounds

end AuxNs6170

open AuxNs6170 in
theorem aux_lem_15613 : AuxNs6170 := by
  intro X b s r d a S hX hr
  have hX1 : 1 ≤ X := by omega
  have hB : b ≤ (b + 2) ^ 3 := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)
  have hXB : X ^ b ≤ X ^ ((b + 2) ^ 3) := Nat.pow_le_pow_right hX1 hB
  have h_step_42629 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
  have aux_sym_6589 : ∀ i, (((S.scale * (prodDef_63 S : ℤ) : ℤ) : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * a l) =
      (prodDef_63 S : ℚ) * aux_sym_530 S i := fun i => by
    simp only [aux_sym_530]; push_cast; ring
  let S' : aux_sym_8528.AuxNs343 X ((b + 2) ^ 3) s r a :=
    { left := S.left
      right := S.right
      inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans hXB, fun i j =>
          (S.inv.2.2.2 i j).trans hXB⟩
      scale := S.scale * prodDef_63 S
      fld_286 := ⟨mul_ne_zero S.fld_286.1 (Nat.cast_ne_zero.2 (aux_lt_lem_1267 S).ne'), by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        refine (Nat.mul_le_mul S.fld_286.2 (prod_le_of_finset_lem_14 S hX hr _)).trans
            (le_trans ?_ (aux_le_lem_7144 hX1))
        calc X ^ b * (X ^ b) ^ b = X ^ b * ((X ^ b) ^ b * 1) * 1 := by ring
          _ ≤ X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _
                (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ h_step_42629))))
              h_step_42629⟩
      eqn := mvpolyPolyDef_33 S
      poly_fld_5 := fun i => ⟨poly_lem_110 _ _ _ _,
        ⟨(poly_le_lem_36 _ _ _ _).trans
            ((Nat.sub_le _ _).trans ((S.poly_fld_5 i).2.1.1.trans hB)),
          coeff_lem_22 S i hX hr⟩, by rw [aux_sym_6589]; exact (mvpoly_aeval_ne_zero_lem_15 S i).1⟩ }
  refine ⟨S', rfl, fun i => ?_⟩
  have := (mvpoly_aeval_ne_zero_lem_15 S i).2
  rwa [← aux_sym_6589] at this

end aux_sym_4781.aux_sym_9190.AuxNs4048
