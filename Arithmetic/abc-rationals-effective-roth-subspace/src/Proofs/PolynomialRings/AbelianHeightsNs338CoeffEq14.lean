import Proofs.AbelianHeights.AbelianHeightsNs338MvpolyPolyEq
import Proofs.PolynomialRings.PolynomialRingsNs914CoeffSumMem

section

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open MvPolynomial

namespace PolynomialRingsNs902

theorem coeff_eq_lem_14 (f g : PowerSeries ℚ) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.constantCoeff f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f *
          PowerSeries.constantCoeff g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem coeff_eq_lem_12 (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff 1 (f ^ n) = n * PowerSeries.constantCoeff f ^ (n - 1) * PowerSeries.coeff
        1 f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, coeff_eq_lem_14, ih, map_pow]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_352 {σ : Type} (z : σ → PowerSeries ℚ) (Q : MvPolynomial σ ℤ) :
    PowerSeries.constantCoeff (aeval z Q) = aeval (fun l => PowerSeries.constantCoeff (z l)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem mvpoly_poly_deriv_eq_lem_80 {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → PowerSeries ℚ)
    (Q : MvPolynomial σ ℤ) :
    PowerSeries.coeff 1 (aeval z Q) =
      ∑ l, aeval (fun l => PowerSeries.constantCoeff (z l)) (pderiv l Q) * PowerSeries.coeff 1
          (z l) := by
  induction Q using MvPolynomial.induction_on with
  | C k =>
    have hk : (algebraMap ℤ (PowerSeries ℚ)) k = PowerSeries.C (k : ℚ) := by simp
    rw [aeval_C, hk, PowerSeries.coeff_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, coeff_eq_lem_14, hp, polynomial_rings_eq_of_mvpoly_poly_lem_352]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, apply_ite (aeval _), ite_mul]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem deriv_coeff_eq_of_mvpoly_poly_lem {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → PowerSeries ℚ)
    (p : Polynomial (MvPolynomial σ ℤ)) (η : PowerSeries ℚ) :
    PowerSeries.coeff 1 (p.eval₂ (aeval z).toRingHom η) =
      p.sum (fun k e => PowerSeries.coeff 1 (aeval z e) * PowerSeries.constantCoeff η ^ k) +
        p.derivative.eval₂ (aeval fun l => PowerSeries.constantCoeff (z l)).toRingHom
          (PowerSeries.constantCoeff η) * PowerSeries.coeff 1 η := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.sum_add_index _ _ _ (by simp)
      (by intros; simp [add_mul]), Polynomial.derivative_add, Polynomial.eval₂_add]
    ring
  | monomial n e =>
    rw [Polynomial.eval₂_monomial, Polynomial.sum_monomial_index _ _ (by simp),
        Polynomial.derivative_monomial,
      Polynomial.eval₂_monomial, coeff_eq_lem_14, coeff_eq_lem_12]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast, map_pow,
        polynomial_rings_eq_of_mvpoly_poly_lem_352]
    ring

theorem coeff_exists_of_poly_lem_4 (Q : Polynomial (PowerSeries ℚ)) (hQ : Q ≠ 0)
    (π : PowerSeries ℚ)
    (hπ : π ≠ 0) (nat_deg_lt_fld_2 : PowerSeries.constantCoeff π = 0) (h : Q.eval π = 0) :
    ∃ k, Q.coeff k ≠ 0 ∧ PowerSeries.constantCoeff (Q.coeff k) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k = Q.natTrailingDegree := ⟨_, rfl⟩
  refine ⟨k, ?_, ?_⟩
  · exact hk ▸ mt Polynomial.trailingCoeff_eq_zero.mp hQ
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ k ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun _ hd =>
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hd)
  have hcoeff : Q.coeff k = Q'.coeff 0 := by
    rw [hQ', Polynomial.coeff_X_pow_mul']
    simp
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Q'.eval π = 0 := by
    rw [hQ', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hπ)
  have hcc : PowerSeries.constantCoeff (Q'.eval π) = 0 := by rw [witt_subspace_prop_of_mvpoly_poly_lem_138, map_zero]
  rw [← Polynomial.eval₂_hom, nat_deg_lt_fld_2, Polynomial.eval₂_at_zero] at hcc
  rw [hcoeff]
  exact hcc

variable {X b s r d : ℕ} {a : Fin d → ℚ}

theorem coeff_eq_lem_786 (n : ℕ) (k : ℤ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (algebraMap ℤ (PowerSeries ℚ) k * f) = k * PowerSeries.coeff n f := by
  rw [show algebraMap ℤ (PowerSeries ℚ) k = PowerSeries.C (k : ℚ) by simp, PowerSeries.coeff_C_mul]

def poly_eq_lem_2 (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a) (e : Fin s → ℚ) (j : Fin s) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then S.combinatorics_graph_eq_of_finrank_lem j else if n = 1 then e j else 0

theorem polynomial_rings_eq_lem_7234 (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a) (e : Fin s → ℚ) (j : Fin s) :
    PowerSeries.constantCoeff (poly_eq_lem_2 S e j) = S.combinatorics_graph_eq_of_finrank_lem j := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, poly_eq_lem_2, PowerSeries.coeff_mk]
  simp

theorem coeff_eq_lem_626 (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a) (e : Fin s → ℚ) (j : Fin s) :
    PowerSeries.coeff 1 (poly_eq_lem_2 S e j) = e j := by
  simp [poly_eq_lem_2, PowerSeries.coeff_mk]

def sum_eq_lem_32 (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a) (l : Fin d) : MvPolynomial (Fin s ⊕ Fin r) ℤ :=
  ∑ j, C (S.right l (.inl j) * S.scale) * MvPolynomial.X (.inl j) + ∑ i,
      C (S.right l (.inr i)) * MvPolynomial.X (.inr i)

theorem coeff_sum_eq_lem_44 (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a) (z : Fin s ⊕ Fin r → PowerSeries ℚ) (l :
    Fin d)
    (n : ℕ) :
    PowerSeries.coeff n (aeval z (sum_eq_lem_32 S l)) =
      ∑ j, (S.right l (.inl j) * S.scale : ℚ) * PowerSeries.coeff n (z (.inl j)) +
        ∑ i, (S.right l (.inr i) : ℚ) * PowerSeries.coeff n (z (.inr i)) := by
  simp only [sum_eq_lem_32, map_add, map_sum, map_mul, aeval_X, aeval_C]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
  · rw [← map_mul, coeff_eq_lem_786]
    push_cast
    ring
  · rw [coeff_eq_lem_786]

theorem sum_eq_lem_72 (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a) (l : Fin d) :
    ∑ m, (S.right l m : ℚ) * ∑ k, (S.left m k : ℚ) * a k = a l := by
  have h := congrFun (congrFun S.inv.2.1 l)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hk : ∀ k, ∑ m, (S.right l m : ℚ) * ((S.left m k : ℚ) * a k) =
      (if l = k then 1 else 0) * a k := by
    intro k
    have hk := h k
    rw [Matrix.mul_apply, Matrix.one_apply] at hk
    have hq := congrArg (fun x : ℤ => (x : ℚ)) hk
    push_cast at hq
    rw [← hq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp [hk]

theorem tot_deg_le_lem_112 (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a) (hX : 2 ≤ X) (hsr : s + r = d) (hdb : d ≤ b) (l :
    Fin d) :
    (sum_eq_lem_32 S l).totalDegree ≤ 1 ∧ ExplicitBounds.mvpolyPolySuppDef_48 (sum_eq_lem_32 S l) ≤ X ^ (3 * b) := by
  have hX1 : 1 ≤ X := by omega
  have h_step_hyp_19662 : d ≤ X ^ b := hdb.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX b))
  have h_abs_hyp_36 : ∀ (k : ℤ) (v : Fin s ⊕ Fin r),
      (C k * MvPolynomial.X v : MvPolynomial (Fin s ⊕ Fin r) ℤ).totalDegree ≤ 1 ∧
          ExplicitBounds.mvpolyPolySuppDef_48 (C k * MvPolynomial.X v : MvPolynomial (Fin s ⊕ Fin r) ℤ) = k.natAbs := by
    intro k v
    refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
    · rw [totalDegree_C, totalDegree_X]
    · rw [C_mul_X_eq_monomial, MatrixLinearNs1236.PolynomialRingsNs914.PolynomialRingsNs2310.mvpoly_poly_supp_eq_zero_lem_6]
  constructor
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => (h_abs_hyp_36 _ _).1)
  · have hpos : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    unfold sum_eq_lem_32
    refine (MatrixLinearNs1236.PolynomialRingsNs914.PolynomialRingsNs2310.mvpoly_poly_supp_le_lem_46 _ _).trans
      ((add_le_add (MatrixLinearNs1236.PolynomialRingsNs914.PolynomialRingsNs2310.sum_le_of_mvpoly_poly_lem_54 _ _)
          (MatrixLinearNs1236.PolynomialRingsNs914.PolynomialRingsNs2310.sum_le_of_mvpoly_poly_lem_54 _ _)).trans ?_)
    refine (add_le_add (Finset.sum_le_sum fun j _ => (?_ : _ ≤ X ^ b * X ^ b))
      (Finset.sum_le_sum fun i _ => (?_ : _ ≤ X ^ b * X ^ b))).trans ?_
    · rw [(h_abs_hyp_36 _ _).2, Int.natAbs_mul]
      exact Nat.mul_le_mul (S.inv.2.2.2 l _) S.prop_fld_222.2
    · rw [(h_abs_hyp_36 _ _).2]
      exact (S.inv.2.2.2 l _).trans (Nat.le_mul_of_pos_right _ hpos)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc s * (X ^ b * X ^ b) + r * (X ^ b * X ^ b) = d * (X ^ b * X ^ b) := by rw [← hsr, add_mul]
        _ ≤ X ^ b * (X ^ b * X ^ b) := Nat.mul_le_mul_right _ h_step_hyp_19662
        _ = X ^ (3 * b) := by ring

def lift (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a) (c : ℕ) (ξ : MvPolynomial (Fin d) ℤ) :
    MvPolynomial (Fin s ⊕ Fin r) ℤ :=
  ∑ m ∈ ξ.support, C (ξ.coeff m * S.scale ^ (c - m.sum fun _ e => e)) * ∏ l ∈ m.support,
      sum_eq_lem_32 S l ^ m l

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1150 (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a) {c : ℕ} {ξ : MvPolynomial (Fin d) ℤ}
    (hξ : ξ.totalDegree ≤ c)
    (z : Fin s ⊕ Fin r → PowerSeries ℚ) (γ : Fin d → PowerSeries ℚ)
    (hγ : ∀ l, aeval z (sum_eq_lem_32 S l) = S.scale * γ l) :
    aeval z (lift S c ξ) = (S.scale : PowerSeries ℚ) ^ c * aeval γ ξ := by
  rw [lift, aeval_def γ, eval₂_eq, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 : (m.sum fun _ e => e) ≤ c := (le_totalDegree hm).trans hξ
  have deriv_coeff_nat_deg_le_lem_6 : (S.scale : PowerSeries ℚ) ^ (c - m.sum fun _ e => e) *
      (S.scale : PowerSeries ℚ) ^ (∑ l ∈ m.support, m l) = (S.scale : PowerSeries ℚ) ^ c := by
    rw [← pow_add]
    exact congrArg _ (Nat.sub_add_cancel IsPolyCoeffNatDegLePred6)
  simp only [map_mul, map_prod, map_pow, map_intCast, hγ, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [← deriv_coeff_nat_deg_le_lem_6]
  ring

theorem polynomial_rings_prop_of_mvpoly_poly_lem_6 (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a) (hX : 2 ≤ X) (hsr : s + r = d) (hdb : d ≤ b) {c :
    ℕ}
    {ξ : MvPolynomial (Fin d) ℤ} (hξ : WittSubspaceNs940.ConvexMeasurePermNs 2 c ξ) : WittSubspaceNs940.ConvexMeasurePermNs X (c + 4 * b * c +
        b) (lift S c ξ) := by
  have hX1 : 1 ≤ X := by omega
  have IsPolyCoeffNatDegLePred6 : ∀ m ∈ ξ.support, ∑ l ∈ m.support, m l ≤ c :=
      fun m hm => (le_totalDegree hm).trans hξ.1
  constructor
  · refine (totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun m hm => (totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans
        (le_trans ?_ (Nat.le_add_right_of_le (Nat.le_add_right _ _)))
    refine (Finset.sum_le_sum fun l _ => (totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ (tot_deg_le_lem_112 S hX hsr hdb l).1)).trans ?_
    simpa using IsPolyCoeffNatDegLePred6 m hm
  · calc ExplicitBounds.mvpolyPolySuppDef_48 (lift S c ξ)
        ≤ ∑ m ∈ ξ.support, (ξ.coeff m).natAbs * (X ^ (b * c) * X ^ (3 * b * c)) := by
          refine (MatrixLinearNs1236.PolynomialRingsNs914.PolynomialRingsNs2310.sum_le_of_mvpoly_poly_lem_54 _ _).trans
              (Finset.sum_le_sum fun m hm => ?_)
          refine (MatrixLinearNs1236.PolynomialRingsNs914.PolynomialRingsNs2310.mvpoly_poly_le_lem_272 _ _).trans ?_
          rw [C_apply, MatrixLinearNs1236.PolynomialRingsNs914.PolynomialRingsNs2310.mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_mul,
              Int.natAbs_pow, mul_assoc]
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
          · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (X ^ b) ^ c :=
                  (Nat.pow_le_pow_left S.prop_fld_222.2 _).trans
                    (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (Nat.sub_le _ _))
              _ = X ^ (b * c) := (pow_mul _ _ _).symm
          · refine (MatrixLinearNs1236.PolynomialRingsNs914.PolynomialRingsNs2310.prod_le_of_mvpoly_poly_lem_6 _ _).trans ?_
            calc ∏ l ∈ m.support, ExplicitBounds.mvpolyPolySuppDef_48 (sum_eq_lem_32 S l ^ m l) ≤ ∏ l ∈ m.support, X ^ (3 * b * m
                  l) :=
                  Finset.prod_le_prod
                      fun l _ => (MatrixLinearNs1236.PolynomialRingsNs914.PolynomialRingsNs2310.mvpoly_poly_le_lem_182 _
                          _).trans
                    ((Nat.pow_le_pow_left (tot_deg_le_lem_112 S hX hsr hdb l).2 _).trans
                        (pow_mul _ _ _).symm.le)
              _ = X ^ (3 * b * ∑ l ∈ m.support, m l) := by
                  rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
              _ ≤ X ^ (3 * b * c) := Nat.pow_le_pow_right hX1 (Nat.mul_le_mul_left _ (IsPolyCoeffNatDegLePred6 m hm))
      _ = ExplicitBounds.mvpolyPolySuppDef_48 ξ * (X ^ (b * c) * X ^ (3 * b * c)) := by rw [← Finset.sum_mul]; rfl
      _ ≤ X ^ c * (X ^ (b * c) * X ^ (3 * b * c)) :=
          Nat.mul_le_mul_right _ (hξ.2.trans (Nat.pow_le_pow_left hX c))
      _ ≤ X ^ (c + 4 * b * c + b) := by
          rw [← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right hX1 (by nlinarith)

theorem core_arithmetic_le_lem_6308 {σ : Type} {Y b b' : ℕ} (hY : 1 ≤ Y) (h : b ≤ b') {P : MvPolynomial σ ℤ}
    (hP : WittSubspaceNs940.ConvexMeasurePermNs Y b P) :
    WittSubspaceNs940.ConvexMeasurePermNs Y b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hY h)⟩

theorem coeff_sum_eq_lem_42 (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a) (w : Fin s → Fin r → ℚ) (polynomial_rings_eq_lem_5442 : PolynomialRingsLinearNs S w)
    (e : Fin s → ℚ)
    (i : Fin r) {η : PowerSeries ℚ} (hη : (S.eqn i).eval₂ (aeval (poly_eq_lem_2 S e)).toRingHom η = 0)
    (h_step_hyp_33820 : PowerSeries.constantCoeff η = mvpolyPolyDef_66 S i) :
    PowerSeries.coeff 1 η = ∑ j, e j * w j i := by
  have h1 := congrArg (PowerSeries.coeff 1) hη
  rw [deriv_coeff_eq_of_mvpoly_poly_lem, map_zero, h_step_hyp_33820] at h1
  simp only [polynomial_rings_eq_lem_7234, mvpoly_poly_deriv_eq_lem_80, coeff_eq_lem_626] at h1
  obtain ⟨hD, hw⟩ := polynomial_rings_eq_lem_5442 i
  set D := (S.eqn i).derivative.eval₂ (aeval S.combinatorics_graph_eq_of_finrank_lem).toRingHom (mvpolyPolyDef_66 S i) with h_step_hyp_8568
  have hsum : (S.eqn i).sum (fun k P => (∑ j, aeval S.combinatorics_graph_eq_of_finrank_lem (pderiv j P) * e j) * mvpolyPolyDef_66 S
      i ^ k) = -(D * ∑ j, e j * w j i) := by
    have hswap : (S.eqn i).sum (fun k P =>
        (∑ j, aeval S.combinatorics_graph_eq_of_finrank_lem (pderiv j P) * e j) * mvpolyPolyDef_66 S i ^ k) = ∑ j,
            e j * (S.eqn i).sum (fun k P => aeval S.combinatorics_graph_eq_of_finrank_lem (pderiv j P) * mvpolyPolyDef_66 S i ^ k) := by
      simp only [Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination e j * hw j
  rw [hsum] at h1
  have witt_subspace_eq_zero_lem_174 : D * (PowerSeries.coeff 1 η - ∑ j, e j * w j i) = 0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp witt_subspace_eq_zero_lem_174).resolve_left hD)

end PolynomialRingsNs902

open PolynomialRingsNs902 in
theorem polynomial_rings_le_lem_1664 : PolynomialRingsNs902 := by
  intro witt_subspace_prop_of_mvpoly_poly_lem_138 zmodDef_48 X b c s r d N a S w ξ hX hsr hdb polynomial_rings_eq_lem_5442 hξ
  by_cases hrel : WittSubspaceNs940.IsMvpolyPolyExistsPred246 X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d + 1)) S.combinatorics_graph_eq_of_finrank_lem
  · exact Or.inl hrel
  refine Or.inr fun e => ?_
  have hX1 : 1 ≤ X := by omega
  have hlift : ∀ i, ∃ η : PowerSeries ℚ, (S.eqn i).eval₂ (aeval (poly_eq_lem_2 S e)).toRingHom η = 0 ∧
      PowerSeries.constantCoeff η = mvpolyPolyDef_66 S i := by
    intro i
    have mvpoly_poly_coeff_eq_lem_106 : ((S.eqn i).map (aeval (poly_eq_lem_2 S e)).toRingHom).map PowerSeries.constantCoeff =
        (S.eqn i).map (aeval S.combinatorics_graph_eq_of_finrank_lem).toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact MvPolynomial.ringHom_ext (fun k => by simp) (fun j => by simp [polynomial_rings_eq_lem_7234])
    obtain ⟨η, h0, hc⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 ℚ ((S.eqn i).map (aeval (poly_eq_lem_2 S e)).toRingHom) (mvpolyPolyDef_66 S i)
      (by rw [mvpoly_poly_coeff_eq_lem_106, Polynomial.eval_map]; exact (S.prop_fld_488 i).2.2)
      (by rw [mvpoly_poly_coeff_eq_lem_106, Polynomial.derivative_map, Polynomial.eval_map]; exact (polynomial_rings_eq_lem_5442 i).1)
    exact ⟨η, by rwa [Polynomial.eval_map] at h0, hc⟩
  choose η hη h_step_hyp_33820 using hlift
  have h_le_hyp_6070 : ∀ i, PowerSeries.coeff 1 (η i) = ∑ j, e j * w j i :=
      fun i => coeff_sum_eq_lem_42 S w polynomial_rings_eq_lem_5442 e i (hη i) (h_step_hyp_33820 i)
  set z : Fin s ⊕ Fin r → PowerSeries ℚ := Sum.elim (poly_eq_lem_2 S e) η with hz
  set γ : Fin d → PowerSeries ℚ := fun l =>
      PowerSeries.C ((S.scale : ℚ)⁻¹) * aeval z (sum_eq_lem_32 S l) with hγ
  have nat_deg_eq_of_mvpoly_poly_lem_12 : (S.scale : ℚ) ≠ 0 := Int.cast_ne_zero.mpr S.prop_fld_222.1
  have h_eq_hyp_4068 : (S.scale : PowerSeries ℚ) = PowerSeries.C (S.scale : ℚ) := by simp
  have sumDef_264 : ∀ l, aeval z (sum_eq_lem_32 S l) = (S.scale : PowerSeries ℚ) * γ l := by
    intro l
    simp only [hγ, ← mul_assoc]
    rw [h_eq_hyp_4068, ← map_mul, mul_inv_cancel₀ nat_deg_eq_of_mvpoly_poly_lem_12, map_one, one_mul]
  have hcoeff : ∀ n l, PowerSeries.coeff n (γ l) =
      (S.scale : ℚ)⁻¹ * PowerSeries.coeff n (aeval z (sum_eq_lem_32 S l)) :=
    fun n l => PowerSeries.coeff_C_mul _ _ _
  have h_le_hyp_8336 : ∀ l, PowerSeries.coeff 0 (γ l) = a l := by
    intro l
    rw [hcoeff, coeff_sum_eq_lem_44]
    simp only [hz, Sum.elim_inl, Sum.elim_inr, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      polynomial_rings_eq_lem_7234, h_step_hyp_33820, mvpolyPolyDef_66, WittSubspaceNs940.MatrixLinearStateNs.combinatorics_graph_eq_of_finrank_lem]
    rw [← sum_eq_lem_72 S l, Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> field_simp
  have h_coeff_hyp_50 : ∀ l, PowerSeries.coeff 1 (γ l) = ∑ j, e j * Matrix.of (sumDef_548 S w) j l := by
    intro l
    rw [hcoeff, coeff_sum_eq_lem_44]
    simp only [hz, Sum.elim_inl, Sum.elim_inr, coeff_eq_lem_626, h_le_hyp_6070, Matrix.of_apply, sumDef_548]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by field_simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp
  refine ⟨γ, fun l => ⟨h_le_hyp_8336 l, h_coeff_hyp_50 l⟩, fun j hj => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  have hG : ∀ i, (S.eqn i).Monic ∧ WittSubspaceNs940.MatrixLinearNs2674 X (c + 4 * b * c + b) (S.eqn i) := fun i =>
    ⟨(S.prop_fld_488 i).1, (S.prop_fld_488 i).2.1.1.trans (by omega),
      fun k => core_arithmetic_le_lem_6308 hX1 (by omega) ((S.prop_fld_488 i).2.1.2 k)⟩
  obtain ⟨R, h_le_hyp_14146, hRs, hR⟩ := zmodDef_48 X (c + 4 * b * c + b) s r S.eqn (lift S c (ξ j)) hX hG
    (PolynomialRingsNs902.polynomial_rings_prop_of_mvpoly_poly_lem_6 S hX hsr hdb (hξ j))
  have hπ : aeval z (lift S c (ξ j)) = (S.scale : PowerSeries ℚ) ^ c * aeval γ (ξ j) :=
    polynomial_rings_eq_of_mvpoly_poly_lem_1150 S (hξ j).1 z γ sumDef_264
  have h_ne_zero_hyp_1922 : (S.scale : PowerSeries ℚ) ≠ 0 := by
    rw [h_eq_hyp_4068]
    exact fun h => nat_deg_eq_of_mvpoly_poly_lem_12 (by simpa using congrArg PowerSeries.constantCoeff h)
  have h_step_hyp_26132 : aeval z (lift S c (ξ j)) ≠ 0 := by
    rw [hπ]
    exact mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1922) coeff_ne_zero_of_val_lem
  have nat_deg_lt_fld_2 : PowerSeries.constantCoeff (aeval z (lift S c (ξ j))) = 0 := by
    have ha : (fun l => PowerSeries.constantCoeff (γ l)) = a :=
      funext fun l => by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_le_hyp_8336]
    rw [hπ, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_352, ha, hj, mul_zero]
  obtain ⟨k, hk, core_arithmetic_exists_lem_758⟩ := coeff_exists_of_poly_lem_4 (R.map (aeval (poly_eq_lem_2 S e)).toRingHom)
    (h_le_hyp_14146.map _).ne_zero _ h_step_hyp_26132 nat_deg_lt_fld_2 (by
      rw [Polynomial.eval_map]
      convert hR (PowerSeries ℚ) (poly_eq_lem_2 S e) η (by convert hη; exact Subsingleton.elim _ _) <;>
        exact Subsingleton.elim _ _)
  rw [Polynomial.coeff_map] at hk core_arithmetic_exists_lem_758
  refine hrel ⟨R.coeff k, fun h0 => hk (by rw [h0, map_zero]), core_arithmetic_le_lem_6308 hX1 ?_ (hRs.2 k), ?_⟩
  · have hrd : r + 1 ≤ d + 1 := by omega
    have hbase : c + 4 * b * c + b + 2 ≤ 4 * (c + 1) * (b + 1) := by nlinarith
    exact (Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by norm_num) hrd))
  · have hcc := polynomial_rings_eq_of_mvpoly_poly_lem_352 (poly_eq_lem_2 S e) (R.coeff k)
    simp only [polynomial_rings_eq_lem_7234] at hcc
    rw [← hcc]
    exact core_arithmetic_exists_lem_758

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
