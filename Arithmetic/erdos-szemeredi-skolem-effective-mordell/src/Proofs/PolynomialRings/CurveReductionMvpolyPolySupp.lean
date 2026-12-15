module
public import Proofs.CombinatoricsGraph.CurveReductionLinearSubadditiveTensorNorm

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm MvPolynomial

variable {ι : Type}

private def mvpolyPolySuppDef_64 (q : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ q.support, (q.coeff a).natAbs

private theorem coeff_sum_mem_of_mvpoly_poly_lem_74 {q : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)} (h : q.support ⊆ s) :
    ∑ a ∈ s, (q.coeff a).natAbs = mvpolyPolySuppDef_64 q := by
  refine (Finset.sum_subset h fun a _ ha => ?_).symm
  rw [MvPolynomial.mem_support_iff, not_not] at ha
  simp [ha]

private theorem polynomial_rings_le_of_mvpoly_poly_lem_108 (p q : MvPolynomial ι ℤ) : mvpolyPolySuppDef_64 (p + q) ≤ mvpolyPolySuppDef_64 p + mvpolyPolySuppDef_64 q := by
  classical
  calc mvpolyPolySuppDef_64 (p + q) = ∑ a ∈ p.support ∪ q.support, ((p + q).coeff a).natAbs :=
        (coeff_sum_mem_of_mvpoly_poly_lem_74 support_add).symm
    _ ≤ ∑ a ∈ p.support ∪ q.support, ((p.coeff a).natAbs + (q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          rw [show (p + q).coeff a = p.coeff a + q.coeff a by simp]
          exact Int.natAbs_add_le _ _
    _ = mvpolyPolySuppDef_64 p + mvpolyPolySuppDef_64 q := by
        rw [Finset.sum_add_distrib, coeff_sum_mem_of_mvpoly_poly_lem_74 Finset.subset_union_left,
          coeff_sum_mem_of_mvpoly_poly_lem_74 Finset.subset_union_right]

private theorem sum_le_of_mvpoly_poly_lem_22 {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℤ) :
    mvpolyPolySuppDef_64 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_64 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_64]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_108 _ _).trans (Nat.add_le_add_left ih _)

private theorem mvpoly_poly_supp_eq_zero_lem_20 (m : ι →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_64 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [mvpolyPolySuppDef_64, hc]
  · simp [mvpolyPolySuppDef_64, support_monomial, hc]

private theorem supp_coeff_le_of_mvpoly_poly_lem_2 (p q : MvPolynomial ι ℤ) : mvpolyPolySuppDef_64 (p * q) ≤ mvpolyPolySuppDef_64 p * mvpolyPolySuppDef_64 q := by
  have hpq : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp [monomial_mul_monomial]
  rw [hpq]
  calc _ ≤ ∑ a ∈ p.support, mvpolyPolySuppDef_64 (∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b)) :=
        sum_le_of_mvpoly_poly_lem_22 _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, mvpolyPolySuppDef_64 (monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => sum_le_of_mvpoly_poly_lem_22 _ _
    _ = ∑ a ∈ p.support, ∑ b ∈ q.support, (p.coeff a).natAbs * (q.coeff b).natAbs := by
        simp [mvpoly_poly_supp_eq_zero_lem_20, Int.natAbs_mul]
    _ = mvpolyPolySuppDef_64 p * mvpolyPolySuppDef_64 q := by rw [mvpolyPolySuppDef_64, mvpolyPolySuppDef_64, Finset.sum_mul_sum]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g h : ℕ} {q : MvPolynomial ι ℤ} (hq : Bounded2 g q) (hgh : g ≤ h) : Bounded2 h q :=
  ⟨hq.1.trans hgh, hq.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem mvpoly_poly_tot_deg_eq_lem_28 (q : MvPolynomial ι ℤ) : Bounded2 (q.totalDegree + mvpolyPolySuppDef_64 q) q :=
  ⟨Nat.le_add_right _ _, (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))⟩

private theorem mvpoly_poly_tot_deg_eq_lem_20 {g : ℕ} {q : MvPolynomial ι ℤ} (hq : Bounded2 g q) : Bounded2 g (-q) := by
  refine ⟨by rw [totalDegree_neg]; exact hq.1, ?_⟩
  simpa [support_neg] using hq.2

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 {g h : ℕ} {p q : MvPolynomial ι ℤ} (hp : Bounded2 g p) (hq : Bounded2 h q) :
    Bounded2 (g + h + 1) (p + q) := by
  refine ⟨(totalDegree_add p q).trans (max_le (by have := hp.1; omega) (by have := hq.1; omega)), ?_⟩
  have h1 : 2 ^ g ≤ 2 ^ (g + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ h ≤ 2 ^ (g + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (g + h + 1) = 2 ^ (g + h) * 2 := pow_succ _ _
  have := polynomial_rings_le_of_mvpoly_poly_lem_108 p q
  have := hp.2
  have := hq.2
  unfold mvpolyPolySuppDef_64 at *
  omega

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {g h : ℕ} {p q : MvPolynomial ι ℤ} (hp : Bounded2 g p) (hq : Bounded2 h q) :
    Bounded2 (g + h) (p * q) := by
  refine ⟨(totalDegree_mul p q).trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  calc _ = mvpolyPolySuppDef_64 (p * q) := rfl
    _ ≤ mvpolyPolySuppDef_64 p * mvpolyPolySuppDef_64 q := supp_coeff_le_of_mvpoly_poly_lem_2 p q
    _ ≤ 2 ^ g * 2 ^ h := Nat.mul_le_mul hp.2 hq.2
    _ = 2 ^ (g + h) := (pow_add _ _ _).symm

def IsMvpolyPolyAbsIffPred (q : MvPolynomial ι ℤ) : ℕ := sInf {g | Bounded2 g q}

theorem polynomial_rings_iff_of_mvpoly_poly_lem_40 {g : ℕ} {q : MvPolynomial ι ℤ} : IsMvpolyPolyAbsIffPred q ≤ g ↔ Bounded2 g q := by
  refine ⟨fun h => witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.sInf_mem (s := {g | Bounded2 g q}) ⟨_, mvpoly_poly_tot_deg_eq_lem_28 q⟩) h, fun h => Nat.sInf_le h⟩

theorem mvpoly_poly_eq_zero_lem_154 : IsMvpolyPolyAbsIffPred (0 : MvPolynomial ι ℤ) = 0 := by
  refine Nat.le_zero.mp (polynomial_rings_iff_of_mvpoly_poly_lem_40.mpr ⟨by simp, by simp⟩)

theorem mvpoly_poly_supp_eq_zero_lem_14 : IsMvpolyPolyAbsIffPred (1 : MvPolynomial ι ℤ) = 0 := by
  classical
  refine Nat.le_zero.mp (polynomial_rings_iff_of_mvpoly_poly_lem_40.mpr ⟨by simp, ?_⟩)
  rw [← C_1, support_C]
  simp

theorem mvpoly_poly_le_lem_40 (q : MvPolynomial ι ℤ) : IsMvpolyPolyAbsIffPred (-q) = IsMvpolyPolyAbsIffPred q := by
  refine le_antisymm (polynomial_rings_iff_of_mvpoly_poly_lem_40.mpr (mvpoly_poly_tot_deg_eq_lem_20 (polynomial_rings_iff_of_mvpoly_poly_lem_40.mp le_rfl))) ?_
  refine polynomial_rings_iff_of_mvpoly_poly_lem_40.mpr ?_
  simpa using mvpoly_poly_tot_deg_eq_lem_20 (polynomial_rings_iff_of_mvpoly_poly_lem_40.mp (le_refl (IsMvpolyPolyAbsIffPred (-q))))

theorem mvpoly_poly_le_lem_190 (q r : MvPolynomial ι ℤ) : IsMvpolyPolyAbsIffPred (q * r) ≤ IsMvpolyPolyAbsIffPred q + IsMvpolyPolyAbsIffPred r :=
  polynomial_rings_iff_of_mvpoly_poly_lem_40.mpr (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_iff_of_mvpoly_poly_lem_40.mp le_rfl) (polynomial_rings_iff_of_mvpoly_poly_lem_40.mp le_rfl))

theorem mvpoly_poly_le_lem_330 (q r : MvPolynomial ι ℤ) : IsMvpolyPolyAbsIffPred (q + r) ≤ IsMvpolyPolyAbsIffPred q + IsMvpolyPolyAbsIffPred r + 1 :=
  polynomial_rings_iff_of_mvpoly_poly_lem_40.mpr (polynomial_rings_prop_of_mvpoly_poly_lem_1126 (polynomial_rings_iff_of_mvpoly_poly_lem_40.mp le_rfl) (polynomial_rings_iff_of_mvpoly_poly_lem_40.mp le_rfl))

variable (ι) in
def mvpolyPolyDef_364 : IsSubadditiveTensorNorm (MvPolynomial ι ℤ) where
  size := IsMvpolyPolyAbsIffPred
  size_zero := mvpoly_poly_eq_zero_lem_154
  size_one := mvpoly_poly_supp_eq_zero_lem_14
  polynomial_rings_eq_lem_5638 := mvpoly_poly_le_lem_40
  polynomial_rings_eq_lem_6312 := mvpoly_poly_le_lem_190
  convex_measure_prop_of_log_lem_56 := mvpoly_poly_le_lem_330

theorem polynomial_rings_iff_of_mvpoly_poly_lem_112 {g : ℕ} {q : MvPolynomial ι ℤ} : (mvpolyPolyDef_364 ι).size q ≤ g ↔ Bounded2 g q :=
  polynomial_rings_iff_of_mvpoly_poly_lem_40

theorem supp_tot_deg_le_lem_4 (l : ι) : (mvpolyPolyDef_364 ι).size (X l) ≤ 1 := by
  classical
  refine polynomial_rings_iff_of_mvpoly_poly_lem_112.mpr ⟨by rw [totalDegree_X], ?_⟩
  rw [X, support_monomial]
  simp

end Arithmetic2.CurveReduction
