import Proofs.WittSubspace.WittSubspaceNs722WittMvpoly16
import Proofs.WittSubspace.WittSubspaceNs738WittEq70Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace ConvexMeasureNs62
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs738

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ} {σ : Type}

theorem witt_prop_of_mvpoly_lem_6 (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0) {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : WittJetPolynomials.LinearRecurrenceNs54 Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Finset σ, WittJetPolynomials.LinearRecurrenceNs54 Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).core_arithmetic_eq_lem_216 (by push_cast; ring)
  have hc : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (mvpoly_poly_tot_deg_le_lem_206 a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_1202 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι) (a : CombinatoricsGraphNs4 dep) :
    Finsupp.weight (fun v => (IsWittSubspaceLePred124 p n T v : ℤ)) a = (Finsupp.weight (IsWittSubspaceLePred124 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end ConvexMeasureNs62

open ConvexMeasureNs62 WittSubspaceNs738 in
theorem witt_subspace_lt_lem_130 : IsWittMvpolyPolyLePred54 := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn h_step_hyp_60028 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (wittSubspaceDef_172 p (fun _ : Fin d => n) K n Finset.univ).F := WittJetPolynomials.mono_mem_lem_14 _
  have h : ev K dep (wittMvpolyDef_16 p n K dep Ξ) R ∈
      (wittSubspaceDef_172 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine witt_subspace_mem_of_mono_supp_lem _ hm (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine coeff_mem_lem_80 (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) (Ξ l)) l
        (witt_prop_of_mvpoly_lem_6 hm (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) zero_le_one (fun i => ?_) (h_step_hyp_60028 l)) (le_refl j)
      simpa using witt_subspace_mem_lem_172 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sum_eq_lem_1752 hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (supp_iff_lem_50.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine supp_iff_lem_50.2 fun a ha => ?_
  have h1 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h a ha
  rw [witt_subspace_eq_lem_1202, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, witt_subspace_eq_lem_370] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722
