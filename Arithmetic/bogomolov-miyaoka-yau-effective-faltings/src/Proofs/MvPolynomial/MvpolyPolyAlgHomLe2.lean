import Proofs.General.AuxLemmas303
import Proofs.Valuation.ValuationMvpolyPoly6
import Proofs.MvPolynomial.MvpolyPolyRingHom44

noncomputable section

open MvPolynomial Finset

namespace aux_sym_5167.AuxNs5459

namespace MvpolyPolyNs54

theorem aux_le_lem_120 {d : ℕ} (hd : 0 < d) {x ρ : ℝ} (c : ℕ → ℝ) (hρ : 0 ≤ ρ)
    (hc : ∀ r, 0 ≤ c r) (h : x ^ d ≤ ∑ r ∈ range d, c r * ρ ^ (d - r) * x ^ r) :
    x ≤ (1 + ∑ r ∈ range d, c r) * ρ := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hsum : 0 ≤ ∑ r ∈ range d, c r := sum_nonneg fun r _ => hc r
  have h_step_55826 : ρ ≤ x := by nlinarith
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hlt
  have key : ∀ r ∈ range d, c r * ρ ^ (d - r) * x ^ r ≤ c r * ρ * x ^ (d - 1) := by
    intro r hr
    have hr' : r < d := mem_range.mp hr
    obtain ⟨s, hs⟩ : ∃ s, d - r = s + 1 := ⟨d - r - 1, by omega⟩
    have aux_sym_1538 : d - 1 = s + r := by omega
    rw [hs, aux_sym_1538, pow_succ, pow_add, mul_assoc, mul_assoc, mul_assoc]
    gcongr (c r) * ?_
    · exact hc r
    rw [← mul_assoc, mul_comm (ρ ^ s) ρ, mul_assoc]
    gcongr
  have h2 : ∑ r ∈ range d, c r * ρ ^ (d - r) * x ^ r ≤ (∑ r ∈ range d, c r) * ρ * x ^ (d - 1) := by
    rw [sum_mul, sum_mul]
    exact sum_le_sum key
  have h3 : (∑ r ∈ range d, c r) * ρ < x := by nlinarith
  have h4 : (∑ r ∈ range d, c r) * ρ * x ^ (d - 1) < x * x ^ (d - 1) :=
    mul_lt_mul_of_pos_right h3 (pow_pos hx0 _)
  have h5 : x * x ^ (d - 1) = x ^ d := by
    rw [← pow_succ']
    congr 1
    omega
  linarith

variable {k κ : Type} [Field k] [Algebra k ℂ]

def coeffSumDef_11 (H : MvPolynomial κ k) : ℝ := ∑ m ∈ H.support, ‖algebraMap k ℂ (H.coeff m)‖

theorem aux_le_lem_2965 (H : MvPolynomial κ k) : 0 ≤ coeffSumDef_11 H :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem norm_aeval_le_of_mvpoly_lem_4 [Finite κ] {H : MvPolynomial κ k} {e : ℕ} (hH : H.IsHomogeneous e)
    (y : κ → ℂ) {ρ : ℝ} (hy : ∀ j, ‖y j‖ ≤ ρ) : ‖aeval y H‖ ≤ coeffSumDef_11 H * ρ ^ e := by
  have := Fintype.ofFinite κ
  rw [aeval_def, eval₂_eq', coeffSumDef_11, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  have aux_sym_8921 : ∑ i, m i = e := by
    have := hH (mem_support_iff.mp hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp
    · simp
  calc ∏ i, ‖y i ^ m i‖ ≤ ∏ i, ρ ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _
    _ = ρ ^ e := by rw [prod_pow_eq_pow_sum, aux_sym_8921]

end MvpolyPolyNs54

open MvpolyPolyNs54 in
theorem aux_lem_14398 : auxDef_5867 := by
  intro _ k K κ _ _ _ _ _ n ξ t Δ Z F G aux_sym_5944 hdom
  obtain ⟨d, H, hd, hH, heq⟩ := hdom.aux_lem_28684
  set c : ℕ → ℝ := fun r => coeffSumDef_11 (H r)
  refine ⟨((1 + ∑ r ∈ range d, c r)) ^ 2, fun p hp => ?_⟩
  set y : κ → ℂ := fun j => aux_sym_636 (aux_sym_4501 (G j)) p
  set x : ℂ := aux_sym_636 (aux_sym_4501 F) p
  set S : Polynomial (MvPolynomial (Fin n) k) := F ^ d + ∑ r ∈ range d, aeval G (H r) * F ^ r
  have aux_sym_1515 : ringHomDef_45 ξ t S = 0 := by
    have hcomp : ∀ r, ringHomDef_45 ξ t (aeval G (H r)) = aeval (fun j => auxDef_7241 ξ t (G j)) (H r) := by
      intro r
      rw [aeval_def, aeval_def, eval₂_comp_left]
      congr 1
      ext a
      simp [ringHomDef_45]
    simp only [S, map_add, map_sum, map_mul, map_pow, hcomp, eq_of_mvpoly_poly_lem_56]
    exact heq
  have aux_sym_2202 : auxDef_11006 p S = 0 := aux_sym_5944.eq_zero_of_mvpoly_poly_lem_4 aux_sym_1515 hp
  have h_step_55844 : ∀ r, auxDef_11006 p (aeval G (H r)) = aeval y (H r) := by
    intro r
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    · ext a
      simp [auxDef_11006]
    · funext j
      exact eq_of_mvpoly_poly_lem_27 p (G j)
  have h_step_31975 : x ^ d + ∑ r ∈ range d, aeval y (H r) * x ^ r = 0 := by
    simpa only [S, map_add, map_sum, map_mul, map_pow, h_step_55844, eq_of_mvpoly_poly_lem_27] using aux_sym_2202
  set ρ : ℝ := Real.sqrt (aux_sym_1914 y)
  have h_step_22640 : 0 ≤ ρ := Real.sqrt_nonneg _
  have h_step_36865 : 0 ≤ aux_sym_1914 y := sum_nonneg fun _ _ => by positivity
  have hy : ∀ j, ‖y j‖ ≤ ρ := by
    intro j
    apply Real.le_sqrt_of_sq_le
    exact single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun _ _ => by positivity) (mem_univ j)
  have hbound : ‖x‖ ^ d ≤ ∑ r ∈ range d, c r * ρ ^ (d - r) * ‖x‖ ^ r := by
    have : x ^ d = -∑ r ∈ range d, aeval y (H r) * x ^ r := eq_neg_of_add_eq_zero_left h_step_31975
    rw [← norm_pow, this, norm_neg]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    exact norm_aeval_le_of_mvpoly_lem_4 (hH r) y hy
  have aux_sym_5102 := aux_le_lem_120 hd c h_step_22640 (fun r => aux_le_lem_2965 _) hbound
  calc ‖x‖ ^ 2 ≤ ((1 + ∑ r ∈ range d, c r) * ρ) ^ 2 := by gcongr
    _ = (1 + ∑ r ∈ range d, c r) ^ 2 * aux_sym_1914 y := by rw [mul_pow, Real.sq_sqrt h_step_36865]

end aux_sym_5167.AuxNs5459
