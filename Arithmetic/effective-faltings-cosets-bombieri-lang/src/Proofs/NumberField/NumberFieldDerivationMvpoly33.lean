module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation24

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2660.aux_sym_335
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.AuxNs890

section Integral
variable {K : Type} [Field K] [CharZero K]

theorem aux_lem_21223 {R R' : Subalgebra ℚ K} (h : R ≤ R') {z : K} (hz : IsIntegral R z) :
    IsIntegral R' z := by
  obtain ⟨p, hp, hpz⟩ := hz
  exact ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, by rw [Polynomial.eval₂_map]; exact hpz⟩

theorem of_subalgebra_lem_53 {R : Subalgebra ℚ K} {r : K} (hr : r ∈ R) : IsIntegral R r :=
  isIntegral_algebraMap (x := (⟨r, hr⟩ : R))

theorem of_poly_lem_3 {R : Subalgebra ℚ K} {p : Polynomial K} (hp : p.Monic) (hc : ∀ n, p.coeff n ∈ R)
    {z : K} (hz : p.eval z = 0) : IsIntegral R z := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap R K) p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  exact ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hz]⟩

theorem of_poly_coeff_lem_5 {R : Subalgebra ℚ K} {p : Polynomial K} (hp : p.Monic) {H : K} (hH : H ∈ R)
    (hc : ∀ n, H * p.coeff n ∈ R) {z : K} (hz : p.eval z = 0) : IsIntegral R (H * z) := by
  refine of_poly_lem_3 ((Polynomial.monic_scaleRoots_iff H).2 hp) (fun n => ?_) ?_
  · rw [Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy n p.natDegree with h | rfl | h
    · obtain ⟨k, hk⟩ : ∃ k, p.natDegree - n = k + 1 := ⟨p.natDegree - n - 1, by omega⟩
      rw [hk, show p.coeff n * H ^ (k + 1) = H * p.coeff n * H ^ k by ring]
      exact mul_mem (hc n) (pow_mem hH k)
    · rw [hp.coeff_natDegree, Nat.sub_self, pow_zero, one_mul]
      exact one_mem R
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_mul]
      exact zero_mem R
  · rw [Polynomial.scaleRoots_eval_mul, hz, mul_zero]

end Integral

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

theorem poly_eval_mem_lem_2 (p : Polynomial K) (x : K) : D (p.eval x) =
    ∑ n ∈ Finset.range (p.natDegree + 1), D (p.coeff n) * x ^ n + p.derivative.eval x * D x := by
  rw [Polynomial.eval_eq_sum_range (p := p), Polynomial.derivative_eval,
    Polynomial.sum_over_range _ (fun n => by simp), map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem aux_eq_lem_265 {u v : K} (hu : u ≠ 0) (aux_sym_6589 : v ≠ 0) : D (u * v) / (u * v) = D u / u + D v / v := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem aux_eq_lem_262 {u : K} (hu : u ≠ 0) : D u⁻¹ / u⁻¹ = -(D u / u) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

end Deriv

section Root
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

theorem of_poly_subalgebra_lem_2 (h_step_52772 : derivationSubalgebraDef_6 fun _ _ _ _ => True) {R : Subalgebra ℚ K} (hfg : R.FG)
    (hR : ∀ r ∈ R, IsIntegral R (D r)) {p q : Polynomial K} (hp : p.Monic) (hq : q.Monic)
    (hA : ∀ a, a ∈ p.coeffs ∨ a ∈ q.coeffs → (a ∈ R ∨ a⁻¹ ∈ R) ∧ IsIntegral R (D a / a)) {x : K} (hx : x ≠ 0)
    (hpx : p.eval x = 0) (hd : p.derivative.eval x ≠ 0) (h_step_14307 : q.eval (x * p.derivative.eval x)⁻¹ = 0) :
    IsIntegral R (D x / x) := by
  classical
  set A := p.coeffs ∪ q.coeffs
  replace hA : ∀ a ∈ A, (a ∈ R ∨ a⁻¹ ∈ R) ∧ IsIntegral R (D a / a) := fun a ha => hA a (Finset.mem_union.1 ha)
  have h_step_37854 : ∀ a ∈ A, a ≠ 0 := by
    intro a ha
    rcases Finset.mem_union.1 ha with h | h <;>
    · obtain ⟨n, hn, rfl⟩ := Polynomial.mem_coeffs_iff.1 h
      exact Polynomial.mem_support_iff.1 hn
  set h : K → K := fun a => if a ∈ R then 1 else a⁻¹
  have hh : ∀ a ∈ A, h a ∈ R ∧ h a ≠ 0 ∧ IsIntegral R (D (h a) / h a) ∧ h a * a ∈ R := by
    intro a ha
    by_cases h_step_19706 : a ∈ R
    · rw [show h a = 1 by simp [h, h_step_19706], D.map_one_eq_zero, zero_div, one_mul]
      exact ⟨one_mem R, one_ne_zero, isIntegral_zero, h_step_19706⟩
    · rw [show h a = a⁻¹ by simp [h, h_step_19706]]
      refine ⟨(hA a ha).1.resolve_left h_step_19706, inv_ne_zero (h_step_37854 a ha), ?_, ?_⟩
      · rw [aux_eq_lem_262 D (h_step_37854 a ha)]
        exact (hA a ha).2.neg
      · rw [inv_mul_cancel₀ (h_step_37854 a ha)]
        exact one_mem R
  set H := ∏ a ∈ A, h a
  have h_step_51876 : H ∈ R := prod_mem fun a ha => (hh a ha).1
  have h_step_8519 : H ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha => (hh a ha).2.1
  have h_step_44809 : IsIntegral R (D H / H) :=
    (Finset.prod_induction h (fun u => u ≠ 0 ∧ IsIntegral R (D u / u))
      (fun u v hu aux_sym_6589 => ⟨mul_ne_zero hu.1 aux_sym_6589.1, by rw [aux_eq_lem_265 D hu.1 aux_sym_6589.1]; exact hu.2.add aux_sym_6589.2⟩)
      ⟨one_ne_zero, by rw [D.map_one_eq_zero, zero_div]; exact isIntegral_zero⟩
      fun a ha => ⟨(hh a ha).2.1, (hh a ha).2.2.1⟩).2
  have h_step_35348 : ∀ a ∈ A, H * a ∈ R := fun a ha => by
    rw [show H = ∏ b ∈ A, h b from rfl, ← Finset.mul_prod_erase A h ha, mul_right_comm]
    exact mul_mem (hh a ha).2.2.2 (prod_mem fun b hb => (hh b (Finset.mem_of_mem_erase hb)).1)
  have h_step_36023 : ∀ r : Polynomial K, r.coeffs ⊆ A → ∀ n, H * r.coeff n ∈ R ∧ IsIntegral R (H * D (r.coeff n)) := by
    intro r hr n
    by_cases h0 : r.coeff n = 0
    · rw [h0, mul_zero, map_zero, mul_zero]
      exact ⟨zero_mem R, isIntegral_zero⟩
    · have ha := hr (Polynomial.coeff_mem_coeffs h0)
      refine ⟨h_step_35348 _ ha, ?_⟩
      rw [show H * D (r.coeff n) = H * r.coeff n * (D (r.coeff n) / r.coeff n) by field_simp]
      exact (of_subalgebra_lem_53 (h_step_35348 _ ha)).mul (hA _ ha).2
  have hp' := h_step_36023 p Finset.subset_union_left
  have h_step_39941 : IsIntegral R (H * x) := of_poly_coeff_lem_5 hp h_step_51876 (fun n => (hp' n).1) hpx
  have h_step_53716 : IsIntegral R (H * (x * p.derivative.eval x)⁻¹) :=
    of_poly_coeff_lem_5 hq h_step_51876 (fun n => (h_step_36023 q Finset.subset_union_right n).1) h_step_14307
  have hsum := poly_eval_mem_lem_2 D p x
  rw [hpx, map_zero] at hsum
  set d := p.natDegree
  have key : H ^ (d + 2) * (D x / x) = -∑ n ∈ Finset.range (d + 1),
      H * D (p.coeff n) * (H * x) ^ n * (H * (x * p.derivative.eval x)⁻¹) * H ^ (d - n) := by
    have e : D x / x = -(∑ n ∈ Finset.range (d + 1), D (p.coeff n) * x ^ n) * (x * p.derivative.eval x)⁻¹ := by
      have hP : p.derivative.eval x * D x = -∑ n ∈ Finset.range (d + 1), D (p.coeff n) * x ^ n := by
        linear_combination -hsum
      rw [← hP]
      field_simp
    rw [e, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum, neg_inj]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    rw [show d + 2 = n + 2 + (d - n) by omega]
    ring
  have hint : IsIntegral R (H ^ (d + 2) * (D x / x)) := by
    rw [key]
    exact (IsIntegral.sum _ fun n _ =>
      ((((hp' n).2.mul (h_step_39941.pow n)).mul h_step_53716).mul ((of_subalgebra_lem_53 h_step_51876).pow _))).neg
  have halg : IsAlgebraic R x := IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero h_step_8519)
    (by exact isAlgebraic_algebraMap (⟨H, h_step_51876⟩ : R)) h_step_39941.isAlgebraic
  exact h_step_52772 K R D H x (d + 2) trivial hfg hR h_step_51876 h_step_8519 h_step_44809 halg hint

end Root

end aux_sym_5167.AuxNs2660.aux_sym_335
