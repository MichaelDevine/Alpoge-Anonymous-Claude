import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart2
import Proofs.WittSubspace.PolynomialRingsNs1992IdealLe74

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private theorem supp_mem_of_mvpoly_poly_lem_10 {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem polynomial_rings_le_of_prime_lem_10 {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : ConvexMeasureNs106 (primeDef_54 r n)} (core_arithmetic_eq_lem_15176 : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * val_iff_lem_160 p v ≤ val_iff_lem_160 p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [val_iff_lem_160, primeDef_54, core_arithmetic_eq_lem_15176, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem polynomial_rings_le_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : ConvexMeasureNs106 (primeDef_54 r n)} {a : CombinatoricsGraphNs4 (primeDef_54 r n)}
    (ha : a y ≠ 0) : val_iff_lem_160 p y ≤ deg_ne_lem p 1 a := by
  have h := witt_subspace_le_lem_1044 (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, PolynomialRingsNs1992.polynomial_rings_eq_lem_1690] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := PolynomialRingsNs1992.witt_subspace_le_lem_214 (p := p) (a.erase y)
  have h3 := witt_subspace_le_lem_354 (p := p) y
  nlinarith

theorem polynomial_rings_eq_lem_814 : IsPolynomialRingsEqPred310 := by
  intro deriv_sum_eq_of_coeff_lem dvd two ext pow h_step_hyp_62628 h_step_hyp_54556 matrix_eq_lem_630 p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ h_le_hyp_10204 he hp h_step_hyp_35970
  classical
  by_contra hnot
  let M : Submonoid (CoreArithmeticNs16 K (primeDef_54 r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (IsIdealSuppAbsExistsPred p (c + 2 * δ) Q : Set (CoreArithmeticNs16 K (primeDef_54 r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx h_step_hyp_48178 => hnot ⟨x, hx, h_step_hyp_48178.2, h_step_hyp_48178.1⟩
  obtain ⟨q, hq, h_le_hyp_14648, h_dvd_hyp_212⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 h_dvd_hyp_212 hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, h_step_hyp_14068, hRS, h_step_hyp_28772, h_deg_hyp_20⟩ := pow p K r m S Q c γ δ e hS hQ hδ h_le_hyp_10204 he h_step_hyp_35970
  have h_step_hyp_15776 : IsIdealPrimePropPred p q (ρ * δ) R := by
    refine h_step_hyp_62628 p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ h_step_hyp_28772
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact h_le_hyp_14648
  have h_step_hyp_35234 : R ∈ IsSubmoduleAbsLePred p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have artin_galois_eq_lem_4406 : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have h_le_hyp_480 : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast artin_galois_eq_lem_4406
    exact supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h_deg_hyp_20 a ha).trans h_le_hyp_480
  obtain ⟨F, h_irred_hyp_84, h_step_hyp_46990, h_step_hyp_5102⟩ := h_step_hyp_54556 p K r (m + 1) q R (ρ * δ) hq h_step_hyp_14068 h_step_hyp_35234 h_step_hyp_15776
  have hF0 : F ≠ 0 := h_irred_hyp_84.ne_zero
  have h_mem_hyp_3848 : F ∈ supported K S := dvd _ K S F R h_step_hyp_14068 hRS h_step_hyp_46990
  have coeff_ne_zero_of_val_lem : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_mem_hyp_926 : F ∈ q := by
    obtain ⟨a, ha⟩ := coeff_ne_zero_of_val_lem
    have h := h_step_hyp_5102 a ha 0 (by
      rw [PolynomialRingsNs1992.prime_supp_sum_eq_zero_lem]
      exact div_nonneg (PolynomialRingsNs1992.witt_subspace_le_lem_214 a) hp0.le)
    rwa [witt_subspace_eq_lem_1384, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F h_mem_hyp_926 (supp_mem_of_mvpoly_poly_lem_10 h_mem_hyp_3848 h))
  obtain ⟨v, abs_sum_le_lem_246, h_ne_zero_hyp_1506⟩ := matrix_eq_lem_630 p K r (m + 1) F h_irred_hyp_84
  set G := D p K (Finsupp.single v 1) F with hG
  have h_step_hyp_42908 : deg_ne_lem p 1 (Finsupp.single v 1) = val_iff_lem_160 p v := by
    rw [PolynomialRingsNs1992.polynomial_rings_eq_lem_1690, Nat.cast_one, one_mul]
  have h_card_hyp_48 : G ∈ q := by
    refine h_step_hyp_5102 a ha _ ?_
    rw [h_step_hyp_42908, le_div_iff₀ hp0, mul_comm]
    exact (polynomial_rings_le_of_prime_lem_10 abs_sum_le_lem_246 hy).trans (polynomial_rings_le_of_prime_lem_8 hay)
  have h_step_hyp_45194 : G ∈ supported K S := deriv_sum_eq_of_coeff_lem p K r (m + 1) S hS _ F h_mem_hyp_3848
  have h_le_hyp_14450 : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' coeff_ne_zero_of_val_lem (deg_ne_lem p 1)
    have h_le_hyp_6994 : F ∈ IsSubmoduleAbsLePred p _ K 1 (F.support.sup' coeff_ne_zero_of_val_lem (deg_ne_lem p 1)) :=
      supp_iff_lem_50.2 fun b hb => Finset.le_sup' (deg_ne_lem p 1) hb
    have h_le_hyp_14222 := witt_subspace_mem_lem_516 (Finsupp.single v 1) h_le_hyp_6994
    have h_ne_zero_hyp_280 : H ≠ 0 := by
      rintro rfl
      exact h_ne_zero_hyp_1506 (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h_ne_zero_hyp_280)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * val_iff_lem_160 p u) F H a₁ ha₁ b hb).2
    change deg_ne_lem p 1 a₁ + deg_ne_lem p 1 b ≤ deg_ne_lem p 1 d at hle
    rw [← hH] at hd
    have h_le_hyp_7622 := supp_iff_lem_50.1 h_le_hyp_14222 d hd
    rw [h_step_hyp_42908, ht] at h_le_hyp_7622
    have := PolynomialRingsNs1992.witt_subspace_le_lem_214 (p := p) b
    have := witt_subspace_le_lem_354 (p := p) v
    linarith
  obtain ⟨H, h_step_hyp_55026, h_ne_zero_hyp_280, h_step_hyp_10084⟩ := two _ K S y F G h_irred_hyp_84 h_mem_hyp_3848 h_step_hyp_45194 h_le_hyp_14450
  have h_le_hyp_4384 : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨h_mem_hyp_926, h_card_hyp_48⟩)) h_step_hyp_55026
  exact h_ne_zero_hyp_280 (hout H h_le_hyp_4384 h_step_hyp_10084)

end Arithmetic2.PolynomialRingsNs1992
