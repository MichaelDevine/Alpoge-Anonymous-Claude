module
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.PolynomialRings.PolynomialRingsSubstitutSubstitutionPolynomialRingsE
public import Proofs.LinearRecurrence.PolynomialRingsNs10PolyMatrixCoeff
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open MvPolynomial Arithmetic2.V.WittSubspaceNs60 Arithmetic2.V.WittSubspaceNs60.PolynomialRingsSubstitutionNs
open PolynomialRingsNs10.LinearRecurrenceNs88 (polynomial_rings_prop_of_mvpoly_poly_lem_1126 polynomial_rings_prop_of_mvpoly_poly_lem_300 witt_subspace_prop_of_mvpoly_poly_lem_190)
open CoreArithmeticNs3310.WittSubspaceNs218 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 mvpoly_poly_tot_deg_eq_lem_20)

namespace PolynomialRingsNs1166

abbrev DegStruct8 (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (DegStruct8 σ κ) := (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (DegStruct8 σ κ) := Fintype.ofFinite _

theorem card_le_lem_500 (σ : Type) [Fintype σ] (κ : ℕ) :
    Fintype.card (DegStruct8 σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective
    (fun b : DegStruct8 σ κ => fun s : σ =>
      (⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩ : Fin (κ + 1)))
    (fun b b' h => Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s)))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

theorem polynomial_rings_prop_lem_1102 {τ : Type} (s : τ →₀ ℕ) : Bounded2 s.degree (monomial s (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial s one_ne_zero).trans_le (le_of_eq rfl), ?_⟩
  simpa [support_monomial] using Nat.one_le_two_pow

theorem mvpoly_poly_inj_le_lem_8 {τ : Type} (i : τ) : Bounded2 1 (X i : MvPolynomial τ ℤ) := by
  have h := polynomial_rings_prop_lem_1102 (Finsupp.single i 1)
  rw [Finsupp.degree_single] at h
  exact h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_916 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_1126 hP (mvpoly_poly_tot_deg_eq_lem_20 hQ)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_688 {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (a E g : ℕ) (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hden : Bounded2 g den)
    (hnum : ∀ l, Bounded2 g (num l)) (ha : a ≤ g) (hE : E ≤ g) (h_step_hyp_18768 : ∀ i, (mon i).degree ≤ g)
    (q : β ⊕ Bool ⊕ μ × μ) : Bounded2 (2 * g + 4) (mvpolyPolyAbsDef_70 den num e u a E mon q) := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvpolyPolyAbsDef_70]
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ hden) (mvpoly_poly_inj_le_lem_8 _))
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (hnum l))))
  · cases b
    · simp only [mvpolyPolyAbsDef_70]
      exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 ≤ 1 + g) (mvpoly_poly_inj_le_lem_8 _))
        (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 _) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ hden)))
    · simp only [mvpolyPolyAbsDef_70]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hm := polynomial_rings_prop_lem_1102 ((Finsupp.single (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ MvpolyPolyAbsStruct α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 ≤ 2 * g + 3) (mvpoly_poly_inj_le_lem_8 _))
        (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [mvpolyPolyAbsDef_70]
    have h1 := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ MvpolyPolyAbsStruct α β μ))
      (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (polynomial_rings_prop_lem_1102 (mon i)))
    have h2 := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ MvpolyPolyAbsStruct α β μ))
      (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ MvpolyPolyAbsStruct α β μ))
    have h3 := polynomial_rings_prop_of_mvpoly_poly_lem_1126 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by have := h_step_hyp_18768 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 + 1 ≤ g + 1) h2)
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 ≤ g + 1 + 1) (mvpoly_poly_inj_le_lem_8 _)) h3)

section WittSubspaceNs138
variable {G : ℕ → ℕ} {b i j x y : ℕ}

theorem polynomial_rings_le_lem_266 (h : CoreArithmeticNs3170 G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.log_le_lem_14 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem polynomial_rings_le_lem_98 (h : CoreArithmeticNs3170 G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.tensor_liouville_le_lem_8 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem polynomial_rings_le_lem_1434 (h : CoreArithmeticNs3170 G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.artin_galois_le_of_nat_deg_lem (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem sum_le_lem_240 (h : CoreArithmeticNs3170 G) (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := h.abelian_heights_le_lem_2 hx

end WittSubspaceNs138

theorem sum_le_lem_1278 (A W r : ℝ) (d B Q : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j)
    (hB : A ≤ r / 4 * B) (hQ : W * d ≤ r / 4 * ((Q : ℝ) - 1)) (j : ℕ) :
    A + W * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j := by
  simp only [hΓ]
  have h_eq_hyp_9550 : (∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := Finset.sum_nonneg fun i _ => by positivity
  push_cast
  rw [← Finset.mul_sum]
  have h_le_hyp_10496 : (0 : ℝ) ≤ B := by positivity
  have hX : 0 ≤ (B : ℝ) * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := by positivity
  calc A + W * d * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i)
      ≤ r / 4 * B + r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) := by
        have := mul_le_mul_of_nonneg_right hQ hX
        linarith
    _ = r / 4 * (B * (Q : ℝ) ^ j) := by
        rw [show r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) =
          r / 4 * B * ((∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1)) by ring, h_eq_hyp_9550]
        ring

theorem sum_le_lem_78 (B Q d : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j) (hQ : 1 ≤ Q) :
    ∑ j ∈ Finset.range d, Γ j ≤ d * (B * Q ^ d) := by
  calc ∑ j ∈ Finset.range d, Γ j ≤ ∑ j ∈ Finset.range d, B * Q ^ d :=
        Finset.sum_le_sum fun j hj => by
          rw [hΓ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ (Finset.mem_range.mp hj).le)
    _ = d * (B * Q ^ d) := by simp

theorem abs_le_lem_1320 {c x y : ℝ} (hx : 1 ≤ c * x) (hy : 1 ≤ c * y) : 1 ≤ c * min x y := by
  rcases min_cases x y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption

theorem polynomial_rings_le_lem_524 {b g C E d N G : ℕ} {r ρ' : ℝ} (f1 : 1 ≤ b) (f2 : g * (4 * (C + 1)) ≤ b)
    (linear_recurrence_eq_lem_228 : 8 * E * d ^ 2 + 1 ≤ b) (linear_recurrence_eq_lem_836 : G * (N + 1) ≤ b) (hr : 1 ≤ g * r) (hr0 : 0 < r) (h_le_hyp_10960 : 1 ≤ G * ρ')
    (h_lt_hyp_2194 : 0 < ρ') :
    1 ≤ (b : ℝ) * min (min 1 (r / (4 * (C + 1)))) (min (1 / (8 * E * d ^ 2 + 1)) (ρ' / (N + 1))) := by
  refine abs_le_lem_1320 (abs_le_lem_1320 ?_ ?_) (abs_le_lem_1320 ?_ ?_)
  · have : (1 : ℝ) ≤ b := by exact_mod_cast f1
    linarith
  · have h2 : (g : ℝ) * (4 * (C + 1)) ≤ b := by exact_mod_cast f2
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h2 hr0.le
    have h4 := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 4 * (C + 1))
    linarith
  · rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast linear_recurrence_eq_lem_228
  · have h2 : (G : ℝ) * (N + 1) ≤ b := by exact_mod_cast linear_recurrence_eq_lem_836
    rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
    have h5 := mul_le_mul_of_nonneg_right h2 h_lt_hyp_2194.le
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h_le_hyp_10960 (by positivity : (0 : ℝ) ≤ N + 1)
    linarith

end PolynomialRingsNs1166

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
