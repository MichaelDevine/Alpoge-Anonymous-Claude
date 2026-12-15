import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

variable {g : ℕ}

private lemma matrix_linear_iff_lem_950 {J a : AbelianHeightsNs14 g ℝ} : a ∈ pp J ↔ a * J + J * a = 0 := by
  simp [pp]

private lemma matrix_linear_eq_lem_13930 (x p q : AbelianHeightsNs14 g ℝ) :
    x * (p * q - q * p) - (p * q - q * p) * x =
      ((x * p - p * x) * q - q * (x * p - p * x)) + (p * (x * q - q * x) - (x * q - q * x) * p) := by
  noncomm_ring

private lemma matrix_linear_prop_of_submodule_lem_40 (P : Submodule ℝ (AbelianHeightsNs14 g ℝ)) (x : AbelianHeightsNs14 g ℝ)
    (h1 : ∀ p ∈ P, x * p - p * x ∈ P ⊔ matrix_linear_exists_lem_284 (P : Set (AbelianHeightsNs14 g ℝ)))
    (h2 : ∀ p ∈ P, ∀ q ∈ P, x * (p * q - q * p) - (p * q - q * p) * x ∈ P ⊔ matrix_linear_exists_lem_284 (P : Set (AbelianHeightsNs14 g ℝ))) :
    PolynomialRingsNs74 x (P ⊔ matrix_linear_exists_lem_284 (P : Set (AbelianHeightsNs14 g ℝ))) := by
  intro a ha
  let D : AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ := LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x
  have hle : P ⊔ matrix_linear_exists_lem_284 (P : Set (AbelianHeightsNs14 g ℝ)) ≤ (P ⊔ matrix_linear_exists_lem_284 (P : Set (AbelianHeightsNs14 g ℝ))).comap D := by
    refine sup_le (fun p hp => by simpa [D] using h1 p hp) (Submodule.span_le.2 ?_)
    rintro _ ⟨p, hp, q, hq, rfl⟩
    simpa [D] using h2 p hp q hq
  simpa [D] using hle ha

private lemma matrix_linear_mem_lem_1266 {J c p : AbelianHeightsNs14 g ℝ} (hc : J * c - c * J = 0) (hp : p ∈ pp J) :
    c * p - p * c ∈ pp J := by
  rw [matrix_linear_iff_lem_950] at hp ⊢
  have e : (c * p - p * c) * J + J * (c * p - p * c) =
      c * (p * J + J * p) - (p * J + J * p) * c + (J * c - c * J) * p + p * (J * c - c * J) := by
    noncomm_ring
  rw [e, hp, hc]
  simp

private lemma matrix_linear_eq_zero_lem_192 {J d p : AbelianHeightsNs14 g ℝ} (hd : d ∈ pp J) (hp : p ∈ pp J) :
    J * (d * p - p * d) - (d * p - p * d) * J = 0 := by
  rw [matrix_linear_iff_lem_950] at hd hp
  have e : J * (d * p - p * d) - (d * p - p * d) * J =
      (d * J + J * d) * p - d * (p * J + J * p) - (p * J + J * p) * d + p * (d * J + J * d) := by
    noncomm_ring
  rw [e, hd, hp]
  simp

private lemma submodule_prop_lem_12 {J c : AbelianHeightsNs14 g ℝ} {L : Submodule ℝ (AbelianHeightsNs14 g ℝ)}
    (hc : J * c - c * J = 0) (prop_fld_2202 : ∀ p ∈ L ⊓ pp J, c * p - p * c ∈ L) :
    PolynomialRingsNs74 c ((L ⊓ pp J) ⊔ matrix_linear_exists_lem_284 ((L ⊓ pp J : Submodule ℝ _) : Set (AbelianHeightsNs14 g ℝ))) := by
  have hP : ∀ p ∈ L ⊓ pp J, c * p - p * c ∈ L ⊓ pp J := fun p hp =>
    ⟨prop_fld_2202 p hp, matrix_linear_mem_lem_1266 hc hp.2⟩
  refine matrix_linear_prop_of_submodule_lem_40 _ c (fun p hp => Submodule.mem_sup_left (hP p hp)) ?_
  intro p hp q hq
  rw [matrix_linear_eq_lem_13930]
  exact Submodule.mem_sup_right (add_mem (Submodule.subset_span ⟨_, hP p hp, q, hq, rfl⟩)
    (Submodule.subset_span ⟨p, hp, _, hP q hq, rfl⟩))

private lemma submodule_prop_lem_14 {J d : AbelianHeightsNs14 g ℝ} {L : Submodule ℝ (AbelianHeightsNs14 g ℝ)}
    (hL : ∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) (hd : d ∈ L ⊓ pp J) :
    PolynomialRingsNs74 d ((L ⊓ pp J) ⊔ matrix_linear_exists_lem_284 ((L ⊓ pp J : Submodule ℝ _) : Set (AbelianHeightsNs14 g ℝ))) := by
  have hP : ∀ p ∈ L ⊓ pp J, ∀ q ∈ L ⊓ pp J,
      (d * p - p * d) * q - q * (d * p - p * d) ∈ L ⊓ pp J := fun p hp q hq =>
    ⟨hL _ (hL d hd.1 p hp.1) q hq.1, matrix_linear_mem_lem_1266 (matrix_linear_eq_zero_lem_192 hd.2 hp.2) hq.2⟩
  refine matrix_linear_prop_of_submodule_lem_40 _ d
    (fun p hp => Submodule.mem_sup_right (Submodule.subset_span ⟨d, hd, p, hp, rfl⟩)) ?_
  intro p hp q hq
  rw [matrix_linear_eq_lem_13930, ← neg_sub ((d * q - q * d) * p)]
  exact Submodule.mem_sup_left (sub_mem (hP p hp q hq) (hP q hq p hp))

theorem matrix_linear_eq_lem_13370 : PolynomialRingsNs1828 := by
  intro g J L matrix_eq_zero_lem_168 hL hN
  constructor
  · exact submodule_prop_lem_12 (sub_self _) (fun p hp => hN p hp.1)
  · intro b hb
    have h1 : J * (J * b) = -b := by rw [← mul_assoc, matrix_eq_zero_lem_168, neg_one_mul]
    have h2 : b * J * J = -b := by rw [mul_assoc, matrix_eq_zero_lem_168, mul_neg_one]
    have h3 : J * b * J * J = -(J * b) := by rw [mul_assoc, matrix_eq_zero_lem_168, mul_neg_one]
    have h4 : J * (J * b * J) = -(b * J) := by
      rw [← mul_assoc, ← mul_assoc, matrix_eq_zero_lem_168, neg_one_mul, neg_mul]
    have h_mem_hyp_3708 : b + J * b * J ∈ L := by
      have e : b + J * b * J = (-2⁻¹ : ℝ) • (J * (J * b - b * J) - (J * b - b * J) * J) := by
        rw [mul_sub, sub_mul, h1, h2, ← mul_assoc]
        module
      rw [e]
      exact L.smul_mem _ (hN _ (hN b hb))
    have h_mem_hyp_4246 : b + J * b * J ∈ L ⊓ pp J := by
      refine ⟨h_mem_hyp_3708, matrix_linear_iff_lem_950.2 ?_⟩
      rw [add_mul, mul_add, h3, h4]
      abel
    have prop_fld_2202 : b - J * b * J ∈ L := by
      have e : b - J * b * J = b + b - (b + J * b * J) := by abel
      rw [e]
      exact sub_mem (add_mem hb hb) h_mem_hyp_3708
    have h_step_hyp_17692 : J * (b - J * b * J) - (b - J * b * J) * J = 0 := by
      rw [mul_sub, sub_mul, h3, h4]
      abel
    have hc := submodule_prop_lem_12 h_step_hyp_17692 (fun p hp => hL _ prop_fld_2202 p hp.1)
    have he := submodule_prop_lem_14 hL h_mem_hyp_4246
    intro a ha
    have e : b * a - a * b = (2⁻¹ : ℝ) • (((b - J * b * J) * a - a * (b - J * b * J)) +
        ((b + J * b * J) * a - a * (b + J * b * J))) := by
      simp only [sub_mul, add_mul, mul_sub, mul_add]
      module
    rw [e]
    exact Submodule.smul_mem _ _ (add_mem (hc a ha) (he a ha))

end MatrixLinearNs2372.MatrixLinearNs1428
