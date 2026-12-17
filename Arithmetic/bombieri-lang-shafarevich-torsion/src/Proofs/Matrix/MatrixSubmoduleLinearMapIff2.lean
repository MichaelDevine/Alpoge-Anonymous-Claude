import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet115

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

variable {g : ℕ}

private lemma aux_iff_lem_1539 {J a : AuxNs196 g ℝ} : a ∈ pp J ↔ a * J + J * a = 0 := by
  simp [pp]

private lemma aux_lem_33024 (x p q : AuxNs196 g ℝ) :
    x * (p * q - q * p) - (p * q - q * p) * x =
      ((x * p - p * x) * q - q * (x * p - p * x)) + (p * (x * q - q * x) - (x * q - q * x) * p) := by
  noncomm_ring

private lemma of_submodule_lem_18 (P : Submodule ℝ (AuxNs196 g ℝ)) (x : AuxNs196 g ℝ)
    (h1 : ∀ p ∈ P, x * p - p * x ∈ P ⊔ aux_sym_2134 (P : Set (AuxNs196 g ℝ)))
    (h2 : ∀ p ∈ P, ∀ q ∈ P, x * (p * q - q * p) - (p * q - q * p) * x ∈ P ⊔ aux_sym_2134 (P : Set (AuxNs196 g ℝ))) :
    AuxNs285 x (P ⊔ aux_sym_2134 (P : Set (AuxNs196 g ℝ))) := by
  intro a ha
  let D : AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 g ℝ := LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x
  have hle : P ⊔ aux_sym_2134 (P : Set (AuxNs196 g ℝ)) ≤ (P ⊔ aux_sym_2134 (P : Set (AuxNs196 g ℝ))).comap D := by
    refine sup_le (fun p hp => by simpa [D] using h1 p hp) (Submodule.span_le.2 ?_)
    rintro _ ⟨p, hp, q, hq, rfl⟩
    simpa [D] using h2 p hp q hq
  simpa [D] using hle ha

private lemma aux_mem_lem_1290 {J c p : AuxNs196 g ℝ} (hc : J * c - c * J = 0) (hp : p ∈ pp J) :
    c * p - p * c ∈ pp J := by
  rw [aux_iff_lem_1539] at hp ⊢
  have e : (c * p - p * c) * J + J * (c * p - p * c) =
      c * (p * J + J * p) - (p * J + J * p) * c + (J * c - c * J) * p + p * (J * c - c * J) := by
    noncomm_ring
  rw [e, hp, hc]
  simp

private lemma aux_eq_zero_lem_282 {J d p : AuxNs196 g ℝ} (hd : d ∈ pp J) (hp : p ∈ pp J) :
    J * (d * p - p * d) - (d * p - p * d) * J = 0 := by
  rw [aux_iff_lem_1539] at hd hp
  have e : J * (d * p - p * d) - (d * p - p * d) * J =
      (d * J + J * d) * p - d * (p * J + J * p) - (p * J + J * p) * d + p * (d * J + J * d) := by
    noncomm_ring
  rw [e, hd, hp]
  simp

private lemma submodule_lem_17 {J c : AuxNs196 g ℝ} {L : Submodule ℝ (AuxNs196 g ℝ)}
    (hc : J * c - c * J = 0) (aux_sym_10160 : ∀ p ∈ L ⊓ pp J, c * p - p * c ∈ L) :
    AuxNs285 c ((L ⊓ pp J) ⊔ aux_sym_2134 ((L ⊓ pp J : Submodule ℝ _) : Set (AuxNs196 g ℝ))) := by
  have hP : ∀ p ∈ L ⊓ pp J, c * p - p * c ∈ L ⊓ pp J := fun p hp =>
    ⟨aux_sym_10160 p hp, aux_mem_lem_1290 hc hp.2⟩
  refine of_submodule_lem_18 _ c (fun p hp => Submodule.mem_sup_left (hP p hp)) ?_
  intro p hp q hq
  rw [aux_lem_33024]
  exact Submodule.mem_sup_right (add_mem (Submodule.subset_span ⟨_, hP p hp, q, hq, rfl⟩)
    (Submodule.subset_span ⟨p, hp, _, hP q hq, rfl⟩))

private lemma submodule_lem_20 {J d : AuxNs196 g ℝ} {L : Submodule ℝ (AuxNs196 g ℝ)}
    (hL : ∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) (hd : d ∈ L ⊓ pp J) :
    AuxNs285 d ((L ⊓ pp J) ⊔ aux_sym_2134 ((L ⊓ pp J : Submodule ℝ _) : Set (AuxNs196 g ℝ))) := by
  have hP : ∀ p ∈ L ⊓ pp J, ∀ q ∈ L ⊓ pp J,
      (d * p - p * d) * q - q * (d * p - p * d) ∈ L ⊓ pp J := fun p hp q hq =>
    ⟨hL _ (hL d hd.1 p hp.1) q hq.1, aux_mem_lem_1290 (aux_eq_zero_lem_282 hd.2 hp.2) hq.2⟩
  refine of_submodule_lem_18 _ d
    (fun p hp => Submodule.mem_sup_right (Submodule.subset_span ⟨d, hd, p, hp, rfl⟩)) ?_
  intro p hp q hq
  rw [aux_lem_33024, ← neg_sub ((d * q - q * d) * p)]
  exact Submodule.mem_sup_left (sub_mem (hP p hp q hq) (hP q hq p hp))

theorem aux_lem_31797 : aux_sym_8648 := by
  intro g J L aux_sym_5952 hL hN
  constructor
  · exact submodule_lem_17 (sub_self _) (fun p hp => hN p hp.1)
  · intro b hb
    have h1 : J * (J * b) = -b := by rw [← mul_assoc, aux_sym_5952, neg_one_mul]
    have h2 : b * J * J = -b := by rw [mul_assoc, aux_sym_5952, mul_neg_one]
    have h3 : J * b * J * J = -(J * b) := by rw [mul_assoc, aux_sym_5952, mul_neg_one]
    have h4 : J * (J * b * J) = -(b * J) := by
      rw [← mul_assoc, ← mul_assoc, aux_sym_5952, neg_one_mul, neg_mul]
    have h_step_47537 : b + J * b * J ∈ L := by
      have e : b + J * b * J = (-2⁻¹ : ℝ) • (J * (J * b - b * J) - (J * b - b * J) * J) := by
        rw [mul_sub, sub_mul, h1, h2, ← mul_assoc]
        module
      rw [e]
      exact L.smul_mem _ (hN _ (hN b hb))
    have h_step_54643 : b + J * b * J ∈ L ⊓ pp J := by
      refine ⟨h_step_47537, aux_iff_lem_1539.2 ?_⟩
      rw [add_mul, mul_add, h3, h4]
      abel
    have aux_sym_10160 : b - J * b * J ∈ L := by
      have e : b - J * b * J = b + b - (b + J * b * J) := by abel
      rw [e]
      exact sub_mem (add_mem hb hb) h_step_47537
    have h_step_15598 : J * (b - J * b * J) - (b - J * b * J) * J = 0 := by
      rw [mul_sub, sub_mul, h3, h4]
      abel
    have hc := submodule_lem_17 h_step_15598 (fun p hp => hL _ aux_sym_10160 p hp.1)
    have he := submodule_lem_20 hL h_step_54643
    intro a ha
    have e : b * a - a * b = (2⁻¹ : ℝ) • (((b - J * b * J) * a - a * (b - J * b * J)) +
        ((b + J * b * J) * a - a * (b + J * b * J))) := by
      simp only [sub_mul, add_mul, mul_sub, mul_add]
      module
    rw [e]
    exact Submodule.smul_mem _ _ (add_mem (hc a ha) (he a ha))

end aux_sym_9078.aux_sym_5475
