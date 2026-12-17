import Proofs.Norm.NormListExists

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t]
local notation "A" => aux_sym_3833 K t
local notation "T" => aux_decl_268 K t

variable {C : aux_sym_190 K t} {μ φ a δ : aux_sym_3833 K t}
namespace AuxStruct196

theorem aux_lem_32658 (N : AuxStruct196 C μ φ a δ) : C.z ^ 4 - 1 =
    μ ^ 4 * (μ ^ 5 * φ ^ 16 * a + 3 * μ ^ 2 * φ ^ 8 * a ^ 2 + μ ^ 7 * φ ^ 16 * a ^ 3 + a ^ 4 : aux_sym_3833 K t) := by
  rw [N.hz]
  linear_combination (μ * a * (2 + μ ^ 4 * φ ^ 8) + 3 * μ ^ 2 * a ^ 2 + μ ^ 3 * a ^ 3 * (2 + μ ^ 4 * φ ^ 8)) * N.two

theorem aux_sym_3644 (N : AuxStruct196 C μ φ a δ) : ∃ r, C.x ^ 4 + 1 - T ^ 4 - C.z ^ 4 = μ ^ 4 * φ ^ 4 * (δ ^ 4 + φ ^ 4 * μ ^ 2 * r) := by
  obtain ⟨r, hr⟩ := aux_exists_lem_12 μ (φ ^ 8) a (φ * δ) T N.two
  rw [← N.hz, ← N.hx] at hr
  exact ⟨r, by linear_combination hr + μ ^ 2 * r * N.two⟩

theorem aux_sym_11019 (N : AuxStruct196 C μ φ a δ) (k₀ : A) :
    aux_sym_6 (aux_sym_6713 C.x C.z * C.p - k₀ * (T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5) - (T ^ 7 * -(T * C.p) + C.p)) ≤
      max (aux_sym_6 (μ ^ 8 * φ ^ 4)) (aux_sym_6 (C.p - k₀ * C.x * C.z)) := by
  obtain ⟨r, he⟩ := N.aux_sym_3644
  have hP := N.aux_lem_32658
  have e1 : aux_sym_6713 C.x C.z * C.p - k₀ * (T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5) - (T ^ 7 * -(T * C.p) + C.p) =
      μ ^ 8 * φ ^ 4 * ((δ ^ 4 + φ ^ 4 * μ ^ 2 * r) *
        (μ ^ 5 * φ ^ 16 * a + 3 * μ ^ 2 * φ ^ 8 * a ^ 2 + μ ^ 7 * φ ^ 16 * a ^ 3 + a ^ 4) * C.p) +
      (C.x ^ 4 * T ^ 4 - C.z ^ 4) * (C.p - k₀ * C.x * C.z) := by
    unfold aux_sym_6713
    linear_combination (C.z ^ 4 - 1) * C.p * he + μ ^ 4 * φ ^ 4 * (δ ^ 4 + φ ^ 4 * μ ^ 2 * r) * C.p * hP
  rw [e1]
  exact aux_lem_11114 ((aux_le_lem_6500 _ _).trans (le_max_left _ _)) ((aux_le_lem_6008 _ _).trans (le_max_right _ _))
end AuxStruct196

end aux_sym_5167.AuxNs1900
