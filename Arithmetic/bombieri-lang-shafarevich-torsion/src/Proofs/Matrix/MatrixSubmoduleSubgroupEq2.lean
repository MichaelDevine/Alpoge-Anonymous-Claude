import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem aux_sym_2869 (A B : AuxNs196 g ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem aux_eq_lem_9282 : aux_sym_345 (1 : AuxNs196 g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem aux_eq_lem_16203 (hL2 : AuxNs459) (γ δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (γ * δ).1 τ = aux_sym_47 γ.1 (aux_sym_47 δ.1 τ) := by
  obtain ⟨hact, aux_sym_2720, -, hQ⟩ := hL2 g
  simp only [hact]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, aux_sym_2869]
  exact ((hQ _ (aux_sym_2720 δ).1).2 τ hτ).2.2 _ (aux_sym_2720 γ).1

private theorem aux_eq_lem_2299 (hL2 : AuxNs459) (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  obtain ⟨hact, -, aux_sym_3753, -⟩ := hL2 g
  rw [hact, show (1 : aux_sym_5458 g).1 = 1 from rfl, aux_eq_lem_9282]
  exact (aux_sym_3753 τ).1

private theorem aux_subset_lem_64 {Γ : Subgroup (aux_sym_5458 g)} {X Y : Set (aux_sym_3628 g)} (h : X ⊆ Y) : aux_sym_1032 Γ X ⊆ aux_sym_1032 Γ Y :=
  fun _ ⟨s, hs, x, hx, e⟩ => ⟨s, hs, x, h hx, e⟩

private theorem eq_of_subgroup_lem_20 (hL2 : AuxNs459) {Γ : Subgroup (aux_sym_5458 g)} (hΓ : Γ.Normal) (γ : aux_sym_5458 g)
    {X : Set (aux_sym_3628 g)} (hX : X ⊆ aux_sym_5808 g) : aux_sym_47 γ.1 '' aux_sym_1032 Γ X = aux_sym_1032 Γ (aux_sym_47 γ.1 '' X) := by
  ext τ
  constructor
  · rintro ⟨_, ⟨s, hs, x, hx, rfl⟩, rfl⟩
    refine ⟨γ * s * γ⁻¹, hΓ.conj_mem s hs γ, aux_sym_47 γ.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← aux_eq_lem_16203 hL2 γ s (hX hx), ← aux_eq_lem_16203 hL2 (γ * s * γ⁻¹) γ (hX hx),
      inv_mul_cancel_right]
  · rintro ⟨s, hs, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨aux_sym_47 (γ⁻¹ * s * γ).1 x, ⟨γ⁻¹ * s * γ, by simpa using hΓ.conj_mem s hs γ⁻¹, x, hx, rfl⟩, ?_⟩
    rw [← aux_eq_lem_16203 hL2 γ _ (hX hx), ← aux_eq_lem_16203 hL2 s γ (hX hx),
      show γ * (γ⁻¹ * s * γ) = s * γ by group]

private theorem eq_of_subgroup_lem_40 (hL2 : AuxNs459) {Γ : Subgroup (aux_sym_5458 g)} {s : aux_sym_5458 g} (hs : s ∈ Γ)
    {X : Set (aux_sym_3628 g)} (hX : X ⊆ aux_sym_5808 g) : aux_sym_1032 Γ (aux_sym_47 s.1 '' X) = aux_sym_1032 Γ X := by
  ext τ
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨t * s, Γ.mul_mem ht hs, x, hx, (aux_eq_lem_16203 hL2 t s (hX hx)).symm⟩
  · rintro ⟨t, ht, x, hx, rfl⟩
    refine ⟨t * s⁻¹, Γ.mul_mem ht (Γ.inv_mem hs), aux_sym_47 s.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← aux_eq_lem_16203 hL2 _ _ (hX hx), inv_mul_cancel_right]

private theorem aux_subset_lem_42 (𝔥 : Lie g) : aux_sym_108 𝔥 ⊆ aux_sym_5808 g := fun _ hx => hx.1

private theorem aux_le_lem_2113 {𝔥 h_step_36266 : Lie g} (h : 𝔥 ≤ h_step_36266) : aux_sym_4713 𝔥 ≤ aux_sym_4713 h_step_36266 :=
  Submodule.span_mono (Set.image_mono fun _ hx => h hx)

private theorem aux_subset_lem_56 {𝔥 h_step_36266 : Lie g} (h : 𝔥 ≤ h_step_36266) : aux_sym_108 𝔥 ⊆ aux_sym_108 h_step_36266 :=
  fun _ ⟨hτ, J, aux_sym_5952, hc⟩ => ⟨hτ, J, aux_le_lem_2113 h aux_sym_5952, hc⟩

private theorem iff_of_subgroup_lem_12 {Γ : Subgroup (aux_sym_5458 g)} {S : Set (aux_sym_3628 g)} :
    AuxNs5216 Γ S ↔ ∃ 𝔥 : Lie g, (aux_sym_108 𝔥).Nonempty ∧ S = aux_sym_1032 Γ (aux_sym_108 𝔥) :=
  Iff.rfl

private theorem aux_eq_lem_1617 (hL2 : AuxNs459) (aux_sym_7102 : AuxNs5361) (aux_sym_9280 : aux_sym_11004) (γ : aux_sym_5458 g) {𝔥 : Lie g}
    {τ : aux_sym_3628 g} (h : aux_sym_7570 𝔥 τ) : ∃ h_step_36266 : Lie g, aux_sym_7570 h_step_36266 (aux_sym_47 γ.1 τ) ∧ aux_sym_47 γ.1 '' aux_sym_108 𝔥 = aux_sym_108 h_step_36266 ∧
      ∀ N, AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N → AuxNs313 (h_step_36266 : Set (AuxNs196 g ℚ)) N := by
  obtain ⟨hact, aux_sym_2720, -, -⟩ := hL2 g
  obtain ⟨hcj, -, hT⟩ := aux_sym_9280 g _ (aux_sym_2720 γ).1
  obtain ⟨h_step_36266, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hT'⟩ := hT 𝔥 h_step_36266 h'
  obtain ⟨-, -, hadm, hws, -⟩ := hT' τ h.1
  have e : aux_sym_47 γ.1 = complexDef_601 (aux_sym_345 γ.1) := funext (hact γ.1)
  rw [e]
  refine ⟨h_step_36266, hadm h, ?_, hden γ rfl⟩
  rw [((aux_sym_7102 g τ).2.1 𝔥 h).2.1, ((aux_sym_7102 g _).2.1 h_step_36266 (hadm h)).2.1, hws]

private theorem eq_of_subgroup_lem_6 (hL2 : AuxNs459) (aux_sym_7102 : AuxNs5361) (aux_sym_9280 : aux_sym_11004) {Γ : Subgroup (aux_sym_5458 g)}
    {𝔥 : Lie g} {τ₀ p : aux_sym_3628 g} (h : aux_sym_7570 𝔥 τ₀) (hp : p ∈ aux_sym_1032 Γ (aux_sym_108 𝔥)) :
    ∃ h_step_36266 : Lie g, aux_sym_7570 h_step_36266 p ∧ aux_sym_1032 Γ (aux_sym_108 𝔥) = aux_sym_1032 Γ (aux_sym_108 h_step_36266) ∧
      ∀ N, AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N → AuxNs313 (h_step_36266 : Set (AuxNs196 g ℚ)) N := by
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨h_step_36266, h', h_step_5657, hden⟩ :=
    aux_eq_lem_1617 hL2 aux_sym_7102 aux_sym_9280 s ((((aux_sym_7102 g τ₀).2.1 𝔥 h).2.2.2.1 τ).1 hτ)
  refine ⟨h_step_36266, h', ?_, hden⟩
  rw [← h_step_5657, eq_of_subgroup_lem_40 hL2 hs (aux_subset_lem_42 𝔥)]

private theorem eq_of_subgroup_lem_37 (hL2 : AuxNs459) (aux_sym_7102 : AuxNs5361) (aux_sym_9280 : aux_sym_11004) {Γ : Subgroup (aux_sym_5458 g)}
    {S : Set (aux_sym_3628 g)} (hS : AuxNs5216 Γ S) {p : aux_sym_3628 g} (hp : p ∈ S) :
    ∃ 𝔥 : Lie g, aux_sym_7570 𝔥 p ∧ S = aux_sym_1032 Γ (aux_sym_108 𝔥) := by
  obtain ⟨𝔥, -, rfl⟩ := iff_of_subgroup_lem_12.1 hS
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨h_step_11544, h₁, e⟩ := (aux_sym_7102 g τ).1 𝔥 hτ
  obtain ⟨h_step_36266, h', he, -⟩ := eq_of_subgroup_lem_6 hL2 aux_sym_7102 aux_sym_9280 (Γ := Γ) h₁
    ⟨s, hs, τ, by rw [e]; exact hτ, rfl⟩
  exact ⟨h_step_36266, h', by rw [← he, e]⟩

end aux_sym_9078

open aux_sym_9078 in
theorem aux_sym_9078.AuxNs2023.aux_lem_1700 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_1764 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5361 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.aux_sym_10 → aux_sym_9078.auxDef_11124 → aux_sym_9078.auxDef_4846 := by
  intro hL2 aux_sym_2854 aux_sym_9456 aux_sym_7102 aux_sym_9280 hA2 h_step_54482 g M 𝒯 hl
  have hΓ : (aux_sym_472 g M).Normal := (hA2 g M 𝒯 hl).2.1
  have h_step_37956 : auxDef_7296 g M := (h_step_54482 g M 𝒯 hl).1
  have hdom : ∀ {𝔥 : Lie g} {τ : aux_sym_3628 g}, aux_sym_7570 𝔥 τ → aux_sym_108 𝔥 = aux_sym_179 𝔥 τ :=
    fun h => ((aux_sym_7102 g _).2.1 _ h).2.1
  have hmem : ∀ {𝔥 : Lie g} {τ : aux_sym_3628 g}, aux_sym_7570 𝔥 τ → τ ∈ aux_sym_108 𝔥 :=
    fun h => (((aux_sym_7102 g _).2.1 _ h).2.2.2.1 _).2 h
  have hdim : ∀ {𝔥 : Lie g} {τ : aux_sym_3628 g}, aux_sym_7570 𝔥 τ →
      dim (complexDef_327 M) (aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔥)) = aux_sym_5355 𝔥 τ := fun h => by
    rw [hdom h]
    exact (h_step_37956 _ _ ((aux_sym_7102 g _).2.1 _ h).1).2
  refine ⟨fun S => ⟨fun hS => ?_, fun ⟨𝔥, τ, h, hS⟩ => ?_⟩, fun S hS γ => ?_, fun p hp => ?_⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := iff_of_subgroup_lem_12.1 hS
    obtain ⟨h_step_11544, h₁, e⟩ := (aux_sym_7102 g τ).1 𝔥 hτ
    exact ⟨h_step_11544, τ, h₁, by rw [← e, hdom h₁]⟩
  · exact iff_of_subgroup_lem_12.2 ⟨𝔥, ⟨τ, hmem h⟩, by rw [hS, hdom h]⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := iff_of_subgroup_lem_12.1 hS
    obtain ⟨h_step_11544, h₁, e⟩ := (aux_sym_7102 g τ).1 𝔥 hτ
    obtain ⟨h_step_36609, h₂, h_step_5657, -⟩ := aux_eq_lem_1617 hL2 aux_sym_7102 aux_sym_9280 γ h₁
    refine iff_of_subgroup_lem_12.2 ⟨h_step_36609, ⟨_, hmem h₂⟩, ?_⟩
    rw [← e, eq_of_subgroup_lem_20 hL2 hΓ γ (aux_subset_lem_42 h_step_11544), h_step_5657]
  · have hmt : aux_sym_7570 (aux_decl_364 p) p := ((aux_sym_2854 g).2.2.2.2 p hp).1
    have h_step_26215 : ∀ 𝔥 : Lie g, aux_sym_7570 𝔥 p → aux_decl_364 p ≤ 𝔥 := fun 𝔥 h => ((aux_sym_2854 g).2.2.2.2 p hp).2 𝔥 h.2.2
    have hpS : p ∈ aux_sym_3023 M p := ⟨1, (aux_sym_472 g M).one_mem, p, hmem hmt, (aux_eq_lem_2299 hL2 p).symm⟩
    have h_step_30676 : dim (complexDef_327 M) (aux_sym_3023 M p) = sd p := hdim hmt
    refine ⟨⟨⟨iff_of_subgroup_lem_12.2 ⟨aux_decl_364 p, ⟨p, hmem hmt⟩, rfl⟩, hpS⟩, ?_⟩, h_step_30676, fun N => ⟨?_, ?_⟩⟩
    · intro S ⟨hS, h_step_13545⟩
      obtain ⟨𝔥, h, rfl⟩ := eq_of_subgroup_lem_37 hL2 aux_sym_7102 aux_sym_9280 hS h_step_13545
      exact aux_subset_lem_64 (aux_subset_lem_56 (h_step_26215 𝔥 h))
    · rintro ⟨𝔥, τ, h, hN, hS⟩
      rw [hS] at hpS
      obtain ⟨h_step_36266, h', he, hden⟩ := eq_of_subgroup_lem_6 hL2 aux_sym_7102 aux_sym_9280 h hpS
      refine ⟨h_step_36266, h', ?_, hden N hN⟩
      rw [← hdim h', ← he, ← hS, h_step_30676]
    · rintro ⟨𝔥, h, h_step_23904, hN⟩
      refine ⟨𝔥, p, h, hN, ?_⟩
      have hws : aux_sym_179 (aux_decl_364 p) p = aux_sym_179 𝔥 p :=
        (((aux_sym_9456 g (aux_decl_364 p) p ((aux_sym_7102 g p).2.1 _ hmt).1).2.2.2.1 𝔥 ((aux_sym_7102 g p).2.1 _ h).1).2
          (fun τ hτ => ⟨hτ.1, aux_le_lem_2113 (h_step_26215 𝔥 h) hτ.2⟩)).2 h_step_23904.le
      show aux_sym_1032 _ (aux_sym_108 (aux_decl_364 p)) = _
      rw [hdom hmt, hws, ← hdom h]
