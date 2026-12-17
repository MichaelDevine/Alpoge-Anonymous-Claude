import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

noncomputable section
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_9078.AuxNs2023
variable {g : ℕ}

private theorem aux_mem_lem_392 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem aux_eq_lem_3687 (hL2 : AuxNs459) (a b : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (a * b).1 τ = aux_sym_47 a.1 (aux_sym_47 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hq : aux_sym_345 (a * b).1 = aux_sym_345 a.1 * aux_sym_345 b.1 := by
    show (a.1 * b.1).map (Int.castRingHom ℚ) = a.1.map (Int.castRingHom ℚ) * b.1.map (Int.castRingHom ℚ)
    exact Matrix.map_mul
  rw [h1, h1, h1, hq, ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1]

private theorem aux_eq_lem_463 (hL2 : AuxNs459) (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have hq : aux_sym_345 (1 : aux_sym_5458 g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h1, hq, (h3 τ).1]

private theorem eq_of_subgroup_lem_41 (hL2 : AuxNs459) {Γ : Subgroup (aux_sym_5458 g)} {δ : aux_sym_5458 g} (hδ : δ ∈ Γ)
    {D : Set (aux_sym_3628 g)} (hD : D ⊆ aux_sym_5808 g) : aux_sym_47 δ.1 '' aux_sym_1032 Γ D = aux_sym_1032 Γ D := by
  ext x
  constructor
  · rintro ⟨_, ⟨η, hη, y, hy, rfl⟩, rfl⟩
    exact ⟨δ * η, Γ.mul_mem hδ hη, y, hy, (aux_eq_lem_3687 hL2 δ η (hD hy)).symm⟩
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨aux_sym_47 (δ⁻¹ * η).1 y, ⟨δ⁻¹ * η, Γ.mul_mem (Γ.inv_mem hδ) hη, y, hy, rfl⟩, ?_⟩
    rw [← aux_eq_lem_3687 hL2 _ _ (hD hy), mul_inv_cancel_left]

private theorem eq_of_subgroup_lem_39 (hL2 : AuxNs459) {Γ : Subgroup (aux_sym_5458 g)} (hΓ : Γ.Normal) (γ : aux_sym_5458 g)
    {D : Set (aux_sym_3628 g)} (hD : D ⊆ aux_sym_5808 g) : aux_sym_1032 Γ D = aux_sym_47 γ⁻¹.1 '' aux_sym_1032 Γ (aux_sym_47 γ.1 '' D) := by
  ext x
  constructor
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨aux_sym_47 (γ * η * γ⁻¹).1 (aux_sym_47 γ.1 y),
      ⟨γ * η * γ⁻¹, hΓ.conj_mem η hη γ, aux_sym_47 γ.1 y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [← aux_eq_lem_3687 hL2 _ _ (hD hy), ← aux_eq_lem_3687 hL2 _ _ (hD hy)]
    congr 2
    group
  · rintro ⟨_, ⟨η, hη, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨γ⁻¹ * η * γ, by simpa using hΓ.conj_mem η hη γ⁻¹, y, hy, ?_⟩
    rw [← aux_eq_lem_3687 hL2 _ _ (hD hy), ← aux_eq_lem_3687 hL2 _ _ (hD hy), mul_assoc]

private theorem eq_of_subgroup_lem_31 (hL2 : AuxNs459) {Γ : Subgroup (aux_sym_5458 g)} {ρ ρ' : aux_sym_5458 g}
    (h : (QuotientGroup.mk ρ : aux_sym_5458 g ⧸ Γ) = QuotientGroup.mk ρ') {D : Set (aux_sym_3628 g)} (hD : D ⊆ aux_sym_5808 g) :
    aux_sym_47 ρ.1 '' aux_sym_1032 Γ D = aux_sym_47 ρ'.1 '' aux_sym_1032 Γ D := by
  have hδ : ρ⁻¹ * ρ' ∈ Γ := QuotientGroup.eq.1 h
  have hO : aux_sym_1032 Γ D ⊆ aux_sym_5808 g := by
    rintro _ ⟨η, -, y, hy, rfl⟩
    exact aux_mem_lem_392 hL2 η (hD hy)
  calc aux_sym_47 ρ.1 '' aux_sym_1032 Γ D = aux_sym_47 ρ.1 '' (aux_sym_47 (ρ⁻¹ * ρ').1 '' aux_sym_1032 Γ D) := by
        rw [eq_of_subgroup_lem_41 hL2 hδ hD]
    _ = aux_sym_47 (ρ * (ρ⁻¹ * ρ')).1 '' aux_sym_1032 Γ D := by
        rw [Set.image_image]
        exact Set.image_congr fun x hx => (aux_eq_lem_3687 hL2 _ _ (hO hx)).symm
    _ = aux_sym_47 ρ'.1 '' aux_sym_1032 Γ D := by rw [mul_inv_cancel_left]

private theorem continuous_eval_of_mvpoly_lem_2 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
    (hB : Base g M c 𝒯) (P : MvPolynomial (aux_sym_6119 g M) ℂ) :
    ContinuousOn (fun τ : aux_sym_3628 g => eval (aux_sym_9136 M τ) P) (aux_sym_5808 g) := by
  have h : ContinuousOn (fun τ : aux_sym_3628 g => aux_sym_9136 M τ) (aux_sym_5808 g) :=
    continuousOn_pi.2 fun i => (hB.aux_sym_5811 i).continuousOn
  exact (MvPolynomial.continuous_eval P).comp_continuousOn h

end aux_sym_9078.AuxNs2023

open aux_sym_9078 aux_sym_9078.AuxNs2023

theorem aux_sym_9078.AuxNs2023.aux_lem_12424 : aux_sym_9078.AuxNs382 → aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5361 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.auxDef_6035 → aux_sym_9078.auxDef_4529 → aux_sym_9078.aux_sym_10 → aux_sym_9078.auxDef_11124 → aux_sym_9078.F.aux_sym_5953 → aux_sym_9078.finrankDef_51 → aux_sym_9078.aux_sym_8380 → aux_sym_9078.auxDef_4846 → aux_sym_9078.aux_sym_6951 := by
  intro aux_sym_9303 hL2 _ aux_sym_7102 aux_sym_9280 h_step_55726 h_step_35518 hA2 h_step_37956 h_step_2971 aux_sym_9489 aux_sym_4786 h_step_8688 g M 𝒯 hl h_step_43967
  obtain ⟨hM, -, c, c', -, hc', hcc, -, h_step_23599, -, hB⟩ := id hl
  obtain ⟨hstab, hnormal, h_step_12289, aux_sym_8036, -, h_step_9405, -, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have h_step_30453 : ∀ 𝔥 : Lie g, aux_sym_108 𝔥 ⊆ aux_sym_5808 g := fun _ _ hx => hx.1
  have h_step_45035 : ∀ 𝔥 : Lie g, F.mvpolyComplexCoeffDef_7 (aux_sym_9136 M) F.aux_sym_4014 (aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔥)) := by
    intro 𝔥
    refine (h_step_2971 (aux_sym_3628 g) (aux_sym_6119 g M) (aux_sym_5808 g) (aux_sym_9136 M)).2 F.aux_sym_4014 _ {x ∈ aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔥) | aux_sym_3590 x}
      (fun x hx => hx.1) (fun x hx => ⟨aux_sym_8036 x hx.2.1, fun c₀ c => (aux_sym_4786 g M hM h_step_43967).2 x hx.2 c₀ c⟩) ?_
    rintro f ⟨k, P, -, -, rfl⟩ hf _ ⟨γ, hγ, τ', hτ', rfl⟩
    obtain ⟨h_step_26174, h_step_12497, hdom⟩ := (aux_sym_7102 g τ').1 𝔥 hτ'
    have h_step_38448 := h_step_55726 g h_step_26174 τ' h_step_12497
    rw [hdom] at h_step_38448
    have hact : aux_sym_47 γ.1 = complexDef_601 (aux_sym_345 γ.1) := funext (h1 γ.1)
    have hcont : ContinuousOn (fun x => eval (aux_sym_9136 M (aux_sym_47 γ.1 x)) P) (aux_sym_5808 g) := by
      rw [hact]
      exact (aux_sym_9078.AuxNs2023.continuous_eval_of_mvpoly_lem_2 hB P).comp ((h4 _ (h2 γ).1).1)
        fun x hx => ((h4 _ (h2 γ).1).2 x hx).1
    have aux_sym_5944 : {x ∈ aux_sym_108 𝔥 | aux_sym_3590 x} ⊆ aux_sym_5808 g := fun x hx => hx.1.1
    have hmem := ContinuousWithinAt.mem_closure_image ((hcont τ' (h_step_30453 𝔥 hτ')).mono aux_sym_5944) h_step_38448
    have hsub : (fun x => eval (aux_sym_9136 M (aux_sym_47 γ.1 x)) P) '' {x ∈ aux_sym_108 𝔥 | aux_sym_3590 x} ⊆ {0} := by
      rintro _ ⟨x, ⟨hx, h_step_20076⟩, rfl⟩
      refine hf (aux_sym_47 γ.1 x) ⟨⟨γ, hγ, x, hx, rfl⟩, ?_⟩
      rw [hact]
      exact ((aux_sym_9280 g _ (h2 γ).1).2.1 x hx.1).2.2 h_step_20076
    have h0 := closure_mono hsub hmem
    rw [closure_singleton] at h0
    exact h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    obtain ⟨τ₀, h_step_13602⟩ := ((aux_sym_9303 g).2.2.2 : (aux_sym_5808 g).Nonempty)
    obtain ⟨𝔰, -, hdom, -⟩ := ((aux_sym_7102 g τ₀).2.2.2 h_step_13602).2.2
    refine ⟨𝔰, hdom ▸ ⟨τ₀, h_step_13602⟩, ?_⟩
    rw [hdom]
    exact (h_step_9405 _ ⟨∅, Set.empty_subset _, by ext τ; simp⟩).symm
  · rintro _ ⟨𝔥, ⟨τ₀, h_step_13602⟩, rfl⟩
    refine ⟨?_, h_step_45035 𝔥⟩
    obtain ⟨h_step_36266, h_step_12497, hdom⟩ := (aux_sym_7102 g τ₀).1 𝔥 h_step_13602
    obtain ⟨h_step_51255, hws, -⟩ := (aux_sym_7102 g τ₀).2.1 h_step_36266 h_step_12497
    have h := ((h_step_37956 g M 𝒯 hl).1 h_step_36266 τ₀ h_step_51255).1
    rw [← hws, hdom] at h
    exact h
  · exact fun p hp => ((h_step_8688 g M 𝒯 hl).2.2 p hp).1
  · intro σ hσ p hp
    obtain ⟨p', u, h_step_838, hconj⟩ := (aux_sym_4786 g M hM h_step_43967).1 σ hσ p hp
    refine ⟨p', hconj, ?_⟩
    show dim (complexDef_327 M) (aux_sym_3023 M p') = dim (complexDef_327 M) (aux_sym_3023 M p)
    rw [((h_step_8688 g M 𝒯 hl).2.2 p' h_step_838.tgt).2.1, ((h_step_8688 g M 𝒯 hl).2.2 p hp).2.1]
    exact (aux_sym_9489 g σ p p' u h_step_838).1
  · intro N
    have hc : 0 < c := lt_of_lt_of_le hc' hcc
    have := h_step_12289
    let T : Lie g → aux_sym_5458 g ⧸ aux_sym_472 g M → Set (Set (aux_sym_3628 g)) := fun 𝔩 q =>
      {S | ∃ ρ : aux_sym_5458 g, (QuotientGroup.mk ρ : aux_sym_5458 g ⧸ aux_sym_472 g M) = q ∧ S = aux_sym_47 ρ.1 '' aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔩)}
    have hT : ∀ 𝔩 q, (T 𝔩 q).Finite := by
      refine fun 𝔩 q => Set.Subsingleton.finite ?_
      rintro _ ⟨ρ, hρ, rfl⟩ _ ⟨ρ', h_step_39170, rfl⟩
      exact aux_sym_9078.AuxNs2023.eq_of_subgroup_lem_31 hL2 (hρ.trans h_step_39170.symm) (h_step_30453 𝔩)
    refine ((h_step_35518 g c N hc).biUnion fun 𝔩 _ => Set.finite_iUnion fun q => hT 𝔩 q).subset ?_
    rintro _ ⟨-, 𝔥, τ, h_step_12497, h_step_6393, rfl⟩
    obtain ⟨γ, hγ⟩ := h_step_23599 τ h_step_12497.1
    have hα := (h2 γ).1
    obtain ⟨h_step_36266, h_step_16956⟩ := (aux_sym_9280 g _ hα).1 𝔥
    obtain ⟨-, h_step_31572, hτ⟩ := (aux_sym_9280 g _ hα).2.2 𝔥 h_step_36266 h_step_16956
    obtain ⟨-, -, h_step_47823, h_step_12344, -⟩ := hτ τ h_step_12497.1
    have h_step_47823 := h_step_47823 h_step_12497
    obtain ⟨h_step_29325, h_step_1305, -⟩ := (aux_sym_7102 g _).2.1 h_step_36266 h_step_47823
    have hws := ((aux_sym_7102 g τ).2.1 𝔥 h_step_12497).2.1
    have hact : aux_sym_47 γ.1 = complexDef_601 (aux_sym_345 γ.1) := funext (h1 γ.1)
    have h_step_38586 : aux_sym_108 h_step_36266 = aux_sym_47 γ.1 '' aux_sym_108 𝔥 := by rw [h_step_1305, ← h_step_12344, hws, hact]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨h_step_36266, ⟨h_step_31572 γ rfl N h_step_6393, _, by rw [← h1]; exact hγ, h_step_29325⟩, _, γ⁻¹, rfl, ?_⟩
    rw [h_step_38586]
    exact aux_sym_9078.AuxNs2023.eq_of_subgroup_lem_39 hL2 hnormal γ (h_step_30453 𝔥)
