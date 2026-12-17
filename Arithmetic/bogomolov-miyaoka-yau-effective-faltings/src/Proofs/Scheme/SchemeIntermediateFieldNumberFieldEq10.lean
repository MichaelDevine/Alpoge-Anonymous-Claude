module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry NumberField AuxNs4306

variable {k : Type} [Field k] [NumberField k] (V : AuxNs4306 k)

private theorem alg_hom_eq_lem_341 (θ : 𝓞 k) :
    V.aux_sym_3969 θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [aux_sym_3969, numberFieldAlgHomDef_18, div_self (V.aux_sym_10820 0)]

private theorem aux_lem_17437 (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.aux_sym_3969 θ ⟨2 * i.val, by have := i.isLt; omega⟩ = V.coord i / V.coord 0 := by
  have h₁ : (⟨2 * i.val / 2, by have := i.isLt; omega⟩ : Fin (V.M + 1)) = i :=
    Fin.ext (by simp)
  have h₂ : 2 * i.val % 2 = 0 := by omega
  simp only [aux_sym_3969, numberFieldAlgHomDef_18, h₁, h₂, pow_zero, mul_one]

private theorem intermediate_field_alg_hom_mem_lem (θ : 𝓞 k)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) (c : k) :
    algebraMap k V.K c ∈ IntermediateField.adjoin ℚ (Set.range (V.aux_sym_3969 θ)) := by
  let f : k →ₐ[ℚ] V.K := (algebraMap k V.K).toRatAlgHom
  have hθ : f (θ : k) ∈ IntermediateField.adjoin ℚ (Set.range (V.aux_sym_3969 θ)) := by
    have : f (θ : k) = V.aux_sym_3969 θ ⟨1, by omega⟩ := (alg_hom_eq_lem_341 V θ).symm
    rw [this]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hc : f c ∈ (IntermediateField.adjoin ℚ {(θ : k)}).map f := by
    refine ⟨c, ?_, rfl⟩
    rw [hgen]
    exact IntermediateField.mem_top
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hc
  exact IntermediateField.adjoin_simple_le_iff.mpr hθ hc

private theorem intermediate_field_mem_lem_5 (θ : 𝓞 k)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) (b : Fin (V.M + 1)) {z : V.K}
    (hz : z ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) :
    z ∈ IntermediateField.adjoin ℚ (Set.range (V.aux_sym_3969 θ)) := by
  set L := IntermediateField.adjoin ℚ (Set.range (V.aux_sym_3969 θ))
  have hmem : ∀ i : Fin (V.M + 1), V.coord i / V.coord 0 ∈ L := fun i => by
    rw [← aux_lem_17437 V θ i]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    beta_reduce
    have h : V.coord i / V.coord b = (V.coord i / V.coord 0) / (V.coord b / V.coord 0) := by
      rw [div_div_div_cancel_right₀ (V.aux_sym_10820 0)]
    rw [h]
    exact L.div_mem (hmem i) (hmem b)
  | algebraMap c => exact intermediate_field_alg_hom_mem_lem V θ hgen c
  | add x y _ _ hx hy => exact L.add_mem hx hy
  | mul x y _ _ hx hy => exact L.mul_mem hx hy

omit [NumberField k] in
private theorem aux_mem_lem_373 (b : Fin (V.M + 1))
    [Nonempty (V.aux_sym_7565 b).1] (s : Γ(V.X, (V.aux_sym_7565 b).1)) :
    V.X.germToFunctionField (V.aux_sym_7565 b).1 s ∈
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b) := by
  rw [← V.aux_sym_7518 b]
  intro x hx
  exact ⟨V.X.presheaf.germ (V.aux_sym_7565 b).1 x hx s,
    Scheme.algebraMap_germ_eq_germToFunctionField V.X hx s⟩

theorem aux_lem_13368 : intermediateFieldNumberFieldDef_8 := by
  intro k _ _ V θ _ hgen
  obtain ⟨b, hb⟩ := V.fld_1630 (Nonempty.some inferInstance)
  have : Nonempty (V.aux_sym_7565 b).1 := ⟨⟨_, hb⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen V.X (V.aux_sym_7565 b).1 (V.aux_sym_7565 b).2
  have h_step_6366 : ∀ s : Γ(V.X, (V.aux_sym_7565 b).1),
      algebraMap Γ(V.X, (V.aux_sym_7565 b).1) V.K s ∈
        IntermediateField.adjoin ℚ (Set.range (V.aux_sym_3969 θ)) := fun s =>
    intermediate_field_mem_lem_5 V θ hgen b (aux_mem_lem_373 V b s)
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors Γ(V.X, (V.aux_sym_7565 b).1)) y
  show IsLocalization.mk' V.K a s ∈ _
  rw [IsFractionRing.mk'_eq_div]
  exact IntermediateField.div_mem _ (h_step_6366 a) (h_step_6366 s)

end aux_sym_5167.V.aux_sym_956
