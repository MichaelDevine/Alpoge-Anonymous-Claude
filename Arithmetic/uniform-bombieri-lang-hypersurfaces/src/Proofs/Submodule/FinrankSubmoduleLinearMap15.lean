import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Core

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def submoduleComplexNormDef (U : aux_sym_2191 X n) (φ : X → ℝ) : Submodule ℂ (X → ℂ) where
  carrier := U.aux_decl_379 φ
  zero_mem' := ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, aux_sym_706, C, hC⟩ ⟨hg, hg0, D, hD⟩
    refine ⟨fun O σ h => (hf O σ h).add (hg O σ h), fun y hy => by simp [aux_sym_706 y hy, hg0 y hy],
      2 * C + 2 * D, fun y hy => ?_⟩
    have h1 := hC y hy
    have h2 := hD y hy
    have h3 : ‖f y + g y‖ ^ 2 ≤ 2 * ‖f y‖ ^ 2 + 2 * ‖g y‖ ^ 2 := by
      nlinarith [norm_add_le (f y) (g y), norm_nonneg (f y + g y), sq_nonneg (‖f y‖ - ‖g y‖)]
    simp only [Pi.add_apply]
    nlinarith
  smul_mem' := by
    rintro a f ⟨hf, aux_sym_706, C, hC⟩
    refine ⟨fun O σ h => (hf O σ h).const_smul a, fun y hy => by simp [aux_sym_706 y hy], ‖a‖ ^ 2 * C,
      fun y hy => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC y hy) (sq_nonneg _)

private def submoduleComplexEventuallyDef_4 (U : aux_sym_2191 X n) (φ : X → ℝ) (x : X) (μ : ℕ) :
    Submodule ℂ (X → ℂ) where
  carrier := {f | f ∈ U.aux_decl_379 φ ∧ U.AuxNs4283 f x μ}
  zero_mem' := ⟨(submoduleComplexNormDef U φ).zero_mem, 0, Eventually.of_forall fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, D, hD⟩
    refine ⟨(submoduleComplexNormDef U φ).add_mem hf hg, C + D, (hC.and hD).mono fun z hz => ?_⟩
    calc ‖(f + g) z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
      _ ≤ C * ‖U.p z - U.p x‖ ^ μ + D * ‖U.p z - U.p x‖ ^ μ := add_le_add hz.1 hz.2
      _ = (C + D) * ‖U.p z - U.p x‖ ^ μ := by ring
  smul_mem' := by
    rintro a f ⟨hf, C, hC⟩
    refine ⟨(submoduleComplexNormDef U φ).smul_mem a hf, ‖a‖ * C, hC.mono fun z hz => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg a)

theorem aux_lem_21346 : auxDef_12657 := by
  intro aux_sym_8186 taylor n c μ X _ U hU hsep x hx
  have hα : U.AuxNs670 U.α := (aux_sym_8186.aux_sym_11016 n X U hU).2.2.2.2.2.2.1
  have h_step_6903 : U.AuxNs627 ((c : ℝ) • U.α) := by
    unfold aux_sym_2191.AuxNs627
    exact Submodule.smul_mem _ (c : ℝ) (Submodule.subset_span hα)
  have hfin : Module.Finite ℂ (Submodule.span ℂ (U.aux_decl_379 ((c : ℝ) • U.α))) :=
    ((aux_sym_8186.fld_1041 n X U hU).2 _ h_step_6903).2.1
  refine ⟨fun ξ => ?_, ?_⟩
  · obtain ⟨l, hl⟩ := (taylor n μ X U hU x hx).2.2 (submoduleComplexNormDef U ((c : ℝ) • U.α)) fun f hf => hf.1
    set S := U.aux_sym_363 c x μ ∩ U.aux_sym_124 ξ
    rcases S.finite_or_infinite with hS | hS
    swap
    · simp [hS.ncard]
    have : Fintype S := hS.fintype
    choose f hf using fun s : S => hsep s.1 s.2.1.1
    let F : S → submoduleComplexNormDef U ((c : ℝ) • U.α) := fun s => ⟨f s, (hf s).1⟩
    have hinj : Function.Injective (l ∘ₗ Fintype.linearCombination ℂ F) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      funext t
      have h := t.2.1.2 _ (Fintype.linearCombination ℂ F a).2 (hl _ ha)
      simp only [Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, F] at h
      rw [Finset.sum_eq_single t] at h
      · simpa [(hf t).2.1] using h
      · intro s _ hst
        have hp : U.p t = U.p s := by
          rw [mem_singleton_iff.mp t.2.2.2, mem_singleton_iff.mp s.2.2.2]
        rw [(hf s).2.2 t ⟨t.2.2.1, hp⟩ fun h => hst (Subtype.ext h).symm, mul_zero]
      · simp
    calc S.ncard = Fintype.card S := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      _ = Module.finrank ℂ (S → ℂ) := (Module.finrank_pi ℂ).symm
      _ ≤ Module.finrank ℂ (Fin ((μ + n - 1).choose n) → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
      _ = (μ + n - 1).choose n := by simp
  · have : Module.Finite ℂ (submoduleComplexEventuallyDef_4 U ((c : ℝ) • U.α) x μ) :=
      Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (U.aux_decl_379 ((c : ℝ) • U.α)))
        fun f hf => Submodule.subset_span hf.1
    obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin (R := ℂ) (M := submoduleComplexEventuallyDef_4 U ((c : ℝ) • U.α) x μ)
    refine ⟨r, fun i => g i, fun i => (g i).2, ?_⟩
    ext z
    refine ⟨fun hz => ⟨hz.1, fun i => hz.2 _ (g i).2.1 (g i).2.2⟩, fun hz => ⟨hz.1, fun f hf aux_sym_6589 => ?_⟩⟩
    let ev : submoduleComplexEventuallyDef_4 U ((c : ℝ) • U.α) x μ →ₗ[ℂ] ℂ := (LinearMap.proj z).comp (Submodule.subtype _)
    have hle : Submodule.span ℂ (range g) ≤ LinearMap.ker ev :=
      Submodule.span_le.mpr (range_subset_iff.mpr fun i => hz.2 i)
    have hmem : (⟨f, hf, aux_sym_6589⟩ : submoduleComplexEventuallyDef_4 U ((c : ℝ) • U.α) x μ) ∈ Submodule.span ℂ (range g) :=
      hg ▸ Submodule.mem_top
    exact hle hmem

end aux_sym_5167.aux_sym_7962.Core
