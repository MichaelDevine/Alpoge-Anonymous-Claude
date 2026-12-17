import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma eq_zero_of_submodule_complex_lem_2 {W : aux_sym_2191 X n} {A : Set (X → ℂ)} (hA : ∀ f ∈ A, W.aux_sym_8435 f ∧ ∀ x ∉ W.Ω, f x = 0)
    {f : X → ℂ} (hf : f ∈ Submodule.span ℂ A) : W.aux_sym_8435 f ∧ ∀ x ∉ W.Ω, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hA g hg
  | zero => exact ⟨fun O σ _ => differentiableOn_const (0 : ℂ), fun _ _ => rfl⟩
  | add g g' _ _ hg hg' =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx, hg'.2 x hx]⟩
    exact (hg.1 O σ hσ).add (hg'.1 O σ hσ)
  | smul c g _ hg =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx]⟩
    exact (hg.1 O σ hσ).const_smul c

private lemma mem_of_complex_lem_33 {W : aux_sym_2191 X n} {φ β ψ : X → ℝ} {h f : X → ℂ} (k : ℕ)
    (hψ : ∀ x, ψ x = φ x + k * β x) (hh : h ∈ W.aux_decl_379 β) (hf : f ∈ W.aux_decl_76 φ) :
    (fun x => h x ^ k) * f ∈ W.aux_decl_76 ψ := by
  obtain ⟨h_step_52819, aux_sym_6647, C, hC⟩ := hh
  obtain ⟨h_step_3162, h_step_21767, h_step_1988⟩ := hf
  refine ⟨fun O σ hσ => ?_, fun x hx => by simp [h_step_21767 x hx], ?_⟩
  · exact ((h_step_52819 O σ hσ).pow k).mul (h_step_3162 O σ hσ)
  set C₀ := max C 0
  have key : ∀ x ∈ W.Ω, ‖((fun x => h x ^ k) * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) ≤
      ENNReal.ofReal (C₀ ^ k) * (‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
    intro x hx
    have hb : ‖h x‖ ^ 2 ≤ C₀ * Real.exp (β x) :=
      (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    simp only [Pi.mul_apply, hψ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hC₀ _)]
    apply ENNReal.ofReal_le_ofReal
    have e1 : Real.exp (-(φ x + k * β x)) * Real.exp (β x) ^ k = Real.exp (-φ x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have aux_sym_5406 : (‖h x‖ ^ 2) ^ k ≤ (C₀ * Real.exp (β x)) ^ k := pow_le_pow_left₀ (sq_nonneg _) hb k
    calc ‖h x ^ k * f x‖ ^ 2 * Real.exp (-(φ x + k * β x))
        = (‖h x‖ ^ 2) ^ k * (‖f x‖ ^ 2 * Real.exp (-(φ x + k * β x))) := by
          rw [norm_mul, norm_pow]; ring
      _ ≤ (C₀ * Real.exp (β x)) ^ k * (‖f x‖ ^ 2 * Real.exp (-(φ x + k * β x))) :=
          mul_le_mul_of_nonneg_right aux_sym_5406 (by positivity)
      _ = C₀ ^ k * (‖f x‖ ^ 2 * (Real.exp (-(φ x + k * β x)) * Real.exp (β x) ^ k)) := by ring
      _ = C₀ ^ k * (‖f x‖ ^ 2 * Real.exp (-φ x)) := by rw [e1]
  calc W.aux_sym_127 (fun x => ‖((fun x => h x ^ k) * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)))
      ≤ W.aux_sym_127 (fun x => ENNReal.ofReal (C₀ ^ k) * (‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))) := by
        refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => key x x.2.1
    _ = ENNReal.ofReal (C₀ ^ k) * W.aux_sym_127 (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
        simp only [aux_sym_2191.aux_sym_127, ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_step_1988

private lemma le_of_submodule_complex_lem_9 (aux_sym_8886 : mvpolyComplexDerivDef_4) {W : aux_sym_2191 X n} (hW : W.mvpolyEvalDef_9) {φ β ψ : X → ℝ}
    {h : X → ℂ} (k : ℕ) (hψ : ∀ x, ψ x = φ x + k * β x) (hh : h ∈ W.aux_decl_379 β)
    (h_step_39047 : W.Ω ⊆ closure {x ∈ W.Ω | h x ≠ 0}) (hfin : Module.Finite ℂ (Submodule.span ℂ (W.aux_decl_76 ψ))) :
    dim (W.aux_decl_76 φ) ≤ dim (W.aux_decl_76 ψ) := by
  have aux_sym_8186 := aux_sym_8886 n X W hW
  set M : (X → ℂ) →ₗ[ℂ] (X → ℂ) := LinearMap.mulLeft ℂ (fun x => h x ^ k)
  have aux_sym_5060 : (Submodule.span ℂ (W.aux_decl_76 φ)).map M ≤ Submodule.span ℂ (W.aux_decl_76 ψ) := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨f, hf, rfl⟩
    exact mem_of_complex_lem_33 k hψ hh hf
  let L : Submodule.span ℂ (W.aux_decl_76 φ) →ₗ[ℂ] Submodule.span ℂ (W.aux_decl_76 ψ) :=
    (M.comp (Submodule.span ℂ (W.aux_decl_76 φ)).subtype).codRestrict _ fun f => aux_sym_5060 (Submodule.mem_map_of_mem f.2)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ h_step_34942
    have hMf : ∀ x, h x ^ k * f x = 0 := fun x => congrFun (congrArg Subtype.val h_step_34942) x
    obtain ⟨h_step_3162, h_step_21767⟩ := eq_zero_of_submodule_complex_lem_2 (fun g hg => ⟨hg.1, hg.2.1⟩) hf
    have hcont := aux_sym_8186.2.2.2.2.2.1 f h_step_3162
    have heq : EqOn f 0 W.Ω := by
      refine EqOn.of_subset_closure (s := {x ∈ W.Ω | h x ≠ 0}) ?_ hcont continuousOn_const
        (fun x hx => hx.1) h_step_39047
      intro x hx
      simpa [hx.2] using hMf x
    ext x
    by_cases hx : x ∈ W.Ω
    · exact heq hx
    · exact h_step_21767 x hx
  exact LinearMap.finrank_le_finrank_of_injective hinj

private lemma aux_subset_lem_7 {X' : Type} [TopologicalSpace X'] {π : X' → X} {s D : Set X}
    (hπ : IsCoveringMapOn π s) (hD : s ⊆ closure D) : π ⁻¹' s ⊆ closure (π ⁻¹' D) := by
  intro z hz
  obtain ⟨e, h_step_35465, rfl⟩ := hπ.isLocalHomeomorphOn z hz
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨_, ⟨z', h_step_48569, rfl⟩, h_step_17639⟩ := mem_closure_iff_nhds.mp (hD hz) _ (e.image_mem_nhds h_step_35465 ht)
  exact ⟨z', h_step_48569, h_step_17639⟩

theorem aux_lem_30839 : auxDef_13944 := by
  intro l n X X' _ _ U π d φ β h k hU hcov hφ hβ hh h0
  have aux_sym_2720 : U.mvpolyEvalDef_9 := hU.1
  have cover := l.cover n X X' U π d aux_sym_2720 hcov
  have h_step_6903 : U.AuxNs627 (φ + (k : ℝ) • β) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)
  obtain ⟨x₀, hx₀⟩ : ∃ x, h x ≠ 0 := Function.ne_iff.mp h0
  have h_step_6873 : x₀ ∈ U.Ω := by
    by_contra hx
    exact hx₀ (hh.2.1 x₀ hx)
  have h_step_39047 : U.Ω ⊆ closure {x ∈ U.Ω | h x ≠ 0} :=
    ((l.aux_sym_8886 n X U aux_sym_2720).2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨x₀, h_step_6873, hx₀⟩).1
  refine ⟨le_of_submodule_complex_lem_9 l.aux_sym_8886 aux_sym_2720 k (fun _ => rfl) hh h_step_39047
    (l.fld_1041 n X U aux_sym_2720 |>.2 _ h_step_6903).1, ?_⟩
  have h_step_48048 : h ∘ π ∈ (U.pull π).aux_decl_379 (β ∘ π) := by
    obtain ⟨h_step_52819, aux_sym_6647, C, hC⟩ := hh
    exact ⟨cover.2.2.1 h h_step_52819, fun z hz => aux_sym_6647 (π z) hz, C, fun z hz => hC (π z) hz⟩
  have h_step_38819 : (U.pull π).Ω ⊆ closure {z ∈ (U.pull π).Ω | (h ∘ π) z ≠ 0} := by
    exact aux_subset_lem_7 hcov.1 h_step_39047
  exact le_of_submodule_complex_lem_9 l.aux_sym_8886 cover.1 k (fun _ => rfl) h_step_48048 h_step_38819
    (l.fld_1041 n X' (U.pull π) cover.1 |>.2 _ (cover.2.2.2.2.2.1 _ h_step_6903)).1

end aux_sym_5167.aux_sym_7962.aux_sym_116
