module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {s : ArtinGaloisDefsNs6} {v : Valuation F ℝ≥0} {K K' : Subfield F} {π : ArtinGaloisStruct462}

public theorem CombinatoricsGraphNs372.mono (h : CombinatoricsGraphNs372 s v K π) (le : K' ≤ K) (hπ : algebraMap ArtinGaloisStruct462 F π ∈ K') : CombinatoricsGraphNs372 s v K' π :=
  ⟨hπ, h.2.1, h.2.2.1, fun x hx => h.2.2.2 x (le hx)⟩

public theorem schemes_curves_eq_zero_lem_150 (h : CoreArithmeticNs1794 s v) : IsArtinGaloisExistsPred20 s v := ⟨h.const, fun x => by
  obtain rfl | x₀ := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨K, π, h₁, -, -, -, h₂⟩ := h.level {x}
  obtain ⟨n, e⟩ := h₂ x (h₁ (by simp)) x₀
  exact ⟨π ^ n, by rw [map_zpow₀, e]⟩⟩

public theorem core_arithmetic_eq_lem_2540 (h : IsArtinGaloisExistsPred20 s v) : WittSubspaceNs64 s v (AlgHom.id ArtinGaloisStruct462 F) (Algebra.ofId ArtinGaloisStruct462 F) := fun n x hx e => by
  simpa [Algebra.smul_def, mul_comm, h.1] using hx e

public theorem core_arithmetic_eq_lem_10276 : IsCoreArithmeticEqPred208 := by
  classical
  intro K₀ hC hU F _ _ s v v' S C core_arithmetic_eq_lem_15176 hv'
  obtain ⟨L₀, full, un⟩ := hU s
  obtain ⟨K₁, π₁, s₁, l₁⟩ := core_arithmetic_eq_lem_15176.level S
  obtain ⟨K₂, π₂, s₂, l₂⟩ := hv'.level S
  obtain ⟨L₁, π, s₃, l₃⟩ := (K₀.core_arithmetic_eq_lem_4972 s).1.level (insert π₁ (insert π₂ C))
  have lv := un ArtinGaloisStruct462 s.v L₁ π (fun _ => rfl) l₃
  generalize hL : Subfield.closure ((L₁ : Set ArtinGaloisStruct462) ∪ algebraMap ArtinGaloisStruct462 ArtinGaloisStruct462 '' L₀) = L at lv
  have h_le_hyp_12506 : L₀ ≤ L := fun c hc => hL ▸ Subfield.subset_closure (.inr ⟨c, hc, rfl⟩)
  have le₁ : L₁ ≤ L := fun c hc => hL ▸ Subfield.subset_closure (.inl hc)
  have key : ∀ {u : Valuation F ℝ≥0} {K : Subfield F} {ρ}, CoreArithmeticNs1794 s u → (S : Set F) ⊆ K → CombinatoricsGraphNs372 s u K ρ → ρ ∈ L →
      CombinatoricsGraphNs372 s u (Subfield.closure (S ∪ algebraMap ArtinGaloisStruct462 F '' L)) π := fun {u K ρ} hu sub l hρ => by
    have l' := un F u K ρ hu.const l
    have w := schemes_curves_eq_zero_lem_150 hu
    have e : mvpolyPolyDerivDef_50 u (Algebra.ofId ArtinGaloisStruct462 F) = s.v := Valuation.ext hu.const
    refine (hC F ArtinGaloisStruct462 F (AlgHom.id _ _) (Algebra.ofId _ _) s u w (L ⊓ Subfield.comap (algebraMap ArtinGaloisStruct462 F)
      (Subfield.closure (K ∪ algebraMap ArtinGaloisStruct462 F '' L₀))) _ L ρ π
      (core_arithmetic_eq_lem_2540 w) (fun c hc => (full c hc).imp fun d hd => ⟨⟨h_le_hyp_12506 hd.1, Subfield.subset_closure (.inr ⟨d, hd.1, rfl⟩)⟩,
        hd.2⟩) ⟨hρ, l'.1⟩ (fun _ h => h.2) (fun _ h => h.1) l' (e ▸ lv)).1.mono (Subfield.closure_mono
        (Set.union_subset_union (fun x hx => ⟨x, Subfield.subset_closure (.inl (sub hx)), rfl⟩) subset_rfl))
      (Subfield.subset_closure (.inr ⟨π, lv.1, rfl⟩))
  exact ⟨L, π, fun c hc => (full c hc).imp fun d hd => ⟨h_le_hyp_12506 hd.1, hd.2⟩, lv.1, fun c hc => le₁ (s₃ (by simp [show c ∈ C from hc])),
    key core_arithmetic_eq_lem_15176 s₁ l₁ (le₁ (s₃ (by simp))), key hv' s₂ l₂ (le₁ (s₃ (by simp)))⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
