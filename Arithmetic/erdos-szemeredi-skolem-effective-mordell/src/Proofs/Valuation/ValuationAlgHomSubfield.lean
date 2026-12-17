module
public import Proofs.General.AuxDefs20

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Algebra aux_sym_7787 F] {s : aux_sym_3292} {v : Valuation F ℝ≥0} {K K' : Subfield F} {π : aux_sym_7787}

public theorem AuxNs2493.mono (h : AuxNs2493 s v K π) (le : K' ≤ K) (hπ : algebraMap aux_sym_7787 F π ∈ K') : AuxNs2493 s v K' π :=
  ⟨hπ, h.2.1, h.2.2.1, fun x hx => h.2.2.2 x (le hx)⟩

public theorem aux_lem_26304 (h : AuxNs3083 s v) : valuationAlgHomNnrealDef s v := ⟨h.const, fun x => by
  obtain rfl | x₀ := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨K, π, h₁, -, -, -, h₂⟩ := h.level {x}
  obtain ⟨n, e⟩ := h₂ x (h₁ (by simp)) x₀
  exact ⟨π ^ n, by rw [map_zpow₀, e]⟩⟩

public theorem alg_hom_lem_21 (h : valuationAlgHomNnrealDef s v) : aux_sym_311 s v (AlgHom.id aux_sym_7787 F) (Algebra.ofId aux_sym_7787 F) := fun n x hx e => by
  simpa [Algebra.smul_def, mul_comm, h.1] using hx e

public theorem aux_lem_13303 : auxDef_1124 := by
  classical
  intro K₀ hC hU F _ _ s v v' S C aux_sym_6589 hv'
  obtain ⟨L₀, full, un⟩ := hU s
  obtain ⟨K₁, π₁, s₁, l₁⟩ := aux_sym_6589.level S
  obtain ⟨K₂, π₂, s₂, l₂⟩ := hv'.level S
  obtain ⟨L₁, π, s₃, l₃⟩ := (K₀.aux_sym_2341 s).1.level (insert π₁ (insert π₂ C))
  have lv := un aux_sym_7787 s.v L₁ π (fun _ => rfl) l₃
  generalize hL : Subfield.closure ((L₁ : Set aux_sym_7787) ∪ algebraMap aux_sym_7787 aux_sym_7787 '' L₀) = L at lv
  have h_step_44909 : L₀ ≤ L := fun c hc => hL ▸ Subfield.subset_closure (.inr ⟨c, hc, rfl⟩)
  have le₁ : L₁ ≤ L := fun c hc => hL ▸ Subfield.subset_closure (.inl hc)
  have key : ∀ {u : Valuation F ℝ≥0} {K : Subfield F} {ρ}, AuxNs3083 s u → (S : Set F) ⊆ K → AuxNs2493 s u K ρ → ρ ∈ L →
      AuxNs2493 s u (Subfield.closure (S ∪ algebraMap aux_sym_7787 F '' L)) π := fun {u K ρ} hu sub l hρ => by
    have l' := un F u K ρ hu.const l
    have w := aux_lem_26304 hu
    have e : aux_sym_6637 u (Algebra.ofId aux_sym_7787 F) = s.v := Valuation.ext hu.const
    refine (hC F aux_sym_7787 F (AlgHom.id _ _) (Algebra.ofId _ _) s u w (L ⊓ Subfield.comap (algebraMap aux_sym_7787 F)
      (Subfield.closure (K ∪ algebraMap aux_sym_7787 F '' L₀))) _ L ρ π
      (alg_hom_lem_21 w) (fun c hc => (full c hc).imp fun d hd => ⟨⟨h_step_44909 hd.1, Subfield.subset_closure (.inr ⟨d, hd.1, rfl⟩)⟩,
        hd.2⟩) ⟨hρ, l'.1⟩ (fun _ h => h.2) (fun _ h => h.1) l' (e ▸ lv)).1.mono (Subfield.closure_mono
        (Set.union_subset_union (fun x hx => ⟨x, Subfield.subset_closure (.inl (sub hx)), rfl⟩) subset_rfl))
      (Subfield.subset_closure (.inr ⟨π, lv.1, rfl⟩))
  exact ⟨L, π, fun c hc => (full c hc).imp fun d hd => ⟨h_step_44909 hd.1, hd.2⟩, lv.1, fun c hc => le₁ (s₃ (by simp [show c ∈ C from hc])),
    key aux_sym_6589 s₁ l₁ (le₁ (s₃ (by simp))), key hv' s₂ l₂ (le₁ (s₃ (by simp)))⟩

end aux_sym_5167.aux_sym_6953.AuxNs4104
