module

public import Proofs.Integration.IntegralFinset2
public import Proofs.Matrix.MatrixTendstoEventuallyEq4
import Proofs.Matrix.MatrixEnnrealNnrealLe4

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6898
open AuxStruct26.Sub

def auxDef_3971 {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem of_matrix_lem_99 {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} (h : AuxNs2687 r) (ρ : AuxNs2179 r)
    {ι σ : Type} [Fintype ι] [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → aux_sym_1917 auxDef_9505}
    (hx : ∀ i, (x i).AuxNs423) (b : ι → ℝ) {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : AuxNs4763 g) :
    ρ.M.rel ((aux_sym_3327 v fun i => auxDef_4415 ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨aux_sym_1917.aux_sym_256, 0⟩))
        (pow σ (ρ.K ⟨aux_sym_1917.aux_sym_256, 0⟩)) =
      ρ.M.rel ((aux_sym_3327 v fun i => auxDef_4415 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨aux_sym_1917.aux_sym_256, 0⟩))
        (pow σ (ρ.K ⟨aux_sym_1917.aux_sym_256, 0⟩)) := by
  let P := {y : aux_sym_1917 auxDef_9505 // y.AuxNs423}
  let f₁ : P → aux_sym_1917 auxDef_9505 := Subtype.val
  let f₂ : P → aux_sym_1917 auxDef_9505 := fun y => y.1.move g
  let ρ₂ := ρ.pull (auxDef_3971 f₂) (auxDef_3971 f₂)
  let z : Tag P := ⟨⟨aux_sym_1917.aux_sym_256, (of_finset_lem_146 ∅).1⟩, 0⟩
  let γ : ι → ℝ → P := fun i y => ⟨aux_decl_870 (x i) y, aux_lem_3494 (hx i) y⟩
  have hc := AuxNs2179.AuxNs504.aux_lem_343 (c := 1) (by
      intro _ _ _ _ b a m; rw [one_mul]
      exact h.move (Tag.map f₁ ∘ b) (Tag.map f₁ ∘ a) m g (fun k => (b k).c.2) (fun i => (a i).c.2)
        hg)
    (AuxNs4112.of_matrix_lem_60 v fun i =>
      AuxNs2179.aux_lem_25097 (ρ.pull (auxDef_3971 f₁) (auxDef_3971 f₁)) ρ₂ z (γ i) 0 (b i)) (AuxNs4112.aux_lem_4371 z)
  have e₁ (i : ι) : ρ₂.aux_sym_23 z (γ i) 0 (b i) = auxDef_4415 ρ ((x i).move g) 0 (b i) :=
    congrArg₂ (fun t γ => ρ.aux_sym_23 ⟨t, 0⟩ γ 0 (b i)) (aux_sym_10017 g) (funext (aux_eq_lem_4107 _ _ · |>.symm))
  have e₂ : ρ₂.K z = ρ.K ⟨aux_sym_1917.aux_sym_256, 0⟩ := congrArg (fun t => ρ.K ⟨t, 0⟩) (aux_sym_10017 g)
  simp only [ENNReal.coe_one, one_mul, e₁, e₂] at hc
  exact hc

end aux_sym_4249.AuxNs65.AuxNs6898
