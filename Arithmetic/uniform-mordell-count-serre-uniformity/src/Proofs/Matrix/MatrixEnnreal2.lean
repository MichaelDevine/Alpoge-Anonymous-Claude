module

public import Proofs.Integration.IntegralFinset
public import Proofs.Matrix.MatrixTendstoEventuallyEq2
import Proofs.Matrix.MatrixEnnrealNnrealLe2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6898
open AuxStruct26.Sub

def auxDef_3971 {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem of_matrix_lem_99 {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} (h : AuxNs2687 r) (ρ : AuxNs2179 r) {ι σ : Type} [Fintype ι]
    [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → aux_sym_1917 auxDef_9505} (hx : ∀ i, (x i).AuxNs423) (b : ι → ℝ)
    {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : AuxNs4763 g) :
    ρ.M.rel ((aux_sym_3327 v fun i => auxDef_4415 ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨aux_sym_1917.aux_sym_256, 0⟩))
        (pow σ (ρ.K ⟨aux_sym_1917.aux_sym_256, 0⟩)) =
      ρ.M.rel ((aux_sym_3327 v fun i => auxDef_4415 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨aux_sym_1917.aux_sym_256, 0⟩))
        (pow σ (ρ.K ⟨aux_sym_1917.aux_sym_256, 0⟩)) := by
  let val : Tag {y : aux_sym_1917 auxDef_9505 // y.AuxNs423} →o Tag (aux_sym_1917 auxDef_9505) := auxDef_3971 Subtype.val
  let aux_sym_864 : Tag {y : aux_sym_1917 auxDef_9505 // y.AuxNs423} →o Tag (aux_sym_1917 auxDef_9505) := auxDef_3971 fun y => y.1.move g
  let k₀ : Tag {y : aux_sym_1917 auxDef_9505 // y.AuxNs423} := ⟨⟨aux_sym_1917.aux_sym_256, (of_finset_lem_146 ∅).1⟩, 0⟩
  have steps := AuxNs4112.of_matrix_lem_60 v fun i => (ρ.pull val val).aux_lem_25097 (ρ.pull aux_sym_864 aux_sym_864) k₀
    (fun y => ⟨aux_decl_870 (x i) y, aux_lem_3494 (hx i) y⟩) 0 (b i)
  have aux_sym_1626 := AuxNs2179.AuxNs504.aux_lem_343 (c := 1) (fun b a m => (h.move (val ∘ b) (val ∘ a) m g (fun k => (b k).c.2)
    (fun i => (a i).c.2) hg).trans (one_mul _).symm) steps (AuxNs4112.aux_lem_4371 k₀)
  rw [ENNReal.coe_one, one_mul] at aux_sym_1626
  refine Eq.trans ?_ aux_sym_1626
  change _ = ρ.M.rel ((aux_sym_3327 v fun i => ρ.aux_sym_23 ⟨aux_sym_1917.aux_sym_256.move g, 0⟩ (fun y => (aux_decl_870 (x i) y).move g) 0 (b i)) ⊔
    pow σ (ρ.K ⟨aux_sym_1917.aux_sym_256.move g, 0⟩)) (pow σ (ρ.K ⟨aux_sym_1917.aux_sym_256.move g, 0⟩))
  simp only [aux_sym_10017, ← aux_eq_lem_4107]

end aux_sym_4249.AuxNs65.AuxNs6898
