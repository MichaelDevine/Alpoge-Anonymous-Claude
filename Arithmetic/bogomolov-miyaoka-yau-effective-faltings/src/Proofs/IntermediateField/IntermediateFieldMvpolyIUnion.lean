module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation48

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

theorem aux_lem_21288 : intermediateFieldMvpolyDef := by
  intro k _ r ι ρ hρ ω G E _ _ _ Γ hΓ
  classical
  obtain ⟨S, hS⟩ := hΓ
  let T : Set E := ⋃ P ∈ (S : Set (G.AuxStruct13 E)), Set.range fun aux_sym_3452 : Fin (r + 1) × Fin (r + 1) =>
    (P : ω.AuxStruct13 E).1.rep aux_sym_3452.2 / (P : ω.AuxStruct13 E).1.rep aux_sym_3452.1
  have hT : T.Finite := Set.Finite.biUnion S.finite_toSet fun _ _ => Set.finite_range _
  haveI : Finite T := hT.to_subtype
  let F := IntermediateField.adjoin k T
  have hrange : Γ ≤ (G.map hρ F.val).range := by
    rw [← hS, AddSubgroup.closure_le]
    intro P hP
    have hrep : (P : ω.AuxStruct13 E).1.rep ≠ 0 := (AuxNs3590.AuxStruct13.aux_lem_21389 (P : ω.AuxStruct13 E)).aux_sym_356
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hrep
    replace hb : (P : ω.AuxStruct13 E).1.rep b ≠ 0 := hb
    have hx := (AuxNs3590.AuxStruct13.aux_lem_21389 (P : ω.AuxStruct13 E)).smul (inv_ne_zero hb)
    refine (G.aux_iff_lem_36 hρ F.val (b := b) hx (by simp [hb])).2 fun l => ⟨⟨_, IntermediateField.subset_adjoin k T
      (Set.mem_biUnion hP ⟨(b, l), rfl⟩)⟩, ?_⟩
    simp [div_eq_inv_mul]
  refine ⟨F, IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, fun γ hγ x b hx hb l => ?_⟩
  obtain ⟨y, hy⟩ := (G.aux_iff_lem_36 hρ F.val hx hb).1 (hrange hγ) l
  rw [← hy]
  exact y.2

end AuxNs3019.AuxNs3294
