module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyStruct342

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

theorem artin_galois_eq_lem_6666 : MvpolyPolyStruct370 := by
  intro k _ r ι ρ hρ ω G E _ _ _ Γ hΓ
  classical
  obtain ⟨S, hS⟩ := hΓ
  let T : Set E := ⋃ P ∈ (S : Set (G.CoreArithmeticNs62 E)), Set.range fun matrixLinearDef_486 : Fin (r + 1) × Fin (r + 1) =>
    (P : ω.CoreArithmeticNs62 E).1.rep matrixLinearDef_486.2 / (P : ω.CoreArithmeticNs62 E).1.rep matrixLinearDef_486.1
  have hT : T.Finite := Set.Finite.biUnion S.finite_toSet fun _ _ => Set.finite_range _
  haveI : Finite T := hT.to_subtype
  let F := IntermediateField.adjoin k T
  have hrange : Γ ≤ (G.map hρ F.val).range := by
    rw [← hS, AddSubgroup.closure_le]
    intro P hP
    have hrep : (P : ω.CoreArithmeticNs62 E).1.rep ≠ 0 := (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (P : ω.CoreArithmeticNs62 E)).matrix_linear_ne_zero_lem_18
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hrep
    replace hb : (P : ω.CoreArithmeticNs62 E).1.rep b ≠ 0 := hb
    have hx := (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (P : ω.CoreArithmeticNs62 E)).smul (inv_ne_zero hb)
    refine (G.witt_mem_lem hρ F.val (b := b) hx (by simp [hb])).2 fun l => ⟨⟨_, IntermediateField.subset_adjoin k T
      (Set.mem_biUnion hP ⟨(b, l), rfl⟩)⟩, ?_⟩
    simp [div_eq_inv_mul]
  refine ⟨F, IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, fun γ hγ x b hx hb l => ?_⟩
  obtain ⟨y, hy⟩ := (G.witt_mem_lem hρ F.val hx hb).1 (hrange hγ) l
  rw [← hy]
  exact y.2

end Corollaries.LogCotangent
