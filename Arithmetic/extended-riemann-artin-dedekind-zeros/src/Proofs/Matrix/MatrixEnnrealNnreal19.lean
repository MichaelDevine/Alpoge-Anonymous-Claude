module

public import Proofs.Measure.MeasureIntegrableIntegralEq72

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4112
open AuxStruct26 AuxStruct26.Sub

variable {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} {I : Finset auxDef_9505} {A : MatrixExpFinsetStruct r I}
  {ι σ : Type} [Fintype ι] [Fintype σ]

theorem of_matrix_lem_270 (ρ : AuxNs2179 r) (ρ' : AuxNs2179 A.r) (v : Matrix σ ι ℚ) {x : ι → aux_sym_1917 auxDef_9505}
    (hx : ∀ i, AuxNs2717 I (x i))
    (b : ι → ℝ) : ρ'.M.rel ((aux_sym_3327 v fun i => aux_sym_6716 ρ' (x i) 0 (b i)) ⊔ pow σ (AuxNs187 ρ'))
      (pow σ (AuxNs187 ρ')) =
      ρ.M.rel ((aux_sym_3327 v fun i => auxDef_4415 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨aux_sym_1917.aux_sym_256, 0⟩))
        (pow σ (ρ.K ⟨aux_sym_1917.aux_sym_256, 0⟩)) := by
  let hom {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
    ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩
  let val := hom (Subtype.val (p := AuxNs2717 I))
  let aux_sym_3081 := hom fun y : Subtype (AuxNs2717 I) => A.pc y
  let fr := hom fun y : Subtype (AuxNs2717 I) => A.pr y
  let k₀ : Tag (Subtype (AuxNs2717 I)) := ⟨⟨_, of_finset_lem_146 I⟩, 0⟩
  have aux_sym_1626 := AuxNs2179.AuxNs504.aux_lem_343 (c := 1) (fun b a m => (A.agree (val ∘ b) (val ∘ a) m
    (fun k => (b k).c.2) fun i => (a i).c.2).trans (one_mul _).symm)
    (of_matrix_lem_60 v fun i => (ρ.pull val val).aux_lem_25097 (ρ'.pull aux_sym_3081 fr) k₀
      (fun y => ⟨aux_decl_870 (x i) y, (hx i).aux_decl_870 y⟩) 0 (b i)) (aux_lem_4371 k₀)
  rwa [ENNReal.coe_one, one_mul] at aux_sym_1626

theorem of_matrix_lem_111 {ρ : AuxNs2179 r} (m : AuxStruct305 ρ) (ρ' : AuxNs2179 A.r) (v : Matrix σ ι ℤ)
    {x : ι → aux_sym_1917 auxDef_9505}
    (hx : ∀ i, AuxNs2717 I (x i)) (β₀ : ι → ℝ) (β : ℝ) :
    aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (m.F (x i)).step (β - β₀ i)) =
      auxDef_12157 ρ' (v.map (↑)) x β₀ β := by
  simp only [m.step _ (hx _).1]
  rw [of_matrix_lem_292 m.W le_sup_right v (fun i => aux_lem_20811 ρ _ _ _ _) fun i => by
    simpa only [aux_eq_lem_15105] using aux_le_lem_5982 ρ ⟨aux_sym_1917.aux_sym_256, 0⟩ (aux_decl_870 (x i)) 0 (β - β₀ i),
    auxDef_12157, aux_sym_8131, of_matrix_lem_270 ρ ρ' _ hx]

end aux_sym_4249.AuxNs65.AuxNs4112
