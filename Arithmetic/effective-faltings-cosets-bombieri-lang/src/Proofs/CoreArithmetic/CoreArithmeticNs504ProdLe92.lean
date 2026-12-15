module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs504
open NumberField Module TopologicalSpace Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs

private theorem prod_le_lem_92 (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ+) (i : ι) : w.bound (M i) ≤ w.bound (∏ j, M j) := by
  have hB := (hL F).2.1 w
  rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i), (hB _ _).2.1]
  have h1 := (hB (M i) 1).1
  have h2 := (hB (∏ j ∈ Finset.univ.erase i, M j) 1).1
  nlinarith

theorem LogAbsStruct4 (hL : WittSubspaceNs188) (hW : LogAbsStruct2) {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k}
    {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s) (D : V.SchemesCurvesNs8) (l : V.SchemesCurvesNs790) (f : Fin (q + 1) → V.K)
    (hl : D.IsLogAbsExistsPred14 l) (hf : ∀ i, D.IsSchemesCurvesMemPred18 (𝒜.U i) (f i)) (N : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F) (i : Fin (q + 1)),
      P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.supp_eventually_lem → (∀ j, w.norm (P.value_2 (𝒜.t i j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.value_2 (f i)))| ≤ Real.log (w.bound N') := by
  classical
  choose M hM using fun i => hW k V D l (𝒜.U i) (f i) s (𝒜.t i) hl (hf i) (𝒜.mvpolyPolyDef_1202 i) N
  refine ⟨∏ i, M i, fun F _ _ _ P w i hU hD hb => ?_⟩
  refine (hM i F P w hU hD hb).trans (Real.log_le_log ?_ (prod_le_lem_92 hL w M i))
  exact lt_of_lt_of_le one_pos ((hL F).2.1 w (M i) 1).1

end Arithmetic2.CompleteVarieties.CoreArithmeticNs504
