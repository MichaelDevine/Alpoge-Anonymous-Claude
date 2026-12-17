module
public import Proofs.WittVector.MeasureWittMatrix8
public import Proofs.Measure.MeasurableMeasureMatrix13
public import Proofs.WittVector.MeasureWittMatrix7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs4647
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs829.AuxNs2881

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {ξ : matrixZmodNnrealDef_2 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem aux_le_lem_3700 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (hc : nnrealDef_51 (m + 1) c)
    {η : aux_sym_3096 p W.M} (hη : WittNnrealStruct S ι hφ (X := X) (U := U) ξ c η) (hfc : AuxNs3837 p (aux_sym_10075 c U)) :
    ∀ y, nnrealDef_51 (m + 1) y → AuxNs3837 p (aux_sym_10075 y U) → nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 y U) →
      primeSumDef p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) ≤
        AuxNs4528.aux_sym_281 OnePoint.infty (zmodDef_173 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω)) η := by
  intro y hy hfy hgy
  obtain ⟨w, hsplit, h_step_20801, aux_sym_1515⟩ :=
    AuxNs3349.le_of_nnreal_lem_187 S ι hφ hU hUI ok hX hc hfc hy hfy hgy
  have hcst := AuxNs3349.aux_eq_lem_10662 S ι hφ hU hUI ok hξ hX hc hη h_step_20801
  have aux_sym_903 := AuxNs4528.aux_le_lem_10053 η OnePoint.infty (auxDef_3521 hφ (X := X) r).aux_sym_9054 w
  rw [hη.fld_543, ← hsplit, hcst] at aux_sym_903
  linarith

end aux_sym_10207.AuxNs829.AuxNs4647
