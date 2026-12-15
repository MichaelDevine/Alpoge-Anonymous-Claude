module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinear1008

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.CoreArithmeticNs3528.ArtinGaloisNs2200
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

def IsArtinGaloisLtPred2 (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a => a) (fun j => k + 1 + j)

abbrev ZmodStruct30 (k : ℕ) : Type := (a : {i : Fin G.n // (i : ℕ) < k}) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 a.1)

abbrev ZmodStruct56 (k : ℕ) : Type :=
  ((a : {i : Fin G.n // k < (i : ℕ)}) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 a.1)) × convexMeasureDef_696 D G.B₀ × convexMeasureDef_696 D G.PolynomialRingsNs134

def low (k : ℕ) (ω : towerBound) : ZmodStruct30 G k := fun a => G.X a.1 ω

def high (k : ℕ) (ω : towerBound) : ZmodStruct56 G k := (fun a => G.X a.1 ω, G.Z ω, G.R ω)

def absZmodDef_18 (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a => G.CoreArithmeticNs3984 a) (fun j => G.M (k + 1 + j))

instance h_step_hyp_31986 (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (absZmodDef_18 G k γ) := by
  rcases γ with a | j
  · exact G.val_fld_3210 _
  · exact G.val_fld_6640 _

def absZmodDef_2 (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : towerBound → convexMeasureDef_696 D (absZmodDef_18 G k γ) :=
  fun ω => zmodDef_370 b (absZmodDef_18 G k γ) (G.IsCoreArithmeticLtPred26 k (IsArtinGaloisLtPred2 G k γ) ω)

def IsAbsZmodLtPred (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ :=
  Sum.elim (fun a => G.CoreArithmeticNs3984 a) (fun j => if k + 1 + (j : ℕ) < G.n then G.CoreArithmeticNs3984 (k + 1 + j) else G.PolynomialRingsNs134)

instance h_step_hyp_41582 (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (IsAbsZmodLtPred G k γ) := by
  rcases γ with a | j
  · exact G.val_fld_3210 _
  · simp only [IsAbsZmodLtPred, Sum.elim_inr]
    split_ifs
    · exact G.val_fld_3210 _
    · exact G.val_fld_5416

def absZmodDef_38 (c₀ : ℤ) (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : towerBound → convexMeasureDef_696 D (IsAbsZmodLtPred G k γ) :=
  fun ω => zmodDef_370 b (IsAbsZmodLtPred G k γ) (G.IsCoreArithmeticLtPred8 c₀ k (IsArtinGaloisLtPred2 G k γ) ω)

end AnalyticZeroFree.Field.CoreArithmeticNs3528.ArtinGaloisNs2200
