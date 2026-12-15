import Proofs.WittSubspace.AllDegreesFormCalculusWittSubspaceNs46Part2
import Proofs.MatrixLinear.ConstantTuplePolynomialRingsLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section h_step_hyp_43036
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → WittSubspaceNs46 p)

def submoduleAbsSubmoduleDef_4 : CoreArithmeticNs2806 ι V → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N)
  | .t z T θ => (submoduleDef_36 dep _ (y z) (wittSubspaceDef_564 T) (θ * N)).comap (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype
  | .c ω γ => (IsSubmoduleAbsLtPred2 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype

def submoduleAbsDef_22 : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N)
  | .atom a => submoduleAbsSubmoduleDef_4 p dep N y a
  | .sup x x' => submoduleAbsDef_22 x ⊓ submoduleAbsDef_22 x'
  | .inf x x' => submoduleAbsDef_22 x ⊔ submoduleAbsDef_22 x'

def finrankSubmoduleDef_10 (x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) : ℝ :=
  ((Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (submoduleAbsDef_22 p dep N y x') : ℝ) -
    Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (submoduleAbsDef_22 p dep N y x ⊓ submoduleAbsDef_22 p dep N y x' : Submodule _ _)) /
    Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N)

def IsMvpolyPolyPrimeExistsPred58 (w : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) : Prop :=
  ∃ h : Q ∈ submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N, (⟨Q, h⟩ : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) ∈ submoduleAbsDef_22 p dep N y w
end h_step_hyp_43036

def mvpolyPolyDef_534 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) :
    ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def IsAbsMvpolyPolyLePred4 (n : ℕ) (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) :
    CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ Unit s → WittSubspaceNs46 p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : WittSubspaceNs46 p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : WittSubspaceNs46 p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : WittSubspaceNs46 p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : WittSubspaceNs46 p) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def mvpolyPolyDef_328 (n : ℕ) (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι)
    (v : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)) : CombinatoricsGraphNs618 ι κ Unit s → WittSubspaceNs46 p :=
  ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - absDef_140 ι κ Unit n s l) (IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl v)
end values

section val_fld_4702
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def IsAbsMvpolyPolyLePred6 (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0

open Classical in
def IsAbsLePred42 (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end val_fld_4702

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
