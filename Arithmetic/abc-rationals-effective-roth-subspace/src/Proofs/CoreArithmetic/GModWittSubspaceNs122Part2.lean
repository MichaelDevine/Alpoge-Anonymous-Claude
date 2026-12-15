import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeZmod28
import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmetic364

open Filter Topology
open scoped NNReal
noncomputable section
namespace Arithmetic2.G
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs WittSubspaceNs304 CoreArithmeticNs3364)

section h_step_hyp_16394
variable {ι : Type} (dep : ι → ℕ)

abbrev WittSubspaceNs122 : Type := MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep

def WittSubspaceNs122.core_arithmetic_mem_lem_6 {dep : ι → ℕ} (β : WittSubspaceNs122 dep) : ι := β.1.1

def WittSubspaceNs122.coreArithmeticDef_96 {dep : ι → ℕ} (β : WittSubspaceNs122 dep) : ℕ := β.1.2

abbrev MatrixLinearNs1586 : Type := WittSubspaceNs122 dep × Bool

def matrix_linear_exists_lem {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : MatrixLinearNs1586 dep → M) : MatrixLinearNs1586 dep → M
  | (β, false) => E (β, false) + y (WittSubspaceNs122.core_arithmetic_mem_lem_6 β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : WittSubspaceNs122 dep → ℝ≥0) : MatrixLinearNs1586 dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = WittSubspaceNs122.coreArithmeticDef_96 q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def absDef [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : WittSubspaceNs122 dep => WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ T).card

structure CoreArithmeticModNs (V : Type) where
  y : V
  s : WittSubspaceNs122 dep → ℝ≥0
  t : WittSubspaceNs122 dep → ℝ≥0
  β : ℝ

variable {dep}

def CoreArithmeticModNs.map {V V' : Type} (f : V → V') (x : CoreArithmeticModNs dep V) : CoreArithmeticModNs dep V' := ⟨f x.y, x.s, x.t, x.β⟩

def primeZmodDef_38 [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p}
    {n : ℕ} (ζ : Heights.SchemesCurvesNs758 W n) (E : MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)) (σ : ℝ)
    (x : CoreArithmeticModNs dep (ι → ZMod (p ^ n))) : W.M.Sub Unit :=
  (ζ (matrix_linear_exists_lem dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def absDef_576 {V V' : Type} (f : V → V') : CoreArithmeticNs2806 ι V → CoreArithmeticNs2806 ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace CoreArithmeticNs3364
variable (dep) (s : CoreArithmeticNs3364) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]

def convex_measure_eq_lem_7024 (β : WittSubspaceNs122 dep) (α : ℝ) : CoreArithmeticModNs dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩

def core_arithmetic_prop_lem_2 (ω : ι → ℝ≥0) (γ : ℝ) : CoreArithmeticModNs dep V := ⟨0, 0, fun β => ω (WittSubspaceNs122.core_arithmetic_mem_lem_6 β), γ * s.N⟩

def sum_ne_zero_of_abs_lem (z : V) (T : Finset ι) (θ : ℝ) : CoreArithmeticModNs dep V :=
  ⟨z, fun β => if WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ T then 1 else 0, 0, absDef dep T * s.A - θ * s.N⟩

def coreArithmeticDef_504 (β : WittSubspaceNs122 dep) : ArtinGaloisJoinNs (CoreArithmeticModNs dep V) := .atom (convex_measure_eq_lem_7024 dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩

def M : ArtinGaloisJoinNs (CoreArithmeticModNs dep V) :=
  match (Finset.univ : Finset (WittSubspaceNs122 dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .coreArithmeticDef_104 (coreArithmeticDef_504 dep s β) (l.map (coreArithmeticDef_504 dep s))

def CoreArithmeticNs16 : ArtinGaloisJoinNs (CoreArithmeticModNs dep V) :=
  M dep s ⊓ .coreArithmeticDef_30 (.atom (core_arithmetic_prop_lem_2 dep s 1 1)) ((Finset.univ : Finset (WittSubspaceNs122 dep)).toList.map fun β =>
    .atom (convex_measure_eq_lem_7024 dep β (s.A + s.ε * s.N)))

def S : CoreArithmeticNs2806 ι V → ArtinGaloisJoinNs (CoreArithmeticModNs dep V)
  | .t z T θ => (M dep s ⊓ .atom (sum_ne_zero_of_abs_lem dep s z T θ)) ⊔ CoreArithmeticNs16 dep s
  | .c ω γ => (M dep s ⊓ .atom (core_arithmetic_prop_lem_2 dep s ω γ)) ⊔ CoreArithmeticNs16 dep s

end CoreArithmeticNs3364

end h_step_hyp_16394

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}

def zmodDef_250 (s : CoreArithmeticNs3364) (ζ : Heights.SchemesCurvesNs758 W n) (E : MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)) (σ : ℝ)
    {V : Type} (y : V → ι → ℤ) (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) : W.M.Sub Unit :=
  (x.polynomial_rings_eq_lem_4 fun a => CoreArithmeticNs3364.S dep s (absDef_576 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
    (primeZmodDef_38 ζ E σ)

end Mod

end Arithmetic2.G
