module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.General.CardEq
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical

variable (E : AuxNs3964 L)

def algHomIndicatorDef (τ : L ≃ₐ[ℚ] L) (i : ℕ) (s : ℕ → ℝ) : aux_sym_4209 L :=
  fun τ' k μ => if τ' = τ then (s k).toNNReal * (E.aux_sym_3794 i).indicator 1 μ else 0

structure AuxNs1635 where
  m : ℕ
  m' : ℕ
  r : ℕ
  σ : ℕ → ℝ
  α : ℕ → ℝ
  τ : L ≃ₐ[ℚ] L
  i : ℕ
  v : AuxNs4072 L
  S : aux_sym_141.AuxNs5544.AuxNs6424
  X : aux_sym_141.AuxNs5544.AuxNs4832 S E.w.D
  fld_1701 : 1 ≤ m
  aux_sym_2600 : m ≤ m'
  r_le : r ≤ m'
  fld_2145 : (m' : ℝ) ≤ E.Z
  fld_2649 : m' ≤ E.sc.n
  aux_sym_5094 : i < E.aux_sym_7328
  fld_670 : Antitone σ
  fld_1136 : ∀ j, σ j ≤ E.g.β * E.Z
  fld_2615 : ∀ j, r ≤ j → σ j = 0
  fld_223 : ∀ j, r ≤ j → α j = 0
  aux_sym_2839 : ∀ j, α j ≤ σ j
  aux_sym_5068 : ∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.expDef_32 i)
  aux_sym_5281 : S.P = E.P
  fld_537 : S.υ = E.υ
  r_eq : S.r = r
  aux_sym_10919 : E.AuxNs2627 m (E.aux_sym_8338 v) (S.N 0)
  fld_2063 : E.AuxNs2627 m (E.aux_sym_8338 v) S.Ω
  adm : ∀ j ≤ r, aux_sym_7570 E.w E.sc m' (S.N j)
  fld_755 : aux_sym_7570 E.w E.sc m' S.aux_sym_3030
  side : ∀ j ≤ r, E.AuxNs421 m r (S.N j)
  fld_1125 : E.AuxNs421 m r S.Ω
  aux_sym_2393 : E.Υ * S.aux_sym_3030 ≤ S.N r
  aux_sym_9825 : E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ S.aux_sym_3030
  fld_2561 : E.Υ * S.Ω ≤ S.aux_sym_3030
  top_le : S.N 0 * E.Υ ≤ E.top
  fld_1643 : (S.Ω : ℝ) * E.Υ ≤ 2 * Real.exp (E.Z ^ 2)

namespace AuxNs1635

variable {E} (F : E.AuxNs1635)

def B : E.w.W.M.F := E.ℛ.aux_sym_3555 (E.aux_sym_8338 F.v) (F.S.N 0) (F.X.X 0)

def aux_sym_594 : E.w.W.M.F := E.ℛ.aux_sym_3555 (E.aux_sym_8338 F.v) F.S.Ω F.X.aux_sym_1535

def e (j : ℕ) : aux_sym_4209 L := E.algHomIndicatorDef F.τ F.i fun k => F.α (k + j) / (E.A : ℝ)

def γ : ℝ := E.auxDef_5233 * ∑ j ∈ Finset.range F.r, F.α j * (F.v F.τ F.i j : ℝ)

def u : E.w.W.M.F := E.A • E.finsetDef_88 (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j)

def finsetDef_305 : E.w.W.M.F := aux_sym_4518 Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • aux_sym_9505 E.w.W (F.X.X' j)

def auxDef_5833 : E.w.W.M.F := E.finsetDef_11 F.σ F.r F.X.aux_sym_1535 ⊞₂ (F.σ 0).toNNReal • aux_sym_9505 E.w.W F.X.V

end AuxNs1635

end aux_sym_10207.AuxNs3964

end
