module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Topology.FilterDistNnreal4
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_exists_lem_561 {D : Type} [Fintype D] [DecidableEq D] {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    (X : aux_sym_1797 → aux_sym_8728 D q) (hX : AuxNs2909 X) (M : ℕ) :
    ∃ aux_sym_2741 : Fin M → aux_sym_1797 → aux_sym_8728 D q₁, AuxNs2909 fun ω => (X ω, fun k => aux_sym_2741 k ω) := by
  obtain ⟨E, hE, hind⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 (Fin M → aux_sym_8728 D q₁) hX.1
  exact ⟨fun k ω => E ω k, aux_sym_4249.aux_sym_1256.aux_sym_3104.2 ⟨hX, hE, hind.symm⟩⟩

open Classical

variable (E : AuxNs3964 L)

instance h_step_52296 : Nonempty E.S.X := ⟨E.S.aux_sym_344 0⟩

def auxDef_4623 (u : E.w.W.M.F) : E.S.X := E.S.aux_sym_344 (E.A • u)

structure AuxNs6642 where
  m : ℕ
  r : ℕ
  q : ℕ
  [hq : NeZero q]
  q₁ : ℕ
  [hq₁ : NeZero q₁]
  M : ℕ
  σ : ℕ → ℝ
  τ : L ≃ₐ[ℚ] L
  i : ℕ
  f : ℕ
  X : aux_sym_1797 → aux_sym_8728 E.w.D q
  aux_sym_2741 : Fin M → aux_sym_1797 → aux_sym_8728 E.w.D q₁
  q₁_eq : q₁ = q / E.Υ
  aux_sym_4649 : 1 ≤ M
  fld_1701 : 1 ≤ m
  r_le : r ≤ m
  fld_90 : (m : ℝ) ≤ E.Z
  m_le_n : m ≤ E.sc.n
  fld_670 : Antitone σ
  fld_1136 : ∀ j, σ j ≤ E.A
  fld_2615 : ∀ j, r ≤ j → σ j = 0
  fld_1537 : ∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)
  fld_1931 : ∀ j, σ j - σ (j + 1) ≤ E.expDef_32 (E.aux_sym_7328 - E.m₁)
  aux_sym_5094 : i + E.m₁ < E.aux_sym_7328
  aux_sym_1246 : f ≤ r
  adm : aux_sym_7570 E.w E.sc m q
  side : E.auxDef_6628 m (2 * r) q
  aux_sym_2672 : (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2)
  aux_sym_4795 : AuxNs2909 fun ω => (X ω, fun k => aux_sym_2741 k ω)

namespace AuxNs6642

attribute [instance] AuxNs6642.hq AuxNs6642.hq₁

variable {E} (F : E.AuxNs6642)

def V : (L ≃ₐ[ℚ] L) × ℕ := E.auxDef_12773 (F.τ, F.i)

def y : aux_sym_4209 L := E.aux_sym_205 (aux_sym_7240 F.τ F.i F.f)

def s : aux_sym_4209 L := E.aux_sym_205 (aux_sym_7240 F.τ F.i F.f + aux_sym_7240 F.V.1 F.V.2 F.r)

def aux_sym_5344 : aux_sym_4209 L := E.aux_sym_8338 (E.algHomDef_224 F.σ F.r F.V)

def aux_decl_54 : aux_sym_4209 L := E.aux_sym_8338 (E.algHomDef_114 (fun _ => F.σ) F.r)

def c : aux_sym_4209 L :=
  E.aux_sym_8338 fun τ' j k => if (τ', j) = F.V then 0 else E.algHomDef_114 (fun _ => F.σ) F.r τ' j k

def aux_sym_4298 : E.w.W.M.F := E.ℛ.aux_sym_3555 F.y F.q F.X

def aux_sym_7479 : E.w.W.M.F := aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 k)

def Y : E.w.W.M.F := F.aux_sym_4298 ⊞₂ F.aux_sym_7479

def p : E.w.W.M.F := E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X ⊞₂ aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 k)

def aux_sym_3549 (k : Fin F.M) : E.w.W.M.F := E.ℛ.aux_sym_3555 F.c F.q (E.aux_sym_10502 F.X (F.aux_sym_2741 k))

def C : E.w.W.M.F := aux_sym_4518 Finset.univ F.aux_sym_3549

def aux_sym_1951 : E.w.W.M.F := (F.M : ℝ≥0)⁻¹ • F.C

def aux_decl_458 : ℝ := aux_sym_2804 (E.ℛ.aux_sym_3555 F.c F.q F.X)

def auxDef_2214 : ℝ := F.aux_decl_458 ^ 2 * (1 - (F.M : ℝ)⁻¹)

def aux_sym_9900 (k : Fin F.M) : E.S.X := E.auxDef_4623 (F.p ⊞₂ F.aux_sym_3549 k)

def x' : E.S.X := E.auxDef_4623 (F.p ⊞₂ F.aux_sym_1951)

def aux_sym_2528 : E.S.X := aux_sym_141.AuxNs3382.aux_sym_181 Finset.univ F.aux_sym_9900

end AuxNs6642

end aux_sym_10207.AuxNs3964

end
