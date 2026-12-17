module

public import Proofs.Measure.MeasureLinearMapPrimeDefs
import Proofs.Measure.MeasureZmodPrime12
import Proofs.Measure.MeasurableMeasureIntegrable43

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1594
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112 AuxNs5822

theorem aux_le_lem_880 {L : Type*} [aux_sym_7861 L] {x y : aux_sym_6440 L} (hx : x.aux_sym_181 = 0)
    (h : ∀ t, 0 ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (y.step t)) x) : 0 ≤ aux_sym_6129 y x := by
  rw [aux_sym_6440.integral_lem_11]
  exact integral_nonneg fun t => by simpa only [hx, ite_self, sub_zero, Pi.zero_apply] using h t

theorem aux_eq_lem_5701 (Q : AuxNs6656 a) (i : AuxNs651 a b) : ∃ Q' : AuxNs6656 b, ∀ v, Q'.F v = i.aux_sym_4638 (Q.F v) :=
  ⟨{ F v := i.aux_sym_4638 (Q.F v)
     fld_196 g d hd := by rw [← i.aux_eq_lem_14431, Q.fld_196 g d hd]
     aux_sym_3689 c d hc := by rw [Q.aux_sym_3689 c d hc]
     mean := (aux_eq_lem_761 _ _ _).trans Q.mean
     aux_sym_4337 := (aux_eq_lem_5471 _ _ _ _).trans Q.aux_sym_4337
     aux_sym_4246 := by simp only [AuxNs651.aux_sym_4638, ← aux_sym_1736, Q.aux_sym_4246] }, fun _ => rfl⟩

theorem aux_eq_lem_658 {v : auxDef_270 p} {ψ : AuxNs781 p} (aux_sym_6589 : finsuppDef_53 p 1 v = 0) (hψ : AuxNs5229 p ψ) (h : ψ v = 1) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = v ∧ aux_decl_593 g (finsuppDef_53 p 0) = ψ ∧ aux_decl_593 g (finsuppDef_53 p 1) = finsuppDef_53 p 1 := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![v, e p 1 - ψ (e p 1) • v] ![ψ, finsuppDef_53 p 1]
    (by simp [Fin.forall_fin_two, hψ, aux_lem_23404]) (by simp [Fin.forall_fin_two, h, aux_sym_6589])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩

theorem aux_lem_21892 (X : AuxNs112 a) {z : M.F} (hz : ∀ g, aux_decl_593 g (finsuppDef_53 p 1) = finsuppDef_53 p 1 → a.aux_sym_4638 g z = z)
    (h : X.auxDef_9106 0 z) {v ψ} (aux_sym_6589 : finsuppDef_53 p 1 v = 0) (hψ : AuxNs5229 p ψ) (h' : ψ v ≠ 0) :
    aux_sym_6440.AuxNs5301 (X.F v) (X.H ψ) z := by
  obtain ⟨g, h₀, h₁, h₂⟩ := aux_eq_lem_658 (v := (ψ v)⁻¹ • v) (by simp [aux_sym_6589]) hψ (by simp [h'])
  have := aux_lem_16188 a g h
  rwa [hz g h₂, X.fld_196 g _ (aux_ne_zero_lem_5 0), X.fld_2958 g _ (aux_lem_23404 0), h₀, X.aux_sym_3689 _ _ (inv_ne_zero h'),
    show finsuppDef_53 p 0 ∘ₗ _ = ψ from h₁] at this

theorem aux_eq_lem_9163 (Q : AuxNs6656 a) (g : AuxNs6406 p) (hg : aux_decl_593 g (finsuppDef_53 p 1) = finsuppDef_53 p 1) :
    (a.comp (aux_sym_358 p)).aux_sym_4638 g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [AuxStruct247.aux_eq_lem_15653, Q.fld_196 _ _ (aux_ne_zero_lem_5 1), ← aux_eq_lem_10245, aux_eq_lem_10393 g (aux_lem_23404 1), hg]

end aux_sym_4249.aux_sym_1256.AuxNs1594
