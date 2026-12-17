module

public import Proofs.WittVector.MeasureWittSubmodule3
import Proofs.WittVector.MeasureWittZmodExists2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω M : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ}

private theorem nonempty_of_zmod_lem {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → AuxNs5727 Ω)
    (hL : ∀ z, (L z).aux_sym_9054 = (L 0).aux_sym_9054)
    {Φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ)
    (aux_sym_7843 : ∀ ξ ε, aux_sym_7087 (auxDef_4375 ((aux_decl_711 L D ε)⁻¹ * (aux_decl_711 L D ξ)⁻¹ * aux_decl_711 L D (ξ + ε)) • (L 0).up)
      (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, aux_sym_7087 (auxDef_4375 (aux_decl_711 L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (AuxNs6210 (fun z => (L z).map h) D c) := by
  obtain ⟨co, aux_sym_9011, g, g', aux_sym_1126, aux_sym_472⟩ :=
    aux_lem_2543 (fun z => (L z).map h) D fun z => congrArg (aux_sym_2222 h) (hL z)
  refine ⟨⟨aux_decl_711 _ D, aux_eq_lem_14090 _ _, co, aux_sym_9011, g, g', aux_sym_1126, aux_sym_472, fun ξ ε => ?_, fun z => ?_⟩⟩
  · change aux_sym_7087 (_ • aux_sym_2222 h (L 0).up) (aux_sym_2222 h (L 0).up) _
    rw [← eq_of_witt_lem_18 L D h, ← eq_of_witt_lem_18 L D h, ← eq_of_witt_lem_18 L D h, ← map_inv, ← map_inv, ← map_mul,
      ← map_mul, ← aux_eq_lem_3124, aux_iff_lem_240]
    exact aux_sym_7843 ξ ε
  · change aux_sym_7087 (_ • aux_sym_2222 h (L 0).up) (aux_sym_2222 h (L z).up) _
    rw [← eq_of_witt_lem_18 L D h, ← aux_eq_lem_3124, aux_iff_lem_240]
    exact pt z

theorem eventually_filter_exists_lem_5 (hp : p ≠ 2) (X : AuxNs2134 m Ω κ) {Φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (AuxNs6210 (n := m + 1) (fun z => (X.aux_sym_3472 z).map h) D c) := by
  obtain ⟨c₁, h₁⟩ := X.witt_lem_5 hp
  obtain ⟨c₂, h₂⟩ := X.aux_lem_5178 hp
  refine ⟨max c₁ c₂, (h₁.and h₂).mono fun D hD => nonempty_of_zmod_lem X.aux_sym_3472
    (fun z => (X.eq_of_zmod_lem_60 z).trans (X.eq_of_zmod_lem_60 0).symm) h
    (fun ξ ε => (hD.1 (ξ, ε)).mono (by gcongr; apply le_max_left))
    fun z => (hD.2 z).mono (by gcongr; apply le_max_right)⟩

end aux_sym_4249.AuxNs4096
