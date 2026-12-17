import Proofs.Matrix.MatrixZmodPrime10
import Proofs.WittVector.MeasureWittZmodExists2

open Filter
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {Ω M : aux_sym_3844.{0} (aux_sym_7932 p)}

private theorem eq_of_zmod_lem_233 {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → AuxNs5727 Ω) (hL : ∀ z, (L z).aux_sym_9054 = (L 0).aux_sym_9054)
    {Φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ)
    (aux_sym_7843 : ∀ ξ ε, aux_sym_7087 (auxDef_4375 ((aux_decl_711 L D ε)⁻¹ * (aux_decl_711 L D ξ)⁻¹ * aux_decl_711 L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, aux_sym_7087 (auxDef_4375 (aux_decl_711 L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    ∃ u : AuxNs6210 (fun z => (L z).map h) D c, ∀ ξ, u.U ξ = aux_decl_711 (fun z => (L z).map h) D ξ := by
  obtain ⟨co, aux_sym_9011, g, g', aux_sym_1126, aux_sym_472⟩ := aux_lem_2543 (fun z => (L z).map h) D fun z => congrArg (aux_sym_2222 h) (hL z)
  refine ⟨⟨aux_decl_711 _ D, aux_eq_lem_14090 _ D, co, aux_sym_9011, g, g', aux_sym_1126, aux_sym_472, fun ξ ε => ?_, fun z => ?_⟩, fun _ => rfl⟩
  · have := (aux_iff_lem_240 h).2 (aux_sym_7843 ξ ε)
    have inv : ∀ η, Units.map (algHomDef_149 Φ).toMonoidHom (aux_decl_711 L D η)⁻¹ = (aux_decl_711 (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (eq_of_witt_lem_18 L D h η))
    rwa [aux_eq_lem_3124, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, eq_of_witt_lem_18 L D h] at this
  · have := (aux_iff_lem_240 h).2 (pt z)
    rwa [aux_eq_lem_3124, eq_of_witt_lem_18 L D h] at this

theorem aux_lem_23500 : primeEventuallyFilterDef_2 := by
  intro p _ m Ω M κ X Φ h hp
  obtain ⟨c₁, aux_sym_7843⟩ := X.witt_lem_5 hp
  obtain ⟨c₂, pt⟩ := X.aux_lem_5178 hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [aux_sym_7843, pt] with D aux_sym_7843 pt
  refine eq_of_zmod_lem_233 X.aux_sym_3472 (fun z => (X.eq_of_zmod_lem_60 z).trans (X.eq_of_zmod_lem_60 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (aux_sym_7843 (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
