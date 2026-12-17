import Proofs.NumberField.NumberFieldMatrixPrime3
import Proofs.IntermediateField.IntermediateFieldPolyMatrix31
import Proofs.Prime.PrimeMod17
import Proofs.General.AuxLemmas1679

set_option autoImplicit false
namespace aux_sym_4729.AuxNs5718
open aux_sym_6671
theorem aux_lem_33283 (x : auxDef_3123) (w : GaloisNumberFieldNs65.AuxNs4553) (a : X.auxDef_1254) {F : ℕ → ℕ} {S : aux_sym_10109} (g : AuxStruct114 F) (k : J.auxDef_2202 F) (n : AuxNs3439 F S) (e : primeComplexDef F S)
    (c : X.auxDef_5684 F) (s : X.auxDef_13383 F S) (d : X.auxDef_3701 F) (h : X.auxDef_1658 F S) (m : X.AuxNs6120 F S) : X.auxDef_12822 (aux_sym_8270 F) S := fun D R r₀ _ u v r2 l => by
  have l1 := J.aux_le_lem_12 g R
  have u1 := AuxNs6154.aux_lem_32202 u l1
  have aux_sym_1247 : ack 8 (F (F R)) ≤ aux_sym_8270 F R := (k _).trans (AuxNs6154.aux_le_lem_3286 g (k := 3) (by decide))
  obtain ⟨⟨c₁, c₂, a1, ζ, a2, a3⟩, b⟩ := x w S D (F (F R)) r₀ v ⟨a _ (u1.1.trans (J.aux_le_lem_12 g _)), e D _ u1 v,
    (n.nm D 3 _ u1 ⟨by decide, dvd_rfl, le_trans (by decide) u1.1⟩).ζ, fun t => ⟨s D _ (c D R u v t), d D _ (c D R u v t), h D _ (c D R u v t),
      fun j => m D _ j u1⟩⟩ r2 (l.trans (l1.trans (J.aux_le_lem_12 g _)))
  exact ⟨⟨c₁, c₂, a1.trans aux_sym_1247, ζ, AuxNs4961.aux_sym_7446 a2 aux_sym_1247, a3⟩, fun t => (b t).imp fun _ y => y.imp fun _ y => ⟨y.1.trans aux_sym_1247, y.2⟩⟩
end aux_sym_4729.AuxNs5718
