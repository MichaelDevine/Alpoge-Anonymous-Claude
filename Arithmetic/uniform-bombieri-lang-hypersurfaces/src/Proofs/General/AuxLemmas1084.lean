import Proofs.General.AuxLemmas1056
import Proofs.MvPolynomial.MvpolyLinIndepLinearMap
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly56
import Proofs.Valuation.ValuationMvpolyMatrixMem
import Proofs.Valuation.ValuationMvpolyAlgHomEq6
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly108
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq49
import Proofs.General.AuxLemmas222
import Proofs.Derivation.DerivationMvpolyPolyNeZero4
import Proofs.Derivation.DerivationMvpolyFinsetEq9
import Proofs.Kaehler.KaehlerMvpolyPoly
import Proofs.NumberField.NumberFieldDerivationKaehlerEqZero3
import Proofs.General.AuxLemmas963

namespace aux_sym_5167.AuxNs1180

open V.aux_sym_956

theorem aux_lem_28438 (h : AuxNs1888 fun n => 2 ^ 2 ^ (n + 12)) : AuxNs1889 ∧ AuxNs5216 ∧ AuxNs5459 := by
  have aux_sym_7269 := aux_lem_9035 aux_lem_22658
  obtain ⟨field, point, hyp⟩ := aux_sym_6674 AuxNs4873.aux_lem_4149 (le_refl 16)
    (aux_lem_10843 _ (fun _ => Nat.two_pow_pos _) h)
    (AuxNs5465 aux_lem_2389 AuxNs5459.AuxNs376.aux_sym_6796 aux_sym_7269)
  exact ⟨fun g M r e B X hd hX ne gen => field g M r B _ X hd hX ne fun n₀ =>
      aux_lem_24206 aux_sym_7269 M r e X B n₀ (fun j => (hd.2.1 j).1) gen,
    fun g M r e B hd F _ _ y hy ne => (point g M r B _ hd F y hy ne).imp_right fun ⟨X, a, b, c, d, no⟩ =>
      ⟨X, a, b, c, d, fun gen => no (aux_lem_24206 aux_sym_7269 M r e X B a (fun j => (hd.2.1 j).1) gen)⟩, hyp⟩

theorem aux_decl_147 : AuxNs5782.auxDef_13547 :=
  AuxNs5782.aux_lem_6449 aux_lem_18667 aux_lem_19259

theorem aux_sym_7810 : AuxNs112 := aux_lem_7668 aux_decl_147

end aux_sym_5167.AuxNs1180
