import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.Galois.GaloisIntermediateFieldMvpoly
import Proofs.IntermediateField.IntermediateFieldFinrankSubmoduleIff
set_option autoImplicit false

namespace AuxNs2186.AuxNs4258.C
open AuxNs2186.C
theorem aux_sym_6292 (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_7649 : aux_sym_9017.auxDef_12162) : AuxNs2186.C.auxDef_7226 := by
  intro n B h k K _ _ _ _ fg σ _ _ z D aux_sym_4243 _ μ l aux_sym_8277 _ cd p aux_sym_4494 lw
  obtain ⟨F, _, _, _, _, _, _, f1, f2, ge, tb, aux_sym_8177⟩ := aux_sym_2745 AuxNs5946.aux_sym_7787 aux_sym_8277 fg (GT.GaloisIntermediateFieldNs7.of_intermediate_field_lem_37 le_top fg)
  obtain ⟨D', h_step_34112, -⟩ := (aux_sym_7649 F K f2 σ z ((tb _ z).1 aux_sym_4243.tb)).1
  obtain ⟨c, c0, hc⟩ := (aux_sym_10921 k K fg σ z D aux_sym_4243).2.2 F σ z D' h_step_34112
  have e : ∀ m g, g * c ^ m ∈ aux_sym_6930 D' μ m ↔ g ∈ aux_sym_6930 D μ m := fun m g => (((aux_sym_10921 F K f2 σ z D' h_step_34112).1 μ m).1 _).trans (Iff.trans (forall_congr' fun O =>
    (imp_congr_left (aux_sym_8177 O).symm).trans (imp_congr_right fun d => forall₂_congr fun π _ => by
      rw [mul_right_comm]
      exact hc O ((aux_sym_8177 O).1 d) _ _ _)) (((aux_sym_10921 k K fg σ z D aux_sym_4243).1 μ m).1 g).symm)
  have w : ∀ m, Lw D' μ m ↔ Lw D μ m := fun m => and_congr_right fun _ => ⟨fun ⟨y, g, a, b, d⟩ => ⟨y, g / c ^ m, (tb _ y).2 a, div_ne_zero b (pow_ne_zero _ c0), fun x u => (e m _).1 (by
    rw [mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ c0)]
    exact d x u)⟩, fun ⟨y, g, a, b, d⟩ => ⟨y, g * c ^ m, (tb _ y).1 a, mul_ne_zero b (pow_ne_zero _ c0), fun x u => by
      rw [mul_right_comm]
      exact (e m _).2 (d x u)⟩⟩
  exact (h F K f2 σ z D' h_step_34112 μ l f1 (fun _ => ge) cd p (aux_sym_4494.imp fun _ t O d => t O ((aux_sym_8177 O).2 d)) ((w l).2 lw)).imp fun m a => ⟨a.1, (w m).1 a.2⟩
end AuxNs2186.AuxNs4258.C
