import Proofs.NumberField.NumberFieldFinrankNorm2

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_5167.aux_sym_10058.AuxNs263

namespace AuxNs2250

theorem le_of_ennreal_nnreal_lem_4 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem matrix_ne_lem_3 {A₀ : aux_sym_279} {F : Type} [Field F] [NumberField F] (B : AuxNs4244 A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.aux_sym_2528 ℓ U) (B.aux_sym_2528 ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (AuxNs2399.aux_le_lem_9646 _ _ le_sup_right)
  rw [B.fld_1415 ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end AuxNs2250

open AuxNs2250 in
theorem aux_lem_32896 : AuxNs3717 → AuxNs2250 := by
  intro h A ℓ a U U' V ha hU hU'
  unfold AuxNs4244.auxDef_13309 AuxNs4244.auxDef_9267
  exact le_of_ennreal_nnreal_lem_4 (AuxNs6456.aux_le_lem_9290 _ _ _ _)
    (matrix_ne_lem_3 A.B ℓ ha U V) (matrix_ne_lem_3 A.B ℓ ha U' V) ((h A U U' hU hU').1 ℓ)

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
