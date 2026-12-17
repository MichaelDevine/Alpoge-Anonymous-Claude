module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.ZMod.RingHomZmodPrimeExists
public import Proofs.Galois.GaloisNumberFieldMatrixEq13

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.AuxNs1073
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_of_zmod_card_lem (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] {κ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)]
    (aux_sym_2075 : (P : ℕ) ^ n ∣ q ∨ Fintype.card κ ≤ 1) (A : κ → aux_sym_1797 → aux_sym_8728 w.D q) (hA : AuxNs2909 fun o k => A k o)
    (E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun o i => E i o)
    (h_step_7257 : Indep (fun o i => E i o) fun o k => A k o) :
    AuxNs2909 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E ((), i.2) o + w.aux_sym_3555 P n (i.2 • aux_sym_1850 (w.aux_decl_33 1) (A i.1 o))) := by
  have hrd : ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L), w.aux_sym_3555 P n (τ • a) =
      ((w.ring_hom_zmod_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) a := by
    intro τ a
    rw [AuxNs1686.aux_sym_3555, dif_pos hP]
    rfl
  rcases aux_sym_2075 with aux_sym_2075 | hcard
  ·
    let aux_sym_6104 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) := fun τ =>
      (w.ring_hom_zmod_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)
    have hb : Function.Bijective (sumDef_37 (w.aux_decl_33 1) aux_sym_6104) := w.alg_hom_bijective_lem hP n
    let c : ZMod q →+* ZMod ((P : ℕ) ^ n) := ZMod.castHom aux_sym_2075 _
    let φ : (κ → aux_sym_8728 w.D q) →+ (κ → aux_sym_8728 w.D ((P : ℕ) ^ n)) :=
      { toFun := fun a k j => c (a k j)
        map_zero' := by
          funext k j
          simp
        map_add' := fun a b => by
          funext k j
          simp }
    have hφ : Function.Surjective φ := by
      intro y
      refine ⟨fun k j => (((y k j).val : ℕ) : ZMod q), funext fun k => funext fun j => ?_⟩
      show c _ = _
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hY : AuxNs2909 fun o => φ (fun k => A k o) := AuxNs2909.comp hA (aux_lem_30302 φ hφ)
    have hR : AuxNs2909 fun o (i : κ × (L ≃ₐ[ℚ] L)) => w.aux_sym_3555 P n (i.2 • aux_sym_1850 (w.aux_decl_33 1) (A i.1 o)) := by
      have h := of_ring_hom_zmod_lem_2 (w.aux_decl_33 1) aux_sym_6104 hb hY
      convert h using 1
      funext o i
      rw [hrd, zmod_sum_eq_of_ring_hom_lem]
      simp only [sumDef_37]
      refine Finset.sum_congr rfl fun j _ => ?_
      show _ = c (A i.1 o j) * _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have hRA : auxDef_10189 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => w.aux_sym_3555 P n (i.2 • aux_sym_1850 (w.aux_decl_33 1) (A i.1 o)))
        (fun o k => A k o) := by
      intro o o' h
      funext i
      have h1 := congrFun h i.1
      simp only at h1
      simp only [h1]
    have hRE := (Indep.mono h_step_7257 (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 _) hRA).symm
    have key := (Indep.aux_sym_4519 hR hRE fun e =>
      Equiv.addLeft (fun i : κ × (L ≃ₐ[ℚ] L) => e ((), i.2))).1
    convert key using 1
    funext o i
    simp only [Equiv.coe_addLeft, Pi.add_apply]
  · rcases isEmpty_or_nonempty κ with hκ | aux_sym_8036
    ·
      refine ⟨⟨∅, by intro o o' _; exact funext fun i => isEmptyElim i.1⟩, fun c => ?_⟩
      have hc : Fintype.card (κ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨c, fun f => funext fun i => isEmptyElim i.1⟩
      have aux_sym_3246 : ∀ o, (fun i : κ × (L ≃ₐ[ℚ] L) =>
          E ((), i.2) o + w.aux_sym_3555 P n (i.2 • aux_sym_1850 (w.aux_decl_33 1) (A i.1 o))) = c :=
        fun o => funext fun i => isEmptyElim i.1
      simp only [aux_sym_297, aux_sym_3246, Set.setOf_true, probReal_univ, hc]
      norm_num
    ·
      obtain ⟨aux_sym_5270⟩ := aux_sym_8036
      have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hcard
      let g : (κ → aux_sym_8728 w.D q) → Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n) :=
        fun a i => w.aux_sym_3555 P n (i.2 • aux_sym_1850 (w.aux_decl_33 1) (a aux_sym_5270))
      have key := (Indep.aux_sym_4519 hE h_step_7257 fun a => Equiv.addRight (g a)).1
      let e1 : Unit ≃ κ :=
        { toFun := fun _ => aux_sym_5270
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun k => Subsingleton.elim _ _ }
      let Φ : (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃ (κ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
        Equiv.arrowCongr (Equiv.prodCongr e1 (Equiv.refl _)) (Equiv.refl _)
      have aux_sym_4295 := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 key Φ
      convert aux_sym_4295 using 1
      funext o i
      obtain ⟨k, τ⟩ := i
      obtain rfl := Subsingleton.elim k aux_sym_5270
      rfl

end aux_sym_10207.AuxNs205.AuxNs1073
