module
public import Proofs.Measure.MeasureGaloisNumberField146
public import Proofs.Measure.MeasureGaloisNumberFieldEq101
public import Proofs.Measure.MeasureGaloisNumberFieldIff3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2492
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field
open aux_sym_4249.aux_sym_1256.aux_sym_1069

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_20858 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] {q₀ q₁ : ℕ} [NeZero q₀]
    [NeZero q₁] {q : ι → ℕ} [∀ z, NeZero (q z)] (X₀ : aux_sym_1797 → aux_sym_8728 E.w.D q₀) (X₁ : aux_sym_1797 → aux_sym_8728 E.w.D q₁)
    (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)) (h : AuxNs2909 (fun o => (X₀ o, X₁ o, fun z => X z o))) :
    E.auxDef_4480 (aux_sym_10491 X₀ X₁ X) := by
  let e : (∀ i, aux_sym_8728 E.w.D (aux_sym_9137 q₀ q₁ q i)) ≃ aux_sym_8728 E.w.D q₀ × aux_sym_8728 E.w.D q₁ × (∀ z, aux_sym_8728 E.w.D (q z)) :=
    Equiv.piOptionEquivProd.trans (Equiv.prodCongr (Equiv.refl _) Equiv.piOptionEquivProd)
  have hu := aux_lem_17925 h e.symm
  unfold AuxNs3964.auxDef_4480
  convert hu using 2 with o
  funext i
  rcases i with _ | _ | z <;> rfl

theorem zmod_lem_87 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e N : ℕ} [NeZero N] (aux_sym_8919 : r ≤ e)
    (A : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) (H' : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (V : aux_sym_1797 → aux_sym_8728 E.w.D N)
    (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e)) (h : AuxNs2909 (fun o => ((A o, H' o), (V o, fun z => T z o)))) :
    AuxNs2909 (fun o => (V o, (fun j => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))),
      fun z => T z o)) := by
  obtain ⟨h_step_10372, h_step_43910, hI⟩ := aux_sym_3104.1 h
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      AuxNs2909 (fun o (j : E.w.D) => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (AuxNs205.aux_decl_914 A H' h_step_10372).1
  have hW := key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' aux_sym_8919])
  have h_step_55675 : auxDef_10189 (fun o (j : E.w.D) => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) :
      ZMod (E.P ^ e * E.Υ ^ 4))) (aux_sym_352 A H') := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    simp only [h1, h2]
  have h_step_25859 := hI.mono h_step_55675 (aux_lem_22342 _)
  have hp := aux_sym_3104.2 ⟨hW, h_step_43910, h_step_25859⟩
  let e' : aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 4) × (aux_sym_8728 E.w.D N × (ι → aux_sym_8728 E.w.D (E.P ^ e))) ≃
      aux_sym_8728 E.w.D N × aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → aux_sym_8728 E.w.D (E.P ^ e)) :=
    { toFun := fun x => (x.2.1, x.1, x.2.2), invFun := fun x => (x.2.1, x.1, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact aux_lem_17925 hp e'

theorem zmod_eq_lem_106 (E : AuxNs3964 L) {r q : ℕ} [NeZero q] (hd : E.P ^ r ∣ q) (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797)
    (j : E.w.D) : E.aux_sym_81 r (fun ω j => -X ω j) o j = -ZMod.castHom hd (ZMod (E.P ^ r)) (X o j) := by
  rw [MeasureGaloisNs80.zmod_eq_lem_172, aux_eq_lem_55 hd, map_neg]

theorem aux_lem_31486 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (aux_sym_8919 : r ≤ e)
    (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (H H' : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (hU : AuxNs2909 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.auxDef_4480 (aux_sym_10491 (q := fun _ => E.P ^ e) (E.aux_sym_10502 X Y)
        (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T) := by
  have aux_sym_5488 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ aux_sym_8919) _
  have aux_sym_6653 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ aux_sym_8919
  let lift : aux_sym_8728 E.w.D (E.P ^ e) → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) := fun y j => (((y j).val : ℕ) : ZMod _)
  let aux_sym_1782 : aux_sym_1797 → (aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) × (ι → aux_sym_8728 E.w.D (E.P ^ e))) ×
      aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) := fun ω => ((Y ω, H ω, fun z => T z ω), H' ω)
  have h0 : AuxNs2909 (aux_sym_352 X aux_sym_1782) := aux_lem_17925 hU (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, hR, hI⟩ := aux_sym_3104.1 h0
  obtain ⟨hU', hI'⟩ := hI.aux_sym_4519 hX (fun x => Equiv.addRight (lift x.1.1))
  have h1 := aux_sym_3104.2 ⟨hU', hR, hI'⟩
  let c2 : aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) →+ aux_sym_8728 E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom aux_sym_5488 (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let c0 : aux_sym_8728 E.w.D (E.P ^ e) →+ aux_sym_8728 E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom aux_sym_6653 (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let f : aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × ((aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → aux_sym_8728 E.w.D (E.P ^ e))) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      (aux_sym_8728 E.w.D (E.P ^ r) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → aux_sym_8728 E.w.D (E.P ^ e))) :=
    AddMonoidHom.mk' (fun x => ((-c2 x.1 + c0 x.2.1.1, x.2.2), (x.1, x.2.1.2.2))) (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk, Prod.mk.injEq, and_true]
      abel)
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a, h'⟩, u, t⟩
    have hs : ∀ j, ∃ y, ZMod.castHom aux_sym_6653 (ZMod (E.P ^ r)) y = a j + c2 u j := fun j =>
      ZMod.ringHom_surjective _ _
    choose y hy using hs
    refine ⟨(u, ((y, 0, t), h')), ?_⟩
    have hc : c0 y = a + c2 u := funext hy
    show ((-c2 u + c0 y, h'), (u, t)) = ((a, h'), (u, t))
    rw [hc]
    congr 2
    abel
  have h2 := AuxNs2909.comp h1 (aux_lem_30302 f hsurj)
  have h3 : AuxNs2909 (fun o => ((E.aux_sym_81 r (fun ω j => -X ω j) o, H' o), (E.aux_sym_10502 X Y o, fun z => T z o))) := by
    convert h2 using 2 with o
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl rfl)
    funext j
    show E.aux_sym_81 r (fun ω j => -X ω j) o j =
      -ZMod.castHom aux_sym_5488 (ZMod (E.P ^ r)) (X o j + (((Y o j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))) +
      ZMod.castHom aux_sym_6653 (ZMod (E.P ^ r)) (Y o j)
    rw [zmod_eq_lem_106 E aux_sym_5488, map_add, map_natCast, aux_eq_lem_55 aux_sym_6653]
    ring
  exact aux_lem_20858 E _ _ T (zmod_lem_87 E aux_sym_8919 _ H' _ T h3)

theorem aux_lem_18389 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (aux_sym_8919 : r ≤ e)
    (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (H H' : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (hU : AuxNs2909 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.auxDef_4480 (aux_sym_10491 (q := fun _ => E.P ^ e) (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T) := by
  have aux_sym_5488 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ aux_sym_8919) _
  have aux_sym_6653 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ aux_sym_8919
  let lift : aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 4) :=
    fun x j => (((x j).val : ℕ) : ZMod _)
  let aux_sym_1782 : aux_sym_1797 → (aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → aux_sym_8728 E.w.D (E.P ^ e))) ×
      aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) := fun ω => ((X ω, fun z => T z ω), H' ω)
  let e₁ : ((aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → aux_sym_8728 E.w.D (E.P ^ e))) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ≃
      (aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      ((aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → aux_sym_8728 E.w.D (E.P ^ e))) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) :=
    { toFun := fun x => ((x.1.2.1, x.1.2.2.1), ((x.1.1, x.1.2.2.2), x.2)),
      invFun := fun x => ((x.2.1.1, x.1.1, x.1.2, x.2.1.2), x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h0 : AuxNs2909 (aux_sym_352 (aux_sym_352 Y H) aux_sym_1782) := aux_lem_17925 hU e₁
  obtain ⟨h_step_46316, hR, hI⟩ := aux_sym_3104.1 h0
  have hres := MeasureGaloisNs145.aux_lem_5862 E r aux_sym_6653 Y H h_step_46316
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      AuxNs2909 (fun o (j : E.w.D) => (((E.aux_sym_81 r Y o j).val + E.P ^ r * (H o j).val : ℕ) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (AuxNs205.aux_decl_914 (E.aux_sym_81 r Y) H hres).1
  have h_step_33477 : AuxNs2909 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) :=
    key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' aux_sym_8919])
  have h_step_55675 : auxDef_10189 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) (aux_sym_352 Y H) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have h3 : E.aux_sym_81 r Y ω = E.aux_sym_81 r Y ω' := by
      funext j
      rw [MeasureGaloisNs80.zmod_eq_lem_172, MeasureGaloisNs80.zmod_eq_lem_172, h1]
    funext j
    show (((E.aux_sym_81 r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
      (((E.aux_sym_81 r Y ω' j).val + E.P ^ r * (H ω' j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    rw [h3, h2]
  have hI2 := hI.mono h_step_55675 (aux_lem_22342 _)
  obtain ⟨hV, aux_sym_6526⟩ := hI2.aux_sym_4519 h_step_33477 (fun x => Equiv.addRight (lift x.1.1))
  have h1 := aux_sym_3104.2 ⟨hV, hR, aux_sym_6526⟩
  let c2 : aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) →+ aux_sym_8728 E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom aux_sym_5488 (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let f : aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 4) × ((aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → aux_sym_8728 E.w.D (E.P ^ e))) ×
      aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      (aux_sym_8728 E.w.D (E.P ^ r) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → aux_sym_8728 E.w.D (E.P ^ e))) :=
    AddMonoidHom.mk' (fun x => ((-c2 x.2.1.1, x.2.2), (x.1, x.2.1.2))) (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk])
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a, h'⟩, v, t⟩
    have hs : ∀ j, ∃ x, ZMod.castHom aux_sym_5488 (ZMod (E.P ^ r)) x = -a j := fun j => ZMod.ringHom_surjective _ _
    choose x hx using hs
    refine ⟨(v, ((x, t), h')), ?_⟩
    have hc : c2 x = -a := funext hx
    show ((-c2 x, h'), (v, t)) = ((a, h'), (v, t))
    rw [hc, neg_neg]
  have h2 := AuxNs2909.comp h1 (aux_lem_30302 f hsurj)
  have h3 : AuxNs2909 (fun o => ((E.aux_sym_81 r (fun ω j => -X ω j) o, H' o),
      (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X o, fun z => T z o))) := by
    convert h2 using 2 with o
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl rfl)
    funext j
    show E.aux_sym_81 r (fun ω j => -X ω j) o j = -ZMod.castHom aux_sym_5488 (ZMod (E.P ^ r)) (X o j)
    exact zmod_eq_lem_106 E aux_sym_5488 X o j
  exact aux_lem_20858 E _ _ T (zmod_lem_87 E aux_sym_8919 _ H' _ T h3)

end aux_sym_10207.AuxNs3964.AuxNs2492

end
