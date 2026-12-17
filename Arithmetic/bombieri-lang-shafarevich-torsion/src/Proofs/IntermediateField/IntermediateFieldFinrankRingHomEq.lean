module
public import Proofs.General.AuxLemmas259

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open Module

namespace AuxNs1529

variable {E H : Type} [Field E] [Algebra aux_sym_7787 E] [AddCommGroup H] (Θ : AuxNs3784 E H)

private theorem aux_eq_lem_10778 : Θ.t 0 = 1 := by
  ext x
  obtain ⟨y, rfl⟩ := (Θ.t 0).surjective x
  have h := Θ.aux_sym_5575 0 0 y
  rw [add_zero] at h
  rw [AlgEquiv.one_apply]
  exact h.symm

private theorem aux_eq_lem_15386 (a b : H) : Θ.t (a + b) = Θ.t a * Θ.t b := AlgEquiv.ext (Θ.aux_sym_5575 a b)

private theorem aux_eq_lem_15028 (a : H) : Θ.t (-a) = (Θ.t a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← aux_eq_lem_15386, neg_add_cancel, aux_eq_lem_10778])

private theorem aux_lem_693 : Function.Injective Θ.t := by
  intro a b h
  have h1 : ∀ x, Θ.t (a - b) x = x := fun x => by
    rw [sub_eq_add_neg, aux_eq_lem_15386, aux_eq_lem_15028, h, mul_inv_cancel, AlgEquiv.one_apply]
  exact sub_eq_zero.mp (Θ.faithful _ h1)

private def auxDef_9494 (G : AddSubgroup H) : Subgroup (E ≃ₐ[aux_sym_7787] E) where
  carrier := Set.range fun a : G => Θ.t a
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp [aux_eq_lem_15386]⟩
  one_mem' := ⟨0, by simp [aux_eq_lem_10778]⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by simp [aux_eq_lem_15028]⟩

private theorem iff_of_alg_hom_lem_36 {G : AddSubgroup H} {σ : E ≃ₐ[aux_sym_7787] E} :
    σ ∈ auxDef_9494 Θ G ↔ ∃ a ∈ G, Θ.t a = σ := by
  show (∃ a : G, Θ.t a = σ) ↔ _
  exact ⟨fun ⟨a, h⟩ => ⟨a, a.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩

private def auxDef_4767 (G : AddSubgroup H) : G ≃ auxDef_9494 Θ G :=
  Equiv.ofBijective (fun a => ⟨Θ.t a, (iff_of_alg_hom_lem_36 Θ).mpr ⟨a, a.2, rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (aux_lem_693 Θ (congrArg Subtype.val h)), fun ⟨σ, hσ⟩ => by
      obtain ⟨a, ha, rfl⟩ := (iff_of_alg_hom_lem_36 Θ).mp hσ
      exact ⟨⟨a, ha⟩, rfl⟩⟩

private theorem aux_iff_lem_432 {G : AddSubgroup H} {x : E} :
    x ∈ FixedPoints.subfield (auxDef_9494 Θ G) E ↔ ∀ a ∈ G, Θ.t a x = x := by
  change x ∈ MulAction.fixedPoints (auxDef_9494 Θ G) E ↔ _
  simp only [MulAction.mem_fixedPoints, Subtype.forall, Subgroup.mk_smul, AlgEquiv.smul_def]
  constructor
  · intro h a ha
    exact h _ ((iff_of_alg_hom_lem_36 Θ).mpr ⟨a, ha, rfl⟩)
  · intro h σ hσ
    obtain ⟨a, ha, rfl⟩ := (iff_of_alg_hom_lem_36 Θ).mp hσ
    exact h a ha

private theorem finrank_card_eq_lem_2 [Finite H] (G : AddSubgroup H) :
    finrank (FixedPoints.subfield (auxDef_9494 Θ G) E) E = Nat.card G := by
  have : Finite (auxDef_9494 Θ G) := Finite.of_equiv G (auxDef_4767 Θ G)
  have := Fintype.ofFinite (auxDef_9494 Θ G)
  rw [FixedPoints.finrank_eq_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr (auxDef_4767 Θ G).symm]

private theorem finrank_card_eq_of_ring_hom_lem [Finite H] {G : AddSubgroup H} {F : Type} [Field F] [Algebra F E]
    (j : F →+* E) (h_step_34832 : algebraMap F E = j) (hj : ∀ x, x ∈ Set.range j ↔ ∀ a ∈ G, Θ.t a x = x) :
    finrank F E = Nat.card G := by
  have hmem : ∀ x, j x ∈ FixedPoints.subfield (auxDef_9494 Θ G) E := fun x =>
    (aux_iff_lem_432 Θ).mpr ((hj (j x)).mp ⟨x, rfl⟩)
  let i : F ≃+* FixedPoints.subfield (auxDef_9494 Θ G) E :=
    RingEquiv.ofBijective (j.codRestrict _ hmem) ⟨fun x y h => j.injective (congrArg Subtype.val h),
      fun ⟨y, hy⟩ => by
        obtain ⟨x, rfl⟩ := (hj y).mpr ((aux_iff_lem_432 Θ).mp hy)
        exact ⟨x, rfl⟩⟩
  rw [Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl E) (RingHom.ext fun x => by
      rw [RingHom.comp_apply, RingHom.comp_apply, h_step_34832]; rfl),
    finrank_card_eq_lem_2]

end AuxNs1529

open AuxNs1529 in
public theorem aux_lem_25653 : auxDef_12026 := by
  unfold auxDef_12026 AuxNs1529 auxDef_13793
  intro E H _ _ _ _ Θ
  refine ⟨fun G => ⟨IntermediateField.fixedField (auxDef_9494 Θ G), fun x => ?_⟩, ?_⟩
  · constructor
    · rintro ⟨y, rfl⟩ a ha
      have hy := y.2
      rw [IntermediateField.mem_fixedField_iff] at hy
      exact hy _ ((iff_of_alg_hom_lem_36 Θ).mpr ⟨a, ha, rfl⟩)
    · intro h
      refine ⟨⟨x, ?_⟩, rfl⟩
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      obtain ⟨a, ha, rfl⟩ := (iff_of_alg_hom_lem_36 Θ).mp hσ
      exact h a ha
  · intro F' F _ _ _ _ _ _ G G' j j' hGG' hj hj' hcomp
    letI : Algebra F E := j.toRingHom.toAlgebra
    letI : Algebra F' E := j'.toRingHom.toAlgebra
    haveI : IsScalarTower F' F E := IsScalarTower.of_algebraMap_eq fun x => (hcomp x).symm
    have hF : finrank F E = Nat.card G := finrank_card_eq_of_ring_hom_lem Θ j.toRingHom rfl hj
    have hF' : finrank F' E = Nat.card G' := finrank_card_eq_of_ring_hom_lem Θ j'.toRingHom rfl hj'
    have h_step_7012 := Module.finrank_mul_finrank F' F E
    have hidx : Nat.card G * G.relIndex G' = Nat.card G' := by
      simpa [AddSubgroup.relIndex_bot_left] using
        AddSubgroup.relIndex_mul_relIndex ⊥ G G' bot_le hGG'
    have hpos : 0 < Nat.card G := Nat.card_pos
    have h_step_47541 : 0 < Nat.card G' := Nat.card_pos
    have hrank : finrank F' F = G.relIndex G' := by
      rw [hF, hF', ← hidx, mul_comm (Nat.card G)] at h_step_7012
      exact Nat.eq_of_mul_eq_mul_right hpos h_step_7012
    have h_step_54859 : 0 < G.relIndex G' :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hidx; omega
    refine ⟨Module.finite_of_finrank_pos (hrank ▸ h_step_54859), hrank, fun a ha => ?_⟩
    have hinj : Function.Injective j := j.toRingHom.injective
    have hpres : ∀ (c : H) (x : F), ∃ z, j z = Θ.t c (j x) := fun c x => (hj _).mpr fun b hb => by
      rw [← Θ.aux_sym_5575, add_comm, Θ.aux_sym_5575, (hj (j x)).mp ⟨x, rfl⟩ b hb]
    choose s hs using hpres a
    let φ : F →ₐ[F'] F :=
      { toFun := s
        map_one' := hinj (show j (s 1) = j 1 by simp [hs])
        map_mul' := fun x y => hinj (show j (s (x * y)) = j (s x * s y) by simp [hs])
        map_zero' := hinj (show j (s 0) = j 0 by simp [hs])
        map_add' := fun x y => hinj (show j (s (x + y)) = j (s x + s y) by simp [hs])
        commutes' := fun c => hinj (show j (s (algebraMap F' F c)) = j (algebraMap F' F c) by
          rw [hs, hcomp, (hj' (j' c)).mp ⟨c, rfl⟩ a ha]) }
    have hbij : Function.Bijective φ := ⟨φ.toRingHom.injective, fun y => by
      obtain ⟨z, hz⟩ := hpres (-a) y
      refine ⟨z, hinj ?_⟩
      show j (s z) = j y
      rw [hs, hz, ← Θ.aux_sym_5575, add_neg_cancel, aux_eq_lem_10778, AlgEquiv.one_apply]⟩
    exact ⟨AlgEquiv.ofBijective φ hbij, fun x => hs x⟩

end aux_sym_5167.aux_sym_6953.Dual
