import Proofs.Scheme.SchemeIntermediateFieldDerivationEq2

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126
open AuxNs6399

namespace SchemeIntermediateFieldNs5

theorem aux_lem_200 {X : Scheme.{0}} (b : X ⟶ Spec (.of ℚ)) [LocallyOfFiniteType b] (O : X.Opens) (h : IsAffineOpen O)
    {L : Type} [Field L] (ρ : Γ(X, O) →+* L) : ∃ s : Finset Γ(X, O), ∀ C : Subring L, (∀ q : ℚ, (q : L) ∈ C) →
      (∀ x ∈ s, ρ x ∈ C) → ∀ x, ρ x ∈ C := by
  have f : (b.appLE ⊤ O le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType b inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨O, h⟩ le_top
  let _ := (b.appLE ⊤ O le_top).hom.toAlgebra
  obtain ⟨s, hs⟩ := f.out
  refine ⟨s, fun C hq hC x => ?_⟩
  have hx : x ∈ Algebra.adjoin Γ(Spec (.of ℚ), ⊤) (s : Set Γ(X, O)) := hs.ge trivial
  induction hx using Algebra.adjoin_induction with
  | mem x m => exact hC x m
  | algebraMap r =>
    obtain ⟨q, rfl⟩ := (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.surjective r
    have := eq_ratCast ((ρ.comp (algebraMap Γ(Spec (.of ℚ), ⊤) Γ(X, O))).comp
      (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.toRingHom) q
    exact (show ρ _ = _ from this) ▸ hq q
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q

def aux_decl_255 {K L : Type} [Field K] [Field L] [Algebra K L] (d : Derivation K L L) : Subring L where
  carrier := {x | d x = 0}
  mul_mem' p q := by simp_all
  one_mem' := by simp
  add_mem' p q := by simp_all
  zero_mem' := by simp
  neg_mem' p := by simp_all

end SchemeIntermediateFieldNs5

theorem aux_lem_9477 (h : AuxStruct186) : auxDef_11444 := by
  classical
  intro K L _ _ _ _ Φ d S U hU
  obtain ⟨γ, g⟩ := h.fld_2305 K L Φ d S
  obtain ⟨y, n⟩ := aux_decl_415 S hU
  obtain ⟨T, aux_sym_4469, h_step_34083⟩ := (g y n.1).2.2.2
  have co := (aux_sym_8186 Φ.toAuxStruct323).2.1
  have ul := aux_sym_6007.fld_1671 Φ.X
  have ev : ∀ᶠ z in nhds y, AuxNs5534 z (Φ.aux_decl_95 y / Φ.aux_decl_95 z) ∧ ∀ f ∈ T, f ∈ aux_sym_5398 z :=
    (co y).and ((eventually_all_finset T).2 fun f m => (ul.1 f).1.mem_nhds (aux_sym_4469 f m))
  obtain ⟨_, ⟨O, aux_sym_3151, rfl⟩, aux_sym_10865, sub⟩ := Φ.X.isBasis_affineOpens.mem_nhds_iff.1 ev
  have aux_sym_5207 : genericPoint Φ.X ∈ O := ((genericPoint_spec Φ.X).specializes (Set.mem_univ _)).mem_open O.2 aux_sym_10865
  have aux_sym_8180 := n.1.mem_open O.2 aux_sym_10865
  obtain ⟨ρ, hρ⟩ := hom O aux_sym_5207 aux_sym_8180
  obtain ⟨s, hs⟩ := SchemeIntermediateFieldNs5.aux_lem_200 (Φ.π ≫ Φ.b) O aux_sym_3151 ρ
  obtain ⟨-, sec, fr⟩ := aux_sym_6007.sections' ℚ Φ.X (Φ.π ≫ Φ.b) O aux_sym_5207
  have reg := fun a z m => (ul.2.2 O aux_sym_5207 a z m).1
  refine ⟨s.image ρ, γ y, ?_, ?_, fun U' r m => ?_⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩
    exact aux_lem_40 (n.2 _ (reg a y aux_sym_10865)) (hρ a)
  · by_contra! z
    have all : ∀ a, d (ρ a) = 0 := hs (SchemeIntermediateFieldNs5.aux_decl_255 d) (fun q => by
      rw [← map_ratCast (algebraMap K L)]; exact d.map_algebraMap _) fun x m => z _ (Finset.mem_image_of_mem _ m)
    obtain ⟨f, aux_sym_2417, e, sl, aux_sym_2519⟩ := aux_lem_310 S
    obtain ⟨f', hf⟩ := ex aux_sym_2417
    obtain ⟨e', he⟩ := ex aux_sym_2519.2.1
    obtain ⟨_, ⟨_, a, rfl⟩, a0, aux_sym_5436, _, b, aux_sym_8738⟩ := (fr aux_sym_3151).1 _ aux_sym_8180 f aux_sym_2417
    have h_step_17221 := (aux_iff_lem_6 (hρ a)).2 ⟨a0, reg a _ aux_sym_8180, aux_sym_5436⟩
    have := all b
    rw [aux_lem_361 (hρ b) (aux_sym_8738 ▸ mul (hρ a) hf), d.leibniz, all, smul_zero, add_zero, smul_eq_mul] at this
    have k := (g _ specializes_rfl).2.2.1 f e f' e' sl hf he
    rw [(mul_eq_zero.1 this).resolve_left h_step_17221, zero_pow Φ.pos.ne'] at k
    exact pow_ne_zero _ (mul_ne_zero ((aux_iff_lem_6 he).2 aux_sym_2519) (g _ specializes_rfl).1) k.symm
  · have val : ∀ f, (∀ z ∈ O, f ∈ aux_sym_5398 z) → ∃ w ∈ U', algHomDef_4 S.q f w := fun f hf => by
      obtain ⟨_, a, rfl⟩ := (sec f).2 hf
      exact ⟨ρ a, hs U'.toSubring r (fun x aux_sym_4537 => m _ (Finset.mem_image_of_mem _ aux_sym_4537)) a, hρ a⟩
    refine ⟨h_step_34083 U' fun f aux_sym_2417 => val f fun z aux_sym_7331 => (sub aux_sym_7331).2 f aux_sym_2417, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩
    have sl : ∀ z ∈ O, ∃ e ∈ aux_sym_5398 z, Φ.AuxNs215 (Φ.aux_decl_95 y) (Φ.X.presheaf.germ O _ aux_sym_5207 a) e := fun z aux_sym_7331 => by
      obtain ⟨e, aux_sym_5495, aux_sym_3644⟩ := (aux_sym_6007.fld_2580 Φ.toAuxStruct314 z).2.2.2 _ (reg a z aux_sym_7331)
      refine ⟨_, mul_mem (mul_mem aux_sym_5495 ((aux_sym_8186 Φ.toAuxStruct323).2.2 z).1) (sub aux_sym_7331).1.2.2, aux_sym_3644.trans ?_⟩
      rw [inv_div, mul_assoc, div_mul_cancel₀ _ (aux_ne_zero_lem_300 co y), AuxStruct323.aux_decl_95, mul_assoc,
        mul_div_cancel₀ _ (aux_ne_zero_lem_300 (aux_sym_8186 _).1 z)]
    obtain ⟨e, -, aux_sym_3644⟩ := sl y aux_sym_10865
    obtain ⟨w, aux_sym_4542, hw⟩ := val e fun z aux_sym_7331 => by
      obtain ⟨e', aux_sym_5495, h_step_24472⟩ := sl z aux_sym_7331
      rwa [mul_right_cancel₀ (aux_ne_zero_lem_300 co y) (smul_left_injective Φ.K Φ.ne (aux_sym_3644.symm.trans h_step_24472))]
    rw [AuxNs336 g n.1 aux_sym_3644 (hρ a) hw U']
    exact mul_le_of_le_one_left' ((U'.valuation_le_one_iff _).2 aux_sym_4542)

end aux_sym_5167.AuxNs99.aux_sym_5586
