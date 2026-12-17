import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs1134

open CategoryTheory AlgebraicGeometry Topology IntermediateField

variable {F : Type} [Field F] (C : AuxNs2369 F)

lemma aux_sym_7565 (h_step_54773 : polyIdealRingHomDef) (h_step_12645 : subalgebraDef_19) (h_step_20001 : AuxNs4495) (x : C.X) :
    ∃ (U : C.X.Opens) (B : Subalgebra F C.field) (z : C.field), x ∈ U ∧
      (B : Set C.field) = aux_decl_58 U ∧ IsDedekindDomain B ∧ IsFractionRing B C.field ∧
      Transcendental F z ∧ FiniteDimensional F⟮z⟯ C.field := by
  obtain ⟨U, B, z, hx, -, hB, hc⟩ :=
    h_step_20001 F C.field C.X C.hom (RingEquiv.refl _) (fun _ => rfl) x
  have h_step_28773 := h_step_12645 F C.field B z hc
  obtain ⟨hfr, hz, het⟩ := hc
  have h_step_28823 : IsFractionRing B.val.range C.field := by rw [Subalgebra.range_val]; exact hfr
  obtain ⟨h_step_40528, hsep, hfin, -⟩ := h_step_54773 F B C.field ⟨z, hz⟩ B.val het h_step_28773.2.2.2 h_step_28823
  have h_step_37933 := h_step_40528.fld_1644
  rw [Subalgebra.range_val] at h_step_37933
  refine ⟨U, B, z, hx, ?_, h_step_37933, hfr, hsep.1, hfin⟩
  rw [hB]
  ext f
  simp

lemma aux_lem_2652 {x y : C.X} (h : x ⤳ y) : aux_sym_5398 y ≤ aux_sym_5398 x := by
  rintro f ⟨a, rfl⟩
  refine ⟨(C.X.presheaf.stalkSpecializes h).hom a, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra]
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

lemma aux_eq_lem_13255 : aux_sym_5398 (genericPoint C.X) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine ⟨f, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl]
  rfl

lemma aux_sym_7218 (hO : subringDef_28) (h_step_54773 : polyIdealRingHomDef) (h_step_12645 : subalgebraDef_19) (hS : auxDef_208)
    (h_step_20001 : AuxNs4495) (x : C.X) (W : ValuationSubring C.field) (hW : AuxNs4911 W (aux_sym_5398 x)) :
    W.toSubring = aux_sym_5398 x ∧ (W ≠ ⊤ → IsCoatom W) := by
  obtain ⟨U, B, z, hx, hB, h_step_37933, hfr, -, -⟩ := aux_sym_7565 C h_step_54773 h_step_12645 h_step_20001 x
  have hgen : genericPoint C.X ∈ U :=
    ((genericPoint_spec C.X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩
  have h_step_24503 : ∀ f ∈ B, f ∈ aux_sym_5398 x := fun f hf =>
    ((hS F C.X C.hom U hgen).2.1 f).1 (hB ▸ hf) x hx
  have h_step_55986 : IsDedekindDomain B.toSubring := h_step_37933
  have h_step_28823 : IsFractionRing B.toSubring C.field := hfr
  have h_step_41714 : ((B.toSubring : Subring C.field) : Set C.field) ⊆ W := fun f hf => hW.1 (h_step_24503 f hf)
  obtain ⟨hunit, h_step_50339⟩ := (hO C.field B.toSubring h_step_55986 h_step_28823).2.2 W h_step_41714
  refine ⟨?_, fun aux_sym_8036 => (h_step_50339 aux_sym_8036).2⟩
  ext f
  constructor
  · intro hf
    obtain ⟨s, hs, aux_sym_6589, aux_sym_9274⟩ := hunit f hf
    have hs0 : s ≠ 0 := by rintro rfl; simp at aux_sym_6589
    have hinv : s⁻¹ ∈ aux_sym_5398 x := hW.2 s (h_step_24503 s hs) aux_sym_6589
    have : f = s⁻¹ * (s * f) := by field_simp
    rw [this]
    exact (aux_sym_5398 x).mul_mem hinv (h_step_24503 _ aux_sym_9274)
  · intro hf
    exact hW.1 hf

lemma aux_lem_14924 (hS : auxDef_208) (x : C.X) :
    ∃ W : ValuationSubring C.field, AuxNs4911 W (aux_sym_5398 x) ∧ Over F W := by
  obtain ⟨W, hle, hloc⟩ :=
    (LocalSubring.range (algebraMap (C.X.presheaf.stalk x) C.field)).exists_le_valuationSubring
  have hdom : AuxNs4911 W (aux_sym_5398 x) := by
    refine ⟨fun f hf => hle hf, fun f hf aux_sym_6589 => ?_⟩
    have hu : IsUnit (Subring.inclusion hle ⟨f, hf⟩) :=
      (ValuationSubring.valuation_eq_one_iff W _).mpr aux_sym_6589
    obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_right_inv
    have hb' : f * (b : C.field) = 1 := congrArg Subtype.val hb
    rw [← eq_inv_of_mul_eq_one_right hb']
    exact b.2
  refine ⟨W, hdom, fun c => hdom.1 ?_⟩
  have h1 := (hS F C.X C.hom ⊤ trivial).1 c
  exact ((hS F C.X C.hom ⊤ trivial).2.1 _).1 h1 x trivial

end AuxNs1134

theorem aux_lem_12648 : auxDef_13538 := by
  intro hO h_step_54773 h_step_12645 hCe hS h_step_20001 F _ C
  refine ⟨?_, ?_⟩
  · obtain ⟨-, -, z, -, -, -, -, hz, hfin⟩ :=
      AuxNs1134.aux_sym_7565 C h_step_54773 h_step_12645 h_step_20001 (genericPoint C.X)
    exact ⟨z, hz, hfin⟩
  choose h_step_26591 hWx aux_sym_3171 using AuxNs1134.aux_lem_14924 C hS
  have heq : ∀ x, (h_step_26591 x).toSubring = aux_sym_5398 x := fun x =>
    (AuxNs1134.aux_sym_7218 C hO h_step_54773 h_step_12645 hS h_step_20001 x (h_step_26591 x) (hWx x)).1
  let g : C.X → {W : ValuationSubring C.field // Over F W} := fun x => ⟨h_step_26591 x, aux_sym_3171 x⟩
  have hinj : Function.Injective g := by
    intro x y hxy
    have h_step_740 : h_step_26591 x = h_step_26591 y := congrArg Subtype.val hxy
    refine (hCe F C.X C.hom (h_step_26591 x) (aux_sym_3171 x)).unique (hWx x) ?_
    rw [h_step_740]
    exact hWx y
  have hsurj : Function.Surjective g := by
    rintro ⟨W, hW⟩
    obtain ⟨x, hx, -⟩ := hCe F C.X C.hom W hW
    refine ⟨x, Subtype.ext (ValuationSubring.toSubring_injective ?_)⟩
    rw [heq, (AuxNs1134.aux_sym_7218 C hO h_step_54773 h_step_12645 hS h_step_20001 x W hx).1]
  refine ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun x => ⟨heq x, fun aux_sym_8036 => ?_⟩⟩
  change h_step_26591 x ≠ ⊤ at aux_sym_8036
  refine ⟨?_, ?_⟩
  · rw [← closure_subset_iff_isClosed]
    intro y hy
    rw [← specializes_iff_mem_closure] at hy
    have hle : h_step_26591 y ≤ h_step_26591 x := by
      intro f hf
      have hf' : f ∈ aux_sym_5398 y := by rw [← heq]; exact hf
      have := AuxNs1134.aux_lem_2652 C hy hf'
      rw [← heq] at this
      exact this
    have h_step_52055 : h_step_26591 y ≠ ⊤ := fun h => aux_sym_8036 (top_le_iff.mp (h ▸ hle))
    have h_step_9392 := (AuxNs1134.aux_sym_7218 C hO h_step_54773 h_step_12645 hS h_step_20001 y (h_step_26591 y) (hWx y)).2 h_step_52055
    have : h_step_26591 y = h_step_26591 x := by
      rcases hle.lt_or_eq with hlt | h
      · exact absurd (h_step_9392.2 _ hlt) aux_sym_8036
      · exact h
    exact hinj (Subtype.ext this)
  · rintro rfl
    apply aux_sym_8036
    apply ValuationSubring.toSubring_injective
    rw [heq, AuxNs1134.aux_eq_lem_13255]
    rfl

end aux_sym_5167.AuxNs2369
