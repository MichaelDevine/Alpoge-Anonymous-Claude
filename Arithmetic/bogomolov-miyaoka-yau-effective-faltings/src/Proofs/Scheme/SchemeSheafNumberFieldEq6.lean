import Proofs.Scheme.SchemeNumberFieldDerivation2
import Proofs.Derivation.DerivationMvpolyMatrixEqZero5
import Proofs.Scheme.SchemeIntermediateFieldNumberField16
import Proofs.Scheme.SchemeIntermediateFieldNumberField24

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs99

open Module AuxNs6291 NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme CategoryTheory AuxNs4898 AuxNs1402
open scoped Classical

theorem AuxNs203.map {A B E : Type} [CommRing A] [CommRing B] [Field E] {c₀ : Set A} {c : Set B} {δ₀ : A → A} {δ : B → B}
    {Q : ValuationSubring E} (h : AuxNs203 c₀ δ₀ Q) (σ : A ≃+* B) (h1 : ∀ a, σ (δ₀ a) = δ (σ a))
    (h2 : ∀ b ∈ c, σ.symm b ∈ c₀) : AuxNs203 c δ Q := fun P R ρ ⟨b, hb⟩ hρ H =>
  h (P.comp σ) R (fun a => ρ (σ a)) ⟨σ.symm b, by simpa [h1] using hb⟩ (fun a => by simp [h1, hρ])
    fun M _ _ D d1 d2 a a' => by
      simpa using H M (D.comp σ.symm.toAddMonoidHom) (fun a b => by simp [d1]) (fun a ha => d2 _ (h2 a ha)) (σ a) (σ a')

section

variable {R K : Type} [CommRing R] [Field K] {𝒳 : Scheme.{0}}

theorem aux_eq_lem_8915 {p q : Spec (.of K) ⟶ 𝒳} {U : 𝒳.Opens} (hU : IsAffineOpen U) (hp : p (closedPoint K) ∈ U)
    (hq : q (closedPoint K) ∈ U) (h : ∀ a, Scheme.stalkClosedPointTo p (𝒳.presheaf.germ U _ hp a) =
      Scheme.stalkClosedPointTo q (𝒳.presheaf.germ U _ hq a)) : p = q := by
  rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk p, ← Scheme.Spec_stalkClosedPointTo_fromSpecStalk q]
  erw [← hU.fromSpecStalk_eq_fromSpecStalk hp, ← hU.fromSpecStalk_eq_fromSpecStalk hq]
  rw [IsAffineOpen.fromSpecStalk, IsAffineOpen.fromSpecStalk]
  erw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext h)

variable [IsIntegral 𝒳]

theorem aux_lem_2023 {x : 𝒳} {f g : 𝒳.functionField} (hf : AuxNs5534 x f) (hg : AuxNs5534 x g) : AuxNs5534 x (f / g) :=
  ⟨div_ne_zero hf.1 hg.1, div_eq_mul_inv f g ▸ mul_mem hf.2.1 hg.2.2, by
    rw [inv_div, div_eq_mul_inv]; exact mul_mem hg.2.1 hf.2.2⟩

theorem aux_lem_121 {x : 𝒳} {f : 𝒳.functionField} (hf : AuxNs5534 x f) (n : ℕ) : AuxNs5534 x (f ^ n) :=
  ⟨pow_ne_zero n hf.1, pow_mem hf.2.1 n, inv_pow f n ▸ pow_mem hf.2.2 n⟩

variable (hK : AuxStruct70) (t : 𝒳 ⟶ Spec (.of R)) [IsProper t]
include hK t

theorem aux_mem_lem_2608 {U : 𝒳.Opens} (hU : IsAffineOpen U) (g : genericPoint 𝒳 ∈ U) {x : 𝒳}
    (h : ∀ W : ValuationSubring 𝒳.functionField, (∀ f ∈ aux_sym_5398 x, f ∈ W) → aux_decl_58 U ⊆ W) : x ∈ U := by
  obtain ⟨W, h1, h2⟩ := exists_factor_valuationRing (algebraMap (𝒳.presheaf.stalk x) 𝒳.functionField)
  have hx : AuxNs4911 W (aux_sym_5398 (X := 𝒳) x : Set 𝒳.functionField) := by
    refine ⟨?_, ?_⟩ <;> rintro _ ⟨a, rfl⟩
    · exact h1 a
    · intro ha
      obtain ⟨u, hu⟩ := (h2.1 a ((W.valuation_eq_one_iff ⟨_, h1 a⟩).2 ha)).exists_left_inv
      exact ⟨u, eq_inv_of_mul_eq_one_left (by rw [← map_mul, hu, map_one])⟩
  obtain ⟨y, hy, hy'⟩ := ((hK.sections R 𝒳 t U g).2.2 hU).2 W (h W hx.1)
  exact (hK.centre R 𝒳 t W fun a => hx.1 ⟨_, alg_hom_lem_16 t x a⟩).unique hy' hx ▸ hy

theorem aux_decl_415 (e : 𝒳.functionField ≃+* K) (V : ValuationSubring K) (hV : ∀ a, e (aux_sym_391 t a) ∈ V) : ∃ x : 𝒳,
    (∀ f ∈ aux_sym_5398 x, e f ∈ V ∧ (e f ∉ V.nonunits ↔ AuxNs5534 x f)) ∧
      ∀ U, IsAffineOpen U ∧ genericPoint 𝒳 ∈ U → (e '' aux_decl_58 U ⊆ V ↔ x ∈ U) := by
  obtain ⟨x, hx, hu⟩ := hK.centre R 𝒳 t (V.comap e.toRingHom) hV
  refine ⟨x, fun f hf => ⟨hx.1 hf, ?_⟩, fun U ⟨hU, g⟩ => ⟨fun h => ?_, ?_⟩⟩
  · rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not, map_eq_zero, ← map_inv₀]
    exact ⟨fun h => ⟨h.1, hf, hx.2 f hf (aux_eq_lem_15137 _ (hx.1 hf) h.2 h.1)⟩, fun h => ⟨h.1, hx.1 h.2.2⟩⟩
  · obtain ⟨y, hy, hy'⟩ := ((hK.sections R 𝒳 t U g).2.2 hU).2 (V.comap e.toRingHom) fun f hf => h ⟨f, hf, rfl⟩
    exact hu y hy' ▸ hy
  · rintro h _ ⟨f, hf, rfl⟩
    exact hx.1 (((hK.sections R 𝒳 t U g).2.1 f).1 hf x h)

theorem aux_sym_6206 (e : 𝒳.functionField ≃+* K) {U U' : 𝒳.Opens} (hU : IsAffineOpen U ∧ genericPoint 𝒳 ∈ U)
    (hU' : IsAffineOpen U' ∧ genericPoint 𝒳 ∈ U') : AuxNs3584 (e '' aux_decl_58 U) (e '' aux_decl_58 U') := by
  rintro W h h' _ ⟨a, ha, rfl⟩
  obtain ⟨x, h1, h2⟩ := aux_decl_415 hK t e W fun a => h ⟨_, (hK.sections R 𝒳 t U hU.2).1 a, rfl⟩
  have hx := (h2 U' hU').1 h'
  obtain ⟨-, s1, s2⟩ := hK.sections R 𝒳 t U' hU'.2
  obtain ⟨s, h3, h4, h5, aux_sym_10106⟩ := (s2 hU'.1).1 x hx a (((hK.sections R 𝒳 t U hU.2).2.1 a).1 ha x ((h2 U hU).1 h))
  have h7 := (s1 s).1 h3 x hx
  exact ⟨_, ⟨s, h3, rfl⟩, (h1 s h7).2.2 ⟨h4, h7, h5⟩, _, aux_sym_10106, map_mul e s a⟩

end

set_option maxHeartbeats 1600000 in
theorem aux_sym_10633 (hK : AuxStruct70) (hc : AuxNs2638) (hS : AuxNs112.auxDef_12058) (hC : Core) : numberFieldDef_220 := by
  rintro F _ _ C O μ hO ⟨ν, 𝒳, _, t, i, m, U, ω, c, hN, hch, hA, k, _, o, T, hT, hμ⟩
  have ⟨h_step_1732, h_step_54421, h_step_55255, _⟩ := hN
  have := (AuxNs875 F O hO).1
  have hF := (hK.aux_sym_4681 F C).1
  obtain ⟨x₀, hx₀, -⟩ := hF.1
  obtain ⟨d, hdt, -⟩ := AuxNs2892 hK F C x₀ hx₀
  have hd : d ≠ 0 := fun h => by simp [h] at hdt
  obtain ⟨r, p, pi, hp, hμ⟩ : ∃ (r : ℕ) (p : Fin r → (Spec (.of k) ⟶ 𝒳)), p.Injective ∧ (∀ j, p j ∈ T) ∧
      μ ≤ ∑ j, m (p j (closedPoint k)) := ⟨_, fun j => (T.equivFin.symm j).1,
    Subtype.val_injective.comp T.equivFin.symm.injective, fun j => (T.equivFin.symm j).2, hμ.trans_eq (by
      rw [← Finset.sum_coe_sort, ← T.equivFin.symm.sum_comp])⟩
  replace hp := fun j => hT _ (hp j)
  obtain ⟨e, he, hPa⟩ := aux_lem_27475 hK AuxNs875 (aux_lem_26851 hK) (aux_lem_21556 hK) AuxNs4468 (AuxNs3365 hK) F C O 𝒳 t i hO h_step_54421 h_step_55255
  choose B θ hB aux_sym_8407 aux_sym_6691 aux_sym_5404 using fun y => hPa d hd (U y) _ (hch y).2.1
  obtain ⟨L, hL⟩ := linear_map_eq_of_derivation_ring_hom_lem e he d
  have aux_sym_3151 : ∀ y, IsAffineOpen (U y) ∧ genericPoint 𝒳 ∈ U y := fun y => have ⟨_, _, g, h, _⟩ := (hch y).2.1; ⟨h, g⟩
  have sec : ∀ y b, b ∈ B y ↔ e.symm b ∈ aux_decl_58 (U y) := fun y b => by
    rw [← SetLike.mem_coe, aux_sym_8407]
    exact ⟨fun ⟨f, hf, h⟩ => by rwa [← h, RingEquiv.symm_apply_apply], fun h => ⟨_, h, e.apply_symm_apply b⟩⟩
  have loc := fun y => (hK.sections O 𝒳 t _ (aux_sym_3151 y).2).2.1
  have hloc : ∀ x y, x ∈ U y → ∀ b ∈ B y, e.symm b ∈ aux_sym_5398 x := fun x y hx b hb => (loc y _).1 ((sec y b).1 hb) x hx
  have hθ : ∀ y, θ y = e (c y) * e (L ω) := fun y => by
    obtain ⟨b, hb, aux_sym_3389⟩ : ∃ b ∈ B y, d b ≠ 0 := by
      by_contra! h
      have := (hB y).aux_sym_4111
      refine hd (Derivation.ext fun z => ?_)
      obtain ⟨x, w, hw, rfl⟩ := IsFractionRing.div_surjective (A := B y) z
      have aux_sym_6643 : algebraMap (B y) C.field w ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hw
      exact AuxNs4339.eq_zero_of_derivation_lem_52 d aux_sym_6643 (div_mul_cancel₀ _ aux_sym_6643) (h _ x.2) (h _ w.2)
    have := congrArg (fun x => e (L x)) (aux_sym_5404 y _ ((sec y b).1 hb))
    simp only [hL, map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] at this
    rw [div_mul_eq_mul_div, eq_div_iff (hB y).ne] at this
    exact mul_left_cancel₀ aux_sym_3389 this
  have aux_sym_3848 : ∀ y, c y • ω ≠ 0 := fun y h => (hB y).ne (by
    rw [hθ, ← map_mul, ← smul_eq_mul, ← map_smul, h, map_zero, map_zero])
  have h_step_43083 := right_ne_zero_of_mul (hθ _ ▸ (hB (genericPoint 𝒳)).ne)
  have hφ : ∀ s y (w : ℕ), e s * e (L ω) ^ w / θ y ^ w = e (s / c y ^ w) := fun s y w => by
    rw [hθ, map_div₀, map_pow, mul_pow, mul_div_mul_right _ _ (pow_ne_zero w h_step_43083)]
  have tr : ∀ s y z (w : ℕ), s / c y ^ w = s / c z ^ w / (c y / c z) ^ w := fun s y z w => by
    rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero w (left_ne_zero_of_smul (aux_sym_3848 z)))]
  have aux_sym_1141 : ∀ s y z (w : ℕ), s / c z ^ w = s / c y ^ w * (c y / c z) ^ w := fun s y z w => by
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero w (left_ne_zero_of_smul (aux_sym_3848 y)))]
  have aux_sym_7617 : ∀ s (w : ℕ), (∀ z, s / c z ^ w ∈ aux_sym_5398 z) → ∀ y, s / c y ^ w ∈ aux_decl_58 (U y) := fun s w h y =>
    (loc y _).2 fun z hz => by
      rw [tr s y z, div_eq_mul_inv]; exact mul_mem (h z) (aux_lem_121 ((hch y).2.2.2 z hz) w).2.2
  have aux_sym_5619 := fun (W : ValuationSubring C.field) (hW : ∀ a : O, algebraMap F _ a ∈ W) =>
    aux_decl_415 hK t e W fun a => he a ▸ hW a
  have : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace t
  obtain ⟨S₀, h_step_11691⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x : 𝒳.Opens) : Set 𝒳))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, (hch x).1⟩)
  obtain ⟨n, pt, aux_sym_2202⟩ : ∃ (n : ℕ) (pt : Fin n → 𝒳), ∀ x ∈ S₀ ∪ Finset.univ.image fun j => p j (closedPoint k),
      ∃ l, pt l = x := ⟨_, fun l => ((Finset.equivFin _).symm l).1, fun x hx => ⟨Finset.equivFin _ ⟨x, hx⟩, by simp⟩⟩
  have aux_sym_5928 : ∀ x, ∃ l, x ∈ U (pt l) := fun x => by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (h_step_11691 (Set.mem_univ x))
    obtain ⟨l, rfl⟩ := aux_sym_2202 y (Finset.mem_union_left _ hy)
    exact ⟨l, hxy⟩
  have st : aux_decl_355 O d (fun l => B (pt l)) (fun l => θ (pt l)) fun l b => ⟨_, (hB _).aux_sym_940 _ b.2⟩ := by
    refine ⟨fun l => hB _, fun W hW => ?_, fun _ _ => rfl, fun l Q => ?_, fun l W hW h_step_41714 => ?_, fun l l' => ⟨?_,
      fun W h h' => ?_⟩, fun W hW => ?_⟩
    · obtain ⟨x, -, hx⟩ := aux_sym_5619 W fun a => (hW a).2 a.2
      exact (aux_sym_5928 x).imp fun l hl => aux_sym_8407 _ ▸ (hx _ (aux_sym_3151 _)).2 hl
    · obtain ⟨V, hUV, g, h_step_36029, aux_sym_9141, h_step_12352⟩ := (hch (pt l)).2.1
      let _ := (t.appLE V _ hUV).hom.toAlgebra
      obtain ⟨δ, h_step_17996, h_step_39059, hδ⟩ := h_step_12352
      have : Nonempty (U (pt l)) := ⟨⟨_, g⟩⟩
      let φ : Γ(𝒳, U (pt l)) →+* B (pt l) := (e.toRingHom.comp (𝒳.presheaf.germ _ _ g).hom).codRestrict _ fun a =>
        (sec _ _).2 ⟨g, a, (e.symm_apply_apply _).symm⟩
      have bij : Function.Bijective φ := ⟨fun a b h => germ_injective_of_isIntegral 𝒳 _ g
        (e.injective (congrArg Subtype.val h)), fun b => have ⟨_, a, h⟩ := (sec _ _).1 b.2
          ⟨a, Subtype.ext ((congrArg e h).trans (e.apply_symm_apply _))⟩⟩
      refine (aux_sym_269 _ _ aux_sym_7787 δ Q h_step_17996 h_step_39059).map (.ofBijective φ bij) (fun a => Subtype.ext ?_) ?_
      · exact (congrArg e (smul_left_injective _ (aux_sym_3848 _) ((hδ a).symm.trans (aux_sym_5404 _ _ ⟨g, a, rfl⟩)))).trans
          (e.apply_symm_apply _)
      · rintro _ ⟨a, rfl⟩
        refine ⟨(Spec (.of O)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of O)).inv a),
          (RingEquiv.eq_symm_apply _).2 (Subtype.ext ((congrArg e ?_).trans (he a)))⟩
        change ((Scheme.ΓSpecIso (.of O)).inv ≫ (Spec (.of O)).presheaf.map (homOfLE le_top).op ≫ t.appLE V _ hUV ≫
          𝒳.presheaf.germ _ _ g).hom a = _
        rw [Scheme.Hom.map_appLE_assoc, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res']
        rfl
    · obtain ⟨x, h1, h2⟩ := aux_sym_5619 W fun a => hW a
      obtain ⟨b, hb, hu⟩ := aux_sym_6691 _ x ((h2 _ (aux_sym_3151 _)).1 (aux_sym_8407 _ ▸ h_step_41714)) (aux_lem_13339 h_step_55255 x fun a => by
        rcases eq_or_ne (aux_sym_391 t a) 0 with h | h
        · simp [h]
        refine ((h1 _ ⟨_, alg_hom_lem_16 t x a⟩).2.1 ?_).2.2
        rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not, map_eq_zero, he, ← map_inv₀]
        exact ⟨h, hW _⟩)
      exact ⟨e b, (sec _ _).2 (by rwa [RingEquiv.symm_apply_apply]), e.apply_symm_apply (d (e b) / θ _) ▸
        (h1 _ hu.2.1).2.2 hu⟩
    · rw [aux_sym_8407, aux_sym_8407]
      exact aux_sym_6206 hK t e (aux_sym_3151 _) (aux_sym_3151 _)
    · obtain ⟨x, h1, h2⟩ := aux_sym_5619 W fun a => h ((B _).algebraMap_mem a)
      have := (h1 _ (aux_lem_2023 ((hch _).2.2.2 x ((h2 _ (aux_sym_3151 _)).1 (aux_sym_8407 _ ▸ h)))
        ((hch _).2.2.2 x ((h2 _ (aux_sym_3151 _)).1 (aux_sym_8407 _ ▸ h')))).2.1).1
      rwa [div_div_div_cancel_right₀ (left_ne_zero_of_smul (aux_sym_3848 x)), map_div₀, ← mul_div_mul_right _ _ h_step_43083, ← hθ,
        ← hθ] at this
    · obtain ⟨x, -, hx⟩ := aux_sym_5619 W fun a => (hW a).2 a.2
      obtain ⟨w, -, s, Y, h1, h2, h3⟩ := hA x
      have hY : IsAffineOpen Y ∧ genericPoint 𝒳 ∈ Y :=
        ⟨h2, ((genericPoint_spec 𝒳).specializes trivial).mem_open Y.isOpen h1⟩
      have eA : ((⨅ z ∈ Y, aux_sym_5398 z).map e.toRingHom : Set C.field) = e '' aux_decl_58 Y := congrArg (e '' ·)
        (Set.ext fun f => show f ∈ ⨅ z ∈ Y, aux_sym_5398 z ↔ _ by simp only [Subring.mem_iInf, (hK.sections O 𝒳 t Y hY.2).2.1])
      have hs := aux_sym_7617 s w fun z => (h3 z).1
      refine ⟨w, e s * e (L ω) ^ w, _, fun l => ⟨?_, ?_⟩, eA ▸ (hx Y hY).2 h1, fun V l hV => ?_⟩
      · rw [hφ, sec, RingEquiv.symm_apply_apply]
        exact hs _
      · rw [eA, aux_sym_8407]
        exact aux_sym_6206 hK t e (aux_sym_3151 _) hY
      · obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_5619 V fun a => hV ((B _).algebraMap_mem a)
        have hz := (aux_sym_619 _ (aux_sym_3151 _)).1 (aux_sym_8407 _ ▸ hV)
        have hu := aux_lem_121 ((hch _).2.2.2 z hz) w
        rw [eA, aux_sym_619 Y hY, hφ, (aux_sym_7014 _ ((loc _ _).1 (hs _) z hz)).2, (h3 z).2]
        refine ⟨fun h => tr s _ z w ▸ aux_lem_2023 h hu, fun h => ?_⟩
        rw [aux_sym_1141 s (pt l) z w, ← div_inv_eq_mul]
        exact aux_lem_2023 h ⟨inv_ne_zero hu.1, hu.2.2, by rw [inv_inv]; exact hu.2.1⟩
  obtain ⟨N, G, g, hg, H⟩ := aux_lem_150 hK hc hC hF hO hdt st
  obtain ⟨s, hs⟩ : ∃ s : Fin N → 𝒳.functionField, ∀ j l, e.symm (g l j) = s j / c (pt l) ^ 2 :=
    ⟨fun j => e.symm (G j / e (L ω) ^ 2), fun j l => by
      rw [RingEquiv.symm_apply_eq, ← hφ, RingEquiv.apply_symm_apply, div_mul_cancel₀ _ (pow_ne_zero 2 h_step_43083), hg]⟩
  choose κ hκ using fun j => aux_sym_2202 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hU : ∀ j, p j (closedPoint k) ∈ U (pt (κ j)) := fun j => by rw [hκ]; exact (hch _).1
  have inj := fun x : 𝒳 => IsFractionRing.injective (𝒳.presheaf.stalk x) 𝒳.functionField
  choose ψ hψ using fun j => ring_hom_eq_lem_71 (e.symm.toRingHom.comp (B (pt (κ j))).val.toRingHom) _ (inj (p j (closedPoint k)))
    fun b => hloc _ _ (hU j) _ b.2
  replace hψ : ∀ j b, algebraMap _ 𝒳.functionField (ψ j b) = e.symm b := hψ
  have h_step_27602 : ∀ j a, ψ j (algebraMap O _ a) = ι t _ a := fun j a => inj _ (by
    rw [hψ, alg_hom_lem_16, RingEquiv.symm_apply_eq, he]; rfl)
  have un : ∀ j z, (Scheme.stalkClosedPointTo (p j)).hom z ≠ 0 → IsUnit z := fun j z h =>
    (isUnit_map_iff (Scheme.stalkClosedPointTo (p j)).hom z).1 h.isUnit
  refine ⟨ν, 𝒳, _, t, i, m, U, ω, c, hN, fun y => ⟨(hch y).1, (hch y).2.1, (hch y).2.2.1⟩, k, _, o, r, N, p, s, _, hp,
    fun j => aux_sym_7617 _ 2 fun z => ?_, fun j l => ⟨ψ j (g _ l), by rw [hψ, hs, hκ], rfl⟩,
    H k ((Scheme.ΓSpecIso (.of O)).inv ≫ o.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom r κ
      (fun j => (Scheme.stalkClosedPointTo (p j)).hom.comp (ψ j))
      (fun j => ⟨⟨fun a h => by_contra fun hu => (hp j).2 ?_⟩, fun a => ?_, fun b => by_contra fun h => (hp j).2 ?_⟩)
      fun j j' h => pi ?_, hμ⟩
  · obtain ⟨l, hl⟩ := aux_sym_5928 z
    rw [aux_sym_1141 _ (pt l), ← hs]
    exact mul_mem (hloc _ _ hl _ (g l j).2) (aux_lem_121 ((hch _).2.2.2 z hl) 2).2.1
  · rw [← (hp j).1, ← aux_lem_450] at h
    refine aux_lem_13339 h_step_55255 _ fun b => ?_
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨q, hq⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb hπ
    have h1 : π ∣ a := Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq ▸ hu)
    obtain ⟨u, hu⟩ := (isUnit_of_dvd_unit (map_dvd (ι t (p j (closedPoint k))) (hq.dvd.trans (pow_dvd_pow_of_dvd h1 q)))
      (by rw [map_pow]; exact (un j _ h.ne_zero).pow q)).exists_left_inv
    exact ⟨u, eq_inv_of_mul_eq_one_left (by rw [← alg_hom_lem_16, ← map_mul, hu, map_one])⟩
  · rw [← (hp j).1, ← aux_lem_450, ← h_step_27602]
    rfl
  · refine of_alg_hom_lem_191 hS (hch _).2.1 (aux_sym_3848 _) (hU j) ((sec _ b).1 b.2) ?_ (un j _ h)
    rw [aux_sym_5404 _ _ ((sec _ b).1 b.2), hψ, RingEquiv.apply_symm_apply]
  · have key : ∀ b : B (pt (κ j)), algHomDef_4 (p j') (e.symm b) (Scheme.stalkClosedPointTo (p j) (ψ j b)) := fun b => by
      obtain ⟨s, a, h1, h2, h3⟩ := h b
      obtain ⟨u, hu⟩ := (un j' _ h1).exists_left_inv
      replace hu : u * ψ j' s = 1 := hu
      refine ⟨u * ψ j' a, ?_, ?_⟩
      · rw [map_mul, hψ, ← h2, map_mul, ← hψ, ← mul_assoc, ← map_mul, hu, map_one, one_mul]
      · refine mul_left_cancel₀ h1 (.trans ?_ h3.symm)
        exact (map_mul (Scheme.stalkClosedPointTo (p j')).hom _ _).symm.trans (congrArg _ (by
          rw [← mul_assoc, mul_comm _ u, hu, one_mul]))
    have mem : ∀ f ∈ aux_decl_58 (U (pt (κ j))), e f ∈ B (pt (κ j)) := fun f hf =>
      (sec _ _).2 (by rwa [RingEquiv.symm_apply_apply])
    have h' := aux_mem_lem_2608 hK t (aux_sym_3151 _).1 (aux_sym_3151 _).2 (x := p j' (closedPoint k)) fun W hW f hf =>
      have ⟨z, hz, _⟩ := key ⟨_, mem f hf⟩; hW f ⟨z, hz.trans (e.symm_apply_apply f)⟩
    have : Nonempty (U (pt (κ j))) := ⟨⟨_, hU j⟩⟩
    refine aux_eq_lem_8915 (aux_sym_3151 _).1 (hU j) h' fun a => ?_
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := key ⟨_, mem _ ⟨(aux_sym_3151 _).2, a, rfl⟩⟩
    refine (congrArg _ (inj _ ?_)).trans (aux_sym_619.symm.trans (congrArg _ (inj _ ?_)))
    · exact (Scheme.algebraMap_germ_eq_germToFunctionField 𝒳 (hU j) a).trans
        ((hψ j _).trans (e.symm_apply_apply _)).symm
    · exact (aux_sym_7014.trans (e.symm_apply_apply _)).trans (Scheme.algebraMap_germ_eq_germToFunctionField 𝒳 h' a).symm

end aux_sym_5167.AuxNs6225.AuxNs99
