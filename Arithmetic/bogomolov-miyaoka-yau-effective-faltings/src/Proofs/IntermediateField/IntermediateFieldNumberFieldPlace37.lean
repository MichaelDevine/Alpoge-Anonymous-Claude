import Proofs.General.AuxLemmas744

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open Cone AuxNs3968 AuxNs204

variable {g n : ℕ}

private theorem of_laurent_alg_hom_lem_2 (aux_sym_446 : AuxNs3968.auxDef_12298) {R : Type} [CommRing R] {C C' C'' : AuxStruct209 R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.AuxNs199 C' μ Φ) (h' : C'.AuxNs199 C'' ν Ψ) : C.AuxNs199 C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((aux_sym_446 R).2 μ).2 Φ h.1).2.1 ν Ψ h'.1, ?_⟩
  rw [← h'.2, ← h.2, Subalgebra.map_map]
  rfl

private theorem alg_hom_lem_158 (aux_sym_446 : AuxNs3968.auxDef_12298) {R : Type} [CommRing R] {C C' : AuxStruct209 R g}
    (h : C.ring = C'.ring) : C.AuxNs199 C' 1 AlgEquiv.refl :=
  ⟨(aux_sym_446 R).1, by rw [← h, AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private def laurentRingHomDef_3 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') : R⸨X⸩ →+ R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

private theorem le_of_ring_hom_lem_4 (hb : AuxNs4260) {R K : Type} [CommRing R] [CommRing K] (α : R →+* K)
    (hα : Function.Injective α) {A B : AuxStruct209 R g} (hA : A.AuxNs91) (hB : B.AuxNs91)
    (h : (A.map α).ring ≤ (B.map α).ring) : A.ring ≤ B.ring := by
  rw [AuxStruct209.ring, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  have hmem : (A.f j).map α ∈ (B.map α).ring :=
    h (((hb R g A hA).2.2.2.2.2.1 K α).2.2.2.1 _ (Algebra.subset_adjoin ⟨j, rfl⟩))
  have h_step_8147 := ((hb R g B hB).2.2.2.2.2.1 K α).1
  have e1 := ((hb K g (B.map α) h_step_8147).1 _).1 hmem
  have hinj : Function.Injective (laurentRingHomDef_3 α) := by
    intro a b hab
    ext n
    exact hα (congrArg (fun y : K⸨X⸩ => y.coeff n) hab)
  refine ((hb R g B hB).1 _).2 (hinj ?_)
  rw [AddMonoidHom.map_finsum_of_injective _ hinj]
  refine e1.trans (finsum_congr fun l => ?_)
  ext n
  simp [laurentRingHomDef_3, AuxStruct209.map]

private theorem aeval_of_mvpoly_lem_11 {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (MvPolynomial.aeval y p) = MvPolynomial.aeval (f ∘ y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem laurent_alg_hom_exists_lem (cells : AuxNs66) {O' K' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [IsAdicComplete (maximalIdeal O') O'] [Field K'] [Algebra O' K']
    [IsFractionRing O' K'] (hg : 0 < g) (h_step_41736 : IsUnit (small g : O')) {D : AuxStruct209 O' g} (hD : D.AuxNs91) :
    ∃ (D' : AuxStruct209 O' g) (Φ : O'⸨X⸩ ≃ₐ[O'] O'⸨X⸩), D'.AuxNs91 ∧ D'.AuxNs285 ∧ IsUnit D'.aux_sym_211 ∧ D.AuxNs199 D' 1 Φ := by
  have hb := cells.aux_sym_10313.aux_sym_9134
  have aux_sym_446 := cells.aux_sym_10313.aux_sym_7914
  set α := algebraMap O' K'
  have hα : Function.Injective α := IsFractionRing.injective O' K'
  have h_step_11354 := ((hb O' g D hD).2.2.2.2.2.1 K' α).1
  obtain ⟨D₁, h_step_41229, h_step_35653, h_step_49974⟩ := cells.model O' K' g (D.map α) hg h_step_11354
    (fun j hj => ⟨(D.map α).f j, Algebra.subset_adjoin ⟨j, rfl⟩, (hb K' g _ h_step_11354).2.1 j hj.1,
      fun n => RingHom.mem_range.2 ⟨_, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => by rw [one_smul]; exact RingHom.mem_range.2 ⟨_, rfl⟩⟩)
  have heq : D.ring = D₁.ring := le_antisymm (le_of_ring_hom_lem_4 hb α hα hD h_step_41229 h_step_35653.ge)
    (le_of_ring_hom_lem_4 hb α hα h_step_41229 hD h_step_35653.le)
  obtain ⟨b, D', h_step_2799⟩ := cells.aux_sym_8473 O' g D₁ hg h_step_41736 h_step_41229 h_step_49974
  obtain ⟨⟨-, hD', -, Φ, hΦ, -⟩, hn, hj⟩ := h_step_2799
  have h := of_laurent_alg_hom_lem_2 aux_sym_446 (alg_hom_lem_158 aux_sym_446 heq) hΦ
  rw [one_mul] at h
  exact ⟨D', _, hD', hn, hj, h⟩

private theorem eq_of_ring_hom_lem_424 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : aux_sym_126 R g n) :
    (M.map ρ).aux_sym_201 = ρ ∘ M.aux_sym_201 := by
  funext p
  cases p <;> rfl

private theorem eq_of_ring_hom_lem_124 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (ρ' : R' →+* R'') (M : aux_sym_126 R g n) : (M.map ρ).map ρ' = M.map (ρ'.comp ρ) := rfl

private theorem of_ring_hom_lem_229 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {M : aux_sym_126 R g n}
    (h : M.AuxNs168) : (M.map ρ).AuxNs168 := by
  intro L _ _ ρ₀
  rw [eq_of_ring_hom_lem_124]
  simpa using h L (ρ₀.comp ρ)

private theorem of_ring_hom_finset_lem (hb : AuxNs4260) (hml : ringHomAlgHomDef_10) (hg : 0 < g) {R R' : Type} [CommRing R]
    [CommRing R'] (ρ : R →+* R') {M : aux_sym_126 R g n} {S₀ : Finset ℕ} (h : M.AuxNs2025 S₀) : (M.map ρ).AuxNs2025 S₀ :=
  ⟨⟨((hb R g M.toAuxStruct209 h.1.1).2.2.2.2.2.1 R' ρ).1,
    fun j w hw => by show ρ (M.c j w) = 0; rw [h.1.2.1 j w hw, map_zero],
    ((hb R g M.toAuxStruct209 h.1.1).2.2.2.2.2.1 R' ρ).2.2.1 h.1.2.2.1, h.1.2.2.2⟩,
    ((hml R g n M hg h.2).2.2.2.2.2.2 R' ρ).1⟩

private theorem eq_of_finset_lem_155 {L : Type} [Field L] {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → AuxNs73 n}
    {cell : Fin Q.r → Finset ℕ} (hQ : AuxNs566 g n S₀ Q co cell) {M M' : aux_sym_126 L g n} {μ : Lˣ}
    (hs : M.AuxNs4645 μ M') : M'.aux_sym_201 ∘ co = Q.aux_sym_226 (μ : L) (M.aux_sym_201 ∘ co) := by
  funext p
  simp only [Function.comp_apply, System.aux_sym_226]
  rw [hs.2, hQ.box.2.1 p, Units.val_zpow_eq_zpow_val]

private theorem of_ring_hom_lem_75 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {M M' : aux_sym_126 R g n}
    {μ : Rˣ} (hs : M.AuxNs4645 μ M') : (M.map ρ).AuxNs4645 (Units.map (ρ : R →* R') μ) (M'.map ρ) := by
  refine ⟨hs.1, fun p => ?_⟩
  rw [eq_of_ring_hom_lem_424, eq_of_ring_hom_lem_424, Function.comp_apply, Function.comp_apply, hs.2, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem aux_lem_3167 {R : Type} [CommRing R] {M M' : aux_sym_126 R g n} {μ : Rˣ} (hs : M.AuxNs4645 μ M') :
    M'.AuxNs4645 μ⁻¹ M := by
  refine ⟨hs.1.symm, fun p => ?_⟩
  rw [hs.2, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]

private theorem mem_of_finset_lem_61 (hml : ringHomAlgHomDef_10) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → AuxNs73 n} {cell : Fin Q.r → Finset ℕ} (hQ : AuxNs566 g n S₀ Q co cell) {L : Type} [Field L]
    [CharZero L] {M M' : aux_sym_126 L g n} (hM : M.AuxNs2025 S₀) (hM' : M'.AuxNs2025 S₀) {μ : Lˣ} (hs : M.AuxNs4645 μ M')
    {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.aux_sym_4531 (M.aux_sym_201 ∘ co)) :
    (z.1, Q.aux_sym_226 (μ : L) z.2) ∈ Q.aux_sym_4531 (M'.aux_sym_201 ∘ co) := by
  obtain ⟨b, D, h_step_2799, hDz⟩ := (hQ.aux_sym_4531 L M hM z).1 hz
  obtain ⟨D', -, -, hDs, -, -⟩ := (hml L g n D hg h_step_2799.2.1).2.1 μ
  obtain ⟨b', hb'⟩ := (hml L g n M hg hM.2).2.2.2.2.1 μ M' D D' (cell z.1) b hs hDs h_step_2799
  refine (hQ.aux_sym_4531 L M' hM' _).2 ⟨b', D', hb', ?_⟩
  rw [← hDz]
  exact eq_of_finset_lem_155 hQ hDs

private theorem of_finset_lem_80 (hb : AuxNs4260) (hml : ringHomAlgHomDef_10) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → AuxNs73 n} {cell : Fin Q.r → Finset ℕ} (hQ : AuxNs566 g n S₀ Q co cell) {E : Type} [Field E]
    [CharZero E] {M M' : aux_sym_126 E g n} (hM : M.AuxNs2025 S₀) (hM' : M'.AuxNs2025 S₀) {μ : Eˣ} (hs : M.AuxNs4645 μ M')
    (h : Q.AuxNs55 (M.aux_sym_201 ∘ co)) : Q.AuxNs55 (M'.aux_sym_201 ∘ co) := by
  intro L' _ ρ z hz
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  rw [← Function.comp_assoc, ← eq_of_ring_hom_lem_424] at hz
  have h1 := mem_of_finset_lem_61 hml hg hQ (of_ring_hom_finset_lem hb hml hg ρ hM') (of_ring_hom_finset_lem hb hml hg ρ hM)
    (aux_lem_3167 (of_ring_hom_lem_75 ρ hs)) hz
  rw [eq_of_ring_hom_lem_424, Function.comp_assoc] at h1
  obtain ⟨z', hz', h_step_45611⟩ := h L' ρ _ h1
  refine ⟨(z'.1, Q.aux_sym_226 (μ : E) z'.2), mem_of_finset_lem_61 hml hg hQ hM hM' hs hz', ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj h_step_45611
  refine Prod.ext e1 (funext fun p => ?_)
  have aux_sym_7858 := congrFun e2 p
  simp only [System.aux_sym_226, Function.comp_apply, map_mul, map_zpow₀] at aux_sym_7858 ⊢
  rw [← aux_sym_7858]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, inv_zpow]
  rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero ρ).2 μ.ne_zero)), one_mul]

theorem aux_lem_2856 : auxDef_2089 := by
  intro aux_sym_5141 aux_sym_7039 hml _ g n S₀ Q co cell hg hQ F _ _ M S hM h_step_52168 E _ _ _ _ hsplit v aux_sym_6589 hW
  have hb := aux_sym_5141.cells.aux_sym_10313.aux_sym_9134
  have hvu : v ∈ aux_sym_279.aux_sym_325 E (Set.univ : Set (FinitePlace F)) := by
    rw [((aux_sym_5141.aux_sym_10018.2.2.1 F E).1)]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hvw : v ∈ aux_sym_279.aux_sym_325 E {w} := ⟨w, rfl, hw⟩
  have h_step_53232 : w ∉ S := fun h_step_53232 => aux_sym_6589 ⟨w, h_step_53232, hw⟩
  have hcomp := (aux_sym_5141.aux_sym_10018.2.2.1 F E).2.2 w v hvw
  have h_step_50423 : small g ≠ 0 := Nat.factorial_ne_zero _
  have h_step_35414 : w (small g : F) = 1 := (hcomp _).2.1 (by rw [map_natCast, ← hQ.aux_sym_9480.1]; exact hW)
  obtain ⟨O, D, μ, Ψ, hO, hD, h_step_16601, hiso⟩ := h_step_52168 w h_step_53232
  have h_step_51245 : IsUnit (small g : O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(small g : F)⁻¹, (hO _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, h_step_35414, inv_one]
    · simp [h_step_50423]
  obtain ⟨O', K', L, _, _, _, _, _, _, _, _, ρ, ρ', τ, ι, h1, h2, aux_sym_1515⟩ :=
    aux_sym_5141.aux_sym_6812 F E w O hO v hvw
  have : CharZero L := charZero_of_injective_ringHom ι.injective
  have hθ : (τ.comp (algebraMap O' K')).comp ρ = (ι.comp (algebraMap F E)).comp O.subtype := by
    ext a
    have e1 := DFunLike.congr_fun h1 a
    have e2 := DFunLike.congr_fun h2 (a : F)
    simp only [RingHom.comp_apply] at e1 e2 ⊢
    rw [e1]
    exact e2
  set κ : F →+* L := ι.comp (algebraMap F E)
  set σ : O' →+* L := τ.comp (algebraMap O' K')
  have h_step_13692 : (D.map ρ).AuxNs91 := ((hml O g n D hg hD).2.2.2.2.2.2 O' ρ).1
  have h_step_37552 : IsUnit (small g : O') := by simpa using h_step_51245.map ρ
  obtain ⟨Dc, Φ, h_step_3241, h_step_24929, h_step_23209, h_step_10772⟩ := laurent_alg_hom_exists_lem (K' := K') aux_sym_5141.cells hg h_step_37552 h_step_13692.1
  have h_step_31441 : ∀ i, ∃ p', aux_decl_954 Dc p' ∧ ∀ j, (D.map ρ).val i j = aux_sym_42 p' (Φ ((D.map ρ).f j)) := fun i =>
    (((aux_sym_7039 O' g (D.map ρ).toAuxStruct209 h_step_13692.1).2 _ (h_step_13692.2 i)).2.2.2.2.2 Dc 1 Φ h_step_3241 h_step_10772).1.exists
  choose aux_sym_2167 h_step_40064 using h_step_31441
  let aux_sym_5554 : aux_sym_126 O' g n := ⟨Dc, aux_sym_2167⟩
  have h_step_39816 : aux_sym_5554.AuxNs91 := ⟨h_step_3241, fun i => (h_step_40064 i).1⟩
  have h_step_48894 : (D.map ρ).AuxNs199 aux_sym_5554 1 Φ := ⟨h_step_10772, fun i j => (h_step_40064 i).2 j⟩
  have h_step_36955 : aux_sym_5554.AuxNs168 :=
    ((hml O' g n (D.map ρ) hg h_step_13692).2.2.2.1 aux_sym_5554 1 Φ h_step_39816 h_step_48894).2.1 (of_ring_hom_lem_229 ρ h_step_16601)
  obtain ⟨Sc, hSc⟩ : aux_sym_5554.aux_sym_7455 ∈ Set.range cell := by
    rw [hQ.cells.2.2]; exact ⟨h_step_3241.card, h_step_3241.range⟩
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (MvPolynomial.aeval (aux_sym_5554.aux_sym_201 ∘ co) (Q.δ Sc l)) := by
    have hδ := hQ.discr O' aux_sym_5554 Sc h_step_37552 h_step_39816 h_step_24929 hSc.symm
    set ρ₀ : O' →+* AlgebraicClosure (ResidueField O') :=
      (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))).comp (residue O') with h_step_8417
    have hic := (h_step_36955 _ ρ₀).1 ⟨(), by simp⟩
    obtain ⟨l, hl⟩ := (hδ _ ρ₀).2 hic
    refine ⟨l, ?_⟩
    by_contra h_step_13830
    apply hl
    have hm : MvPolynomial.aeval (aux_sym_5554.aux_sym_201 ∘ co) (Q.δ Sc l) ∈ maximalIdeal O' :=
      (mem_maximalIdeal _).2 h_step_13830
    rw [h_step_8417, RingHom.comp_apply, (residue_eq_zero_iff _).2 hm, map_zero]
  obtain ⟨M₁, Φ₁, hM₁, hs, h_step_44608, h_step_48759⟩ := (hml F g n M hg hM.2).2.1 μ
  have h_step_30297 : M₁.AuxNs2025 S₀ := h_step_48759 S₀ hM
  have h_step_17919 := (hml F g n M hg hM.2).2.2.2.2.2.2 L κ
  have h_step_16793 := (hml F g n M₁ hg hM₁).2.2.2.2.2.2 L κ
  obtain ⟨h_step_38815, ha⟩ := h_step_17919.2.2 M₁ μ Φ₁ hM₁ h_step_44608
  have aux_sym_9857 : (D.map O.subtype).AuxNs91 := ((hml O g n D hg hD).2.2.2.2.2.2 F O.subtype).1
  obtain ⟨h_step_49633, hb'⟩ := h_step_17919.2.2 _ μ Ψ aux_sym_9857 hiso
  rw [eq_of_ring_hom_lem_124, ← hθ, ← eq_of_ring_hom_lem_124] at hb'
  have h_step_55911 := ((hml O' g n (D.map ρ) hg h_step_13692).2.2.2.2.2.2 L σ)
  obtain ⟨h_step_17728, hc⟩ := h_step_55911.2.2 aux_sym_5554 1 Φ h_step_39816 h_step_48894
  have h_step_10587 := ((hml O' g n aux_sym_5554 hg h_step_39816).2.2.2.2.2.2 L σ).1
  have ha' := ((hml L g n (M.map κ) hg h_step_17919.1).2.2.2.1 _ _ _ h_step_16793.1 ha).1
  have aux_sym_9303 := ((hml L g n (M₁.map κ) hg h_step_16793.1).2.2.2.1 _ _ _ h_step_17919.1 ha').2.2.2 _ _ _ h_step_55911.1 hb'
  have hL := ((hml L g n (M₁.map κ) hg h_step_16793.1).2.2.2.1 _ _ _ h_step_55911.1 aux_sym_9303).2.2.2 _ _ _ h_step_10587 hc
  rw [map_one, mul_one, inv_mul_cancel] at hL
  have h_step_12201 := of_ring_hom_finset_lem hb hml hg κ h_step_30297
  have h_step_8349 : IsUnit (small g : L) := (Nat.cast_ne_zero.2 h_step_50423).isUnit
  have h_step_55411 := (hb O' g Dc h_step_3241).2.2.2.2.2.1 L σ
  obtain ⟨bL, hbL, h_step_33399⟩ := (aux_sym_5141.cells.aux_sym_7146 L g (M₁.map κ).toAuxStruct209 hg h_step_8349 h_step_12201.1.1).2
    (aux_sym_5554.map σ).toAuxStruct209 _ h_step_55411.1 hL.1 (h_step_55411.2.2.1 h_step_24929).1
  have h_step_27441 : (M₁.map κ).AuxNs6072 (cell Sc) bL (aux_sym_5554.map σ) := by
    rw [hSc]
    refine ⟨⟨hbL, h_step_55411.2.2.1 h_step_24929, ?_⟩, h_step_10587, _, hL, h_step_33399⟩
    show IsUnit (Dc.map σ).aux_sym_211
    rw [h_step_55411.2.1]
    exact h_step_23209.map σ
  have h_step_6076 : (Sc, (aux_sym_5554.map σ).aux_sym_201 ∘ co) ∈ Q.aux_sym_4531 ((M₁.map κ).aux_sym_201 ∘ co) :=
    (hQ.aux_sym_4531 L _ h_step_12201 _).2 ⟨bL, aux_sym_5554.map σ, h_step_27441, rfl⟩
  rw [eq_of_ring_hom_lem_424 κ M₁, Function.comp_assoc] at h_step_6076
  have h_step_43702 : Q.AuxNs55 ((M.map (algebraMap F E)).aux_sym_201 ∘ co) := by
    rw [eq_of_ring_hom_lem_424, Function.comp_assoc]; exact hsplit
  have h_step_360 := of_finset_lem_80 hb hml hg hQ (of_ring_hom_finset_lem hb hml hg (algebraMap F E) hM)
    (of_ring_hom_finset_lem hb hml hg (algebraMap F E) h_step_30297) (of_ring_hom_lem_75 (algebraMap F E) hs) h_step_43702
  rw [eq_of_ring_hom_lem_424, Function.comp_assoc] at h_step_360
  obtain ⟨z, hz, h_step_45611⟩ := h_step_360 L ι _ h_step_6076
  obtain ⟨aux_sym_10234, hz2⟩ := Prod.mk.inj h_step_45611
  have h_step_21231 : ∀ p, ι (z.2 p) = τ (algebraMap O' K' (aux_sym_5554.aux_sym_201 (co p))) := fun p =>
    (congrFun hz2 p).symm.trans (congrFun (eq_of_ring_hom_lem_424 σ aux_sym_5554) (co p))
  have hx : Q.aux_sym_226 (μ : F) (M.aux_sym_201 ∘ co) = M₁.aux_sym_201 ∘ co := (eq_of_finset_lem_155 hQ hs).symm
  refine ⟨μ, μ.ne_zero, z, ?_, fun p => ((aux_sym_1515 _ _ (h_step_21231 p)).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩), ?_, ?_⟩
  · rw [hx]; exact hz
  · refine ⟨l, ?_⟩
    set u := MvPolynomial.aeval (aux_sym_5554.aux_sym_201 ∘ co) (Q.δ Sc l)
    set a := MvPolynomial.aeval z.2 (Q.δ z.1 l)
    have h_step_23635 : ι a = τ (algebraMap O' K' u) := by
      rw [aeval_of_mvpoly_lem_11, ← aux_sym_10234, ← hz2]
      change _ = (τ.comp (algebraMap O' K')) u
      rw [aeval_of_mvpoly_lem_11, eq_of_ring_hom_lem_424]
      rfl
    have aux_sym_4153 : v a ≤ 1 := ((aux_sym_1515 _ _ h_step_23635).1).2 (RingHom.mem_range.2 ⟨u, rfl⟩)
    have hane : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h_step_23635
      exact (hl.map (τ.comp (algebraMap O' K'))).ne_zero h_step_23635.symm
    have h_step_46222 : ι a⁻¹ = τ (algebraMap O' K' ↑hl.unit⁻¹) := by
      rw [map_units_inv, IsUnit.unit_spec, map_inv₀, map_inv₀, h_step_23635]
    have hai : v a⁻¹ ≤ 1 := ((aux_sym_1515 _ _ h_step_46222).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩)
    have aux_sym_8200 : v a * v a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hane, map_one]
    exact le_antisymm aux_sym_4153 (by nlinarith [apply_nonneg v a, apply_nonneg v a⁻¹])
  · intro a ha
    have hT : IntermediateField.adjoin F (Set.range z.2) ≤ ((τ.fieldRange).comap ι).toIntermediateField
        (fun c => (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨ρ' c, DFunLike.congr_fun h2 c⟩)) :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨p, rfl⟩
        exact (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨_, (h_step_21231 p).symm⟩))
    obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.1 ((Subfield.mem_comap).1 (hT ha))
    exact (aux_sym_1515 a b hb.symm).2

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
