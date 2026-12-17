import Proofs.General.AuxLemmas747

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109
open Cone AuxNs204

variable {g : ℕ}

private theorem eq_of_ring_hom_lem_450 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (C : AuxStruct209 R g) (j : ℕ)
    (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := rfl

private theorem eq_of_ring_hom_lem_452 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (ρ' : R' →+* R'') (C : AuxStruct209 R g) : (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

private theorem of_ring_hom_lem_196 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {C : AuxStruct209 R g}
    (h : C.AuxNs1743 fun _ : Unit => (1 : R)) : (C.map ρ).AuxNs1743 fun _ : Unit => (1 : R') := by
  intro L _ _ ρ₀
  rw [eq_of_ring_hom_lem_452]
  simpa using h L (ρ₀.comp ρ)

private theorem of_laurent_alg_hom_lem (aux_sym_446 : auxDef_12298) {R : Type} [CommRing R] {C C' C'' : AuxStruct209 R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.AuxNs199 C' μ Φ) (h' : C'.AuxNs199 C'' ν Ψ) : C.AuxNs199 C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((aux_sym_446 R).2 μ).2 Φ h.1).2.1 ν Ψ h'.1, ?_⟩
  rw [← h'.2, ← h.2, Subalgebra.map_map]
  rfl

private theorem aux_lem_16657 (aux_sym_446 : auxDef_12298) {R : Type} [CommRing R] {C C' : AuxStruct209 R g} {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.AuxNs199 C' μ Φ) : C'.AuxNs199 C μ⁻¹ Φ.symm := by
  refine ⟨(((aux_sym_446 R).2 μ).2 Φ h.1).1, ?_⟩
  have e : ((Φ.symm : R⸨X⸩ →ₐ[R] R⸨X⸩).comp (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩)) = AlgHom.id R _ := by
    ext y; simp
  rw [← h.2, Subalgebra.map_map, e, Subalgebra.map_id]

private theorem alg_hom_lem_57 (aux_sym_446 : auxDef_12298) {R : Type} [CommRing R] {C C' : AuxStruct209 R g}
    (h : C.ring = C'.ring) : C.AuxNs199 C' 1 AlgEquiv.refl :=
  ⟨(aux_sym_446 R).1, by rw [← h, AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private theorem aux_lem_110 (hb : AuxNs4260) (aux_sym_446 : auxDef_12298) {R R' : Type} [CommRing R] [CommRing R']
    (ρ : R →+* R') {C C' : AuxStruct209 R g} (hC : C.AuxNs91) (hC' : C'.AuxNs91) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C.AuxNs199 C' μ Φ) : ∃ Φ', (C.map ρ).AuxNs199 (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  obtain ⟨Φ', h1, h2⟩ := (((aux_sym_446 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hb R g C hC).2.2.2.2.2.1 R' ρ).2.2.2.2 C' μ Φ Φ' hC' h h1 h2⟩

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
  have h_step_45876 := ((hb O' g D₁ h_step_41229).2.2.2.2.2.1 K' α).1
  have heq : D.ring = D₁.ring := le_antisymm (le_of_ring_hom_lem_4 hb α hα hD h_step_41229 h_step_35653.ge)
    (le_of_ring_hom_lem_4 hb α hα h_step_41229 hD h_step_35653.le)
  obtain ⟨b, D', h_step_2799⟩ := cells.aux_sym_8473 O' g D₁ hg h_step_41736 h_step_41229 h_step_49974
  obtain ⟨⟨-, hD', -, Φ, hΦ, -⟩, hn, hj⟩ := h_step_2799
  have h := of_laurent_alg_hom_lem aux_sym_446 (alg_hom_lem_57 aux_sym_446 heq) hΦ
  rw [one_mul] at h
  exact ⟨D', _, hD', hn, hj, h⟩

private theorem eq_of_finset_lem_254 {L : Type} [Field L] {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hQ : AuxNs566 g S₀ Q co cell) {C C' : AuxStruct209 L g} {μ : Lˣ} (hs : C.AuxNs4645 μ C') :
    C'.aux_sym_313 co = Q.aux_sym_226 (μ : L) (C.aux_sym_313 co) := by
  funext p
  simp only [AuxStruct209.aux_sym_313, System.aux_sym_226]
  rw [hs.2, hQ.box.2.1 p, Units.val_zpow_eq_zpow_val]

private theorem of_ring_hom_lem_75 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {C C' : AuxStruct209 R g} {μ : Rˣ}
    (hs : C.AuxNs4645 μ C') : (C.map ρ).AuxNs4645 (Units.map (ρ : R →* R') μ) (C'.map ρ) := by
  refine ⟨hs.1, fun j w => ?_⟩
  rw [eq_of_ring_hom_lem_450, eq_of_ring_hom_lem_450, hs.2, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem aux_lem_3167 {R : Type} [CommRing R] {C C' : AuxStruct209 R g} {μ : Rˣ} (hs : C.AuxNs4645 μ C') :
    C'.AuxNs4645 μ⁻¹ C := by
  refine ⟨hs.1.symm, fun j w => ?_⟩
  rw [hs.2, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]

private theorem of_ring_hom_finset_lem (hb : AuxNs4260) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    {C : AuxStruct209 R g} {S₀ : Finset ℕ} (h : C.AuxNs2025 S₀) : (C.map ρ).AuxNs2025 S₀ :=
  ⟨((hb R g C h.1).2.2.2.2.2.1 R' ρ).1, fun j w hw => by rw [eq_of_ring_hom_lem_450, h.2.1 j w hw, map_zero],
    ((hb R g C h.1).2.2.2.2.2.1 R' ρ).2.2.1 h.2.2.1, h.2.2.2⟩

private theorem mem_of_finset_lem_61 (hb : AuxNs4260) (aux_sym_9897 : auxDef_1866) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ} (hQ : AuxNs566 g S₀ Q co cell) {L : Type} [Field L]
    [CharZero L] {C C' : AuxStruct209 L g} (hC : C.AuxNs2025 S₀) (hC' : C'.AuxNs2025 S₀) {μ : Lˣ} (hs : C.AuxNs4645 μ C')
    {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.aux_sym_4531 (C.aux_sym_313 co)) :
    (z.1, Q.aux_sym_226 (μ : L) z.2) ∈ Q.aux_sym_4531 (C'.aux_sym_313 co) := by
  obtain ⟨b, D, h_step_2799, hDz⟩ := (hQ.aux_sym_4531 L C hC z).1 hz
  obtain ⟨D', -, -, hDs, -⟩ := (hb L g D h_step_2799.1.2.1).2.2.2.2.1 μ
  obtain ⟨b', hb'⟩ := (aux_sym_9897 L g C D hg hC.1).1 μ C' D' (cell z.1) b hs hDs h_step_2799
  refine (hQ.aux_sym_4531 L C' hC' _).2 ⟨b', D', hb', ?_⟩
  rw [← hDz]
  exact eq_of_finset_lem_254 hQ hDs

private theorem of_finset_lem_80 (hb : AuxNs4260) (aux_sym_9897 : auxDef_1866) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ} (hQ : AuxNs566 g S₀ Q co cell) {E : Type} [Field E]
    [CharZero E] {C C' : AuxStruct209 E g} (hC : C.AuxNs2025 S₀) (hC' : C'.AuxNs2025 S₀) {μ : Eˣ} (hs : C.AuxNs4645 μ C')
    (h : Q.AuxNs55 (C.aux_sym_313 co)) : Q.AuxNs55 (C'.aux_sym_313 co) := by
  intro L' _ ρ z hz
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  have h1 := mem_of_finset_lem_61 hb aux_sym_9897 hg hQ (of_ring_hom_finset_lem hb ρ hC') (of_ring_hom_finset_lem hb ρ hC)
    (aux_lem_3167 (of_ring_hom_lem_75 ρ hs)) (z := z) hz
  obtain ⟨z', hz', h_step_45611⟩ := h L' ρ _ h1
  refine ⟨(z'.1, Q.aux_sym_226 (μ : E) z'.2), mem_of_finset_lem_61 hb aux_sym_9897 hg hQ hC hC' hs hz', ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj h_step_45611
  refine Prod.ext e1 (funext fun p => ?_)
  have aux_sym_7858 := congrFun e2 p
  simp only [System.aux_sym_226, Function.comp_apply, map_mul, map_zpow₀] at aux_sym_7858 ⊢
  rw [← aux_sym_7858]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, inv_zpow]
  rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero ρ).2 μ.ne_zero)), one_mul]

theorem aux_lem_27540 : auxDef_8991 := by
  intro aux_sym_10018 cells aux_sym_9897 _ aux_sym_4975 g S₀ Q co cell hg hQ F _ _ C S hC h_step_52168 E _ _ _ _ hsplit v aux_sym_6589 hW
  have hb := cells.aux_sym_10313.aux_sym_9134
  have aux_sym_446 := cells.aux_sym_10313.aux_sym_7914
  have hvu : v ∈ aux_sym_279.aux_sym_325 E (Set.univ : Set (FinitePlace F)) := by
    rw [((aux_sym_10018.2.2.1 F E).1)]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hvw : v ∈ aux_sym_279.aux_sym_325 E {w} := ⟨w, rfl, hw⟩
  have h_step_53232 : w ∉ S := fun h_step_53232 => aux_sym_6589 ⟨w, h_step_53232, hw⟩
  have hcomp := (aux_sym_10018.2.2.1 F E).2.2 w v hvw
  have h_step_50423 : small g ≠ 0 := Nat.factorial_ne_zero _
  have h_step_35414 : w (small g : F) = 1 := (hcomp _).2.1 (by rw [map_natCast, ← hQ.aux_sym_9480.1]; exact hW)
  obtain ⟨O, D, μ, Ψ, hO, hD, h_step_16601, hiso⟩ := h_step_52168 w h_step_53232
  have h_step_51245 : IsUnit (small g : O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(small g : F)⁻¹, (hO _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, h_step_35414, inv_one]
    · simp [h_step_50423]
  obtain ⟨O', K', L, _, _, _, _, _, _, _, _, ρ, ρ', τ, ι, h1, h2, aux_sym_1515⟩ := aux_sym_4975 F E w O hO v hvw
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
  have h_step_13692 := ((hb O g D hD).2.2.2.2.2.1 O' ρ).1
  have h_step_37552 : IsUnit (small g : O') := by simpa using h_step_51245.map ρ
  obtain ⟨aux_sym_5554, Φ, h_step_39816, h_step_2722, h_step_44490, h_step_48894⟩ := laurent_alg_hom_exists_lem (K' := K') cells hg h_step_37552 h_step_13692
  have h_step_36955 : aux_sym_5554.AuxNs1743 fun _ : Unit => (1 : O') :=
    (aux_sym_9897 O' g (D.map ρ) aux_sym_5554 hg h_step_13692).2.1 1 Φ h_step_39816 h_step_48894 (of_ring_hom_lem_196 ρ h_step_16601)
  obtain ⟨Sc, hSc⟩ : aux_sym_5554.aux_sym_7455 ∈ Set.range cell := by
    rw [hQ.cells.2.2]; exact ⟨h_step_39816.card, h_step_39816.range⟩
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (MvPolynomial.aeval (aux_sym_5554.aux_sym_313 co) (Q.δ Sc l)) := by
    have hδ := hQ.discr O' aux_sym_5554 Sc h_step_37552 h_step_39816 h_step_2722 hSc.symm
    set ρ₀ : O' →+* AlgebraicClosure (ResidueField O') :=
      (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))).comp (residue O') with h_step_8417
    have hic := (h_step_36955 _ ρ₀).1 ⟨(), by simp⟩
    obtain ⟨l, hl⟩ := (hδ _ ρ₀).2 hic
    refine ⟨l, ?_⟩
    by_contra h_step_13830
    apply hl
    have hm : MvPolynomial.aeval (aux_sym_5554.aux_sym_313 co) (Q.δ Sc l) ∈ maximalIdeal O' :=
      (mem_maximalIdeal _).2 h_step_13830
    rw [h_step_8417, RingHom.comp_apply, (residue_eq_zero_iff _).2 hm, map_zero]
  obtain ⟨C₁, Φ₁, hC₁, hs, h_step_44608, -, -, hn₁, he₁⟩ := (hb F g C hC.1).2.2.2.2.1 μ
  have h_step_932 : C₁.AuxNs2025 S₀ := ⟨hC₁, he₁ hC.2.1, hn₁ hC.2.2.1, hs.1.trans hC.2.2.2⟩
  obtain ⟨h_step_38815, ha⟩ := aux_lem_110 hb aux_sym_446 κ hC.1 hC₁ h_step_44608
  have aux_sym_9857 := ((hb O g D hD).2.2.2.2.2.1 F O.subtype).1
  obtain ⟨h_step_49633, hb'⟩ := aux_lem_110 hb aux_sym_446 κ hC.1 aux_sym_9857 hiso
  rw [eq_of_ring_hom_lem_452, ← hθ, ← eq_of_ring_hom_lem_452] at hb'
  obtain ⟨h_step_17728, hc⟩ := aux_lem_110 hb aux_sym_446 σ h_step_13692 h_step_39816 h_step_48894
  have hL := of_laurent_alg_hom_lem aux_sym_446 (of_laurent_alg_hom_lem aux_sym_446 (aux_lem_16657 aux_sym_446 ha) hb') hc
  rw [map_one, mul_one, inv_mul_cancel] at hL
  have h_step_55016 := of_ring_hom_finset_lem hb κ h_step_932
  have h_step_8349 : IsUnit (small g : L) := (Nat.cast_ne_zero.2 h_step_50423).isUnit
  obtain ⟨bL, hbL, -⟩ := (cells.aux_sym_7146 L g (C₁.map κ) hg h_step_8349 h_step_55016.1).2 (aux_sym_5554.map σ) _
    ((hb O' g aux_sym_5554 h_step_39816).2.2.2.2.2.1 L σ).1 hL (((hb O' g aux_sym_5554 h_step_39816).2.2.2.2.2.1 L σ).2.2.1 h_step_2722).1
  have h_step_27441 : (C₁.map κ).AuxNs6072 (cell Sc) bL (aux_sym_5554.map σ) := by
    rw [hSc]
    refine ⟨hbL, ((hb O' g aux_sym_5554 h_step_39816).2.2.2.2.2.1 L σ).2.2.1 h_step_2722, ?_⟩
    rw [((hb O' g aux_sym_5554 h_step_39816).2.2.2.2.2.1 L σ).2.1]
    exact h_step_44490.map σ
  have h_step_6076 : (Sc, (aux_sym_5554.map σ).aux_sym_313 co) ∈ Q.aux_sym_4531 ((C₁.map κ).aux_sym_313 co) :=
    (hQ.aux_sym_4531 L _ h_step_55016 _).2 ⟨bL, aux_sym_5554.map σ, h_step_27441, rfl⟩
  have h_step_360 := of_finset_lem_80 hb aux_sym_9897 hg hQ (of_ring_hom_finset_lem hb (algebraMap F E) hC)
    (of_ring_hom_finset_lem hb (algebraMap F E) h_step_932) (of_ring_hom_lem_75 (algebraMap F E) hs) hsplit
  obtain ⟨z, hz, h_step_45611⟩ := h_step_360 L ι _ h_step_6076
  obtain ⟨aux_sym_10234, hz2⟩ := Prod.mk.inj h_step_45611
  have h_step_21231 : ∀ p, ι (z.2 p) = τ (algebraMap O' K' (aux_sym_5554.aux_sym_313 co p)) := fun p => (congrFun hz2 p).symm
  have hx : Q.aux_sym_226 (μ : F) (C.aux_sym_313 co) = C₁.aux_sym_313 co := (eq_of_finset_lem_254 hQ hs).symm
  refine ⟨μ, μ.ne_zero, z, ?_, fun p => ((aux_sym_1515 _ _ (h_step_21231 p)).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩), ?_, ?_⟩
  · rw [hx]; exact hz
  · refine ⟨l, ?_⟩
    set u := MvPolynomial.aeval (aux_sym_5554.aux_sym_313 co) (Q.δ Sc l)
    set a := MvPolynomial.aeval z.2 (Q.δ z.1 l)
    have h_step_23635 : ι a = τ (algebraMap O' K' u) := by
      rw [aeval_of_mvpoly_lem_11, ← aux_sym_10234, ← hz2]
      change _ = (τ.comp (algebraMap O' K')) u
      rw [aeval_of_mvpoly_lem_11]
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

end aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109
