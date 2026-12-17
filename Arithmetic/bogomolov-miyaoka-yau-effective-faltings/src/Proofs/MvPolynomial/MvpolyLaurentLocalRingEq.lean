import Proofs.General.AuxLemmas747
import Proofs.MvPolynomial.MvpolyLaurentMatrixEqZero2

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109

open aux_sym_5167.aux_sym_7962.AuxNs3968 AuxNs204

variable {g : ℕ}

private theorem eq_of_ring_hom_lem_181 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (C : AuxStruct209 R g) {N : ℕ}
    (co : Fin N → ℕ × ℤ) : (C.map ρ).aux_sym_313 co = ρ ∘ C.aux_sym_313 co :=
  rfl

private theorem aux_eq_lem_195 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (σ : R' →+* R'') (C : AuxStruct209 R g) : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  show AuxStruct209.mk _ _ = AuxStruct209.mk _ _
  congr 1

private theorem aux_lem_266 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C D : AuxStruct209 R g} (h : C.map ρ = D.map ρ) : C = D := by
  obtain ⟨aux_sym_3096, aux_sym_5426⟩ := C
  obtain ⟨aux_sym_7877, aux_sym_9992⟩ := D
  have hS : aux_sym_3096 = aux_sym_7877 := congrArg AuxStruct209.aux_sym_7455 h
  have hf : aux_sym_5426 = aux_sym_9992 := by
    funext j
    ext n
    exact hρ (congrArg (fun E : AuxStruct209 R' g => (E.f j).coeff n) h)
  rw [hS, hf]

private theorem aeval_eq_of_mvpoly_lem_4 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {N : ℕ} (x : Fin N → A)
    (P : MvPolynomial (Fin N) ℤ) : MvPolynomial.aeval (ρ ∘ x) P = ρ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aux_mem_lem_435 {N : ℕ} {co : Fin N → ℕ × ℤ} (h : Set.range co = aux_sym_8337 g)
    {P : ℕ × ℤ → Prop} (hP : ∀ i, P (co i)) : ∀ p ∈ aux_sym_8337 g, P p := by
  intro p hp
  obtain ⟨i, rfl⟩ : p ∈ Set.range co := by rw [h]; exact hp
  exact hP i

private theorem ring_hom_iff_lem {R : Type} [CommRing R] {C : AuxStruct209 R g} {ι : Type} {δ : ι → R}
    (h : C.AuxNs1743 δ) : (C.AuxNs1743 fun _ : Unit => (1 : R)) ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), ∃ l, ρ (δ l) ≠ 0 := by
  constructor
  · intro h1 L _ _ ρ
    exact (h L ρ).2 ((h1 L ρ).1 ⟨(), by simp⟩)
  · intro h2 L _ _ ρ
    exact ⟨fun _ => (h L ρ).1 (h2 L ρ), fun _ => ⟨(), by simp⟩⟩

private theorem aux_iff_lem_642 {L : Type} [Field L] {C : AuxStruct209 L g} {ι : Type} {δ : ι → L}
    (h : C.AuxNs1743 δ) : (C.AuxNs1743 fun _ : Unit => (1 : L)) ↔ ∃ l, δ l ≠ 0 := by
  rw [ring_hom_iff_lem h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L))
    exact ⟨l, fun h0 => hl (by rw [h0, map_zero])⟩
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (map_ne_zero ρ).2 hl⟩

private theorem iff_of_local_ring_lem {O : Type} [CommRing O] [IsLocalRing O] {C : AuxStruct209 O g} {ι : Type}
    {δ : ι → O} (h : C.AuxNs1743 δ) : (C.AuxNs1743 fun _ : Unit => (1 : O)) ↔ ∃ l, IsUnit (δ l) := by
  rw [ring_hom_iff_lem h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure (ResidueField O))
      ((algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O))).comp (residue O))
    refine ⟨l, ?_⟩
    by_contra hu
    apply hl
    rw [RingHom.comp_apply, (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hu), map_zero]
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (hl.map ρ).ne_zero⟩

private theorem of_ring_hom_lem_228 (cells : AuxNs66) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (hg : 0 < g)
    {C : AuxStruct209 R g} (hs : IsUnit (small g : R)) (hC : C.AuxNs91) {S : Finset ℕ} {b : Fin (2 * g) → R}
    {D : AuxStruct209 R g} (h : C.AuxNs6072 S b D) : (C.map ρ).AuxNs6072 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨hst, hN, hj⟩ := h
  obtain ⟨-, -, -, -, -, aux_sym_5060, -⟩ := cells.aux_sym_10313.aux_sym_9134 R g D hst.2.1
  refine ⟨((cells.aux_sym_7146 R g C hg hs hC).1 S b D hst).2.2 R' ρ, (aux_sym_5060 R' ρ).2.2.1 hN, ?_⟩
  rw [(aux_sym_5060 R' ρ).2.1]
  exact hj.map ρ

private theorem aux_exists_lem_133 (cells : AuxNs66) {L : Type} [Field L] (hg : 0 < g) (hs : IsUnit (small g : L))
    {C : AuxStruct209 L g} (hC : C.AuxNs91) : {D : AuxStruct209 L g | ∃ S b, C.AuxNs6072 S b D}.Finite := by
  obtain ⟨T, hT⟩ := cells.aux_sym_9819 L (AlgebraicClosure L) g C hg hs hC
  obtain ⟨r, C', aux_sym_8119⟩ := hT ⊤ fun x _ => Algebra.mem_top
  let σ : (⊤ : Subalgebra L (AlgebraicClosure L)) →+* AlgebraicClosure L :=
    (⊤ : Subalgebra L (AlgebraicClosure L)).val.toRingHom
  refine Set.Finite.of_finite_image ((Set.finite_range fun a => (C' a).map σ).subset ?_)
    fun D _ D' _ h => aux_lem_266 (algebraMap L (AlgebraicClosure L)).injective h
  rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
  have h := of_ring_hom_lem_228 cells (algebraMap L (AlgebraicClosure L)) hg hs hC hD
  have e : C.map (algebraMap L (AlgebraicClosure L)) =
      (C.map (algebraMap L (⊤ : Subalgebra L (AlgebraicClosure L)))).map σ := by
    rw [aux_eq_lem_195]
    rfl
  rw [e] at h
  obtain ⟨a, ha⟩ := aux_sym_8119.2 (AlgebraicClosure L) σ S _ _ h
  exact ⟨a, ha.symm⟩

private theorem eq_of_ring_hom_finset_lem_8 (cells : AuxNs66) {S₀ : Finset ℕ} {Q : Cone.System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hg : 0 < g) (hD : AuxNs566 g S₀ Q co cell) {L : Type} [Field L] [CharZero L]
    {C : AuxStruct209 L g} (hC : C.AuxNs2025 S₀) (aux_sym_2720 : Q.AuxNs55 (C.aux_sym_313 co)) {L' : Type} [Field L'] (ρ : L →+* L')
    {S : Finset ℕ} {b : Fin (2 * g) → L'} {D : AuxStruct209 L' g} (h : (C.map ρ).AuxNs6072 S b D) :
    ∃ D' : AuxStruct209 L g, (∃ S' b', C.AuxNs6072 S' b' D') ∧ D = D'.map ρ := by
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  obtain ⟨-, -, -, -, -, h_step_20136, -⟩ := cells.aux_sym_10313.aux_sym_9134 L g C hC.1
  have h_step_34480 : (C.map ρ).AuxNs2025 S₀ :=
    ⟨(h_step_20136 L' ρ).1, fun j w hw => by show ρ (C.c j w) = 0; rw [hC.2.1 j w hw, map_zero],
      (h_step_20136 L' ρ).2.2.1 hC.2.2.1, hC.2.2.2⟩
  have h_step_38058 : D.AuxNs91 := h.1.2.1
  have h_step_5815 : D.aux_sym_7455 = S := h.1.2.2.1
  obtain ⟨S', hS'⟩ : S ∈ Set.range cell := by
    rw [hD.cells.2.2]
    exact ⟨h_step_5815 ▸ h_step_38058.card, fun i hi => h_step_38058.range i (h_step_5815 ▸ hi)⟩
  have hz : (S', D.aux_sym_313 co) ∈ Q.aux_sym_4531 ((C.map ρ).aux_sym_313 co) :=
    (hD.aux_sym_4531 L' (C.map ρ) h_step_34480 (S', D.aux_sym_313 co)).2 ⟨b, D, by rw [hS']; exact h, rfl⟩
  rw [eq_of_ring_hom_lem_181] at hz
  obtain ⟨z', hz', h_step_45611⟩ := aux_sym_2720 L' ρ _ hz
  obtain ⟨b', D', h_step_2799, aux_sym_8282⟩ := (hD.aux_sym_4531 L C hC z').1 hz'
  refine ⟨D', ⟨_, b', h_step_2799⟩, ?_⟩
  obtain ⟨-, -, -, -, -, h_step_14250, -⟩ := cells.aux_sym_10313.aux_sym_9134 L g D' h_step_2799.1.2.1
  have h1 : S' = z'.1 := congrArg Prod.fst h_step_45611
  have h2 : D.aux_sym_313 co = ρ ∘ z'.2 := congrArg Prod.snd h_step_45611
  refine MvpolyLaurentNs.aux_eq_lem_11913 cells.aux_sym_10313.aux_sym_9134 cells.aux_sym_10313.relation hg h_step_38058 (h_step_14250 L' ρ).1 h.2.1 ((h_step_14250 L' ρ).2.2.1 h_step_2799.2.1) ?_ ?_
  · rw [h_step_5815, ← hS', h1]
    exact h_step_2799.1.2.2.1.symm
  · refine aux_mem_lem_435 hD.box.1 fun i => ?_
    have := congrFun h2 i
    rw [← aux_sym_8282] at this
    exact this

theorem aux_lem_17866 : auxDef_5078 := by
  intro cells g S₀ Q co cell hg hD L _ _
  have hs : IsUnit (small g : L) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hbl := cells.aux_sym_10313.aux_sym_9134
  refine ⟨fun C hC => ⟨?_, ?_, ?_⟩, fun C C' hC hC' hN hN' h_step_26686 aux_sym_8282 => ?_,
    fun O D S h_step_16278 h_step_38058 hDN h_step_26686 aux_sym_8282 => ?_⟩
  · have hx := (hD.point L (C.aux_sym_313 co)).2 ⟨C, hC, rfl⟩
    have hdisc := hD.discr L C Q.base hs hC.1 hC.2.2.1 (hC.2.2.2.trans hD.cells.1.symm)
    rw [aux_iff_lem_642 hdisc]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · intro T h_step_53037 h_step_32448
    have aux_sym_3246 := (cells.aux_sym_10313.generate L T g C hg h_step_53037 hC.1).2 hC.2.2.1
      (aux_mem_lem_435 hD.box.1 h_step_32448)
    obtain ⟨C₀, aux_sym_6589, aux_sym_5060, hN, hE⟩ :=
      (hbl L g C hC.1).2.2.2.2.2.2 T T.subtype Subtype.val_injective fun j w => ⟨⟨_, aux_sym_3246 j w⟩, rfl⟩
    refine ⟨C₀, ⟨aux_sym_6589, hE hC.2.1, hN hC.2.2.1, ?_⟩, aux_sym_5060⟩
    rw [← hC.2.2.2, ← aux_sym_5060]
    rfl
  · intro aux_sym_2720
    have hfin := aux_exists_lem_133 cells hg hs hC.1
    refine ⟨hfin.toFinset.card, fun a => ((hfin.toFinset.equivFin).symm a).1, fun a => ?_, ?_⟩
    · obtain ⟨S, b, h_step_2799⟩ := hfin.mem_toFinset.1 ((hfin.toFinset.equivFin).symm a).2
      exact ⟨b, h_step_2799.1.2.2.1 ▸ h_step_2799⟩
    · intro L' _ ρ S b D h
      obtain ⟨D', hD', rfl⟩ := eq_of_ring_hom_finset_lem_8 cells hg hD hC aux_sym_2720 ρ h
      refine ⟨hfin.toFinset.equivFin ⟨D', hfin.mem_toFinset.2 hD'⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
  · exact MvpolyLaurentNs.aux_eq_lem_11913 cells.aux_sym_10313.aux_sym_9134 cells.aux_sym_10313.relation hg hC hC' hN hN' h_step_26686 (aux_mem_lem_435 hD.box.1 fun i => congrFun aux_sym_8282 i)
  · have aux_sym_3246 := (cells.aux_sym_10313.generate L O.toSubring g D hg h_step_16278 h_step_38058).2 hDN (aux_mem_lem_435 hD.box.1 aux_sym_8282)
    obtain ⟨D₀, aux_sym_6589, aux_sym_5060, hN, -⟩ :=
      (hbl L g D h_step_38058).2.2.2.2.2.2 O O.subtype Subtype.val_injective fun j w => ⟨⟨_, aux_sym_3246 j w⟩, rfl⟩
    refine ⟨D₀, aux_sym_6589, aux_sym_5060, ?_⟩
    have h_step_48253 : D₀.aux_sym_7455 = cell S := by rw [← h_step_26686, ← aux_sym_5060]; rfl
    rw [iff_of_local_ring_lem (hD.discr O D₀ S h_step_16278 aux_sym_6589 (hN hDN) h_step_48253)]
    refine exists_congr fun l => ?_
    rw [← aux_sym_5060, eq_of_ring_hom_lem_181, aeval_eq_of_mvpoly_lem_4, ValuationSubring.valuation_eq_one_iff]
    rfl

end aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109
