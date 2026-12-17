import Proofs.General.AuxLemmas744
import Proofs.MvPolynomial.MvpolyLaurentMatrixEqZero2

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109

open aux_sym_5167.aux_sym_7962.AuxNs3968 (AuxStruct209 small)

variable {g n : ℕ}

private theorem eq_of_ring_hom_lem_424 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : aux_sym_126 R g n) :
    (M.map ρ).aux_sym_201 = ρ ∘ M.aux_sym_201 := by
  funext p
  rcases p with ⟨j, w⟩ | ⟨i, j⟩ <;> rfl

private theorem aux_eq_lem_7000 {R : Type} [CommRing R] {M M' : aux_sym_126 R g n} (h₁ : M.toAuxStruct209 = M'.toAuxStruct209)
    (h₂ : M.val = M'.val) : M = M' := by
  obtain ⟨C, v⟩ := M
  obtain ⟨C', v'⟩ := M'
  cases h₁
  cases h₂
  rfl

private theorem aeval_eq_of_mvpoly_lem_4 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {N : ℕ} (x : Fin N → A)
    (P : MvPolynomial (Fin N) ℤ) : MvPolynomial.aeval (ρ ∘ x) P = ρ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aux_eq_lem_5541 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    (p : ℕ → R) (y : R⸨X⸩) : aux_sym_42 (ρ ∘ p) (y.map ρ) = ρ (aux_sym_42 p y) := by
  unfold aux_sym_42
  refine (finsum_congr fun l => ?_).trans (ρ.toAddMonoidHom.map_finsum_of_injective hρ _).symm
  simp [HahnSeries.map_coeff]

private theorem of_ring_hom_lem_191 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C : AuxStruct209 R g} {p : ℕ → R} (h : aux_decl_954 (C.map ρ) (ρ ∘ p)) : aux_decl_954 C p := by
  obtain ⟨h0, aux_sym_3898, hmul⟩ := h
  refine ⟨hρ (by rw [map_one]; exact h0), fun j hj => hρ (by rw [map_zero]; exact aux_sym_3898 j hj), fun a b => hρ ?_⟩
  have hm : (C.f a * C.f b).map ρ = (C.map ρ).f a * (C.map ρ).f b := HahnSeries.map_mul (ρ : R →ₙ+* R')
  rw [map_mul, ← aux_eq_lem_5541 hρ, hm]
  exact hmul a b

private theorem aux_mem_lem_435 {N : ℕ} {co : Fin N → AuxNs73 n} (h : Set.range co = aux_sym_8337 g n)
    {P : AuxNs73 n → Prop} (hP : ∀ i, P (co i)) : ∀ p ∈ aux_sym_8337 g n, P p := by
  intro p hp
  obtain ⟨i, rfl⟩ : p ∈ Set.range co := by rw [h]; exact hp
  exact hP i

private theorem aux_mem_lem_1926 {p : ℕ × ℤ} (hp : p ∈ AuxNs3968.aux_sym_8337 g) : (Sum.inl p : AuxNs73 n) ∈ aux_sym_8337 g n :=
  Finset.inl_mem_disjSum.2 hp

private theorem aux_mem_lem_116 (i : Fin n) {j : ℕ} (hj : j ∈ Set.Icc 1 (4 * g + 1)) :
    (Sum.inr (i, j) : AuxNs73 n) ∈ aux_sym_8337 g n :=
  Finset.inr_mem_disjSum.2 (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 hj⟩)

private theorem ring_hom_iff_lem {R : Type} [CommRing R] {M : aux_sym_126 R g n} {ι : Type} {δ : ι → R}
    (h : M.AuxNs1743 δ) : (M.AuxNs1743 fun _ : Unit => (1 : R)) ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), ∃ l, ρ (δ l) ≠ 0 := by
  constructor
  · intro h1 L _ _ ρ
    exact (h L ρ).2 ((h1 L ρ).1 ⟨(), by simp⟩)
  · intro h2 L _ _ ρ
    exact ⟨fun _ => (h L ρ).1 (h2 L ρ), fun _ => ⟨(), by simp⟩⟩

private theorem aux_iff_lem_642 {L : Type} [Field L] {M : aux_sym_126 L g n} {ι : Type} {δ : ι → L}
    (h : M.AuxNs1743 δ) : (M.AuxNs1743 fun _ : Unit => (1 : L)) ↔ ∃ l, δ l ≠ 0 := by
  rw [ring_hom_iff_lem h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L))
    exact ⟨l, fun h0 => hl (by rw [h0, map_zero])⟩
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (map_ne_zero ρ).2 hl⟩

private theorem iff_of_local_ring_lem {O : Type} [CommRing O] [IsLocalRing O] {M : aux_sym_126 O g n} {ι : Type}
    {δ : ι → O} (h : M.AuxNs1743 δ) : (M.AuxNs1743 fun _ : Unit => (1 : O)) ↔ ∃ l, IsUnit (δ l) := by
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

private theorem aux_eq_lem_15330 (cells : AuxNs3968.AuxNs204.AuxNs66) (aux_sym_2087 : aux_decl_999) (hg : 0 < g) {L : Type} [Field L]
    [CharZero L] {M M' : aux_sym_126 L g n} (hM : M.AuxNs91) (hM' : M'.AuxNs91) (hN : M.AuxNs285) (hN' : M'.AuxNs285)
    (h_step_26686 : M.aux_sym_7455 = M'.aux_sym_7455) (aux_sym_903 : ∀ p ∈ aux_sym_8337 g n, M.aux_sym_201 p = M'.aux_sym_201 p) : M = M' := by
  have hc : M.toAuxStruct209 = M'.toAuxStruct209 :=
    AuxNs3968.aux_sym_10109.MvpolyLaurentNs.aux_eq_lem_11913 cells.aux_sym_10313.aux_sym_9134 cells.aux_sym_10313.relation hg hM.1 hM'.1 hN hN'
      h_step_26686 fun p hp => aux_sym_903 (Sum.inl p) (aux_mem_lem_1926 hp)
  refine aux_eq_lem_7000 hc (funext fun i => ?_)
  obtain ⟨-, h_step_31441⟩ := aux_sym_2087 L g M.toAuxStruct209 hM.1
  have hp' : aux_decl_954 M.toAuxStruct209 (M'.val i) := by rw [hc]; exact hM'.2 i
  exact ((h_step_31441 (M.val i) (hM.2 i)).2.2.1 (M'.val i) hp' fun j hj =>
    (aux_sym_903 (Sum.inr (i, j)) (aux_mem_lem_116 i hj)).symm).symm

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

private theorem of_ring_hom_lem_228 (cells : AuxNs3968.AuxNs204.AuxNs66) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hg : 0 < g) {C : AuxStruct209 R g} (hs : IsUnit (small g : R)) (hC : C.AuxNs91) {S : Finset ℕ} {b : Fin (2 * g) → R}
    {D : AuxStruct209 R g} (h : C.AuxNs6072 S b D) : (C.map ρ).AuxNs6072 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨hst, hN, hj⟩ := h
  obtain ⟨-, -, -, -, -, aux_sym_5060, -⟩ := cells.aux_sym_10313.aux_sym_9134 R g D hst.2.1
  refine ⟨((cells.aux_sym_7146 R g C hg hs hC).1 S b D hst).2.2 R' ρ, (aux_sym_5060 R' ρ).2.2.1 hN, ?_⟩
  rw [(aux_sym_5060 R' ρ).2.1]
  exact hj.map ρ

private theorem aux_exists_lem_133 (cells : AuxNs3968.AuxNs204.AuxNs66) {L : Type} [Field L] (hg : 0 < g)
    (hs : IsUnit (small g : L)) {C : AuxStruct209 L g} (hC : C.AuxNs91) : {D : AuxStruct209 L g | ∃ S b, C.AuxNs6072 S b D}.Finite := by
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

private theorem aux_exists_lem_425 (cells : AuxNs3968.AuxNs204.AuxNs66) (aux_sym_2087 : aux_decl_999) {L : Type} [Field L]
    (hg : 0 < g) (hs : IsUnit (small g : L)) {M : aux_sym_126 L g n} (hM : M.AuxNs91) :
    {D : aux_sym_126 L g n | ∃ S b, M.AuxNs6072 S b D}.Finite := by
  refine Set.Finite.of_finite_image (f := aux_sym_126.toAuxStruct209) ((aux_exists_lem_133 cells hg hs hM.1).subset ?_) ?_
  · rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
    exact ⟨S, b, hD.1⟩
  · rintro D₁ ⟨S₁, b₁, h₁⟩ D₂ ⟨S₂, b₂, h₂⟩ hc
    obtain ⟨Φ₁, hΦ₁, -⟩ := h₁.2.2
    obtain ⟨Φ₂, hΦ₂, -⟩ := h₂.2.2
    have h_step_2266 : M.toAuxStruct209.AuxNs199 D₁.toAuxStruct209 1 Φ₂ := by rw [hc]; exact hΦ₂.1
    have hΦ : Φ₁ = Φ₂ := (cells.aux_sym_8896 L g M.toAuxStruct209 1 hM.1).1 D₁.toAuxStruct209 Φ₁ Φ₂ hg hs.ne_zero hΦ₁.1 h_step_2266
    subst hΦ
    refine aux_eq_lem_7000 hc (funext fun i => ?_)
    obtain ⟨-, h_step_31441⟩ := aux_sym_2087 L g M.toAuxStruct209 hM.1
    have hp₂ : aux_decl_954 D₁.toAuxStruct209 (D₂.val i) := by rw [hc]; exact h₂.2.1.2 i
    exact ((h_step_31441 (M.val i) (hM.2 i)).2.2.2.2.2 D₁.toAuxStruct209 1 Φ₁ h₁.2.1.1 hΦ₁.1).1.unique
      ⟨h₁.2.1.2 i, hΦ₁.2 i⟩ ⟨hp₂, hΦ₂.2 i⟩

private theorem eq_of_ring_hom_finset_lem_8 (cells : AuxNs3968.AuxNs204.AuxNs66) (aux_sym_2087 : aux_decl_999) (aux_sym_3477 : ringHomAlgHomDef_10)
    {S₀ : Finset ℕ} {Q : Cone.System} {co : Fin Q.N → AuxNs73 n} {cell : Fin Q.r → Finset ℕ} (hg : 0 < g)
    (hD : AuxNs566 g n S₀ Q co cell) {L : Type} [Field L] [CharZero L] {M : aux_sym_126 L g n} (hM : M.AuxNs2025 S₀)
    (aux_sym_2720 : Q.AuxNs55 (M.aux_sym_201 ∘ co)) {L' : Type} [Field L'] (ρ : L →+* L') {S : Finset ℕ} {b : Fin (2 * g) → L'}
    {D : aux_sym_126 L' g n} (h : (M.map ρ).AuxNs6072 S b D) :
    ∃ D' : aux_sym_126 L g n, (∃ S' b', M.AuxNs6072 S' b' D') ∧ D = D'.map ρ := by
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  obtain ⟨-, -, -, -, -, h_step_20136, -⟩ := cells.aux_sym_10313.aux_sym_9134 L g M.toAuxStruct209 hM.1.1
  have h_step_29744 : (M.map ρ).AuxNs2025 S₀ :=
    ⟨⟨(h_step_20136 L' ρ).1, fun j w hw => by show ρ (M.c j w) = 0; rw [hM.1.2.1 j w hw, map_zero],
      (h_step_20136 L' ρ).2.2.1 hM.1.2.2.1, hM.1.2.2.2⟩, ((aux_sym_3477 L g n M hg hM.2).2.2.2.2.2.2 L' ρ).1⟩
  have h_step_38058 : D.AuxNs91 := h.2.1
  have h_step_5815 : D.aux_sym_7455 = S := h.1.1.2.2.1
  obtain ⟨S', hS'⟩ : S ∈ Set.range cell := by
    rw [hD.cells.2.2]
    exact ⟨h_step_5815 ▸ h_step_38058.1.card, fun i hi => h_step_38058.1.range i (h_step_5815 ▸ hi)⟩
  have hz : (S', D.aux_sym_201 ∘ co) ∈ Q.aux_sym_4531 ((M.map ρ).aux_sym_201 ∘ co) :=
    (hD.aux_sym_4531 L' (M.map ρ) h_step_29744 (S', D.aux_sym_201 ∘ co)).2
      ⟨b, D, show (M.map ρ).AuxNs6072 (cell S') b D by rw [hS']; exact h, rfl⟩
  rw [eq_of_ring_hom_lem_424] at hz
  obtain ⟨z', hz', h_step_45611⟩ := aux_sym_2720 L' ρ _ hz
  obtain ⟨b', D', h_step_2799, aux_sym_8282⟩ := (hD.aux_sym_4531 L M hM z').1 hz'
  refine ⟨D', ⟨_, b', h_step_2799⟩, ?_⟩
  obtain ⟨-, -, -, -, -, h_step_14250, -⟩ := cells.aux_sym_10313.aux_sym_9134 L g D'.toAuxStruct209 h_step_2799.2.1.1
  have h1 : S' = z'.1 := congrArg Prod.fst h_step_45611
  have h2 : D.aux_sym_201 ∘ co = ρ ∘ z'.2 := congrArg Prod.snd h_step_45611
  refine aux_eq_lem_15330 cells aux_sym_2087 hg h_step_38058 ((aux_sym_3477 L g n D' hg h_step_2799.2.1).2.2.2.2.2.2 L' ρ).1 h.1.2.1
    ((h_step_14250 L' ρ).2.2.1 h_step_2799.1.2.1) ?_ ?_
  · show D.aux_sym_7455 = D'.aux_sym_7455
    rw [h_step_5815, ← hS', h1]
    exact h_step_2799.1.1.2.2.1.symm
  · refine aux_mem_lem_435 hD.box.1 fun i => ?_
    have := congrFun h2 i
    rw [← aux_sym_8282] at this
    rw [eq_of_ring_hom_lem_424]
    exact this

theorem aux_lem_3460 : auxDef_8275 := by
  intro aux_sym_5141 aux_sym_2087 aux_sym_3477 g n S₀ Q co cell hg hD L _ _
  have cells := aux_sym_5141.cells
  have hs : IsUnit (small g : L) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hbl := cells.aux_sym_10313.aux_sym_9134
  refine ⟨fun M hM => ⟨?_, ?_, ?_⟩, fun M M' hM hM' hN hN' h_step_26686 aux_sym_8282 => ?_,
    fun O D S h_step_16278 h_step_38058 hDN h_step_26686 aux_sym_8282 => ?_⟩
  · have hx := (hD.point L (M.aux_sym_201 ∘ co)).2 ⟨M, hM, rfl⟩
    have hdisc := hD.discr L M Q.base hs hM.2 hM.1.2.2.1 (hM.1.2.2.2.trans hD.cells.1.symm)
    show _ ↔ M.AuxNs1743 fun _ : Unit => (1 : L)
    rw [aux_iff_lem_642 hdisc]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · intro T h_step_53037 h_step_32448
    have h_step_1308 := aux_mem_lem_435 (P := fun p => M.aux_sym_201 p ∈ T) hD.box.1 h_step_32448
    have aux_sym_3246 := (cells.aux_sym_10313.generate L T g M.toAuxStruct209 hg h_step_53037 hM.1.1).2 hM.1.2.2.1
      fun p hp => h_step_1308 _ (aux_mem_lem_1926 hp)
    have aux_sym_1515 : ∀ i j, M.val i j ∈ T := fun i =>
      ((aux_sym_2087 L g M.toAuxStruct209 hM.1.1).2 (M.val i) (hM.2.2 i)).2.2.2.1 T aux_sym_3246 fun j hj => h_step_1308 _ (aux_mem_lem_116 i hj)
    obtain ⟨C₀, aux_sym_6589, aux_sym_5060, hN, hE⟩ :=
      (hbl L g M.toAuxStruct209 hM.1.1).2.2.2.2.2.2 T T.subtype Subtype.val_injective fun j w => ⟨⟨_, aux_sym_3246 j w⟩, rfl⟩
    let M₀ : aux_sym_126 T g n := ⟨C₀, fun i j => ⟨M.val i j, aux_sym_1515 i j⟩⟩
    have h_step_51684 : M₀.map T.subtype = M := aux_eq_lem_7000 aux_sym_5060 rfl
    refine ⟨M₀, ⟨⟨aux_sym_6589, hE hM.1.2.1, hN hM.1.2.2.1, ?_⟩, aux_sym_6589, fun i => of_ring_hom_lem_191 (ρ := T.subtype) Subtype.val_injective ?_⟩, h_step_51684⟩
    · rw [← hM.1.2.2.2, ← aux_sym_5060]
      rfl
    · rw [aux_sym_5060]
      exact hM.2.2 i
  · intro aux_sym_2720
    have hfin := aux_exists_lem_425 cells aux_sym_2087 hg hs hM.2
    refine ⟨hfin.toFinset.card, fun a => ((hfin.toFinset.equivFin).symm a).1, fun a => ?_, ?_⟩
    · obtain ⟨S, b, h_step_2799⟩ := hfin.mem_toFinset.1 ((hfin.toFinset.equivFin).symm a).2
      exact ⟨b, h_step_2799.1.1.2.2.1 ▸ h_step_2799⟩
    · intro L' _ ρ S b D h
      obtain ⟨D', hD', rfl⟩ := eq_of_ring_hom_finset_lem_8 cells aux_sym_2087 aux_sym_3477 hg hD hM aux_sym_2720 ρ h
      refine ⟨hfin.toFinset.equivFin ⟨D', hfin.mem_toFinset.2 hD'⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
  · exact aux_eq_lem_15330 cells aux_sym_2087 hg hM hM' hN hN' h_step_26686
      (aux_mem_lem_435 hD.box.1 fun i => congrFun aux_sym_8282 i)
  · have h_step_1308 := aux_mem_lem_435 (P := fun p => D.aux_sym_201 p ∈ O) hD.box.1 aux_sym_8282
    have aux_sym_3246 := (cells.aux_sym_10313.generate L O.toSubring g D.toAuxStruct209 hg h_step_16278 h_step_38058.1).2 hDN
      fun p hp => h_step_1308 _ (aux_mem_lem_1926 hp)
    have aux_sym_1515 : ∀ i j, D.val i j ∈ O := fun i =>
      ((aux_sym_2087 L g D.toAuxStruct209 h_step_38058.1).2 (D.val i) (h_step_38058.2 i)).2.2.2.1 O.toSubring aux_sym_3246
        fun j hj => h_step_1308 _ (aux_mem_lem_116 i hj)
    obtain ⟨D₀, aux_sym_6589, aux_sym_5060, hN, -⟩ :=
      (hbl L g D.toAuxStruct209 h_step_38058.1).2.2.2.2.2.2 O O.subtype Subtype.val_injective fun j w => ⟨⟨_, aux_sym_3246 j w⟩, rfl⟩
    let D₁ : aux_sym_126 O g n := ⟨D₀, fun i j => ⟨D.val i j, aux_sym_1515 i j⟩⟩
    have h_step_52884 : D₁.map O.subtype = D := aux_eq_lem_7000 aux_sym_5060 rfl
    have hv₁ : D₁.AuxNs91 := ⟨aux_sym_6589, fun i => of_ring_hom_lem_191 (ρ := O.subtype) Subtype.val_injective (by rw [aux_sym_5060]; exact h_step_38058.2 i)⟩
    refine ⟨D₁, hv₁, h_step_52884, ?_⟩
    have h_step_42709 : D₁.aux_sym_7455 = cell S := by rw [← h_step_26686, ← aux_sym_5060]; rfl
    show _ ↔ D₁.AuxNs1743 fun _ : Unit => (1 : O)
    rw [iff_of_local_ring_lem (hD.discr O D₁ S h_step_16278 hv₁ (hN hDN) h_step_42709)]
    refine exists_congr fun l => ?_
    rw [← h_step_52884, eq_of_ring_hom_lem_424, Function.comp_assoc, aeval_eq_of_mvpoly_lem_4, ValuationSubring.valuation_eq_one_iff]
    rfl

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
