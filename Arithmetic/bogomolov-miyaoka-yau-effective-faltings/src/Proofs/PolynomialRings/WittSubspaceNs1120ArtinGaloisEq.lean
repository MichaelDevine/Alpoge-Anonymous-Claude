import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2
import Proofs.PolynomialRings.PolynomialRingsNs94CoeffEqZero

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120

open Arithmetic2.MilnorWood.Genus (CoreArithmeticNs2430 small)

variable {g n : ℕ}

private theorem artin_galois_eq_lem_9782 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : SchemesCurvesNs12 R g n) :
    (M.map ρ).wittSubspaceDef_20 = ρ ∘ M.wittSubspaceDef_20 := by
  funext p
  rcases p with ⟨j, w⟩ | ⟨i, j⟩ <;> rfl

private theorem polynomial_rings_eq_lem_3124 {R : Type} [CommRing R] {M M' : SchemesCurvesNs12 R g n} (h₁ : M.toCoreArithmeticNs2430 = M'.toCoreArithmeticNs2430)
    (h₂ : M.val = M'.val) : M = M' := by
  obtain ⟨C, v⟩ := M
  obtain ⟨C', v'⟩ := M'
  cases h₁
  cases h₂
  rfl

private theorem schemes_curves_eq_of_mvpoly_poly_lem {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {N : ℕ} (x : Fin N → A)
    (P : MvPolynomial (Fin N) ℤ) : MvPolynomial.aeval (ρ ∘ x) P = ρ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem artin_galois_eq_of_mvpoly_poly_lem_134 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    (p : ℕ → R) (y : R⸨X⸩) : value_2 (ρ ∘ p) (y.map ρ) = ρ (value_2 p y) := by
  unfold value_2
  refine (finsum_congr fun l => ?_).trans (ρ.toAddMonoidHom.map_finsum_of_injective hρ _).symm
  simp [HahnSeries.map_coeff]

private theorem artin_galois_prop_lem_2660 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C : CoreArithmeticNs2430 R g} {p : ℕ → R} (h : IsWittSubspacePropPred52 (C.map ρ) (ρ ∘ p)) : IsWittSubspacePropPred52 C p := by
  obtain ⟨h0, val_fld_2332, hmul⟩ := h
  refine ⟨hρ (by rw [map_one]; exact h0), fun j hj => hρ (by rw [map_zero]; exact val_fld_2332 j hj), fun a b => hρ ?_⟩
  have hm : (C.f a * C.f b).map ρ = (C.map ρ).f a * (C.map ρ).f b := HahnSeries.map_mul (ρ : R →ₙ+* R')
  rw [map_mul, ← artin_galois_eq_of_mvpoly_poly_lem_134 hρ, hm]
  exact hmul a b

private theorem polynomial_rings_mem_lem_100 {N : ℕ} {co : Fin N → WittSubspaceNs16 n} (h : Set.range co = matrixLinearDef_1230 g n)
    {P : WittSubspaceNs16 n → Prop} (hP : ∀ i, P (co i)) : ∀ p ∈ matrixLinearDef_1230 g n, P p := by
  intro p hp
  obtain ⟨i, rfl⟩ : p ∈ Set.range co := by rw [h]; exact hp
  exact hP i

private theorem polynomial_rings_mem_lem_440 {p : ℕ × ℤ} (hp : p ∈ Genus.matrixLinearDef_1230 g) : (Sum.inl p : WittSubspaceNs16 n) ∈ matrixLinearDef_1230 g n :=
  Finset.inl_mem_disjSum.2 hp

private theorem polynomial_rings_mem_lem_28 (i : Fin n) {j : ℕ} (hj : j ∈ Set.Icc 1 (4 * g + 1)) :
    (Sum.inr (i, j) : WittSubspaceNs16 n) ∈ matrixLinearDef_1230 g n :=
  Finset.inr_mem_disjSum.2 (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 hj⟩)

private theorem polynomial_rings_iff_lem_86 {R : Type} [CommRing R] {M : SchemesCurvesNs12 R g n} {ι : Type} {δ : ι → R}
    (h : M.CoreArithmeticNs946 δ) : (M.CoreArithmeticNs946 fun _ : Unit => (1 : R)) ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), ∃ l, ρ (δ l) ≠ 0 := by
  constructor
  · intro h1 L _ _ ρ
    exact (h L ρ).2 ((h1 L ρ).1 ⟨(), by simp⟩)
  · intro h2 L _ _ ρ
    exact ⟨fun _ => (h L ρ).1 (h2 L ρ), fun _ => ⟨(), by simp⟩⟩

private theorem polynomial_rings_iff_lem_154 {L : Type} [Field L] {M : SchemesCurvesNs12 L g n} {ι : Type} {δ : ι → L}
    (h : M.CoreArithmeticNs946 δ) : (M.CoreArithmeticNs946 fun _ : Unit => (1 : L)) ↔ ∃ l, δ l ≠ 0 := by
  rw [polynomial_rings_iff_lem_86 h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L))
    exact ⟨l, fun h0 => hl (by rw [h0, map_zero])⟩
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (map_ne_zero ρ).2 hl⟩

private theorem polynomial_rings_iff_lem_394 {O : Type} [CommRing O] [IsLocalRing O] {M : SchemesCurvesNs12 O g n} {ι : Type}
    {δ : ι → O} (h : M.CoreArithmeticNs946 δ) : (M.CoreArithmeticNs946 fun _ : Unit => (1 : O)) ↔ ∃ l, IsUnit (δ l) := by
  rw [polynomial_rings_iff_lem_86 h]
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

private theorem polynomial_rings_eq_lem_6822 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) (core_arithmetic_eq_lem_4442 : CoreArithmeticStruct500) (hg : 0 < g) {L : Type} [Field L]
    [CharZero L] {M M' : SchemesCurvesNs12 L g n} (hM : M.CoreArithmeticModelNs) (hM' : M'.CoreArithmeticModelNs) (hN : M.PolynomialRingsNs74) (hN' : M'.PolynomialRingsNs74)
    (h_step_hyp_30238 : M.card_le_of_prime_lem_16 = M'.card_le_of_prime_lem_16) (prod_prop_lem : ∀ p ∈ matrixLinearDef_1230 g n, M.wittSubspaceDef_20 p = M'.wittSubspaceDef_20 p) : M = M' := by
  have hc : M.toCoreArithmeticNs2430 = M'.toCoreArithmeticNs2430 :=
    Genus.WittSubspaceNs1120.PolynomialRingsNs94.polynomial_rings_eq_lem_5336 cells.core_arithmetic_eq_lem_24118.val_fld_5560 cells.core_arithmetic_eq_lem_24118.relation hg hM.1 hM'.1 hN hN'
      h_step_hyp_30238 fun p hp => prod_prop_lem (Sum.inl p) (polynomial_rings_mem_lem_440 hp)
  refine polynomial_rings_eq_lem_3124 hc (funext fun i => ?_)
  obtain ⟨-, h_mem_hyp_2430⟩ := core_arithmetic_eq_lem_4442 L g M.toCoreArithmeticNs2430 hM.1
  have hp' : IsWittSubspacePropPred52 M.toCoreArithmeticNs2430 (M'.val i) := by rw [hc]; exact hM'.2 i
  exact ((h_mem_hyp_2430 (M.val i) (hM.2 i)).2.2.1 (M'.val i) hp' fun j hj =>
    (prod_prop_lem (Sum.inr (i, j)) (polynomial_rings_mem_lem_28 i hj)).symm).symm

private theorem matrix_eq_lem_46 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (σ : R' →+* R'') (C : CoreArithmeticNs2430 R g) : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  show CoreArithmeticNs2430.mk _ _ = CoreArithmeticNs2430.mk _ _
  congr 1

private theorem matrix_linear_eq_lem_104 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C D : CoreArithmeticNs2430 R g} (h : C.map ρ = D.map ρ) : C = D := by
  obtain ⟨CurveReduction, polynomial_rings_eq_lem_3538⟩ := C
  obtain ⟨MatrixLinearNs2022, mvpolyPolyDerivDef_68⟩ := D
  have hS : CurveReduction = MatrixLinearNs2022 := congrArg CoreArithmeticNs2430.card_le_of_prime_lem_16 h
  have hf : polynomial_rings_eq_lem_3538 = mvpolyPolyDerivDef_68 := by
    funext j
    ext n
    exact hρ (congrArg (fun E : CoreArithmeticNs2430 R' g => (E.f j).coeff n) h)
  rw [hS, hf]

private theorem polynomial_rings_prop_lem_1996 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hg : 0 < g) {C : CoreArithmeticNs2430 R g} (hs : IsUnit (small g : R)) (hC : C.CoreArithmeticModelNs) {S : Finset ℕ} {b : Fin (2 * g) → R}
    {D : CoreArithmeticNs2430 R g} (h : C.CoreArithmeticNs3540 S b D) : (C.map ρ).CoreArithmeticNs3540 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨hst, hN, hj⟩ := h
  obtain ⟨-, -, -, -, -, mvpoly_poly_coeff_eq_lem_106, -⟩ := cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g D hst.2.1
  refine ⟨((cells.val_fld_4310 R g C hg hs hC).1 S b D hst).2.2 R' ρ, (mvpoly_poly_coeff_eq_lem_106 R' ρ).2.2.1 hN, ?_⟩
  rw [(mvpoly_poly_coeff_eq_lem_106 R' ρ).2.1]
  exact hj.map ρ

private theorem abs_exists_lem_118 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) {L : Type} [Field L] (hg : 0 < g)
    (hs : IsUnit (small g : L)) {C : CoreArithmeticNs2430 L g} (hC : C.CoreArithmeticModelNs) : {D : CoreArithmeticNs2430 L g | ∃ S b, C.CoreArithmeticNs3540 S b D}.Finite := by
  obtain ⟨T, hT⟩ := cells.val_fld_6004 L (AlgebraicClosure L) g C hg hs hC
  obtain ⟨r, C', polynomial_rings_eq_lem_5442⟩ := hT ⊤ fun x _ => Algebra.mem_top
  let σ : (⊤ : Subalgebra L (AlgebraicClosure L)) →+* AlgebraicClosure L :=
    (⊤ : Subalgebra L (AlgebraicClosure L)).val.toRingHom
  refine Set.Finite.of_finite_image ((Set.finite_range fun a => (C' a).map σ).subset ?_)
    fun D _ D' _ h => matrix_linear_eq_lem_104 (algebraMap L (AlgebraicClosure L)).injective h
  rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
  have h := polynomial_rings_prop_lem_1996 cells (algebraMap L (AlgebraicClosure L)) hg hs hC hD
  have e : C.map (algebraMap L (AlgebraicClosure L)) =
      (C.map (algebraMap L (⊤ : Subalgebra L (AlgebraicClosure L)))).map σ := by
    rw [matrix_eq_lem_46]
    rfl
  rw [e] at h
  obtain ⟨a, ha⟩ := polynomial_rings_eq_lem_5442.2 (AlgebraicClosure L) σ S _ _ h
  exact ⟨a, ha.symm⟩

private theorem abs_exists_lem_404 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) (core_arithmetic_eq_lem_4442 : CoreArithmeticStruct500) {L : Type} [Field L]
    (hg : 0 < g) (hs : IsUnit (small g : L)) {M : SchemesCurvesNs12 L g n} (hM : M.CoreArithmeticModelNs) :
    {D : SchemesCurvesNs12 L g n | ∃ S b, M.CoreArithmeticNs3540 S b D}.Finite := by
  refine Set.Finite.of_finite_image (f := SchemesCurvesNs12.toCoreArithmeticNs2430) ((abs_exists_lem_118 cells hg hs hM.1).subset ?_) ?_
  · rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
    exact ⟨S, b, hD.1⟩
  · rintro D₁ ⟨S₁, b₁, h₁⟩ D₂ ⟨S₂, b₂, h₂⟩ hc
    obtain ⟨Φ₁, hΦ₁, -⟩ := h₁.2.2
    obtain ⟨Φ₂, hΦ₂, -⟩ := h₂.2.2
    have h_step_hyp_2620 : M.toCoreArithmeticNs2430.MatrixLinearNs62 D₁.toCoreArithmeticNs2430 1 Φ₂ := by rw [hc]; exact hΦ₂.1
    have hΦ : Φ₁ = Φ₂ := (cells.val_fld_5428 L g M.toCoreArithmeticNs2430 1 hM.1).1 D₁.toCoreArithmeticNs2430 Φ₁ Φ₂ hg hs.ne_zero hΦ₁.1 h_step_hyp_2620
    subst hΦ
    refine polynomial_rings_eq_lem_3124 hc (funext fun i => ?_)
    obtain ⟨-, h_mem_hyp_2430⟩ := core_arithmetic_eq_lem_4442 L g M.toCoreArithmeticNs2430 hM.1
    have hp₂ : IsWittSubspacePropPred52 D₁.toCoreArithmeticNs2430 (D₂.val i) := by rw [hc]; exact h₂.2.1.2 i
    exact ((h_mem_hyp_2430 (M.val i) (hM.2 i)).2.2.2.2.2 D₁.toCoreArithmeticNs2430 1 Φ₁ h₁.2.1.1 hΦ₁.1).1.unique
      ⟨h₁.2.1.2 i, hΦ₁.2 i⟩ ⟨hp₂, hΦ₂.2 i⟩

private theorem polynomial_rings_exists_lem_666 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) (core_arithmetic_eq_lem_4442 : CoreArithmeticStruct500) (val_fld_2018 : WittSubspaceStruct34)
    {S₀ : Finset ℕ} {Q : Cone.System} {co : Fin Q.N → WittSubspaceNs16 n} {cell : Fin Q.r → Finset ℕ} (hg : 0 < g)
    (hD : ArtinGaloisNs138 g n S₀ Q co cell) {L : Type} [Field L] [CharZero L] {M : SchemesCurvesNs12 L g n} (hM : M.IsForm S₀)
    (mvpoly_poly_submodule_exists_lem_6 : Q.CombinatoricsGraphNs2 (M.wittSubspaceDef_20 ∘ co)) {L' : Type} [Field L'] (ρ : L →+* L') {S : Finset ℕ} {b : Fin (2 * g) → L'}
    {D : SchemesCurvesNs12 L' g n} (h : (M.map ρ).CoreArithmeticNs3540 S b D) :
    ∃ D' : SchemesCurvesNs12 L g n, (∃ S' b', M.CoreArithmeticNs3540 S' b' D') ∧ D = D'.map ρ := by
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  obtain ⟨-, -, -, -, -, h_witt_eq_hyp_4, -⟩ := cells.core_arithmetic_eq_lem_24118.val_fld_5560 L g M.toCoreArithmeticNs2430 hM.1.1
  have h_norm_le_hyp_96 : (M.map ρ).IsForm S₀ :=
    ⟨⟨(h_witt_eq_hyp_4 L' ρ).1, fun j w hw => by show ρ (M.c j w) = 0; rw [hM.1.2.1 j w hw, map_zero],
      (h_witt_eq_hyp_4 L' ρ).2.2.1 hM.1.2.2.1, hM.1.2.2.2⟩, ((val_fld_2018 L g n M hg hM.2).2.2.2.2.2.2 L' ρ).1⟩
  have h_step_hyp_43102 : D.CoreArithmeticModelNs := h.2.1
  have h_eq_hyp_986 : D.card_le_of_prime_lem_16 = S := h.1.1.2.2.1
  obtain ⟨S', hS'⟩ : S ∈ Set.range cell := by
    rw [hD.cells.2.2]
    exact ⟨h_eq_hyp_986 ▸ h_step_hyp_43102.1.card, fun i hi => h_step_hyp_43102.1.range i (h_eq_hyp_986 ▸ hi)⟩
  have hz : (S', D.wittSubspaceDef_20 ∘ co) ∈ Q.forms ((M.map ρ).wittSubspaceDef_20 ∘ co) :=
    (hD.forms L' (M.map ρ) h_norm_le_hyp_96 (S', D.wittSubspaceDef_20 ∘ co)).2
      ⟨b, D, show (M.map ρ).CoreArithmeticNs3540 (cell S') b D by rw [hS']; exact h, rfl⟩
  rw [artin_galois_eq_lem_9782] at hz
  obtain ⟨z', hz', h_eq_hyp_7932⟩ := mvpoly_poly_submodule_exists_lem_6 L' ρ _ hz
  obtain ⟨b', D', h_exists_hyp_20, matrix_linear_eq_lem_10524⟩ := (hD.forms L M hM z').1 hz'
  refine ⟨D', ⟨_, b', h_exists_hyp_20⟩, ?_⟩
  obtain ⟨-, -, -, -, -, h_step_hyp_16166, -⟩ := cells.core_arithmetic_eq_lem_24118.val_fld_5560 L g D'.toCoreArithmeticNs2430 h_exists_hyp_20.2.1.1
  have h1 : S' = z'.1 := congrArg Prod.fst h_eq_hyp_7932
  have h2 : D.wittSubspaceDef_20 ∘ co = ρ ∘ z'.2 := congrArg Prod.snd h_eq_hyp_7932
  refine polynomial_rings_eq_lem_6822 cells core_arithmetic_eq_lem_4442 hg h_step_hyp_43102 ((val_fld_2018 L g n D' hg h_exists_hyp_20.2.1).2.2.2.2.2.2 L' ρ).1 h.1.2.1
    ((h_step_hyp_16166 L' ρ).2.2.1 h_exists_hyp_20.1.2.1) ?_ ?_
  · show D.card_le_of_prime_lem_16 = D'.card_le_of_prime_lem_16
    rw [h_eq_hyp_986, ← hS', h1]
    exact h_exists_hyp_20.1.1.2.2.1.symm
  · refine polynomial_rings_mem_lem_100 hD.box.1 fun i => ?_
    have := congrFun h2 i
    rw [← matrix_linear_eq_lem_10524] at this
    rw [artin_galois_eq_lem_9782]
    exact this

theorem polynomial_rings_eq_lem_726 : IsCoreArithmeticEqPred1782 := by
  intro core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 val_fld_2018 g n S₀ Q co cell hg hD L _ _
  have cells := core_arithmetic_eq_lem_11594.cells
  have hs : IsUnit (small g : L) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hbl := cells.core_arithmetic_eq_lem_24118.val_fld_5560
  refine ⟨fun M hM => ⟨?_, ?_, ?_⟩, fun M M' hM hM' hN hN' h_step_hyp_30238 matrix_linear_eq_lem_10524 => ?_,
    fun O D S h_eq_hyp_2826 h_step_hyp_43102 hDN h_step_hyp_30238 matrix_linear_eq_lem_10524 => ?_⟩
  · have hx := (hD.point L (M.wittSubspaceDef_20 ∘ co)).2 ⟨M, hM, rfl⟩
    have hdisc := hD.discr L M Q.base hs hM.2 hM.1.2.2.1 (hM.1.2.2.2.trans hD.cells.1.symm)
    show _ ↔ M.CoreArithmeticNs946 fun _ : Unit => (1 : L)
    rw [polynomial_rings_iff_lem_154 hdisc]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · intro T h_sum_hyp_338 h_step_hyp_36760
    have h_step_hyp_1538 := polynomial_rings_mem_lem_100 (P := fun p => M.wittSubspaceDef_20 p ∈ T) hD.box.1 h_step_hyp_36760
    have core_arithmetic_eq_lem_7230 := (cells.core_arithmetic_eq_lem_24118.generate L T g M.toCoreArithmeticNs2430 hg h_sum_hyp_338 hM.1.1).2 hM.1.2.2.1
      fun p hp => h_step_hyp_1538 _ (polynomial_rings_mem_lem_440 hp)
    have zmodDef_48 : ∀ i j, M.val i j ∈ T := fun i =>
      ((core_arithmetic_eq_lem_4442 L g M.toCoreArithmeticNs2430 hM.1.1).2 (M.val i) (hM.2.2 i)).2.2.2.1 T core_arithmetic_eq_lem_7230 fun j hj => h_step_hyp_1538 _ (polynomial_rings_mem_lem_28 i hj)
    obtain ⟨C₀, core_arithmetic_eq_lem_15176, mvpoly_poly_coeff_eq_lem_106, hN, hE⟩ :=
      (hbl L g M.toCoreArithmeticNs2430 hM.1.1).2.2.2.2.2.2 T T.subtype Subtype.val_injective fun j w => ⟨⟨_, core_arithmetic_eq_lem_7230 j w⟩, rfl⟩
    let M₀ : SchemesCurvesNs12 T g n := ⟨C₀, fun i j => ⟨M.val i j, zmodDef_48 i j⟩⟩
    have h_step_hyp_58396 : M₀.map T.subtype = M := polynomial_rings_eq_lem_3124 mvpoly_poly_coeff_eq_lem_106 rfl
    refine ⟨M₀, ⟨⟨core_arithmetic_eq_lem_15176, hE hM.1.2.1, hN hM.1.2.2.1, ?_⟩, core_arithmetic_eq_lem_15176, fun i => artin_galois_prop_lem_2660 (ρ := T.subtype) Subtype.val_injective ?_⟩, h_step_hyp_58396⟩
    · rw [← hM.1.2.2.2, ← mvpoly_poly_coeff_eq_lem_106]
      rfl
    · rw [mvpoly_poly_coeff_eq_lem_106]
      exact hM.2.2 i
  · intro mvpoly_poly_submodule_exists_lem_6
    have hfin := abs_exists_lem_404 cells core_arithmetic_eq_lem_4442 hg hs hM.2
    refine ⟨hfin.toFinset.card, fun a => ((hfin.toFinset.equivFin).symm a).1, fun a => ?_, ?_⟩
    · obtain ⟨S, b, h_exists_hyp_20⟩ := hfin.mem_toFinset.1 ((hfin.toFinset.equivFin).symm a).2
      exact ⟨b, h_exists_hyp_20.1.1.2.2.1 ▸ h_exists_hyp_20⟩
    · intro L' _ ρ S b D h
      obtain ⟨D', hD', rfl⟩ := polynomial_rings_exists_lem_666 cells core_arithmetic_eq_lem_4442 val_fld_2018 hg hD hM mvpoly_poly_submodule_exists_lem_6 ρ h
      refine ⟨hfin.toFinset.equivFin ⟨D', hfin.mem_toFinset.2 hD'⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
  · exact polynomial_rings_eq_lem_6822 cells core_arithmetic_eq_lem_4442 hg hM hM' hN hN' h_step_hyp_30238
      (polynomial_rings_mem_lem_100 hD.box.1 fun i => congrFun matrix_linear_eq_lem_10524 i)
  · have h_step_hyp_1538 := polynomial_rings_mem_lem_100 (P := fun p => D.wittSubspaceDef_20 p ∈ O) hD.box.1 matrix_linear_eq_lem_10524
    have core_arithmetic_eq_lem_7230 := (cells.core_arithmetic_eq_lem_24118.generate L O.toSubring g D.toCoreArithmeticNs2430 hg h_eq_hyp_2826 h_step_hyp_43102.1).2 hDN
      fun p hp => h_step_hyp_1538 _ (polynomial_rings_mem_lem_440 hp)
    have zmodDef_48 : ∀ i j, D.val i j ∈ O := fun i =>
      ((core_arithmetic_eq_lem_4442 L g D.toCoreArithmeticNs2430 h_step_hyp_43102.1).2 (D.val i) (h_step_hyp_43102.2 i)).2.2.2.1 O.toSubring core_arithmetic_eq_lem_7230
        fun j hj => h_step_hyp_1538 _ (polynomial_rings_mem_lem_28 i hj)
    obtain ⟨D₀, core_arithmetic_eq_lem_15176, mvpoly_poly_coeff_eq_lem_106, hN, -⟩ :=
      (hbl L g D.toCoreArithmeticNs2430 h_step_hyp_43102.1).2.2.2.2.2.2 O O.subtype Subtype.val_injective fun j w => ⟨⟨_, core_arithmetic_eq_lem_7230 j w⟩, rfl⟩
    let D₁ : SchemesCurvesNs12 O g n := ⟨D₀, fun i j => ⟨D.val i j, zmodDef_48 i j⟩⟩
    have h_step_hyp_59768 : D₁.map O.subtype = D := polynomial_rings_eq_lem_3124 mvpoly_poly_coeff_eq_lem_106 rfl
    have hv₁ : D₁.CoreArithmeticModelNs := ⟨core_arithmetic_eq_lem_15176, fun i => artin_galois_prop_lem_2660 (ρ := O.subtype) Subtype.val_injective (by rw [mvpoly_poly_coeff_eq_lem_106]; exact h_step_hyp_43102.2 i)⟩
    refine ⟨D₁, hv₁, h_step_hyp_59768, ?_⟩
    have h_step_hyp_48276 : D₁.card_le_of_prime_lem_16 = cell S := by rw [← h_step_hyp_30238, ← mvpoly_poly_coeff_eq_lem_106]; rfl
    show _ ↔ D₁.CoreArithmeticNs946 fun _ : Unit => (1 : O)
    rw [polynomial_rings_iff_lem_394 (hD.discr O D₁ S h_eq_hyp_2826 hv₁ (hN hDN) h_step_hyp_48276)]
    refine exists_congr fun l => ?_
    rw [← h_step_hyp_59768, artin_galois_eq_lem_9782, Function.comp_assoc, schemes_curves_eq_of_mvpoly_poly_lem, ValuationSubring.valuation_eq_one_iff]
    rfl

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
