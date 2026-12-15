import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart3
import Proofs.PolynomialRings.PolynomialRingsNs94CoeffEqZero

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120

open Arithmetic2.MilnorWood.Genus PolynomialRingsNs50

variable {g : ℕ}

private theorem polynomial_rings_eq_lem_2776 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (C : CoreArithmeticNs2430 R g) {N : ℕ}
    (co : Fin N → ℕ × ℤ) : (C.map ρ).combinatorics_graph_eq_of_finrank_lem co = ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co :=
  rfl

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

private theorem schemes_curves_eq_of_mvpoly_poly_lem {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {N : ℕ} (x : Fin N → A)
    (P : MvPolynomial (Fin N) ℤ) : MvPolynomial.aeval (ρ ∘ x) P = ρ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem polynomial_rings_mem_lem_100 {N : ℕ} {co : Fin N → ℕ × ℤ} (h : Set.range co = matrixLinearDef_1230 g)
    {P : ℕ × ℤ → Prop} (hP : ∀ i, P (co i)) : ∀ p ∈ matrixLinearDef_1230 g, P p := by
  intro p hp
  obtain ⟨i, rfl⟩ : p ∈ Set.range co := by rw [h]; exact hp
  exact hP i

private theorem polynomial_rings_iff_lem_86 {R : Type} [CommRing R] {C : CoreArithmeticNs2430 R g} {ι : Type} {δ : ι → R}
    (h : C.CoreArithmeticNs946 δ) : (C.CoreArithmeticNs946 fun _ : Unit => (1 : R)) ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), ∃ l, ρ (δ l) ≠ 0 := by
  constructor
  · intro h1 L _ _ ρ
    exact (h L ρ).2 ((h1 L ρ).1 ⟨(), by simp⟩)
  · intro h2 L _ _ ρ
    exact ⟨fun _ => (h L ρ).1 (h2 L ρ), fun _ => ⟨(), by simp⟩⟩

private theorem polynomial_rings_iff_lem_154 {L : Type} [Field L] {C : CoreArithmeticNs2430 L g} {ι : Type} {δ : ι → L}
    (h : C.CoreArithmeticNs946 δ) : (C.CoreArithmeticNs946 fun _ : Unit => (1 : L)) ↔ ∃ l, δ l ≠ 0 := by
  rw [polynomial_rings_iff_lem_86 h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L))
    exact ⟨l, fun h0 => hl (by rw [h0, map_zero])⟩
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (map_ne_zero ρ).2 hl⟩

private theorem polynomial_rings_iff_lem_394 {O : Type} [CommRing O] [IsLocalRing O] {C : CoreArithmeticNs2430 O g} {ι : Type}
    {δ : ι → O} (h : C.CoreArithmeticNs946 δ) : (C.CoreArithmeticNs946 fun _ : Unit => (1 : O)) ↔ ∃ l, IsUnit (δ l) := by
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

private theorem polynomial_rings_prop_lem_1996 (cells : ConvexMeasureNs20) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (hg : 0 < g)
    {C : CoreArithmeticNs2430 R g} (hs : IsUnit (small g : R)) (hC : C.CoreArithmeticModelNs) {S : Finset ℕ} {b : Fin (2 * g) → R}
    {D : CoreArithmeticNs2430 R g} (h : C.CoreArithmeticNs3540 S b D) : (C.map ρ).CoreArithmeticNs3540 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨hst, hN, hj⟩ := h
  obtain ⟨-, -, -, -, -, mvpoly_poly_coeff_eq_lem_106, -⟩ := cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g D hst.2.1
  refine ⟨((cells.val_fld_4310 R g C hg hs hC).1 S b D hst).2.2 R' ρ, (mvpoly_poly_coeff_eq_lem_106 R' ρ).2.2.1 hN, ?_⟩
  rw [(mvpoly_poly_coeff_eq_lem_106 R' ρ).2.1]
  exact hj.map ρ

private theorem abs_exists_lem_118 (cells : ConvexMeasureNs20) {L : Type} [Field L] (hg : 0 < g) (hs : IsUnit (small g : L))
    {C : CoreArithmeticNs2430 L g} (hC : C.CoreArithmeticModelNs) : {D : CoreArithmeticNs2430 L g | ∃ S b, C.CoreArithmeticNs3540 S b D}.Finite := by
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

private theorem polynomial_rings_exists_lem_666 (cells : ConvexMeasureNs20) {S₀ : Finset ℕ} {Q : Cone.System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hg : 0 < g) (hD : ArtinGaloisNs138 g S₀ Q co cell) {L : Type} [Field L] [CharZero L]
    {C : CoreArithmeticNs2430 L g} (hC : C.IsForm S₀) (mvpoly_poly_submodule_exists_lem_6 : Q.CombinatoricsGraphNs2 (C.combinatorics_graph_eq_of_finrank_lem co)) {L' : Type} [Field L'] (ρ : L →+* L')
    {S : Finset ℕ} {b : Fin (2 * g) → L'} {D : CoreArithmeticNs2430 L' g} (h : (C.map ρ).CoreArithmeticNs3540 S b D) :
    ∃ D' : CoreArithmeticNs2430 L g, (∃ S' b', C.CoreArithmeticNs3540 S' b' D') ∧ D = D'.map ρ := by
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  obtain ⟨-, -, -, -, -, h_witt_eq_hyp_4, -⟩ := cells.core_arithmetic_eq_lem_24118.val_fld_5560 L g C hC.1
  have h_le_hyp_9684 : (C.map ρ).IsForm S₀ :=
    ⟨(h_witt_eq_hyp_4 L' ρ).1, fun j w hw => by show ρ (C.c j w) = 0; rw [hC.2.1 j w hw, map_zero],
      (h_witt_eq_hyp_4 L' ρ).2.2.1 hC.2.2.1, hC.2.2.2⟩
  have h_step_hyp_43102 : D.CoreArithmeticModelNs := h.1.2.1
  have h_eq_hyp_986 : D.card_le_of_prime_lem_16 = S := h.1.2.2.1
  obtain ⟨S', hS'⟩ : S ∈ Set.range cell := by
    rw [hD.cells.2.2]
    exact ⟨h_eq_hyp_986 ▸ h_step_hyp_43102.card, fun i hi => h_step_hyp_43102.range i (h_eq_hyp_986 ▸ hi)⟩
  have hz : (S', D.combinatorics_graph_eq_of_finrank_lem co) ∈ Q.forms ((C.map ρ).combinatorics_graph_eq_of_finrank_lem co) :=
    (hD.forms L' (C.map ρ) h_le_hyp_9684 (S', D.combinatorics_graph_eq_of_finrank_lem co)).2 ⟨b, D, by rw [hS']; exact h, rfl⟩
  rw [polynomial_rings_eq_lem_2776] at hz
  obtain ⟨z', hz', h_eq_hyp_7932⟩ := mvpoly_poly_submodule_exists_lem_6 L' ρ _ hz
  obtain ⟨b', D', h_exists_hyp_20, matrix_linear_eq_lem_10524⟩ := (hD.forms L C hC z').1 hz'
  refine ⟨D', ⟨_, b', h_exists_hyp_20⟩, ?_⟩
  obtain ⟨-, -, -, -, -, h_step_hyp_16166, -⟩ := cells.core_arithmetic_eq_lem_24118.val_fld_5560 L g D' h_exists_hyp_20.1.2.1
  have h1 : S' = z'.1 := congrArg Prod.fst h_eq_hyp_7932
  have h2 : D.combinatorics_graph_eq_of_finrank_lem co = ρ ∘ z'.2 := congrArg Prod.snd h_eq_hyp_7932
  refine PolynomialRingsNs94.polynomial_rings_eq_lem_5336 cells.core_arithmetic_eq_lem_24118.val_fld_5560 cells.core_arithmetic_eq_lem_24118.relation hg h_step_hyp_43102 (h_step_hyp_16166 L' ρ).1 h.2.1 ((h_step_hyp_16166 L' ρ).2.2.1 h_exists_hyp_20.2.1) ?_ ?_
  · rw [h_eq_hyp_986, ← hS', h1]
    exact h_exists_hyp_20.1.2.2.1.symm
  · refine polynomial_rings_mem_lem_100 hD.box.1 fun i => ?_
    have := congrFun h2 i
    rw [← matrix_linear_eq_lem_10524] at this
    exact this

theorem polynomial_rings_eq_lem_3972 : IsPolynomialRingsEqPred548 := by
  intro cells g S₀ Q co cell hg hD L _ _
  have hs : IsUnit (small g : L) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hbl := cells.core_arithmetic_eq_lem_24118.val_fld_5560
  refine ⟨fun C hC => ⟨?_, ?_, ?_⟩, fun C C' hC hC' hN hN' h_step_hyp_30238 matrix_linear_eq_lem_10524 => ?_,
    fun O D S h_eq_hyp_2826 h_step_hyp_43102 hDN h_step_hyp_30238 matrix_linear_eq_lem_10524 => ?_⟩
  · have hx := (hD.point L (C.combinatorics_graph_eq_of_finrank_lem co)).2 ⟨C, hC, rfl⟩
    have hdisc := hD.discr L C Q.base hs hC.1 hC.2.2.1 (hC.2.2.2.trans hD.cells.1.symm)
    rw [polynomial_rings_iff_lem_154 hdisc]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · intro T h_sum_hyp_338 h_step_hyp_36760
    have core_arithmetic_eq_lem_7230 := (cells.core_arithmetic_eq_lem_24118.generate L T g C hg h_sum_hyp_338 hC.1).2 hC.2.2.1
      (polynomial_rings_mem_lem_100 hD.box.1 h_step_hyp_36760)
    obtain ⟨C₀, core_arithmetic_eq_lem_15176, mvpoly_poly_coeff_eq_lem_106, hN, hE⟩ :=
      (hbl L g C hC.1).2.2.2.2.2.2 T T.subtype Subtype.val_injective fun j w => ⟨⟨_, core_arithmetic_eq_lem_7230 j w⟩, rfl⟩
    refine ⟨C₀, ⟨core_arithmetic_eq_lem_15176, hE hC.2.1, hN hC.2.2.1, ?_⟩, mvpoly_poly_coeff_eq_lem_106⟩
    rw [← hC.2.2.2, ← mvpoly_poly_coeff_eq_lem_106]
    rfl
  · intro mvpoly_poly_submodule_exists_lem_6
    have hfin := abs_exists_lem_118 cells hg hs hC.1
    refine ⟨hfin.toFinset.card, fun a => ((hfin.toFinset.equivFin).symm a).1, fun a => ?_, ?_⟩
    · obtain ⟨S, b, h_exists_hyp_20⟩ := hfin.mem_toFinset.1 ((hfin.toFinset.equivFin).symm a).2
      exact ⟨b, h_exists_hyp_20.1.2.2.1 ▸ h_exists_hyp_20⟩
    · intro L' _ ρ S b D h
      obtain ⟨D', hD', rfl⟩ := polynomial_rings_exists_lem_666 cells hg hD hC mvpoly_poly_submodule_exists_lem_6 ρ h
      refine ⟨hfin.toFinset.equivFin ⟨D', hfin.mem_toFinset.2 hD'⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
  · exact PolynomialRingsNs94.polynomial_rings_eq_lem_5336 cells.core_arithmetic_eq_lem_24118.val_fld_5560 cells.core_arithmetic_eq_lem_24118.relation hg hC hC' hN hN' h_step_hyp_30238 (polynomial_rings_mem_lem_100 hD.box.1 fun i => congrFun matrix_linear_eq_lem_10524 i)
  · have core_arithmetic_eq_lem_7230 := (cells.core_arithmetic_eq_lem_24118.generate L O.toSubring g D hg h_eq_hyp_2826 h_step_hyp_43102).2 hDN (polynomial_rings_mem_lem_100 hD.box.1 matrix_linear_eq_lem_10524)
    obtain ⟨D₀, core_arithmetic_eq_lem_15176, mvpoly_poly_coeff_eq_lem_106, hN, -⟩ :=
      (hbl L g D h_step_hyp_43102).2.2.2.2.2.2 O O.subtype Subtype.val_injective fun j w => ⟨⟨_, core_arithmetic_eq_lem_7230 j w⟩, rfl⟩
    refine ⟨D₀, core_arithmetic_eq_lem_15176, mvpoly_poly_coeff_eq_lem_106, ?_⟩
    have h_step_hyp_54490 : D₀.card_le_of_prime_lem_16 = cell S := by rw [← h_step_hyp_30238, ← mvpoly_poly_coeff_eq_lem_106]; rfl
    rw [polynomial_rings_iff_lem_394 (hD.discr O D₀ S h_eq_hyp_2826 core_arithmetic_eq_lem_15176 (hN hDN) h_step_hyp_54490)]
    refine exists_congr fun l => ?_
    rw [← mvpoly_poly_coeff_eq_lem_106, polynomial_rings_eq_lem_2776, schemes_curves_eq_of_mvpoly_poly_lem, ValuationSubring.valuation_eq_one_iff]
    rfl

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
