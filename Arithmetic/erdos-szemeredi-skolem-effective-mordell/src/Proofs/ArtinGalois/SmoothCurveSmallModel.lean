import Proofs.CoreArithmetic.CoreArithmeticNs3518CoreArithmeticLe
import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

namespace Arithmetic2.SmoothCurve
open MilnorWood CurveReduction ArtinGaloisNs1868.V Module NumberField IsDedekindDomain IntermediateField Filter

def SmallModel (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F)
  (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ C.genus → C.IsPolyPrimeSpectrumIdealMemPred S →
    HasPlaneModel F C.field (8 * C.genus - 8) (A (C.genus + finrank ℚ F) * conductorSize F S)

theorem artin_galois_eq_lem_1406 {k L : Type} [Field k] [Field L] [Algebra k L] {g : ℕ} (h : IsFinrankEventuallyPred k L g) : CoreArithmeticNs2252 k L :=
  ⟨h.1.imp fun φ hφ => ⟨(h.2 φ hφ).1, (h.2 φ hφ).2.1⟩⟩

theorem artin_galois_eq_lem_10456 (submodule_eq_lem_354 : IsFinrankSubmoduleValIffPred) {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {g : ℕ}
    (h : IsFinrankEventuallyPred k L g) : ArtinGaloisNs1868.V.genus k L = g := by
  have := artin_galois_eq_lem_1406 h
  obtain ⟨φ, hφ⟩ := h.1
  obtain ⟨tr, fin, ev⟩ := h.2 φ hφ
  obtain ⟨N, hN⟩ := matrix_linear_eq_lem_5728 (k := k) (F := L)
  obtain ⟨m, hm, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := (ev.and (eventually_ge_atTop N.toNat)).exists
  have ne : φ ≠ 0 := fun e => tr (e ▸ isAlgebraic_zero)
  have deg : (m • (val_iff_lem_160 k φ)⁻).degree = (m * finrank k⟮φ⟯ L : ℕ) := by simp [finrank_deg_eq_lem_2 tr]
  have key (P : CoreArithmeticNs226 k L) (f : L) : P.1.valuationSubring.valuation f ≤ max 1 (P.1.valuationSubring.valuation φ) ^ m ↔
      P.1 f ≤ WithZero.exp ((m • (val_iff_lem_160 k φ)⁻) P) := by
    have e := Valuation.isEquiv_valuation_valuationSubring P.1
    have d : (val_iff_lem_160 k φ)⁻ P = max (-P.nat_deg_exists_lem φ) 0 := by simp [negPart_def, supp_eq_lem_4]
    rw [Finsupp.smul_apply, d]
    rcases le_total 0 (P.nat_deg_exists_lem φ) with o | o
    · rw [max_eq_left (e.le_one_iff_le_one.1 ((P.val_eq_zero_lem_16 φ).1 o)), max_eq_right (neg_nonpos.2 o), one_pow,
        ← e.le_one_iff_le_one, smul_zero, WithZero.exp_zero]
    · have : 1 ≤ P.1 φ := by rw [P.sum_eq_zero_lem_206 ne, ← WithZero.exp_zero, WithZero.exp_le_exp]; exact neg_nonneg.2 o
      rw [max_eq_right (e.one_le_iff_one_le.1 this), max_eq_left (neg_nonneg.2 o), ← map_pow, ← e, map_pow, P.sum_eq_zero_lem_206 ne,
        WithZero.exp_nsmul]
  have eq : IsSubmoduleCoeffWittLtPred k φ m = matrixDef_200 (m • (val_iff_lem_160 k φ)⁻) := by
    ext f
    rw [(submodule_eq_lem_354 k L ⟨φ, tr, fin⟩ φ tr).2.2.2.1, artin_galois_iff_lem_392]
    refine ⟨fun a P => (key P f).1 (a _ fun c => (P.val_eq_zero_lem_16 _).1 (P.artin_galois_ne_zero_lem_566 c).ge), fun a W hW => ?_⟩
    by_cases top : W = ⊤
    · exact ((W.valuation_le_one_iff f).2 (top ▸ trivial)).trans (one_le_pow₀ (le_max_left _ _))
    obtain ⟨P, hP⟩ := coeff_exists_of_nat_deg_lem_2 W top hW
    obtain rfl : W = P.1.valuationSubring := by ext; exact hP _
    exact (key P f).2 (a P)
  have pos : 0 < finrank k⟮φ⟯ L := finrank_pos
  have := hN (m • (val_iff_lem_160 k φ)⁻) (by rw [deg]; have := Nat.le_mul_of_pos_right m pos; omega)
  rw [deg, tensorLiouvilleDef_12, ← eq] at this
  omega

theorem CoreArithmeticNs3310.matrixLinearDef_14 (T : CoreArithmeticNs3310) {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) : ∃ (L : Type) (_ : Field L)
    (_ : Algebra C.field L) (_ : Algebra (AlgebraicClosure F) L) (_ : Algebra F L) (_ : IsScalarTower F C.field L)
    (_ : IsScalarTower F (AlgebraicClosure F) L), Algebra.IsPushout F C.field (AlgebraicClosure F) L ∧
      CoreArithmeticNs2252 (AlgebraicClosure F) L ∧ ArtinGaloisNs1868.V.genus (AlgebraicClosure F) L = C.genus ∧ ∀ l : HeightOneSpectrum (𝓞 F),
        C.IsSchemesCurvesExistsPred4 (l.valuation F).valuationSubring → IsMvpolyPolyPropPred52 C.field (AlgebraicClosure F) L l := by
  obtain ⟨fn, -, gen, -⟩ := T.IsCombinatoricsGraphIffPred16 F C
  obtain ⟨L, _, _, _, _, _, _, top⟩ := T.artinGaloisDef_1588 F C.field (AlgebraicClosure F)
  have up := T.val_fld_2300 F C.field _ L fn inferInstance top _ gen
  refine ⟨L, _, _, _, _, ‹_›, ‹_›, (T.val_fld_90 F C.field _ L fn inferInstance top).1, artin_galois_eq_lem_1406 up,
    artin_galois_eq_lem_10456 T.standard up, fun l good => ?_⟩
  obtain ⟨coreArithmeticDef_352, MatrixLinearNs380, _, _, _, _, W, ρ, τ, x, combinatorics_graph_eq_lem_462, coeff_eq_of_mvpoly_poly_lem_54, const, base, low, ⟨y, hy⟩, tr, deg, span⟩ :=
    T.val_fld_2302 F C.field _ L _ _ top gen ((T.core_arithmetic_eq_lem_24006 F C _ _ (T.abelianHeightsDef_132 F l)).1 good)
  let R : MatrixLinearNs112 (AlgebraicClosure F) L coreArithmeticDef_352 MatrixLinearNs380 := ⟨W, ρ, τ, combinatorics_graph_eq_lem_462, (T.val_iff_lem_342 L MatrixLinearNs380 W ρ ⊤ combinatorics_graph_eq_lem_462).1, coeff_eq_of_mvpoly_poly_lem_54, const⟩
  have res (f : W) : R.combinatoricsGraphDef_30 f = ρ f := MatrixLinearNs112.artin_galois_eq_zero_lem_502 (R := R) f
  refine ⟨coreArithmeticDef_352, MatrixLinearNs380, _, _, _, ‹_›, artin_galois_eq_lem_1406 low, R, fun a => (base a).trans (T.abelianHeightsDef_132 F l a).symm,
    ⟨y, hy ▸ ⟨x.2, (res x).symm ▸ tr, (res x).symm ▸ deg⟩⟩,
    (artin_galois_eq_lem_10456 T.standard up).trans (artin_galois_eq_lem_10456 T.standard low).symm, top_unique (span.ge.trans ?_)⟩
  refine adjoin.mono _ _ _ ?_
  rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
  exact ⟨a, (congrArg R.combinatoricsGraphDef_30 ha).trans (res f)⟩

theorem artin_galois_eq_lem_6916 (T : CoreArithmeticNs3310) {A : ℕ → ℕ} (h : ∀ g d, 2 ≤ g → FinrankStruct112 g d (A (g + d))) : SmallModel A := by
  intro F _ _ C S two good
  obtain ⟨L, _, _, _, _, _, _, push, fn, gen, red⟩ := T.matrixLinearDef_14 C
  exact h _ _ two F rfl _ L push fn gen S fun l hl => red l (good l hl)

theorem artin_galois_eq_lem_9656 (T : CoreArithmeticNs3310) (h : MvpolyPolyPrimeSpectrumStruct12) : PrimeSpectrumStruct40 := by
  intro F _ _ S g two
  obtain ⟨B, hB⟩ := h F g S two
  obtain ⟨n, C, -, hC⟩ := T.classes F B fun G => FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {G.1})
  refine ⟨n, C, fun C' gen good => ?_⟩
  obtain ⟨L, _, _, _, _, _, _, push, fn, matrix_linear_eq_zero_lem_1600, red⟩ := T.matrixLinearDef_14 C'
  obtain ⟨G, mem, -, e⟩ := hB _ L push fn (matrix_linear_eq_zero_lem_1600.trans gen) fun l hl => red l (good l hl)
  exact hC C' ⟨G, mem⟩ e

end Arithmetic2.SmoothCurve
