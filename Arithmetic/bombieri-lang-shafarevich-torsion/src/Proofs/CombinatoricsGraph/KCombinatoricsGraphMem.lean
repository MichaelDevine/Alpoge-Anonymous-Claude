import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.CoreArithmetic.KCoreArithmeticEqPart2
import Proofs.CoreArithmetic.JCoreArithmeticNe
import Proofs.CoreArithmetic.KCoreArithmeticEqPart3
import Proofs.CoreArithmetic.KSchemesCurvesEq
import Proofs.CoreArithmetic.KCoreArithmeticExistsPart2
import Proofs.CoreArithmetic.CoreArithmeticNs870
import Proofs.CoreArithmetic.KCoreArithmeticExists
import Proofs.PolynomialRings.KPolynomialRingsEqPart5

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K

section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r N : ℕ} {E : ℚ → k} {θ : PolynomialRingsStruct384 n → k}
  {U : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n}

theorem combinatorics_graph_mem_lem_78 {a : PolynomialRingsStruct384 n} {m : ℕ} (d : m ∣ N) (h : m • a ∈ MatrixLinearNs2444 n) : N • a ∈ MatrixLinearNs2444 n := by
  obtain ⟨t, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem combinatorics_graph_eq_lem_4228 (h : PolynomialRingsNs1700 r E θ) (τ : RingAut k) (A : SchemesCurvesNs286.IsCoreArithmeticPropPred12 E θ τ N U)
    (u : ∀ l ∈ MatrixLinearNs2444 n, ∃ l' ∈ MatrixLinearNs2444 n, U l = l + 32 • l') (d : 4 ∣ N) {a : PolynomialRingsStruct384 n} (ha : N • a ∈ MatrixLinearNs2444 n)
    (b : MatrixLinearNs1568 n 4) : τ (polynomialRingsDef_1212 4 E θ a b) = polynomialRingsDef_1212 4 E θ (U a) b := by
  have m := PolynomialRingsNs458.polynomial_rings_ne_zero_lem_242 four_ne_zero b
  have m₁ : N • (4 • a) ∈ MatrixLinearNs2444 n := by
    rw [smul_comm]
    exact nsmul_mem ha 4
  have m₂ := combinatorics_graph_mem_lem_78 d m
  obtain ⟨l, hl, e⟩ := u _ m
  have e' : U (polynomialRingsDef_1072 b) = polynomialRingsDef_1072 b + 8 • l := nsmul_right_injective four_ne_zero (by
    simp only [← map_nsmul, e, smul_add, smul_smul, Nat.reduceMul])
  obtain ⟨s, t, hs, ht⟩ := CoreArithmeticNs2794.core_arithmetic_eq_lem_23332 m hl
  rw [polynomialRingsDef_1212, polynomialRingsDef_1212, map_mul, (A.2 _ m₂).2 _ m₁, (A.2 _ (by rw [smul_add]; exact add_mem m₁ m₂)).1, map_add,
    e', ← add_assoc, map_nsmul, h.convex_measure_exists_lem_240 _ _ (nsmul_mem hl 8), ← mul_assoc, ← h.add,
    ← mul_one (E (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (4 • U a))), ← PolynomialRingsNs458.polynomial_rings_eq_lem_2226 h (32 * t + s), ← h.add]
  congr 2
  generalize U a = x, polynomialRingsDef_1072 b = y at hs ⊢
  push_cast
  rw [← hs, ← ht]
  simp only [IsMatrixSumEqPred2, ← Nat.cast_smul_eq_nsmul ℚ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm l.1 x.2, dotProduct_comm l.2 x.1]
  push_cast
  ring

theorem combinatorics_graph_eq_lem_3794 (h : PolynomialRingsNs1700 r E θ) (z : N ≠ 0) {a : PolynomialRingsStruct384 n} (ha : N • a ∈ MatrixLinearNs2444 n) :
    ∃ b : MatrixLinearNs1568 n N, θ a ^ (2 * N) = θ (polynomialRingsDef_1072 b) ^ (2 * N) := by
  obtain ⟨b, hb⟩ := PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_412 z ha
  obtain ⟨s, t, hs, ht⟩ := CoreArithmeticNs2794.core_arithmetic_eq_lem_23332 (PolynomialRingsNs458.polynomial_rings_ne_zero_lem_242 z b) hb
  refine ⟨b, ?_⟩
  have := PolynomialRingsNs458.abs_sum_prod_mem_lem_24 h (Finset.range (2 * N)) fun _ => (a - polynomialRingsDef_1072 b).1 ⬝ᵥ (a - polynomialRingsDef_1072 b).2 + IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (a - polynomialRingsDef_1072 b)
  rw [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  conv_lhs => rw [← add_sub_cancel (polynomialRingsDef_1072 b) a, h.convex_measure_exists_lem_240 _ _ hb]
  rw [mul_pow, this]
  refine (congrArg (· * _) ((congrArg E ?_).trans (PolynomialRingsNs458.polynomial_rings_eq_lem_2226 h (N * t + s)))).trans (one_mul _)
  push_cast
  rw [← hs, ← ht, PolynomialRingsNs458.polynomial_rings_eq_lem_4414 (N • polynomialRingsDef_1072 b), map_nsmul, LinearMap.smul_apply, ← PolynomialRingsNs458.polynomial_rings_eq_lem_4414, nsmul_eq_mul]
  ring

end

section
variable {g : ℕ} {e : AlgebraicNumbers →+* ℂ} {E : ℚ → AlgebraicNumbers} {L : AlgClosureLoc10} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : PolynomialRingsStruct384 (Fin g) → AlgebraicNumbers}

theorem combinatorics_graph_eq_lem_4538 (h : MatrixLinearNs1644 e Ω c E θ) (a : PolynomialRingsStruct384 (Fin g)) (b : MatrixLinearNs1568 (Fin g) 4) :
    CoreArithmeticNs1168.K.suppCoeffDef 4 Ω (linear_recurrence_eq_of_computable_lem a) b = c * e (polynomialRingsDef_1212 4 E θ a b) := by
  rw [← SchemesCurvesNs286.T.SchemesCurvesNs448.witt_subspace_eq_lem_2528, polynomialRingsDef_1212, polynomialRingsDef_1212, map_mul, h.ex, h.mvpolyPolyDef_720, mul_left_comm]

theorem combinatorics_graph_eq_lem_230 (h : MatrixLinearNs1644 e Ω c E θ) {a a' : PolynomialRingsStruct384 (Fin g)} {x : AlgebraicNumbers}
    (p : polynomialRingsDef_1212 4 E θ a = x • polynomialRingsDef_1212 4 E θ a') : (a : PolynomialRingsStruct384 (Fin g) ⧸ MatrixLinearNs2444 (Fin g)) = a' := by
  obtain ⟨l, hl⟩ := SchemesCurvesNs286.T.SchemesCurvesNs448.inj h.sg (a := linear_recurrence_eq_of_computable_lem a) (a' := linear_recurrence_eq_of_computable_lem a') (c := e x) (funext fun b => by
    rw [Pi.smul_apply, combinatorics_graph_eq_lem_4538 h, combinatorics_graph_eq_lem_4538 h, p, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
      mul_left_comm])
  refine QuotientAddGroup.eq_iff_sub_mem.2 (CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨l, ?_⟩)
  rw [← sub_eq_iff_eq_add'.2 hl]
  ext <;> simp [linear_recurrence_eq_of_computable_lem]

theorem combinatorics_graph_prop_lem_760 (h : MatrixLinearNs1644 e Ω c E θ) (k : ∀ (τ : CoreArithmeticNs92 L) (N : ℕ), N ≠ 0 → ∃ U, SchemesCurvesNs286.IsCoreArithmeticPropPred12 E θ τ.1 N U ∧
    ∀ l ∈ MatrixLinearNs2444 (Fin g), ∃ l' ∈ MatrixLinearNs2444 (Fin g), U l = l + 32 • l') :
    ∃ Φ : ConvexMeasureNs1594 L (Fin g), J.PolynomialRingsNs2010 E θ Φ ∧ MatrixLinearNs44 E θ Φ := by
  have core_arithmetic_eq_lem_13686 := core_arithmetic_prop_of_matrix_lem_116 h
  let P : CoreArithmeticNs92 L → PolynomialRingsStruct384 (Fin g) → PolynomialRingsStruct384 (Fin g) → Prop := fun τ a a' =>
    ∃ c : AlgebraicNumbers, c ≠ 0 ∧ (fun b => τ.1 (polynomialRingsDef_1212 4 E θ a b)) = c • polynomialRingsDef_1212 4 E θ a'
  have one : ∀ τ a a' a'', P τ a a' → (P τ a a'' ↔ (a' : PolynomialRingsStruct384 (Fin g) ⧸ MatrixLinearNs2444 (Fin g)) = a'') := by
    rintro τ a a' a'' ⟨x, x0, p⟩
    refine ⟨fun ⟨y, _, q⟩ => combinatorics_graph_eq_lem_230 h (x := x⁻¹ * y) (by
      rw [mul_smul, ← q, p, inv_smul_smul₀ x0]), fun q => ?_⟩
    obtain ⟨y, sumDef_200, q'⟩ := CoreArithmeticInjNs2.convex_measure_exists_lem_240 core_arithmetic_eq_lem_13686 core_arithmetic_eq_lem_13686 (a := a') (a' := a') (b := a') (b' := a'')
      ⟨1, one_ne_zero, (one_smul _ _).symm⟩ (by simp) (QuotientAddGroup.eq_iff_sub_mem.1 q.symm)
    exact ⟨x * y, mul_ne_zero x0 sumDef_200, by rw [p, q', mul_smul]⟩
  have core_arithmetic_eq_of_matrix_lem_476 : ∀ (τ : CoreArithmeticNs92 L) (N : ℕ), N ≠ 0 → ∃ U, SchemesCurvesNs286.IsCoreArithmeticPropPred12 E θ τ.1 N U ∧
      ∀ a, N • a ∈ MatrixLinearNs2444 _ → P τ a (U a) := fun τ N z => by
    obtain ⟨U, A, u⟩ := k τ (4 * N) (by omega)
    have up : ∀ {a : PolynomialRingsStruct384 (Fin g)}, N • a ∈ MatrixLinearNs2444 _ → (4 * N) • a ∈ MatrixLinearNs2444 _ := combinatorics_graph_mem_lem_78 (dvd_mul_left N 4)
    exact ⟨U, ⟨A.1, fun a ha => ⟨(A.2 a (up ha)).1, fun b hb => (A.2 a (up ha)).2 b (up hb)⟩⟩,
      fun a ha => ⟨1, one_ne_zero, funext fun b => by
        rw [one_smul]
        exact combinatorics_graph_eq_lem_4228 core_arithmetic_eq_lem_13686.matrixDef_210 τ.1 A u (dvd_mul_right 4 N) (up ha) b⟩⟩
  choose f hf using fun (τ : CoreArithmeticNs92 L) (a : PolynomialRingsStruct384 (Fin g)) => show ∃ a', P τ a a' by
    obtain ⟨m, m0, hm⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    obtain ⟨U, -, u⟩ := core_arithmetic_eq_of_matrix_lem_476 τ m m0
    exact ⟨_, u a hm⟩
  have ex : ∀ τ : CoreArithmeticNs92 L, ∃ ψ : AddMonoid.End (PolynomialRingsStruct384 (Fin g) ⧸ MatrixLinearNs2444 (Fin g)), ∀ a : PolynomialRingsStruct384 (Fin g),
      ψ a = f τ a := fun τ => by
    refine ⟨QuotientAddGroup.lift (MatrixLinearNs2444 _) (AddMonoidHom.mk' (fun a => (f τ a : PolynomialRingsStruct384 (Fin g) ⧸ MatrixLinearNs2444 (Fin g)))
      fun a b => ?_) fun l hl => ?_, fun a => rfl⟩
    · obtain ⟨m, m0, hm⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
      obtain ⟨m', m1, hm'⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 b
      obtain ⟨U, -, u⟩ := core_arithmetic_eq_of_matrix_lem_476 τ (m * m') (mul_ne_zero m0 m1)
      have ha := combinatorics_graph_mem_lem_78 (dvd_mul_right m m') hm
      have hb := combinatorics_graph_mem_lem_78 (dvd_mul_left m' m) hm'
      rw [(one _ _ _ _ (hf τ a)).1 (u a ha), (one _ _ _ _ (hf τ b)).1 (u b hb),
        (one _ _ _ _ (hf τ _)).1 (u (a + b) (by rw [smul_add]; exact add_mem ha hb)), map_add]
      rfl
    · obtain ⟨U, A, u⟩ := core_arithmetic_eq_of_matrix_lem_476 τ 1 one_ne_zero
      exact ((one _ _ _ _ (hf τ l)).1 (u l (by rwa [one_smul]))).trans
        ((QuotientAddGroup.eq_zero_iff _).2 (A.1 l hl))
  choose ψ hψ using ex
  have key : ∀ τ (a b : PolynomialRingsStruct384 (Fin g)), ψ τ a = b ↔ P τ a b := fun τ a b => by
    rw [hψ, one _ _ _ _ (hf τ a)]
  let Φ : ConvexMeasureNs1594 L (Fin g) :=
    { toFun := ψ
      map_one' := AddMonoidHom.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact (key 1 a a).2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      map_mul' := fun g g' => AddMonoidHom.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ψ g' a)
        obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (ψ g b)
        obtain ⟨μ, core_arithmetic_ne_zero_lem_264, p⟩ := (key g' a b).1 hb.symm
        obtain ⟨ν, h_lt_hyp_206, q⟩ := (key g b d).1 hd.symm
        refine ((key (g * g') a d).2 ⟨g.1 μ * ν, mul_ne_zero ((map_ne_zero g.1).2 core_arithmetic_ne_zero_lem_264) h_lt_hyp_206,
          funext fun i => ?_⟩).trans (hd.trans (congrArg (ψ g) hb))
        change g.1 (g'.1 _) = _
        have p' := congrFun p i
        have q' := congrFun q i
        simp only [Pi.smul_apply, smul_eq_mul] at p' q' ⊢
        rw [p', map_mul, q', mul_assoc] }
  refine ⟨Φ, ⟨fun τ N z => (core_arithmetic_eq_of_matrix_lem_476 τ N z).imp fun U u => ⟨u.1, fun a ha => (key τ _ _).2 (u.2 a ha)⟩,
    fun N z => ?_⟩, fun τ a a' p => (key τ a a').1 p⟩
  classical
  refine ⟨Finset.univ.image fun p : MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) 4 => polynomialRingsDef_1212 4 E θ (polynomialRingsDef_1072 p.1) p.2,
    fun τ t y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨b, hb⟩ := PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_412 z (c := a) ((QuotientAddGroup.eq_zero_iff _).1 hy)
  rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
  exact (key τ _ _).2 ⟨1, one_ne_zero, funext fun i => by
    rw [one_smul]
    exact t _ (Finset.mem_image.2 ⟨(b, i), Finset.mem_univ _, rfl⟩)⟩

end

theorem matrix_computable_exists_lem_2 : ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (e : AlgebraicNumbers →+* ℂ) (E : ℚ → AlgebraicNumbers) (L : AlgClosureLoc10) [NumberField L] (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ)
    (y : MatrixLinearNs1568 (Fin g) (R g) → AlgebraicNumbers), (∀ t, e (E t) = ex t) → E (1 / R g ^ 2) ∈ L → (∀ b, y b ∈ L) →
    MatrixLinearNs1282 Ω → (∀ b, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)) = c * e (y b)) → ∃ (θ : PolynomialRingsStruct384 (Fin g) → AlgebraicNumbers) (Φ : ConvexMeasureNs1594 L (Fin g)),
      MatrixLinearOneNs2 E θ Φ ∧ MatrixLinearNs1644 e Ω c E θ ∧ MatrixLinearNs44 E θ Φ ∧ ∀ b, θ (polynomialRingsDef_1072 b) = y b := by
  obtain ⟨R, matrixDef_284, hR⟩ := schemes_curves_eq_lem_2
  refine ⟨R, matrixDef_284, fun g => ⟨(hR g).1, (hR g).2.1, fun e E L _ Ω c y hE l₁ l₂ s hy => ?_⟩⟩
  obtain ⟨z, d, k⟩ := hR g
  have c0 : c ≠ 0 := fun c0 => s.abelian_heights_ne_zero_lem_360 (m := R g) (even_iff_two_dvd.2 ((by decide : 2 ∣ 8).trans d)) z
    (linear_recurrence_eq_of_computable_lem 0) (funext fun b => by
      rw [← SchemesCurvesNs286.T.SchemesCurvesNs448.witt_subspace_eq_lem_2528, polynomialRingsDef_1212, smul_zero, zero_add, hy, c0, zero_mul, mul_zero, Pi.zero_apply])
  have hy' : ∀ b, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)) / c = e (y b) := fun b => by rw [hy, mul_div_cancel_left₀ _ c0]
  have h₁ : e (E (1 / R g ^ 2)) = ex (1 / R g ^ 2) := by rw [hE]; simp
  have tt := polynomial_rings_eq_lem_4538 s one_ne_zero
  choose θ hθ using fun a : PolynomialRingsStruct384 (Fin g) => show ∃ w, e w = CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a) / c by
    obtain ⟨m, m0, hm⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    obtain ⟨w, hw⟩ : (CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a) / c) ^ (2 * m) ∈ e.range := by
      refine polynomial_rings_mem_of_abs_lem ((Set.finite_range
        fun b : MatrixLinearNs1568 (Fin g) m => (CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)) / c) ^ (2 * m)).subset ?_)
      rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨U, A, -⟩ := k Ω c σ s c0 (by rw [← h₁, hσ]) (fun b => by rw [hy', hσ]) m m0
      obtain ⟨b, hb⟩ := combinatorics_graph_eq_lem_3794 tt m0 (a := U a) (by rw [← map_nsmul]; exact A.1 _ hm)
      refine ⟨b, ?_⟩
      rw [map_pow, (A.2 a hm).1]
      simp only [div_pow, hb]
    refine core_arithmetic_exists_lem_1240 e (IsAlgebraic.of_pow (n := 2 * m) (by omega) ?_)
    rw [← hw]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic w).algHom e.toRatAlgHom
  have finrankDef_12 : MatrixLinearNs1644 e Ω c E θ := ⟨s, hE, fun a => by rw [hθ, mul_div_cancel₀ _ c0]⟩
  have mvpolyPolyMvpolyDef_202 : ∀ b, θ (polynomialRingsDef_1072 b) = y b := fun b => e.injective (by rw [hθ, hy'])
  have : Countable AlgebraicNumbers := Set.countable_univ_iff.1 ((Algebraic.countable ℚ AlgebraicNumbers).mono fun x _ =>
    (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)
  obtain ⟨Φ, lc, co⟩ := combinatorics_graph_prop_lem_760 (L := L) finrankDef_12 fun τ N MatrixLinearNs996 => by
    obtain ⟨σ, hσ⟩ := CoreArithmeticNs1168.K.polynomial_rings_eq_lem_1838 e (e.comp τ.1.toRingHom)
    replace hσ : ∀ x, σ (e x) = e (τ.1 x) := hσ
    obtain ⟨U, A, u⟩ := k Ω c σ s c0 (by rw [← h₁, hσ, τ.2 _ l₁])
      (fun b => by rw [hy', hσ, τ.2 _ (l₂ b)]) N MatrixLinearNs996
    exact ⟨U, ⟨A.1, fun a ha => ⟨e.injective (by rw [← hσ, hθ, hθ]; exact (A.2 a ha).1),
      fun b hb => e.injective (by rw [← hσ, hE, hE]; exact (A.2 a ha).2 b hb)⟩⟩, u⟩
  choose m hm using fun b => show ∃ m, ∀ (p : ℕ) [Fact p.Prime] (ε : AlgebraicNumbers →+* PadicAlgCl p), m < p →
      y b ≠ 0 → ‖ε (y b)‖ = 1 by
    by_cases sumDef_200 : y b = 0
    · exact ⟨0, fun _ _ _ _ n => absurd sumDef_200 n⟩
    obtain ⟨m, hm⟩ := CoreArithmeticNs2384.prime_exists_lem_14 (M := L) (z := ⟨y b, l₂ b⟩) fun q => sumDef_200 (congrArg Subtype.val q)
    exact ⟨m, fun p _ ε l _ => hm p l (ε.comp (algebraMap L AlgebraicNumbers))⟩
  refine ⟨θ, Φ, J.core_arithmetic_prop_lem_1202 finrankDef_12 c0 lc ⟨2 + ∑ b, m b, ?_⟩, finrankDef_12, co, mvpolyPolyMvpolyDef_202⟩
  rintro τ ⟨p, _, ε, l, f⟩ j x hx
  have u : ∀ b, y b ≠ 0 → ‖ε (y b)‖ = 1 := fun b => hm b p ε (by
    have := Finset.single_le_sum (fun b _ => Nat.zero_le (m b)) (Finset.mem_univ b)
    omega)
  refine core_arithmetic_eq_lem_11162 (core_arithmetic_prop_of_matrix_lem_116 finrankDef_12) co (by omega) d z (fun b => ?_) f j x hx
  obtain ⟨b', q, n⟩ := (CoreArithmeticNs418.mvpoly_poly_exists_lem_76 h₁ d z ⟨c, Ω, c0, s, hy⟩ 0).1 b
  refine ⟨b', q, ?_⟩
  simp only [mvpolyPolyMvpolyDef_202]
  refine ⟨n, fun b'' => ?_⟩
  rw [u _ n]
  by_cases sumDef_200 : y b'' = 0
  · simp [sumDef_200]
  · exact (u _ sumDef_200).le

end CoreArithmeticNs1650.K

end
