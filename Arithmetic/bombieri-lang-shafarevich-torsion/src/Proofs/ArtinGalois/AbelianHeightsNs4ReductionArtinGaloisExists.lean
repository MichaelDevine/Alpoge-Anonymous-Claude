import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticExistsPart4
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearNe
import Proofs.MatrixLinear.CoreArithmeticNs2522IdealCardAbs

namespace CoreArithmeticNs2522.AbelianHeightsNs4

namespace ArtinGaloisReductionNs

open CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.K CoreArithmeticNs1650.K.CoreArithmeticNs4008 Matrix Polynomial

theorem artin_galois_exists_lem_566 (e : AlgebraicNumbers →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ z, e z = x := by
  have q₀ : minpoly ℚ x ≠ 0 := minpoly.ne_zero h.isIntegral
  set P := (minpoly ℚ x).map (algebraMap ℚ AlgebraicNumbers)
  have sp : P.Splits := IsAlgClosed.splits P
  have he : e.comp (algebraMap ℚ AlgebraicNumbers) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
  have ne : P.map e ≠ 0 := by
    rw [Polynomial.map_map, he]
    exact Polynomial.map_ne_zero q₀
  have hx : x ∈ (P.map e).roots := by
    rw [mem_roots ne, Polynomial.map_map, he, IsRoot, eval_map, ← aeval_def, minpoly.aeval]
  rw [sp.roots_map_of_ne_zero ne, Multiset.mem_map] at hx
  obtain ⟨z, -, hz⟩ := hx
  exact ⟨z, hz⟩

theorem polynomial_rings_exists_of_mvpoly_poly_lem_20 {g : ℕ} (a : PolynomialRingsStruct384 (Fin g)) : ∃ (M : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)), M ≠ 0 ∧ 2 ∣ M ∧
    linear_recurrence_eq_of_computable_lem a = CoreArithmeticNs2522.core_arithmetic_eq_lem_118 M l := by
  obtain ⟨m, m₀, hm⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
  obtain ⟨z, hz⟩ := PolynomialRingsNs458.polynomial_rings_iff_lem_140.1 hm
  refine ⟨2 * m, 2 • z, by positivity, dvd_mul_right 2 m, ?_⟩
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  have h1 (i) : (m : ℚ) * a.1 i = z.1 i := by simpa [PolynomialRingsNs458.IsPolynomialRingsIffPred36] using congrFun (congrArg Prod.fst hz) i
  have h2 (i) : (m : ℚ) * a.2 i = z.2 i := by simpa [PolynomialRingsNs458.IsPolynomialRingsIffPred36] using congrFun (congrArg Prod.snd hz) i
  ext i
  · have := congrArg (fun q : ℚ => (q : ℝ)) (h1 i)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    simp only [linear_recurrence_eq_of_computable_lem, CoreArithmeticNs2522.core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    push_cast [nsmul_eq_mul]
    rw [← this]
    field_simp
  · have := congrArg (fun q : ℚ => (q : ℝ)) (h2 i)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    simp only [linear_recurrence_eq_of_computable_lem, CoreArithmeticNs2522.core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    push_cast [nsmul_eq_mul]
    rw [← this]
    field_simp

theorem artin_galois_exists_of_matrix_lem_2 {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (e : AlgebraicNumbers →+* ℂ) {κ : ℂ} (inf_place_fld_8 : κ ≠ 0)
    (alg : ∀ b, IsAlgebraic ℚ (matrixMatrixDef_44 8 Ω b / κ)) : ∃ (E : ℚ → AlgebraicNumbers) (θ : PolynomialRingsStruct384 (Fin g) → AlgebraicNumbers), MatrixLinearNs1644 e Ω κ E θ := by
  choose E hE using fun t : ℚ => artin_galois_exists_lem_566 e (PolynomialRingsNs1402.matrix_linear_eq_lem_9814 t)
  have (a : PolynomialRingsStruct384 (Fin g)) : ∃ z, e z = CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a) / κ := by
    refine artin_galois_exists_lem_566 e ?_
    obtain ⟨M, l, M₀, two, hl⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_20 a
    have := matrix_linear_prop_lem_1432 (N := 1) h inf_place_fld_8 alg M₀ two (one_dvd M) l 0
    have e0 : IsConvexMeasureExistsPred2 (0 : MatrixLinearNs1568 (Fin g) 1) = 0 := by ext <;> simp [IsConvexMeasureExistsPred2]
    rw [matrix_linear_eq_lem_9638 h.1, mvpoly_poly_eq_lem_4, e0, add_zero, ← hl] at this
    simpa [sym, CoreArithmeticNs1168.K.ex] using this
  choose θ hθ using this
  exact ⟨E, θ, ⟨h, hE, fun a => by rw [hθ, mul_div_cancel₀ _ inf_place_fld_8]⟩⟩

section Reduction

variable {g : ℕ} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ} {E : ℚ → AlgebraicNumbers} {θ : PolynomialRingsStruct384 (Fin g) → AlgebraicNumbers}
  {p : ℕ} [Fact p.Prime] {ε : AlgebraicNumbers →+* PadicAlgCl p}

theorem ArtinGaloisStruct330 (finrankDef_12 : MatrixLinearNs1644 e Ω c E θ) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_dvd_hyp_208 : 8 ∣ r)
    (u : ArtinGaloisNs636 ε fun b : MatrixLinearNs1568 (Fin g) r => θ (polynomialRingsDef_1072 b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : PolynomialRingsStruct384 (Fin g) → F), CombinatoricsGraphNs470 E' θ' ∧ CombinatoricsGraphNs422 2 θ' ∧
      MatrixLinearGenNs E' ∧ ∀ (γ : RingAut AlgebraicNumbers) (w : AlgebraicNumbers) (a a' : PolynomialRingsStruct384 (Fin g)), IsNormAbsPrimeLePred ε 1 γ →
        (∀ b, γ (polynomialRingsDef_1212 4 E θ a b) = w * polynomialRingsDef_1212 4 E θ a' b) → ∃ c, ∀ b, polynomialRingsDef_1212 4 E' θ' a b = c * polynomialRingsDef_1212 4 E' θ' a' b := by
  have h := core_arithmetic_prop_of_matrix_lem_116 finrankDef_12
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := CoreArithmeticNs2794.norm_iff_lem ε
  obtain ⟨m, ϑ, m0, hθ, core_arithmetic_ne_zero_lem_632⟩ := core_arithmetic_ne_zero_lem_60 hR hρ t h h_dvd_hyp_208 r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (norm_eq_lem_146 h s).le⟩
  have k := core_arithmetic_eq_lem_6714 ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := norm_exists_lem_34 (F := F) t
  have s := k.coreArithmeticDef_62 t' h_dvd_hyp_208 r₀ core_arithmetic_ne_zero_lem_632
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : CombinatoricsGraphNs470 (fun s => ε (E s)) fun a => ε (ϑ a) := core_arithmetic_eq_lem_6714 (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : MatrixLinearNs1568 (Fin g) 4, ε (ϑ (a + polynomialRingsDef_1072 b)) ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (finrankDef_12.sg.abelian_heights_ne_zero_lem_360 (m := 4) (by decide) four_ne_zero (linear_recurrence_eq_of_computable_lem ((4 : ℚ)⁻¹ • a)))
    rw [CoreArithmeticNs896.core_arithmetic_eq_lem_1276 finrankDef_12, polynomialRingsDef_1212, show 4 • (4 : ℚ)⁻¹ • a = a by module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := core_arithmetic_prop_lem_1272 k t' s fun a => by
    obtain ⟨b, o⟩ := norm_eq_lem_352 k' two (norm_eq_lem_146 h) (fun a => (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun n hn => ?_, fun γ y a a' f hy => ?_⟩
  · have n0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    have : NeZero (n : F) := ⟨hn⟩
    have p1 : IsPrimitiveRoot (w (2 / n)) n := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp n n0 using 1
      change e (E _) = _
      rw [finrankDef_12.ex, CoreArithmeticNs1168.K.ex]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic n ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero n0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : PolynomialRingsStruct384 (Fin g) → MatrixLinearNs1568 (Fin g) 4 → R,
      (∀ a b, polynomialRingsDef_1212 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b, polynomialRingsDef_1212 4 E θ a b = m * x a b :=
    ⟨fun a b => w (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (4 • a)) * ϑ (4 • a + polynomialRingsDef_1072 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [polynomialRingsDef_1212, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  let τ : CoreArithmeticNs92 (⊥ : AlgClosureLoc10) := ⟨γ, fun z hz => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hz
    exact RingHom.congr_fun (RingHom.ext_rat ((γ : AlgebraicNumbers →+* AlgebraicNumbers).comp (algebraMap ℚ AlgebraicNumbers)) (algebraMap ℚ AlgebraicNumbers)) q⟩
  simp only [v]
  refine (core_arithmetic_exists_lem_558 hR hρ one_ne_zero (τ := τ) f (κ := y * m / γ m) (fun b => ?_)
    (by simpa only [v] using core_arithmetic_exists_lem_62 k s' a) (by simpa only [v] using core_arithmetic_exists_lem_62 k s' a')).imp
    fun _ o b => (pow_one _).symm.trans (o.2 b)
  have := hy b
  rw [v', v', map_mul] at this
  change γ _ = _
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero γ).2 m0), mul_comm, this, mul_assoc]

end Reduction

end ArtinGaloisReductionNs

open CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.K ArtinGaloisReductionNs in
theorem artin_galois_eq_lem_1382 : ArtinGaloisReductionNs := by
  intro g p _ Ω e ι y σ γ a a' n κ h t hy hl hσ f hn hna hκ
  obtain ⟨c, c₀, hc⟩ := hy
  have hcb (b : MatrixLinearNs1568 (Fin g) 8) : matrixMatrixDef_44 8 Ω b = c * e (y b) := congrFun hc b
  have alg (b) : IsAlgebraic ℚ (matrixMatrixDef_44 8 Ω b / c) := by
    rw [hcb, mul_div_cancel_left₀ _ c₀]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y b)).algHom e.toRatAlgHom
  obtain ⟨E, θ, finrankDef_12⟩ := ArtinGaloisReductionNs.artin_galois_exists_of_matrix_lem_2 h e c₀ alg
  have core_arithmetic_eq_lem_13686 := core_arithmetic_prop_of_matrix_lem_116 finrankDef_12
  have core_arithmetic_lt_lem_436 (b : MatrixLinearNs1568 (Fin g) 8) : linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b) = IsConvexMeasureExistsPred2 b := by
    ext i <;> simp [linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsConvexMeasureExistsPred2]
  have h_eq_hyp_3120 (b : MatrixLinearNs1568 (Fin g) 8) : θ (polynomialRingsDef_1072 b) = y b := by
    refine e.injective (mul_left_cancel₀ c₀ ?_)
    rw [← finrankDef_12.mvpolyPolyDef_720, core_arithmetic_lt_lem_436, ← hcb, matrixMatrixDef_44]
  have tac_step_4 : ArtinGaloisNs636 ι fun b : MatrixLinearNs1568 (Fin g) 8 => θ (polynomialRingsDef_1072 b) := fun b => by
    obtain ⟨b₄, o⟩ := Function.ne_iff.1
      (finrankDef_12.sg.abelian_heights_ne_zero_lem_360 (m := 4) (by decide) four_ne_zero (linear_recurrence_eq_of_computable_lem ((4 : ℚ)⁻¹ • polynomialRingsDef_1072 b)))
    rw [CoreArithmeticNs896.core_arithmetic_eq_lem_1276 finrankDef_12, polynomialRingsDef_1212, show 4 • (4 : ℚ)⁻¹ • polynomialRingsDef_1072 b = polynomialRingsDef_1072 b by module] at o
    have o' : θ (polynomialRingsDef_1072 b + polynomialRingsDef_1072 b₄) ≠ 0 := fun z => o (by rw [z, mul_zero, map_zero, mul_zero]; rfl)
    obtain ⟨d, hd⟩ := PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_412 (by norm_num : (8 : ℕ) ≠ 0) (c := polynomialRingsDef_1072 b + polynomialRingsDef_1072 b₄) (by
      rw [smul_add]
      refine add_mem (PolynomialRingsNs458.polynomial_rings_ne_zero_lem_242 (by norm_num) b) ?_
      rw [show (8 : ℕ) = 2 * 4 from rfl, mul_smul]
      exact nsmul_mem (PolynomialRingsNs458.polynomial_rings_ne_zero_lem_242 four_ne_zero b₄) 2)
    have hper := core_arithmetic_eq_lem_13686.matrixDef_210.convex_measure_exists_lem_240 (polynomialRingsDef_1072 d) _ hd
    rw [add_sub_cancel] at hper
    have d₀ : θ (polynomialRingsDef_1072 d) ≠ 0 := fun z => o' (by rw [hper, z, mul_zero])
    refine ⟨d, ?_, d₀, fun b' => ?_⟩
    · have : 4 • (polynomialRingsDef_1072 d - polynomialRingsDef_1072 b) = 4 • polynomialRingsDef_1072 b₄ - 4 • (polynomialRingsDef_1072 b + polynomialRingsDef_1072 b₄ - polynomialRingsDef_1072 d) := by module
      rw [this]
      exact sub_mem (PolynomialRingsNs458.polynomial_rings_ne_zero_lem_242 four_ne_zero b₄) (nsmul_mem hd 4)
    · show ‖ι (θ (polynomialRingsDef_1072 b'))‖ ≤ ‖ι (θ (polynomialRingsDef_1072 d))‖
      rw [h_eq_hyp_3120, h_eq_hyp_3120]
      by_cases z : y b' = 0
      · simp [z]
      · exact (hl b' d z (h_eq_hyp_3120 d ▸ d₀)).le
  obtain ⟨F, _, _, E', θ', h_step_hyp_17642, h_exists_hyp_290, prim', red⟩ := ArtinGaloisReductionNs.ArtinGaloisStruct330 finrankDef_12 t (r := 8) (by norm_num) dvd_rfl tac_step_4
  have mvpoly_poly_le_of_submodule_lem (x : PolynomialRingsStruct384 (Fin g)) (b : MatrixLinearNs1568 (Fin g) 4) : matrixDef_834 4 Ω b (linear_recurrence_eq_of_computable_lem x) = c * e (polynomialRingsDef_1212 4 E θ x b) := by
    rw [← CoreArithmeticNs896.core_arithmetic_eq_lem_1276 finrankDef_12]
    rw [matrixDef_834, matrix_linear_eq_lem_9638 h.1]
    rfl
  have key (b) : σ c * e (γ (polynomialRingsDef_1212 4 E θ a b)) = κ * c * e (polynomialRingsDef_1212 4 E θ a' b) := by
    have := congrFun hκ b
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, mvpoly_poly_le_of_submodule_lem] at this
    rw [map_mul, hσ] at this
    rw [this, mul_assoc]
  have h_ne_zero_hyp_766 : σ c ≠ 0 := (map_ne_zero σ).2 c₀
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, polynomialRingsDef_1212 4 E θ a' b₀ ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (finrankDef_12.sg.abelian_heights_ne_zero_lem_360 (m := 4) (by decide) four_ne_zero (linear_recurrence_eq_of_computable_lem a'))
    refine ⟨b, fun z => o ?_⟩
    rw [CoreArithmeticNs896.core_arithmetic_eq_lem_1276 finrankDef_12, z, map_zero, mul_zero, Pi.zero_apply]
  have e₀ : e (polynomialRingsDef_1212 4 E θ a' b₀) ≠ 0 := (map_ne_zero e).2 hb₀
  have hw (b) : γ (polynomialRingsDef_1212 4 E θ a b) = γ (polynomialRingsDef_1212 4 E θ a b₀) / polynomialRingsDef_1212 4 E θ a' b₀ * polynomialRingsDef_1212 4 E θ a' b := by
    refine e.injective ?_
    rw [map_mul, map_div₀, div_mul_eq_mul_div, eq_div_iff e₀]
    refine mul_left_cancel₀ h_ne_zero_hyp_766 ?_
    linear_combination e (polynomialRingsDef_1212 4 E θ a' b₀) * key b - e (polynomialRingsDef_1212 4 E θ a' b) * key b₀
  obtain ⟨c', hc'⟩ := red γ _ a a' f hw
  have z : (n : F) ≠ 0 := fun h0 => hn ((CharP.cast_eq_zero_iff F p n).1 h0)
  have o : n • ((a : PolynomialRingsStruct384 (Fin g) ⧸ MatrixLinearNs2444 (Fin g)) - a') = 0 := by
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hna
  exact QuotientAddGroup.eq_iff_sub_mem.1
    (CoreArithmeticNs4008.inj h_step_hyp_17642 (norm_exists_lem_34 (F := F) t) h_exists_hyp_290 prim' z o (c := c') (funext fun b => hc' b))

end CoreArithmeticNs2522.AbelianHeightsNs4
