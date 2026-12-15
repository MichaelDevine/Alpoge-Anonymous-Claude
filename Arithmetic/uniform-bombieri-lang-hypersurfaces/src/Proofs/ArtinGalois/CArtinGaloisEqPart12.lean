import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.ArtinGalois.MatrixLinearNs1860CoreArithmeticNs3620
import Proofs.PolynomialRings.CDerivNormEventually
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs454.C
open IntermediateField Set UniformBounds UniformPoints2.C
open DynamicalSetting (ArtinGaloisStruct462)
variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n w m : ℕ} {z : Fin n → K} {D : Fin n → Derivation k K K} {μ : ValuationSubring K → ℕ}

theorem artin_galois_eq_lem_2814 {U V : Set K} (h : U ⊆ V) (a : IsSubmoduleAbsExistsPred18 k U) : IsSubmoduleAbsExistsPred18 k V := MatrixLinearNs1860.matrix_eq_lem_1402 one_ne_zero (fun g q => (one_mul g).symm ▸ h q) a

theorem mid (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (abelian_heights_prop_lem_224 : UniformPoints2.C.IsLogHeightFinrankLogExistsPred) (all : UniformPoints2.C.CardNcardAbsStruct2) (matrix_linear_eq_lem_4736 : UniformPoints2.C.IsPolynomialRingsLtPred4) [Algebra ArtinGaloisStruct462 k] (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 k K) (p : ∀ O, 0 < μ O)
    (lw : Lw D μ w) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : IsSubmoduleAbsExistsPred18 k (submoduleAbsDef_18 D μ m : Set K) := by
  obtain ⟨polynomial_rings_lt_lem_158, y, g, ty, matrixLinearDef_936, h⟩ := lw
  obtain ⟨k₁, K₁, A, fr, f₁, f₂, h_step_hyp_51936⟩ := convexMeasureDef_26 ArtinGaloisStruct462 polynomial_rings_iff_lem_218.fg polynomial_rings_eq_lem_2166 (((finite_range z).union (finite_range y)).insert g)
  have := submoduleDef_248 ArtinGaloisStruct462 k₁
  obtain ⟨z₁, rfl⟩ : ∃ z₁ : Fin n → K₁, K₁.val ∘ z₁ = z := ⟨fun i => ⟨z i, A _ (.inr (.inl ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨y₁, rfl⟩ : ∃ y₁ : Fin n → K₁, K₁.val ∘ y₁ = y := ⟨fun i => ⟨y i, A _ (.inr (.inr ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨g₁, rfl⟩ : ∃ g₁ : K₁, K₁.val g₁ = g := ⟨⟨g, A _ (.inl rfl)⟩, rfl⟩
  obtain ⟨D₁, h_step_hyp_4294, -⟩ := (matrixLinearDef_1116 k₁ K₁ f₂ (Fin n) z₁ ((ArtinGaloisStruct2 fr z₁).2 polynomial_rings_iff_lem_218.tb)).1
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ : ∃ b : Option (Fin n) → K₁, b none = g₁ * 1 ∧ ∀ i, b (some i) = g₁ * y₁ i := ⟨fun o => g₁ * o.elim 1 y₁, rfl, fun _ => rfl⟩
  obtain ⟨kl, up⟩ := (abelian_heights_prop_lem_224 k₁ k K K₁ K₁.val h_step_hyp_51936 fr (Fin n) z₁ D₁ D h_step_hyp_4294 polynomial_rings_iff_lem_218).2 _ b μ w polynomial_rings_lt_lem_158 p (by
    rintro (_ | i)
    · rw [matrix_linear_eq_lem_4104, map_mul, map_one]
      exact h 1 (.inl rfl)
    · rw [mvpoly_poly_eq_lem_1986, map_mul]
      exact h _ (.inr ⟨i, rfl⟩))
  obtain ⟨artin_galois_mem_lem_526, mem⟩ := (matrix_linear_iff_lem_1256 k₁ K₁ f₂ (Fin n) z₁ D₁ h_step_hyp_4294).2.1 _ b w polynomial_rings_lt_lem_158
  have p₁ : ∀ O, 0 < coreArithmeticDef_2492 D₁ w b O := fun O => one_pos.trans_le (le_max_left _ _)
  obtain ⟨l, h_le_hyp_10052, h_step_hyp_36916⟩ := all n k₁ K₁ f₂ (Fin n) z₁ D₁ h_step_hyp_4294 _ w f₁ False.elim (Fintype.card_fin n) p₁ artin_galois_mem_lem_526 ⟨polynomial_rings_lt_lem_158, y₁, g₁, (ArtinGaloisStruct2 fr y₁).2 ty, fun e => matrixLinearDef_936 (by rw [e, map_zero]), by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact matrix_linear_eq_lem_4104 ▸ mem kl none
    · exact mvpoly_poly_eq_lem_1986 i ▸ mem kl (some i)⟩
  refine artin_galois_eq_lem_2814 (Submodule.span_le.2 ?_) (MatrixLinearNs1860.up K₁.val fr.1 (matrix_linear_eq_lem_4736 k₁ K₁ f₂ (Fin n) z₁ D₁ h_step_hyp_4294 _ l f₁ p₁ h_step_hyp_36916 m (by rw [Fintype.card_fin]; exact abelian_heights_le_lem_14 n _ m l rfl h_le_hyp_10052 hm)))
  rintro _ ⟨a, q, rfl⟩
  exact up m a q

theorem top (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (abelian_heights_prop_lem_224 : UniformPoints2.C.IsLogHeightFinrankLogExistsPred) (all : UniformPoints2.C.CardNcardAbsStruct2) (matrix_linear_eq_lem_4736 : UniformPoints2.C.IsPolynomialRingsLtPred4) (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 k K) (p : ∀ O, 0 < μ O)
    (artin_galois_mem_lem_526 : IsNcardAbsEqZeroPred k μ) (lw : Lw D μ w) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : IsSubmoduleAbsExistsPred18 k (submoduleAbsDef_18 D μ m : Set K) := by
  obtain ⟨polynomial_rings_lt_lem_158, y, G, ty, MatrixLinearNs1222, hG⟩ := lw
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra ArtinGaloisStruct462 F) := by
    have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance, ⟨(IsAlgClosed.lift : ArtinGaloisStruct462 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := submoduleDef_248 k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := sum_iff_lem_44.2 k K polynomial_rings_iff_lem_218.fg F
  obtain ⟨D', h_step_hyp_38630, -⟩ := (matrixLinearDef_1116 F L (ArtinGaloisNs1562.matrix_linear_prop_lem_232 j fr.1 polynomial_rings_iff_lem_218.fg) (Fin n) _ ((ArtinGaloisStruct2 fr z).1 polynomial_rings_iff_lem_218.tb)).1
  obtain ⟨ν, p', u⟩ : ∃ ν : ValuationSubring L → ℕ, (∀ O, 0 < ν O) ∧ ∀ m, submoduleAbsDef_18 D' ν m = Submodule.span F (j '' submoduleAbsDef_18 D μ m) :=
    ⟨pull μ j.toRingHom, fun O => by
      unfold pull
      split_ifs
      exacts [one_pos, p _], fun m => (abelian_heights_prop_lem_224 k F L K j polynomial_rings_eq_lem_2166 fr (Fin n) z D D' polynomial_rings_iff_lem_218 h_step_hyp_38630).1 μ m artin_galois_mem_lem_526⟩
  have t := mid (w := w) matrixLinearDef_1116 matrix_linear_iff_lem_1256 abelian_heights_prop_lem_224 all matrix_linear_eq_lem_4736 h_step_hyp_38630 (sum_iff_lem_44.1 k F L K j polynomial_rings_iff_lem_218.fg polynomial_rings_eq_lem_2166 fr).1 p' ⟨polynomial_rings_lt_lem_158, j ∘ y, j G, (ArtinGaloisStruct2 fr y).1 ty, (map_ne_zero j).2 MatrixLinearNs1222, by
      rw [u]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact Submodule.subset_span ⟨_, hG 1 (.inl rfl), by rw [mul_one, mul_one]⟩
      · exact Submodule.subset_span ⟨_, hG _ (.inr ⟨i, rfl⟩), map_mul j G (y i)⟩⟩ hm
  rw [u] at t
  exact MatrixLinearNs1860.ideal_prime_eq_zero_lem j (sum_iff_lem_44.1 k F L K j polynomial_rings_iff_lem_218.fg polynomial_rings_eq_lem_2166 fr).2.1 t

attribute [local irreducible] submoduleAbsDef_18
theorem convex_measure_mem_lem_12 (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D) {g : K} : g ∈ submoduleAbsDef_18 D μ m ↔ MatrixLinearNs556 D μ m (fun _ => 1) g := ((matrix_linear_iff_lem_1256 k K polynomial_rings_iff_lem_218.fg (Fin n) z D polynomial_rings_iff_lem_218).1 μ m).1 g

theorem linear_recurrence_le_lem (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D) : UniformPoints2.PolynomialRingsNs2042.polynomial_rings_eq_lem_4130 D μ m = adjoin k {a | ∃ g ∈ submoduleAbsDef_18 D μ m, ∃ g' ∈ submoduleAbsDef_18 D μ m, a = g / g'} := by
  simp only [UniformPoints2.PolynomialRingsNs2042.polynomial_rings_eq_lem_4130, coeffSumDef_2, convex_measure_mem_lem_12 matrix_linear_iff_lem_1256 polynomial_rings_iff_lem_218, exists_and_left]

theorem artin_galois_eq_lem_766 (matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4) (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D) {a b : K} (p : MatrixLinearNs556 D μ 0 (fun _ => 1) a) (q : MatrixLinearNs556 D μ 0 (fun _ => 1) b) : MatrixLinearNs556 D μ 0 (fun _ => 1) (a * b) := by
  have := ((matrix_linear_eq_lem_10120 k K polynomial_rings_iff_lem_218.fg (Fin n) z D polynomial_rings_iff_lem_218 μ 0 fun _ => 1).2.2 a p).1 0 (fun _ => 1) b q
  rw [add_zero] at this
  exact fun O o π u => (this O o π u).mono (mul_one 1).le

theorem zmodZmodDef (core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850) (matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4) (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D) {T : Finset K} (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) (lw : Lw D μ w) :
    ∃ ν v, (∀ O, 0 < ν O) ∧ IsNcardAbsEqZeroPred k ν ∧ Lw D ν v ∧ ∀ m, submoduleAbsDef_18 D ν m ≤ submoduleAbsDef_18 D μ m := by
  obtain ⟨convexMeasureDef_642, y, g, ty, matrixLinearDef_936, h⟩ := lw
  obtain ⟨v, polynomial_rings_lt_lem_158, G, MatrixLinearNs1222, hG⟩ := polynomial_rings_exists_lem matrix_linear_eq_lem_10120 core_arithmetic_eq_of_matrix_lem_476 polynomial_rings_iff_lem_218 hT convexMeasureDef_642 ty matrixLinearDef_936 fun a q => (convex_measure_mem_lem_12 matrix_linear_iff_lem_1256 polynomial_rings_iff_lem_218).1 (h a q)
  obtain ⟨ν, h_step_hyp_30360⟩ : ∃ ν : ValuationSubring K → ℕ, (fun O => if μ O = 0 then v else μ O) = ν := ⟨_, rfl⟩
  have linear_recurrence_eq_lem_486 : ∀ O, 0 < ν O ∧ (μ O = 0 ∨ ν O = μ O) := fun O => by
    rw [← h_step_hyp_30360]
    beta_reduce
    split_ifs with c
    exacts [⟨polynomial_rings_lt_lem_158, .inl c⟩, ⟨Nat.pos_of_ne_zero c, .inr rfl⟩]
  rw [h_step_hyp_30360] at hG
  exact ⟨ν, v, fun O => (linear_recurrence_eq_lem_486 O).1, ⟨T, fun O _ c => ((linear_recurrence_eq_lem_486 O).2.resolve_left ((hT O c).trans_ne one_ne_zero)).trans (hT O c)⟩, ⟨polynomial_rings_lt_lem_158, y, G, ty, MatrixLinearNs1222, fun a q => (convex_measure_mem_lem_12 matrix_linear_iff_lem_1256 polynomial_rings_iff_lem_218).2 (hG a q)⟩,
    fun m a q => (convex_measure_mem_lem_12 matrix_linear_iff_lem_1256 polynomial_rings_iff_lem_218).2 (((matrix_linear_eq_lem_10120 k K polynomial_rings_iff_lem_218.fg (Fin n) z D polynomial_rings_iff_lem_218 ν m fun _ => 1).2.2 a ((convex_measure_mem_lem_12 matrix_linear_iff_lem_1256 polynomial_rings_iff_lem_218).1 q)).2.1 (fun _ => 1) μ
      fun O => ⟨le_rfl, (linear_recurrence_eq_lem_486 O).2.imp_right fun c => ⟨(linear_recurrence_eq_lem_486 O).1, c.le⟩⟩)⟩

theorem low (matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4) (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 k K) (artin_galois_mem_lem_526 : IsNcardAbsEqZeroPred k μ) (al : Algebra.IsAlgebraic (UniformPoints2.PolynomialRingsNs2042.polynomial_rings_eq_lem_4130 D μ w) K) :
    Lw D μ w ∨ ∀ E : IntermediateField k K, E = ⊤ := by
  rw [linear_recurrence_le_lem matrix_linear_iff_lem_1256 polynomial_rings_iff_lem_218] at al
  obtain ⟨-, a, -, c⟩ := (matrix_linear_iff_lem_1256 k K polynomial_rings_iff_lem_218.fg (Fin n) z D polynomial_rings_iff_lem_218).1 μ w
  rcases w.eq_zero_or_pos with rfl | convexMeasureDef_642
  · exact .inr (triv polynomial_rings_eq_lem_2166 al (.inr ⟨a artin_galois_mem_lem_526, fun a p b q => (convex_measure_mem_lem_12 matrix_linear_iff_lem_1256 polynomial_rings_iff_lem_218).2 (artin_galois_eq_lem_766 matrix_linear_eq_lem_10120 polynomial_rings_iff_lem_218 ((convex_measure_mem_lem_12 matrix_linear_iff_lem_1256 polynomial_rings_iff_lem_218).1 p) ((convex_measure_mem_lem_12 matrix_linear_iff_lem_1256 polynomial_rings_iff_lem_218).1 q))⟩))
  · exact (Classical.em (submoduleAbsDef_18 D μ w = ⊥)).elim (fun n0 => .inr (triv polynomial_rings_eq_lem_2166 al (.inl n0))) fun n0 => .inl (c convexMeasureDef_642 n0 al)

theorem artin_galois_eq_lem_3042 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4) (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (abelian_heights_prop_lem_224 : UniformPoints2.C.IsLogHeightFinrankLogExistsPred) (all : UniformPoints2.C.CardNcardAbsStruct2) (matrix_linear_eq_lem_4736 : UniformPoints2.C.IsPolynomialRingsLtPred4) (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 k K)
    {T : Finset K} (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) (al : Algebra.IsAlgebraic (UniformPoints2.PolynomialRingsNs2042.polynomial_rings_eq_lem_4130 D μ w) K) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : UniformPoints2.PolynomialRingsNs2042.polynomial_rings_eq_lem_4130 D μ m = ⊤ := by
  rcases low matrix_linear_eq_lem_10120 matrix_linear_iff_lem_1256 polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 ⟨T, fun O _ => hT O⟩ al with lw | t
  · obtain ⟨ν, v, a, b, c, d⟩ := zmodZmodDef core_arithmetic_eq_of_matrix_lem_476 matrix_linear_eq_lem_10120 matrix_linear_iff_lem_1256 polynomial_rings_iff_lem_218 hT lw
    have g := artin_galois_eq_lem_2814 (SetLike.coe_subset_coe.2 (d m)) (top matrixLinearDef_1116 sum_iff_lem_44 matrix_linear_iff_lem_1256 abelian_heights_prop_lem_224 all matrix_linear_eq_lem_4736 polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 a b c hm)
    rw [linear_recurrence_le_lem matrix_linear_iff_lem_1256 polynomial_rings_iff_lem_218]
    simpa only [IsSubmoduleAbsExistsPred18, SetLike.mem_coe] using g
  · exact t _

omit [CharZero k] in
theorem matrixDef_10 (fg : (⊤ : IntermediateField k K).FG) (MatrixLinearSizeNs : IsTranscendenceBasis k z) (du : (Matrix.of fun i j => D i (z j)) = 1) : ArtinGaloisNs1316 z D :=
  ⟨fg, MatrixLinearSizeNs, fun a b => by rw [← Matrix.one_apply, ← du, Matrix.of_apply]⟩

theorem submoduleDef_184 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4) (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (abelian_heights_prop_lem_224 : UniformPoints2.C.IsLogHeightFinrankLogExistsPred) (all : UniformPoints2.C.CardNcardAbsStruct2) (matrix_linear_eq_lem_4736 : UniformPoints2.C.IsPolynomialRingsLtPred4) : UniformPoints2.C.ArtinGaloisNs1886 := by
  intro n k K _ _ _ _ z D fg polynomial_rings_eq_lem_2166 MatrixLinearSizeNs du μ T hT hl m hm
  obtain ⟨l, al⟩ := hl
  refine artin_galois_eq_lem_3042 matrixLinearDef_1116 core_arithmetic_eq_of_matrix_lem_476 sum_iff_lem_44 matrix_linear_eq_lem_10120 matrix_linear_iff_lem_1256 abelian_heights_prop_lem_224 all matrix_linear_eq_lem_4736 (matrixDef_10 fg MatrixLinearSizeNs du) polynomial_rings_eq_lem_2166 hT al (le_of_eq_of_le ?_ (ge_iff_le.1 hm))
  with_reducible_and_instances rfl

end UniformPoints2.ArtinGaloisNs454.C
