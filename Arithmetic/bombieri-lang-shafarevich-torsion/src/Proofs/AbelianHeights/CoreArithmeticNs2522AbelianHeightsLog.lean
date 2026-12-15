import Proofs.CoreArithmetic.CoreArithmeticNs2522PolynomialRingsNe
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix

open NumberField Height Module CombinatoricsGraphNs334

variable {g N M : ℕ}

theorem abelian_heights_prop_of_log_height_finrank_lem_2 (hP : IsMatrixEqPred60) (hC : IsMatrixExistsPred220) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ) l χ u w (α β : ℂ),
      MatrixLinearNs1282 Ω → PolynomialRingsNs452 χ → α ≠ 0 → mvpolyPolyAbsDef N M (core_arithmetic_eq_lem_118 M l) χ (mvpoly_poly_ideal_eq_zero_lem_10 Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      mvpolyPolyAbsDef N M (core_arithmetic_eq_lem_118 M l) χ (mvpoly_poly_ideal_eq_zero_lem_10 Ω) ∘ .inr ∘ .inr = β • (i ∘ w) → logHeight u ≤ logHeight w + c * finrank ℚ L) :
    LogHeightFinrankStruct6 g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, h_ne_zero_hyp_520, hy⟩ := z.core_arithmetic_prop_of_matrix_lem_110
  obtain ⟨χ, m, n⟩ := core_arithmetic_ne_zero_lem_420 hP hC hM h₄ z.absDef_314
  have mvpolyPolyDef_720 (b) : CoreArithmeticNs1748 z.Ω (IsConvexMeasureExistsPred2 b) = κ * z.i (z.y b) := congrFun hy b
  have idealSubmoduleDef (b) : mvpoly_poly_ideal_eq_zero_lem_10 z.Ω (IsConvexMeasureExistsPred2 b) none = κ * z.i (z.y b) := (hP g _ z.absDef_314 _).1.trans (mvpolyPolyDef_720 b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [mvpolyPolyDef_720, o, map_zero, mul_zero])
  have CoreArithmeticNs646 : coreArithmeticDef_640 g ≠ 0 := by
    unfold coreArithmeticDef_640
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * coreArithmeticDef_640 g + 1)) (fun x => (w ^ coreArithmeticDef_640 g) x.1 * z.y x.2)
    ((∏ c, CoreArithmeticNs1748 z.Ω (IsConvexMeasureExistsPred2 (χ c))) ^ 4 * κ ^ ((g + 2) * coreArithmeticDef_640 g + 1)) ((M ^ g * μ) ^ coreArithmeticDef_640 g * κ) z.absDef_314 m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ h_ne_zero_hyp_520))
    (funext fun b => by simp [mvpolyPolyAbsDef, idealSubmoduleDef, mvpolyPolyDef_720, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * tangent_2 N z.Ω (core_arithmetic_eq_lem_118 M l) I) ^ coreArithmeticDef_640 g * mvpoly_poly_ideal_eq_zero_lem_10 z.Ω (IsConvexMeasureExistsPred2 b) none = _
      simp only [hw, idealSubmoduleDef, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply, map_pow, mul_pow]
      ring)
  have sumDef_200 := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ coreArithmeticDef_640 g) x.1 * z.y x.2) ≤ coreArithmeticDef_640 g * logHeight w + logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ coreArithmeticDef_640 g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using sumDef_200
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ coreArithmeticDef_640 g := Nat.one_le_cast.2 CoreArithmeticNs646.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem computable_eq_lem_744 {α : Type} [Primcodable α] {g M R : α → ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => coreArithmeticDef_714 (g x) (M x) (R x) := by
  unfold coreArithmeticDef_714 coreArithmeticDef_998 coreArithmeticDef_2902 coreArithmeticDef_1096 coreArithmeticDef_1726 coreArithmeticDef_640
  fun_prop

end CoreArithmeticNs2522
