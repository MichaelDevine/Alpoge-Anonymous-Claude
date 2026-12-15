import Proofs.ArtinGalois.MatrixLinearNs1842SumStruct60
import Proofs.CoreArithmetic.CoreArithmeticNs3844TensorLiouville126
import Proofs.ArtinGalois.CoreArithmeticNs3844MatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticNs1376ArtinGaloisNe
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticNs3844
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000 MatrixLinearNs2372.PolynomialRingsNs244 OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 coreArithmeticDef_2886 coreArithmeticDef_854)
variable {g r M : ℕ}

theorem matrix_linear_eq_lem_13050 {T : ArtinGaloisNs1088 (g + r)} (h : T.IsSymm) (a : ArtinGaloisFramesNs (g + r)) (N : ℚ) :
    (matrix_linear_ne_zero_lem_22 T fun i => (a i : ℚ) / N) = IsCoreArithmeticEqPred2394 T ((N : ℂ)⁻¹ • submoduleDef_248 a) := by
  rw [show (N : ℂ)⁻¹ • submoduleDef_248 a = fun i => (((a i : ℚ) / N : ℚ) : ℂ) from funext fun i => by simp [complex_analytic_eq_lem_268, div_eq_inv_mul], matrix_linear_ne_zero_lem_22,
    sum_eq_lem_2026 h _ (fun n j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + -(((a (.inr j) : ℚ) / N : ℚ) : ℂ))
      (fun n => funext fun i => (congrArg (· + _) (Fin.addCases_left i)).trans (sub_eq_add_neg _ _).symm)
      fun n => funext fun i => (congrArg (· + _) (Fin.addCases_right i)).trans (zero_add _)]
  refine tsum_congr fun n => congrArg ex ((sub_eq_add_neg _ _).trans (congrArg (HAdd.hAdd _) ?_))
  rw [← neg_div, ← neg_dotProduct]
  exact congrArg₂ (fun x y : Fin (g + r) → ℂ => x ⬝ᵥ y / 2) (funext fun j => neg_neg _) rfl
theorem core_arithmetic_lt_lem_314 (i : artinGaloisDef_1040 g) : matrix_linear_eq_lem_9940 g r (.inl i) = Sum.map (Fin.castAdd r) (Fin.castAdd r) i := by cases i <;> rfl
theorem core_arithmetic_eq_lem_19006 (η : ArtinGaloisFramesNs g) (x : artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) : matrix_det_eq_lem η (matrix_linear_eq_lem_9940 g r x) = Sum.elim η 0 x :=
  congrArg (Sum.elim η 0) ((matrix_linear_eq_lem_9940 g r).symm_apply_apply x)
theorem core_arithmetic_eq_lem_2330 (η : ArtinGaloisFramesNs g) : polynomial_rings_eq_lem_3520 (matrix_det_eq_lem (r := r) η) = η := funext fun i => (congrArg (matrix_det_eq_lem η) (core_arithmetic_lt_lem_314 i).symm).trans (core_arithmetic_eq_lem_19006 η _)
theorem core_arithmetic_eq_zero_lem_264 (η : ArtinGaloisFramesNs g) : core_arithmetic_le_lem_90 (matrix_det_eq_lem (r := r) η) = 0 := funext fun j => core_arithmetic_eq_lem_19006 η (.inr (.inr j))
theorem core_arithmetic_eq_zero_lem_1040 (η : ArtinGaloisFramesNs g) : artinGaloisDef_44 (matrix_det_eq_lem (r := r) η) = 0 := funext fun j => core_arithmetic_eq_lem_19006 η (.inr (.inl j))
theorem core_arithmetic_eq_zero_lem_490 {κ : Type} {a : κ → ℤ} (h : a = 0) : submoduleDef_248 a = 0 := by rw [h, map_zero]
theorem core_arithmetic_eq_lem_4810 {T : ArtinGaloisNs1088 (g + r)} (h : T.IsSymm) {a : ArtinGaloisFramesNs (g + r)} (e : core_arithmetic_le_lem_90 a = 0) (N : ℚ) :
    (matrix_linear_ne_zero_lem_22 T fun i => (a i : ℚ) / N) = mvpolyPolyDef_720 (tau_2 T) fun i => ((polynomial_rings_eq_lem_3520 a i : ℤ) : ℚ) / N := (matrix_linear_eq_lem_13050 h a N).trans (core_arithmetic_eq_lem_6024 T e N)

theorem core_arithmetic_ne_zero_lem_348 : IsArtinGaloisLtPred8 := by
  intro g r h h0 T hT
  have hc : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a : ArtinGaloisFramesNs (g + r), (matrix_linear_ne_zero_lem_22 T fun i => (a i : ℚ) / (2 * h)) = IsCoreArithmeticEqPred2394 T (((2 * h : ℕ) : ℂ)⁻¹ • submoduleDef_248 a) := fun a =>
    (matrix_linear_eq_lem_13050 hT.1 a _).trans (by push_cast; rfl)
  have h1 : ∀ m : ArtinGaloisFramesNs g, polynomial_rings_eq_lem_3520 (submoduleDef_248 (matrix_det_eq_lem (r := r) m)) = submoduleDef_248 m := fun m => congrArg submoduleDef_248 (core_arithmetic_eq_lem_2330 m)
  have h2 : ∀ m : ArtinGaloisFramesNs g, core_arithmetic_le_lem_90 (submoduleDef_248 (matrix_det_eq_lem (r := r) m)) = 0 := fun m => core_arithmetic_eq_zero_lem_490 (core_arithmetic_eq_zero_lem_264 m)
  have h3 : ∀ m : ArtinGaloisFramesNs g, artinGaloisDef_44 (submoduleDef_248 (matrix_det_eq_lem (r := r) m)) = 0 := fun m => core_arithmetic_eq_zero_lem_490 (core_arithmetic_eq_zero_lem_1040 m)
  refine ⟨?_, fun a => ?_, fun a n => ?_, fun a j => ?_, fun a b c d y e => ?_, fun a => ?_⟩
  · simp only [core_arithmetic_eq_lem_4810 hT.1 (core_arithmetic_eq_zero_lem_264 _), core_arithmetic_eq_lem_2330]
    exact (MatrixLinearNs2372.CoreArithmeticNs3844.core_arithmetic_ne_zero_lem_474 g h h0 _ hT.2).1
  all_goals simp only [u, det_eq_lem_278 h0]
  · rw [map_neg, smul_neg, core_arithmetic_eq_zero_lem_1026]
  · rw [map_add, matrix_eq_lem_2930, smul_add, smul_smul, show ((2 * h : ℕ) : ℂ)⁻¹ * ((2 * h : ℤ) : ℂ) = 1 by push_cast; field_simp,
      one_smul, core_arithmetic_eq_lem_534 T _ (h1 n) (h2 n), complex_analytic_eq_zero_lem_10, MatrixLinearNs2372.CoreArithmeticNs3844.core_arithmetic_ne_zero_lem_88, coreArithmeticDef_2886]
    congr 2; push_cast; field_simp; ring
  · rw [low, core_arithmetic_eq_lem_18284, coreArithmeticDef_2886]
    congr 2; push_cast; field_simp; ring
  · simp only [map_add, smul_add]
    rw [core_arithmetic_prop_of_sum_lem_54 hT.2 h1 h2 h3 (y := ((2 * h : ℕ) : ℂ)⁻¹ • submoduleDef_248 y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [complex_analytic_eq_lem_218, MatrixLinearNs2372.CoreArithmeticNs3844.core_arithmetic_ne_zero_lem_88, coreArithmeticDef_2886]; congr 1; push_cast; field_simp; ring
  · exact sum_exists_lem_38 hT.2 h1 h2 h3 _

theorem statement_type_bridge {T : ArtinGaloisNs1088 (g + r)} (h : T.IsSymm) {N : ℕ} (h0 : 0 < N) {a b : ArtinGaloisFramesNs (g + r)}
    (d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ a i - b i) (e : core_arithmetic_le_lem_90 a = core_arithmetic_le_lem_90 b) :
    (matrix_linear_ne_zero_lem_22 T fun i => (a i : ℚ) / N) = matrix_linear_ne_zero_lem_22 T fun i => (b i : ℚ) / N := by
  rw [matrix_linear_eq_lem_13050 h, matrix_linear_eq_lem_13050 h, Rat.cast_natCast, core_arithmetic_eq_lem_820 T h0 d e]
def coreArithmeticDef_1940 (k : tensorLiouvilleDef_74 g r M) : ArtinGaloisFramesNs (g + r) := Sum.elim (Fin.addCases (fun i => linearRecurrenceDef_38 k.2 (.inl i)) fun _ => 0)
  (Fin.addCases (fun i => linearRecurrenceDef_38 k.2 (.inr i)) fun j => k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -M else 0)
theorem complex_analytic_eq_lem_226 (h : 0 < M) (T : ArtinGaloisNs1088 (g + r)) (k : tensorLiouvilleDef_74 g r M) : OptimalSubvarieties.co M T k = matrix_linear_ne_zero_lem_22 T fun i => (coreArithmeticDef_1940 k i : ℚ) / M := by
  refine congrArg (matrix_linear_ne_zero_lem_22 T) (funext fun i => ?_)
  obtain ⟨o, c⟩ := k
  rcases i with i | i <;> induction i using Fin.addCases <;> simp only [coreArithmeticDef_1940, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left,
    Fin.addCases_right, linearRecurrenceDef_38, Int.cast_natCast, Int.cast_zero, zero_div]
  cases o
  · simp
  · simp only [Option.elim]
    split_ifs <;> simp [h.ne']
theorem core_arithmetic_eq_zero_lem_916 (k : tensorLiouvilleDef_74 g r M) : artinGaloisDef_44 (coreArithmeticDef_1940 k) = 0 := funext fun j => by simp [coreArithmeticDef_1940]
theorem core_arithmetic_eq_zero_lem_662 (c : MatrixLinearNs1568 g M) : core_arithmetic_le_lem_90 (coreArithmeticDef_1940 (r := r) (none, c)) = 0 := funext fun j => by simp [coreArithmeticDef_1940]
theorem core_arithmetic_eq_lem_12532 (L : ℕ) (c₀ : MatrixLinearNs1568 g M) (T : ArtinGaloisNs1088 (g + r)) (a : ArtinGaloisFramesNs (g + r)) :
    matrix_linear_le_lem_562 L c₀ T a = (matrix_linear_ne_zero_lem_22 T fun i => (a i : ℚ) / (4 * L : ℕ)) / OptimalSubvarieties.co M T (none, c₀) := by rw [matrix_linear_le_lem_562, Nat.cast_mul, Nat.cast_ofNat]

theorem core_arithmetic_lt_lem_576 (M0 : 0 < M) (c₀ : MatrixLinearNs1568 g M) {u : ℕ → AbelianHeightsNs14 (g + r) ℤ} (hu : TensorLiouvilleNs68 (2 * M) (artin_galois_mem_lem_1100 (u (2 * M ^ 2))) 1) :
    ∃ k : ℕ, ∀ σ T T', TensorLiouvilleStruct16 σ T T' u → OptimalSubvarieties.co M T (none, c₀) ≠ 0 → (TensorLiouvilleNs68 (2 * M ^ 2) (u (2 * M ^ 2)) 1 → MatrixLinearNs1842.hasDerivDef_8 M ^ k = 1) ∧
      ∀ L N : ℕ, 0 < N → 32 * L ^ 2 ∣ N → ∀ a, σ (matrix_linear_le_lem_562 L c₀ T a) = MatrixLinearNs1842.hasDerivDef_8 M ^ k * matrix_linear_le_lem_562 L c₀ T' (u N *ᵥ a) := by
  obtain ⟨n, hn⟩ := MatrixLinearNs2372.CoreArithmeticNs3844.matrix_exists_lem_76 hu (polynomial_rings_eq_lem_3520 (coreArithmeticDef_1940 (r := r) (none, c₀)))
  obtain ⟨k, hk⟩ := CoreArithmeticNs1376.core_arithmetic_lt_lem_510 M0 (-coreArithmeticDef_62 n (polynomial_rings_eq_lem_3520 (coreArithmeticDef_1940 (r := r) (none, c₀))))
  refine ⟨k, fun σ T T' m n0 => ?_⟩
  obtain ⟨κ, h_ne_zero_hyp_520, hκ⟩ := m.val
  have e1 := hκ M _ (by positivity) dvd_rfl (coreArithmeticDef_1940 (none, c₀))
  rw [← complex_analytic_eq_lem_226 M0] at e1
  have e2 : OptimalSubvarieties.co M T' (none, c₀) = MatrixLinearNs1842.hasDerivDef_8 M ^ k * matrix_linear_ne_zero_lem_22 T' fun i => ((u (2 * M ^ 2) *ᵥ coreArithmeticDef_1940 (none, c₀)) i : ℚ) / M := by
    rw [complex_analytic_eq_lem_226 M0, core_arithmetic_eq_lem_4810 m.tgt.1 (core_arithmetic_eq_zero_lem_662 _), core_arithmetic_eq_lem_4810 m.tgt.1 ((core_arithmetic_eq_lem_12768 (m.row _) _).trans (core_arithmetic_eq_zero_lem_662 _)),
      (abs_eq_lem_848 (core_arithmetic_eq_zero_lem_916 _) (core_arithmetic_eq_zero_lem_662 _)).trans hn, MatrixLinearNs2372.CoreArithmeticNs3844.artin_galois_eq_lem_6160 _ _ _ M0, MatrixLinearNs1842.hasDerivDef_8, hk, ← mul_assoc, ← artin_galois_eq_lem_10166, Int.cast_neg, neg_div, neg_add_cancel, torus_fourier_ne_zero_lem, one_mul]
  have z0 : MatrixLinearNs1842.hasDerivDef_8 M ^ k ≠ 0 := pow_ne_zero _ (torus_fourier_ne_zero_lem_4 _)
  have n1 := right_ne_zero_of_mul (e1.symm.trans_ne ((map_ne_zero σ).2 n0))
  refine ⟨fun h => ?_, fun L N MatrixLinearNs996 d a => ?_⟩
  · rw [complex_analytic_eq_lem_226 M0, statement_type_bridge m.tgt.1 M0 (CoreArithmeticNs1376.core_arithmetic_dvd_lem_24 h _) (core_arithmetic_eq_lem_12768 (m.row _) _).symm] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [core_arithmetic_eq_lem_12532, core_arithmetic_eq_lem_12532, map_div₀, hκ (4 * L) N MatrixLinearNs996 (by convert d using 1; ring), e1, e2]
    field_simp

theorem core_arithmetic_eq_lem_13498 (coreArithmeticDef_2492 : ConvexMeasureNs1604) (coreArithmeticDef_2204 : IsMatrixExistsPred112) : IsArtinGaloisExistsPred200 := by
  rintro g r M ⟨⟨q, hq⟩, lw, -⟩ c₀ γ hγ combinatoricsGraphDef_634
  obtain ⟨c, 𝒯, G, -⟩ := lw g (.inl rfl)
  have B := coreArithmeticDef_2492 g r M c 𝒯 G
  have P := ((B.mem γ).1 hγ).1
  have c2 := CoreArithmeticNs1376.core_arithmetic_prop_lem_1070 ⟨32 * q, by omega⟩ combinatoricsGraphDef_634 ((B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).1.imp_right And.right)
  have matrix_linear_eq_lem_12938 : TensorLiouvilleNs68 32 (artin_galois_mem_lem_1100 γ.1) 1 := matrix_linear_eq_lem_9064 ⟨4 * q, by omega⟩ c2
  have IsMatrixSumEqPred2 := SymplecticGroup.mem_iff'.1 γ.2
  have row := fun j => core_arithmetic_eq_lem_17010 γ (P j)
  obtain ⟨k, hk⟩ := core_arithmetic_lt_lem_576 G.polynomial_rings_prop_lem_952.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨⟨hγ, matrix_linear_eq_lem_12938⟩, fun L => ⟨matrix_linear_eq_lem_12938, by rw [IsMatrixSumEqPred2]; exact polynomial_rings_eq_lem_5264 _ _, fun j => ⟨row j, fun i =>
    Dvd.dvd.trans ⟨4 * q, by omega⟩ ((B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).2 i j)⟩⟩, k, fun T hT n0 L h_eq_hyp_7516 => ?_⟩
  have m := (coreArithmeticDef_2204 g r).2 γ P combinatoricsGraphDef_634 T hT
  obtain ⟨z, h⟩ := hk _ _ _ m n0
  have h1 : ∀ a, matrix_linear_le_lem_562 L c₀ T a = _ := h L _ (by positivity) dvd_rfl
  refine ⟨h1, fun c => funext fun a => ?_⟩
  rw [h1, z (matrix_linear_eq_lem_9064 ⟨16 * L ^ 2, by ring⟩ c), one_mul, core_arithmetic_eq_lem_12532, core_arithmetic_eq_lem_12532,
    statement_type_bridge m.tgt.1 (N := 4 * L) (by omega) (CoreArithmeticNs1376.core_arithmetic_dvd_lem_24 (matrix_linear_eq_lem_9064 ⟨M ^ 2, by ring⟩ c) a) (core_arithmetic_eq_lem_12768 row a).symm]

theorem core_arithmetic_eq_lem_17934 (coreArithmeticDef_2492 : ConvexMeasureNs1604) (artinGaloisDef_1108 : IsTensorLiouvilleExistsPred28) (coreArithmeticDef_2204 : IsMatrixExistsPred112) : IsArtinGaloisExistsPred458 := by
  rintro g r M ⟨⟨q, hq⟩, lw, -⟩ σ c₀ T hT T' hT' h0 hz hr
  obtain ⟨c, 𝒯, G, -⟩ := lw g (.inl rfl)
  have B := coreArithmeticDef_2492 g r M c 𝒯 G
  have M0 := G.polynomial_rings_prop_lem_952.1
  have p2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨τ₁, u₀, mk, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := G.galois_mem_lem_4 σ _ hT.2
  have linear_recurrence_eq_lem_844 := core_arithmetic_dvd_lem_92 p2 (k := k) (by
    push_cast; exact linear_recurrence_eq_lem_500.symm.trans (show σ (MatrixLinearNs2372.hasDerivDef_8 M) = MatrixLinearNs2372.hasDerivDef_8 M by rw [MatrixLinearNs2372.CoreArithmeticNs3844.artin_galois_eq_lem_3402, map_pow]; exact congrArg (· ^ 4) hz))
  obtain ⟨T₁, u, m, -, u1, core_arithmetic_eq_lem_20322⟩ := artinGaloisDef_1108 g r σ T τ₁ u₀ hT mk _ p2
  obtain ⟨s, -, hs⟩ := m.mul _ p2
  have cl := suppSumDef (((u1 _).trans linear_recurrence_eq_lem_486).symm.subst (motive := (TensorLiouvilleNs68 (2 * M ^ 2) · 1)) (matrix_abs_eq_lem linear_recurrence_eq_lem_844)) (m.row _) core_arithmetic_eq_lem_20322 hs
  obtain ⟨κ, h_ne_zero_hyp_520, hκ⟩ := m.val
  have n1 : ∀ c, σ (OptimalSubvarieties.co M T c) = κ * OptimalSubvarieties.co M T₁ c := fun c => by
    rw [complex_analytic_eq_lem_226 M0, complex_analytic_eq_lem_226 M0, hκ M _ p2 dvd_rfl, statement_type_bridge m.tgt.1 M0 (cl.suppCoeffDef (core_arithmetic_eq_zero_lem_916 c)) (core_arithmetic_eq_lem_12768 (m.row _) _)]
  have matrix_linear_mem_lem_1776 : OptimalSubvarieties.co M T₁ (none, c₀) ≠ 0 := right_ne_zero_of_mul ((n1 _).symm.trans_ne ((map_ne_zero σ).2 h0))
  have matrix_linear_ne_zero_lem_38 : OptimalSubvarieties.co M T' (none, c₀) ≠ 0 := fun z => by simpa [F.linear_recurrence_le_lem, h0, z] using hr (none, c₀)
  obtain ⟨γ, hγ, rfl⟩ := B.sep T₁ m.tgt T' hT' ⟨_, div_ne_zero matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_1776, funext fun c => by
    have := hr c
    rw [F.linear_recurrence_le_lem, F.linear_recurrence_le_lem, map_div₀, n1, n1, mul_div_mul_left _ _ h_ne_zero_hyp_520] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ matrix_linear_ne_zero_lem_38]⟩
  obtain ⟨ε, e0, e1, e2, matrix_linear_eq_lem_662⟩ : ∃ ε : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 ε ∧ TensorLiouvilleNs68 (2 * M) (artin_galois_mem_lem_1100 ε.1) 1 ∧ arithmeticAction γ.1 T₁ = arithmeticAction ε.1 T₁ ∧
      ∀ i j, (M : ℤ) ∣ ε.1 (matrix_linear_eq_lem_9940 g r (.inl i)) (.inr (Fin.natAdd g j)) := by
    obtain a | ⟨rfl, a⟩ := (B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl, (B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).2⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, matrix_lt_lem_52 a, (polynomial_rings_eq_lem_5172 _ _).symm, fun _ j => j.elim0⟩
  rw [e2]
  have log_sum_prod_exists_lem : TensorLiouvilleStruct16 σ T (arithmeticAction ε.1 T₁) fun N => ε.1 * u N :=
    ((coreArithmeticDef_2204 g r).1 _ _ _ _ m).2.1 _ _ _ ((coreArithmeticDef_2204 g r).2 ε e0 (matrix_linear_eq_lem_9064 ⟨32 * q, by omega⟩ e1) T₁ m.tgt)
  have c2 : TensorLiouvilleNs68 (2 * M) (artin_galois_mem_lem_1100 (ε.1 * u (2 * M ^ 2))) 1 := polynomial_rings_dvd_lem_58 (matrix_linear_eq_lem_9064 (N' := 2 * M ^ 2) ⟨M, by ring⟩
    fun i j => cl.mul ε.1 (tensorLiouvilleDef_126 g r i) fun x => (core_arithmetic_ne_zero_lem_804 j x).1) e1
  obtain ⟨k, hk⟩ := core_arithmetic_lt_lem_576 M0 c₀ (u := fun N => ε.1 * u N) c2
  refine ⟨_, log_sum_prod_exists_lem, k, fun L N MatrixLinearNs996 hN => ⟨fun z => ?_, (hk _ _ _ log_sum_prod_exists_lem h0).2 L N MatrixLinearNs996 hN⟩⟩
  have h_eq_hyp_7516 := Nat.pos_of_dvd_of_pos hN MatrixLinearNs996
  have x : TensorLiouvilleNs68 32 (ε.1 * u N) (ε.1 * u (2 * M ^ 2)) := polynomial_rings_dvd_lem_58 (polynomial_rings_eq_lem_6244 (log_sum_prod_exists_lem.core_arithmetic_ne_zero_lem_468 _ _ MatrixLinearNs996 ((dvd_mul_right _ _).trans hN)))
    (log_sum_prod_exists_lem.core_arithmetic_ne_zero_lem_468 _ _ p2 ⟨4 * q * M, by rw [hq]; ring⟩)
  obtain ⟨t, s1, s2⟩ := log_sum_prod_exists_lem.mul _ h_eq_hyp_7516
  have y := polynomial_rings_eq_lem_6244 (log_sum_prod_exists_lem.core_arithmetic_ne_zero_lem_468 _ _ MatrixLinearNs996 hN)
  have e : coreArithmeticDef_2886 (2 * L) 1 = ex (1 / (32 * L ^ 2 : ℕ)) := congrArg ex (by push_cast; ring)
  rw [e] at z
  have y' : TensorLiouvilleNs68 (32 * L ^ 2) (ε.1 * u N)ᵀ (ε.1 * u (32 * L ^ 2))ᵀ := fun i j => y j i
  refine ⟨polynomial_rings_dvd_lem_58 (fun i j => x (tensorLiouvilleDef_126 g r i) (tensorLiouvilleDef_126 g r j)) (matrix_linear_eq_lem_9064 ⟨4 * q, by omega⟩ c2),
    polynomial_rings_dvd_lem_58 (matrix_linear_prop_of_matrix_lem_262 (matrix_linear_prop_of_matrix_lem_262 y' (polynomial_rings_eq_lem_5264 _ _)) y) (polynomial_rings_dvd_lem_58 s2 (core_arithmetic_dvd_lem_100 (core_arithmetic_dvd_lem_92 h_eq_hyp_7516 (s1.symm.trans z)) _)),
    fun j => ⟨log_sum_prod_exists_lem.row N j, fun i => ?_⟩⟩
  obtain ⟨a, ha⟩ := x (matrix_linear_eq_lem_9940 g r (.inl i)) (.inr (Fin.natAdd g j))
  obtain ⟨b, hb⟩ := cl.mul ε.1 (matrix_linear_eq_lem_9940 g r (.inl i)) (x := .inr (Fin.natAdd g j)) fun _ => Sum.inr_ne_inl
  obtain ⟨d, hd⟩ := matrix_linear_eq_lem_662 i j
  rw [Matrix.sub_apply] at ha
  have hq' : (M : ℤ) = 64 * q := by omega
  push_cast at ha hb
  exact ⟨2 * a + 8 * q * M * b + 4 * q * d, by linear_combination ha + hb + hd + (2 * M * b + d) * hq'⟩

end OptimalSubvarieties.CoreArithmeticNs3844
