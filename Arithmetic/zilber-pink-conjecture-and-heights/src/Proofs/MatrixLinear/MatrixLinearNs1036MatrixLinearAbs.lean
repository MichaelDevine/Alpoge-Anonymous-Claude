import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearIff
import Proofs.MatrixLinear.OptimalSubvarietiesSumLeCard
import Proofs.CombinatoricsGraph.BCoreArithmeticNs104

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1036
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric MvPolynomial OptimalSubvarieties.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_linear_prop_of_abs_lem_10 {m n m' n' : Type} (φ : Matrix m n ℚ → Matrix m' n' ℚ)
    (hφ : ∀ i j, (∀ A, φ A i j = 0) ∨ ∃ a b, ∀ A, φ A i j = A a b) {U : Submodule ℚ (Matrix m n ℚ)}
    {U' : Submodule ℚ (Matrix m' n' ℚ)} {N : ℕ} (h : MatrixLinearNs1724 U N) (e : ∀ A', A' ∈ U' ↔ ∃ A ∈ U, A' = φ A) : MatrixLinearNs1724 U' N := by
  have lin : IsLinearMap ℚ φ := ⟨fun A B => Matrix.ext fun i j => by rcases hφ i j with z | ⟨a, b, z⟩ <;> simp [z],
    fun c A => Matrix.ext fun i j => by rcases hφ i j with z | ⟨a, b, z⟩ <;> simp [z]⟩
  intro A' hA'
  obtain ⟨A, hA, rfl⟩ := (e _).1 hA'
  refine (Submodule.mem_comap (f := lin.mk' φ) (x := A)).1 (Submodule.span_le.2 ?_ (h hA))
  rintro _ ⟨a, B, b, rfl⟩
  have : ∀ i j, ∃ z : ℤ, |z| ≤ N ∧ (z : ℚ) = φ (B.map Int.cast) i j := fun i j => by
    rcases hφ i j with z | ⟨a, c, z⟩
    exacts [⟨0, by simp, by simp [z]⟩, ⟨B a c, b a c, (z (B.map Int.cast)).symm⟩]
  choose B' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using this
  exact Submodule.subset_span ⟨(e _).2 ⟨_, a, rfl⟩, Matrix.of B', mvpoly_poly_eq_lem_1986, Matrix.ext polynomial_rings_eq_lem_4406⟩
theorem matrix_linear_eq_lem_12184 (l : coreArithmeticDef_1042) (g : ℕ) {𝔲 : Sub r} {N : ℕ} (h : MatrixLinearNs1724 𝔲 N) : MatrixLinearNs466 (subsetEqualIndicator g 𝔲) N := by
  refine ⟨1, tensor_liouville_eq_lem_816 l (M := 0) (one_mem _), le_trans (matrix_linear_prop_of_abs_lem_10 (U' := (subsetEqualIndicator g 𝔲).toSubmodule) (linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℚ))
    (fun i j => ?_) h ((l.val_fld_388 g r).2.2.1 𝔲)) (Submodule.span_mono fun A ⟨a, B, b, c⟩ => ⟨a, B, b, ?_⟩)⟩
  · obtain ⟨i | i | i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j <;>
      first
      | (refine .inl fun A => ?_; simp [linearRecurrenceDef, core_arithmetic_eq_lem_17920]; done)
      | (refine .inr ⟨i, j, fun A => ?_⟩; simp [linearRecurrenceDef, core_arithmetic_eq_lem_17920])
  · rw [inv_one, show combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint (g + r)).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul,
      Matrix.mul_one]
    exact c

theorem matrix_linear_iff_lem_378 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {N₀ : ℕ} (hs : MatrixLinearNs1724 𝔲 N₀) : ∀ (𝔥 : Lie (g + r)) T₀ N, ConvexMeasureNs1540 𝔥 T₀ → MatrixLinearNs466 𝔥 N →
    ∃ h_step_hyp_41076, MatrixLinearNs466 h_step_hyp_41076 (N + N₀) ∧ ∀ T ∈ absDef_574 g r, ConvexMeasureNs1540 h_step_hyp_41076 T ↔ ∃ T' ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲) T, ConvexMeasureNs1540 𝔥 T' := by
  obtain ⟨a1, -, a3, -⟩ := l.val_fld_388 g r
  obtain ⟨γ₀, matrixLinearDef_936, g1⟩ := matrix_linear_eq_lem_12184 l g hs
  have ce : ∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → ∀ A ∈ subsetEqualIndicator g 𝔲, combinatoricsGraphDef_32 γ.1 * A * combinatoricsGraphDef_32 γ⁻¹.1 = A := fun γ h A hA => by
    obtain ⟨S, -, rfl⟩ := (a3 𝔲 A).1 hA
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.val_fld_346 g r).2.2.1 γ h
    have := (((l.val_fld_346 g r).1 ℚ).2.2 _ ((G.f.val_fld_4024 g).2.1 γ₀).1 (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)).2.2 0 0 0 S
      (by simp [PolynomialRingsNs660])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← matrix_eq_lem_772, mul_inv_cancel]
    simp [matrixLinearDef_962, combinatoricsGraphDef_32]
  intro 𝔥 T₀ N h ⟨γ, s1, s2⟩
  have nm := artin_galois_le_lem_684 l 𝔲 h.2.1
  obtain ⟨h_step_hyp_41076, e⟩ : ∃ h_step_hyp_41076 : Lie (g + r), h_step_hyp_41076.toSubmodule = (subsetEqualIndicator g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((subsetEqualIndicator g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : subsetEqualIndicator g 𝔲 ≤ h_step_hyp_41076 := fun _ h => e.ge (Submodule.mem_sup_left h)
  have sqrtNormIntegralDef : 𝔥 ≤ h_step_hyp_41076 := fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨𝔭, p1, -⟩ := (l.val_fld_3830 g r).2.1
  refine ⟨h_step_hyp_41076, ⟨γ, s1, e.trans_le (sup_le (g1.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ => ⟨l1 a, B, fun i j =>
    (b i j).trans (by omega), by rw [c, ce _ matrixLinearDef_936 A a, ce _ s1 A a]⟩)) (s2.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ =>
      ⟨sqrtNormIntegralDef a, B, fun i j => (b i j).trans (by omega), c⟩)))⟩, fun T hT => ⟨fun a => ?_, fun ⟨T', a, b⟩ => ⟨hT, fun A hA =>
        (p1 A).1 (e.trans_le (sup_le (c := 𝔭.toSubmodule) (fun B hB => (p1 B).2 ((((l.val_fld_3830 g r).2.2 T hT).2.2.2.2.2 𝔲
          hu).2.1.2.1 B hB)) fun B hB => (p1 B).2 (h.2.1 B hB)) hA), by
      simpa using sub_mem (linear_recurrence_iff_lem_90 sqrtNormIntegralDef b.2.2) (linear_recurrence_iff_lem_90 l1 a.2)⟩⟩⟩
  obtain ⟨Y, core_arithmetic_le_lem_1694, Y', y2, h_val_hyp_172⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := core_arithmetic_le_lem (subsetEqualIndicator g 𝔲) ⊔ core_arithmetic_le_lem 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show toC (a + b) = toC a + toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) a.2.2)
  have z : ∀ t (S S' : MatrixLinearNs1734 r ℂ), linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℂ) S + t • linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℂ) S' = linearRecurrenceDef 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, mvpoly_poly_eq_lem_1986, rfl⟩ : ∃ S : MatrixLinearNs1734 r ℂ, S.IsSymm ∧ Y = linearRecurrenceDef 0 0 0 S := by
    clear h_val_hyp_172
    induction core_arithmetic_le_lem_1694 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j <;>
        simp [toC, linearRecurrenceDef, core_arithmetic_eq_lem_17920]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := (l.val_fld_1226 g r).2.1 _ hT.2 (polynomial_rings_eq_lem_2610 T) _ (((l.val_fld_1226 g r).1 T hT).2.1.add (mvpoly_poly_eq_lem_1986.smul (I / 2)))
  have combinatoricsGraphDef_290 := (l.val_fld_5166 g r _ c1).2.2.1
  rw [c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at combinatoricsGraphDef_290
  have polynomial_rings_prop_lem_1164 := combinatoricsGraphDef_290.trans (Eq.trans (by simp [tau_2]) ((congrArg (· + (-1 : ℂ) • linearRecurrenceDef 0 0 0 S) (l.val_fld_5166 g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [polynomial_rings_prop_lem_1164, add_sub_cancel_left]; exact Submodule.smul_mem _ _ core_arithmetic_le_lem_1694⟩, c1, h.2.1, by
    rw [polynomial_rings_prop_lem_1164, ← h_val_hyp_172]; simpa using y2⟩

theorem matrix_linear_iff_lem_316 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {N₀ : ℕ} (hn : MatrixLinearNs1724 𝔲 N₀) (g₁ r₁ : ℕ) :
    ∀ (𝔥 : Lie ((g₁ + g) + (r₁ + r))) X N, ConvexMeasureNs1540 𝔥 X → MatrixLinearNs466 𝔥 N → ∃ h_step_hyp_41076, MatrixLinearNs466 h_step_hyp_41076 (N + N₀) ∧ ∀ s ∈ absDef_574 g₁ r₁, ∀ T ∈ absDef_574 g r,
      ConvexMeasureNs1540 h_step_hyp_41076 (zmodDef_96 s T) ↔ ∃ T' ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲) T, ConvexMeasureNs1540 𝔥 (zmodDef_96 s T') := by
  have hu' : ∀ S ∈ 𝔲.map (artin_galois_exists_lem_268 ℚ r₁ r), S.IsSymm := by
    rintro _ ⟨S, h, rfl⟩
    exact (IsSymm.fromBlocks isSymm_zero transpose_zero (hu S h)).submatrix _
  have e1 : submoduleMatrixSubmoduleDef ℂ (𝔲.map (artin_galois_exists_lem_268 ℚ r₁ r)) = (submoduleMatrixSubmoduleDef ℂ 𝔲).map (artin_galois_exists_lem_268 ℂ r₁ r) := by
    rw [submoduleMatrixSubmoduleDef, submoduleMatrixSubmoduleDef, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
    refine congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun S => Matrix.ext fun i j => ?_)
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [artin_galois_exists_lem_268]
  have e2 : ∀ (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) S, zmodDef_96 s (T + IsMatrixCoeffMatrixEqZeroPred g S) = zmodDef_96 s T + IsMatrixCoeffMatrixEqZeroPred (g₁ + g) (artin_galois_exists_lem_268 ℂ r₁ r S) :=
    fun s T S => by
      rw [← one_smul ℂ (IsMatrixCoeffMatrixEqZeroPred g S), abs_eq_lem_136, one_smul]
      congr 1
      ext i j
      obtain ⟨i | i, rfl⟩ := (convex_measure_eq_lem_4402 g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (convex_measure_eq_lem_4402 g₁ r₁ g r).surjective j <;>
        rw [zmodDef_96, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] <;>
        induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [artin_galois_exists_lem_268, IsMatrixCoeffMatrixEqZeroPred, convex_measure_eq_lem_4402]
  have hn' : MatrixLinearNs1724 (𝔲.map (artin_galois_exists_lem_268 ℚ r₁ r)) N₀ := matrix_linear_prop_of_abs_lem_10 (artin_galois_exists_lem_268 ℚ r₁ r) (fun i j => by
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    exacts [.inl fun A => by simp [artin_galois_exists_lem_268], .inl fun A => by simp [artin_galois_exists_lem_268], .inl fun A => by simp [artin_galois_exists_lem_268],
      .inr ⟨i, j, fun A => by simp [artin_galois_exists_lem_268]⟩]) hn fun A => exists_congr fun _ => and_congr_right' eq_comm
  refine fun 𝔥 X N h1 h2 => (matrix_linear_iff_lem_378 G l hu' hn' 𝔥 X N h1 h2).imp fun h_step_hyp_41076 h => ⟨h.1, fun s hs T hT => ?_⟩
  have m := ((l.val_fld_366 g₁ r₁ g r).1 s T).1.2 ⟨hs, hT⟩
  rw [h.2 _ m, (((l.val_fld_3830 _ _).2.2 _ m).2.2.2.2.2 _ hu').2.2.2, (((l.val_fld_3830 _ _).2.2 _ hT).2.2.2.2.2 _ hu).2.2.2, e1]
  exact ⟨fun ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, b⟩ => ⟨_, ⟨S, a, rfl⟩, e2 s T S ▸ b⟩,
    fun ⟨_, ⟨S, a, rfl⟩, b⟩ => ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, e2 s T S ▸ b⟩⟩

theorem deg_mem_lem (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (X : OptimalSubvarieties.B.CoreArithmeticNs104) {M : ℕ} (hM : 0 < M) (hd : 2 ∣ M) {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (coreArithmeticDef_2492 : DetStruct g r M 𝒯) {𝔲 : Sub r}
    (Z : CoreArithmeticStepNs2 g r M 𝔲) {γ : IsMultiplicativeSpectrumPoint (g + r)} (hγ : MatrixLinearNs1276 γ) : ∃ Z' : CoreArithmeticStepNs2 g r M 𝔲, (∀ i, (Z'.β' i).degree = 4 * M * (Z.β' i).degree) ∧ ∀ δ ∈ artin_galois_eq_lem_4852 g r M, ∀ T ∈ Z.CoreArithmeticNs16 ∩ Z.Z,
      arithmeticAction (γ * δ).1 T ∈ Z'.CoreArithmeticNs16 ∩ Z'.Z := by
  obtain ⟨π, n, h2⟩ := X.combinatorics_graph_ne_zero_lem_286 hM hd hγ
  have h1 : ∀ k, ex (n k / (4 * M)) ^ (4 * M) = 1 := fun k => by
    have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    rw [OptimalSubvarieties.B.matrix_linear_ne_zero_lem_140, ← OptimalSubvarieties.B.artin_galois_ne_zero_lem_124 (n k)]
    congr 1
    push_cast
    field_simp
  have e0 : 0 < 4 * M := by omega
  generalize 4 * M = e at h1 e0 ⊢
  have t := OptimalSubvarieties.N.absDef_436 (fun _ : complexAnalyticDef_96 r => π) e
  refine ⟨⟨_, _, fun i => (t _).1.trans ((congrArg _ (Z.deg i)).trans (t _).1.symm), fun S hS a => Z.ind S hS fun i =>
    ⟨Z.deg i, fun S' b => mul_left_cancel₀ (Nat.cast_ne_zero.2 e0.ne') (((t _).2.1 fun o => suppCoeffDef o ⬝ᵥ S' *ᵥ suppCoeffDef o).symm.trans
      (((a i).2 S' b).trans ((t _).2.1 fun o => suppCoeffDef o ⬝ᵥ S' *ᵥ suppCoeffDef o)))⟩⟩, fun i => (t _).1, fun δ hδ T ⟨⟨a, b⟩, c⟩ => ?_⟩
  obtain ⟨d1, d2⟩ := (coreArithmeticDef_2492.mem δ).1 hδ
  obtain ⟨u, -, d3⟩ := d2 T a
  obtain ⟨s, -, core_arithmetic_le_lem_3474⟩ := h2 _ (polynomial_rings_mem_lem_578 G l d1 a)
  rw [← core_arithmetic_eq_lem_24950 G l d1 hγ a, d3] at core_arithmetic_le_lem_3474
  have m := polynomial_rings_mem_lem_578 G l (matrix_linear_eq_lem_10010 l hγ d1) a
  have combinatorics_graph_eq_lem_3330 : ∀ k : tensorLiouvilleDef_74 g r M, co M (arithmeticAction (γ * δ).1 T) (k.1, π k.2) ^ e = (s * u) ^ e * co M T k ^ e := fun k => by
    rw [core_arithmetic_le_lem_3474, Pi.smul_apply, smul_eq_mul, mul_pow, mul_pow, h1, mul_one, mul_pow, mul_pow, mul_assoc]
  have matrix_eq_zero_lem_198 : (s * u) ^ e ≠ 0 := fun z => ((coreArithmeticDef_2492.off _ m).2 none).elim fun k hk => pow_ne_zero e hk (by
    simpa [z] using combinatorics_graph_eq_lem_3330 (none, π.symm k))
  have h_eq_hyp_9174 := fun β => (t β).2.2 _ _ _ combinatorics_graph_eq_lem_3330
  exact ⟨⟨m, fun i => ⟨(h_eq_hyp_9174 _).trans_ne (mul_ne_zero (pow_ne_zero _ matrix_eq_zero_lem_198) (pow_ne_zero _ (b i).1)), (h_eq_hyp_9174 _).trans_ne
    (mul_ne_zero (pow_ne_zero _ matrix_eq_zero_lem_198) (pow_ne_zero _ (b i).2))⟩⟩, m, funext fun i => (h_eq_hyp_9174 _).trans
      ((congrArg₂ (_ ^ · * · ^ e) (Z.deg i) (congrFun c.2 i)).trans (h_eq_hyp_9174 _).symm)⟩

end OptimalSubvarieties.MatrixLinearNs1036
