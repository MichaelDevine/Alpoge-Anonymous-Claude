import Proofs.MatrixLinear.ArtinGaloisNs1838AbsMem412
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.ArtinGaloisNs1838
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type} [Field R]
theorem diff_deriv_eq_lem_2 (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (v' : Matrix (Fin r) (artinGaloisDef_1040 g) R) (S c d : MatrixLinearNs1734 r R) (x y) :
    core_arithmetic_eq_lem_17920 a v v' S c d (matrix_linear_eq_lem_9940 g r x) (matrix_linear_eq_lem_9940 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp only [core_arithmetic_eq_lem_17920, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
def coreArithmeticDef_1000 (R : Type) [CommRing R] {m n m' n' : Type} (e : m' → m) (f : n' → n) : Matrix m n R →ₗ[R] Matrix m' n' R where
  toFun A := A.submatrix e f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
abbrev absAbsDef_14 (R : Type) [CommRing R] : AbelianHeightsNs14 (g + r) R →ₗ[R] AbelianHeightsNs14 g R := coreArithmeticDef_1000 R (fun i => matrix_linear_eq_lem_9940 g r (.inl i)) fun i => matrix_linear_eq_lem_9940 g r (.inl i)
abbrev coreArithmeticDef_2466 (R : Type) [CommRing R] : AbelianHeightsNs14 (g + r) R →ₗ[R] MatrixLinearNs2262 g r R :=
  coreArithmeticDef_1000 R (fun i => matrix_linear_eq_lem_9940 g r (.inl i)) fun j => matrix_linear_eq_lem_9940 g r (.inr (.inr j))
abbrev artinGaloisDef_1286 (R : Type) [CommRing R] : AbelianHeightsNs14 (g + r) R →ₗ[R] MatrixLinearNs1734 r R :=
  coreArithmeticDef_1000 R (fun i => matrix_linear_eq_lem_9940 g r (.inr (.inl i))) fun j => matrix_linear_eq_lem_9940 g r (.inr (.inr j))
variable (c c' : R) (a a' : AbelianHeightsNs14 g R) (v v' : MatrixLinearNs2262 g r R) (S S' : MatrixLinearNs1734 r R)
theorem matrix_eq_lem_1850 : absAbsDef_14 R (linearRecurrenceDef c a v S) = a := Matrix.ext fun _ _ => diff_deriv_eq_lem_2 ..
theorem matrix_eq_lem_2666 : coreArithmeticDef_2466 R (linearRecurrenceDef c a v S) = v := Matrix.ext fun _ _ => diff_deriv_eq_lem_2 ..
theorem matrix_eq_lem_1266 : artinGaloisDef_1286 R (linearRecurrenceDef c a v S) = S := Matrix.ext fun _ _ => diff_deriv_eq_lem_2 ..
theorem matrix_linear_eq_lem_938 (j : Fin r) : linearRecurrenceDef c a v S (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) = c :=
  (diff_deriv_eq_lem_2 ..).trans (by simp)
def matrixDef_206 (R : Type) [Field R] : MatrixLinearNs2262 g r R →ₗ[R] MatrixLinearNs2262 g r R →ₗ[R] MatrixLinearNs1734 r R := LinearMap.mk₂ R matrixLinearDef_962
  (fun a b c => by simp only [matrixLinearDef_962, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [matrixLinearDef_962, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [matrixLinearDef_962, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [matrixLinearDef_962, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem core_arithmetic_eq_lem_25068 : matrixLinearDef_962 v v' = matrixDef_206 R v v' := rfl
theorem matrix_linear_eq_zero_lem_84 : matrixLinearDef_962 v v' = -matrixLinearDef_962 v' v := (neg_sub _ _).symm
theorem matrix_linear_eq_zero_lem_718 : matrixDef_206 R v v = 0 := sub_self _
theorem matrix_linear_eq_zero_lem_1008 : matrixLinearDef_962 v 0 = 0 := (matrixDef_206 R v).map_zero
theorem matrix_linear_eq_zero_lem_1576 : matrixLinearDef_962 0 v = 0 := by rw [matrix_linear_eq_zero_lem_84, matrix_linear_eq_zero_lem_1008, neg_zero]
theorem tendsto_sum_mem_lem_12 : PolynomialRingsNs660 (0 : AbelianHeightsNs14 g R) := by simp [PolynomialRingsNs660]
variable (m1 : IsMatrixLinearIffPred110)
include m1
theorem core_arithmetic_eq_lem_3184 : linearRecurrenceDef c a v S = linearRecurrenceDef c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.1
theorem matrix_linear_eq_lem_9472 : linearRecurrenceDef c a v S + linearRecurrenceDef c' a' v' S' = linearRecurrenceDef (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((m1 g r).1 R c c' 1 a a' v v' S S').1
theorem polynomial_rings_mem_lem_640 : linearRecurrenceDef c a v S - linearRecurrenceDef c' a' v' S' = linearRecurrenceDef (c - c') (a - a') (v - v') (S - S') := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using ((m1 g r).1 R c c' (-1) a a' v v' S S').1
theorem matrix_linear_eq_zero_lem_534 : linearRecurrenceDef (0 : R) 0 (0 : MatrixLinearNs2262 g r R) 0 = 0 := by
  simpa only [sub_self] using (polynomial_rings_mem_lem_640 (0 : R) 0 0 0 (0 : MatrixLinearNs2262 g r R) 0 0 0 m1).symm
theorem matrix_linear_eq_lem_9388 : c' • linearRecurrenceDef c a v S = linearRecurrenceDef (c' * c) (c' • a) (c' • v) (c' • S) := by
  simpa only [zero_add, matrix_linear_eq_zero_lem_534 m1] using ((m1 g r).1 R 0 c c' 0 a 0 v 0 S).1
theorem matrix_card_abs_le_lem_8 : (matrixLinearDef_962 v v').IsSymm := ((m1 g r).1 R 0 0 0 0 0 v v' 0 0).2.2.2.1
variable {a a'} in
theorem matrix_linear_eq_lem_6970 (h : PolynomialRingsNs660 a) (h' : PolynomialRingsNs660 a') : ⁅linearRecurrenceDef c a v S, linearRecurrenceDef c' a' v' S'⁆ =
    linearRecurrenceDef 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (matrixLinearDef_962 v v' + (2 * c') • S - (2 * c) • S') :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.2.2.2 h h'
def matrixLinearDef_1478 (R : Type) [Field R] (m1 : IsMatrixLinearIffPred110) : (R × AbelianHeightsNs14 g R × MatrixLinearNs2262 g r R × MatrixLinearNs1734 r R) →ₗ[R] AbelianHeightsNs14 (g + r) R where
  toFun x := linearRecurrenceDef x.1 x.2.1 x.2.2.1 x.2.2.2
  map_add' _ _ := (matrix_linear_eq_lem_9472 _ _ _ _ _ _ _ _ m1).symm
  map_smul' _ _ := (matrix_linear_eq_lem_9388 _ _ _ _ _ m1).symm
end

section
variable {G : ℕ} {α β : AbelianHeightsNs14 G ℚ} {𝔩 𝔪 𝔫 : Lie G}
theorem det_exists_lem_22 (h : IsUnit α.det) (A B : AbelianHeightsNs14 G ℚ) : α * ⁅A, B⁆ * α⁻¹ = ⁅α * A * α⁻¹, α * B * α⁻¹⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ h]
theorem matrix_eq_of_det_lem_14 (h : IsUnit α.det) (A : AbelianHeightsNs14 G ℚ) : α * (α⁻¹ * A * α) * α⁻¹ = A := by
  rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ h, mul_nonsing_inv_cancel_left _ _ h]
def IsMatrixLinearIffPred84 (α : AbelianHeightsNs14 G ℚ) : AbelianHeightsNs14 G ℚ →ₗ[ℚ] AbelianHeightsNs14 G ℚ := LinearMap.mulRight ℚ α⁻¹ ∘ₗ LinearMap.mulLeft ℚ α
theorem matrix_linear_exists_lem_996 (h : IsUnit α.det) (𝔪 : Lie G) : ∃ 𝔩, CoreArithmeticNs3204 α 𝔩 𝔪 :=
  ⟨⟨𝔪.toSubmodule.comap (IsMatrixLinearIffPred84 α), fun {x y} hx hy => 
    Set.mem_of_eq_of_mem (s := (𝔪 : Set _)) (det_exists_lem_22 h x y) (𝔪.lie_mem hx hy)⟩,
    fun _ => Iff.rfl⟩
theorem artin_galois_eq_lem_822 (h : IsUnit α.det) (c : CoreArithmeticNs3204 α 𝔩 𝔪) : CoreArithmeticNs3204 α⁻¹ 𝔪 𝔩 := fun A => by
  rw [c, nonsing_inv_nonsing_inv _ h, matrix_eq_of_det_lem_14 h]
theorem det_exists_lem_54 (h : IsUnit α.det) (𝔩 : Lie G) : ∃ 𝔪, CoreArithmeticNs3204 α 𝔩 𝔪 :=
  (matrix_linear_exists_lem_996 (isUnit_nonsing_inv_det _ h) 𝔩).imp fun _ c => nonsing_inv_nonsing_inv _ h ▸ artin_galois_eq_lem_822 (isUnit_nonsing_inv_det _ h) c
theorem polynomial_rings_prop_lem_216 (c : CoreArithmeticNs3204 α 𝔩 𝔪) (c' : CoreArithmeticNs3204 β 𝔪 𝔫) : CoreArithmeticNs3204 (β * α) 𝔩 𝔫 := fun A => by
  rw [c, c', Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
theorem matrix_linear_prop_lem_706 (h : IsUnit α.det) (c : CoreArithmeticNs3204 α 𝔩 𝔪) : CoreArithmeticNs3204 α 𝔩.normalizer 𝔪.normalizer := fun A => by
  simp only [LieSubalgebra.mem_normalizer_iff]
  refine ⟨fun hA B hB => ?_, fun hA B hB => ?_⟩
  · rw [← matrix_eq_of_det_lem_14 h B, ← det_exists_lem_22 h, ← c]
    exact hA _ ((c _).2 (by rwa [matrix_eq_of_det_lem_14 h]))
  · rw [c, det_exists_lem_22 h]
    exact hA _ ((c _).1 hB)
theorem matrix_linear_iff_of_det_lem_4 {h_step_hyp_27536 h_submodule_hyp_14 : Lie G} (h : IsUnit α.det) (c : CoreArithmeticNs3204 α 𝔩 𝔪) (c' : CoreArithmeticNs3204 α h_step_hyp_27536 h_submodule_hyp_14) : 𝔩 ≤ h_step_hyp_27536 ↔ 𝔪 ≤ h_submodule_hyp_14 :=
  ⟨fun hl B hB => by
    rw [← matrix_eq_of_det_lem_14 h B] at hB ⊢
    exact (c' _).1 (hl ((c _).2 hB)), fun hm A hA => (c' _).2 (hm ((c _).1 hA))⟩
theorem matrix_mem_lem_264 (γ : IsMultiplicativeSpectrumPoint G) : (combinatoricsGraphDef_32 γ.1)⁻¹ = combinatoricsGraphDef_32 γ⁻¹.1 := Matrix.inv_eq_right_inv (by
  refine (matrix_linear_eq_of_matrix_lem_492 ℚ _ _).symm.trans ?_
  rw [← Submonoid.coe_mul, mul_inv_cancel]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one)
end
theorem det_iff_lem_4 {α : AbelianHeightsNs14 (g + r) ℚ} (h : IsMatrixLinearMemPred2 α) : IsUnit α.det := SymplecticGroup.symplectic_det h.1

variable (m1 : IsMatrixLinearIffPred110) {𝔨 𝔪 : Lie (g + r)} {c : ℚ} {a : AbelianHeightsNs14 g ℚ} {v : MatrixLinearNs2262 g r ℚ} {S : MatrixLinearNs1734 r ℚ}
include m1
theorem polynomial_rings_ne_zero_lem_164 {A : AbelianHeightsNs14 (g + r) ℚ} : IsTensorLiouvilleExistsPred10 A ↔ ∃ c a v S, PolynomialRingsNs660 a ∧ S.IsSymm ∧ A = linearRecurrenceDef c a v S :=
  ⟨fun ⟨h, c, hc⟩ => ⟨-c, ((m1 g r).2.1 ℚ A (-c)).1 ⟨h, by rwa [neg_neg]⟩⟩,
    fun ⟨c, h⟩ => (((m1 g r).2.1 ℚ A c).2 h).imp_right fun h => ⟨_, h⟩⟩
theorem matrix_linear_exists_lem_386 (h : IsTensorLiouvilleExistsPred10 (linearRecurrenceDef c a v S)) : PolynomialRingsNs660 a ∧ S.IsSymm := by
  obtain ⟨c', a', v', S', h1, h2, e⟩ := (polynomial_rings_ne_zero_lem_164 m1).1 h
  obtain ⟨-, rfl, -, rfl⟩ := (core_arithmetic_eq_lem_3184 _ _ _ _ _ _ _ _ m1).1 e
  exact ⟨h1, h2⟩
theorem submodule_abs_iff_lem_8 : v ∈ submoduleAbsDef_2 𝔨 ↔ linearRecurrenceDef 0 0 v 0 ∈ 𝔨 := ⟨fun h => Submodule.span_le (p := 𝔨.toSubmodule.comap
  (matrixLinearDef_1478 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)) |>.2 (fun _ h => h) h, fun h => Submodule.subset_span h⟩
theorem submodule_abs_iff_lem_4 : S ∈ core_arithmetic_eq_lem_192 𝔨 ↔ linearRecurrenceDef 0 0 0 S ∈ 𝔨 := ⟨fun h => Submodule.span_le (p := 𝔨.toSubmodule.comap
  (matrixLinearDef_1478 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)) |>.2 (fun _ h => h) h, fun h => Submodule.subset_span h⟩
theorem matrix_linear_iff_lem_96 (hp : ∀ A ∈ 𝔨, IsTensorLiouvilleExistsPred10 A) : a ∈ tensorLiouvilleDef_20 𝔨 ↔ linearRecurrenceDef 0 a 0 0 ∈ 𝔨 := ⟨fun h => (LieSubalgebra.lieSpan_le
  (K := ⟨𝔨.toSubmodule.comap (matrixLinearDef_1478 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _), fun {x y} hx hy => by
    have h1 : ⁅linearRecurrenceDef 0 x 0 0, linearRecurrenceDef 0 y 0 0⁆ ∈ 𝔨 := 𝔨.lie_mem hx hy
    rw [matrix_linear_eq_lem_6970 _ _ _ _ _ _ m1 (matrix_linear_exists_lem_386 m1 (hp (linearRecurrenceDef 0 x 0 0) hx)).1 (matrix_linear_exists_lem_386 m1 (hp (linearRecurrenceDef 0 y 0 0) hy)).1] at h1
    simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, matrix_linear_eq_zero_lem_1008] at h1
    exact h1⟩)).2 (fun _ h => h) h, fun h => LieSubalgebra.subset_lieSpan h⟩
theorem IsMatrixLinearIffPred80 (hp : ∀ A ∈ 𝔨, IsTensorLiouvilleExistsPred10 A) (hw : IsConvexMeasureLtPred g r ∈ 𝔨.normalizer) (h : linearRecurrenceDef c a v S ∈ 𝔨) :
    linearRecurrenceDef c a 0 0 ∈ 𝔨 ∧ v ∈ submoduleAbsDef_2 𝔨 ∧ S ∈ core_arithmetic_eq_lem_192 𝔨 := by
  have key : ∀ c a v S, linearRecurrenceDef c a v S ∈ 𝔨 → linearRecurrenceDef 0 0 v ((2 : ℚ) • S) ∈ 𝔨 := fun c a v S h => by
    have h1 := (𝔨.mem_normalizer_iff' _).1 hw _ h
    rw [IsConvexMeasureLtPred, matrix_linear_eq_lem_6970 _ _ _ _ _ _ m1 (matrix_linear_exists_lem_386 m1 (hp _ h)).1 tendsto_sum_mem_lem_12] at h1
    simpa only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, zero_add, matrix_linear_eq_zero_lem_1008, one_smul, mul_one] using h1
  have h1 := key _ _ _ _ h
  have h2 := 𝔨.sub_mem (key _ _ _ _ h1) h1
  rw [polynomial_rings_mem_lem_640 _ _ _ _ _ _ _ _ m1, two_smul ℚ (_ • S), add_sub_cancel_right, sub_self, sub_self, sub_self] at h2
  have h3 := 𝔨.sub_mem h1 h2
  rw [polynomial_rings_mem_lem_640 _ _ _ _ _ _ _ _ m1, sub_self, sub_self, sub_self, sub_zero] at h3
  have h4 := (Submodule.smul_mem_iff _ two_ne_zero).1 ((submodule_abs_iff_lem_4 m1).2 h2)
  have h5 := 𝔨.sub_mem (𝔨.sub_mem h h3) ((submodule_abs_iff_lem_4 m1).1 h4)
  simp only [polynomial_rings_mem_lem_640 _ _ _ _ _ _ _ _ m1, sub_self, sub_zero] at h5
  exact ⟨h5, (submodule_abs_iff_lem_8 m1).2 h3, h4⟩
theorem core_arithmetic_mem_lem_864 (h : linearRecurrenceDef c a 0 0 ∈ 𝔨) (core_arithmetic_eq_lem_15176 : v ∈ submoduleAbsDef_2 𝔨) (hS : S ∈ core_arithmetic_eq_lem_192 𝔨) : linearRecurrenceDef c a v S ∈ 𝔨 := by
  simpa only [matrix_linear_eq_lem_9472 _ _ _ _ _ _ _ _ m1, add_zero, zero_add] using
    𝔨.add_mem (𝔨.add_mem h ((submodule_abs_iff_lem_8 m1).1 core_arithmetic_eq_lem_15176)) ((submodule_abs_iff_lem_4 m1).1 hS)
def MatrixLinearNs258 (p : Submodule ℚ ℚ) (q : Submodule ℚ (AbelianHeightsNs14 g ℚ)) (s : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) : Submodule ℚ (AbelianHeightsNs14 (g + r) ℚ) :=
  (p.prod (q.prod (s.prod ⊤))).map (matrixLinearDef_1478 ℚ m1)
theorem matrix_linear_iff_lem_1014 {p q s} {A : AbelianHeightsNs14 (g + r) ℚ} : A ∈ MatrixLinearNs258 m1 p q s ↔ ∃ c ∈ p, ∃ a ∈ q, ∃ v ∈ s, ∃ S, linearRecurrenceDef c a v S = A :=
  ⟨fun ⟨x, h, e⟩ => ⟨_, h.1, _, h.2.1, _, h.2.2.1, _, e⟩,
    fun ⟨c, h1, a, h2, v, h3, S, e⟩ => ⟨(c, a, v, S), ⟨h1, h2, h3, trivial⟩, e⟩⟩

variable (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) {γ : AbelianHeightsNs14 g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : MatrixLinearNs2262 g r ℚ) {s : MatrixLinearNs1734 r ℚ} (hs : s.IsSymm)
include log_sum_prod_exists_lem hγ hs
omit m1 in
theorem matrix_linear_mem_lem_1944 : IsMatrixLinearMemPred2 (combinatorics_graph_eq_lem_20 γ b s) := (((log_sum_prod_exists_lem g r).1 ℚ).1 _).2 ⟨γ, hγ, b, s, hs, rfl⟩
omit m1 in
theorem core_arithmetic_eq_lem_15342 (c : ℚ) (ha : PolynomialRingsNs660 a) (v : MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ) : combinatorics_graph_eq_lem_20 γ b s * linearRecurrenceDef c a v S * (combinatorics_graph_eq_lem_20 γ b s)⁻¹ =
    linearRecurrenceDef c (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + c • b)
      (S + matrixLinearDef_962 b (γ * v) - (2 : ℚ)⁻¹ • matrixLinearDef_962 b (γ * a * γ⁻¹ * b) + (2 * c) • s) := by
  rw [(((log_sum_prod_exists_lem g r).1 ℚ).2.2 γ hγ b s).2.2 c a v S ha, mul_nonsing_inv_cancel_right _ _ (det_iff_lem_4 (matrix_linear_mem_lem_1944 log_sum_prod_exists_lem hγ b hs))]
omit m1 in
theorem matrix_linear_eq_lem_2780 (c : ℚ) (v : MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ) : combinatorics_graph_eq_lem_20 γ b s * linearRecurrenceDef c 0 v S * (combinatorics_graph_eq_lem_20 γ b s)⁻¹ =
    linearRecurrenceDef c 0 (γ * v + c • b) (S + matrixLinearDef_962 b (γ * v) + (2 * c) • s) := by
  simp only [core_arithmetic_eq_lem_15342 log_sum_prod_exists_lem hγ b hs c tendsto_sum_mem_lem_12, Matrix.mul_zero, Matrix.zero_mul, sub_zero, matrix_linear_eq_zero_lem_1008, smul_zero]
theorem abs_le_of_sum_lem (hp : ∀ A ∈ 𝔨, IsTensorLiouvilleExistsPred10 A) (val_lt_lem_128 : CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 γ b s) 𝔨 𝔪) (h : linearRecurrenceDef c a v S ∈ 𝔪) : ∃ v' S',
    linearRecurrenceDef c (γ⁻¹ * a * γ) v' S' ∈ 𝔨 ∧ linearRecurrenceDef c (γ⁻¹ * a * γ) v' S' = (combinatorics_graph_eq_lem_20 γ b s)⁻¹ * linearRecurrenceDef c a v S * combinatorics_graph_eq_lem_20 γ b s ∧
      (c = 0 → a = 0 → v' = γ⁻¹ * v ∧ (v = 0 → S' = S)) := by
  have hu := det_iff_lem_4 (matrix_linear_mem_lem_1944 log_sum_prod_exists_lem hγ b hs)
  have hu' := SymplecticGroup.symplectic_det hγ
  have h1 := (val_lt_lem_128 ((combinatorics_graph_eq_lem_20 γ b s)⁻¹ * linearRecurrenceDef c a v S * combinatorics_graph_eq_lem_20 γ b s)).2 (by rwa [matrix_eq_of_det_lem_14 hu])
  obtain ⟨c', a', v', S', h2, -, e⟩ := (polynomial_rings_ne_zero_lem_164 m1).1 (hp _ h1)
  have e1 := matrix_eq_of_det_lem_14 hu (linearRecurrenceDef c a v S)
  rw [e, core_arithmetic_eq_lem_15342 log_sum_prod_exists_lem hγ b hs c' h2] at e1
  have e2 : linearRecurrenceDef c' a' v' S' = linearRecurrenceDef c a' v' S' :=
    (core_arithmetic_eq_lem_3184 _ _ _ _ _ _ _ _ m1).2 ⟨((core_arithmetic_eq_lem_3184 _ _ _ _ _ _ _ _ m1).1 e1).1, rfl, rfl, rfl⟩
  have matrix_linear_eq_lem_9940 := matrix_eq_of_det_lem_14 hu (linearRecurrenceDef c a v S)
  rw [e, e2, core_arithmetic_eq_lem_15342 log_sum_prod_exists_lem hγ b hs c h2, core_arithmetic_eq_lem_3184 _ _ _ _ _ _ _ _ m1] at matrix_linear_eq_lem_9940
  obtain ⟨-, a1, a2, a3⟩ := matrix_linear_eq_lem_9940
  have polynomial_rings_le_lem_1128 : γ⁻¹ * a * γ = a' := by
    rw [← a1, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu', nonsing_inv_mul_cancel_left _ _ hu']
  rw [polynomial_rings_le_lem_1128]
  refine ⟨v', S', e2 ▸ e ▸ h1, (e.trans e2).symm, ?_⟩
  rintro rfl rfl
  simp only [a1, Matrix.zero_mul, sub_zero, zero_smul, add_zero, matrix_linear_eq_zero_lem_1008, smul_zero, mul_zero] at a2 a3
  refine ⟨by rw [← a2, nonsing_inv_mul_cancel_left _ _ hu'], fun h0 => ?_⟩
  rwa [a2, h0, matrix_linear_eq_zero_lem_1008, add_zero] at a3

end OptimalSubvarieties.ArtinGaloisNs1838
