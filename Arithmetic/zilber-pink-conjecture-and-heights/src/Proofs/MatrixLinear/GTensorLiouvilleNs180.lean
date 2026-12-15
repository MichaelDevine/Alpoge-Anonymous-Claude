import Proofs.CoreArithmetic.GCoeffDegSum
import Proofs.MatrixLinear.CoreArithmeticNs4000Inj100
import Proofs.ArtinGalois.MatrixLinearNs1854AlgClosureLoc10
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.G
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.CoreArithmeticNs4000 (artinGaloisDef_1422 L CoreArithmeticNs3092 CoreArithmeticNs3660 MatrixLinearNs1366 CoreArithmeticNs626 ArtinGaloisNs2546 CoreArithmeticNs1448 LinearRecurrenceNs110 submoduleDef_248 sumDef polynomial_rings_eq_of_matrix_lem_166 witt_subspace_eq_lem_2366 complexAnalyticDef_22 matrix_zmod_iff_lem_18 ideal_matrix_prime_iff_lem_2 schemesCurvesDef_320 core_arithmetic_iff_lem_432 CoreArithmeticNs3798 AbelianHeightsNs314 matrixDef_610 IsMatrixIffPred2 matrix_linear_eq_lem_12874)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : ArtinGaloisNs1088 (g + r)} {u : ℕ → AbelianHeightsNs14 (g + r) ℤ}

def TensorLiouvilleNs180 {G : ℕ} (P : ℕ → AbelianHeightsNs14 G ℂ) (U U' : Set (AbelianHeightsNs14 G ℚ)) : Prop := ∀ A ∈ U, ∃ A' : ℕ → AbelianHeightsNs14 G ℚ, (∀ K, A' K ∈ U') ∧
  (AbelianHeightsNs314 fun K => coeff_deg_sum_mem_lem (A' K)) ∧ CoreArithmeticNs3798 fun K => P K * coeff_deg_sum_mem_lem A - coeff_deg_sum_mem_lem (A' K) * P K
theorem matrix_mem_lem_142 {G : ℕ} : coeff_deg_sum_mem_lem (1 : AbelianHeightsNs14 G ℚ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem matrix_linear_prop_lem_396 {G : ℕ} {u w : ℕ → AbelianHeightsNs14 G ℤ} (core_arithmetic_ne_zero_lem_468 : ∀ N N', 0 < N' → N ∣ N' → TensorLiouvilleNs68 N (u N) (u N'))
    (hw : ∀ N, 0 < N → TensorLiouvilleNs68 N (w N * u N) 1) {U U' : Set (AbelianHeightsNs14 G ℚ)} (h : TensorLiouvilleNs180 (fun K => polynomial_rings_eq_of_matrix_lem_166 (u K)) U U') : CombinatoricsGraphNs26 u U U' := by
  intro N hN A hA
  obtain ⟨A', a, b, c⟩ := h _ hA
  have zmodZmodDef_172 := CoreArithmeticNs4000.core_arithmetic_eq_of_matrix_lem_34 (X := fun K => u K * w K) fun K hK => by
    rw [map_mul]; exact mul_eq_one_comm.1 (by simpa using matrix_zmod_iff_lem_18.1 (hw K hK))
  obtain ⟨K₁, p1, h1⟩ := (c.mul (CoreArithmeticNs4000.matrix_eq_lem_2286 w)).add (b.submodule_mem_of_ideal_lem_20 zmodZmodDef_172) 1 one_pos
  obtain ⟨K₂, p2, h2⟩ := c N hN
  have p : 0 < K₁ * K₂ * N := by positivity
  obtain ⟨Z, e⟩ := h1 _ p ((Dvd.intro _ rfl).mul_right _)
  obtain ⟨Z', e'⟩ := h2 _ p ((Dvd.intro_left _ rfl).mul_right _)
  have k := matrix_zmod_iff_lem_18.1 (core_arithmetic_ne_zero_lem_468 N _ p (Dvd.intro_left _ rfl))
  generalize K₁ * K₂ * N = K at *
  have q : coeff_deg_sum_mem_lem (combinatoricsGraphDef_32 A) = polynomial_rings_eq_of_matrix_lem_166 A := matrix_eq_lem_1250 A
  simp only [q, map_mul, Nat.cast_one, one_smul] at e e'
  have f : polynomial_rings_eq_of_matrix_lem_166 (u K * A * w K - Z) = coeff_deg_sum_mem_lem (A' K) := by
    rw [map_sub, map_mul, map_mul, show polynomial_rings_eq_of_matrix_lem_166 Z = _ from e.symm]; noncomm_ring
  refine ⟨u K * A * w K - Z, (convex_measure_eq_lem_6694 ((matrix_eq_lem_1250 _).trans f) : combinatoricsGraphDef_32 _ = _) ▸ a K, matrix_zmod_iff_lem_18.2 ?_⟩
  rw [← f, ← map_mul, ← map_mul] at e'
  rw [map_mul, map_mul, k, ← map_mul, ← map_mul]; exact matrix_zmod_iff_lem_18.1 (CoreArithmeticNs4000.core_arithmetic_eq_of_matrix_lem_762 e')
theorem prod_eq_lem_326 {G : ℕ} {u : ℕ → AbelianHeightsNs14 G ℤ} {U U' : Submodule ℚ (AbelianHeightsNs14 G ℚ)} (h : CombinatoricsGraphNs26 u U U') : TensorLiouvilleNs180 (fun K => polynomial_rings_eq_of_matrix_lem_166 (u K)) U U' := by
  intro A hA
  obtain ⟨D, A₀, hD, e⟩ := CoreArithmeticNs4000.core_arithmetic_exists_lem_770 A
  have : ∀ K, ∃ B, combinatoricsGraphDef_32 B ∈ U' ∧ (0 < K → TensorLiouvilleNs68 K (u K * A₀) (B * u K)) := fun K => by
    rcases K.eq_zero_or_pos with rfl | hK
    · exact (h 1 one_pos A₀ (e ▸ U.smul_mem _ hA)).imp fun _ a => ⟨a.1, by simp⟩
    · exact (h K hK A₀ (e ▸ U.smul_mem _ hA)).imp fun _ a => ⟨a.1, fun _ => a.2⟩
  choose B mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using this
  have q : ∀ X : AbelianHeightsNs14 G ℤ, coeff_deg_sum_mem_lem ((D : ℚ)⁻¹ • combinatoricsGraphDef_32 X) = (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 X := fun X => by
    rw [matrix_eq_lem_1030, Rat.cast_inv, Rat.cast_natCast]; exact congrArg _ (matrix_eq_lem_1250 X)
  refine ⟨fun K => (D : ℚ)⁻¹ • combinatoricsGraphDef_32 (B K), fun K => U'.smul_mem _ (mvpoly_poly_eq_lem_1986 K), by simp only [q]; exact (CoreArithmeticNs4000.matrix_eq_lem_2286 B).core_arithmetic_eq_lem_300 hD,
    ((CoreArithmeticNs4000.witt_subspace_exists_lem_34 polynomial_rings_eq_lem_4406).core_arithmetic_eq_lem_300 hD).congr fun K _ => ?_⟩
  rw [← inv_smul_smul₀ (show (D : ℚ) ≠ 0 by exact_mod_cast hD.ne') A, ← e, q, q, CoreArithmeticNs4000.matrix_mem_lem_22, CoreArithmeticNs4000.matrix_mem_lem_22, smul_sub,
    mul_smul_comm, smul_mul_assoc]; rfl
theorem matrix_linear_prop_lem_642 {G : ℕ} {P Q : ℕ → AbelianHeightsNs14 G ℂ} {α α' β β' : AbelianHeightsNs14 G ℚ} (ha : α' * α = 1) (hb : β' * β = 1)
    (e : CoreArithmeticNs3798 fun K => Q K * coeff_deg_sum_mem_lem α - coeff_deg_sum_mem_lem β * P K) {U U' V V' : Set (AbelianHeightsNs14 G ℚ)} (h : TensorLiouvilleNs180 Q V V') (h1 : ∀ A ∈ U, α * A * α' ∈ V)
    (h2 : ∀ A ∈ V', β' * A * β ∈ U') : TensorLiouvilleNs180 P U U' := fun A hA => by
  obtain ⟨A', a, b, c⟩ := h _ (h1 A hA)
  have ha' : coeff_deg_sum_mem_lem α' * coeff_deg_sum_mem_lem α = 1 := by rw [← matrix_eq_lem_2252, ha, matrix_mem_lem_142]
  have hb' : ∀ z, coeff_deg_sum_mem_lem β' * (coeff_deg_sum_mem_lem β * z) = z := fun z => by rw [← mul_assoc, ← matrix_eq_lem_2252, hb, matrix_mem_lem_142, one_mul]
  refine ⟨_, fun K => h2 _ (a K), by simp only [matrix_eq_lem_2252]; exact ((core_arithmetic_eq_of_matrix_lem_362 β').mul b).mul (core_arithmetic_eq_of_matrix_lem_362 β),
    ((core_arithmetic_eq_of_matrix_lem_362 β').submodule_mem_of_ideal_lem_20 (((c.mul (core_arithmetic_eq_of_matrix_lem_362 α)).core_arithmetic_prop_lem_12 (e.mul (core_arithmetic_eq_of_matrix_lem_362 A))).add (b.submodule_mem_of_ideal_lem_20 e))).congr fun K _ => ?_⟩
  simp only [matrix_eq_lem_2252, mul_add, mul_sub, sub_mul, mul_assoc, ha', hb', mul_one]; abel
theorem matrix_linear_eq_lem_4302 {G : ℕ} {u u' : ℕ → AbelianHeightsNs14 G ℤ} {α β : AbelianHeightsNs14 G ℚ} (h : CoreArithmeticNs2200 u u' α β) :
    CoreArithmeticNs3798 fun K => polynomial_rings_eq_of_matrix_lem_166 (u' K) * coeff_deg_sum_mem_lem α - coeff_deg_sum_mem_lem β * polynomial_rings_eq_of_matrix_lem_166 (u K) := by
  obtain ⟨D, A, B, hD, a, b, c⟩ := h
  refine ((CoreArithmeticNs4000.witt_subspace_exists_lem_34 c).core_arithmetic_eq_lem_300 hD).congr fun K _ => ?_
  rw [CoreArithmeticNs4000.matrix_mem_lem_22, CoreArithmeticNs4000.matrix_mem_lem_22, show witt_subspace_eq_lem_2366 A = (D : ℂ) • coeff_deg_sum_mem_lem α from (matrix_eq_lem_1250 A).symm.trans ((congrArg coeff_deg_sum_mem_lem a).trans (matrix_eq_lem_1030 _ _)),
    show witt_subspace_eq_lem_2366 B = (D : ℂ) • coeff_deg_sum_mem_lem β from (matrix_eq_lem_1250 B).symm.trans ((congrArg coeff_deg_sum_mem_lem b).trans (matrix_eq_lem_1030 _ _)), mul_smul_comm,
    smul_mul_assoc, ← smul_sub, inv_smul_smul₀ (by exact_mod_cast hD.ne')]; rfl
def deriv_sum_eq_of_coeff_lem (𝔥 : Lie g) : Submodule ℚ (AbelianHeightsNs14 g ℚ) := Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = A * B - B * A}
theorem schemes_curves_le_lem_428 {𝔥 : Lie g} {a : AbelianHeightsNs14 g ℚ} (h : a ∈ deriv_sum_eq_of_coeff_lem 𝔥) : a ∈ 𝔥 :=
  (Submodule.span_le (p := 𝔥.toSubmodule)).2 (by rintro _ ⟨A, a, B, b, rfl⟩; exact 𝔥.lie_mem a b) h
theorem matrix_linear_mem_lem_1510 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) {𝒯 : Set (AbelianHeightsNs14 g ℚ)} (h : ∀ X ∈ 𝒯, artinGaloisDef_132 τ * toR X = toR X * artinGaloisDef_132 τ) :
    ∀ a ∈ MatrixLinearNs2372.submoduleDef_14 τ, ∀ X ∈ 𝒯, a * X = X * a := fun a ha =>
  let ⟨𝔷, p, q⟩ := (core_arithmetic_le_lem_2090 g).2.2.2.1 𝒯
  (p a).1 (((core_arithmetic_le_lem_2090 g).2.2.2.2 τ hτ).2 𝔷 ((q _).2 h) ha)
theorem matrix_linear_eq_lem_3790 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_3346 : PolynomialRingsNs1912) (matrix_linear_eq_lem_266 : MatrixLinearNs1854.CombinatoricsGraphNs1000) (val_lt_lem_128 : IsFinrankExistsPred106) {τ τ' : ArtinGaloisNs1088 g} {u : ℕ → AbelianHeightsNs14 g ℤ} (m : SchemesCurvesNs244 σ τ τ' u) :
    TensorLiouvilleNs180 (fun K => polynomial_rings_eq_of_matrix_lem_166 (u K)) (deriv_sum_eq_of_coeff_lem (MatrixLinearNs2372.submoduleDef_14 τ)) (deriv_sum_eq_of_coeff_lem (MatrixLinearNs2372.submoduleDef_14 τ')) := fun A hA => by
  obtain ⟨-, -, ⟨𝔩, H⟩, h, -⟩ := matrix_linear_eq_lem_266 g τ m.src
  obtain ⟨h_step_hyp_27536, t', c, -, -, le, -⟩ := (val_lt_lem_128 g σ τ τ' u m).2 𝔩 H.1
  obtain ⟨A', a, b⟩ := prod_eq_lem_326 (U := 𝔩.toSubmodule) (U' := h_step_hyp_27536.toSubmodule) c A ((Submodule.span_le (p := 𝔩.toSubmodule)).2 (by
    rintro _ ⟨X, x, Y, y, rfl⟩
    obtain ⟨X', x1, core_arithmetic_le_lem_5742⟩ := h 𝔩 H X x
    obtain ⟨Y', core_arithmetic_le_lem_1694, y2⟩ := h 𝔩 H Y y
    have e1 := matrix_linear_mem_lem_1510 core_arithmetic_le_lem_2090 m.src (𝒯 := {X - X'}) (by simpa using core_arithmetic_le_lem_5742) Y y _ rfl
    have e2 := matrix_linear_mem_lem_1510 core_arithmetic_le_lem_2090 m.src (𝒯 := {Y - Y'}) (by simpa using y2) X' (H.2.1 x1) _ rfl
    rw [show X * Y - Y * X = X' * Y' - Y' * X' by linear_combination (norm := noncomm_ring) e2 - e1]
    exact 𝔩.lie_mem x1 core_arithmetic_le_lem_1694) hA)
  refine ⟨A', fun K => Submodule.span_mono ?_ (((val_fld_3346 g h_step_hyp_27536 τ').2 t').2.1 _ (a K)), b⟩
  rintro _ ⟨X, x, Y, y, e⟩
  exact ⟨X, le H.2.1 x, Y, le H.2.1 y, e⟩
variable {𝔥 : Lie g} {B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)} {L₀ 𝔲 : Sub r}
theorem matrix_linear_iff_lem_14 (m1 : IsMatrixLinearIffPred110) (t : CoreArithmeticNs1322 𝔥 B L₀) {c a v S} : linearRecurrenceDef c a v S ∈ mk true 𝔥 B L₀ ↔ a ∈ 𝔥 ∧ v ∈ B ∧ S ∈ L₀ := by
  rw [((m1 g r).2.2.2 true 𝔥 B L₀ t).1]
  refine ⟨fun ⟨c', _, a', x, v', y, S', z, e⟩ => ?_, fun ⟨x, y, z⟩ => ⟨c, by simp, a, x, v, y, S, z, rfl⟩⟩
  obtain ⟨-, rfl, rfl, rfl⟩ := ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.1.1 e
  exact ⟨x, y, z⟩
theorem matrix_linear_iff_lem_792 (m1 : IsMatrixLinearIffPred110) (t : CoreArithmeticNs1322 𝔥 B L₀) {A} :
    A ∈ matrix_linear_prop_of_matrix_lem (mk true 𝔥 B L₀) ↔ ∃ c, ∃ a ∈ deriv_sum_eq_of_coeff_lem 𝔥, ∃ v ∈ B, ∃ S ∈ L₀, A = linearRecurrenceDef c a v S := by
  have p : ∀ c a (v : MatrixLinearNs2262 g r ℚ) S, artin_galois_mem_lem_1100 (linearRecurrenceDef c a v S) = a := fun c a v S => ((m1 g r).1 ℚ c c 0 a a v v S S).2.2.1
  have q : ∀ c c' a a' (v v' : MatrixLinearNs2262 g r ℚ) S S', a ∈ 𝔥 → a' ∈ 𝔥 →
      artin_galois_mem_lem_1100 (linearRecurrenceDef c a v S * linearRecurrenceDef c' a' v' S' - linearRecurrenceDef c' a' v' S' * linearRecurrenceDef c a v S) = a * a' - a' * a := fun c c' a a' v v' S S' x y => by
    rw [((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2 (t.1 a x) (t.1 a' y), p]
  have h := ((m1 g r).2.2.2 true 𝔥 B L₀ t).1
  have e : {C | ∃ A ∈ mk true 𝔥 B L₀, ∃ A' ∈ mk true 𝔥 B L₀, C = artin_galois_mem_lem_1100 (A * A' - A' * A)} =
      {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = A * B - B * A} := by
    refine Set.ext fun C => ⟨fun ⟨X, x, Y, y, e⟩ => ?_, fun ⟨a, x, b, y, e⟩ => ⟨linearRecurrenceDef 0 a 0 0,
      (matrix_linear_iff_lem_14 m1 t).2 ⟨x, zero_mem _, zero_mem _⟩, linearRecurrenceDef 0 b 0 0, (matrix_linear_iff_lem_14 m1 t).2 ⟨y, zero_mem _, zero_mem _⟩,
      e.trans (q _ _ _ _ _ _ _ _ x y).symm⟩⟩
    obtain ⟨c, -, a, x', v, -, S, -, rfl⟩ := (h X).1 x
    obtain ⟨c', -, a', y', v', -, S', -, rfl⟩ := (h Y).1 y
    exact ⟨a, x', a', y', e.trans (q _ _ _ _ _ _ _ _ x' y')⟩
  rw [matrix_linear_prop_of_matrix_lem, e]
  refine ⟨fun ⟨x, y⟩ => ?_, ?_⟩
  · obtain ⟨c, -, a, -, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩ := (h A).1 x
    exact ⟨c, a, p c a v S ▸ y, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩
  · rintro ⟨c, a, x, v, y, S, z, rfl⟩
    exact ⟨(matrix_linear_iff_lem_14 m1 t).2 ⟨schemes_curves_le_lem_428 x, y, z⟩, (p c a v S).symm ▸ x⟩
def PolynomialRingsNs1658 (𝔲 : Sub r) (T : ArtinGaloisNs1088 (g + r)) (B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) (L₀ : Sub r) : Prop :=
  CoreArithmeticNs1322 (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) B L₀ ∧ 𝔲 ≤ L₀ ∧ polynomial_rings_eq_lem_2610 T ∈ submoduleMatrixSubmoduleDef ℝ B ∧ matrixLinearDef_1370 T ∈ submoduleMatrixSubmoduleDef ℂ L₀
theorem artin_galois_iff_lem_486 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (m1 : IsMatrixLinearIffPred110) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_4138 : IsMatrixLinearIffPred74) (hT : T ∈ absDef_574 g r) (s : PolynomialRingsNs1658 𝔲 T B L₀) :
    tensorLiouvilleDef_70 𝔲 T ≤ mk true (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) B L₀ ∧ 2 * finrankDef_12 (mk true (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) B L₀) T =
      2 * sd (tau_2 T) + Module.finrank ℚ B + 2 * Module.finrank ℚ L₀ := by
  have a := ((val_fld_4138 g r T hT).2.1 _ B L₀ s.1).1.2 ⟨((core_arithmetic_le_lem_2090 g).2.2.2.2 _ hT.2).1, s.2.2⟩
  obtain ⟨-, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ B L₀ s.1
  refine ⟨sup_le (((val_fld_5106 g r).2.2 T hT).2.1 _ a.2.2) fun A hA => ?_, ?_⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (matrix_linear_iff_lem_14 m1 s.1).2 ⟨zero_mem _, zero_mem _, s.2.1 hS⟩
  · have := (((val_fld_4138 g r T hT).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _
      ((matrix_linear_iff_lem_14 m1 s.1).2 ⟨zero_mem _, zero_mem _, zero_mem _⟩))).2.2.2 (((val_fld_5106 g r).2.2 T hT).2.2.1 _ a).1).2.2
    rwa [e0, e1, e2] at this
theorem combinatoricsGraphDef (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (m1 : IsMatrixLinearIffPred110) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_4138 : IsMatrixLinearIffPred74) (hT : T ∈ absDef_574 g r) (hu : ∀ S ∈ 𝔲, S.IsSymm)
    (w : IsConvexMeasureLtPred g r ∈ submoduleDef_14 T) : ∃ B L₀, PolynomialRingsNs1658 𝔲 T B L₀ ∧ tensorLiouvilleDef_70 𝔲 T = mk true (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) B L₀ := by
  have a := (((val_fld_5106 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  have w' : IsConvexMeasureLtPred g r ∈ tensorLiouvilleDef_70 𝔲 T := (le_sup_left : submoduleDef_14 T ≤ tensorLiouvilleDef_70 𝔲 T) w
  obtain ⟨t, -, e, -⟩ := (val_fld_4138 g r T hT).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _ w')
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ((val_fld_4138 g r T hT).2.1 _ _ _ t).1.1 (e w' ▸ a)
  have le := ((core_arithmetic_le_lem_2090 g).2.2.2.2 _ mvpoly_poly_eq_lem_1986.1).2 _ mvpoly_poly_eq_lem_1986.2.2
  have s : PolynomialRingsNs1658 𝔲 T (submoduleAbsDef_2 (tensorLiouvilleDef_70 𝔲 T)) (core_arithmetic_eq_lem_192 (tensorLiouvilleDef_70 𝔲 T)) := ⟨⟨fun A h => t.1 A (le h), t.2.1, fun x h => t.2.2.1 x (le h), t.2.2.2⟩,
    fun S h => Submodule.subset_span ((le_sup_right : subsetEqualIndicator g 𝔲 ≤ tensorLiouvilleDef_70 𝔲 T) (((m1 g r).2.2.1 𝔲 _).2 ⟨S, h, rfl⟩)), polynomial_rings_eq_lem_4406⟩
  refine ⟨_, _, s, le_antisymm (artin_galois_iff_lem_486 core_arithmetic_le_lem_2090 m1 val_fld_5106 val_fld_4138 hT s).1 fun A h => (e w').ge ?_⟩
  obtain ⟨c, -, x, hx, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩ := (((m1 g r).2.2.2 true _ _ _ s.1).1 A).1 h
  exact (matrix_linear_iff_lem_14 m1 t).2 ⟨le hx, core_arithmetic_eq_lem_15176, hS⟩
theorem matrix_linear_eq_lem_2436 (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (b : MatrixLinearNs2262 g r ℚ) {c : MatrixLinearNs1734 r ℚ} (hc : c.IsSymm) : IsMatrixLinearMemPred2 (combinatorics_graph_eq_lem_20 1 b c) :=
  (((log_sum_prod_exists_lem g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
theorem det_eq_lem_210 {α : AbelianHeightsNs14 (g + r) ℚ} (h : IsMatrixLinearMemPred2 α) : α⁻¹ * α = 1 ∧ α * α⁻¹ = 1 :=
  ⟨nonsing_inv_mul _ (SymplecticGroup.symplectic_det h.1), mul_nonsing_inv _ (SymplecticGroup.symplectic_det h.1)⟩
theorem matrix_linear_eq_lem_12478 (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (b : MatrixLinearNs2262 g r ℚ) (c : MatrixLinearNs1734 r ℚ) (t : ℚ) {a : AbelianHeightsNs14 g ℚ} (ha : PolynomialRingsNs660 a) (v S) : combinatorics_graph_eq_lem_20 1 b c * linearRecurrenceDef t a v S =
    linearRecurrenceDef t a (v - a * b + t • b) (S + matrixLinearDef_962 b v - (2 : ℚ)⁻¹ • matrixLinearDef_962 b (a * b) + (2 * t) • c) * combinatorics_graph_eq_lem_20 1 b c := by
  simpa only [inv_one, one_mul, mul_one, Matrix.one_mul] using (((log_sum_prod_exists_lem g r).1 ℚ).2.2 1 (one_mem _) b c).2.2 t a v S ha
theorem coreArithmeticDef_8 (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74)
    (hT : T ∈ absDef_574 g r) (hu : ∀ S ∈ 𝔲, S.IsSymm) (s : PolynomialRingsNs1658 𝔲 T B L₀)
    (h : finrankDef_12 (mk true (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) B L₀) T ≤ finrankDef_12 (tensorLiouvilleDef_70 𝔲 T) T) : tensorLiouvilleDef_70 𝔲 T = mk true (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) B L₀ := by
  obtain ⟨b, c, hc, w⟩ := (val_fld_4138 g r T hT).1
  obtain ⟨a1, a2, -⟩ := matrix_linear_eq_lem_11750 sqrtNormIntegralDef abelian_heights_eq_lem_2914 hT (one_mem _) b hc
  rw [((sqrtNormIntegralDef g).2.2.1 _).1] at a2
  obtain ⟨B₁, L₁, s₁, e⟩ := combinatoricsGraphDef core_arithmetic_le_lem_2090 m1 val_fld_5106 val_fld_4138 a1 hu w
  obtain ⟨-, -, c1, c2⟩ := val_fld_2816 g r _ (matrix_linear_eq_lem_2436 log_sum_prod_exists_lem b hc)
  obtain ⟨d1, d2⟩ := artin_galois_iff_lem_486 core_arithmetic_le_lem_2090 m1 val_fld_5106 val_fld_4138 hT s
  have d3 := (artin_galois_iff_lem_486 core_arithmetic_le_lem_2090 m1 val_fld_5106 val_fld_4138 a1 s₁).2
  rw [← e, ((c2 _ _ (c1 𝔲 T hT)).2.2 T hT).2.2.2, a2] at d3
  have f : ∀ v ∈ B₁, ∀ S ∈ L₁, v ∈ B ∧ S - matrixLinearDef_962 b v ∈ L₀ := fun v core_arithmetic_eq_lem_15176 S hS => ((matrix_linear_iff_lem_14 m1 s.1 (c := 0) (a := 0)).1
    (d1 ((c1 𝔲 T hT _).2 (by
      rw [matrix_linear_eq_lem_12478 log_sum_prod_exists_lem b c 0 (by simp [PolynomialRingsNs660]), mul_assoc, (det_eq_lem_210 (matrix_linear_eq_lem_2436 log_sum_prod_exists_lem b hc)).2, mul_one, e]
      exact (matrix_linear_iff_lem_14 m1 s₁.1).2 ⟨zero_mem _, by simpa using core_arithmetic_eq_lem_15176, by simpa [matrixLinearDef_962] using hS⟩)))).2
  have f1 : B₁ ≤ B := fun v core_arithmetic_eq_lem_15176 => (f v core_arithmetic_eq_lem_15176 0 (zero_mem _)).1
  have f2 : L₁ ≤ L₀ := fun S hS => by simpa [matrixLinearDef_962] using (f 0 (zero_mem _) S hS).2
  have r1 := Submodule.finrank_mono f1
  have r2 := Submodule.finrank_mono f2
  rw [Submodule.eq_of_le_of_finrank_le f1 (by omega), Submodule.eq_of_le_of_finrank_le f2 (by omega), a2] at e
  have := ((complex_analytic_eq_lem_634 _ _ (matrix_linear_eq_lem_2436 log_sum_prod_exists_lem b hc).1).2.2 _ _ (c1 𝔲 T hT)).1
  rw [e] at this
  exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le d1 this.le)

end OptimalSubvarieties.G
