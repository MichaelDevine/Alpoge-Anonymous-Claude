import Proofs.AbelianHeights.CombinatoricsGraphNs334Sum510Part2
import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44Part2

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def detMatrixDef (Ω : Matrix ν ν ℂ) (A : Option ν → MatrixStruct42 ν) : ℂ :=
  (of fun i j => matrixSumMatrixDef_26 Ω (A i) j).det

def CoreArithmeticNs22 (n : ℕ) (a a' : MatrixStruct42 ν) : Prop := ∃ l, a - a' = core_arithmetic_eq_lem_118 n l

noncomputable def matrixDetAbsDef (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive CoreArithmeticNs24 : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : CoreArithmeticNs24 Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) :
      CoreArithmeticNs24 Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : CoreArithmeticNs24 Ω (matrixDetAbsDef i Ω)

structure CombinatoricsGraphNs704 (ν : Type) where
  map : MatrixStruct42 ν ≃ MatrixStruct42 ν
  phase : MatrixStruct42 ν → ℂ
  prop_fld_1958 : ∀ n a a', CoreArithmeticNs22 n (map a) (map a') ↔ CoreArithmeticNs22 n a a'
  map_zero : CoreArithmeticNs22 2 (map 0) 0
  matrix_norm_ne_zero_lem : ∀ a, ‖phase a‖ = 1
  combinatorics_graph_eq_lem_258 : ∀ M l, Even M → phase (core_arithmetic_eq_lem_118 M l) ^ (4 * M) = 1

def CombinatoricsGraphNs704.CoreArithmeticNs3616 (γ : CombinatoricsGraphNs704 ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, matrixDef_518 Ω a = c * γ.phase a * matrixDef_518 Ω' (γ.map a)) ∧ ∀ A, detMatrixDef Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * detMatrixDef Ω' fun i => γ.map (A i)) ^ 4

def CombinatoricsGraphNs704.CoreArithmeticNs44 (γ : CombinatoricsGraphNs704 ν) : Prop :=
  (∀ Ω, ComplexAnalyticNs12 Ω → ∃ Ω', ComplexAnalyticNs12 Ω' ∧ γ.CoreArithmeticNs3616 Ω Ω') ∧ ∀ Ω', ComplexAnalyticNs12 Ω' →
    ∃ Ω, ComplexAnalyticNs12 Ω ∧ γ.CoreArithmeticNs3616 Ω Ω'

def MatrixLinearNs242 (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop :=
  ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def matrixSumDef (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure CombinatoricsGraphNs850 (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  absDef_314 : ∀ Ω ∈ F, ComplexAnalyticNs12 Ω
  reduce : ∀ Ω, ComplexAnalyticNs12 Ω → ∃ Ω' ∈ F, Relation.ReflTransGen CoreArithmeticNs24 Ω Ω'
  val_fld_1818 : ∀ Ω ∈ F, MatrixLinearNs242 (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, ComplexAnalyticNs12 Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r →
    Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : CoreArithmeticStruct10 ν N, 1 / 2 ≤ ‖matrixDef_518 Ω (matrixDef_680 b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → CoreArithmeticStruct10 ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖detMatrixDef Ω fun i =>
      a + matrixDef_680 (I i)‖) ∧
      ∃ q, CoreArithmeticNs22 4 q 0 ∧ ∀ a, CoreArithmeticNs22 2 a q → ‖matrixDef_518 Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  deriv_eq_zero_fld : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : CoreArithmeticStruct10 ν N, HasDerivAt (fun t : ℂ => matrixDef_518 (Ω + t • Z) (matrixDef_680 b))
      (c * matrixDef_518 Ω (matrixDef_680 b)) 0) → Z = 0

end

def IsMatrixEqPred60 : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), ComplexAnalyticNs12 Ω → ∀ a,
  matrixSumMatrixDef_26 Ω a none = matrixDef_518 Ω a ∧
  ∀ m j, matrixSumMatrixDef_26 Ω (a + wittSubspaceDef_170 m) j = wittSubspaceDef_304 (wittSubspaceDef_82 a (wittSubspaceDef_170 m) +
    (m.1 ⬝ᵥ m.2 : ℤ)) * matrixSumMatrixDef_26 Ω a j

def IsMatrixExistsPred22 : Prop :=
  ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), ComplexAnalyticNs12 Ω → Relation.ReflTransGen CoreArithmeticNs24 Ω Ω' →
  ∃ γ : CombinatoricsGraphNs704 (Fin g), γ.CoreArithmeticNs44 ∧ γ.CoreArithmeticNs3616 Ω Ω'

def IsMatrixExistsPred220 : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), ComplexAnalyticNs12 Ω → ∀ q, ∃ a, CoreArithmeticNs22 2 a q ∧
  matrixDef_518 Ω a ≠ 0

def MatrixLinearNs112 : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), CombinatoricsGraphNs850 (N g) (R g) F

def IsMatrixNormNeZeroPred : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → MatrixLinearNs242 (1 / R) Ω →
  ∀ a j, ‖matrixSumMatrixDef_26 Ω a j‖ ≤ (10 * R) ^ (g + 1)

def IsAbsEqPred42 : Prop := ∀ (g M : ℕ) (b : CoreArithmeticStruct10 (Fin g) M) (j : Option (Fin g)),
  CombinatoricsGraphNs334.CombinatoricsGraphNs868 {ξ | ComplexAnalyticNs12 (matrixSumDef M ξ)} (2 * g + 2) fun ξ =>
    j.elim 1 (fun _ => (M : ℂ)) * matrixSumMatrixDef_26 (matrixSumDef M ξ) (matrixDef_680 b) j

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g M : ℕ} {ξ : Sym2 (Fin g) → ℂ}

theorem matrix_lt_lem_158 (ξ v : Sym2 (Fin g) → ℂ) (t : ℂ) :
    matrixSumDef M (ξ + t • v) = matrixSumDef M ξ + t • matrixSumDef M v := by
  ext i j
  simp only [matrixSumDef, of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs <;> ring

theorem matrix_linear_eq_lem_8514 (ξ : Sym2 (Fin g) → ℂ) : (matrixSumDef M ξ).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  by_cases h : i = j
  · rw [h]
  · simp only [matrixSumDef, of_apply, ite_eq_right h, ite_eq_right (Ne.symm h), Sym2.eq_swap (a := j)]

private noncomputable def matrixLinearDef_86 (g M : ℕ) :
    (Sym2 (Fin g) → ℂ) →ₗ[ℂ] Matrix (Fin g) (Fin g) ℂ where
  toFun := matrixSumDef M
  map_add' ξ v := by simpa using matrix_lt_lem_158 ξ v 1
  map_smul' t v := by
    have h0 : matrixSumDef M (0 : Sym2 (Fin g) → ℂ) = 0 := by
      ext i j
      simp [matrixSumDef]
    simpa [h0] using matrix_lt_lem_158 (M := M) 0 v t

private theorem matrix_linear_ne_zero_lem_330 :
    ComplexAnalyticNs12 (matrixSumDef M ξ) ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < x ⬝ᵥ (matrixSumDef M ξ).map Complex.im *ᵥ x := by
  refine ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨matrix_linear_eq_lem_8514 ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa using h x hx
  exact isHermitian_iff_isSymm.2 ((matrix_linear_eq_lem_8514 ξ).map _)

private theorem sum_eq_lem_892 (t : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (matrixSumDef M fun j => ξ j + t).map Complex.im *ᵥ x = x ⬝ᵥ (matrixSumDef M ξ).map Complex.im *ᵥ x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x))) := by
  have e : (matrixSumDef M fun j => ξ j + t).map Complex.im = (matrixSumDef M ξ).map Complex.im +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 2) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [matrixSumDef, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, one_apply,
      smul_eq_mul, hM,
      Complex.im_ofReal_mul, Finset.sum_add_distrib]
    split_ifs
    · simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul,
    dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

theorem matrix_linear_ne_zero_lem_468 (hM : M ≠ 0) (h : matrixSumDef M ξ = 0) : ξ = 0 := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : ∀ i j, i ≠ j → ξ s(i, j) = 0 := fun i j hij => by
    simpa [matrixSumDef, hij, hM] using congrFun (congrFun h i) j
  funext e
  induction e using Sym2.ind with
  | h i j =>
    by_cases hij : i = j
    · subst hij
      have h2 := congrFun (congrFun h i) i
      simp only [matrixSumDef, of_apply, ite_true, Matrix.zero_apply] at h2
      rw [Finset.sum_eq_single i (fun k _ hk => h1 i k hk.symm) (by simp)] at h2
      have h3 := (mul_eq_zero.1 h2).resolve_left hM'
      rw [Pi.zero_apply]
      linear_combination h3 / 4
    · exact h1 i j hij

theorem matrix_linear_exists_of_matrix_lem_44 (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) :
    ∃ ξ, matrixSumDef M ξ = Ω := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  refine ⟨Sym2.lift ⟨fun i j => (if i = j then (Ω i i - ∑ k ∈ Finset.univ.erase i,
    Ω i k) / 4 else Ω i j) / M ^ 2,
    fun i j => ?_⟩, ?_⟩
  · by_cases hij : i = j
    · rw [hij]
    · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), h.apply i j]
  · ext i j
    simp only [matrixSumDef, of_apply, Sym2.lift_mk]
    by_cases hij : i = j
    · subst hij
      have e : ∑ k ∈ Finset.univ.erase i,
          (if i = k then (Ω i i - ∑ k ∈ Finset.univ.erase i, Ω i k) / 4 else Ω i k) / (M : ℂ) ^ 2 =
          (∑ k ∈ Finset.univ.erase i, Ω i k) / M ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk).symm]
      rw [← Finset.add_sum_erase Finset.univ (fun k => (if i = k then _ else Ω i k) / (M : ℂ) ^ 2)
        (Finset.mem_univ i), e]
      simp only [ite_true]
      field_simp
      ring
    · simp only [ite_eq_right hij]
      field_simp
      ring

theorem cont_abs_eq_lem_4 : IsOpen {ξ : Sym2 (Fin g) → ℂ | ComplexAnalyticNs12 (matrixSumDef M ξ)} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) =>
    z.2 ⬝ᵥ (matrixSumDef M z.1).map Complex.im *ᵥ z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) => matrixSumDef M z.1 :=
      (matrixLinearDef_86 g M).continuous_of_finiteDimensional.comp continuous_fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec
      continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < x ⬝ᵥ (matrixSumDef M η).map Complex.im *ᵥ x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (matrix_linear_ne_zero_lem_330.1 h x (by rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine matrix_linear_ne_zero_lem_330.2 fun x hx => ?_
  have abelianHeightsDef_526 : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left abelianHeightsDef_526).1 ((mul_pos_iff_of_pos_left abelianHeightsDef_526).1 h3)

theorem convex_abs_eq_lem_2 :
    IsPreconnected {ξ : Sym2 (Fin g) → ℂ | ComplexAnalyticNs12 (matrixSumDef M ξ)} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => matrix_linear_ne_zero_lem_330.2 fun x hx => ?_
  have e : (matrixSumDef M (a • ξ + b • η)).map Complex.im =
      a • (matrixSumDef M ξ).map Complex.im + b • (matrixSumDef M η).map Complex.im := by
    have e1 : matrixSumDef M (a • ξ + b • η) = (a : ℂ) • matrixSumDef M ξ + (b : ℂ) • matrixSumDef M η := by
      have := (matrixLinearDef_86 g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (matrix_linear_ne_zero_lem_330.1 hξ x hx) (matrix_linear_ne_zero_lem_330.1 hη x hx) ha hb hab

theorem compact_abs_mem_of_matrix_lem (hM : M ≠ 0) {K : Set (Matrix (Fin g) (Fin g) ℂ)}
    (hK : IsCompact K) :
    IsCompact {ξ : Sym2 (Fin g) → ℂ | matrixSumDef M ξ ∈ K} := by
  exact ((matrixLinearDef_86 g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => matrix_linear_ne_zero_lem_468 hM h)).isCompact_preimage hK

theorem matrix_linear_le_lem_154 (h : ComplexAnalyticNs12 (matrixSumDef M ξ)) {t : ℂ} (ht : 0 ≤ t.im) :
    ComplexAnalyticNs12 (matrixSumDef M fun j => ξ j + t) := by
  refine matrix_linear_ne_zero_lem_330.2 fun x hx => ?_
  rw [sum_eq_lem_892]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (matrix_linear_ne_zero_lem_330.1 h x hx) (by positivity)

theorem MatrixLinearNs242.sumDef_8 {ε : ℝ} (hε : 0 < ε) (h : MatrixLinearNs242 ε (matrixSumDef M ξ)) :
    ComplexAnalyticNs12 (matrixSumDef M ξ) := by
  refine matrix_linear_ne_zero_lem_330.2 fun x hx => lt_of_lt_of_le (mul_pos hε ?_) (h x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem MatrixLinearNs242.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (2 * g + 2) * R ≤ B)
    (h : MatrixLinearNs242 (2 / R) (matrixSumDef M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : MatrixLinearNs242 (1 / R) (matrixSumDef M fun j => ξ j + t) := by
  intro x
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h3 : (M : ℝ) ^ 2 * (2 * g + 2) / B ≤ 1 / R := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) hR', one_mul]
      exact_mod_cast hB
  have h4 : (M : ℝ) ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x)) / B ≤ 1 / R * (x ⬝ᵥ x) :=
    calc _ ≤ (M : ℝ) ^ 2 * ((2 * g + 2) * (x ⬝ᵥ x)) / B := by
          gcongr
          linarith
      _ = (M : ℝ) ^ 2 * (2 * g + 2) / B * (x ⬝ᵥ x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 h1
  rw [sum_eq_lem_892, ht]
  have h5 := h x
  have e : (2 : ℝ) / R = 1 / R + 1 / R := by ring
  rw [e, add_mul] at h5
  rw [div_mul_eq_mul_div (-1 : ℝ), neg_one_mul, neg_div]
  linarith

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

abbrev MatrixStruct38 (g N M : ℕ) : Type :=
  CoreArithmeticStruct10 (Fin g) M ⊕ CoreArithmeticStruct10 (Fin g) M ⊕ (Option (Fin g) → CoreArithmeticStruct10 (Fin g) N) × CoreArithmeticStruct10
    (Fin g) M

variable {g : ℕ}

noncomputable def CombinatoricsGraphNs704.absProdMatrixDef (γ : CombinatoricsGraphNs704 (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (a : MatrixStruct42 (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * matrixSumMatrixDef_26 Ω (γ.map a) j

noncomputable def mvpolyPolyAbsDef (N M : ℕ) (a : MatrixStruct42 (Fin g)) (χ : CoreArithmeticStruct10 (Fin g) 2 →
    CoreArithmeticStruct10 (Fin g) M)
    (ρ : MatrixStruct42 (Fin g) → Option (Fin g) → ℂ) : MatrixStruct38 g N M → ℂ
  | .inl b => ρ (matrixDef_680 b) none ^ coreArithmeticDef_1726 g
  | .inr (.inl b) =>
    (∏ c, ρ (matrixDef_680 (χ c)) none) ^ 4 * ρ
      (matrixDef_680 b) none ^ ((g + 2) * coreArithmeticDef_640 g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a) * ρ
      (a + matrixDef_680 (I i)) j).det) ^ coreArithmeticDef_640 g * ρ (matrixDef_680 b) none

def PolynomialRingsNs452 {M : ℕ} (χ : CoreArithmeticStruct10 (Fin g) 2 → CoreArithmeticStruct10 (Fin g) M) : Prop :=
  ∀ q : MatrixStruct42 (Fin g), CoreArithmeticNs22 4 q 0 → ∃ c, CoreArithmeticNs22 2 (matrixDef_680 (χ c)) q

end CoreArithmeticNs2522

end
