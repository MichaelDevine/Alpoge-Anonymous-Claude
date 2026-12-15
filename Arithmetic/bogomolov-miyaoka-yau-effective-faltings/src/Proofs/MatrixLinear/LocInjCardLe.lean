import Proofs.CoreArithmetic.ParshinAbsExistsPred42
import Proofs.MatrixLinear.LocDetEqMatrix

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem inj_card_le_of_sum_lem (artin_galois_le_lem_818 : MatrixDetInjStruct) {k ι J : Type} [Field k] [Fintype ι] [Fintype J] (β : Valuation k ℝ≥0)
    (A : ι → J → k) (B : J → ι → k) (κ : k) (hA : ∀ i j, β (A i j) ≤ 1) (hB : ∀ j i, β (B j i) ≤ 1)
    (h : ∀ i i', β (∑ j, A i j * B j i' - if i = i' then κ else 0) < β κ) :
    ∃ σ : ι → J, Function.Injective σ ∧ ∀ i, β κ ^ Fintype.card ι ≤ β (B (σ i) i) := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨isEmptyElim, Function.injective_of_subsingleton _, isEmptyElim⟩
  have linear_recurrence_eq_lem_486 : 0 < β κ := zero_le.trans_lt (h i₀ i₀)
  have linear_recurrence_eq_lem_476 : κ ≠ 0 := (map_ne_zero _).mp linear_recurrence_eq_lem_486.ne'
  have d1 := MatrixLinearNs1418.det_eq_of_matrix_lem_174 β (κ⁻¹ • (Matrix.of A * Matrix.of B)) fun i i' => by
    have : (κ⁻¹ • (Matrix.of A * Matrix.of B)) i i' - (if i = i' then 1 else 0) =
        (∑ j, A i j * B j i' - if i = i' then κ else 0) / κ := by
      split_ifs <;> simp [Matrix.mul_apply, field]
    rw [this, map_div₀, div_lt_one linear_recurrence_eq_lem_486]
    exact h i i'
  rw [Matrix.det_smul, map_mul, map_pow, map_inv₀, inv_pow, inv_mul_eq_one₀ (pow_pos linear_recurrence_eq_lem_486 _).ne'] at d1
  obtain ⟨σ, s1, s2⟩ := artin_galois_le_lem_818 k ι J β (.of A) (.of B) hA ((map_ne_zero β).mp (d1 ▸ (pow_pos linear_recurrence_eq_lem_486 _).ne'))
  rw [← d1, Matrix.det_apply] at s2
  by_contra hc
  refine s2.not_gt (β.map_sum_lt (pow_pos linear_recurrence_eq_lem_486 _).ne' fun π _ => ?_)
  obtain ⟨i, hi⟩ := not_forall.mp fun h => hc ⟨σ ∘ π, s1.comp π.injective, h⟩
  have : β (∏ i, B (σ (π i)) i) < β κ ^ Fintype.card ι := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => hB _ _)).trans_lt (not_le.mp hi)
  rcases Int.units_eq_one_or π.sign with e | e <;> simpa [e] using this

section

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)
  {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (E : Finset S.CoreArithmeticNs3758)

structure MatrixLinearNs1084 (l : ℕ → S.CoreArithmeticNs3758 → F →ₗ[Ω] Ω) (c : S.CoreArithmeticNs3758 → Ω) (g : ℕ → S.CoreArithmeticNs3758 → F) : Prop where
  size : ∀ β ∈ E, c β ≠ 0 ∧ b (c β) = M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β)
  le : ∀ β ∈ E, ∀ n, ∀ φ ∈ core_arithmetic_mem_lem_4 X b n, b (l n β φ) ≤ 1
  iff : ∀ β ∈ E, ∀ n, ∀ φ ∈ core_arithmetic_mem_lem_4 X b n, ∀ e, b e ≤ 1 →
    (IsMatrixLinearExistsPred226 M β (φ * M.gen X β ^ n - algebraMap Ω F e) ↔ b (l n β φ - e) ≤ b (c β))
  mul : ∀ β ∈ E, ∀ n n', ∀ φ ∈ core_arithmetic_mem_lem_4 X b n, ∀ ψ ∈ core_arithmetic_mem_lem_4 X b n', b (l (n + n') β (φ * ψ) - l n β φ * l n' β ψ) ≤ b (c β)
  dual : ∀ β ∈ E, ∀ n ≥ 2, g n β ∈ core_arithmetic_mem_lem_4 X b n ∧ ∀ β' ∈ E, b (l n β' (g n β) - if β' = β then 1 else 0) ≤ b (c β')

variable {X b M E} {l : ℕ → S.CoreArithmeticNs3758 → F →ₗ[Ω] Ω} {c : S.CoreArithmeticNs3758 → Ω} {g : ℕ → S.CoreArithmeticNs3758 → F}

omit [Algebra L Ω] in
theorem MatrixLinearNs1084.split (h : MatrixLinearNs1084 X b M E l c g) {n : ℕ} (hn : 2 ≤ n) (hb : polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (core_arithmetic_mem_lem_4 X b n) ⊆ core_arithmetic_mem_lem_4 X b n)
    {P : Finset S.CoreArithmeticNs3758} (hP : P ⊆ E) (e : S.CoreArithmeticNs3758 → Ω) (he : ∀ β ∈ P, b (e β) ≤ 1) {φ : F} (hφ : φ ∈ core_arithmetic_mem_lem_4 X b n) :
    φ - ∑ β ∈ P, e β • g n β ∈ core_arithmetic_mem_lem_4 X b n ∧ ∀ β' ∈ E, b (l n β' φ - if β' ∈ P then e β' else 0) ≤ b (c β') →
      IsMatrixLinearExistsPred226 M β' ((φ - ∑ β ∈ P, e β • g n β) * M.gen X β' ^ n) := by
  have m : φ - ∑ β ∈ P, e β • g n β ∈ core_arithmetic_mem_lem_4 X b n := hb (by
    rw [sub_eq_add_neg, ← neg_one_smul Ω]
    exact combinatorics_graph_eq_lem_6112 (submodule_mem_lem_82 hφ) (convex_measure_eq_of_zmod_lem_578 (by simp) (sum_mem_lem_1400 _ _ fun β hβ =>
      convex_measure_eq_of_zmod_lem_578 (he β hβ) (submodule_mem_lem_82 (h.dual β (hP hβ) n hn).1))))
  refine ⟨m, fun β' h' h1 => ?_⟩
  have := (h.iff β' h' n _ m 0 (by simp)).mpr (by
    have : l n β' (φ - ∑ β ∈ P, e β • g n β) - 0 = (l n β' φ - if β' ∈ P then e β' else 0) -
        ∑ β ∈ P, e β * (l n β' (g n β) - if β' = β then 1 else 0) := by
      simp [mul_sub]
    rw [this]
    refine b.map_sub_le h1 (b.map_sum_le fun β hβ => ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left' (he β hβ)).trans ((h.dual β (hP hβ) n hn).2 β' h'))
  simpa using this

end

def IsMatrixLinearExistsPred210 : Prop := IsMatrixLinearPropPred62 fun _ _ _ _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ E, MatrixLinearNs2836 S E → ∃ l c g, MatrixLinearNs1084 X b M E l c g

theorem artin_galois_eq_lem_4804 (T : PolynomialRingsNs54) (hb : WittSubspaceNormsNs4) (hI : ArtinGaloisNs6) (hm : ArtinGaloisNs2264) (hx : PolynomialRingsNs34) : IsMatrixLinearExistsPred210 := by
  intro L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS E hE
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have matrixLinearDef_486 := hb L Ω F t₀ hB X b S M hM.pre
  have id := hI L Ω F t₀ hB X b S M hM.pre
  have nd : ∀ β ∈ E, β ∈ S.convexMeasureDef_14 := fun β h => (Finset.mem_filter.mp (hE.1 h)).1
  choose! l l1 sqrtNormIntegralDef using hm L Ω F t₀ hB X b S M hM.pre
  choose c hc using fun β : S.CoreArithmeticNs3758 => hM.group (S.matrix_linear_eq_lem_3368 β).1 (M.par β)
  choose! g g1 g2 using fun n hn => hx L Ω F t₀ hB hg X b S M hM hS n hn E hE
  have core_arithmetic_le_lem_1308 : ∀ β ∈ E, ∀ e, l β (algebraMap Ω F e) = e := fun β h e => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, l1 β (nd β h), smul_eq_mul, mul_one]
  have core_arithmetic_le_lem_2090 : ∀ β ∈ E, ∀ a ∈ M.CoreArithmeticNs16 β, b.1 (l β a) ≤ 1 := fun β hβ a h => by
    simpa using b.1.map_add_le (sqrtNormIntegralDef β (nd β hβ) a h).1.le (b.artin_galois_exists_lem_4 (M.ev β a))
  have core_arithmetic_le_lem_6338 : ∀ β ∈ E, ∀ a ∈ M.CoreArithmeticNs16 β, ∀ e, b.1 e ≤ 1 → (IsMatrixLinearExistsPred226 M β (a - algebraMap Ω F e) ↔ b.1 (l β a - e) ≤ b.1 (c β)) :=
    fun β hβ a h e he => by
      rw [(sqrtNormIntegralDef β (nd β hβ) _ ((M.ring hC β).sub_mem h (M.core_arithmetic_mem_lem_1034 hC hM.toCoreArithmeticNs1792 β he))).2, map_sub, core_arithmetic_le_lem_1308 β hβ, hc]
  refine ⟨fun n β => l β ∘ₗ LinearMap.mulRight Ω (M.gen X β ^ n), c, g, fun β _ => ⟨fun h => ?_, (hc β).symm⟩,
    fun β h n φ hφ => core_arithmetic_le_lem_2090 β h _ (((matrixLinearDef_486 n).1 φ).mp hφ β), fun β h n φ hφ => core_arithmetic_le_lem_6338 β h _ (((matrixLinearDef_486 n).1 φ).mp hφ β),
    fun β h n n' φ hφ ψ hψ => ?_, fun β h n hn => ⟨g1 n hn β h, fun β' h' => ?_⟩⟩
  · have := hc β
    rw [h, map_zero, map_eq_zero] at this
    simpa [this] using (T.loc.coord L Ω F t₀ hB X b S M hM.pre β).2.2.1
  · have m := ((matrixLinearDef_486 n).1 φ).mp hφ β
    have m' := ((matrixLinearDef_486 n').1 ψ).mp hψ β
    refine (core_arithmetic_le_lem_6338 β h _ (((matrixLinearDef_486 _).1 _).mp ((matrixLinearDef_486 n).2.2.2 n' ⟨φ, hφ, ψ, hψ, rfl⟩) β) _
      (by simpa using mul_le_one' (core_arithmetic_le_lem_2090 β h _ m) (core_arithmetic_le_lem_2090 β h _ m'))).mp ?_
    convert (id β).2.2.1 _ _ ((id β).2.2.2.1 _ m _ ((core_arithmetic_le_lem_6338 β h _ m' _ (core_arithmetic_le_lem_2090 β h _ m')).mpr (by simp)))
      ((id β).2.2.2.1 _ (M.core_arithmetic_mem_lem_1034 hC hM.toCoreArithmeticNs1792 β (core_arithmetic_le_lem_2090 β h _ m')) _ ((core_arithmetic_le_lem_6338 β h _ m _ (core_arithmetic_le_lem_2090 β h _ m)).mpr (by simp)))
      using 1
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, map_mul]
    ring
  · refine (core_arithmetic_le_lem_6338 β' h' _ (((matrixLinearDef_486 n).1 _).mp (g1 n hn β h) β') _ (by split_ifs <;> simp)).mp ?_
    simpa [apply_ite (algebraMap Ω F)] using g2 n hn β h β' h'

end Arithmetic2.Parshin.Loc
