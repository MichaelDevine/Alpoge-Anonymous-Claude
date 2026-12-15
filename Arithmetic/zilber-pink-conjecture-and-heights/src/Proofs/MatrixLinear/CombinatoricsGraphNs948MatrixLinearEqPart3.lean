import Mathlib
import Proofs.MatrixLinear.CombinatoricsGraphNs948MvpolyPoly1138

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948
open MvPolynomial Classical
open PolynomialRingsNs606 (IsLinearRecurrenceMemPred2 ConvexMeasureCellNs8)

section h_step_hyp_61408
variable {D : PolynomialRingsNs280}

theorem matrix_linear_eq_lem_6364 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (hg : D.ComplexAnalyticNs154 g) : D.ComplexAnalyticNs154 (f + g) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp [e y hy, e' y hy]⟩

theorem matrix_linear_eq_lem_12922 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (hg : D.ComplexAnalyticNs154 g) : D.ComplexAnalyticNs154 (f * g) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp [e y hy, e' y hy]⟩

theorem matrix_linear_eq_lem_8100 (c : ℂ) : D.ComplexAnalyticNs154 (fun _ => c) := ⟨fun _ => c, differentiableOn_const c, fun _ _ => rfl⟩

theorem matrix_linear_eq_lem_9552 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (h : Set.EqOn f g D.X) : D.ComplexAnalyticNs154 g := by
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨φ, hφ, fun y hy => (h hy).symm.trans (e y hy)⟩

theorem matrix_linear_mem_lem_2050 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : f ∈ D.IsNormAbsExistsPred8) (h : Set.EqOn f g D.X) : g ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨h1, C, k, b⟩ := hf
  exact ⟨matrix_linear_eq_lem_9552 h1 h, C, k, fun y hy => by rw [← h hy]; exact b y hy⟩

theorem norm_mem_lem_12 (c : ℂ) : (fun _ => c : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) ∈ D.IsNormAbsExistsPred8 :=
  ⟨matrix_linear_eq_lem_8100 c, ‖c‖, 0, fun y _ => by simp⟩

theorem matrix_linear_mem_lem_144 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : f ∈ D.IsNormAbsExistsPred8) (hg : g ∈ D.IsNormAbsExistsPred8) : f + g ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨h1, C, k, b⟩ := hf
  obtain ⟨h2, C', k', b'⟩ := hg
  refine ⟨matrix_linear_eq_lem_6364 h1 h2, |C| + |C'|, k + k', fun y hy => ?_⟩
  have one : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have p1 : (1 + ‖y‖) ^ k ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ one (by omega)
  have p2 : (1 + ‖y‖) ^ k' ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ one (by omega)
  have witt_subspace_eq_lem_336 : 0 ≤ (1 + ‖y‖) ^ k := by positivity
  have core_arithmetic_exists_lem_182 : 0 ≤ (1 + ‖y‖) ^ k' := by positivity
  calc ‖(f + g) y‖ = ‖f y + g y‖ := rfl
    _ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖y‖) ^ k + C' * (1 + ‖y‖) ^ k' := add_le_add (b y hy) (b' y hy)
    _ ≤ |C| * (1 + ‖y‖) ^ (k + k') + |C'| * (1 + ‖y‖) ^ (k + k') :=
        add_le_add (mul_le_mul (le_abs_self C) p1 witt_subspace_eq_lem_336 (abs_nonneg C)) (mul_le_mul (le_abs_self C') p2 core_arithmetic_exists_lem_182 (abs_nonneg C'))
    _ = (|C| + |C'|) * (1 + ‖y‖) ^ (k + k') := by ring

theorem matrix_linear_mem_lem_482 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : f ∈ D.IsNormAbsExistsPred8) (hg : g ∈ D.IsNormAbsExistsPred8) : f * g ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨h1, C, k, b⟩ := hf
  obtain ⟨h2, C', k', b'⟩ := hg
  refine ⟨matrix_linear_eq_lem_12922 h1 h2, |C| * |C'|, k + k', fun y hy => ?_⟩
  have witt_subspace_eq_lem_336 : 0 ≤ (1 + ‖y‖) ^ k := by have := norm_nonneg y; positivity
  have core_arithmetic_exists_lem_182 : 0 ≤ (1 + ‖y‖) ^ k' := by have := norm_nonneg y; positivity
  have c1 : 0 ≤ C * (1 + ‖y‖) ^ k := (norm_nonneg _).trans (b y hy)
  calc ‖(f * g) y‖ = ‖f y‖ * ‖g y‖ := by simp
    _ ≤ (C * (1 + ‖y‖) ^ k) * (C' * (1 + ‖y‖) ^ k') := mul_le_mul (b y hy) (b' y hy) (norm_nonneg _) c1
    _ ≤ (|C| * (1 + ‖y‖) ^ k) * (|C'| * (1 + ‖y‖) ^ k') :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) witt_subspace_eq_lem_336) (mul_le_mul_of_nonneg_right (le_abs_self C') core_arithmetic_exists_lem_182)
          ((norm_nonneg _).trans (b' y hy)) (by positivity)
    _ = |C| * |C'| * (1 + ‖y‖) ^ (k + k') := by ring

theorem sum_mem_lem_874 {ι : Type} (s : Finset ι) (g : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (h : ∀ i, g i ∈ D.IsNormAbsExistsPred8) :
    (fun y => ∑ i ∈ s, g i y) ∈ D.IsNormAbsExistsPred8 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact norm_mem_lem_12 0
  | @insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, g i y) = g a + fun y => ∑ i ∈ s, g i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [e]; exact matrix_linear_mem_lem_144 (h a) ih

variable (Γ : Subgroup (matrixLinearDef_768 D.n))

theorem matrix_linear_eq_lem_7426 (k : ℕ) : IsLinearRecurrenceMemPred2 D Γ k 0 :=
  ⟨norm_mem_lem_12 0, fun _ _ _ _ => by simp⟩

theorem matrix_linear_eq_lem_5998 : IsLinearRecurrenceMemPred2 D Γ 0 (fun _ => 1) := ⟨norm_mem_lem_12 1, fun _ _ _ _ => by simp⟩

theorem matrix_linear_eq_lem_1792 {k : ℕ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : IsLinearRecurrenceMemPred2 D Γ k f) (hg : IsLinearRecurrenceMemPred2 D Γ k g) : IsLinearRecurrenceMemPred2 D Γ k (f + g) :=
  ⟨matrix_linear_mem_lem_144 hf.1 hg.1, fun γ hγ y hy => by simp [hf.2 γ hγ y hy, hg.2 γ hγ y hy, mul_add]⟩

theorem matrix_linear_eq_lem_11178 {k : ℕ} (c : ℂ) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : IsLinearRecurrenceMemPred2 D Γ k f) : IsLinearRecurrenceMemPred2 D Γ k (c • f) := by
  refine ⟨?_, fun γ hγ y hy => by rw [Pi.smul_apply, Pi.smul_apply, hf.2 γ hγ y hy, smul_eq_mul, smul_eq_mul]; ring⟩
  have : c • f = (fun _ => c) * f := by funext y; simp
  rw [this]; exact matrix_linear_mem_lem_482 (norm_mem_lem_12 c) hf.1

theorem matrix_linear_le_lem_396 {a b : ℕ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : IsLinearRecurrenceMemPred2 D Γ a f) (hg : IsLinearRecurrenceMemPred2 D Γ b g) : IsLinearRecurrenceMemPred2 D Γ (a + b) (f * g) :=
  ⟨matrix_linear_mem_lem_482 hf.1 hg.1, fun γ hγ y hy => by
    rw [Pi.mul_apply, Pi.mul_apply, hf.2 γ hγ y hy, hg.2 γ hγ y hy, pow_add]; ring⟩

theorem matrix_linear_prop_lem_530 {Γ' : Subgroup (matrixLinearDef_768 D.n)} (hΓ : Γ' ≤ Γ) {k : ℕ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : IsLinearRecurrenceMemPred2 D Γ k f) :
    IsLinearRecurrenceMemPred2 D Γ' k f := ⟨hf.1, fun γ hγ => hf.2 γ (hΓ hγ)⟩

theorem matrix_linear_iff_lem_842 {M k : ℕ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} : D.ArtinGaloisNs1316 M k f ↔ IsLinearRecurrenceMemPred2 D (D.core_arithmetic_eq_of_matrix_lem_476 M) k f := Iff.rfl

theorem matrix_linear_eq_lem_1800 (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction (1 : matrixLinearDef_768 D.n) y = y := by
  simp [arithmeticAction]

theorem matrix_eq_lem_916 (a b : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction (a * b) y = arithmeticAction a (arithmeticAction b y) := by
  simp only [arithmeticAction, Units.val_mul]
  rw [Matrix.mulVec_mulVec]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem abs_eq_lem_696 {M : ℕ} {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : arithmeticAction γ '' D.X = D.X := by
  unfold PolynomialRingsNs280.core_arithmetic_eq_of_matrix_lem_476 at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx.1.2
  | one => ext y; simp [matrix_linear_eq_lem_1800]
  | mul a b _ _ ha hb =>
    rw [show arithmeticAction (a * b) = arithmeticAction a ∘ arithmeticAction b from funext (matrix_eq_lem_916 a b), Set.image_comp, hb, ha]
  | inv a _ ha =>
    calc arithmeticAction a⁻¹ '' D.X = arithmeticAction a⁻¹ '' (arithmeticAction a '' D.X) := by rw [ha]
      _ = D.X := by
        rw [Set.image_image]
        simp [← matrix_eq_lem_916, matrix_linear_eq_lem_1800]

theorem matrix_linear_mem_lem_630 {M : ℕ} {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) : arithmeticAction γ y ∈ D.X := by
  rw [← abs_eq_lem_696 h]; exact ⟨y, hy, rfl⟩

end h_step_hyp_61408

section h_step_hyp_29976
variable {D : PolynomialRingsNs280} {M w : ℕ}

def matrixLinearDef_414 (F : D.X × ℂ → ℂ) (t : ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := if h : y ∈ D.X then F (⟨y, h⟩, t) else 0

theorem matrix_linear_eq_lem_4954 (r : PolynomialRingsNs1660 D M w) : polynomial_rings_eq_lem_74 r = matrixLinearDef_414 r.1 1 := rfl

def SumStruct28 (D : PolynomialRingsNs280) (F : D.X × ℂ → ℂ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (g : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ),
  (∀ i, g i ∈ D.IsNormAbsExistsPred8) ∧ ∀ p, F p = ∑ i, p.2 ^ e i * g i p.1

theorem abs_eq_lem_782 {F : D.X × ℂ → ℂ} (hF : F ∈ PolynomialRingsNs1660 D M w) : SumStruct28 D F := by
  unfold PolynomialRingsNs1660 at hF
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, f, hf, rfl⟩ := hx
    exact ⟨Unit, inferInstance, fun _ => k, fun _ => f, fun _ => hf.1, fun p => by simp [hat]⟩
  | algebraMap c =>
    exact ⟨Unit, inferInstance, fun _ => 0, fun _ _ => c, fun _ => norm_mem_lem_12 c, fun p => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, e, g, hg, hx⟩ := hx
    obtain ⟨ι', _, e', g', hg', hy⟩ := hy
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim e e', Sum.elim g g', by rintro (i | i) <;> simp [hg, hg'],
      fun p => by simp [hx, hy, Fintype.sum_sum_type]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, e, g, hg, hx⟩ := hx
    obtain ⟨ι', _, e', g', hg', hy⟩ := hy
    refine ⟨ι × ι', inferInstance, fun q => e q.1 + e' q.2, fun q => g q.1 * g' q.2,
      fun q => matrix_linear_mem_lem_482 (hg _) (hg' _), fun p => ?_⟩
    rw [Pi.mul_apply, hx, hy, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.mul_apply, pow_add]; ring

theorem matrix_linear_mem_lem_440 {F : D.X × ℂ → ℂ} (h : SumStruct28 D F) (t : ℂ) : matrixLinearDef_414 F t ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨ι, _, e, g, hg, hF⟩ := h
  have hs : (fun y => ∑ i ∈ Finset.univ, (fun i y => t ^ e i * g i y) i y) ∈ D.IsNormAbsExistsPred8 :=
    sum_mem_lem_874 _ _ fun i => (matrix_linear_mem_lem_482 (norm_mem_lem_12 (t ^ e i)) (hg i) :)
  exact matrix_linear_mem_lem_2050 hs fun y hy => by simp [matrixLinearDef_414, hy, hF]

theorem matrix_linear_eq_zero_lem_348 {F : D.X × ℂ → ℂ} (h : SumStruct28 D F) (A : Set ℂ) (hA : A.Infinite)
    (hz : ∀ t ∈ A, ∀ y, F (y, t) = 0) : F = 0 := by
  obtain ⟨ι, _, e, g, hg, hF⟩ := h
  funext p
  let P : Polynomial ℂ := ∑ i, Polynomial.C (g i p.1) * Polynomial.X ^ e i
  have ev : ∀ t, P.eval t = F (p.1, t) := fun t => by
    rw [hF]
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have P0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hA.mono fun t ht => by
    show P.IsRoot t
    rw [Polynomial.IsRoot.def, ev]; exact hz t ht p.1)
  have e2 := ev p.2
  rw [P0, Polynomial.eval_zero] at e2
  simpa using e2.symm

theorem matrix_linear_mem_lem_766 (hI : D.IsMvpolyPolyEqZeroPred22 D.X) : IsDomain (PolynomialRingsNs1660 D M w) := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  haveI : Nontrivial (PolynomialRingsNs1660 D M w) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun r : PolynomialRingsNs1660 D M w => r.1 (⟨D.y₀, hy0⟩, 0)) h
    simp at this⟩⟩
  haveI : NoZeroDivisors (PolynomialRingsNs1660 D M w) := ⟨fun {a b} hab => by
    have ha := abs_eq_lem_782 a.2
    have hb := abs_eq_lem_782 b.2
    have key : ∀ t : ℂ, (∀ y : D.X, a.1 (y, t) = 0) ∨ ∀ y : D.X, b.1 (y, t) = 0 := fun t => by
      have hh := hI _ _ (matrix_linear_mem_lem_440 ha t).1 (matrix_linear_mem_lem_440 hb t).1 (fun y hy => by
        have := congrArg (fun r : PolynomialRingsNs1660 D M w => r.1 (⟨y, hy⟩, t)) hab
        simpa [matrixLinearDef_414, hy] using this)
      rcases hh with h | h
      · exact Or.inl fun y => by simpa [matrixLinearDef_414, y.2] using h y.1 y.2
      · exact Or.inr fun y => by simpa [matrixLinearDef_414, y.2] using h y.1 y.2
    have hu : {t : ℂ | ∀ y : D.X, a.1 (y, t) = 0} ∪ {t | ∀ y : D.X, b.1 (y, t) = 0} = Set.univ :=
      Set.eq_univ_of_forall key
    have hinf : ({t : ℂ | ∀ y : D.X, a.1 (y, t) = 0} ∪ {t | ∀ y : D.X, b.1 (y, t) = 0}).Infinite := by
      rw [hu]; exact Set.infinite_univ
    rcases Set.infinite_union.1 hinf with h | h
    · exact Or.inl (Subtype.ext ((matrix_linear_eq_zero_lem_348 ha _ h fun t ht y => ht y).trans (ZeroMemClass.coe_zero _).symm))
    · exact Or.inr (Subtype.ext ((matrix_linear_eq_zero_lem_348 hb _ h fun t ht y => ht y).trans (ZeroMemClass.coe_zero _).symm))⟩
  exact NoZeroDivisors.to_isDomain _

theorem submodule_lt_lem_6 (n : ℕ) : matrixLinearDef_666 (⊤ : MatrixLinearNs1520 n) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, Submodule.mem_top, ?_⟩)
  funext j; simp only [matrix_linear_prop_of_prime_lem_26]; split_ifs <;> simp

theorem matrix_linear_mem_lem_1102 (h5 : F.MatrixLinearNs992) (D : PolynomialRingsNs280) : D.IsMvpolyPolyEqZeroPred22 D.X := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have matrix_linear_prop_lem_2132 : D.ArtinGaloisNs1668 ⊤ D.y₀ := ⟨hy0, fun _ _ _ _ => Submodule.mem_top, fun _ _ => by
    rw [submodule_lt_lem_6]; exact Submodule.mem_top⟩
  have h := (h5 D ⊤ D.y₀ matrix_linear_prop_lem_2132).2.2.2.2.2.2.2.1
  have ws : D.submoduleAbsDef ⊤ D.y₀ = D.X := by
    ext y; simp [PolynomialRingsNs280.submoduleAbsDef, submodule_lt_lem_6]
  rwa [ws] at h

theorem matrix_linear_iff_lem_144 {Γ : Subgroup (matrixLinearDef_768 D.n)} {k : ℕ} {r : PolynomialRingsNs1660 D M w} :
    r ∈ complexAnalyticDef_90 M w Γ k ↔ ∃ f, IsLinearRecurrenceMemPred2 D Γ (w * k) f ∧ r.1 = hat D k f := by
  constructor
  · intro h
    unfold complexAnalyticDef_90 at h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, matrix_linear_eq_lem_7426 Γ _, by funext p; simp [hat]⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, ex⟩ := hx
      obtain ⟨g, hg, mvpolyPolyMvpolyDef_202⟩ := hy
      exact ⟨f + g, matrix_linear_eq_lem_1792 Γ hf hg, by funext p; simp [ex, mvpolyPolyMvpolyDef_202, hat, mul_add]⟩
    | smul c x _ hx =>
      obtain ⟨f, hf, ex⟩ := hx
      exact ⟨c • f, matrix_linear_eq_lem_11178 Γ c hf, by funext p; simp [ex, hat]; try ring⟩
  · intro h; exact Submodule.subset_span h

theorem matrix_linear_mem_lem_1200 {Γ : Subgroup (matrixLinearDef_768 D.n)} {j k : ℕ} {a b : PolynomialRingsNs1660 D M w} (ha : a ∈ complexAnalyticDef_90 M w Γ j)
    (hb : b ∈ complexAnalyticDef_90 M w Γ k) : a * b ∈ complexAnalyticDef_90 M w Γ (j + k) := by
  obtain ⟨f, hf, matrix_linear_eq_lem_13958⟩ := matrix_linear_iff_lem_144.1 ha
  obtain ⟨g, hg, artin_galois_le_lem_2990⟩ := matrix_linear_iff_lem_144.1 hb
  refine matrix_linear_iff_lem_144.2 ⟨f * g, by rw [mul_add]; exact matrix_linear_le_lem_396 Γ hf hg, ?_⟩
  funext p; simp [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, hat, pow_add]; try ring

theorem matrix_linear_mem_lem_94 (Γ : Subgroup (matrixLinearDef_768 D.n)) : (1 : PolynomialRingsNs1660 D M w) ∈ complexAnalyticDef_90 M w Γ 0 :=
  matrix_linear_iff_lem_144.2 ⟨fun _ => 1, by rw [mul_zero]; exact matrix_linear_eq_lem_5998 Γ, by funext p; simp [hat]⟩

theorem matrix_linear_mem_lem_1234 {k : ℕ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ArtinGaloisNs1316 M (w * k) f) : hat D k f ∈ PolynomialRingsNs1660 D M w :=
  Algebra.subset_adjoin ⟨k, f, hf, rfl⟩

theorem matrix_linear_mem_lem_232 : ⨆ k, complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k = ⊤ := by
  have mul : ∀ a b : PolynomialRingsNs1660 D M w, a ∈ ⨆ k, complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k → b ∈ ⨆ k, complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k →
      a * b ∈ ⨆ k, complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k := by
    intro a b ha hb
    rw [Submodule.iSup_eq_span] at ha hb ⊢
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
        exact Submodule.subset_span (Set.mem_iUnion.2 ⟨j + k, matrix_linear_mem_lem_1200 hj hk⟩)
      | zero => rw [mul_zero]; exact zero_mem _
      | add y y' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | zero => rw [zero_mul]; exact zero_mem _
    | add x x' _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  have key : ∀ (F : D.X × ℂ → ℂ) (hF : F ∈ PolynomialRingsNs1660 D M w), (⟨F, hF⟩ : PolynomialRingsNs1660 D M w) ∈ ⨆ k, complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k := by
    intro F hF
    unfold PolynomialRingsNs1660 at hF
    induction hF using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, f, hf, rfl⟩ := hx
      exact Submodule.mem_iSup_of_mem k (matrix_linear_iff_lem_144.2 ⟨f, hf, rfl⟩)
    | algebraMap c =>
      convert Submodule.smul_mem (⨆ k, complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k) c
        (Submodule.mem_iSup_of_mem 0 (matrix_linear_mem_lem_94 (M := M) (w := w) (D.core_arithmetic_eq_of_matrix_lem_476 M))) using 1
      apply Subtype.ext; funext p; simp [Algebra.algebraMap_eq_smul_one]
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul _ _ hx hy
  rw [eq_top_iff]
  rintro ⟨F, hF⟩ -
  exact key F hF

theorem matrix_linear_eq_zero_of_sum_lem_34 {Γ : Subgroup (matrixLinearDef_768 D.n)} (s : Finset ℕ) (v : ℕ → PolynomialRingsNs1660 D M w) (core_arithmetic_eq_lem_15176 : ∀ k, v k ∈ complexAnalyticDef_90 M w Γ k)
    (h0 : ∑ k ∈ s, v k = 0) : ∀ k ∈ s, v k = 0 := by
  choose f hf coreArithmeticDef_570 using fun k => matrix_linear_iff_lem_144.1 (core_arithmetic_eq_lem_15176 k)
  intro k hk
  apply Subtype.ext
  rw [coreArithmeticDef_570 k, ZeroMemClass.coe_zero]
  funext p
  have hp : ∀ t : ℂ, ∑ j ∈ s, t ^ j * f j p.1 = 0 := fun t => by
    have := congrArg (fun r : PolynomialRingsNs1660 D M w => r.1 (p.1, t)) h0
    simpa [coreArithmeticDef_570, hat, Finset.sum_apply] using this
  let P : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (f j p.1) * Polynomial.X ^ j
  have P0 : P = 0 := Polynomial.funext fun t => by
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← hp t]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff k) P0
  simp [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, hk] at hc
  simp [hat, hc]

theorem matrix_linear_iff_lem_1220 {Γ : Subgroup (matrixLinearDef_768 D.n)} (hΓ : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (k : ℕ) (r : PolynomialRingsNs1660 D M w) :
    r ∈ complexAnalyticDef_90 M w Γ k ↔ IsLinearRecurrenceMemPred2 D Γ (w * k) (polynomial_rings_eq_lem_74 r) ∧ r.1 = hat D k (polynomial_rings_eq_lem_74 r) := by
  constructor
  · intro h
    obtain ⟨f, hf, e⟩ := matrix_linear_iff_lem_144.1 h
    have matrix_det_deriv_eq_lem_18 : ∀ y ∈ D.X, polynomial_rings_eq_lem_74 r y = f y := fun y hy => by simp [polynomial_rings_eq_lem_74, hy, e, hat]
    refine ⟨⟨matrix_linear_mem_lem_2050 hf.1 fun y hy => (matrix_det_deriv_eq_lem_18 y hy).symm, fun γ hγ y hy => ?_⟩, ?_⟩
    · rw [matrix_det_deriv_eq_lem_18 _ (matrix_linear_mem_lem_630 (hΓ hγ) hy), matrix_det_deriv_eq_lem_18 y hy, hf.2 γ hγ y hy]
    · rw [e]; funext p; simp [hat, matrix_det_deriv_eq_lem_18 p.1 p.1.2]
  · rintro ⟨h1, h2⟩; exact matrix_linear_iff_lem_144.2 ⟨polynomial_rings_eq_lem_74 r, h1, h2⟩

end h_step_hyp_29976

theorem matrix_linear_eq_lem_5174 (h5 : F.MatrixLinearNs992) : IsSumIffPred12 := fun D M w =>
  ⟨matrix_linear_mem_lem_766 (matrix_linear_mem_lem_1102 h5 D), fun r => matrix_linear_mem_lem_440 (abs_eq_lem_782 r.2) 1, matrix_linear_mem_lem_232, fun s v core_arithmetic_eq_lem_15176 h0 => matrix_linear_eq_zero_of_sum_lem_34 s v core_arithmetic_eq_lem_15176 h0,
    fun Γ hΓ k r => matrix_linear_iff_lem_1220 hΓ k r⟩

end PureShimura.CombinatoricsGraphNs948
