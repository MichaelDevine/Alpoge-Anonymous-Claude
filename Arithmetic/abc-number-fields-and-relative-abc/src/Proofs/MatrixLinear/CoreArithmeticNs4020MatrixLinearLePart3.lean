import Proofs.CoreArithmetic.CoreArithmeticNs4020DefsMatrixLinearNs1420Part2
import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEq

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 Finset

namespace MatrixLinearNs1420

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

theorem matrix_linear_le_lem_2404 [Infinite K] (D D' : ConvexMeasureNs2026.Data2 M k) (b : Fin k)
    (hg : ∀ a ≠ b, D.g a = D'.g a)
    (hz : ∀ a ≠ b, D.z a = D'.z a) {p : K × K} (hp : p ≠ 0) :
    dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ norm_integral_eq_of_measurable_lem (D.z b) + norm_integral_eq_of_measurable_lem (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := b.pos; omega⟩
  let drop : ConvexMeasureNs2026.Data2 M (j + 1) → ConvexMeasureNs2026.Data2 M (j + 1) := fun E =>
    { E with z := Function.update E.z b 0, R := Function.update E.R b 0,
             int := fun a => by
               by_cases h : a = b
               · subst h; simpa using ConvexMeasureNs2096.convex_measure_iff_lem_104
               · simpa [Function.update_of_ne h] using E.int a }
  let IsCombinatoricsGraphLtPred14 : ConvexMeasureNs2026.Data2 M j :=
    { g := D.g ∘ b.succAbove, det := fun v => D.det _,
      IsMatrixLePred24 := fun v w h => D.IsMatrixLePred24 (b.succAbove_right_injective.ne h),
      z := D.z ∘ b.succAbove, R := D.R ∘ b.succAbove, int := fun v => D.int _ }
  have sum_ne_zero_of_abs_lem : ∀ E : ConvexMeasureNs2026.Data2 M (j + 1), dist (E.matrixLinearDef_38.convex_measure_eq_lem_120 p) ((drop E).matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ norm_integral_eq_of_measurable_lem (E.z b) :=
      fun E => by
    refine (ConvexMeasureNs2026.sum_le_lem_754 E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [drop, Function.update_of_ne ha]) (by simp)]
    simp [drop, norm_integral_eq_of_measurable_lem]
  have left : ∀ E : ConvexMeasureNs2026.Data2 M (j + 1), (∀ a ≠ b, E.g a = D.g a) → (∀ a ≠ b, E.z a = D.z a) →
      (drop E).matrixLinearDef_38.convex_measure_eq_lem_120 p = IsCombinatoricsGraphLtPred14.matrixLinearDef_38.convex_measure_eq_lem_120 p := fun E hE h_exp_le_hyp_114 => by
    have := ConvexMeasureNs2026.sum_eq_lem_1406 IsCombinatoricsGraphLtPred14 (drop E) b.succAboveEmb 0
      (fun v => ⟨1, by simp [drop, IsCombinatoricsGraphLtPred14, hE _ (b.succAbove_ne v)]⟩)
      (fun v => by simp [drop, IsCombinatoricsGraphLtPred14, h_exp_le_hyp_114 _ (b.succAbove_ne v)])
      (fun w hw => by
        obtain rfl : w = b := by simpa using hw
        simp [drop]) p 1 one_ne_zero
    simpa using this
  have e₁ := left D (fun _ _ => rfl) (fun _ _ => rfl)
  have e₂ := left D' (fun a ha => (hg a ha).symm) (fun a ha => (hz a ha).symm)
  have n₁ := sum_ne_zero_of_abs_lem D
  have n₂ := sum_ne_zero_of_abs_lem D'
  rw [e₁] at n₁
  rw [e₂] at n₂
  linarith [dist_triangle_right (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) (IsCombinatoricsGraphLtPred14.matrixLinearDef_38.convex_measure_eq_lem_120 p)]

def coreArithmeticDef_22 {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : ℕ := (finProdFinEquiv (a, σ a) : ℕ) + 1

theorem inj_eq_lem_146 {m' : ℕ} (σ : Fin k → Fin m') : Function.Injective (coreArithmeticDef_22 σ) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.succ_injective h)))).1

theorem core_arithmetic_exists_of_card_lem_6 {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : 1 ≤ coreArithmeticDef_22 σ a ∧ coreArithmeticDef_22 σ a ≤ k * m' :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩

theorem matrix_linear_eq_lem_13292 {m' : ℕ} (σ : Fin k → Fin m') (b : Fin k) (i : Fin m') :
    coreArithmeticDef_22 (Function.update σ b i) b = (finProdFinEquiv (b, i) : ℕ) + 1 := by
  simp [coreArithmeticDef_22]

theorem matrix_linear_eq_lem_6908 {m' : ℕ} (σ : Fin k → Fin m') {a b : Fin k} (h : a ≠ b) (i : Fin m') :
    coreArithmeticDef_22 (Function.update σ b i) a = coreArithmeticDef_22 σ a := by
  simp [coreArithmeticDef_22, Function.update_of_ne h]

variable [CharZero K]

def injDef_72 (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, ConvexMeasureNs2026.ConvexMeasureNs836 (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    ConvexMeasureNs2026.Data2 M k where
  g a := matrixMatrixDef_262 K !![1, -(x a : ℤ); 0, 1]
  det a := by simp [Matrix.det_fin_two]
  IsMatrixLePred24 a b h := by simpa [matrixMatrixDef_262] using (hx.ne h).symm
  z a := z (x a)
  R _ := R
  int a := hz _

theorem sum_le_of_inj_lem_4 (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, ConvexMeasureNs2026.ConvexMeasureNs836 (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    (injDef_72 z hz x hx).matrixLinearDef_38.convexMeasureDef_492 (injDef_72 z hz x hx).matrixLinearDef_38 ≤
      ∑ a, tensorLiouvilleDef_126 (z (x a)) ((injDef_72 z hz x hx).matrixLinearDef_38.convex_measure_eq_lem_120 ((x a : K), 1)) := by
  rw [← ConvexMeasureNs2026.Data2.convex_measure_eq_lem_2138, ConvexMeasureNs2026.Data2.PolynomialRingsLemmasNs]
  have dg := ConvexMeasureNs2096.convex_measure_le_lem_2296 (injDef_72 z hz x hx).matrixLinearDef_38
  have artin_galois_eq_lem_548 : ∀ a, (injDef_72 z hz x hx).matrixLinearDef_38.matrixDef_630 ((injDef_72 z hz x hx).g a)
      ((injDef_72 z hz x hx).z a)
      ((injDef_72 z hz x hx).R a) ≤ tensorLiouvilleDef_126 (z (x a)) ((injDef_72 z hz x hx).matrixLinearDef_38.convex_measure_eq_lem_120 ((x a : K), 1)) :=
          fun a => by
    have := (ConvexMeasureNs2026.matrix_linear_le_lem_220 ((injDef_72 z hz x hx).det a) (injDef_72 z hz x hx).matrixLinearDef_38 _ _
      ((injDef_72 z hz x hx).int a)).2
    have e : (-(injDef_72 z hz x hx).g a 0 1, (injDef_72 z hz x hx).g a 0 0) = ((x a : K), 1) := by
      simp [injDef_72, matrixMatrixDef_262]
    rwa [e] at this
  linarith [Finset.sum_le_sum fun a (_ : a ∈ univ) => artin_galois_eq_lem_548 a]

theorem matrix_linear_le_lem_322 {k G E r : ℝ} (hk : 0 < k) (h : G - k * E ≤ k * (2 * r ^ 2)) :
    r ^ 2 + k⁻¹ ^ 2 * G - 2 * k⁻¹ * E ≤ r ^ 2 - k⁻¹ ^ 2 * G + 4 * r ^ 2 * k⁻¹ := by
  have matrixDef_808 := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁ : k⁻¹ ^ 2 * (G - k * E) = k⁻¹ ^ 2 * G - k⁻¹ * E := by field_simp
  have e₂ : k⁻¹ ^ 2 * (k * (2 * r ^ 2)) = 2 * r ^ 2 * k⁻¹ := by field_simp
  linarith

end MatrixLinearNs1420

open MatrixLinearNs1420 in
theorem matrix_linear_eq_lem_12814 : MatrixLinearNs1420 := by
  intro K _ _ M k m' R z r hk hm hz hr
  classical
  have : NeZero m' := ⟨by omega⟩
  let D : (Fin k → Fin m') → ConvexMeasureNs2026.Data2 M k := fun σ => injDef_72 z hz (coreArithmeticDef_22 σ) (inj_eq_lem_146 σ)
  let h : (Fin k → Fin m') → ℕ → M.F := fun σ x => (D σ).matrixLinearDef_38.convex_measure_eq_lem_120 ((x : K), 1)
  let G : (Fin k → Fin m') → ℝ := fun σ => (D σ).matrixLinearDef_38.convexMeasureDef_492 (D σ).matrixLinearDef_38
  let f : Fin k → (Fin k → Fin m') → ℝ := fun b σ => tensorLiouvilleDef_126 (z (coreArithmeticDef_22 σ b)) (h σ (coreArithmeticDef_22 σ b))
  let q : (Fin k → Fin m') → Fin k → Fin m' → ℝ := fun σ b i =>
    tensorLiouvilleDef_126 (z (coreArithmeticDef_22 (Function.update σ b i) b)) (h σ (coreArithmeticDef_22 (Function.update σ b i) b))
  have abelianHeightsDef_526 : 0 ≤ r := hr 0 ▸ dist_nonneg
  have deg : ∀ σ, G σ ≤ ∑ b, f b σ := fun σ => sum_le_of_inj_lem_4 z hz (coreArithmeticDef_22 σ) (inj_eq_lem_146 σ)
  have move : ∀ σ b i, f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2 := fun σ b i => by
    refine (convex_measure_le_lem_66 _ _ _).trans ?_
    have sum_ne_zero_of_abs_lem : dist (h (Function.update σ b i) (coreArithmeticDef_22 (Function.update σ b i) b))
        (h σ (coreArithmeticDef_22 (Function.update σ b i) b)) ≤ r + r :=
      (matrix_linear_le_lem_2404 (D (Function.update σ b i)) (D σ) b
        (fun a ha => by simp [D, injDef_72, matrix_linear_eq_lem_6908 σ ha])
        (fun a ha => by simp [D, injDef_72, matrix_linear_eq_lem_6908 σ ha])
            (ConvexMeasureNs2096.convex_measure_ne_zero_lem_80 (K := K) _)).trans_eq
        (congrArg₂ (· + ·) (hr _) (hr _))
    rw [hr]
    nlinarith
  have avg : ∀ σ, (k : ℝ) * (𝔼 s : Fin (k * m'), tensorLiouvilleDef_126 (z (s + 1)) (h σ (s + 1))) = ∑ b, 𝔼 i,
      q σ b i := fun σ => by
    rw [← Fintype.expect_equiv finProdFinEquiv
        (fun p => tensorLiouvilleDef_126 (z (finProdFinEquiv p + 1)) (h σ (finProdFinEquiv p + 1)))
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    have := Fintype.card_mul_expect fun b : Fin k => 𝔼 i, q σ b i
    rw [Fintype.card_fin] at this
    rw [← this]
    simp only [q, matrix_linear_eq_lem_13292]
  have swap : 𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i) = 𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun b _ => ConvexMeasureNs2096.core_arithmetic_eq_lem_21838 (f b) b
  have bound : ∀ σ, ∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i ≤ k * (2 * r ^ 2) :=
      fun σ => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _b : Fin k, 2 * r ^ 2 := sum_le_sum fun b _ => by
          rw [← expect_sub_distrib]
          exact expect_le univ_nonempty fun i _ => move σ b i
      _ = k * (2 * r ^ 2) := by simp
  have mean : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), tensorLiouvilleDef_126 (z (s + 1)) (h σ (s + 1))) ≤
      k * (2 * r ^ 2) := by
    have le : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), tensorLiouvilleDef_126 (z (s + 1)) (h σ (s + 1))) ≤
        𝔼 σ, ((∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) +
          (∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i)) :=
      expect_le_expect fun σ _ => by rw [avg]; linarith [deg σ]
    have e : 𝔼 σ, (∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, e, zero_add] at le
    exact le.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  refine ⟨coreArithmeticDef_22 σ, D σ, core_arithmetic_exists_of_card_lem_6 σ, fun a => rfl, fun a => rfl, fun a => rfl, ?_⟩
  have norm : ∀ x : ℕ, norm_integral_eq_of_measurable_lem (h σ x) ^ 2 = G σ :=
      fun x => ((D σ).matrixLinearDef_38.matrix_linear_le_lem_1108 (ConvexMeasureNs2096.convex_measure_ne_zero_lem_80 _)).symm
  have term : ∀ s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 =
      r ^ 2 + (k : ℝ)⁻¹ ^ 2 * G σ - 2 * (k : ℝ)⁻¹ * tensorLiouvilleDef_126 (z (s + 1)) (h σ (s + 1)) := fun s => by
    rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, hr, mul_pow, norm]
    push_cast
    ring
  have zero : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • (D σ).matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 = (k : ℝ)⁻¹ ^ 2 * G σ := by
    rw [convex_measure_eq_lem_6884, mul_pow, ← (D σ).matrixLinearDef_38.matrix_linear_le_lem_1108 (ConvexMeasureNs2096.convex_measure_ne_zero_lem_80 _)]
    push_cast
    rfl
  have : NeZero (k * m') := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change 𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 ≤ _
  rw [expect_congr rfl fun s _ => term s, zero, expect_sub_distrib, expect_add_distrib,
      ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const, div_eq_mul_inv]
  exact matrix_linear_le_lem_322 (by exact_mod_cast hk) hσ

end Arithmetic2.E.CoreArithmeticNs4020

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred coreArithmeticDef_1504)

section CoreArithmeticNs2426
variable {n : ℕ} {q : ℕ → ℕ}

private theorem core_arithmetic_ne_lem_32 {q q' l l' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') (coeff_ne_zero_of_val_lem : q ≠ q') :
    val_iff_lem_8 q l ≠ val_iff_lem_8 q' l' := fun e => by
  have := congrArg Prod.fst e
  simp only [val_iff_lem_8] at this
  omega

private def coreArithmeticDef_296 (hq : ∀ i, 2 ≤ q i) (coeff_ne_zero_of_val_lem : ∀ i < n, q i ≠ q (i + 1)) (idx : ℕ → ℕ) :
    Chain2 n q where
  idx := idx
  box i := Classical.choose (polynomial_rings_exists_lem_66 (hq i) (hq (i + 1))
      (core_arithmetic_ne_lem_32 (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (coeff_ne_zero_of_val_lem i i.2)))
  coreArithmeticDef_324 i := Classical.choose_spec (polynomial_rings_exists_lem_66 (hq i) (hq (i + 1))
      (core_arithmetic_ne_lem_32 (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (coeff_ne_zero_of_val_lem i i.2)))

private theorem core_arithmetic_lt_lem_342 (hq : ∀ i, 2 ≤ q i) (coeff_ne_zero_of_val_lem : ∀ i < n, q i ≠ q (i + 1)) (c : Chain2 n q)
    (I : Finset CombinatoricsGraphNs16) :
    ∃ c' : Chain2 n q, (∀ i < n, c'.idx i = c.idx i) ∧ c'.name n ∉ I := by
  obtain ⟨l, hl⟩ := convex_measure_exists_lem_64 (q n) I
  refine ⟨coreArithmeticDef_296 hq coeff_ne_zero_of_val_lem fun i => if i < n then c.idx i else l,
      fun i hi => by simp [coreArithmeticDef_296, hi], ?_⟩
  simpa [Chain2.name, coreArithmeticDef_296] using hl

private theorem core_arithmetic_eq_lem_2310 {c : Chain2 n q} {I : Finset CombinatoricsGraphNs16} (h : ∀ i < n, c.name i ∈ I) :
    IsConvexMeasureEqPred184 (fun ω (i : Fin n) => c.X i ω) (IsPrimeLePred116 I) := fun ω ω' e => funext fun i => by
  have : ω (c.name i) = ω' (c.name i) := congrFun e ⟨c.name i, h i i.2⟩
  simp only [Chain2.X, artinGaloisDef_50, Chain2.name] at this ⊢
  rw [this]
end CoreArithmeticNs2426

section h_step_hyp_4850
variable [ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n a : ℕ} {s : Sc} {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s}
  {T : CoreArithmeticStruct144 a 𝒮}
  {c c' : Chain2 n (size n s)} {I : Finset CombinatoricsGraphNs16} {u : A.M.F} {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}

private theorem core_arithmetic_prop_lem_3122 (h : MatrixLinearStateNs d T c I u uo R B ς e δ) {R' B' h_step_hyp_27018 e' δ' : ℝ} (hR : R ≤ R')
    (hB : B ≤ B')
    (h_le_hyp_12106 : ς ≤ h_step_hyp_27018) (he : e ≤ e') (hδ : δ ≤ δ') : MatrixLinearStateNs d T c I u uo R' B' h_step_hyp_27018 e' δ' :=
  ⟨h.rat.mono hR hB, h.mem, h.fix, h.good.mono h_le_hyp_12106 fun _ hp =>
      ⟨hp.1.trans he, fun E hE hI => (hp.2 E hE hI).trans hδ⟩⟩

private theorem core_arithmetic_prop_lem_3924 (h : MatrixLinearStateNs d T c I u uo R B ς e δ)
    (hc : ∀ i < n, c'.idx i = c.idx i) :
    MatrixLinearStateNs d T c' I u uo R B ς e δ := by
  obtain ⟨rat, mem, fix, good⟩ := h
  refine ⟨rat, fun i hi => ?_, fix, good.mono le_rfl fun p hp => ⟨hp.1, fun E hE hI => ?_⟩⟩
  · simpa only [Chain2.name, hc i hi] using mem i hi
  · have key : (fun ω (i : Fin n) => E ω i + matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (c'.X i)) ω) = fun ω i =>
        E ω i + matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (c.X i)) ω := by
      funext ω i
      simp only [Chain2.X, hc i i.2]
    have := hp.2 E hE hI
    rw [← key] at this
    exact this

private def IsCoreArithmeticExistsPred46 (d : ConvexMeasureNs62 A) (T : CoreArithmeticStruct144 a 𝒮) (k : ℕ) : Prop :=
  ∃ (c : Chain2 n (size n s)) (I : Finset CombinatoricsGraphNs16) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    MatrixLinearStateNs d T c I u uo (s.lam * coeff_abs_eq_zero_lem s ^ 2 + 4 * k) (s.lam ^ 2 + k * s.lam ^ 4) (2 * k * s.convexMeasureDef_126 3)
        (1 + 5 * k) (2 * k) ∧
    c.name n ∉ I ∧ norm_integral_eq_of_measurable_lem u ^ 2 + k * (tau_2 n a s ^ 2 / 2) ≤ (s.lam * coeff_abs_eq_zero_lem s / 10) ^ 2
end h_step_hyp_4850

private theorem core_arithmetic_le_lem_1114 {t l ε n k : ℝ} (ht : 100 ≤ t) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1)
    (core_arithmetic_eq_lem_23628 : t ^ 6 ≤ ε ^ 3 * l)
    (hn1 : 1 ≤ n) (hn : n ≤ t) (core_arithmetic_exists_lem_758 : 0 ≤ k) (hk : 50 * ε ^ 2 * k ≤ t ^ 4) :
    4 * k ≤ l * t ^ 2 ∧ l ^ 2 + k * l ^ 4 ≤ l ^ 5 ∧ 46 * l * t ^ 2 ≤ (ε * l / t) ^ 2 ∧ 10 * k + 7 ≤
        ε * l / t ∧
      n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) ≤ ε ∧ 2 * k * l⁻¹ ^ 3 ≤ ε ∧ l⁻¹ ≤ t / 20 := by
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have h_le_hyp_700 : 100 ^ 6 ≤ t ^ 6 := by gcongr
  have hl : 0 < l := by
    by_contra h
    nlinarith [pow_pos hε 3, pow_pos matrix_linear_exists_lem_1318 6, not_lt.1 h]
  have hε2 : ε ^ 3 * l ≤ ε ^ 2 * l := by nlinarith [pow_pos hε 2]
  have h_le_hyp_90 : ε ^ 2 * l ≤ ε * l := by nlinarith [pow_pos hε 1]
  have val_fld_1682 : ε * l ≤ l := by nlinarith
  have hP : t ^ 6 ≤ ε ^ 2 * l := core_arithmetic_eq_lem_23628.trans hε2
  have matrix_linear_prop_lem_1010 : t ^ 4 * t ^ 2 = t ^ 6 := by ring
  have h_le_hyp_11508 : 100 ^ 2 ≤ t ^ 2 := by gcongr
  have artin_galois_exists_lem_838 : 50 * t ^ 2 * k ≤ l := by
    have : ε ^ 2 * (50 * t ^ 2 * k) ≤ ε ^ 2 * l := by nlinarith [pow_pos matrix_linear_exists_lem_1318 2]
    exact le_of_mul_le_mul_left this (by positivity)
  have h_le_hyp_2592 : 2 * k + 2 ≤ l := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h_lt_hyp_74 : 0 < l ^ 4 := by positivity
    have : l ^ 2 ≤ l ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  · rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hP hl.le, pow_pos matrix_linear_exists_lem_1318 4]
  · rw [le_div_iff₀ matrix_linear_exists_lem_1318]
    have h1 : ε ^ 2 * (10 * k * t) ≤ ε ^ 2 * (ε * l / 5) := by nlinarith [pow_pos matrix_linear_exists_lem_1318 5]
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    nlinarith [pow_pos matrix_linear_exists_lem_1318 5]
  · have e : n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) = n * (2 * k + 2) / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : n * (2 * k + 2) ≤ t * l := mul_le_mul hn h_le_hyp_2592 (by linarith) matrix_linear_exists_lem_1318.le
    have core_arithmetic_eq_lem_1284 : t ≤ t ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h_le_hyp_9356 : 1 ≤ l := by nlinarith
    have core_arithmetic_prop_lem_1342 : t ≤ ε * l := by linarith
    have hll : l ≤ l ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ ε * l)]
  · have e : 2 * k * l⁻¹ ^ 3 = 2 * k / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hl 2]
  · rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith

private theorem core_arithmetic_prop_lem_28 {P : ℕ → Prop} {G : Prop} (M : ℕ) (h0 : P 0) (hb : ∀ k, P k → k ≤ M)
    (hs : ∀ k, P k → G ∨ P (k + 1)) : G := by
  have key : ∀ m k, P k → M < k + m → G := by
    intro m
    induction m with
    | zero => intro k hk hlt; exact absurd (hb k hk) (by omega)
    | succ m ih => intro k hk hlt; exact (hs k hk).elim id fun h => ih (k + 1) h (by omega)
  exact key (M + 1) 0 h0 (by omega)

theorem core_arithmetic_prop_lem_1982 (h_step_hyp_22446 : IsCoreArithmeticLePred426) (h_step_hyp_35164 : IsLogLePred70)
    (h_step_hyp_44268 : CoreArithmeticNs1022)
    (h_step_hyp_29880 : MatrixLinearNs916) : IsCoreArithmeticExistsPred250 := by
  intro K A d C n a s _ _ _ 𝒮 T hd hadm
  obtain ⟨-, -, core_arithmetic_eq_lem_23628, -, -, -, log_height_finrank_log_le_lem_8, diff_on_diff_exists_lem_8⟩ := h_step_hyp_35164 hadm
  have hT : (10 : ℝ) ^ 6 ≤ coeff_abs_eq_zero_lem s := (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 le_rfl).trans hadm.ok.1
  have matrix_linear_exists_lem_1318 : 0 < coeff_abs_eq_zero_lem s := by linarith
  have hl : coeff_abs_eq_zero_lem s ≤ s.lam := by simpa using hadm.ok.convex_measure_le_lem_1586 (a := 1) (by have := K.prop_fld_1692; omega)
  have matrix_eq_zero_lem_168 : s.lam ^ 5 ≤ s.J := hadm.ok.convex_measure_eventually_lem_4 (by have := K.prop_fld_234; omega)
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ (by linarith)).trans matrix_eq_zero_lem_168
  have h_le_hyp_5334 : 1 ≤ s.J ^ 45 := one_le_pow₀ hJ1
  have hε0 : 0 < expDef_4 n a s := pow_pos (inv_pos.2 matrix_linear_exists_lem_1318) _
  have prop_fld_734 : expDef_4 n a s ≤ 1 := pow_le_one₀ (inv_nonneg.2 matrix_linear_exists_lem_1318.le)
      (inv_le_one_of_one_le₀ (by linarith))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
  have hnt : (n : ℝ) ≤ coeff_abs_eq_zero_lem s := (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1296 (n : ℝ)).trans hadm.ok.1
  have hti : s.convexMeasureDef_126 3 = s.lam⁻¹ ^ 3 := rfl
  have h_eq_hyp_2368 : tau_2 n a s = expDef_4 n a s * s.lam / coeff_abs_eq_zero_lem s := rfl
  have hnum := fun k hk => core_arithmetic_le_lem_1114 (by linarith) hε0 prop_fld_734 core_arithmetic_eq_lem_23628 hn1 hnt (Nat.cast_nonneg k) hk
  have norm_le_lem_540 : ∀ i, 2 ≤ size n s i := fun i => by show 2 ≤ s.ArtinGaloisStruct12 n 10 ^ _ + 2; omega
  have : ∀ i, NeZero (size n s i) := fun i => ⟨by have := norm_le_lem_540 i; omega⟩
  have h_lt_hyp_2028 : ∀ i < n, 2 * ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have e : 3 * n + 51 - i = 3 * n + 51 - (i + 1) + 1 := by omega
    show 2 * (s.matrix_linear_le_lem_4 n 10 (3 * n + 51 - (i + 1)) : ℝ) * s.J ^ 45 ≤ s.matrix_linear_le_lem_4 n 10 (3 * n + 51 - i)
    rw [e]
    exact log_height_finrank_log_le_lem_8 _
  have core_arithmetic_exists_lem_630 : ∀ i < n, ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have := h_lt_hyp_2028 i hi
    have : (0 : ℝ) ≤ (size n s (i + 1) : ℕ) * s.J ^ 45 := by positivity
    linarith
  have coeff_ne_zero_of_val_lem : ∀ i < n, size n s i ≠ size n s (i + 1) := fun i hi h => by
    have h1 := h_lt_hyp_2028 i hi
    rw [h] at h1
    have h2 : (2 : ℝ) ≤ size n s (i + 1) := by exact_mod_cast norm_le_lem_540 (i + 1)
    nlinarith
  have hmono : ∀ i, size n s i ≤ size n s 0 := by
    have hm : Monotone (s.matrix_linear_le_lem_4 n 10) := monotone_nat_of_le_succ fun k => by
      have := log_height_finrank_log_le_lem_8 k
      have : (s.matrix_linear_le_lem_4 n 10 k : ℝ) ≤ s.matrix_linear_le_lem_4 n 10 (k + 1) := by
        nlinarith [(Nat.cast_nonneg (s.matrix_linear_le_lem_4 n 10 k) : (0 : ℝ) ≤ _)]
      exact_mod_cast this
    exact fun i => hm (by omega)
  obtain ⟨c₀, -, -⟩ := core_arithmetic_lt_lem_342 norm_le_lem_540 coeff_ne_zero_of_val_lem (coreArithmeticDef_296 norm_le_lem_540 coeff_ne_zero_of_val_lem fun _ => 0) ∅
  obtain ⟨c₁, hc₁, h_step_hyp_21604⟩ := core_arithmetic_lt_lem_342 norm_le_lem_540 coeff_ne_zero_of_val_lem c₀
      (Finset.univ.image fun i : Fin n => c₀.name i)
  set I₁ := Finset.univ.image fun i : Fin n => c₀.name i
  have mem₁ : ∀ i < n, c₁.name i ∈ I₁ := fun i hi => by
    simp only [Chain2.name, hc₁ i hi]
    exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  set Z := fun ω (i : Fin n) => c₁.X i ω
  have IsConvexMeasureExistsPred82 : Loc Z := (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I₁).convex_measure_eq_lem_7476 (core_arithmetic_eq_lem_2310 mem₁)
  have hH : H Z ≤ coeff_abs_eq_zero_lem s ^ 2 / 400 := by
    refine (Heights.ConvexMeasureNs320.log_card_le_lem_28 IsConvexMeasureExistsPred82).trans ?_
    have hQ : (Fintype.card (∀ i : Fin n, ZMod (size n s i)) : ℝ) ≤ (size n s 0 : ℝ) ^ n := by
      rw [Fintype.card_pi]
      simp only [ZMod.card]
      have : ∏ i : Fin n, size n s i ≤ size n s 0 ^ n := by
        simpa using Finset.prod_le_pow_card Finset.univ (fun i : Fin n => size n s i)
            (size n s 0) fun i _ => hmono i
      exact_mod_cast this
    calc Real.log (Fintype.card (∀ i : Fin n, ZMod (size n s i))) ≤
          Real.log ((size n s 0 : ℝ) ^ n) :=
          Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hQ
      _ = n * Real.log (size n s 0) := Real.log_pow _ _
      _ ≤ coeff_abs_eq_zero_lem s ^ 2 / 400 := by linarith
  obtain ⟨C', rfl, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_56 hd 1 (by have := K.prop_fld_234; omega)
  obtain ⟨w, hw, h_step_hyp_40286⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 matrix_linear_eq_of_mvpoly_poly_lem_12 s hadm.ok Z IsConvexMeasureExistsPred82 (by nlinarith)
  set ℓ := zmodDef_76 (IsConvexMeasureLePred s) s.idealNormIdealDiscrDef_2
  have hlo : (ℓ : ℝ) ≤ s.lam := by
    have : (0 : ℝ) ≤ IsConvexMeasureLePred s := by unfold IsConvexMeasureLePred; positivity
    have h_log_ne_zero_hyp : ((s.idealNormIdealDiscrDef_2 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
    show ((lo (IsConvexMeasureLePred s) s.idealNormIdealDiscrDef_2).toNNReal : ℝ) ≤ s.lam
    rw [Real.coe_toNNReal', lo, h_log_ne_zero_hyp]
    exact max_le (by nlinarith) (by linarith)
  have hF : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) ≤ coeff_abs_eq_zero_lem s / 20 :=
    (abs_le_of_sq_le_sq' (by rw [convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82]; nlinarith) (by positivity)).2
  have start : IsCoreArithmeticExistsPred46 d T 0 := by
    obtain ⟨-, -, -, -, -, -, hinv⟩ := hnum 0 (by simp; positivity)
    refine ⟨c₁, I₁, ℓ • w, fun p => ℓ • IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W Z, ⟨?_, mem₁, fun p g hg => ?_, ?_⟩, ?_, ?_⟩
    · refine (hw.smul hd ℓ).mono ?_ ?_ <;> push_cast <;> nlinarith [ℓ.2]
    · rw [smul_comm, (convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82).mono (core_arithmetic_eq_lem_2310 mem₁) g hg]
    · refine ConvexMeasureNs2124.core_arithmetic_eq_lem_180 (by simp) fun p => ⟨?_, ?_⟩
      · rw [MatrixLinearNs110.convex_measure_eq_lem_6320, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, ConvexMeasureIncNs.convex_measure_iff_lem_276 _ IsConvexMeasureExistsPred82, ← convex_measure_eq_lem_3152 p.1 IsConvexMeasureExistsPred82, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
        have h1 := (convex_measure_le_lem_2554 p.1 w _).trans h_step_hyp_40286
        have h2 : s.lam * s.convexMeasureDef_126 1 = 1 := by
          rw [Sc.convexMeasureDef_126, pow_one, mul_inv_cancel₀ (by linarith)]
        push_cast
        nlinarith [ℓ.2, dist_nonneg (x := A.primeDef_126 p.1 w) (y := A.primeDef_126 p.1 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z))]
      · have := h_step_hyp_44268 (T.low p) c₁ (h_step_hyp_22446 hadm p).1
            (h_step_hyp_22446 hadm p).2.1 core_arithmetic_exists_lem_630 norm_le_lem_540 mem₁
        convert this using 2
        simp
    · exact h_step_hyp_21604
    · have hw' : norm_integral_eq_of_measurable_lem w ≤ coeff_abs_eq_zero_lem s / 20 + s.convexMeasureDef_126 1 := by
        have : norm_integral_eq_of_measurable_lem w ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) + dist w (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) :=
          (dist_triangle w (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) 0).trans_eq (add_comm _ _)
        linarith
      have h1 : s.convexMeasureDef_126 1 ≤ coeff_abs_eq_zero_lem s / 20 := by simpa [Sc.convexMeasureDef_126] using hinv
      have h3 : norm_integral_eq_of_measurable_lem (ℓ • w) ≤ s.lam * coeff_abs_eq_zero_lem s / 10 := by
        rw [convex_measure_eq_lem_6884]
        nlinarith [ℓ.2, convex_measure_eq_zero_lem_728 w]
      have h4 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h3 2
      push_cast
      linarith
  have bound : ∀ k, IsCoreArithmeticExistsPred46 d T k → 50 * expDef_4 n a s ^ 2 * k ≤ coeff_abs_eq_zero_lem s ^ 4 := by
    rintro k ⟨c, I, u, uo, -, -, hN⟩
    have h1 : (k : ℝ) * (tau_2 n a s ^ 2 / 2) * (100 * coeff_abs_eq_zero_lem s ^ 2) ≤
        (s.lam * coeff_abs_eq_zero_lem s / 10) ^ 2 * (100 * coeff_abs_eq_zero_lem s ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem u)]) (by positivity)
    have h2 : (k : ℝ) * (tau_2 n a s ^ 2 / 2) * (100 * coeff_abs_eq_zero_lem s ^ 2) =
        50 * expDef_4 n a s ^ 2 * k * s.lam ^ 2 := by
      rw [h_eq_hyp_2368]; field_simp; ring
    have h3 : (s.lam * coeff_abs_eq_zero_lem s / 10) ^ 2 * (100 * coeff_abs_eq_zero_lem s ^ 2) = coeff_abs_eq_zero_lem s ^ 4 * s.lam ^ 2 := by ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (by linarith) 2)
  refine core_arithmetic_prop_lem_28 ⌊coeff_abs_eq_zero_lem s ^ 4 / (50 * expDef_4 n a s ^ 2)⌋₊ start
      (fun k hk => Nat.le_floor ?_) fun k hk => ?_
  · rw [le_div_iff₀ (by positivity)]
    linarith [bound k hk]
  obtain ⟨c, I, u, uo, hS, h_step_hyp_15418, hN⟩ := hk
  obtain ⟨hR, hB, hΨ, hτ, h_le_hyp_12106, h_step_hyp_26950, -⟩ := hnum k (bound k ⟨c, I, u, uo, hS, h_step_hyp_15418, hN⟩)
  rw [← h_eq_hyp_2368] at hΨ hτ
  rw [← hti] at h_le_hyp_12106 h_step_hyp_26950
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem u ≤ 3 / 2 * s.lam * coeff_abs_eq_zero_lem s := by
    have h2 : norm_integral_eq_of_measurable_lem u ^ 2 ≤ (s.lam * coeff_abs_eq_zero_lem s / 10) ^ 2 := by
      nlinarith [mul_nonneg core_arithmetic_exists_lem_758 (sq_nonneg (tau_2 n a s))]
    have h3 := mul_pos (by linarith : 0 < s.lam) matrix_linear_exists_lem_1318
    have := (abs_le_of_sq_le_sq' h2 (by linarith)).2
    linarith
  choose Ψ u' h_step_hyp_7286 hst h_exists_hyp_268 hper using h_step_hyp_29880 T hd hadm hS (by linarith)
      (by linarith) h_step_hyp_16176 h_step_hyp_15418
  by_cases h_eq_hyp_6070 : ∃ i, tau_2 n a s ^ 2 < Ψ i
  · right
    obtain ⟨i, hi⟩ := h_eq_hyp_6070
    obtain ⟨c', hc', h_step_hyp_6466⟩ := core_arithmetic_lt_lem_342 norm_le_lem_540 coeff_ne_zero_of_val_lem c (insert (c.name n) I)
    refine ⟨c', insert (c.name n) I, u' i, h_step_hyp_7286 i,
      core_arithmetic_prop_lem_3924 (core_arithmetic_prop_lem_3122 (hst i) ?_ ?_ ?_ ?_ ?_) hc', h_step_hyp_6466, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [h_exists_hyp_268 i]
  · left
    have h_step_hyp_47216 : ∀ i, Ψ i ≤ tau_2 n a s ^ 2 := fun i => not_lt.1 fun h => h_eq_hyp_6070 ⟨i, h⟩
    have h_le_hyp_8702 : 0 ≤ tau_2 n a s := by linarith
    refine ⟨c, I, u, uo, core_arithmetic_prop_lem_3122 hS (by linarith) (by linarith) h_step_hyp_26950 (by linarith)
        (by linarith), h_step_hyp_15418,
      (ConvexMeasureNs2124.convex_measure_eq_lem_962 hper).mono h_le_hyp_12106 fun p hp i => (hp i).trans ?_⟩
    have := (Real.sqrt_le_sqrt (h_step_hyp_47216 i)).trans_eq (Real.sqrt_sq h_le_hyp_8702)
    linarith

end Arithmetic2.E.CoreArithmeticNs4020

end

end
