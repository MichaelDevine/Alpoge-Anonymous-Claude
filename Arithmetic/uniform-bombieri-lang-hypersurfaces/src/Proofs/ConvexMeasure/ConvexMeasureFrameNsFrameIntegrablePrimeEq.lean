module

public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M)

section h_step_hyp_25340
variable {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') {d : ArtinGaloisStruct14 p} (hd : d ≠ 0)
omit [Fact p.Prime] in
theorem integrable_prime_eq_zero_lem_2 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) := h
include hγ
omit [Fact p.Prime] in
theorem integrable_eq_lem_228 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ((integrable_prime_eq_zero_lem_2 h).mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
include hγ' in
theorem integrable_abs_integral_eq_lem {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := integrable_eq_lem_228 (hγ.mul hγ') h
include hd
include hγ' in
theorem convex_measure_eq_zero_lem_586 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  B.convex_measure_eq_zero_lem_586 hγ hγ' ((integrable_prime_eq_zero_lem_2 B.convex_measure_eq_zero_lem_168).mono h) hd
theorem abs_eq_zero_lem_248 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [convex_measure_eq_zero_lem_586 B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], B.convex_measure_eq_lem_2454 hγ 0 hd, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
include hγ' in
theorem convex_measure_le_of_abs_lem {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have i₁ := integrable_abs_integral_eq_lem hγ hγ B.convex_measure_eq_zero_lem_168
  have i₂ := integrable_abs_integral_eq_lem hγ' hγ' B.convex_measure_eq_zero_lem_168
  have i₃ := (integrable_abs_integral_eq_lem hγ hγ' B.convex_measure_eq_zero_lem_168).const_mul 2
  have i₄ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) B.m := i₁.add i₂
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, B.lin_indep_integral_zmod_eq_zero_lem_2 hγ hγ hd, B.lin_indep_integral_zmod_eq_zero_lem_2 hγ' hγ' hd, B.lin_indep_integral_zmod_eq_zero_lem_2 hγ hγ' hd,
    ← integral_const_mul, ← integral_add i₁ i₂, ← integral_sub i₄ i₃, mul_pow,
    Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (i₄.sub i₃) (integrable_const _) ((integrable_prime_eq_zero_lem_2 B.convex_measure_eq_zero_lem_168).mono fun μ hμ => ?_)
  have := sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  beta_reduce
  linarith
end h_step_hyp_25340

section Frame
variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
theorem convex_measure_mem_lem_48 (h : s ≠ t) : ∃ 𝒦 : Set M.F, CoreArithmeticNs488 𝒦 ∧ ∀ γ, ConvexMeasureNs1140 p γ → matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s ∈ 𝒦 ∧ matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t ∈ 𝒦 := by
  obtain ⟨φ, fin, dual⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_18 _ (lin_indep_zmod_eq_lem_14 h)
  obtain ⟨𝒦, flat, mem, -⟩ := B.convex_measure_mem_lem_68 _ φ fin dual
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩
def zmodZmodDef_6 (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty
theorem convex_measure_ne_of_zmod_lem (t : OnePoint (ZMod p)) : zmodZmodDef_6 t ≠ t := by induction t <;> simp [zmodZmodDef_6]
include hγ
theorem convex_measure_ne_lem_114 (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [V, V, B.convex_measure_eq_lem_2454 hγ c (matrix_linear_ne_zero_lem 0), B.convex_measure_eq_lem_2454 hγ c (matrix_linear_ne_zero_lem 1), convex_measure_eq_lem_5054]
include hγ'
theorem convex_measure_eq_lem_6634 {β β'} (hβ : ConvexMeasureNs1140 p β) (hβ' : ConvexMeasureNs1140 p β') (h : s ≠ t) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' t ⊞₂ (matrix_linear_prop_of_mvpoly_poly_lem_16 B β s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B β' t) = matrix_linear_prop_of_mvpoly_poly_lem_16 B (γ + β) s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := convex_measure_mem_lem_48 B h
  rw [flat.convex_measure_eq_lem_4540 (mem _ hγ).1 (mem _ hγ').2 (mem _ hβ).1 (mem _ hβ').2,
    ← B.convex_measure_eq_lem_6122 hγ hβ (matrix_linear_ne_zero_of_zmod_lem_20 s), ← B.convex_measure_eq_lem_6122 hγ' hβ' (matrix_linear_ne_zero_of_zmod_lem_20 t)]
theorem convex_measure_eq_lem_3098 : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  have h := convex_measure_ne_of_zmod_lem (p := p) OnePoint.infty
  rw [(matrix_linear_eq_zero_lem_1516 B (hγ.add hγ') h).1, (matrix_linear_eq_zero_lem_1516 B hγ h).1, (matrix_linear_eq_zero_lem_1516 B hγ' h).1, convex_measure_eq_lem_6634 B hγ hγ hγ' hγ' h]
theorem integral_eq_lem_154 (t) : tensorLiouvilleDef_126 (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  obtain ⟨𝒦, flat, mem⟩ := convex_measure_mem_lem_48 B (convex_measure_ne_of_zmod_lem t)
  rw [(matrix_linear_eq_zero_lem_1516 B hγ' (convex_measure_ne_of_zmod_lem t)).1, flat.add _ (mem _ hγ').1 _ (mem _ hγ').2 _ (mem _ hγ).2,
    integral_eq_lem_74 B hγ hγ', integral_eq_lem_74 B hγ hγ']
  simp [(convex_measure_ne_of_zmod_lem t).symm]
theorem convex_measure_le_of_abs_lem_6 {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  have h₀ := convex_measure_le_of_abs_lem B hγ hγ' (matrix_linear_ne_zero_lem 0) hε h
  have h₁ := convex_measure_le_of_abs_lem B hγ hγ' (matrix_linear_ne_zero_lem 1) hε h
  exact (convex_measure_eq_lem_7224 _ _ _ _).trans (by linarith)
end Frame

def IsAbsZmodZmodExistsPred (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, ConvexMeasureNs1140 p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, ConvexMeasureNs1140 p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (matrix_linear_prop_of_mvpoly_poly_lem_16 B b t, hyp B b (zmodZmodDef_6 t))}
theorem convex_measure_prop_of_zmod_lem (σ : ℝ → OnePoint (ZMod p)) : CoreArithmeticNs498 (IsAbsZmodZmodExistsPred B σ) where
  matrix_linear_eq_lem_3368 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    exacts [matrix_linear_ne_zero_lem_712 B ha, B.matrix_linear_eq_lem_3368 hb (matrix_linear_eq_of_zmod_lem_28 _) (lin_indep_zmod_ne_zero_lem (convex_measure_ne_of_zmod_lem t))]
  polynomial_rings_prop_lem_2038 := by
    have ne := convex_measure_ne_of_zmod_lem (p := p) OnePoint.infty
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, hσ, rfl⟩)
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', -, rfl⟩)
      · rw [(matrix_linear_eq_zero_lem_1516 B ha ne).1, (matrix_linear_eq_zero_lem_1516 B ha ne).2]
        exact ⟨ConvexMeasureNs1122.box (matrix_linear_ne_zero_lem_712 B ha') (matrix_linear_prop_lem_1964 B ha' ha _).2.1 (matrix_linear_prop_lem_1964 B ha' ha _).2.1,
          ConvexMeasureNs1122.box (matrix_linear_ne_zero_lem_712 B ha') (matrix_linear_prop_lem_1964 B ha' ha _).2.2 (matrix_linear_prop_lem_1964 B ha' ha _).2.2⟩
      · have o := B.matrix_linear_eq_lem_3368 hb' (matrix_linear_eq_of_zmod_lem_28 _) (lin_indep_zmod_ne_zero_lem (convex_measure_ne_of_zmod_lem t'))
        have k := convex_measure_prop_lem_638 o (matrix_linear_ne_zero_lem_712 B ha) (((matrix_linear_ne_zero_lem_712 B ha).polynomial_rings_iff_lem_330 _).2 (matrix_linear_prop_lem_1964 B ha hb' t').2.1)
          (((matrix_linear_ne_zero_lem_712 B ha).polynomial_rings_iff_lem_330 _).2 (matrix_linear_prop_lem_1964 B ha hb' (zmodZmodDef_6 t')).2.2)
        exact ⟨(o.polynomial_rings_iff_lem_330 _).1 k.1, (o.polynomial_rings_iff_lem_330 _).1 k.2⟩
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', hσ', rfl⟩)
      · exact ⟨(matrix_linear_prop_lem_1964 B ha' hb t).2.1, (matrix_linear_prop_lem_1964 B ha' hb _).2.2⟩
      rcases eq_or_ne t t' with rfl | h
      · simp [ConvexMeasureNs1122, integral_eq_lem_74 B hb hb', integral_eq_lem_88 B hb hb', integral_eq_lem_40 B hb hb', convex_measure_eq_lem_500 (hyp B b _) (matrix_linear_prop_of_mvpoly_poly_lem_16 B b' t),
          integral_eq_lem_88 B hb' hb, (convex_measure_ne_of_zmod_lem t).symm, mul_comm]
      · have h0 : ∀ μ, b μ * b' μ = 0 := fun μ => by_contra fun e =>
          h ((hσ μ (left_ne_zero_of_mul e)).symm.trans (hσ' μ (right_ne_zero_of_mul e)))
        have h_deriv_hyp_28 : ∀ μ, b' μ * b μ = 0 := fun μ => mul_comm (b μ) _ ▸ h0 μ
        simp [ConvexMeasureNs1122, matrix_linear_eq_zero_lem_750 B hb hb' h0, convex_measure_eq_lem_500 (hyp B b _) (matrix_linear_prop_of_mvpoly_poly_lem_16 B b' t'), matrix_linear_eq_zero_lem_750 B hb' hb h_deriv_hyp_28]
theorem abs_zmod_eq_lem_12 {B : ConvexMeasureNs198 p M} {y : M.F} (h : B.ConvexMeasureNs1268 y) (σ) : ConvexMeasureNs1696 (IsAbsZmodZmodExistsPred B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  exacts [(matrix_linear_eq_zero_lem_924 ha h).matrix_linear_prop_lem_1964 ha, (matrix_linear_eq_zero_lem_924 hb h).tac_step_8 hb (convex_measure_ne_of_zmod_lem t)]

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun t => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t
def sumZmodZmodDef (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ := 2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)
structure MatrixLinearNs364 (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : Prop where
  base : ConvexMeasureNs1140 p a
  abelian_heights_eq_lem_3072 : ∀ t, ConvexMeasureNs1140 p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

namespace MatrixLinearNs364
variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0} (h : MatrixLinearNs364 σ a b)
  {s t : OnePoint (ZMod p)}
include h
theorem convex_measure_mem_lem_284 : V B a ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B σ) := (convex_measure_prop_of_zmod_lem B σ).convex_measure_mem_lem_12 (.inl ⟨a, h.base, rfl⟩)
theorem convex_measure_mem_lem_322 (t) : matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B σ) :=
  (convex_measure_prop_of_zmod_lem B σ).convex_measure_mem_lem_12 (.inr ⟨b t, t, h.abelian_heights_eq_lem_3072 t, h.supp t, rfl⟩)
theorem convex_measure_mem_lem_12 : field B a b ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B σ) :=
  (convex_measure_prop_of_zmod_lem B σ).core_arithmetic_prop_lem_440.box _ (h.convex_measure_mem_lem_284 B) _ ((convex_measure_prop_of_zmod_lem B σ).core_arithmetic_prop_lem_440.core_arithmetic_mem_lem_430 fun t _ => h.convex_measure_mem_lem_322 B t)
theorem convex_measure_eq_lem_6656 (h' : MatrixLinearNs364 σ a' b') : field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (convex_measure_prop_of_zmod_lem B σ).core_arithmetic_prop_lem_440
  rw [field, field, field, flat.convex_measure_eq_lem_4540 (h.convex_measure_mem_lem_284 B) (flat.core_arithmetic_mem_lem_430 fun t _ => h.convex_measure_mem_lem_322 B t) (h'.convex_measure_mem_lem_284 B)
    (flat.core_arithmetic_mem_lem_430 fun t _ => h'.convex_measure_mem_lem_322 B t), convex_measure_eq_lem_3098 B h.base h'.base,
    ← flat.convex_measure_eq_lem_5844 (fun t _ => h.convex_measure_mem_lem_322 B t) fun t _ => h'.convex_measure_mem_lem_322 B t]
  exact congrArg _ (convex_measure_eq_lem_5068 fun t _ => B.convex_measure_eq_lem_6122 (h.abelian_heights_eq_lem_3072 t) (h'.abelian_heights_eq_lem_3072 t) (matrix_linear_ne_zero_of_zmod_lem_20 t))
theorem convex_measure_eq_zero_lem_126 {y : M.F} (hy : B.ConvexMeasureNs1268 y) : tensorLiouvilleDef_126 y (field B a b) = 0 := by
  have cone := (convex_measure_prop_of_zmod_lem B σ).abs_eq_zero_lem_356 (abs_zmod_eq_lem_12 hy σ)
  have mvpoly_poly_abs_eq_lem_20 : ∀ γ, ConvexMeasureNs1140 p γ → ∀ t, tensorLiouvilleDef_126 y (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t) = 0 := fun γ hγ t => (hy.convex_measure_ne_zero_lem_166 hγ).1 _ (matrix_linear_ne_zero_of_zmod_lem_20 t)
  refine (cone.box _ ⟨h.convex_measure_mem_lem_284 B, ?_⟩ _ (cone.core_arithmetic_prop_lem_1546 fun t _ => ⟨h.convex_measure_mem_lem_322 B t, mvpoly_poly_abs_eq_lem_20 _ (h.abelian_heights_eq_lem_3072 t) t⟩)).2
  have pos := matrix_linear_eq_zero_lem_924 h.base hy
  have pair := matrix_linear_eq_zero_lem_1516 B h.base (convex_measure_ne_of_zmod_lem OnePoint.infty)
  have h₁ : 0 ≤ tensorLiouvilleDef_126 y (V B a) := pair.1 ▸ core_arithmetic_le_lem_5054 (pos _).1 (pos _).1
  have h₂ : 0 ≤ tensorLiouvilleDef_126 y (V' B a) := pair.2 ▸ core_arithmetic_le_lem_5054 (pos _).2 (pos _).2
  linarith [(matrix_linear_ne_zero_lem_712 B h.base).convex_measure_iff_lem_230 y]
open Classical in
theorem convex_measure_eq_lem_2094 (hst : s ≠ t) : field B a b = matrix_linear_prop_of_mvpoly_poly_lem_16 B (a + b s) s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B (a + b t) t ⊞₂
    core_arithmetic_prop_lem_1546 ((Finset.univ.erase s).erase t) fun u => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b u) u := by
  have flat := (convex_measure_prop_of_zmod_lem B σ).core_arithmetic_prop_lem_440
  rw [field, flat.convex_measure_eq_lem_4176 hst (h.convex_measure_mem_lem_322 B), ← flat.convex_measure_eq_lem_18 (h.convex_measure_mem_lem_284 B)
    (flat.box _ (h.convex_measure_mem_lem_322 B s) _ (h.convex_measure_mem_lem_322 B t)) (flat.core_arithmetic_mem_lem_430 fun u _ => h.convex_measure_mem_lem_322 B u),
    (matrix_linear_eq_zero_lem_1516 B h.base hst).1, convex_measure_eq_lem_6634 B h.base h.base (h.abelian_heights_eq_lem_3072 s) (h.abelian_heights_eq_lem_3072 t) hst]
theorem convex_measure_eq_lem_4650 (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = matrix_linear_prop_of_mvpoly_poly_lem_16 B (a + b s) s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B (a + b t) t := by
  rw [h.convex_measure_eq_lem_2094 B hst, convex_measure_eq_zero_lem_840, convex_measure_eq_lem_2852]
  intro u hu
  simp only [Finset.mem_erase] at hu
  exact abs_eq_zero_lem_248 B (h.abelian_heights_eq_lem_3072 u) (matrix_linear_ne_zero_of_zmod_lem_20 u) (h0 u hu.2.1 hu.1)
theorem convex_measure_eq_lem_7366 (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B (b s) s := by
  rw [field, (convex_measure_prop_of_zmod_lem B σ).core_arithmetic_prop_lem_440.convex_measure_eq_lem_1656 (u := fun t => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t) (Finset.mem_univ s) (h.convex_measure_mem_lem_322 B s)
    fun u _ hu => abs_eq_zero_lem_248 B (h.abelian_heights_eq_lem_3072 u) (matrix_linear_ne_zero_of_zmod_lem_20 u) (h0 u hu)]
theorem card_zmod_le_of_abs_lem {σ'} (h' : MatrixLinearNs364 σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) : dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  rw [add_mul]
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add (convex_measure_le_of_abs_lem_6 B h.base h'.base hε ha) ((sum_le_lem_206 _ _ _).trans ?_))
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun t _ => convex_measure_le_of_abs_lem B (h.abelian_heights_eq_lem_3072 t) (h'.abelian_heights_eq_lem_3072 t) (matrix_linear_ne_zero_of_zmod_lem_20 t) hε (hb t)
theorem integrable_eq_lem {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => sumZmodZmodDef (a μ) fun t => b t μ) m :=
  ((integrable_abs_integral_eq_lem h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((integrable_abs_integral_eq_lem (h.abelian_heights_eq_lem_3072 t) h.base hm).const_mul 2).add (integrable_abs_integral_eq_lem (h.abelian_heights_eq_lem_3072 t) (h.abelian_heights_eq_lem_3072 t) hm))
theorem integral_eq_lem_198 : norm_integral_eq_of_measurable_lem (field B a b) ^ 2 = ∫ μ, sumZmodZmodDef (a μ) (fun t => b t μ) ∂B.m := by
  classical
  have flat := (convex_measure_prop_of_zmod_lem B σ).core_arithmetic_prop_lem_440
  have mem := fun t (_ : t ∈ Finset.univ) => h.convex_measure_mem_lem_322 B t
  have submoduleDef_46 : tensorLiouvilleDef_126 (V B a) (V B a) = 2 * ∫ μ, (a μ * a μ : ℝ) ∂B.m := by
    have pair := (matrix_linear_eq_zero_lem_1516 B h.base (convex_measure_ne_of_zmod_lem OnePoint.infty)).1
    have add := ConvexMeasureNs1122.convex_measure_eq_lem_5946 (matrix_linear_ne_zero_lem_712 B h.base) (matrix_linear_prop_lem_1964 B h.base h.base (zmodZmodDef_6 OnePoint.infty)).2.1
      (matrix_linear_prop_lem_1964 B h.base h.base OnePoint.infty).2.1
    rw [← pair, convex_measure_eq_lem_500 _ (matrix_linear_prop_of_mvpoly_poly_lem_16 B a _), convex_measure_eq_lem_500 _ (matrix_linear_prop_of_mvpoly_poly_lem_16 B a _), integral_eq_lem_154 B h.base h.base,
      integral_eq_lem_154 B h.base h.base] at add
    rw [add, two_mul]
  have matrixDef_200 : ∀ t, tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun u => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b u) u) (matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t) = ∫ μ, (b t μ * b t μ : ℝ) ∂B.m :=
    fun t => by simp [convex_measure_eq_lem_500 _ (matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t), flat.abs_sum_le_lem_160 (h.convex_measure_mem_lem_322 B t) mem, integral_eq_lem_74 B (h.abelian_heights_eq_lem_3072 t) (h.abelian_heights_eq_lem_3072 _)]
  have matrixLinearDef_1286 : ∀ t, tensorLiouvilleDef_126 (V B a) (matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t) = ∫ μ, (b t μ * a μ : ℝ) ∂B.m :=
    fun t => by rw [convex_measure_eq_lem_500, integral_eq_lem_154 B (h.abelian_heights_eq_lem_3072 t) h.base]
  have i₁ := (integrable_abs_integral_eq_lem h.base h.base B.convex_measure_eq_zero_lem_168).const_mul 2
  have i₂ := fun t => (integrable_abs_integral_eq_lem (h.abelian_heights_eq_lem_3072 t) h.base B.convex_measure_eq_zero_lem_168).const_mul 2
  have i₃ := fun t => integrable_abs_integral_eq_lem (h.abelian_heights_eq_lem_3072 t) (h.abelian_heights_eq_lem_3072 t) B.convex_measure_eq_zero_lem_168
  have i₄ : ∀ t, Integrable (fun μ => (2 * (b t μ * a μ) + b t μ * b t μ : ℝ)) B.m := fun t => (i₂ t).add (i₃ t)
  rw [field, convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, submoduleDef_46, flat.abs_sum_le_lem_160 (flat.core_arithmetic_mem_lem_430 mem) mem,
    flat.abs_sum_le_lem_160 (h.convex_measure_mem_lem_284 B) mem]
  simp only [matrixDef_200, matrixLinearDef_1286, sumZmodZmodDef]
  rw [integral_add i₁ (integrable_finsetSum _ fun t _ => i₄ t), integral_finsetSum _ fun t _ => i₄ t]
  simp only [integral_add (i₂ _) (i₃ _), integral_const_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end MatrixLinearNs364

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs
