module

public import Proofs.ConvexMeasure.ConvexMeasureFrameNsFrameIntegrablePrimeEq
public import Proofs.ConvexMeasure.ConvexMeasureFrameNsThreeHom

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

def polynomial_rings_prop_of_mvpoly_poly_lem_412 (γ : ℝ → ℝ≥0) : M.F := field B (hom (ArtinGaloisStruct12 N) γ) fun t => hom (abelian_heights_eq_lem_3072 N s t) γ
def derivDef_6 (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := val_exists_lem N (γ μ / μ.toNNReal) s

theorem convex_measure_eq_lem_5962 (hγ : ConvexMeasureNs1140 p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    MatrixLinearNs364 (derivDef_6 N s γ') (hom (ArtinGaloisStruct12 N) γ) fun t => hom (abelian_heights_eq_lem_3072 N s t) γ where
  base := (card_prop_lem_12 N).convex_measure_eq_lem_3674 hγ
  abelian_heights_eq_lem_3072 t := (card_prop_lem_16 N s t).convex_measure_eq_lem_3674 hγ
  supp t μ h0 := by rw [derivDef_6, ← h μ (convex_measure_ne_zero_lem_44 N s t h0).1, (convex_measure_ne_zero_lem_44 N s t h0).2]
theorem convex_measure_eq_zero_lem_160 (hγ : ConvexMeasureNs1140 p γ) : MatrixLinearNs364 (derivDef_6 N s γ) (hom (ArtinGaloisStruct12 N) γ) fun t => hom (abelian_heights_eq_lem_3072 N s t) γ :=
  convex_measure_eq_lem_5962 N s hγ fun _ _ => rfl
theorem convex_measure_eq_lem_1348 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    MatrixLinearNs364 (derivDef_6 N s (γ + γ')) (hom (ArtinGaloisStruct12 N) γ) (fun t => hom (abelian_heights_eq_lem_3072 N s t) γ) ∧
      MatrixLinearNs364 (derivDef_6 N s (γ + γ')) (hom (ArtinGaloisStruct12 N) γ') fun t => hom (abelian_heights_eq_lem_3072 N s t) γ' :=
  ⟨convex_measure_eq_lem_5962 N s hγ fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_left h],
    convex_measure_eq_lem_5962 N s hγ' fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_right h]⟩
theorem complex_analytic_eq_lem_464 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s (γ + γ') = polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ ⊞₂ polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ' := by
  have parts := convex_measure_eq_lem_1348 N s hγ hγ' h0
  simp only [polynomial_rings_prop_of_mvpoly_poly_lem_412, (card_prop_lem_12 N).abs_lt_lem_426 h0, (card_prop_lem_16 N s _).abs_lt_lem_426 h0]
  exact parts.1.convex_measure_eq_lem_6656 B parts.2
theorem convex_measure_eq_lem_5866 {I : Set ℝ} (hγ : ConvexMeasureNs1140 p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s (ω • γ) = ArtinGaloisStruct12 N ω • V B γ ⊞₂ zmodZmodDef_264 N ω • matrix_linear_prop_of_mvpoly_poly_lem_16 B γ (val_exists_lem N ω s) := by
  have core_arithmetic_eq_lem_21670 : ∀ t, hom (abelian_heights_eq_lem_3072 N s t) (ω • γ) = abelian_heights_eq_lem_3072 N s t ω • γ := fun t => hI ▸ convex_measure_eq_lem_1504 _ (card_prop_lem_16 N s t).zero ω I
  have convex_measure_mem_lem_62 : hom (ArtinGaloisStruct12 N) (ω • γ) = ArtinGaloisStruct12 N ω • γ := hI ▸ convex_measure_eq_lem_1504 _ (card_prop_lem_12 N).zero ω I
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_412, (convex_measure_eq_zero_lem_160 N s (hγ.smul ω)).convex_measure_eq_lem_7366 B (s := val_exists_lem N ω s) fun u hu μ _ => by simp [core_arithmetic_eq_lem_21670, abelian_heights_eq_lem_3072, hu.symm],
    convex_measure_mem_lem_62, core_arithmetic_eq_lem_21670, convex_measure_ne_lem_114 B hγ, matrix_linear_prop_of_mvpoly_poly_lem_16, B.convex_measure_eq_lem_2454 hγ _ (matrix_linear_ne_zero_of_zmod_lem_20 _)]
  simp [abelian_heights_eq_lem_3072]
theorem core_arithmetic_prop_of_zmod_lem_58 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ) (polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have IsSumZmodLePred8 : ∀ f, ConvexMeasureThreeNs N.card f → ∀ μ ∈ Set.Ico 1 (p : ℝ), |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε :=
    fun f hf μ hμ => (hf.prime_abs_le_lem_10 (zero_lt_one.trans_le hμ.1)).trans
      (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact (convex_measure_eq_zero_lem_160 N s hγ).card_zmod_le_of_abs_lem B (convex_measure_eq_zero_lem_160 N s hγ') (by positivity) (IsSumZmodLePred8 _ (card_prop_lem_12 N))
    fun t => IsSumZmodLePred8 _ (card_prop_lem_16 N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.ConvexMeasureNs1268 (y v))
def ConvexMeasureNs22 (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  zmodDef_6 p N (fun v => matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v ⊞₂ y v) s = polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ ⊞₂ zmodDef_6 p N y s

theorem convex_measure_eq_lem_1054 : ConvexMeasureNs22 B N s y 0 := by
  have h0 : ConvexMeasureNs1140 p 0 := .const 0
  have zmod_eq_of_measurable_lem_2 := convex_measure_eq_lem_5866 B N s (I := ∅) h0 (Set.indicator_empty _).symm 0
  rw [_root_.zero_smul, (card_prop_lem_12 N).zero, card_abs_eq_zero_lem_6, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852] at zmod_eq_of_measurable_lem_2
  rw [ConvexMeasureNs22, zmod_eq_of_measurable_lem_2, convex_measure_eq_lem_2438]
  exact convex_measure_eq_lem_7684 N s fun v _ => by rw [matrix_linear_prop_of_mvpoly_poly_lem_16, abs_eq_zero_lem_248 B h0 (matrix_linear_ne_zero_of_zmod_lem_20 v) fun _ _ => rfl, convex_measure_eq_lem_2438]
include hy
theorem ConvexMeasureNs22.convex_measure_prop_lem_552 {I : Set ℝ} (hγ : ConvexMeasureNs1140 p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : ConvexMeasureNs1140 p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : ConvexMeasureNs22 B N s y γ') : ConvexMeasureNs22 B N s y (ω • γ + γ') := by
  have h_deriv_hyp_28 : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (γ μ), h0, mul_zero]
  have IsConvexMeasureExistsPred58 : ∀ v ∈ N, matrix_linear_prop_of_mvpoly_poly_lem_16 B (ω • γ + γ') v ⊞₂ y v = ω • matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v ⊞₂ (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' v ⊞₂ y v) := fun v core_arithmetic_eq_lem_15176 => by
    have mem : ∀ β, ConvexMeasureNs1140 p β → matrix_linear_prop_of_mvpoly_poly_lem_16 B β v ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B fun _ => v) := fun β hβ =>
      (convex_measure_prop_of_zmod_lem B _).convex_measure_mem_lem_12 (.inr ⟨β, v, hβ, fun _ _ => rfl, rfl⟩)
    rw [matrix_linear_prop_of_mvpoly_poly_lem_16, B.convex_measure_eq_lem_6122 (hγ.smul ω) hγ' (matrix_linear_ne_zero_of_zmod_lem_20 v), ← B.convex_measure_eq_lem_2454 hγ ω (matrix_linear_ne_zero_of_zmod_lem_20 v)]
    exact CoreArithmeticNs2600.convex_measure_eq_lem_18 (mem _ (hγ.smul ω)) (CoreArithmeticNs2600.abs_le_lem_984 (mem _ hγ')) (abs_zmod_eq_lem_12 (hy v core_arithmetic_eq_lem_15176) _)
  have parts := convex_measure_eq_lem_1348 N s (hγ.smul ω) hγ' h_deriv_hyp_28
  rw [ConvexMeasureNs22, convex_measure_eq_lem_7684 N s IsConvexMeasureExistsPred58,
    card_eq_of_zmod_lem_10 hγ hI ω N fun v core_arithmetic_eq_lem_15176 => (matrix_linear_eq_lem_6376 hγ' hγ h0 v).box (matrix_linear_eq_zero_lem_924 hγ (hy v core_arithmetic_eq_lem_15176)), h,
    complex_analytic_eq_lem_464 B N s (hγ.smul ω) hγ' h_deriv_hyp_28, ← ArtinGaloisStruct12, ← convex_measure_eq_lem_5866 B N s hγ hI]
  exact (CoreArithmeticNs2600.convex_measure_eq_lem_18 (parts.1.convex_measure_mem_lem_12 B) (CoreArithmeticNs2600.abs_le_lem_984 (parts.2.convex_measure_mem_lem_12 B))
    (abs_zmod_eq_lem_12 (B.abs_ne_zero_lem_122.fib N y s hy) _)).symm
theorem convex_measure_lt_of_measurable_lem_2 {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    ConvexMeasureNs1140 p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      ConvexMeasureNs22 B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero => simpa using ⟨.const 0, convex_measure_eq_lem_1054 B N s⟩
  | succ n ih =>
    have zmod_eq_of_measurable_lem_2 : ConvexMeasureNs1140 p ((κ ⁻¹' {n}).indicator Real.toNNReal) := ConvexMeasureNs1140.polynomial_rings_eq_lem_6.convex_measure_prop_of_measurable_lem_4 (hκ (measurableSet_singleton n))
    have split : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal + fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
    rw [split]
    refine ⟨(zmod_eq_of_measurable_lem_2.smul _).add ih.1, ConvexMeasureNs22.convex_measure_prop_lem_552 B N s hy zmod_eq_of_measurable_lem_2 rfl _ ih.1 (fun μ => ?_) ih.2⟩
    by_cases h : κ μ < n <;> simp [h, Nat.ne_of_lt]

omit hy [Fact p.Prime] in
theorem measurable_abs_exists_lem_4 (hγ : ConvexMeasureNs1140 p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  have prop_fld_1140 : (0 : ℝ) < δ := hδ
  refine ⟨fun μ => ⌊γ μ / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1,
    (hγ.1.coe_nnreal_real.div (measurable_id.const_mul _)).nat_floor, fun μ hμ => ⟨?_, ?_⟩⟩
  · refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
    have : (γ μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    gcongr
    exact le_mul_of_one_le_right prop_fld_1140.le hμ.1
  · have pos : 0 < δ * μ := mul_pos prop_fld_1140 (zero_lt_one.trans_le hμ.1)
    have h₁ := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (γ μ).coe_nonneg pos.le))
    have h₂ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ)))
    have h₃ := mul_le_mul_of_nonneg_left hμ.2.le prop_fld_1140.le
    beta_reduce
    rw [abs_le]
    constructor <;> linarith

theorem convex_measure_eq_lem_62 (hγ : ConvexMeasureNs1140 p γ) : ConvexMeasureNs22 B N s y γ := by
  set R := √(B.m.real Set.univ)
  set C : ℝ := (3 + Fintype.card (OnePoint (ZMod p))) * (N.card * p * R)
  have sum_ne_zero_of_abs_lem : ∀ δ : ℝ≥0, 0 < δ →
      dist (zmodDef_6 p N (fun v => matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v ⊞₂ y v) s) (polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ ⊞₂ zmodDef_6 p N y s) ≤ δ * C := fun δ hδ => by
    obtain ⟨κ, n, hκ, h⟩ := measurable_abs_exists_lem_4 hγ hδ
    obtain ⟨hγ', e⟩ := convex_measure_lt_of_measurable_lem_2 B N s hy hκ (fun j => j * δ) n
    set γ' := fun μ : ℝ => if κ μ < n then (κ μ : ℝ≥0) * δ * μ.toNNReal else 0
    have close : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      simpa [γ', (h μ hμ).1, zero_le_one.trans hμ.1] using (h μ hμ).2
    have h₁ : dist (zmodDef_6 p N (fun v => matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v ⊞₂ y v) s) (zmodDef_6 p N (fun v => matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' v ⊞₂ y v) s) ≤
        N.card * (δ * p * R) := by
      rw [← nsmul_eq_mul]
      refine (sum_le_lem_1458 N s).trans (Finset.sum_le_card_nsmul _ _ _ fun v _ => (convex_measure_eq_lem_7224 _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      exact convex_measure_le_of_abs_lem B hγ hγ' (matrix_linear_ne_zero_of_zmod_lem_20 v) (by positivity) close
    have h₂ := (convex_measure_eq_lem_7224 (polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ) (zmodDef_6 p N y s) (polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ') (zmodDef_6 p N y s)).trans_eq
      (by rw [dist_self, add_zero])
    have h₃ := core_arithmetic_prop_of_zmod_lem_58 B N s hγ hγ' (by positivity) close
    rw [e] at h₁
    refine (dist_triangle_right _ _ _).trans ((add_le_add h₁ (h₂.trans h₃)).trans_eq ?_)
    simp only [C, R]
    ring
  have lim : Tendsto (fun δ : ℝ≥0 => (δ : ℝ) * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.mul_const C).tendsto 0).mono_left nhdsWithin_le_nhds
  exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall sum_ne_zero_of_abs_lem))

omit hy in
theorem convex_measure_eq_lem_5394 (hγ : ConvexMeasureNs1140 p γ) : zmodDef_6 p N (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ) s = polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ := by
  have := convex_measure_eq_lem_62 B N s (y := fun _ => 0) (fun _ _ => B.abs_ne_zero_lem_122.cone.zero) hγ
  simpa only [ConvexMeasureNs22, convex_measure_eq_lem_2852, matrix_linear_eq_zero_lem_1662] using this

omit hy in
theorem core_arithmetic_mem_lem_204 {d d' : ArtinGaloisStruct14 p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : ConvexMeasureNs198 p M, B'.m = B.m ∧
    (∀ y, B.ConvexMeasureNs1268 y → B'.ConvexMeasureNs1268 y) ∧ ∀ γ, ConvexMeasureNs1140 p γ → ∀ v, B.F γ (absZmodDef_44 p d d' v) = matrix_linear_prop_of_mvpoly_poly_lem_16 B' γ v := by
  obtain ⟨φ, fin, dual⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_18 _ hd
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 _ φ fin dual
  let B' : ConvexMeasureNs198 p M :=
    { B with φ := B.φ.comp (B.a.hom g), matrixLinearDef_900 := fun ι _ S => (B.matrixLinearDef_900 ι _).trans (B.a.matrixLinearDef_900 g ι S) }
  have hF : ∀ γ, ConvexMeasureNs1140 p γ → ∀ v ≠ 0, B'.F γ v = B.F γ (g.1 v) := fun γ hγ v core_arithmetic_eq_lem_15176 => by
    rw [convex_measure_eq_lem_5782 B' hγ, convex_measure_eq_lem_5782 B hγ, ← ConvexMeasureNs34.prop_fld_178 _ g v core_arithmetic_eq_lem_15176]; rfl
  have hH : ∀ γ, ConvexMeasureNs1140 p γ → ∀ ψ, MatrixLinearNs2146 p ψ → B'.H γ ψ = B.H γ (IsAbsZmodEqPred2 g ψ) := fun γ hγ ψ hψ => by
    rw [convex_measure_eq_lem_4866 B' hγ, convex_measure_eq_lem_4866 B hγ, ← ConvexMeasureNs34.prop_fld_2368 _ g ψ hψ]; rfl
  refine ⟨B', rfl, fun y hy v ψ hψ core_arithmetic_eq_lem_15176 => ?_, fun γ hγ v => ?_⟩
  · rw [hF 1 (.const 1) v fun e => core_arithmetic_eq_lem_15176 (by simp [e]), hH 1 (.const 1) ψ hψ]
    exact hy _ _ (hψ.IsAbsZmodEqPred2 g) (by simpa using core_arithmetic_eq_lem_15176)
  · have h₀ : g.1 (e p 0) = d := (hg 0).1
    have h₁ : g.1 (e p 1) = d' := (hg 1).1
    rw [matrix_linear_prop_of_mvpoly_poly_lem_16, hF γ hγ _ (matrix_linear_ne_zero_of_zmod_lem_20 v)]
    induction v <;> simp [absZmodDef_44, absZmodDef_34, h₀, h₁]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs
