module

public import Proofs.Measure.MeasurableMeasureZmod4

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs837

theorem exp_le_lem_273 {v : ℝ≥0} {c s : ℝ} (hc : 0 < c) (aux_sym_6589 : (v : ℝ) ≤ c) (hs : 0 ≤ s) :
    (gaussianReal 0 v).real (Set.Ici s) ≤ Real.exp (-s ^ 2 / (2 * c)) := by
  refine (measure_ge_le_exp_mul_mgf (X := id) s (div_nonneg hs hc.le)
    (integrable_exp_mul_gaussianReal _)).trans ?_
  rw [mgf_id_gaussianReal, ← Real.exp_add, Real.exp_le_exp]
  calc _ ≤ -(s / c) * s + (0 * (s / c) + c * (s / c) ^ 2 / 2) := by gcongr
    _ = _ := by field_simp; ring

variable {J : Type} [Fintype J]

private theorem aux_sym_3218 (φ : StrongDual ℝ ((J → ℝ) × ℝ)) : ∃ (c : J → ℝ) (b : ℝ),
    ⇑φ = fun q => ∑ i, c i * q.1 i + b * q.2 := by
  classical
  refine ⟨fun i => φ (Pi.single i 1, 0), φ (0, 1), funext fun q => ?_⟩
  have hq : q = ∑ i, q.1 i • (Pi.single i 1, 0) + q.2 • (0, 1) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hq]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_comm]

theorem sum_prod_of_measure_lem (μ : Measure ((J → ℝ) × ℝ)) [IsProbabilityMeasure μ] {v r : J → ℝ} {N : ℝ}
    (aux_sym_6589 : ∀ i, 0 ≤ v i) (hN : ∑ i, r i ^ 2 * v i ≤ N)
    (law : ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ i, c i * q.1 i + b * q.2) =
      gaussianReal 0 (∑ i, c i ^ 2 * v i + 2 * b * ∑ i, c i * (r i * v i) + b ^ 2 * N).toNNReal) :
    μ.map (fun q => (q.1, q.2 - ∑ i, r i * q.1 i)) =
      (μ.map Prod.fst).prod (gaussianReal 0 (N - ∑ i, r i ^ 2 * v i).toNNReal) := by
  have hsum (c : J → ℝ) : 0 ≤ ∑ i, c i ^ 2 * v i := Finset.sum_nonneg fun i _ => by
    have := aux_sym_6589 i; positivity
  have h3 := sub_nonneg.2 hN
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  obtain ⟨c, b, hL⟩ := aux_sym_3218 L
  have e1 : ⇑L ∘ (fun q : (J → ℝ) × ℝ => (q.1, q.2 - ∑ i, r i * q.1 i)) =
      fun q => ∑ i, (c i - b * r i) * q.1 i + b * q.2 := by
    funext q
    simp only [hL, Function.comp_apply, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum,
      mul_assoc]
    ring
  have e2 : ⇑(L.comp (.inl ℝ (J → ℝ) ℝ)) ∘ Prod.fst = fun q : (J → ℝ) × ℝ => ∑ i, c i * q.1 i := by
    funext q; simp [hL]
  have h0 : μ.map (fun q => ∑ i, c i * q.1 i) = gaussianReal 0 (∑ i, c i ^ 2 * v i).toNNReal := by
    simpa using law c 0
  have aux_sym_7858 : ⇑(L.comp (.inr ℝ (J → ℝ) ℝ)) = (b * ·) := by funext x; simp [hL]
  have key : ∑ i, (c i - b * r i) ^ 2 * v i + 2 * b * ∑ i, (c i - b * r i) * (r i * v i) +
      b ^ 2 * N = ∑ i, c i ^ 2 * v i + b ^ 2 * (N - ∑ i, r i ^ 2 * v i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_sub]
    rw [add_sub_left_comm, ← Finset.sum_sub_distrib, add_comm _ (b ^ 2 * N)]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  rw [charFunDual_prod]
  simp only [charFunDual_eq_charFun_map_one]
  rw [Measure.map_map L.continuous.measurable (by fun_prop),
    Measure.map_map (by fun_prop) measurable_fst, e1, e2, aux_sym_7858, law,
    h0, gaussianReal_map_const_mul]
  simp only [charFun_gaussianReal, ← Complex.exp_add]
  rw [key,
    Real.coe_toNNReal _ (add_nonneg (hsum c) (mul_nonneg (sq_nonneg b) h3)),
    Real.coe_toNNReal _ (hsum c)]
  push_cast [Real.coe_toNNReal _ h3]
  ring

theorem exp_le_of_measurable_measure_lem (μ : Measure ((J → ℝ) × ℝ)) [IsProbabilityMeasure μ] {v r : J → ℝ} {N w : ℝ}
    (aux_sym_6589 : ∀ i, 0 ≤ v i) (hN : ∑ i, r i ^ 2 * v i ≤ N) (hw : 0 < w)
    (hN' : N - ∑ i, r i ^ 2 * v i ≤ w)
    (law : ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ i, c i * q.1 i + b * q.2) =
      gaussianReal 0 (∑ i, c i ^ 2 * v i + 2 * b * ∑ i, c i * (r i * v i) + b ^ 2 * N).toNNReal)
    {A : Set (J → ℝ)} (hA : MeasurableSet A) {a s : ℝ} (hs : 0 ≤ s)
    (h : ∀ q ∈ A, ∑ i, r i * q i + s ≤ a) :
    μ.real (A ×ˢ Set.Ici a) ≤ Real.exp (-s ^ 2 / (2 * w)) * (μ.map Prod.fst).real A := by
  calc _ ≤ (μ.map fun q => (q.1, q.2 - ∑ i, r i * q.1 i)).real (A ×ˢ Set.Ici s) := by
        rw [map_measureReal_apply (by fun_prop) (hA.prod measurableSet_Ici)]
        exact measureReal_mono fun q ⟨h1, h2⟩ =>
          ⟨h1, show s ≤ _ by linarith [h _ h1, show a ≤ q.2 from h2]⟩
    _ ≤ _ := by
        rw [sum_prod_of_measure_lem μ aux_sym_6589 hN law, measureReal_prod_prod, mul_comm]
        exact mul_le_mul_of_nonneg_right (exp_le_lem_273 hw (by simp [hN', hw.le]) hs)
          measureReal_nonneg

def flat (B : Type) : AuxNs34 B ≃ᵐ (B × Bool → ℝ) where
  toFun ω q := if q.2 then (ω q.1).2 else (ω q.1).1
  invFun x β := (x (β, false), x (β, true))
  left_inv ω := by simp
  right_inv x := funext fun ⟨β, b⟩ => by cases b <;> simp
  measurable_toFun := measurable_pi_iff.2 fun ⟨β, b⟩ => by cases b <;> simp <;> fun_prop
  measurable_invFun := by simp only [Equiv.coe_fn_symm_mk]; fun_prop

theorem aux_eq_lem_8888 {B : Type} (ω : AuxNs34 B) (β : B) : flat B ω (β, false) = (ω β).1 := rfl
theorem aux_eq_lem_7776 {B : Type} (ω : AuxNs34 B) (β : B) : flat B ω (β, true) = (ω β).2 := rfl

theorem measure_eq_lem_17 {B : Type} [Fintype B] (j : B → ℕ) (κ : ℝ) :
    (aux_sym_8265 j κ).map (flat B) = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  refine (Measure.pi_eq fun S hS => ?_).symm
  have hpre : flat B ⁻¹' Set.univ.pi S = Set.univ.pi fun β => S (β, false) ×ˢ S (β, true) := by
    ext ω
    simp [Prod.forall, aux_eq_lem_8888, aux_eq_lem_7776, forall_and]
  rw [Measure.map_apply (flat B).measurable (.univ_pi hS), hpre, aux_sym_8265, Measure.pi_pi,
    Fintype.prod_prod_type]
  simp [mul_comm]

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs837
