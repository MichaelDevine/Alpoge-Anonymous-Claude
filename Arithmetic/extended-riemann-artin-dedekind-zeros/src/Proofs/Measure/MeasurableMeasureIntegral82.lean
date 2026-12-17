module
public import Proofs.Measure.MeasureSubmoduleZmod
import Proofs.Measure.MeasurableMeasureIntegrableEq25
import Proofs.Metric.DistNnrealFinsetEq12
import Proofs.Measure.MeasurableMeasureIntegrableEqZero8

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020

theorem integral_sum_lem_4 {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v)
    (c : ι → ℝ) : μ.map (fun x => ∑ i, c i * x i) =
      gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal := by
  exact AuxNs417.integral_sum_lem_4 (X := fun i (x : ι → ℝ) => x i) (fun i => measurable_pi_apply i) h c

theorem measure_eq_of_nnreal_sum_lem {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (v : ι → ℝ≥0) (h : ∀ c : ι → ℝ,
      μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set c : ι → ℝ := fun i => L (Pi.single i 1)
  have hc : ∀ i, ⇑(L.comp (.single ℝ (fun _ : ι => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [c, mul_comm,
      show (Pi.single i t : ι → ℝ) = t • Pi.single i 1 by ext j; by_cases j = i <;> simp [*]]
  have hL : ⇑L = fun x => ∑ i, c i * x i := funext fun x => by
    rw [← ContinuousLinearMap.sum_comp_single (L := L) (v := x)]
    exact Finset.sum_congr rfl fun i _ => congrFun (hc i) (x i)
  rw [charFunDual_pi]
  simp_rw [charFunDual_eq_charFun_map_one, hc, hL, h, charFun_map_mul, charFun_gaussianReal,
    ← Complex.exp_sum]
  congr 1
  push_cast [Real.coe_toNNReal _ (sq_nonneg _)]
  simp [Finset.sum_div, mul_comm]

variable {L : Type} [aux_sym_7861 L]

theorem AuxNs285.aux_lem_19640 {y : aux_sym_6440 L} {v : ℝ≥0} (h : y.aux_decl_3 = gaussianReal 0 v) : AuxNs285 y := by
  have aux_sym_6589 : aux_sym_2804 y ^ 2 = v := by rw [aux_sym_6440.integral_eq_lem_94, h, AuxNs417.integral_eq_of_nnreal_lem_5]
  rw [AuxNs285, h, aux_sym_6589, Real.toNNReal_coe]

theorem AuxNs285.aux_decl_256 {y : aux_sym_6440 L} (h : AuxNs285 y) (h0 : y ≠ 0) (a : ℝ) : y.aux_decl_3 {a} = 0 := by
  have : (aux_sym_2804 y ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (pow_pos (dist_pos.2 h0) 2)).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) this
  rw [h]; exact measure_singleton a

theorem AuxNs285.aux_sym_127 {y : aux_sym_6440 L} (h : AuxNs285 y) : aux_sym_127 L = 1 := by
  rw [← aux_sym_6440.aux_eq_lem_8542 y, h]; simp

theorem AuxNs285.aux_sym_11003 {y : aux_sym_6440 L} (h : AuxNs285 y) : aux_sym_1256.AuxNs3858 y := by
  intro k
  have hm := memLp_id_gaussianReal (μ := 0) (v := 1) ((2 * k : ℕ) : ℝ≥0)
  rw [ENNReal.coe_natCast] at hm
  rw [h, ← Real.sq_sqrt (sq_nonneg (aux_sym_2804 y)), Real.sqrt_sq (aux_sym_6881 y), AuxNs417.aux_eq_lem_2793,
    integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, integral_eq_lem_57]
  refine ⟨?_, le_of_eq (mul_comm _ _)⟩
  refine (hm.integrable_norm_pow'.const_mul (aux_sym_2804 y ^ (2 * k))).congr (.of_forall fun t => ?_)
  simp [Real.norm_eq_abs, (even_two_mul k).pow_abs]

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : AuxNs3234 Ω L)

private theorem sum_eq_of_finset_lem_100 {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.aux_sym_5807 (∑ j ∈ s, g j) = aux_sym_1256.aux_sym_4518 s fun j => C.aux_sym_5807 (g j) := by
  rw [aux_sym_1256.aux_sym_4518, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp [C.aux_sym_621]
  | cons a l ih => simp [C.aux_lem_8687, ih]

private theorem aux_lem_8150 (h : aux_sym_127 L = 1) : IsProbabilityMeasure C.ν := by
  have : C.ν.real Set.univ = 1 := by rw [← C.measurable_fld_7 _ .univ, C.fld_1812]; exact h
  exact ⟨by simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using this⟩

variable {C} {z : aux_sym_6440 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (h_step_14772 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include h_step_14772 hg eg

private theorem aux_eq_lem_12203 : aux_sym_6440.aux_decl_825 (C.aux_sym_5807 g) z = μ.map fun q => (g' q.1, q.2) := by
  refine aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    C.aux_le_lem_9408 g hg eg a,    ← h_step_14772 {ω | a ≤ g' ω} b (hg measurableSet_Ici)]
  congr 1

private theorem aux_eq_lem_11540 (b : ℝ≥0) :
    (b • z ⊞₂ C.aux_sym_5807 g).aux_decl_3 = μ.map fun q => g' q.1 + b * q.2 := by
  have h2 : aux_sym_6440.aux_decl_825 z (C.aux_sym_5807 g) = μ.map fun q => (q.2, g' q.1) := by
    rw [aux_sym_6440.aux_eq_lem_4314, aux_eq_lem_12203 h_step_14772 hg eg, Measure.map_map measurable_swap (by fun_prop)]; rfl
  rw [aux_sym_6440.aux_eq_lem_12986, aux_sym_6440.aux_eq_lem_22, ← aux_sym_6440.aux_eq_lem_15952 (C.aux_sym_5807 g), aux_sym_6440.eq_of_nnreal_lem_490, h2,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext q; simp [add_comm]

end Cells

section AuxNs5668
variable {J : Type} [Fintype J] (C : AuxNs3234 (J → ℝ) L) {x : J → aux_sym_6440 L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.aux_sym_5807 (f j) = x j)
include hf hx

private theorem finset_sum_eq_of_nnreal_lem_8 (a : J → ℝ≥0) :
    ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.aux_sym_5807 g = aux_sym_1256.aux_sym_4518 Finset.univ fun j => a j • x j := by
  classical
  have key : ∀ s : Finset J, (⇑(∑ j ∈ s, (a j : ℝ) • f j) : (J → ℝ) → ℝ) =ᵐ[C.ν]
      fun q => ∑ j ∈ s, (a j : ℝ) * q j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 C.ν
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add ((a i : ℝ) • f i) (∑ j ∈ s, (a j : ℝ) • f j),
        Lp.coeFn_smul (a i : ℝ) (f i), hf i, ih] with q h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  refine ⟨∑ j, (a j : ℝ) • f j, key _, ?_⟩
  rw [sum_eq_of_finset_lem_100]
  exact aux_sym_1256.aux_eq_lem_11186 fun j _ => by rw [C.eq_of_nnreal_lem_173, hx]

omit [Fintype J] in
private theorem integral_eq_lem_78 (j k : J) : ∫ q, q j * q k ∂C.ν = aux_sym_6129 (x j) (x k) := by
  rw [← hx j, ← hx k, C.aux_sym_8375, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf j, hf k] with q hj hk
  simp [hj, hk, mul_comm]

end AuxNs5668

theorem measurable_measure_eq_of_nnreal_lem {J : Type} [Fintype J] (C : AuxNs3234 (J → ℝ) L) {x : J → aux_sym_6440 L}
    {f : J → Lp ℝ 2 C.ν} (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.aux_sym_5807 (f j) = x j)
    {z : aux_sym_6440 L} (hz : ∀ a, C.AuxNs6352 (z.step a)) (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0),
      AuxNs285 (b • z ⊞₂ aux_sym_1256.aux_sym_4518 Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * aux_sym_6129 (x j) (x k) + 2 * b * ∑ j, c j * aux_sym_6129 (x j) z +
          b ^ 2 * aux_sym_2804 z ^ 2).toNNReal := by
  obtain ⟨μ, _, h1, h2, h_step_14772, -⟩ := C.aux_lem_8981 hz
  have := aux_lem_8150 C (h 0 0).aux_sym_127
  have : IsProbabilityMeasure μ :=
    ⟨by rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, h1,
      measure_univ]⟩
  refine ⟨μ, inferInstance, h1, h_step_14772, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have hX : ∀ i, Measurable (X i) := fun i => by cases i <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0,
      μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := fun a => by
    obtain ⟨g, eg, hl⟩ := finset_sum_eq_of_nnreal_lem_8 C hf hx (a ∘ some)
    have hn : AuxNs285 _ := h (a ∘ some) (a none)
    rw [← hl, AuxNs285] at hn
    refine ⟨_, Eq.trans ?_ hn⟩
    rw [aux_eq_lem_11540 h_step_14772 (by fun_prop) eg]
    congr 1; funext q; simp [X, Fintype.sum_option, add_comm]
  have key := AuxNs417.integral_sum_lem_4 (μ := μ) hX cone (fun i => i.elim b c)
  have e1 : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = aux_sym_6129 (x j) (x k) := fun j k => by
    rw [← integral_eq_lem_78 C hf hx j k, ← h1, integral_map measurable_fst.aemeasurable (by fun_prop)]
  have e2 : ∀ j, ∫ q, q.1 j * q.2 ∂μ = aux_sym_6129 (x j) z := fun j => by
    rw [← hx j, aux_sym_6440.aux_sym_4277, aux_eq_lem_12203 h_step_14772 (measurable_pi_apply j) (hf j),
      integral_map (by fun_prop) (by fun_prop)]
  have h_step_21217 : ∀ j, ∫ q, q.2 * q.1 j ∂μ = aux_sym_6129 (x j) z := fun j => by
    rw [← e2 j]; congr 1; funext q; ring
  have aux_sym_7858 : ∫ q, q.2 * q.2 ∂μ = aux_sym_2804 z ^ 2 := by
    rw [aux_sym_6440.integral_eq_lem_94, ← h2, integral_map measurable_snd.aemeasurable (by fun_prop)]; simp [sq]
  convert key using 2
  · funext q; simp [X, Fintype.sum_option, add_comm]
  · congr 1
    simp only [Fintype.sum_option, X, Option.elim, e1, e2, h_step_21217, aux_sym_7858]
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
    ring_nf
    rw [Finset.sum_mul]

theorem measure_eq_of_nnreal_finset_lem {J : Type} [Fintype J] (C : AuxNs3234 (J → ℝ) L) {x : J → aux_sym_6440 L}
    {f : J → Lp ℝ 2 C.ν} (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.aux_sym_5807 (f j) = x j)
    (h : ∀ a : J → ℝ≥0, AuxNs285 (aux_sym_1256.aux_sym_4518 Finset.univ fun j => a j • x j))
    (aux_sym_8686 : ∀ j k, j ≠ k → aux_sym_6129 (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (aux_sym_2804 (x j) ^ 2).toNNReal := by
  have := aux_lem_8150 C (h 0).aux_sym_127
  refine measure_eq_of_nnreal_sum_lem C.ν _ fun c => ?_
  have cone : ∀ a : J → ℝ≥0, ∃ v : ℝ≥0,
      C.ν.map (fun q => ∑ j, (a j : ℝ) * q j) = gaussianReal 0 v := fun a => by
    obtain ⟨g, eg, hl⟩ := finset_sum_eq_of_nnreal_lem_8 C hf hx a
    have hn : AuxNs285 _ := h a
    rw [← hl, AuxNs285] at hn
    exact ⟨_, (Measure.map_congr eg).symm.trans ((C.aux_eq_lem_16101 g).symm.trans hn)⟩
  rw [integral_sum_lem_4 C.ν cone c]
  congr 1
  simp only [integral_eq_lem_78 C hf hx]
  rw [Finset.sum_congr rfl fun j _ =>
    Finset.sum_eq_single j (fun k _ hk => by rw [aux_sym_8686 j k (Ne.symm hk), mul_zero]) (by simp)]
  rw [Real.toNNReal_sum_of_nonneg fun j _ => by
    rw [aux_sym_2604]; exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aux_sym_2604, ← Real.toNNReal_mul (sq_nonneg _)]
  ring_nf

theorem of_nnreal_lem_140 {V V' z : aux_sym_6440 L} (o : aux_sym_6440.aux_sym_9799 V V') (k : aux_sym_6440.AuxNs5301 V V' z)
    (h : ∀ a b : ℝ≥0, AuxNs285 (a • z ⊞₂ b • V)) (c : ℝ≥0) : AuxNs285 (z ⊞₂ c • V') := by
  have comm : aux_sym_6440.AuxNs3561 (fun _ : Unit => V) (fun _ => V') :=
    ⟨fun _ => o, fun _ _ => ⟨o.aux_sym_5519, o.aux_lem_6816⟩⟩
  obtain ⟨C, hc, h_step_1592⟩ := comm.aux_lem_32137
  obtain ⟨f, hf, h_step_6581, h_step_7186⟩ := aux_sym_6440.aux_sym_7249 C hc ()
  obtain ⟨μ, hμ, -, h_step_14772, h_step_25479⟩ := measurable_measure_eq_of_nnreal_lem C (x := fun _ => V) (f := fun _ => f) (fun _ => hf)
    (fun _ => h_step_6581) (z := z) (fun a => h_step_1592 _ fun _ => k a)
    (fun a b => by simpa [Finset.univ_unique, aux_sym_1256.aux_eq_lem_1467] using h b (a ()))
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => c * -q () := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, hf] with q h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.neg_apply, h3, smul_eq_mul]
  have hl : C.aux_sym_5807 ((c : ℝ) • -f) = c • V' := by rw [C.eq_of_nnreal_lem_173, h_step_7186]
  have aux_sym_10234 : (1 : ℝ≥0) • z = z := by rw [aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_eq_lem_15952]
  have e : (z ⊞₂ c • V').aux_decl_3 = μ.map fun q => ∑ j : Unit, -(c : ℝ) * q.1 j + (1 : ℝ) * q.2 := by
    rw [← aux_sym_10234, ← hl, aux_eq_lem_11540 h_step_14772 (by fun_prop) eg 1]
    congr 1; funext q; simp
  exact AuxNs285.aux_lem_19640 (e.trans (h_step_25479 _ 1))

end aux_sym_4249.AuxNs4096
