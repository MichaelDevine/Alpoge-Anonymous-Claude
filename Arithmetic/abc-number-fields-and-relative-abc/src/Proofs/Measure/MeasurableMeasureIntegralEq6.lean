module
public import Proofs.Measure.MeasureSubmoduleZmod
import Proofs.Measure.MeasurableMeasureIntegrableEq
import Proofs.Finset.NnrealFinsetListEqZero
import Proofs.Measure.MeasurableMeasureIntegrableEqZero

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020

theorem integral_sum_lem_4 {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v) (c : ι → ℝ) :
    μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal :=
  AuxNs417.integral_sum_lem_4 (X := fun i (x : ι → ℝ) => x i) measurable_pi_apply h c

theorem measure_eq_of_nnreal_sum_lem {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (v : ι → ℝ≥0)
    (h : ∀ c : ι → ℝ, μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun φ => ?_)
  set c : ι → ℝ := fun i => φ (Pi.single i 1) with hc
  have form : ⇑φ = fun x => ∑ i, c i * x i := funext fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, _root_.map_smul, smul_eq_mul, hc, mul_comm]
  have single : ∀ i, ⇑(φ.comp (.single ℝ (fun _ => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [form, Pi.single_apply]
  rw [charFunDual_pi]
  simp only [charFunDual_eq_charFun_map_one, single, gaussianReal_map_const_mul]
  rw [form, h]
  simp only [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp [Finset.sum_div, Real.coe_toNNReal _ (sq_nonneg _)]

variable {L : Type} [aux_sym_7861 L]

theorem AuxNs285.aux_lem_19640 {y : aux_sym_6440 L} {v : ℝ≥0} (h : y.aux_decl_3 = gaussianReal 0 v) : AuxNs285 y := by
  rw [AuxNs285, aux_sym_6440.integral_eq_lem_94, h, AuxNs417.integral_eq_of_nnreal_lem_5, Real.toNNReal_coe]
theorem AuxNs285.aux_decl_256 {y : aux_sym_6440 L} (h : AuxNs285 y) (h0 : y ≠ 0) (a : ℝ) : y.aux_decl_3 {a} = 0 := by
  have pos : 0 < aux_sym_2804 y ^ 2 := pow_pos ((aux_sym_6881 y).lt_of_ne' (mt aux_iff_lem_479.1 h0)) 2
  have := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.2 pos).ne'
  rw [h, measure_singleton]
theorem AuxNs285.aux_sym_127 {y : aux_sym_6440 L} (h : AuxNs285 y) : aux_sym_127 L = 1 := by
  rw [← aux_sym_6440.aux_eq_lem_8542 y, h, probReal_univ]
theorem AuxNs285.aux_sym_11003 {y : aux_sym_6440 L} (h : AuxNs285 y) : aux_sym_1256.AuxNs3858 y := fun k => by
  rw [h, AuxNs417.aux_eq_lem_2793, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, integral_eq_lem_57]
  exact ⟨(integrable_lem_103 _).const_mul _, (mul_comm _ _).le⟩

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : AuxNs3234 Ω L)

private theorem sum_eq_of_finset_lem_100 {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.aux_sym_5807 (∑ j ∈ s, g j) = aux_sym_1256.aux_sym_4518 s fun j => C.aux_sym_5807 (g j) := by
  rw [aux_sym_1256.aux_sym_4518, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact C.aux_sym_621
  | cons j l ih => rw [List.map_cons, List.sum_cons, C.aux_lem_8687, ih, List.map_cons, List.foldr_cons]

private theorem aux_lem_8150 (h : aux_sym_127 L = 1) : IsProbabilityMeasure C.ν :=
  isProbabilityMeasure_iff_real.2 (by rw [← C.measurable_fld_7 _ .univ, C.fld_1812]; exact h)

variable {C} {z : aux_sym_6440 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (h_step_14772 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include h_step_14772 hg eg

private theorem aux_eq_lem_12203 : aux_sym_6440.aux_decl_825 (C.aux_sym_5807 g) z = μ.map fun q => (g' q.1, q.2) :=
  aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.aux_le_lem_9408 g hg eg]
    exact h_step_14772 _ _ (hg measurableSet_Ici)

private theorem aux_eq_lem_11540 (b : ℝ≥0) : (b • z ⊞₂ C.aux_sym_5807 g).aux_decl_3 = μ.map fun q => g' q.1 + b * q.2 := by
  have scale := aux_sym_6440.eq_of_nnreal_lem_490 1 b (C.aux_sym_5807 g) z
  rw [aux_sym_6440.aux_eq_lem_15952, ← aux_sym_6440.aux_eq_lem_22, aux_eq_lem_12203 h_step_14772 hg eg, Measure.map_map (by fun_prop) (by fun_prop)] at scale
  rw [aux_sym_7494, aux_sym_6440.aux_eq_lem_12986, scale, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, NNReal.coe_one, one_mul]

end Cells

section AuxNs5668
variable {J : Type} [Fintype J] (C : AuxNs3234 (J → ℝ) L) {x : J → aux_sym_6440 L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.aux_sym_5807 (f j) = x j)
include hf hx

private theorem finset_sum_eq_of_nnreal_lem_8 (a : J → ℝ≥0) : ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.aux_sym_5807 g = aux_sym_1256.aux_sym_4518 Finset.univ fun j => a j • x j := by
  refine ⟨∑ j, (a j : ℝ) • f j, ?_, by simp only [sum_eq_of_finset_lem_100, C.eq_of_nnreal_lem_173, hx]⟩
  have term : ∀ j, ⇑((a j : ℝ) • f j) =ᵐ[C.ν] fun q => (a j : ℝ) * q j :=
    fun j => (Lp.coeFn_smul _ _).trans ((hf j).const_smul (a j : ℝ))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => (a j : ℝ) • f j, ae_all_iff.2 term] with q sum hq
  rw [sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hq j

omit [Fintype J] in
private theorem integral_eq_lem_78 (j k : J) : ∫ q, q j * q k ∂C.ν = aux_sym_6129 (x j) (x k) := by
  rw [← hx, ← hx, aux_sym_6440.aux_sym_4277, C.aux_eq_lem_12203, Measure.map_congr ((hf j).prodMk (hf k)),
    integral_map (by fun_prop) (by fun_prop)]

end AuxNs5668

theorem measurable_measure_eq_of_nnreal_lem {J : Type} [Fintype J] (C : AuxNs3234 (J → ℝ) L) {x : J → aux_sym_6440 L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.aux_sym_5807 (f j) = x j) {z : aux_sym_6440 L} (hz : ∀ a, C.AuxNs6352 (z.step a))
    (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0), AuxNs285 (b • z ⊞₂ aux_sym_1256.aux_sym_4518 Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * aux_sym_6129 (x j) (x k) + 2 * b * ∑ j, c j * aux_sym_6129 (x j) z + b ^ 2 * aux_sym_2804 z ^ 2).toNNReal := by
  obtain ⟨μ, _, fst, snd, h_step_14772, -⟩ := C.aux_lem_8981 hz
  have aux_sym_10912 : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 (by
    rw [← (h 0 0).aux_sym_127, ← aux_sym_6440.aux_eq_lem_8542 z, ← snd, map_measureReal_apply measurable_snd .univ, Set.preimage_univ])
  refine ⟨μ, aux_sym_10912, fst, h_step_14772, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have aux_sym_8596 : ∀ i, Measurable (X i) := by rintro (_ | j) <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := by
    intro a
    obtain ⟨g, eg, aux_sym_5807⟩ := finset_sum_eq_of_nnreal_lem_8 C hf hx fun j => a (some j)
    have normal := h (fun j => a (some j)) (a none)
    rw [AuxNs285, ← aux_sym_5807, aux_eq_lem_11540 h_step_14772 (by fun_prop) eg] at normal
    exact ⟨_, by simpa only [Fintype.sum_option, X, Option.elim, add_comm] using normal⟩
  have aux_sym_4166 : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = aux_sym_6129 (x j) (x k) := fun j k => by
    rw [← integral_eq_lem_78 C hf hx, ← fst, integral_map (by fun_prop) (by fun_prop)]
  have xz : ∀ j, ∫ q, q.1 j * q.2 ∂μ = aux_sym_6129 (x j) z := fun j => by
    rw [← hx, aux_sym_6440.aux_sym_4277, aux_eq_lem_12203 h_step_14772 (measurable_pi_apply j) (hf j), integral_map (by fun_prop) (by fun_prop)]
  have aux_sym_6799 : ∀ j, ∫ q, q.2 * q.1 j ∂μ = aux_sym_6129 (x j) z := fun j => by simpa only [mul_comm] using xz j
  have aux_sym_5578 : ∫ q, q.2 * q.2 ∂μ = aux_sym_2804 z ^ 2 := by
    rw [aux_sym_6440.integral_eq_lem_94, ← snd, integral_map (by fun_prop) (by fun_prop)]
    simp only [sq]
  have law := AuxNs417.integral_sum_lem_4 aux_sym_8596 cone fun i => i.elim b c
  simp only [Fintype.sum_option, X, Option.elim, aux_sym_4166, xz, aux_sym_6799, aux_sym_5578, Finset.sum_add_distrib] at law
  simp only [add_comm (∑ j, c j * _) (b * _)]
  rw [law]
  congr 2
  simp only [mul_comm (c _) b, mul_assoc, ← Finset.mul_sum]
  ring

theorem measure_eq_of_nnreal_finset_lem {J : Type} [Fintype J] (C : AuxNs3234 (J → ℝ) L) {x : J → aux_sym_6440 L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.aux_sym_5807 (f j) = x j)
    (h : ∀ a : J → ℝ≥0, AuxNs285 (aux_sym_1256.aux_sym_4518 Finset.univ fun j => a j • x j))
    (aux_sym_8686 : ∀ j k, j ≠ k → aux_sym_6129 (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (aux_sym_2804 (x j) ^ 2).toNNReal := by
  have := aux_lem_8150 C (h 0).aux_sym_127
  refine measure_eq_of_nnreal_sum_lem _ _ fun c => (integral_sum_lem_4 C.ν (fun a => ?_) c).trans ?_
  · obtain ⟨g, eg, aux_sym_5807⟩ := finset_sum_eq_of_nnreal_lem_8 C hf hx a
    have normal := h a
    rw [AuxNs285, ← aux_sym_5807, C.aux_eq_lem_16101, Measure.map_congr eg] at normal
    exact ⟨_, normal⟩
  · have diag : ∀ j, ∑ k, c j * c k * aux_sym_6129 (x j) (x k) = c j ^ 2 * aux_sym_2804 (x j) ^ 2 := fun j => by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hk => by rw [aux_sym_8686 j k hk.symm, mul_zero],
        aux_sym_2604, ← sq]
    simp only [integral_eq_lem_78 C hf hx, diag, ← Real.toNNReal_mul (sq_nonneg _)]
    rw [Real.toNNReal_sum_of_nonneg fun j _ => by positivity]

theorem of_nnreal_lem_140 {V V' z : aux_sym_6440 L} (o : aux_sym_6440.aux_sym_9799 V V') (k : aux_sym_6440.AuxNs5301 V V' z)
    (h : ∀ a b : ℝ≥0, AuxNs285 (a • z ⊞₂ b • V)) (c : ℝ≥0) : AuxNs285 (z ⊞₂ c • V') := by
  have comm : aux_sym_6440.AuxNs3561 (fun _ : Unit => V) fun _ => V' := ⟨fun _ => o, fun _ _ => ⟨o.aux_sym_5519, o.aux_lem_6816⟩⟩
  obtain ⟨C, coord, aux_sym_10934⟩ := comm.aux_lem_32137
  obtain ⟨f, aux_sym_2110, aux_sym_5807, aux_sym_8717⟩ := aux_sym_6440.aux_sym_7249 C coord ()
  obtain ⟨μ, _, -, h_step_14772, law⟩ := measurable_measure_eq_of_nnreal_lem C (x := fun _ => V) (f := fun _ => f) (fun _ => aux_sym_2110) (fun _ => aux_sym_5807)
    (fun a => aux_sym_10934 _ fun _ => k a) fun a b => by simpa using h b (a ())
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => ∑ j, -(c : ℝ) * q j := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, aux_sym_2110] with q h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, Pi.neg_apply, h₃]
    simp
  have box := aux_eq_lem_11540 h_step_14772 (by fun_prop) eg 1
  rw [one_smul, C.eq_of_nnreal_lem_173, aux_sym_8717] at box
  exact .aux_lem_19640 (box.trans (law (fun _ => -c) _))

end aux_sym_4249.AuxNs4096
