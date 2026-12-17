module

public import Proofs.Measure.MeasureIntegralLinIndep
public import Proofs.Measure.MeasurableMeasureIntegral4
public import Proofs.Finset.NnrealFinsetListEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6342
open aux_sym_10020 AuxNs112
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {L : Type}

theorem eq_of_finset_lem_145 {K : Type} [Field K] {M N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26) (h) (s : Finset L) (u : L → M.F) :
    aux_sym_3844.aux_decl_926 φ h (aux_sym_4518 s u) = aux_sym_4518 s fun l => aux_sym_3844.aux_decl_926 φ h (u l) := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => exact aux_eq_zero_lem_1355 φ h
  | cons a l ih => rw [List.map_cons, List.foldr_cons, aux_sym_1736, ih, List.map_cons, List.foldr_cons]

theorem eq_of_nnreal_lem_280 (B : AuxNs857 p M) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (d : auxDef_270 p) :
    B.F γ d = aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) ((B.B.aux_sym_8338 ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem eq_of_nnreal_lem_226 (B : AuxNs857 p M) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (φ : AuxNs781 p) :
    B.H γ φ = aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) ((B.B.aux_sym_8338 ⟨γ, hγ⟩).H φ) := dite_eq_left hγ

theorem aux_lem_8555 (B : AuxNs857 p M) (ι : ℕ ↪ ℕ) : ∃ B' : AuxNs857 p M, ∀ γ, aux_sym_5666 p γ →
    (∀ d, B'.F γ d = B.F γ (aux_sym_2184 ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (aux_decl_995 ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, _, B.B.aux_sym_81 B.mass ι, B.φ, B.aux_sym_6360⟩, fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩
  · rw [eq_of_nnreal_lem_280 _ hγ, eq_of_nnreal_lem_280 _ hγ]
    exact congrArg (fun X : AuxNs112 _ => aux_sym_3844.aux_decl_926 B.φ _ (X.F d)) (B.B.aux_eq_lem_14303 B.mass ι ⟨γ, hγ⟩)
  · rw [eq_of_nnreal_lem_226 _ hγ, eq_of_nnreal_lem_226 _ hγ]
    exact congrArg (fun X : AuxNs112 _ => aux_sym_3844.aux_decl_926 B.φ _ (X.H φ)) (B.B.aux_eq_lem_14303 B.mass ι ⟨γ, hγ⟩)

def aux_sym_7863 {c : ℝ≥0} (hc : 0 < c) (γ : aux_sym_4209 (p := p)) : aux_sym_4209 (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ aux_sym_7321 p c), (of_nnreal_lem_260 (p := p) γ.2 hc).smul _⟩

theorem eq_zero_of_nnreal_indicator_lem {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : aux_sym_4209 (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (aux_sym_7863 hc γ).1 μ = 0 ∨ ∃ n : ℤ, (aux_sym_7863 hc γ).1 μ = μ * (p : ℝ) ^ n := by
  have e : (aux_sym_7863 hc γ).1 μ = c⁻¹ * I.indicator Real.toNNReal (aux_sym_7321 p c μ) := congrArg (c⁻¹ * ·) (h _)
  by_cases hI : aux_sym_7321 p c μ ∈ I
  · refine .inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc.ne'
    rw [e, Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv,
      Real.coe_toNNReal _ (zero_le_one.trans (aux_sym_10905 (NNReal.coe_pos.2 hc) hμ).1), aux_sym_7321, zpow_neg]
    field_simp
  · exact .inl (by rw [e, Set.indicator_of_notMem hI, mul_zero])

theorem integral_of_measure_nnreal_lem {c : ℝ≥0} (hc : 0 < c) (γ γ' : aux_sym_4209 (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (aux_sym_7321 p c) =
      n * ∫ μ, ((aux_sym_7863 hc γ).1 μ * (aux_sym_7863 hc γ').1 μ : ℝ) ∂m := by
  have aux_sym_8596 : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [integral_smul_nnreal_measure, integral_map (measurable_lem_28 _).aemeasurable aux_sym_8596.aestronglyMeasurable,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, mul_assoc, ← integral_const_mul]
  refine congrArg _ (integral_congr_ae (.of_forall fun μ => ?_))
  simp only [aux_sym_7863, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_pow, Function.comp_apply]
  ring

theorem aux_lem_18517 (B : AuxNs857 p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : AuxNs2807 t) {c : ℝ≥0}
    (hc : 0 < c) :
    ∃ B' : AuxNs857 p M, ∀ γ, aux_sym_5666 p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • aux_sym_4518 Finset.univ fun l => B.F (γ ∘ aux_sym_7321 p c) (aux_sym_2184 (t l) d)) ∧
      ∀ φ, AuxNs5229 p φ → B'.H γ φ = c⁻¹ • aux_sym_4518 Finset.univ fun l => B.H (γ ∘ aux_sym_7321 p c) (aux_decl_995 (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := aux_lem_28873 (p := p) ht Finset.univ
  let Y : aux_sym_4209 → L → AuxNs112 (B.a.comp δ) := fun γ => aux_sym_55 ht hδ (B.B.aux_sym_8338 (aux_sym_7863 hc γ))
  have compat : ∀ γ γ' l l', AuxNs415 (Y γ l) (Y γ' l') := fun γ γ' => aux_lem_18586 ht hδ (B.B.aux_sym_258 _ _)
  have prod : ∀ γ γ' l l', aux_sym_1324 (Y γ l) (Y γ' l') =
      if l = l' then ∫ μ, ((aux_sym_7863 hc γ).1 μ * (aux_sym_7863 hc γ').1 μ : ℝ) ∂B.B.m else 0 := fun γ γ' l l' => by
    rw [aux_eq_lem_5970 ht hδ (B.B.aux_sym_258 _ _), B.B.aux_sym_4277]
  choose Z hF hH hV hU using fun γ => aux_lem_233 B.mass (Y γ (Classical.arbitrary L)) (Y γ) (compat γ γ)
  have aux_sym_8482 : ∀ γ γ' l, AuxNs415 (Y γ l) (Z γ') := fun γ γ' l => (hV γ' _ fun l' => compat γ' γ l' l).1.symm
  have := B.B.fin
  let S := measureIntegralIndicatorDef Z (((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • B.B.m.map (aux_sym_7321 p c))
    (by rw [Measure.smul_apply, eq_zero_of_measure_lem B.B.supp (NNReal.coe_pos.2 hc), _root_.smul_zero])
    (fun γ γ' => (hV γ _ (aux_sym_8482 γ γ')).1) (fun γ γ' => ?_)
    fun I γ hγ => hU γ (fun l l' ne => by rw [prod, ite_eq_right ne]) fun l => ?_
  · refine ⟨⟨B.M₀, B.mass, _, _, S, B.φ, B.aux_sym_6360⟩, fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩
    · rw [eq_of_nnreal_lem_280 _ hγ, aux_sym_670]
      refine (congrArg _ (hF ⟨γ, hγ⟩ d)).trans ((eq_of_finset_lem_145 _ _ _ _).trans (aux_eq_lem_11186 fun l _ => ?_))
      exact (eq_of_nnreal_lem_280 B (aux_sym_7863 hc ⟨γ, hγ⟩).2 _).symm.trans (B.aux_sym_3689 (of_nnreal_lem_260 hγ hc) _ (aux_ne_zero_lem_704 hd))
    · rw [eq_of_nnreal_lem_226 _ hγ, aux_sym_670]
      refine (congrArg _ (hH ⟨γ, hγ⟩ φ)).trans ((eq_of_finset_lem_145 _ _ _ _).trans (aux_eq_lem_11186 fun l _ => ?_))
      exact (eq_of_nnreal_lem_226 B (aux_sym_7863 hc ⟨γ, hγ⟩).2 _).symm.trans (B.aux_sym_6056 (of_nnreal_lem_260 hγ hc) _ (hφ.aux_decl_995 _))
  · have one : ∀ l, aux_sym_1324 (Y γ l) (Z γ') = ∫ μ, ((aux_sym_7863 hc γ).1 μ * (aux_sym_7863 hc γ').1 μ : ℝ) ∂B.B.m := fun l => by
      rw [aux_sym_1324, aux_sym_876]
      refine (hV γ' _ fun l' => compat γ' γ l' l).2.trans ?_
      simp only [prod, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
    rw [(hV γ _ (aux_sym_8482 γ γ')).2, integral_of_measure_nnreal_lem hc]
    simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_natCast]
  · exact (B.B.aux_lem_11412 B.mass _ fun μ => eq_zero_of_nnreal_indicator_lem hc hγ).aux_sym_81 B.mass (t l)

end aux_sym_4249.aux_sym_1256.AuxNs6342
