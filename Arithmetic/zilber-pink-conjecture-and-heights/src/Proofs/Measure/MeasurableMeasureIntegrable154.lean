module
public import Proofs.Measure.MeasureZmodPrimeLe83
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Measure.MeasurableMeasureZmod56
public import Proofs.Measure.MeasurableMeasureZmodEq19
public import Proofs.Measure.MeasurableMeasureZmodEq18
public import Proofs.Measure.MeasurableMeasureZmodLe28
public import Proofs.Measure.MeasurableMeasureZmod54
public import Proofs.Measure.MeasureIntegrableZmod2
public import Proofs.Measure.MeasurableMeasureIntegrable158
public import Proofs.Measure.MeasureIntegralPrimeEqZero4
public import Proofs.Measure.MeasureMatrixZmodLe10
public import Proofs.Measure.MeasureFilterDistExists3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs6085
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : aux_sym_1797 → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : aux_sym_1797 → ZMod (p ^ n)}


theorem integrable_of_measurable_lem_14 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ, |f μ| ≤ C) :
    Integrable f (measureEnnrealDef p) :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using hC μ)

theorem integrable_of_measurable_nnreal_lem_4 {f : ℝ → ℝ≥0} (hf : Measurable f) {C : ℝ} (hC : ∀ μ ∈ aux_decl_165 p, (f μ : ℝ) ≤ C) :
    Integrable (fun μ => (aux_sym_9833.aux_sym_23 p f μ : ℝ)) (measureEnnrealDef p) := by
  refine integrable_of_measurable_lem_14 (p := p) (measurable_coe_nnreal_real.comp (hf.indicator measurable_lem_43)) (max C 0)
    fun μ => ?_
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, NNReal.abs_eq]
    exact (hC μ hμ).trans (le_max_left _ _)
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

theorem measurable_lem_69 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (aux_sym_9676 U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem aux_sym_2097 (hW : auxDef_5356) {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) (μ : ℝ) : (aux_sym_9676 U μ : ℝ) ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [aux_sym_9676, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (by linarith [h.1] : (0 : ℝ) ≤ μ)]
    exact h.2.le
  · simp [aux_sym_9676, Set.indicator_of_notMem hμ]

theorem integrable_of_measurable_lem_8 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) :
    Integrable (fun μ => (aux_sym_9676 U μ : ℝ)) (measureEnnrealDef p) :=
  integrable_of_measurable_lem_14 (p := p) (measurable_coe_nnreal_real.comp (measurable_lem_69 hU)) p fun μ => by
    rw [NNReal.abs_eq]; exact aux_sym_2097 hW hUI μ

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_898 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) {μ : ℝ} (hμ : μ ∉ aux_decl_165 p) : aux_sym_9676 U μ = 0 := by
  have : μ ∉ U := fun h => hμ (hUI h)
  simp [aux_sym_9676, Set.indicator_of_notMem this]

theorem nnreal_le_lem_39 (x y x' y' : ℝ≥0) :
    |((x - y : ℝ≥0) : ℝ) - ((x' - y' : ℝ≥0) : ℝ)| ≤ |(x : ℝ) - x'| + |(y : ℝ) - y'| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  rcases le_total ((x : ℝ) - y) 0 with h1 | h1 <;> rcases le_total ((x' : ℝ) - y') 0 with h2 | h2 <;>
    simp only [max_eq_right h1, max_eq_left h1, max_eq_right h2, max_eq_left h2] <;>
    cases abs_cases ((x : ℝ) - x') <;> cases abs_cases ((y : ℝ) - y') <;> cases abs_cases (((x : ℝ) - y) - (x' - y')) <;>
    first | (rw [abs_of_nonneg (by linarith)]; linarith) | (rw [abs_of_nonpos (by linarith)]; linarith) | linarith



theorem of_zmod_lem_117 {L₁ L₂ : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L₁ L₂) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    AuxNs2909 (aux_sym_352 L₁ L₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact AuxNs2796.aux_lem_12961 hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

omit [W.IsDense] in
theorem aux_lem_710 {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : AuxNs5949 n (auxDef_5939 j γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · unfold auxDef_5939; split_ifs
    · exact hm
    · exact measurable_const
  · unfold auxDef_5939; split_ifs
    · exact hB μ
    · simp
  · unfold auxDef_5939; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (Nat.lt_of_succ_lt h1) h2
    · simp
    · exact le_rfl
  · unfold auxDef_5939; funext μ; simp [show ¬ m < j by omega]

theorem eq_of_zmod_nnreal_lem_65 {L₁ : aux_sym_1797 → ZMod (p ^ n)} (hW : auxDef_5356) (hL : AuxNs2909 L₁) (t : ℝ≥0) :
    t • aux_sym_9505 W L₁ = zmodPrimeNnrealDef_6 S n (auxDef_5939 n fun _ => t) L₁ := by
  have h1 := aux_lem_7330 S hW (le_refl n) hL
  have h_step_23599 : aux_sym_27 p n ∘ L₁ = L₁ := by funext ω; simp [aux_sym_27]
  rw [h_step_23599] at h1
  have hs := aux_lem_17964 S (aux_lem_710 (n := n) (γ := fun _ => (1 : ℝ≥0)) measurable_const
    ⟨1, fun _ => le_rfl⟩ le_rfl) t hL
  have he : t • auxDef_5939 n (fun _ => (1 : ℝ≥0)) = auxDef_5939 n (fun _ => t) := by
    funext i μ
    simp only [auxDef_5939, Pi.smul_apply]
    split_ifs <;> simp
  rw [he] at hs
  rw [hs, ← h1]
  rfl

theorem zmod_le_of_nnreal_lem_2 {φ : ℕ → ℝ → ℝ≥0} (hφ : AuxNs5949 n φ) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (hF : AuxNs6901 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : aux_sym_1797 → Δ'} (hZ' : Indep L Z') :
    t * aux_sym_127 p n φ ≤ aux_sym_6129 (t • aux_sym_9505 W (aux_sym_352 L Z')) (zmodNnrealDef_14 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := by
  rw [← zmod_eq_lem_187 S hφ hE v, eq_of_zmod_lem_261 S hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF]
  have h_step_14446 := of_zmod_lem_117 hF hE
  have h1 := aux_lem_27896 (t • aux_sym_9505 W (aux_sym_352 L Z')) (zmodPrimeNnrealDef_6 S n φ L) (zmodPrimeNnrealDef_6 S n φ L')
  rw [aux_sym_1725, aux_sym_1725, aux_eq_lem_3433 S hφ h_step_14446.aux_decl_90 hZ'] at h1
  have hu : AuxNs3134 (aux_sym_9505 W (aux_sym_352 L Z')) := (aux_sym_9660 (Loc.aux_sym_352 hZ'.1 hZ'.2.1)).aux_lem_32935 (Loc.aux_sym_352 hZ'.1 hZ'.2.1)
  have h2 := aux_lem_3482 S hφ h_step_14446.snd hu
  rw [aux_sym_876] at h2
  have ht : (0 : ℝ) ≤ t := t.2
  nlinarith

theorem eq_of_nnreal_lem_382 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) (t : ℝ≥0) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p fun _ => t) (aux_sym_9676 U) = t * integralPrimeNnrealDef_3 p (aux_sym_9676 U) := by
  unfold integralPrimeNnrealDef integralPrimeNnrealDef_3
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [aux_sym_9833.aux_sym_23, aux_sym_9676, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [aux_sym_9676, Set.indicator_of_notMem hμ]

theorem le_of_zmod_nnreal_lem_36 {Δ' : Type} {Z' : aux_sym_1797 → Δ'} (hZ' : Loc Z') (t : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : AuxNs5949 n b) (he : AuxNs5949 n e) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ aux_sym_6129 (t • aux_sym_9505 W Z') (zmodNnrealDef_14 S n b e E₁ E₂ w) := by
  have hl := (aux_lem_14401 (p := p) hE w).1
  have hu : AuxNs3134 (aux_sym_9505 W Z') := (aux_sym_9660 hZ').aux_lem_32935 hZ'
  have h1 := aux_lem_27896 (t • aux_sym_9505 W Z') (zmodPrimeNnrealDef_6 S n b (aux_sym_4010 E₁ E₂ w)) (zmodPrimeNnrealDef_6 S n e (aux_sym_8286 E₁ E₂ w))
  have h2 := aux_lem_3482 S hb hl.aux_decl_90 hu
  have h3 := aux_lem_3482 S he hl.snd hu
  rw [aux_sym_876] at h2 h3
  rw [aux_sym_1725, aux_sym_1725] at h1
  have ht : (0 : ℝ) ≤ t := t.2
  have : 0 ≤ (t : ℝ) * aux_sym_6129 (aux_sym_9505 W Z') (zmodPrimeNnrealDef_6 S n b (aux_sym_4010 E₁ E₂ w)) +
      t * aux_sym_6129 (aux_sym_9505 W Z') (zmodPrimeNnrealDef_6 S n e (aux_sym_8286 E₁ E₂ w)) := by positivity
  exact this.trans h1

theorem nnreal_card_le_of_measurable_lem_2 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (h_step_52389 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (aux_sym_6589 : v ∉ N) (hF : AuxNs6901 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : aux_sym_1797 → Δ'}
    (hZ' : Indep L Z') :
    m * (t * integralPrimeNnrealDef_3 p (aux_sym_9676 U)) + ((min t hi.toNNReal : ℝ≥0) : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 U) *
        (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (t • aux_sym_9505 W (aux_sym_352 L Z')) (zmodNnrealFinsetDef S n N U m E₁ E₂) := by
  have h_step_14446 := of_zmod_lem_117 hF hE
  rw [(aux_sym_9780 hZ').1, aux_sym_7451, eq_of_zmod_nnreal_lem_65 S hW h_step_14446.aux_decl_90 t]
  have hb := AuxNs4528.aux_le_lem_10053 (zmodNnrealFinsetDef S n N U m E₁ E₂) (aux_sym_138 (K := aux_sym_7932 p) p v)
    (zmodPrimeNnrealDef_6 S n (auxDef_5939 n fun _ => t) L) (t • aux_sym_9505 W Z')
  have hgb : ∃ B : ℝ≥0, ∀ μ, aux_sym_9676 U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [aux_sym_9676, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_step_52389 hμ).2
    · simp [aux_sym_9676, Set.indicator_of_notMem hμ]⟩
  have hg := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE (t • aux_sym_9505 W Z')
  have hpos : 0 ≤ (N.card : ℝ)⁻¹ * ∑ w ∈ N, aux_sym_6129 (t • aux_sym_9505 W Z')
      (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
    exact le_of_zmod_nnreal_lem_36 S hZ'.2.1 t (aux_lem_710 (measurable_lem_69 hU) hgb (by omega))
      (aux_lem_710 (measurable_lem_69 hU) hgb (by omega)) hE w
  have hpb := card_le_of_measurable_zmod_lem S hW hU hUI hlo h_step_52389 hm hk hE aux_sym_6589 hF (r := fun _ => t) measurable_const
    ⟨t, fun _ => le_rfl⟩ (t := min t hi.toNNReal)
    (by rw [NNReal.coe_min, Real.coe_toNNReal _ hhi]; exact min_le_right _ _) (fun _ _ => min_le_left _ _)
  rw [eq_of_nnreal_lem_382 hUI] at hpb
  linarith


theorem measurable_of_zmod_nnreal_lem_2 {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (m : ℕ) (hd : ∀ w, Measurable (d w m)) :
    Measurable (zmodNnrealFinsetDef_13 N d m) := by
  unfold zmodNnrealFinsetDef_13
  refine Measurable.real_toNNReal ((Finset.measurable_sum _ fun w _ => ?_).sub (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((measurable_coe_nnreal_real.comp (hd w)).min measurable_id)).sub
    (measurable_coe_nnreal_real.comp (hd w))

omit [Fact p.Prime] in
theorem card_le_of_zmod_nnreal_lem_12 (hW : auxDef_5356) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ}
    (hμ : μ ∈ aux_decl_165 p) : (zmodNnrealFinsetDef_13 N d m μ : ℝ) ≤ N.card * p := by
  rw [hW.1 p] at hμ
  have hμ0 : 0 < μ := by linarith [hμ.1]
  have hμp : μ ≤ p := hμ.2.le
  unfold zmodNnrealFinsetDef_13
  rw [Real.coe_toNNReal']
  refine max_le ?_ (by positivity)
  have hs : ∑ w ∈ N, (2 * min (d w m μ : ℝ) μ - d w m μ) ≤ ∑ w ∈ N, (p : ℝ) :=
    Finset.sum_le_sum fun w _ => by
      have h1 := min_le_left (d w m μ : ℝ) μ
      have h2 := min_le_right (d w m μ : ℝ) μ
      linarith
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  linarith

theorem card_le_of_zmod_nnreal_lem_2 {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (aux_sym_446 : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(zmodNnrealFinsetDef_13 N (a₁ - c₁) m μ : ℝ) - zmodNnrealFinsetDef_13 N (a₂ - c₂) m μ| ≤ N.card * (2 * δ) := by
  refine (sum_le_of_zmod_nnreal_lem_3 (N := N) (a₁ - c₁) (a₂ - c₂) m μ).trans ?_
  have : ∑ v ∈ N, |((a₁ - c₁) v m μ : ℝ) - (a₂ - c₂) v m μ| ≤ ∑ v ∈ N, 2 * δ :=
    Finset.sum_le_sum fun v _ => by
      simp only [Pi.sub_apply]
      have := nnreal_le_lem_39 (a₁ v m μ) (c₁ v m μ) (a₂ v m μ) (c₂ v m μ)
      linarith [(aux_sym_446 v).1, (aux_sym_446 v).2]
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact this

theorem card_le_of_zmod_nnreal_lem_13 {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (aux_sym_446 : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(zmodNnrealFinsetDef_26 N a₁ c₁ m μ : ℝ) - zmodNnrealFinsetDef_26 N a₂ c₂ m μ| ≤ N.card * (2 * δ) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (aux_sym_446 OnePoint.infty).1
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [zmodNnrealFinsetDef_26, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_ofNat]
    have hg := card_le_of_zmod_nnreal_lem_2 (N := N) m μ aux_sym_446
    have hS : |((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) - ((∑ v ∈ N, (a₂ v m μ + c₂ v m μ) : ℝ≥0) : ℝ)| ≤
        N.card * (2 * δ) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∑ v ∈ N, |((a₁ v m μ : ℝ) + c₁ v m μ) - (a₂ v m μ + c₂ v m μ)| ≤ ∑ v ∈ N, 2 * δ :=
        Finset.sum_le_sum fun v _ => by
          have h1 := (aux_sym_446 v).1
          have h2 := (aux_sym_446 v).2
          calc |((a₁ v m μ : ℝ) + c₁ v m μ) - (a₂ v m μ + c₂ v m μ)|
              = |((a₁ v m μ : ℝ) - a₂ v m μ) + (c₁ v m μ - c₂ v m μ)| := by ring_nf
            _ ≤ |(a₁ v m μ : ℝ) - a₂ v m μ| + |(c₁ v m μ : ℝ) - c₂ v m μ| := abs_add_le _ _
            _ ≤ 2 * δ := by linarith
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have ht := nnreal_le_lem_39 (∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) (zmodNnrealFinsetDef_13 N (a₁ - c₁) m μ)
      (∑ v ∈ N, (a₂ v m μ + c₂ v m μ)) (zmodNnrealFinsetDef_13 N (a₂ - c₂) m μ)
    rw [← sub_div, abs_div, abs_two]
    linarith
  · simp only [zmodNnrealFinsetDef_26, aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero, abs_zero]
    positivity

theorem le_of_nnreal_lem_204 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {aux_sym_2554 aux_sym_2711 D : ℝ}
    (hCf : ∀ μ ∈ aux_decl_165 p, (f μ : ℝ) ≤ aux_sym_2554) (h_step_21196 : ∀ μ ∈ aux_decl_165 p, (g μ : ℝ) ≤ aux_sym_2711) (hD : 0 ≤ D)
    (h : ∀ μ ∈ aux_decl_165 p, (f μ : ℝ) ≤ g μ + D) :
    integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p f) ≤ integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p g) + D * (measureEnnrealDef p).real Set.univ := by
  unfold integralPrimeNnrealDef_3
  have hi := (integrable_of_measurable_nnreal_lem_4 hg h_step_21196).add (integrable_const D)
  calc ∫ μ, (aux_sym_9833.aux_sym_23 p f μ : ℝ) ∂measureEnnrealDef p ≤ ∫ μ, ((aux_sym_9833.aux_sym_23 p g μ : ℝ) + D) ∂measureEnnrealDef p := by
        refine integral_mono (integrable_of_measurable_nnreal_lem_4 hf hCf) hi fun μ => ?_
        by_cases hμ : μ ∈ aux_decl_165 p
        · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]; exact h μ hμ
        · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, hD]
    _ = ∫ μ, (aux_sym_9833.aux_sym_23 p g μ : ℝ) ∂measureEnnrealDef p + D * (measureEnnrealDef p).real Set.univ := by
        rw [integral_add (integrable_of_measurable_nnreal_lem_4 hg h_step_21196) (integrable_const D), integral_const, smul_eq_mul, mul_comm]

theorem le_of_nnreal_lem_186 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {aux_sym_2554 aux_sym_2711 D : ℝ}
    (hCf : ∀ μ ∈ aux_decl_165 p, (f μ : ℝ) ≤ aux_sym_2554) (h_step_21196 : ∀ μ ∈ aux_decl_165 p, (g μ : ℝ) ≤ aux_sym_2711) (hD : 0 ≤ D)
    (h : ∀ μ ∈ aux_decl_165 p, (f μ : ℝ) ≤ g μ + D) (t : ℝ≥0) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p fun μ => min t μ.toNNReal) ≤
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p g) (aux_sym_9833.aux_sym_23 p fun μ => min t μ.toNNReal) + D * t * (measureEnnrealDef p).real Set.univ := by
  unfold integralPrimeNnrealDef
  have hw : Measurable fun μ : ℝ => min t μ.toNNReal := measurable_const.min measurable_real_toNNReal
  have hwb : ∀ μ, (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) ≤ t := fun μ => by
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, NNReal.coe_min]; exact min_le_left _ _
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
  have h_step_31256 : Measurable fun μ => (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) :=
    measurable_coe_nnreal_real.comp (hw.indicator measurable_lem_43)
  have aux_sym_8200 : ∀ {F : ℝ → ℝ≥0} (hF : Measurable F) {C : ℝ} (hC : ∀ μ ∈ aux_decl_165 p, (F μ : ℝ) ≤ C),
      Integrable (fun μ => ((aux_sym_9833.aux_sym_23 p F μ * aux_sym_9833.aux_sym_23 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ)) (measureEnnrealDef p) := by
    intro F hF C hC
    refine integrable_of_measurable_lem_14 (p := p) ?_ (max C 0 * t) fun μ => ?_
    · simp only [NNReal.coe_mul]
      exact (measurable_coe_nnreal_real.comp (hF.indicator measurable_lem_43)).mul h_step_31256
    · simp only [NNReal.coe_mul, abs_mul, NNReal.abs_eq]
      refine mul_le_mul ?_ (hwb μ) (by positivity) (by positivity)
      by_cases hμ : μ ∈ aux_decl_165 p
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]; exact (hC μ hμ).trans (le_max_left _ _)
      · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
  have hi := (aux_sym_8200 hg h_step_21196).add (integrable_const (D * t))
  calc ∫ μ, ((aux_sym_9833.aux_sym_23 p f μ * aux_sym_9833.aux_sym_23 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) ∂measureEnnrealDef p
        ≤ ∫ μ, (((aux_sym_9833.aux_sym_23 p g μ * aux_sym_9833.aux_sym_23 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) + D * t) ∂measureEnnrealDef p := by
        refine integral_mono (aux_sym_8200 hf hCf) hi fun μ => ?_
        simp only [NNReal.coe_mul]
        have hw0 : (0 : ℝ) ≤ aux_sym_9833.aux_sym_23 p (fun μ : ℝ => min t μ.toNNReal) μ := NNReal.coe_nonneg _
        by_cases hμ : μ ∈ aux_decl_165 p
        · have e1 : (aux_sym_9833.aux_sym_23 p f μ : ℝ) = f μ := by simp [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
          have e2 : (aux_sym_9833.aux_sym_23 p g μ : ℝ) = g μ := by simp [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
          rw [e1, e2]
          have := h μ hμ
          have := hwb μ
          nlinarith
        · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
          positivity
    _ = _ := by
        rw [integral_add (aux_sym_8200 hg h_step_21196) (integrable_const _), integral_const, smul_eq_mul]
        simp only [NNReal.coe_mul]
        ring



theorem measurable_le_of_zmod_nnreal_lem {a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, AuxNs5949 n (a₁ w))
    (hc : ∀ w, AuxNs5949 n (c₁ w)) (m : ℕ) :
    Measurable (zmodNnrealFinsetDef_26 N a₁ c₁ m) ∧ ∃ C : ℝ, ∀ μ ∈ aux_decl_165 p, (zmodNnrealFinsetDef_26 N a₁ c₁ m μ : ℝ) ≤ C := by
  choose aux_sym_7615 h_step_37978 using fun w => (ha w).2.1
  choose aux_sym_7990 hBc using fun w => (hc w).2.1
  have hg := measurable_of_zmod_nnreal_lem_2 (N := N) (d := a₁ - c₁) m fun w => ((ha w).1 m).sub ((hc w).1 m)
  refine ⟨?_, ⟨∑ w ∈ N, ((aux_sym_7615 w : ℝ) + aux_sym_7990 w), fun μ hμ => ?_⟩⟩
  · unfold zmodNnrealFinsetDef_26
    refine Measurable.indicator ?_ measurable_lem_43
    have hs : Measurable fun μ => ∑ v ∈ N, (a₁ v m μ + c₁ v m μ) :=
      Finset.measurable_sum N fun w _ => ((ha w).1 m).add ((hc w).1 m)
    exact (hs.sub hg).div_const 2
  · simp only [zmodNnrealFinsetDef_26, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_ofNat]
    have h1 : ((((∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) - zmodNnrealFinsetDef_13 N (a₁ - c₁) m μ : ℝ≥0)) : ℝ) ≤
        ((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 tsub_le_self
    have h2 : ((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) ≤ ∑ w ∈ N, ((aux_sym_7615 w : ℝ) + aux_sym_7990 w) := by
      push_cast
      exact Finset.sum_le_sum fun w _ => add_le_add (NNReal.coe_le_coe.2 (h_step_37978 w m μ))
        (NNReal.coe_le_coe.2 (hBc w m μ))
    have h3 : (0 : ℝ) ≤ ((((∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) - zmodNnrealFinsetDef_13 N (a₁ - c₁) m μ : ℝ≥0)) : ℝ) :=
      NNReal.coe_nonneg _
    linarith


end aux_sym_9833.AuxNs6085
