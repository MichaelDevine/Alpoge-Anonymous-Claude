module

public import Proofs.Measure.MeasureZmodPrimeDefs10
public import Proofs.Measure.MeasureIntegralPrime

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4545
open aux_sym_10020 AuxNs355 AuxNs112 MeasurableMeasureNs103
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}

def aux_sym_302 (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem of_measure_lem_7 {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : aux_sym_7570 n (aux_sym_302 p t) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  refine .aux_lem_216 (Measurable.ite measurableSet_Iic measurable_const measurable_const) p (.of_forall fun x => ?_)
  unfold aux_sym_302
  split_ifs <;> constructor <;> linarith

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
structure Spec (X : AuxNs112 a) (lo : ℝ) where
  n : Measure ℝ
  [fin : IsFiniteMeasure n]
  supp : ∀ᵐ x ∂n, x ∈ Icc lo (p * lo)
  J : Integral a n
  base : ∀ {φ}, aux_sym_7570 n φ → AuxNs415 (J.I φ) X
  aux_sym_4357 : (J.I fun _ => 1).AuxNs5483
  lower : ∀ t ≤ p * lo, Le (t.toNNReal • X) (J.I (aux_sym_302 p t))
  upper : ∀ t, lo ≤ t → Le (J.I (aux_sym_302 p t)) ((p * t).toNNReal • X)

theorem AuxNs451.aux_lem_13775 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {X P₀ : AuxNs112 a} {lo : ℝ} {D : Set ℝ}
    (R₀ : AuxNs451 X P₀ lo D) (hD : Dense D) (hP : P₀.AuxNs5483) : Nonempty (Spec X lo) := by
  obtain ⟨R, hR⟩ := R₀.aux_lem_25395 hD
  let G : StieltjesFunction ℝ :=
    ⟨fun t => aux_sym_1324 (R.E t) (R.E t), fun s t h => R.aux_le_lem_7088 trivial trivial h, hR⟩
  have hG : ∀ t, G t = aux_sym_1324 (R.E t) (R.E t) := fun _ => rfl
  have htop : ∀ t, p * lo ≤ t → G t = aux_sym_1324 P₀ P₀ := fun t h => aux_eq_lem_14813 (R.top t trivial h) (R.top t trivial h)
  have hb : Tendsto G atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have ht : Tendsto G atTop (𝓝 (aux_sym_1324 P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (p * lo)).mono fun t h => (htop t h).symm)
  have := G.isFiniteMeasure hb ht
  have hsupp : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := by
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto lo
    have h₁ : ∀ᵐ x ∂G.measure, ∀ k, x ∉ Iic (u k) := ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Iic hb, hG, R.bot _ trivial (hu k)]; simp)
    have h₂ : ∀ᵐ x ∂G.measure, x ∉ Ioi (p * lo) := measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Ioi ht, htop _ le_rfl]; simp)
    filter_upwards [h₁, h₂] with x h₁ h₂
    exact ⟨le_of_tendsto' hlim fun k => (not_le.1 (h₁ k)).le, not_lt.1 h₂⟩
  obtain ⟨J, aux_sym_5952, h_step_21458⟩ := aux_lem_16274 (n := G.measure) R.E (fun s t => R.compat s trivial t trivial)
    (fun s t => R.mono s trivial t trivial) fun s t h => by
      rw [R.aux_sym_8686 s trivial t trivial h, Measure.real, G.measure_Iic hb, sub_zero, hG,
        ENNReal.toReal_ofReal (aux_sym_4739 _)]
  have a₁ : aux_sym_7570 G.measure fun _ => 1 := .const zero_le_one
  have aI : ∀ t, aux_sym_7570 G.measure ((Iic t).indicator 1) := fun t => a₁.aux_decl_155 measurableSet_Iic
  have h₁ : Eqv (J.I fun _ => 1) P₀ := by
    refine aux_lem_4045 (J.aux_decl_23 (aI (p * lo)) a₁ ?_) (aux_lem_4045 (aux_sym_5952 _) (R.top _ trivial le_rfl))
    filter_upwards [hsupp] with x hx
    simp [hx.2]
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hQ : ∀ t, Eqv (R.Q t) (J.I (aux_sym_302 p t)) := fun t => by
    have h₂ := J.aux_lem_30756 a₁ ((aI t).smul ((p : ℝ≥0) - 1)) (of_measure_lem_7 (p := p) t) (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [aux_sym_302, hx, NNReal.coe_sub hp])
    have h₃ := J.of_nnreal_lem_157 ((p : ℝ≥0) - 1) (aI t) ((aI t).smul _) (.of_forall fun _ => rfl)
    exact aux_lem_74 (R.sum t trivial) (aux_lem_2535 h₂ h₁ (aux_lem_4045 h₃ (of_nnreal_lem_157 (aux_sym_5952 t) _)) (aux_lem_25646 _))
  exact ⟨{ n := G.measure
           supp := hsupp
           J := J
           base := fun hφ => h_step_21458 X (fun t => R.base t trivial) _ hφ
           aux_sym_4357 := hP.congr hM (aux_lem_5075 h₁)
           lower := fun t h => by simpa only [min_eq_left h] using (R.lower t trivial).congr (aux_lem_25646 _) (hQ t)
           upper := fun t h => (R.upper t trivial h).congr (hQ t) (aux_lem_25646 _) }⟩

end aux_sym_4249.aux_sym_1256.AuxNs4545
