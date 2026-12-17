module

public import Proofs.Measure.MeasureZmodPrimeDefs24
public import Proofs.Measure.MeasureIntegralPrime5

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4545
open aux_sym_10020 AuxNs355 AuxNs112 MeasurableMeasureNs103
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}

def aux_sym_302 (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem of_measure_lem_7 {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : aux_sym_7570 n (aux_sym_302 p t) :=
  aux_sym_7570.aux_lem_216 (Measurable.ite measurableSet_Iic measurable_const measurable_const) p
    (.of_forall fun x => by unfold aux_sym_302; split_ifs <;> simp [(Fact.out : p.Prime).one_le])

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
  have h0 : Tendsto G atBot (𝓝 0) := tendsto_const_nhds.congr'
    ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have hG : ∀ t, p * lo ≤ t → G t = aux_sym_1324 P₀ P₀ := fun t h =>
    aux_eq_lem_14813 (R.top t trivial h) (R.top t trivial h)
  have h1 : Tendsto G atTop (𝓝 (aux_sym_1324 P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono fun t h => (hG t h).symm)
  have := G.isFiniteMeasure h0 h1
  obtain ⟨J, aux_sym_5952, hW⟩ := aux_lem_16274 (n := G.measure) R.E
    (fun s t => R.compat s trivial t trivial)
    (fun s t h => R.mono s trivial t trivial h) fun s t h => by
      rw [R.aux_sym_8686 s trivial t trivial h, measureReal_def, G.measure_Iic h0, sub_zero]
      exact (ENNReal.toReal_ofReal (aux_sym_4739 _)).symm
  have hlo : G.measure (Iio lo) = 0 := by
    rw [G.measure_Iio h0, leftLim_eq_of_tendsto
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t h =>
        (R.bot t trivial h).symm))]
    simp
  have hhi : G.measure (Ioi (p * lo)) = 0 := by rw [G.measure_Ioi h1, hG _ le_rfl]; simp
  have hs : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := ae_iff.2 <| measure_mono_null
    (fun x hx => by by_contra h; simp at h; exact hx ⟨h.1, h.2⟩) (measure_union_null hlo hhi)
  have hA : aux_sym_7570 G.measure fun _ => (1 : ℝ) := aux_sym_7570.const zero_le_one
  have hI : ∀ t, aux_sym_7570 G.measure ((Iic t).indicator 1) := fun t => hA.aux_decl_155 measurableSet_Iic
  have h1P : Eqv (J.I fun _ => 1) P₀ := aux_lem_4045 (J.aux_decl_23 (hI (p * lo)) hA
    (hs.mono fun x hx => by simp [hx.2]))
    (aux_lem_4045 (aux_sym_5952 (p * lo)) (R.top _ trivial le_rfl))
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le)]; simp
  have hQ : ∀ t, Eqv (J.I (aux_sym_302 p t)) (R.Q t) := fun t => by
    have hs := J.aux_lem_30756 hA ((hI t).smul ((p : ℝ≥0) - 1)) (of_measure_lem_7 (p := p) t)
      (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [aux_sym_302, hx, hc])
    exact aux_lem_74 (aux_lem_2535 hs h1P (aux_lem_4045 (J.of_nnreal_lem_157 _ (hI t) ((hI t).smul _)
      (.of_forall fun _ => rfl)) (of_nnreal_lem_157 (aux_sym_5952 t) _)) (aux_lem_25646 _)) (R.sum t trivial)
  have h_step_21393 : ∀ {A B C : AuxNs112 a}, Le A B → Eqv B C → Le A C := fun ⟨D, h⟩ e =>
    ⟨D, aux_lem_2535 h (aux_lem_25646 _) (aux_lem_25646 _) e⟩
  have h_step_53269 : ∀ {A B C : AuxNs112 a}, Le B A → Eqv B C → Le C A := fun ⟨D, h⟩ e =>
    ⟨D, aux_lem_2535 h e (aux_lem_25646 _) (aux_lem_25646 _)⟩
  exact ⟨{ n := G.measure, supp := hs, J := J
           base := fun hφ => hW X (fun t => R.base t trivial) _ hφ
           aux_sym_4357 := hP.congr hM (aux_lem_5075 h1P)
           lower := fun t ht => h_step_21393 (by simpa only [min_eq_left ht] using R.lower t trivial)
             (aux_lem_5075 (hQ t))
           upper := fun t ht => h_step_53269 (R.upper t trivial ht) (aux_lem_5075 (hQ t)) }⟩

end aux_sym_4249.aux_sym_1256.AuxNs4545
