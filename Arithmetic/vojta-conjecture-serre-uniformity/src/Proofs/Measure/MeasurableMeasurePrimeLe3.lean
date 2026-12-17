import Proofs.Measure.MeasureMvpolyTrace

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249
open aux_sym_4249.AuxNs4096.AuxNs5507 (AuxStruct92 AuxNs34 aux_sym_5591 aux_sym_378 aux_sym_4028 measurable_of_nnreal_lem_3)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_384)

section h_step_4445
variable {B : Type} (P : aux_sym_5591)

private theorem aux_le_lem_6919 {ω : AuxNs34 B} (h : ω ∈ P.aux_sym_7723) (β : B) :
    P.y ω β - P.Δ ≤ (ω β).2 ∧ (ω β).2 < P.y ω β := by
  simp only [aux_sym_5591.aux_sym_7723, aux_sym_5591.auxDef_3263, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  have aux_sym_6589 := (h.1 β)
  simp only [aux_sym_5591.y, aux_sym_4028] at aux_sym_6589 ⊢
  constructor <;> linarith [aux_sym_6589.1, aux_sym_6589.2]

private theorem aux_subset_lem_69 : (P.aux_sym_7723 : Set (AuxNs34 B)) ⊆ P.aux_sym_2331 := by
  intro ω h
  simp only [aux_sym_5591.aux_sym_7723, aux_sym_5591.auxDef_3263, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  exact fun β => ⟨(h.1 β).1, (h.2 β).1⟩

private theorem measurable_le_lem_3 [Finite B] (τ : B → ℝ) (r : ℝ) :
    MeasurableSet {ω : AuxNs34 B | ∀ β, |P.y ω β - τ β| ≤ r} := by
  have := Fintype.ofFinite B
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β =>
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_pi_apply β).comp P.measurable_lem_156).sub_const _)) measurable_const

end h_step_4445

variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem sum_eq_lem_617 (t : aux_sym_384 dep → ℕ) : sumDef_110 p 1 t = ∑ β, auxDef_8919 p t β := by
  simp [sumDef_110]

private theorem aux_sym_7455 [Fact p.Prime] [DecidableEq ι] {n : ℕ} {a e σ : ℝ} (scale : auxDef_5179)
    (S : PrimeDistCardStruct p dep n a e σ) :
    3 * (Fintype.card (aux_sym_384 dep) : ℝ) +
        Fintype.card (aux_sym_384 dep) * (aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ).Δ ≤
      e * (aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ).N ∧
    0 ≤ (Fintype.card (aux_sym_384 dep) : ℝ) * (aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ).Δ ∧
    (aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ).N ≤ (aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ).R := by
  obtain ⟨h80, -, h2, h_step_43846, -, -, h_step_47979, -⟩ := scale _ n a e σ _ S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (aux_sym_384 dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have hR : (aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ).R = σ ^ 2 := rfl
  have hΔ : 3 ≤ (aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ).Δ := by linarith
  have hσ : 1 ≤ σ := by nlinarith [one_le_mul_of_one_le_of_one_le hb hn]
  refine ⟨?_, by positivity, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hΔ (by linarith : (0 : ℝ) ≤ Fintype.card (aux_sym_384 dep))]
  · rw [hR]
    nlinarith

private theorem card_le_lem_385 {P : aux_sym_5591} {t : aux_sym_384 dep → ℕ} {ω : AuxNs34 (aux_sym_384 dep)} (hO : ω ∈ P.aux_sym_2339)
    (hg : ω ∈ P.aux_sym_7723) (hω : ∀ β, |P.y ω β - auxDef_8919 p t β| ≤ 3) :
    P.N - 3 * Fintype.card (aux_sym_384 dep) ≤ sumDef_110 p 1 t := by
  obtain ⟨-, aux_sym_6598⟩ := hO
  have hsum : P.N ≤ ∑ β, (ω β).2 := by
    rcases aux_sym_6598 with ⟨β, hβ⟩ | h
    · simp only [aux_sym_5591.aux_sym_7723, aux_sym_5591.auxDef_3263, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg
      exact absurd hβ (not_le.2 (hg.1 β).2)
    · exact h
  have key : ∑ β, ((ω β).2 - 3) ≤ ∑ β, auxDef_8919 p t β := Finset.sum_le_sum fun β _ => by
    linarith [(aux_le_lem_6919 P hg β).2, (abs_le.1 (hω β)).2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  rw [sum_eq_lem_617]
  linarith

theorem aux_lem_782 : auxDef_9901 := by
  intro scale p _ ι _ _ dep n a e σ S
  obtain ⟨aux_sym_3898, h_step_13546, h_step_42370⟩ := aux_sym_7455 scale S
  have he := S.sizes.aux_sym_10411.1
  set P := aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ
  have hO : ∀ {t : aux_sym_384 dep → ℕ} {ω : AuxNs34 (aux_sym_384 dep)}, ω ∈ P.aux_sym_2339 → ω ∈ P.aux_sym_7723 →
      (∀ β, |P.y ω β - auxDef_8919 p t β| ≤ 3) → (1 - e) * P.N ≤ sumDef_110 p 1 t :=
    fun hO hg hω => by linarith [card_le_lem_385 (p := p) hO hg hω]
  have h_step_14193 := P.measurable_lem_72 (B := aux_sym_384 dep)
  have h_step_16706 := P.measurable_lem_41 (B := aux_sym_384 dep)
  have h_step_4125 := P.measurable_lem_13 (B := aux_sym_384 dep)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine S.X.C.aux_le_lem_9417 (h_step_14193.diff h_step_4125) h_step_16706
      (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
    by_contra h_step_27837
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at h_step_27837
    refine hg ⟨fun β => ⟨(hM β).1, h_step_27837.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
    have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
    linarith [h_step_27837.2]
  · exact S.X.C.aux_le_lem_9417 h_step_16706 h_step_14193 Set.inter_subset_left.eventuallyLE
  · refine S.Z.G.aux_lem_490 fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono ?_)
    refine S.X.C.aux_le_lem_9417 (h_step_4125.inter (measurable_le_lem_3 _ _ _)) h_step_16706
      (LE.le.eventuallySubset fun ω ⟨hg, hω⟩ => ⟨aux_subset_lem_69 _ hg, .inr ?_⟩)
    have key : ∑ β, (auxDef_8919 p t β - (3 + P.Δ)) ≤ ∑ β, (ω β).2 :=
      Finset.sum_le_sum fun β _ => by
        linarith [(aux_le_lem_6919 _ hg β).1, (abs_le.1 (hω β)).1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    have ht' : (1 + e) * P.N ≤ ∑ β, auxDef_8919 p t β := by
      simpa [sum_eq_lem_617] using ht
    change P.N ≤ ∑ β, (ω β).2
    nlinarith
  · exact (S.Z.L.lift_le _ h_step_16706).trans
      (S.Z.G.aux_le_lem_365 fun t ⟨ω, ⟨h_step_27837, hg⟩, hω⟩ _ => hO h_step_27837 hg hω)
  · intro w γ hw
    have aux_sym_8385 : MeasurableSet {ω : AuxNs34 (aux_sym_384 dep) | γ * P.N ≤ aux_sym_378 0 (fun β => w β.1.1) ω} :=
      measurableSet_le measurable_const (measurable_of_nnreal_lem_3 _ _)
    have h_step_55390 : aux_sym_2394 S.X.toAuxStruct92 P (.c w γ) =
        S.X.C.cell (P.aux_sym_2331 ∩ {ω | γ * P.N ≤ aux_sym_378 0 (fun β => w β.1.1) ω} ∪ P.aux_sym_2339) := by
      rw [aux_sym_2394, S.X.aux_sym_6181, AuxStruct92.M, AuxStruct92.AuxStruct4, ← S.X.C.measurable_fld_2 _ _ h_step_14193 aux_sym_8385,
        ← S.X.C.measurable_fld_5 _ _ (h_step_14193.inter aux_sym_8385) h_step_16706]
    rw [h_step_55390]
    refine (S.Z.L.lift_le _ ((h_step_14193.inter aux_sym_8385).union h_step_16706)).trans
      (S.Z.G.aux_le_lem_365 fun t ⟨ω, ⟨hE, hg⟩, hω⟩ _ => ?_)
    rcases hE with ⟨-, hγ⟩ | h_step_27837
    · refine .inl ?_
      simp only [Set.mem_ofPred_eq, aux_sym_378, Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add] at hγ
      have key : ∑ β, ((w β.1.1 : ℝ) * (ω β).2 - 3) ≤ ∑ β, (w β.1.1 : ℝ) * auxDef_8919 p t β :=
        Finset.sum_le_sum fun β _ => by
          have h0 : (0 : ℝ) ≤ w β.1.1 := (w β.1.1).2
          have h1 : (w β.1.1 : ℝ) ≤ 1 := by exact_mod_cast hw β.1.1
          have hc : (ω β).2 - 3 ≤ auxDef_8919 p t β := by
            linarith [(aux_le_lem_6919 _ hg β).2, (abs_le.1 (hω β)).2]
          nlinarith [mul_le_mul_of_nonneg_left hc h0]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
      change _ ≤ sumDef_110 p (fun l => (w l : ℝ)) t
      simp only [sumDef_110]
      nlinarith
    · exact .inr (hO h_step_27837 hg hω)

end aux_sym_5167.AuxNs6095
