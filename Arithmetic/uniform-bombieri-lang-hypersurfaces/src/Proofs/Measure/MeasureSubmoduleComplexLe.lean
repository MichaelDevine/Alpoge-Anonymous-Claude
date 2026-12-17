import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs528

theorem aux_le_lem_2253 {X : Type} (Ω : Set X) (σ : ℂ → X) (θ : X → ℝ) (t K : ℝ)
    (h_step_54887 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ s ∈ Ω) (hK : ∀ x ∈ Ω, 0 ≤ θ x + K)
    (ht : complexEventuallyNhdsDef_13 σ θ t) : t ≤ 0 := by
  by_contra h
  replace h := not_le.mp h
  obtain ⟨c, hc⟩ := ht
  have aux_sym_5417 : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] (0 : ℂ)) atBot := by
    simp_rw [Real.log_pow]
    push_cast
    exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot two_pos
  obtain ⟨s, hs1, aux_sym_4074, h_step_49251⟩ :=
    ((aux_sym_5417.eventually_lt_atBot ((-K - c - 1) / t)).and (hc.and h_step_54887)).exists
  have h1 := (lt_div_iff₀ h).mp hs1
  have h2 := (abs_le.mp aux_sym_4074).2
  have h3 := hK _ h_step_49251
  nlinarith

theorem aux_lem_6933 {X : Type} (σ : ℂ → X) (κ θ : X → ℝ) (a t ε : ℝ) (hκ : complexEventuallyNhdsDef_13 σ κ a)
    (hθ : complexEventuallyNhdsDef_13 σ θ t) : complexEventuallyNhdsDef_13 σ (fun x => κ x - ε * θ x) (a - ε * t) := by
  obtain ⟨c1, h1⟩ := hκ
  obtain ⟨c2, h2⟩ := hθ
  refine ⟨c1 + |ε| * c2, ?_⟩
  filter_upwards [h1, h2] with s hs1 aux_sym_4074
  have e : κ (σ s) - ε * θ (σ s) - (a - ε * t) * Real.log (‖s‖ ^ 2) =
      (κ (σ s) - a * Real.log (‖s‖ ^ 2)) - ε * (θ (σ s) - t * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  calc _ ≤ |κ (σ s) - a * Real.log (‖s‖ ^ 2)| + |ε * (θ (σ s) - t * Real.log (‖s‖ ^ 2))| :=
        abs_sub _ _
    _ ≤ c1 + |ε| * c2 := by rw [abs_mul]; gcongr

theorem aux_le_lem_4378 (a t o : ℤ) (ε : ℝ) (ht : t ≤ 0)
    (h : -1 < (a : ℝ) - ε * t + o) : (1 + ε) * (t : ℝ) ≤ (a : ℝ) + o := by
  rcases lt_or_eq_of_le ht with ht' | ht'
  · have h1 : t ≤ 0 - 1 := Int.le_sub_one_of_lt ht'
    have h2 : (t : ℝ) ≤ -1 := by exact_mod_cast h1
    nlinarith
  · subst ht'
    have h1 : (-1 : ℝ) < ((a + o : ℤ) : ℝ) := by push_cast; simpa using h
    have h2 : (-1 : ℤ) < a + o := by exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ a + o := by omega
    have h4 : (0 : ℝ) ≤ ((a + o : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    simpa using h4

end AuxNs528

theorem AuxNs528 : auxDef_11794 := by
  intro l h_step_9791 h_step_20001 X _ C κ θ ε hC hκ hθ h_step_54337 hε h_step_42243
  obtain ⟨k, β, e, σ, r, hE⟩ := l.aux_sym_1207 X C hC
  obtain ⟨hr, -, h_step_53596, -⟩ := id hE
  obtain ⟨-, -, hInt, -, h_step_28045, -, -⟩ := l.fld_1389 X C k β e σ r hC hE
  obtain ⟨-, -, -, -, -, h_step_3574, -, -, h_step_25960⟩ := l.aux_sym_11016 1 X C hC
  obtain ⟨h_step_5157, -, -, -, h_step_43315⟩ := l.degree X C hC
  have aux_sym_939 : ∀ φ, C.AuxNs179 φ → C.AuxNs627 φ := by
    rintro φ ⟨B, B', hB, hB', rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have h_step_21435 := (h_step_25960 κ (aux_sym_939 κ hκ)).1
  have h_step_53260 := (h_step_25960 θ (aux_sym_939 θ hθ)).1
  choose h_step_1952 h_step_39699 using fun i => hInt κ i hκ
  choose h_step_27163 h_step_18368 using fun i => hInt θ i hθ
  have hφc : ContinuousOn (fun x => κ x - ε * θ x) C.Ω := h_step_21435.sub (continuousOn_const.mul h_step_53260)
  have h_step_26621 := (h_step_9791 X C k β e σ r (fun x => κ x - ε * θ x) hC hE hφc).1
    (fun i => (h_step_1952 i : ℝ) - ε * h_step_27163 i)
    (fun i => AuxNs528.aux_lem_6933 _ _ _ _ _ _ (h_step_39699 i) (h_step_18368 i))
  have hlt := h_step_26621.mp h_step_42243
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ C.Ω, (0 : X → ℝ) x ≤ θ x + K := h_step_54337
  have h_step_30164 : ∀ i, h_step_27163 i ≤ 0 := by
    intro i
    have aux_sym_7472 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω := by
      have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
      have hc : Continuous fun s : ℂ => ‖s‖ ^ e i := continuous_norm.pow _
      have h0 : ‖(0 : ℂ)‖ ^ e i < r := by
        rw [norm_zero, zero_pow (ne_of_gt (h_step_53596 i).1)]
        exact hr
      have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e i < r := (hc.tendsto 0).eventually (gt_mem_nhds h0)
      filter_upwards [h1, nhdsWithin_le_nhds h2] with s hs1 aux_sym_4074
      have hs : s ∈ complexNormDef_42 (e i) r := by
        exact ⟨hs1, aux_sym_4074⟩
      exact ((h_step_53596 i).2.2.2 s hs).1
    have := AuxNs528.aux_le_lem_2253 C.Ω (σ i) θ (h_step_27163 i) K aux_sym_7472 (fun x hx => hK x hx) (h_step_18368 i)
    exact_mod_cast this
  have aux_sym_5024 : ∀ i, (1 + ε) * (h_step_27163 i : ℝ) ≤ h_step_1952 i + complexOptionDef_10 (β i) (e i) := fun i =>
    AuxNs528.aux_le_lem_4378 _ _ _ ε (h_step_30164 i) (hlt i)
  have h_step_21545 : C.aux_sym_327 κ = -∑ i, (h_step_1952 i : ℝ) :=
    h_step_5157 _ _ (h_step_28045 κ (fun i => (h_step_1952 i : ℝ)) h_step_21435 h_step_39699)
  have h_step_53478 : C.aux_sym_327 θ = -∑ i, (h_step_27163 i : ℝ) :=
    h_step_5157 _ _ (h_step_28045 θ (fun i => (h_step_27163 i : ℝ)) h_step_53260 h_step_18368)
  have hg := h_step_20001 X C k β e σ r 0 1 hC hE h_step_3574 le_rfl
  have d0 : C.aux_sym_327 0 = 0 := by
    have := (h_step_43315 0 (Submodule.zero_mem _)).2.1 0
    simpa using this
  simp only [Nat.cast_one, one_smul, zero_add, d0] at hg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => aux_sym_5024 i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold aux_sym_2191.aux_sym_2928
  rw [h_step_21545, h_step_53478]
  push_cast
  linarith

end aux_sym_5167.aux_sym_7962.AuxNs20
