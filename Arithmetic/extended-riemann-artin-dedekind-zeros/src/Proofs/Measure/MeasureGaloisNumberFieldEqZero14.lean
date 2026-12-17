module

public import Proofs.Measure.MeasureGaloisNumberField154
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldLe172
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureIntegralFilterExists2
public import Proofs.Topology.PrimeFilterDistEqZero2
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_eq_zero_lem_7 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m q : ℕ) [NeZero q] (a : aux_sym_4209 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q), E.AuxNs2627 m a q → AuxNs2909 X →
      E.S.aux_sym_10069 (E.S.aux_sym_344 (E.A • E.ℛ.aux_sym_3555 a q X)) = 0 ∧ dist (E.S.aux_sym_344 (E.A • E.ℛ.aux_sym_3555 a q X)) AuxNs423.o ≤ E.A * E.Z ^ 2 := by
  obtain ⟨c, hc⟩ := aux_le_lem_8427 (L := L)
  refine ⟨c, fun E hE m q _ a X h_step_34073 hX => ⟨(E.S.aux_sym_195.dist_nnreal_eq_zero_lem (E.A • E.ℛ.aux_sym_3555 a q X) 0).2.1, ?_⟩⟩
  have h1 := hc E hE m q a X h_step_34073 hX
  have aux_sym_5944 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have h0 := aux_sym_6881 (E.ℛ.aux_sym_3555 a q X)
  have hn : aux_sym_2804 (E.ℛ.aux_sym_3555 a q X) ≤ E.Z := by nlinarith
  have hc' : aux_sym_2804 (E.ℛ.aux_sym_3555 a q X).aux_sym_2728 ≤ aux_sym_2804 (E.ℛ.aux_sym_3555 a q X) := by
    have h2 := aux_sym_6440.aux_eq_lem_10909 (by rw [aux_sym_3844.aux_sym_10508]; exact E.w.W.mass) (E.ℛ.aux_sym_3555 a q X)
    have h3 := aux_sym_6881 (E.ℛ.aux_sym_3555 a q X).aux_sym_2728
    nlinarith [sq_nonneg (E.ℛ.aux_sym_3555 a q X).aux_sym_181]
  calc dist (E.S.aux_sym_344 (E.A • E.ℛ.aux_sym_3555 a q X)) AuxNs423.o = aux_sym_2804 (E.A • E.ℛ.aux_sym_3555 a q X).aux_sym_2728 :=
        E.S.aux_sym_195.dist_eq_lem_21 _
    _ = E.A * aux_sym_2804 (E.ℛ.aux_sym_3555 a q X).aux_sym_2728 := by rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871]
    _ ≤ E.A * E.Z := mul_le_mul_of_nonneg_left (hc'.trans hn) E.A.2
    _ ≤ E.A * E.Z ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) E.A.2

theorem alg_hom_dist_ne_zero_lem (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r₀ q : ℕ) [NeZero q] (g : AuxNs2220 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (n : E.S.X), 1 ≤ m → (r₀ : ℝ) ≤ E.Z ^ 3 →
      (∀ τ j, g τ j ≤ m) →
      (∀ x y : (L ≃ₐ[ℚ] L) × ℕ, g x.1 x.2 ≠ 0 → g y.1 y.2 ≠ 0 → E.auxDef_12773 x = E.auxDef_12773 y → x = y) →
      (∀ V, E.algHomFinsetSumDef_4 g V ≤ r₀) → E.AuxNs2627 m (E.aux_sym_205 g) q → E.AuxNs421 m r₀ q → AuxNs2909 X → E.S.aux_sym_10069 n = 0 →
      dist n AuxNs423.o ≤ E.A * E.Z ^ 2 →
      ∑ τ, ∑ j ∈ Finset.range E.aux_sym_7328, E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ j (g τ j))) q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 g) q X) n := by
  intro k
  obtain ⟨c, hc⟩ := dist_sum_eq_zero_lem_2 hH k
  refine ⟨c, fun E hE m r₀ q _ g X n hm hr hg huniq h_step_41141 h_step_34073 h_step_51285 hX hvol hdist => ?_⟩
  classical
  have h_step_52453 : ∀ f : AuxNs2220 L, E.aux_sym_8338 (fun τ j k => if k < f τ j then 1 else 0) = E.aux_sym_205 f := by
    intro f
    funext τ k μ
    simp only [AuxNs3964.aux_sym_8338, AuxNs3964.aux_sym_205]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have aux_sym_6647 : ∀ f : AuxNs2220 L, (∀ τ, ∀ j < E.aux_sym_7328, f τ j = 0) → E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 f) q X) n = 0 := by
    intro f hf
    have e : E.aux_sym_205 f = 0 := by
      funext τ k μ
      simp only [AuxNs3964.aux_sym_205, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hf τ j (Finset.mem_range.1 hj)]
      simp
    rw [e, E.ℛ.zero]
    exact E.S.aux_sym_195.aux_sym_4556 n
  set v : AuxNs4072 L := fun τ j k => if k < g τ j then 1 else 0 with aux_sym_6589
  have h_step_40064 : E.aux_sym_8338 v = E.aux_sym_205 g := h_step_52453 g
  have hu := hc E hE m r₀ q v g X n hm h_step_34073.2.2.1 h_step_34073.2.1 hr hg (by rw [h_step_40064]; exact h_step_34073.2.2.2.1)
    (fun τ j μ => by rw [h_step_40064]) h_step_41141 h_step_34073.2.2.2.2 h_step_51285 hX hvol hdist
  rw [h_step_40064] at hu
  refine le_trans (sub_le_sub_right ?_ _) hu
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (g := E.auxDef_12773) (t := E.auxDef_252)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_le_sum fun V _ => ?_
  set h_step_43406 : AuxNs2220 L := fun τ j => if E.auxDef_12773 (τ, j) = V then g τ j else 0 with hgV
  have hres : E.algHomDef_92 v V = fun τ j k => if k < h_step_43406 τ j then 1 else 0 := by
    funext τ j k
    simp only [AuxNs3964.algHomDef_92, aux_sym_6589, hgV]
    by_cases hV : E.auxDef_12773 (τ, j) = V
    · rw [if_pos hV, if_pos hV]
    · rw [if_neg hV, if_neg hV, if_neg (Nat.not_lt_zero k)]
  rw [hres, h_step_52453]
  by_cases hex : ∃ x ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter (fun x => E.auxDef_12773 x = V), g x.1 x.2 ≠ 0
  · obtain ⟨x₀, hx₀, h_step_31226⟩ := hex
    have h_step_19223 : E.auxDef_12773 x₀ = V := (Finset.mem_filter.1 hx₀).2
    have aux_sym_3753 : h_step_43406 = aux_sym_7240 x₀.1 x₀.2 (g x₀.1 x₀.2) := by
      funext τ j
      simp only [hgV, aux_sym_7240]
      by_cases h_step_51753 : (τ, j) = x₀
      · subst h_step_51753
        simp [h_step_19223]
      · have hn : ¬ (τ = x₀.1 ∧ j = x₀.2) := fun h => h_step_51753 (Prod.ext h.1 h.2)
        rw [if_neg hn]
        split_ifs with hV
        · by_contra aux_sym_8036
          exact h_step_51753 (huniq (τ, j) x₀ aux_sym_8036 h_step_31226 (hV.trans h_step_19223.symm))
        · rfl
    rw [Finset.sum_eq_single x₀, aux_sym_3753]
    · intro x hx aux_sym_8036
      have hgx : g x.1 x.2 = 0 := by
        by_contra h
        exact aux_sym_8036 (huniq x x₀ h h_step_31226 ((Finset.mem_filter.1 hx).2.trans h_step_19223.symm))
      rw [hgx]
      exact aux_sym_6647 _ fun τ j _ => by simp [aux_sym_7240]
    · intro h
      exact absurd hx₀ h
  · push_neg at hex
    rw [aux_sym_6647 h_step_43406 ?_]
    · refine Finset.sum_nonpos fun x hx => ?_
      rw [hex x hx]
      exact (aux_sym_6647 _ fun τ j _ => by simp [aux_sym_7240]).le
    · intro τ j hj
      simp only [hgV]
      split_ifs with hV
      · exact hex (τ, j) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, hV⟩)
      · rfl

end aux_sym_10207.AuxNs3964

end
