module

public import Proofs.Measure.MeasureIntegralInnerProd
public import Proofs.Topology.TendstoEventuallyNhdsLe4

@[expose] public section

open Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4811
open ProbabilityTheory MeasureTheory

section lattice
variable {L : Type*} [Lattice L] [IsModularLattice L] {U V K T : L}

theorem aux_le_lem_2668 : (U ⊔ K ⊓ T) ⊓ T ≤ U ⊓ T ⊔ K := by
  rw [sup_comm U, sup_inf_assoc_of_le U inf_le_right, sup_comm]
  exact sup_le_sup_left inf_le_left _

theorem aux_le_lem_10275 (h : K ⊓ (U ⊔ V) ≤ T) : (U ⊔ K) ⊓ (V ⊓ T ⊔ K) ≤ U ⊓ T ⊔ K := by
  rw [inf_comm, sup_comm (V ⊓ T), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_sup_right (le_trans (le_inf ?_ (inf_le_left.trans inf_le_right)) aux_le_lem_2668)
  calc V ⊓ T ⊓ (U ⊔ K) ≤ (U ⊔ K) ⊓ (U ⊔ V) := le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans le_sup_right))
    _ = U ⊔ K ⊓ (U ⊔ V) := sup_inf_assoc_of_le K le_sup_left
    _ ≤ U ⊔ K ⊓ T := sup_le_sup_left (le_inf inf_le_left h) U
end lattice

section len
variable (M : AuxStruct318.{0} ℚ) {X Y K T : M.toAuxStruct26.Sub Unit}

theorem ennreal_le_lem_14 (hK : K ≤ X) (hX : X ≤ Y) {s t : ℝ} (hY : M.rel Y K ≤ ENNReal.ofReal s) (ht : 0 ≤ t)
    (hX' : M.rel X K = ENNReal.ofReal t) : M.rel Y X ≤ ENNReal.ofReal (s - t) := by
  rw [M.rel_add hK hX, hX'] at hY
  rw [ENNReal.ofReal_sub _ ht]
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hY

theorem aux_eq_lem_15984 (h : K ⊓ X ≤ T) : M.rel X K = M.rel X T + M.rel (X ⊓ T) K := by
  have trace : M.rel (X ⊓ T) (X ⊓ K) = M.rel (X ⊓ T) K :=
    M.aux_eq_lem_146 (by rw [← inf_assoc, inf_eq_left.2 inf_le_left])
  rw [← M.fld_2898 X K, M.rel_add (B := X ⊓ T) (le_inf inf_le_left ((inf_comm X K).le.trans h)) inf_le_left, M.fld_2898,
    trace]
end len

theorem aux_le_lem_7805 {C R : Type} (r : aux_sym_9784 C R) (τ : Tag R) (u : Tag C) : 0 ≤ r.aux_sym_62 τ u := NNReal.coe_nonneg _

theorem exp_eq_lem_59 {C R : Type} {r : aux_sym_9784 C R} (hs : r.AuxNs4561) (τ : R) (u : C) (c d : ℝ) :
    r.aux_sym_62 ⟨τ, d⟩ ⟨u, c⟩ = Real.exp (c - d) * r.aux_sym_62 ⟨τ, 0⟩ ⟨u, 0⟩ := by
  have hc := hs.col (fun _ : Unit => (⟨τ, d⟩ : Tag R)) (fun _ : Unit => (⟨u, 0⟩ : Tag C)) 1 c
  have hr := hs.row (fun _ : Unit => (⟨τ, 0⟩ : Tag R)) (fun _ : Unit => (⟨u, 0⟩ : Tag C)) 1 d
  simp only [Function.comp_def, Tag.up, zero_add] at hc hr
  rw [AuxNs1445.aux_sym_62, hc, hr, sub_eq_add_neg, Real.exp_add, mul_assoc]
  rfl

theorem filter_of_exp_lem {C R : Type} {r : aux_sym_9784 C R} (ρ : AuxNs2179 r) {u : ℝ → Tag C} {τ : ℝ → Tag R} {c δ : ℝ}
    (hδ : 0 < δ) (h : ∀ y ≥ (0 : ℝ), r.aux_sym_62 (τ y) (u y) ≤ Real.exp (c - y * δ)) :
    ρ.M.aux_sym_7087 atTop (fun y => ρ.U (u y)) fun y => ρ.K (τ y) := by
  have lim : Tendsto (fun y : ℝ => c - y * δ) atTop atBot :=
    tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hδ))
  refine .of_tendsto_eventually_lem_3 (by simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp lim))
    ((eventually_ge_atTop 0).mono fun y hy => ?_)
  rw [ρ.aux_lem_32056]
  exact ENNReal.ofReal_le_ofReal (h y hy)

theorem aux_le_lem_8458 (σ b : ℝ) : 0 ≤ auxDef_1027 σ b := measureReal_nonneg

theorem tendsto_nhds_lem_131 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (auxDef_1027 σ) (𝓝[>] b) (𝓝 (auxDef_1027 σ b)) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have tail : ∀ b, auxDef_1027 σ b = 1 - cdf (gaussianReal 0 1) (b / σ) := fun b => by
    have e : {z | b ≤ σ * z} = (Iio (b / σ))ᶜ := by
      ext z
      simp [div_le_iff₀' hσ]
    rw [auxDef_1027, e, probReal_compl_eq_one_sub measurableSet_Iio, cdf_eq_real, measureReal_congr Iio_ae_eq_Iic]
  have right : ContinuousWithinAt (fun x => cdf (gaussianReal 0 1) (x / σ)) (Ioi b) b :=
    ((cdf (gaussianReal 0 1)).right_continuous (b / σ)).comp (f := fun x => x / σ) (by fun_prop)
      fun x hx => div_le_div_of_nonneg_right (le_of_lt hx) hσ.le
  simp only [funext tail]
  exact right.tendsto.const_sub 1

end aux_sym_4249.AuxNs65.AuxNs4811
