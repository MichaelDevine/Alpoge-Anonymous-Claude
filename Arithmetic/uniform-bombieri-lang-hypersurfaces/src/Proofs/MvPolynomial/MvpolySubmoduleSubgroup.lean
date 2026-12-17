import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Core

section AuxNs4726
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {x : X}

private lemma aux_sym_2191.aux_sym_8435.comp {f : X → ℂ} (h : U.aux_sym_8435 f) : (U.comp x).aux_sym_8435 f :=
  fun O σ hσ => h O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨connectedComponentIn_subset _ _ (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩

private lemma aux_sym_2191.AuxNs3221.comp {f : X → ℂ} (h : U.AuxNs3221 f) : (U.comp x).AuxNs3221 f := by
  obtain ⟨hf, a, C, hC⟩ := h
  exact ⟨aux_sym_2191.aux_sym_8435.comp hf, a, C, fun y hy => hC y (connectedComponentIn_subset _ _ hy)⟩

private lemma aux_sym_2191.AuxNs670.comp {B : X → ℝ} (h : U.AuxNs670 B) : (U.comp x).AuxNs670 B := by
  obtain ⟨r, W, hW, hB⟩ := h
  exact ⟨r, W, fun i => aux_sym_2191.AuxNs3221.comp (hW i), fun y hy => hB y (connectedComponentIn_subset _ _ hy)⟩

private lemma aux_sym_2191.AuxNs627.comp {φ : X → ℝ} (h : U.AuxNs627 φ) : (U.comp x).AuxNs627 φ :=
  Submodule.span_mono (fun _ hB => aux_sym_2191.AuxNs670.comp hB) h

private lemma aux_sym_2191.AuxNs179.comp {φ : X → ℝ} (h : U.AuxNs179 φ) : (U.comp x).AuxNs179 φ := by
  obtain ⟨B, B', hB, hB', hφ⟩ := h
  exact ⟨B, B', aux_sym_2191.AuxNs670.comp hB, aux_sym_2191.AuxNs670.comp hB', hφ⟩

private lemma of_nhds_lem_6 {Z : Type*} [TopologicalSpace Z] {Ω W : Set Z}
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hW : IsOpen W) (h_step_24408 : W ⊆ Ω) (x : Z) : IsOpen (connectedComponentIn W x) := by
  rw [isOpen_iff_mem_nhds]
  intro v aux_sym_6589
  have h_step_144 : v ∈ W := connectedComponentIn_subset W x aux_sym_6589
  obtain ⟨N, h_step_27826, hN, h_step_34140⟩ := hloc v (h_step_24408 h_step_144) W (hW.mem_nhds h_step_144)
  rw [connectedComponentIn_eq aux_sym_6589]
  exact Filter.mem_of_superset h_step_34140 (hN.subset_connectedComponentIn (mem_of_mem_nhds h_step_34140) h_step_27826)

private lemma of_nhds_lem_10 {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : Y → Z) (P : Set Y) (Ω : Set Z) (h_step_54887 : IsOpen Ω)
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hf : IsCoveringMapOn (P.domRestrict f) Ω) (h_step_49514 : ∀ y ∈ P, f y ∈ Ω) (z : Y) :
    IsCoveringMapOn ((connectedComponentIn P z).domRestrict f) Ω := by
  set C := connectedComponentIn P z with hC
  set g : C → Z := C.domRestrict f with hg
  have h_step_5293 : C ⊆ P := connectedComponentIn_subset _ _
  have aux_sym_8786 : Continuous g := continuous_iff_continuousAt.2 fun c =>
    (hf.continuousAt (h_step_49514 _ (h_step_5293 c.2))).comp (continuous_inclusion h_step_5293).continuousAt
  intro x hx
  obtain ⟨inst, U, hxU, hU, -, H, hH⟩ := hf x hx
  set V := connectedComponentIn (U ∩ Ω) x
  have hVo : IsOpen V := of_nhds_lem_6 hloc (hU.inter h_step_54887) inter_subset_right x
  have hxV : x ∈ V := mem_connectedComponentIn ⟨hxU, hx⟩
  have hVU : V ⊆ U ∩ Ω := connectedComponentIn_subset _ _
  have h_step_30129 : IsPreconnected V := isPreconnected_connectedComponentIn
  let s : (P.domRestrict f ⁻¹' {x}) → V → P := fun j v => (H.symm (⟨v.1, (hVU v.2).1⟩, j)).1
  have h_step_3426 : ∀ j v, f (s j v).1 = v.1 := fun j v => by
    have := hH (H.symm (⟨v.1, (hVU v.2).1⟩, j))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm
  have h_step_46930 : ∀ j v h, (H ⟨s j v, h⟩).2 = j := fun j v h => by
    change (H (H.symm (⟨v.1, (hVU v.2).1⟩, j))).2 = j
    rw [Homeomorph.apply_symm_apply]
  have h_step_24220 : ∀ j, Continuous fun v => (s j v).1 := fun j => continuous_subtype_val.comp
    (continuous_subtype_val.comp (H.symm.continuous.comp (Continuous.prodMk
      ((continuous_subtype_val).subtype_mk _) continuous_const)))
  have aux_sym_8886 : ∀ j (v w : V), (s j v).1 ∈ C → (s j w).1 ∈ C := by
    intro j v w aux_sym_6589
    have : PreconnectedSpace V := Subtype.preconnectedSpace h_step_30129
    have hR : IsPreconnected (range fun v => (s j v).1) := isPreconnected_range (h_step_24220 j)
    rw [hC, connectedComponentIn_eq aux_sym_6589]
    exact hR.subset_connectedComponentIn (mem_range_self v) (range_subset_iff.2 fun v => (s j v).2)
      (mem_range_self w)
  have aux_sym_1899 : ∀ (y : P) (hy : f y ∈ V), s (H ⟨y, (hVU hy).1⟩).2 ⟨f y, hy⟩ = y := by
    intro y hy
    have h1 : H ⟨y, (hVU hy).1⟩ = (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2) :=
      Prod.ext (Subtype.ext (hH _)) rfl
    change (H.symm (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2)).1 = y
    rw [← h1, Homeomorph.symm_apply_apply]
  let J : Set (P.domRestrict f ⁻¹' {x}) := {j | (s j ⟨x, hxV⟩).1 ∈ C}
  have aux_sym_5952 : ∀ (c : C) (hc : f c.1 ∈ V), (H ⟨⟨c.1, h_step_5293 c.2⟩, (hVU hc).1⟩).2 ∈ J := fun c hc =>
    aux_sym_8886 _ ⟨f c.1, hc⟩ ⟨x, hxV⟩
      ((congrArg (· ∈ C) (congrArg Subtype.val (aux_sym_1899 ⟨c.1, h_step_5293 c.2⟩ hc))).mpr c.2)
  have : DiscreteTopology J := by have := inst; infer_instance
  let H' : g ⁻¹' V ≃ₜ V × J :=
    { toFun := fun c => (⟨g c.1, c.2⟩, ⟨(H ⟨⟨c.1.1, h_step_5293 c.1.2⟩, (hVU c.2).1⟩).2, aux_sym_5952 c.1 c.2⟩)
      invFun := fun p => ⟨⟨(s p.2.1 p.1).1, aux_sym_8886 _ ⟨x, hxV⟩ p.1 p.2.2⟩,
        show f (s _ _).1 ∈ V by rw [h_step_3426]; exact p.1.2⟩
      left_inv := fun c => by
        apply Subtype.ext
        apply Subtype.ext
        have h := congrArg Subtype.val (aux_sym_1899 ⟨c.1.1, h_step_5293 c.1.2⟩ c.2)
        exact h
      right_inv := fun p => Prod.ext (Subtype.ext (h_step_3426 _ _)) (Subtype.ext (h_step_46930 _ _ _))
      continuous_toFun := by
        refine Continuous.prodMk ((aux_sym_8786.comp continuous_subtype_val).subtype_mk _) ?_
        exact (continuous_snd.comp (H.continuous.comp
          (((continuous_inclusion h_step_5293).comp continuous_subtype_val).subtype_mk _))).subtype_mk _
      continuous_invFun := by
        refine ((continuous_subtype_val.comp (continuous_subtype_val.comp (H.symm.continuous.comp
          (Continuous.prodMk ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
            (continuous_subtype_val.comp continuous_snd))))).subtype_mk _).subtype_mk _ }
  exact (show IsEvenlyCovered g x J from
    ⟨inferInstance, V, hxV, hVo, hVo.preimage aux_sym_8786, H', fun _ => rfl⟩).to_isEvenlyCovered_preimage

private lemma aux_lem_3957 (hU : U.mvpolyEvalDef_9) (x : X) :
    IsCoveringMapOn ((U.comp x).Ω.domRestrict (U.comp x).p) {ξ | MvPolynomial.eval ξ (U.comp x).Δ ≠ 0} := by
  have hopen : IsOpen {ξ : AuxNs5459.AuxStruct22 n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  refine of_nhds_lem_10 U.p U.Ω _ hopen (fun ξ _ N hN => ?_) hU.2.2.1 hU.2.1 x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  exact ⟨Metric.ball ξ ε, hball, (convex_ball ξ ε).isPreconnected, Metric.ball_mem_nhds ξ hε⟩

private lemma aux_lem_24190 (hU : U.mvpolyEvalDef_9) (hx : x ∈ U.Ω) : (U.comp x).auxDef_10289 := by
  have hsub : (U.comp x).Ω ⊆ U.Ω := connectedComponentIn_subset _ _
  refine ⟨⟨hU.1, fun y hy => hU.2.1 y (hsub hy), aux_lem_3957 hU x, fun ξ => ?_⟩,
    isConnected_connectedComponentIn_iff.2 hx⟩
  exact (hU.2.2.2 ξ).subset (inter_subset_inter_left _ hsub)

end AuxNs4726

private lemma aux_lem_23556 {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {φ : X → ℝ}
    (h : U.AuxNs179 φ) : U.AuxNs627 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma aux_le_lem_4046 (n μ : ℕ) (hμ : 0 < μ) :
    1 ≤ ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ∧
      ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ≤ (1 + n / μ) ^ (n + 1) := by
  have hd : ((n + 1).factorial : ℝ) * ((μ + n).choose (n + 1) : ℝ) = ((μ + n).descFactorial (n + 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have aux_sym_8976 : (μ : ℝ) ^ (n + 1) ≤ ((μ + n).descFactorial (n + 1) : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (μ + n) (n + 1)
    rw [show μ + n + 1 - (n + 1) = μ by omega] at h
    exact_mod_cast h
  have h_step_30432 : ((μ + n).descFactorial (n + 1) : ℝ) ≤ ((μ : ℝ) + n) ^ (n + 1) := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hpos : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
  rw [← mul_div_assoc, hd]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos, ← mul_pow]
    convert h_step_30432 using 2
    field_simp

private lemma tendsto_nhds_lem_66 (n : ℕ) :
    Tendsto (fun μ : ℕ => ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1))) atTop
      (𝓝 1) := by
  have aux_sym_10764 : Tendsto (fun μ : ℕ => (1 + (n : ℝ) / μ) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).pow (n + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds aux_sym_10764 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (aux_le_lem_4046 n μ hμ).1
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (aux_le_lem_4046 n μ hμ).2

theorem aux_lem_10715 : auxDef_12851 := by
  intro aux_sym_8186 aux_sym_5141 levels aux_sym_978 star components n X _ A U ψ L h_step_18435 hbound h_step_2165 hψ hL η hη
  obtain ⟨c, hc⟩ := aux_sym_978 n X A U h_step_18435 h_step_2165
  set φ₀ : X → ℝ := L - (1 / 2 : ℝ) • ψ with hφ₀
  have h_step_44441 : U.AuxNs627 L := aux_lem_23556 hL
  obtain ⟨-, -, -, -, -, -, h_step_13895, -⟩ := aux_sym_8186.aux_sym_11016 (n + 1) X U h_step_18435.1
  have hαt : U.AuxNs627 U.α := Submodule.subset_span h_step_13895
  have h_step_6194 : U.AuxNs627 φ₀ := Submodule.sub_mem _ h_step_44441 (Submodule.smul_mem _ _ hψ)
  have htend : Tendsto (fun t : ℕ => ((c : ℝ) + 1) / t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _,
      (eventually_gt_atTop 0).mono fun t ht => Set.mem_Ioi.2 (div_pos (by positivity) (Nat.cast_pos.2 ht))⟩
  have h_step_8477 : ∀ᶠ t : ℕ in atTop, 0 < t ∧ U.aux_sym_10069 (φ₀ + (((c : ℝ) + 1) / t) • U.α) < U.aux_sym_10069 φ₀ + η / 3 :=
    (eventually_gt_atTop 0).and
      (((aux_sym_5141.aux_sym_1624 n X U φ₀ h_step_18435 h_step_6194).2.2.1.comp htend).eventually (gt_mem_nhds (by linarith)))
  obtain ⟨t, ht, htV⟩ := h_step_8477.exists
  set φ : X → ℝ := φ₀ + (((c : ℝ) + 1) / t) • U.α with hφ
  have hφt : U.AuxNs627 φ := Submodule.add_mem _ h_step_6194 (Submodule.smul_mem _ _ hαt)
  have h_step_25382 : ∀ᶠ μ : ℕ in atTop, 0 < μ ∧ ((n + 1).factorial : ℝ) *
      (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) * U.aux_sym_10069 φ < U.aux_sym_10069 φ + η / 3 := by
    refine (eventually_gt_atTop 0).and ?_
    have h := (tendsto_nhds_lem_66 n).mul_const (U.aux_sym_10069 φ)
    rw [one_mul] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨μ, hμ, h_step_48129⟩ := h_step_25382.exists
  set K : ℝ := ((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1) with hK
  obtain ⟨i, z, hz, h_step_34666⟩ := hc (t * μ)
  set V := (U.pull (A.proj i)).comp z with hV
  obtain ⟨-, h_step_15268, -⟩ := levels X A i
  have hcov := aux_sym_8186.cover (n + 1) X (A.AuxNs345 i) U (A.proj i) _ h_step_18435.1 (h_step_15268 (n + 1) U)
  have h_step_32125 : V.auxDef_10289 := aux_lem_24190 hcov.1 hz
  have h_step_7643 : MapsTo (A.proj i) V.Ω U.Ω := fun w hw => connectedComponentIn_subset (A.proj i ⁻¹' U.Ω) z hw
  have h_step_29195 : V.AuxNs627 (ψ ∘ A.proj i) := aux_sym_2191.AuxNs627.comp (hcov.2.2.2.2.2.1 ψ hψ)
  have h_step_22745 : V.AuxNs179 (L ∘ A.proj i) := by
    obtain ⟨B, B', hB, hB', h_step_27821⟩ := hL
    exact aux_sym_2191.AuxNs179.comp ⟨B ∘ A.proj i, B' ∘ A.proj i, hcov.2.2.2.2.1 B hB, hcov.2.2.2.2.1 B' hB',
      by rw [h_step_27821]; rfl⟩
  obtain ⟨r, hr, h_step_27535⟩ := components n i X A U z h_step_18435 hz
  set η' : ℝ := η / (3 * (n + 1).factorial) with h_step_30430
  have aux_sym_600 : 0 < η' := by positivity
  have h_step_14244 := star n c μ t i X A U ψ V (L ∘ A.proj i) hbound h_step_32125 h_step_7643 rfl h_step_29195 h_step_22745 hμ ht h_step_34666 η' aux_sym_600
  have hw : L ∘ A.proj i - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (((c : ℝ) + 1) / t) • V.α = φ ∘ A.proj i := rfl
  have h_step_13334 := aux_sym_5141.aux_sym_9720 n X (A.AuxNs345 i) U (A.proj i) _ φ h_step_18435 (h_step_15268 (n + 1) U) hφt
  have h_step_27034 := (h_step_27535 φ hφt).1
  filter_upwards [h_step_14244, eventually_ge_atTop i] with j hj hij
  obtain ⟨-, -, -, -, -, h_step_37405⟩ := levels X A j
  have h_step_9096 : (L ∘ A.proj i) ∘ A.aux_sym_302 hij = L ∘ A.proj j := by
    rw [Function.comp_assoc, (h_step_37405 i hij).1]
  have h_step_3226 := hj hij
  rw [h_step_9096, hw] at h_step_3226
  have hdim := (h_step_27535 L h_step_44441).2 j hij
  have hidx : (A.N j).relIndex (A.N i) * (A.N i).index = (A.N j).index :=
    Subgroup.relIndex_mul_index (A.anti hij)
  have hF : (0 : ℝ) < (n + 1).factorial := by positivity
  have h_step_14223 : ((n + 1).factorial : ℝ) * η' = η / 3 := by
    rw [h_step_30430]
    field_simp
  have hK0 : 0 ≤ ((n + 1).factorial : ℝ) * K := by positivity
  have hD : (dim ((U.pull (A.proj j)).aux_decl_379 (L ∘ A.proj j)) : ℝ) ≤
      r * dim ((V.pull (A.aux_sym_302 hij)).aux_decl_379 (L ∘ A.proj j)) := by exact_mod_cast hdim
  have h_step_3302 : (r : ℝ) ≤ (A.N i).index := by exact_mod_cast hr
  calc ((n + 1).factorial * dim ((U.pull (A.proj j)).aux_decl_379 (L ∘ A.proj j)) : ℝ)
      ≤ (n + 1).factorial * (r * dim ((V.pull (A.aux_sym_302 hij)).aux_decl_379 (L ∘ A.proj j))) :=
        mul_le_mul_of_nonneg_left hD hF.le
    _ ≤ (n + 1).factorial * (r * ((A.N j).relIndex (A.N i) * (K * V.aux_sym_10069 (φ ∘ A.proj i) + η'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_3226 (Nat.cast_nonneg r)) hF.le
    _ = (A.N j).relIndex (A.N i) * (((n + 1).factorial * K) * (r * V.aux_sym_10069 (φ ∘ A.proj i)) +
        r * ((n + 1).factorial * η')) := by ring
    _ ≤ (A.N j).relIndex (A.N i) * (((n + 1).factorial * K) * ((A.N i).index * U.aux_sym_10069 φ) +
        (A.N i).index * (η / 3)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_left (h_step_27034.trans h_step_13334) hK0
        · rw [h_step_14223]
          exact mul_le_mul_of_nonneg_right h_step_3302 (by positivity)
    _ = ((A.N j).relIndex (A.N i) * (A.N i).index : ℕ) * ((n + 1).factorial * K * U.aux_sym_10069 φ + η / 3) := by
        push_cast
        ring
    _ ≤ (A.N j).index * (U.aux_sym_10069 (L - (1 / 2 : ℝ) • ψ) + η) := by
        rw [hidx]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end aux_sym_5167.aux_sym_7962.Core
