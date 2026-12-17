import Proofs.MvPolynomial.MvpolyAlgHomComplex8
import Proofs.Measure.MeasurableMeasureIntegralEq

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter Topology aux_sym_5167.AuxNs5459
open scoped ContDiff

namespace aux_sym_7646

namespace AuxNs5853
variable {n : ℕ}

theorem aux_le_lem_4805 (v : AuxStruct22 n) : 0 ≤ aux_sym_1914 v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem aux_sym_5807 (L : matrixComplexAnalyticDef_2) {l : ℝ} (hl : 1 ≤ l) (y : AuxStruct22 n) (q v : AuxStruct22 (n + 1)) : aux_sym_1914 (T n v) ≤
    (1 + aux_sym_1914 (T n q - y)) ^ 2 * aux_sym_3547 (fun q : AuxStruct22 (n + 1) => l * Real.log (1 + aux_sym_1914 (T n q - y))) q v := by
  have c2 : ∀ z, ContDiffAt ℝ 2 (aux_sym_1914 : AuxStruct22 n → ℝ) z := fun z => (complex_norm_lem_7.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  obtain ⟨d0, d1, d2⟩ := aux_lem_12151 l (aux_le_lem_4805 (T n q - y))
  have e := L.2.1 _ _ ((fun x => l * Real.log (1 + x)) ∘ (aux_sym_1914 : AuxStruct22 n → ℝ)) (fun q => T n q - y) q v (d0.comp _ (c2 _))
    (((T n).analyticAt q).fun_sub analyticAt_const)
  have f : fderiv ℂ (fun q => T n q - y) q = T n := ((T n).hasFDerivAt.sub_const y).fderiv
  have e' := L.2.2.1 _ (fun x => l * Real.log (1 + x)) aux_sym_1914 (T n q - y) (T n v) (c2 _) d0
  rw [d1, d2, (L.2.2.2 n _ _).1, (L.2.2.2 n _ _).2] at e'
  rw [f] at e
  exact (aux_sym_373 hl (aux_le_lem_4805 _) (aux_le_lem_4805 _) (aux_sym_6151 _ _)).trans_eq (congrArg ((1 + aux_sym_1914 (T n q - y)) ^ 2 * ·) (e.trans e').symm)

theorem aux_sym_8948 (P : auxDef_10703) {Ω : Set (AuxStruct22 (n + 1))} (o : IsOpen Ω) {W : AuxStruct22 (n + 1) → ℝ}
    (h : ∀ q ∈ Ω, ∃ U w, IsOpen U ∧ T n q ∈ U ∧ AuxNs4801 U w ∧ auxDef_12526 U w ∧ W =ᶠ[𝓝 q] w ∘ T n) : complexDistDef_23 Ω W := by
  have c := (T n).continuous
  have lift : ∀ U w, AuxNs4801 U w → AuxNs4801 (T n ⁻¹' U) (w ∘ T n) := fun U w k =>
    ⟨of_continuous_lem k.1 c, fun q m => (k.2 _ m).imp fun b e => c.continuousAt.eventually e⟩
  have wt : AuxNs4801 Ω W := by
    refine ⟨of_nhds_lem_7 fun q m => ?_, fun q m => ?_⟩ <;> obtain ⟨U, w, aux_sym_1670, mU, k, -, e⟩ := h q m
    · exact ⟨_, (aux_sym_1670.preimage c).mem_nhds mU, _, (lift U w k).1, e⟩
    · exact ((lift U w k).2 q mU).imp fun b p => (p.and e).mono fun _ u => u.1.trans_eq u.2.symm
  refine (P _ Ω W o wt).1 fun q m ψ s aux_sym_4537 v => ?_
  obtain ⟨U, w, aux_sym_1670, mU, k, aux_sym_7758, e⟩ := h q m
  have p' : complexDistDef_23 (T n ⁻¹' U) (w ∘ T n) := ⟨lift U w k, fun y v H => by
    have := ((P _ U w aux_sym_1670 k).1 aux_sym_7758).2 (T n y) (T n v) fun ζ m => by simpa only [mem_preimage, map_add, map_smul] using H ζ m
    simpa only [Function.comp_apply, map_add, map_smul] using this⟩
  exact (P _ _ _ (aux_sym_1670.preimage c) (lift U w k)).2 p' q mU ψ s (aux_sym_4537.congr (e.mono fun x u => congrArg (· - ψ x) u)) v

theorem aux_sym_181 (L : AuxNs2591) {f : ℂ → ℂ} {c : ℂ} {γ e : ℝ} (h_step_18614 : 0 < γ) (e0 : 0 ≤ e) (d : DifferentiableOn ℂ f (ball c √γ)) :
    ENNReal.ofReal (γ * ‖f c‖ ^ 2 * e) ≤ ∫⁻ s in ball c √γ, ENNReal.ofReal (‖f s‖ ^ 2 * e) :=
  aux_sym_8326 (u := fun s => ‖f s‖ ^ 2) h_step_18614 e0 (((L 1 (ball (fun _ => c) √γ) isOpen_ball).1 (fun z => f (z 0))
    (d.comp (differentiable_apply 0).differentiableOn fun _ m => (pre c (Real.sqrt_pos.2 h_step_18614)).ge m)).2 _ _ (Real.sqrt_pos.2 h_step_18614) subset_rfl)

theorem aux_sym_94 (L : matrixComplexAnalyticDef_2) {Ω : Set (AuxStruct22 (n + 1))} {G : AuxStruct22 (n + 1) → ℂ} {F : AuxStruct22 (n + 1) → ℝ} {g : AuxStruct22 n → ℂ} {y : AuxStruct22 n}
    {r l : ℝ} (hl : 1 ≤ l) (hg : ContDiff ℝ ∞ g) (h : ∀ q ∈ Ω, (T n q ∈ ball y r ∧ G =ᶠ[𝓝 q] g ∘ T n ∧
      F =ᶠ[𝓝 q] fun q => (1 + n * r ^ 2) ^ 2 * aux_sym_1914 fun j => aux_sym_1609 g (T n q) (aux_decl_1015 j)) ∨
        (G =ᶠ[𝓝 q] fun _ => 0) ∧ F =ᶠ[𝓝 q] fun _ => 0) :
    AuxNs4074 Ω G F fun q => l * Real.log (1 + aux_sym_1914 (T n q - y)) := by
  refine ⟨fun q m => ?_, (norm_log_of_complex_lem_6 l y).contDiffOn, fun q m => ?_, fun q m => ?_⟩
  · rcases h q m with ⟨-, e, -⟩ | ⟨e, -⟩
    · exact ((hg.comp aux_lem_32908).contDiffAt.congr_of_eventuallyEq e).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq e).contDiffWithinAt
  · rcases h q m with ⟨-, -, e⟩ | ⟨-, e⟩
    · have c : Continuous fun ξ => aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j) := aux_sym_10316 hg aux_decl_1015
      exact ((continuous_const.mul (c.comp (T n).continuous)).continuousAt.congr e.symm).continuousWithinAt
    · exact (continuousAt_const.congr e.symm).continuousWithinAt
  have aux_sym_7933 := fun v => (mul_nonneg_iff_of_pos_left (pow_pos (add_pos_of_pos_of_nonneg one_pos (aux_le_lem_4805 _)) 2)).1
    ((aux_le_lem_4805 _).trans (aux_sym_5807 L hl y q v))
  rcases h q m with ⟨b, e, f⟩ | ⟨e, f⟩ <;> rw [f.self_of_nhds]
  · refine ⟨mul_nonneg (sq_nonneg _) (aux_le_lem_4805 _), fun v => ⟨aux_sym_7933 v, ?_⟩⟩
    have d : aux_sym_1609 G q v = aux_sym_1609 g (T n q) (T n v) := by rw [aux_sym_1609, aux_sym_1609, e.fderiv_eq, aux_decl_204 hg, aux_decl_204 hg, map_smul]
    have a : ‖aux_sym_1609 g (T n q) (T n v)‖ ^ 2 ≤ (aux_sym_1914 fun j => aux_sym_1609 g (T n q) (aux_decl_1015 j)) * aux_sym_1914 (T n v) := aux_sym_19 _ _
    rw [d]
    refine a.trans ((mul_le_mul_of_nonneg_left ((aux_sym_5807 L hl y q v).trans (mul_le_mul_of_nonneg_right (aux_sym_2926 b) (aux_sym_7933 v))) (aux_le_lem_4805 _)).trans_eq ?_)
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  · refine ⟨le_rfl, fun v => ⟨aux_sym_7933 v, ?_⟩⟩
    rw [aux_sym_1609, e.fderiv_eq]
    simp

end AuxNs5853
open AuxNs5853

theorem aux_lem_23462 : aux_decl_844 → complexDistNormDef_3 := by
  classical
  intro z n Z
  obtain ⟨Ω, root, a, aux_sym_6886, aux_sym_8177, h1, h2⟩ := z.aux_sym_456 n Z
  have o := aux_sym_6886.1
  have aux_sym_10075 := (T n).continuous
  replace h1 : ∀ q ∈ Ω, (T n q, root q) ∈ Z.aux_sym_8060 ∧ ‖q 0 - root q‖ ≤ 1 := h1
  have cr : ∀ q ∈ Ω, ContinuousAt root q := fun q m => aux_sym_8177.continuousOn.continuousAt (o.mem_nhds m)
  have aux_sym_1626 : ∀ U t, Z.auxDef_2664 U t → ∀ q ∈ Ω, T n q ∈ U → root q = t (T n q) → ∀ᶠ q' in 𝓝 q, root q' = t (T n q') :=
    fun U t s q m u e => by
      have k := (z.aux_sym_4316 n 0 0 Z Fin.elim0).2.1 _ (h1 q m).1 U t s u e.symm
      have : Tendsto (fun q' => (T n q', root q')) (𝓝 q) (𝓝[Z.aux_sym_8060] (T n q, root q)) := tendsto_nhdsWithin_iff.2
        ⟨aux_sym_10075.continuousAt.prodMk (cr q m), eventually_of_mem (o.mem_nhds m) fun q' m' => (h1 q' m').1⟩
      exact (this.eventually k).mono fun _ => Eq.symm
  have gp : ∀ p ∈ Z.aux_sym_8060, 0 < Z.aux_sym_10411 a p.1 := fun p m =>
    pow_pos (div_pos (norm_pos_iff.2 m.2) (pow_pos (add_pos_of_pos_of_nonneg two_pos (aux_le_lem_4805 _)) _)) _
  refine ⟨a, fun U t y r sh hU => ⟨2 * (NNReal.pi * Real.toNNReal ((1 + n * r ^ 2) ^ 2)), fun w l g hw hl hg => ?_⟩⟩
  have aux_sym_9569 : complexDistDef_23 Ω fun q => w (T n q, root q) := aux_sym_8948 z.aux_sym_10536 o fun q m => by
    have d : Differentiable ℂ fun ξ : AuxStruct22 n => (Fin.cons (q 0) ξ : AuxStruct22 (n + 1)) :=
      Differentiable.finCons (F' := fun _ => ℂ) (differentiable_const _) differentiable_id
    have e : (Fin.cons (q 0) (T n q) : AuxStruct22 (n + 1)) = q := Fin.cons_self_tail q
    have s : Z.auxDef_2664 ((fun ξ : AuxStruct22 n => (Fin.cons (q 0) ξ : AuxStruct22 (n + 1))) ⁻¹' Ω) fun ξ => root (Fin.cons (q 0) ξ) :=
      ⟨o.preimage d.continuous, aux_sym_8177.comp d.differentiableOn (mapsTo_preimage _ _), fun ξ u => by
        have := (h1 _ u).1
        rwa [eq_of_complex_lem_1053] at this⟩
    have u : T n q ∈ (fun ξ : AuxStruct22 n => (Fin.cons (q 0) ξ : AuxStruct22 (n + 1))) ⁻¹' Ω := mem_preimage.2 (mem_of_eq_of_mem e m)
    exact ⟨_, _, s.1, u, (hw _ _ s).1, (hw _ _ s).2,
      (aux_sym_1626 _ _ s q m u (congrArg root e.symm)).mono fun q' p => congrArg (fun x => w (T n q', x)) p⟩
  obtain ⟨G, aux_sym_10825, aux_sym_4746⟩ : ∃ G : AuxStruct22 (n + 1) → ℂ, (∀ q, root q = t (T n q) → G q = g (T n q)) ∧ ∀ q, root q ≠ t (T n q) → G q = 0 :=
    ⟨fun q => if root q = t (T n q) then g (T n q) else 0, fun _ e => if_pos e, fun _ e => if_neg e⟩
  obtain ⟨F, aux_sym_5369, aux_sym_849⟩ : ∃ F : AuxStruct22 (n + 1) → ℝ, (∀ q, root q = t (T n q) →
      F q = (1 + n * r ^ 2) ^ 2 * aux_sym_1914 fun j => aux_sym_1609 g (T n q) (aux_decl_1015 j)) ∧ ∀ q, root q ≠ t (T n q) → F q = 0 :=
    ⟨fun q => if root q = t (T n q) then (1 + n * r ^ 2) ^ 2 * aux_sym_1914 fun j => aux_sym_1609 g (T n q) (aux_decl_1015 j) else 0,
      fun _ e => if_pos e, fun _ e => if_neg e⟩
  have off : ∀ q, T n q ∉ tsupport g → G q = 0 ∧ F q = 0 := fun q s => by
    by_cases e : root q = t (T n q)
    · have : (aux_sym_1914 fun j => aux_sym_1609 g (T n q) (aux_decl_1015 j)) = 0 := aux_sym_6809 aux_decl_1015 s
      rw [aux_sym_10825 q e, aux_sym_5369 q e, this, mul_zero]
      exact ⟨image_eq_zero_of_notMem_tsupport s, rfl⟩
    · exact ⟨aux_sym_4746 q e, aux_sym_849 q e⟩
  have aux_sym_3558 := aux_sym_94 z.aux_sym_5244 (Ω := Ω) (G := G) (F := F) (y := y) (r := r) hl hg.1 fun q m => by
    by_cases s : T n q ∈ tsupport g
    · have b := hg.2.2 s
      have u := hU (ball_subset_closedBall b)
      by_cases e : root q = t (T n q)
      · exact Or.inl ⟨b, (aux_sym_1626 U t sh q m u e).mono aux_sym_10825, (aux_sym_1626 U t sh q m u e).mono aux_sym_5369⟩
      · have c0 : ContinuousAt (fun q => t (T n q)) q :=
          (sh.2.1.continuousOn.continuousAt (sh.1.mem_nhds u)).tendsto.comp aux_sym_10075.continuousAt.tendsto
        have c : ContinuousAt (fun q => root q - t (T n q)) q := (cr q m).sub c0
        have k : ∀ᶠ q' in 𝓝 q, root q' ≠ t (T n q') := (c.eventually_ne (sub_ne_zero.2 e)).mono fun _ p => sub_ne_zero.1 p
        exact Or.inr ⟨k.mono aux_sym_4746, k.mono aux_sym_849⟩
    · have k : ∀ᶠ q' in 𝓝 q, T n q' ∉ tsupport g := aux_sym_10075.continuousAt.eventually ((isClosed_tsupport g).isOpen_compl.mem_nhds s)
      exact Or.inr ⟨k.mono fun q' p => (off q' p).1, k.mono fun q' p => (off q' p).2⟩
  obtain ⟨H, h_step_44952, aux_sym_6827⟩ := z.aux_sym_2904 _ Ω G F _ _ aux_sym_6886 aux_sym_9569 aux_sym_3558
  refine ⟨fun p => H (Fin.cons p.2 p.1), fun U' t' s' => ?_, fun U' t' s' => ?_⟩
  · exact h_step_44952.comp (DifferentiableOn.finCons (F' := fun _ => ℂ) s'.2.1 differentiableOn_id) fun ξ m =>
      (h2 _ (s'.2.2 ξ m) (t' ξ) (by simpa using gp _ (s'.2.2 ξ m))).1
  refine le_trans ?_ (aux_sym_6827.trans ?_)
  · refine low o (aux_sym_8596 o ((aux_sym_3558.1.continuousOn.sub h_step_44952.continuousOn).norm.pow 2) aux_sym_9569.1.1 aux_sym_3558.2.1.continuousOn) s'.1 fun ξ m => ?_
    have b : ∀ s ∈ ball (t' ξ) √(Z.aux_sym_10411 a ξ), (Fin.cons s ξ : AuxStruct22 (n + 1)) ∈ Ω ∧ root (Fin.cons s ξ) = t' ξ := fun s u =>
      h2 (ξ, t' ξ) (s'.2.2 ξ m) s ((Real.lt_sqrt (norm_nonneg _)).1 (mem_ball_iff_norm.1 u))
    have d : DifferentiableOn ℂ (fun s => H (Fin.cons s ξ)) (ball (t' ξ) √(Z.aux_sym_10411 a ξ)) :=
      h_step_44952.comp (DifferentiableOn.finCons (F' := fun _ => ℂ) differentiableOn_id (differentiableOn_const ξ)) fun s u => (b s u).1
    have key : ∀ c : ℂ, (t' ξ = t ξ → c = g ξ) → (t' ξ ≠ t ξ → c = 0) → ∃ (c' : ℂ) (ρ : ℝ) (u : ℂ → ENNReal),
        (∀ s ∈ ball c' ρ, (Fin.cons s ξ : AuxStruct22 (n + 1)) ∈ Ω ∧ u s = ENNReal.ofReal (‖G (Fin.cons s ξ) - H (Fin.cons s ξ)‖ ^ 2 *
          Real.exp (-(w (T n (Fin.cons s ξ), root (Fin.cons s ξ)) + l * Real.log (1 + aux_sym_1914 (T n (Fin.cons s ξ) - y)))))) ∧
        ENNReal.ofReal (Z.aux_sym_10411 a ξ * ‖c - H (Fin.cons (t' ξ) ξ)‖ ^ 2 * Real.exp (-(w (ξ, t' ξ) + l * Real.log (1 + aux_sym_1914 (ξ - y))))) ≤
          ∫⁻ s in ball c' ρ, u s := fun c c1 c0 => by
      have k := aux_sym_181 z.aux_sym_1723 (f := fun s => c - H (Fin.cons s ξ)) (c := t' ξ) (γ := Z.aux_sym_10411 a ξ) (gp (ξ, t' ξ) (s'.2.2 ξ m))
        (Real.exp_nonneg (-(w (ξ, t' ξ) + l * Real.log (1 + aux_sym_1914 (ξ - y))))) (d.const_sub c)
      refine ⟨_, _, _, fun s u => ⟨(b s u).1, ?_⟩, k⟩
      have g1 := aux_sym_10825 (Fin.cons s ξ)
      have aux_sym_6713 := aux_sym_4746 (Fin.cons s ξ)
      rw [eq_of_complex_lem_1053, (b s u).2] at g1 aux_sym_6713
      have h_step_37178 : G (Fin.cons s ξ) = c := (em (t' ξ = t ξ)).elim (fun e => (g1 e).trans (c1 e).symm) fun e => (aux_sym_6713 e).trans (c0 e).symm
      simp only [eq_of_complex_lem_1053, (b s u).2, h_step_37178]
    exact key _ (fun e => if_pos e) fun e => if_neg e
  · have k : aux_sym_127 Ω F ((fun q => w (T n q, root q)) + fun q => l * Real.log (1 + aux_sym_1914 (T n q - y))) ≤
        (NNReal.pi * Real.toNNReal ((1 + n * r ^ 2) ^ 2) : NNReal) *
          aux_sym_127 (ball y r) (fun ξ => aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j)) fun ξ => w (ξ, t ξ) + aux_sym_308 l y (ξ, t ξ) := by
      refine up o isOpen_ball (c := t) fun q m aux_sym_1305 => ?_
      have f1 : F q ≠ 0 := fun e => aux_sym_1305 (by simp only [e, zero_mul, ENNReal.ofReal_zero])
      have e : root q = t (T n q) := by_contra fun e => f1 (aux_sym_849 q e)
      refine ⟨hg.2.2 (by_contra fun s => f1 (off q s).2), (congrArg (fun x => ‖q 0 - x‖) e).symm.trans_le (h1 q m).2, le_of_eq ?_⟩
      show ENNReal.ofReal (F q * Real.exp (-(w (T n q, root q) + l * Real.log (1 + aux_sym_1914 (T n q - y))))) =
        ENNReal.ofReal ((1 + n * r ^ 2) ^ 2) * ENNReal.ofReal ((aux_sym_1914 fun j => aux_sym_1609 g (T n q) (aux_decl_1015 j)) *
          Real.exp (-(w (T n q, t (T n q)) + l * Real.log (1 + aux_sym_1914 (T n q - y)))))
      rw [aux_sym_5369 q e, e, ← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    refine (mul_le_mul' le_rfl k).trans_eq ?_
    rw [← mul_assoc]
    exact congrArg (· * _) (ENNReal.coe_mul 2 _).symm

end aux_sym_7646
