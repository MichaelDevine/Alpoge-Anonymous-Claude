import Proofs.MvPolynomial.MvpolyMatrixTrace4
import Proofs.Matrix.MatrixTraceDerivLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs5499
open Matrix Filter Topology aux_sym_6671.L AuxNs2770
open NormedSpace (exp)

section
variable {E F κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
  [DecidableEq κ] {f : E → Matrix κ κ ℝ} {u : E → κ → ℝ} {x : E}
theorem aux_sym_4602 [CompleteSpace E] [FiniteDimensional ℝ F] {f : E × F → F} (aux_sym_5420 : AnalyticAt ℝ f (x, 0)) (l : F →ₗ[ℝ] F)
    (i : Function.Injective l) (e : ∀ᶠ v in 𝓝 0, f (x, v) = l v) :
    ∃ ψ : E → F, Tendsto ψ (𝓝 x) (𝓝 0) ∧ ∀ᶠ p in 𝓝 (x, 0), f p = 0 ↔ ψ p.1 = p.2 := by
  have := FiniteDimensional.complete ℝ F
  have d := aux_sym_5420.hasStrictFDerivAt
  have aux_sym_1850 : (fderiv ℝ f (x, 0) ∘L .inr ℝ E F).IsInvertible := ⟨(LinearEquiv.ofInjectiveEndo l i).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v => (DFunLike.congr_fun ((d.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right x 0)).unique
      (l.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq e)) v).symm⟩
  exact ⟨_, d.tendsto_implicitFunctionOfProdDomain aux_sym_1850, (d.eventually_apply_eq_iff_implicitFunctionOfProdDomain aux_sym_1850).mono
    fun p k => by rwa [e.self_of_nhds, map_zero] at k⟩
def aux_sym_998 (f : E → Matrix κ κ ℝ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun y => f y i j) x
theorem aux_sym_998.det (h : aux_sym_998 f x) : AnalyticAt ℝ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem aux_sym_998.aux_decl_130 (h : aux_sym_998 f x) (d : (f x).det ≠ 0) : aux_sym_998 (fun y => (f y)⁻¹) x := fun i j => by
  have e : ∀ A : Matrix κ κ ℝ, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  refine ((h.det.inv d).mul (aux_sym_998.det (f := fun u => (f u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
    (.of_forall fun u => e _)
  by_cases u : a = j
  · exact (analyticAt_const (v := (Pi.single i 1 : κ → ℝ) b)).congr (.of_forall fun _ => (updateRow_apply.trans (if_pos u)).symm)
  · exact (h a b).congr (.of_forall fun _ => (updateRow_apply.trans (if_neg u)).symm)
omit [DecidableEq κ] in
theorem aux_sym_998.aux_sym_192 (h : aux_sym_998 f x) (k : AnalyticAt ℝ u x) : AnalyticAt ℝ (fun y => f y *ᵥ u y) x :=
  analyticAt_pi_iff.2 fun i => Finset.analyticAt_fun_sum _ fun j _ => (h i j).mul (analyticAt_pi_iff.1 k j)
omit [DecidableEq κ] [Fintype κ] in
theorem aux_sym_998.aux_sym_378 [FiniteDimensional ℝ E] (A : Matrix κ κ ℝ) (l : E →ₗ[ℝ] Matrix κ κ ℝ) : aux_sym_998 (fun y => A + l y) x := fun i j =>
  analyticAt_const.add ((LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ l)).analyticAt x)
end

variable {D : AuxStruct54} {c : aux_sym_3583 D.n ℝ}
theorem aux_sym_3679 (h : c ∈ D.X) : ∀ᶠ y in 𝓝 c, y ∈ aux_sym_8060 D.L → y ∈ D.X := by
  have h0 := aux_sym_10142 h
  have cp : Continuous (aux_sym_7581 D.L c) := by unfold aux_sym_7581 aux_sym_2332; fun_prop
  have ce := (N.MatrixComplexNs6.aux_lem_21744.2 D).1
  have K : IsCompact {Y | Y ⬝ᵥ aux_sym_9137 D.L c *ᵥ Y ≤ 1} := aux_sym_1588 (aux_lem_13689 h0) 1 (isClosed_le (by fun_prop) continuous_const) fun _ => id
  have aux_sym_9003 : IsOpen {p : aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℝ | aux_sym_7581 D.L c p.1 < D.n + p.2 ⬝ᵥ aux_sym_9137 D.L c *ᵥ p.2} :=
    isOpen_lt (cp.comp continuous_fst) (by fun_prop)
  have c2 : Continuous fun p : aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℝ => exp (ad D.L ℝ (-p.2)) *ᵥ p.1 :=
    (ce.comp' continuous_snd.neg).matrix_mulVec continuous_fst
  have aux_sym_6212 := IsOpen.preimage c2 (isOpen_ne_fun (f := fun z => (4 + (ad D.L ℝ c - ad D.L ℝ z) ^ 2).det) (by fun_prop)
    (continuous_const (y := 0)))
  have o := aux_sym_9003.union aux_sym_6212
  generalize hO : (_ ∪ _ : Set (aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℝ)) = O at o
  filter_upwards [(cp.tendsto c).eventually_le_const ((aux_eq_lem_15267 h0).trans_lt (lt_add_one _)),
    K.eventually_forall_of_forall_eventually (x₀ := c) (P := fun y Y => (y, Y) ∈ O) fun Y _ => o.mem_nhds (hO.le <| by
      by_cases z : Y = 0
      · exact .inr (by simpa [z, aux_eq_zero_lem_1359] using (PosDef.ofNat 4).det_pos.ne')
      · exact .inl ((aux_eq_lem_15267 h0).trans_lt (lt_add_of_pos_right _ ((aux_lem_13689 h0).dotProduct_mulVec_pos z))))] with y a b m
  obtain ⟨Y, p, z, k, t, rfl⟩ := aux_sym_1814 h0 m
  have := low h0 p
  rw [aux_sym_7581, aux_decl_218, p.aux_sym_273 h0 rfl, ← p.aux_sym_273 h0 t] at this
  have d := (hO.ge (b Y (le_of_add_le_add_left (this.trans a)))).resolve_left this.not_gt
  rw [Set.mem_preimage, mulVec_mulVec, aux_eq_lem_14178, mul_eq_one_comm.1 (exp_eq_lem_88 _), one_mulVec] at d
  rw [aux_sym_1626 h0 k t d]
  exact exp_mem_lem_9 Y h

theorem aux_sym_7321 {n : ℕ} {A : aux_sym_5046 n ℝ} {v : aux_sym_3583 n ℝ} {t : ℝ} (p : A *ᵥ A *ᵥ v = -v) (e : exp (t • A) *ᵥ v = v)
    (e' : exp (t • A) *ᵥ A *ᵥ v = A *ᵥ v) (z : Complex.exp (t * Complex.I) ≠ 1) : v = 0 := by
  have k : Real.cos t • v - Real.sin t • A *ᵥ v = v := dotProduct_eq _ _ fun u => by
    have d := fun t => (((Real.hasDerivAt_cos t).fun_mul (aux_sym_10665.G.exp_lem_50 A u v t)).fun_sub ((Real.hasDerivAt_sin t).fun_mul
      (aux_sym_10665.G.exp_lem_50 A u (A *ᵥ v) t))).congr_deriv (g' := 0) (by rw [p, mulVec_neg, dotProduct_neg]; ring)
    simpa [e, e', dotProduct_comm _ u, -mulVec_mulVec] using
      is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  have k' := congrArg (A *ᵥ ·) k
  simp only [mulVec_sub, mulVec_smul, p] at k'
  have s := Real.sin_sq_add_cos_sq t
  refine (smul_eq_zero.1 (show ((Real.cos t - 1) ^ 2 + Real.sin t ^ 2) • v = 0 by
    linear_combination (norm := module) (Real.cos t - 1) • k + Real.sin t • k')).resolve_left fun q => z ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, show Real.cos t = 1 by nlinarith,
    show Real.sin t = 0 by nlinarith]
  simp

variable (c) in
def aux_sym_10006 (y : aux_sym_3583 D.n ℝ) : aux_sym_5046 D.n ℝ := (1 + ad D.L ℝ c ^ 2 - ad D.L ℝ c) + ad D.L ℝ y * ad D.L ℝ c ^ 2
variable (c) in
def aux_sym_246 (y : aux_sym_3583 D.n ℝ) : aux_sym_3583 D.n ℝ := (aux_sym_10006 c y)⁻¹ *ᵥ (y - c)
theorem aux_eq_lem_12254 {b y : aux_sym_3583 D.n ℝ} (p : aux_sym_8204 D.L c b) (e : (1 - ad D.L ℝ b) *ᵥ y = (1 + ad D.L ℝ b) *ᵥ c) (d : (aux_sym_10006 c y).det ≠ 0) :
    aux_sym_246 c y = b := by
  rw [aux_sym_246, show y - c = aux_sym_10006 c y *ᵥ b from ?_, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
  simp only [aux_sym_10006, add_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, aux_iff_lem_1984.1 p, mulVec_neg, aux_eq_lem_10312 b] at e ⊢
  linear_combination (norm := module) e

theorem aux_sym_35 : auxDef_10392 := fun D c h t z => by
  have h0 := aux_sym_10142 h
  have am : aux_sym_998 (aux_sym_10006 c) c := aux_sym_998.aux_sym_378 _ (LinearMap.mulRight ℝ _ ∘ₗ aux_sym_5248 D.L ℝ)
  have d0 : (aux_sym_10006 c c).det ≠ 0 := by
    rw [show aux_sym_10006 c c = (1 - ad D.L ℝ c) * (1 - ad D.L ℝ c) by
      rw [aux_sym_10006]; linear_combination (norm := noncomm_ring) h0.1, det_mul]
    exact mul_self_ne_zero.2 (left_ne_zero_of_mul ((det_mul _ (1 + 1 + ad D.L ℝ c + ad D.L ℝ c ^ 2)).symm.trans_ne (by
      rw [show (1 - ad D.L ℝ c) * (1 + 1 + ad D.L ℝ c + ad D.L ℝ c ^ 2) = 1 + 1 by
        linear_combination (norm := noncomm_ring) -h0.1]
      exact (PosDef.one.add PosDef.one).det_pos.ne')))
  have d1 := am.det.continuousAt.eventually_ne d0
  have aux_sym_1303 : AnalyticAt ℝ (aux_sym_246 c) c := (am.aux_decl_130 d0).aux_sym_192 (analyticAt_id.sub analyticAt_const)
  have ap : AnalyticAt ℝ (aux_sym_4184 D.L c) 0 := (((aux_sym_998.aux_sym_378 1 (-aux_sym_5248 D.L ℝ)).aux_decl_130 (by simp)).aux_sym_192 ((aux_sym_998.aux_sym_378 1 (aux_sym_5248 D.L ℝ)).aux_sym_192
    (analyticAt_const (v := c)))).congr (.of_forall fun b => by simp only [aux_sym_4184, mulVec_mulVec, sub_eq_add_neg]; rfl)
  have hm := exp_lem_16 (L := D.L) (t • c)
  have g1 : exp (ad D.L ℝ (t • c)) *ᵥ c = c := ((N.MatrixComplexNs6.aux_lem_21744.1 _ _).1 0 c (by
    rw [aux_sym_8511, smul_mulVec, aux_sym_6513, smul_zero, zero_smul])).trans (by simp)
  have g2 := hm.aux_sym_1028 c
  have aux_sym_638 := fun v p e e' => aux_sym_7321 (A := ad D.L ℝ c) (v := v) p e e' z
  rw [g1] at g2
  rw [← aux_sym_8511] at aux_sym_638
  generalize exp (ad D.L ℝ (t • c)) = g₀ at hm g1 g2 aux_sym_638
  obtain ⟨π, p1, p2⟩ : ∃ π : aux_sym_3583 D.n ℝ →L[ℝ] aux_sym_3583 D.n ℝ, (∀ v, aux_sym_8204 D.L c (π v)) ∧ ∀ v, aux_sym_8204 D.L c v → π v = v :=
    ⟨LinearMap.toContinuousLinearMap ((ad D.L ℝ c).mulVecLin ∘ₗ (-(ad D.L ℝ c).mulVecLin)), fun v => aux_lem_13238 h0 _,
      fun v p => (mulVec_neg _ _).trans (neg_eq_iff_eq_neg.2 (aux_iff_lem_1984.1 p))⟩
  have aux_sym_838 : ∀ v, aux_sym_8204 D.L c (g₀ *ᵥ π v) := fun v => aux_iff_lem_1984.2 (by rw [← g2, ← g2, aux_iff_lem_1984.1 (p1 v), mulVec_neg])
  have a1 : AnalyticAt ℝ (fun v => aux_sym_4184 D.L c (π v)) 0 := ap.comp_of_eq (π.analyticAt 0) (map_zero π)
  have e1 : aux_sym_4184 D.L c (π 0) = c := by rw [map_zero]; exact (aux_lem_11511 h0).2.symm
  have a2 : AnalyticAt ℝ (fun p : (Fin D.n → Fin D.n → ℝ) × aux_sym_3583 D.n ℝ => of p.1 *ᵥ aux_sym_4184 D.L c (π p.2)) (g₀, 0) :=
    aux_sym_998.aux_sym_192 (fun i j => show AnalyticAt ℝ (fun y : (Fin D.n → Fin D.n → ℝ) × aux_sym_3583 D.n ℝ => y.1 i j) _ from
      analyticAt_pi_iff.1 (show AnalyticAt ℝ (fun y : (Fin D.n → Fin D.n → ℝ) × aux_sym_3583 D.n ℝ => y.1 i) _ from
        analyticAt_pi_iff.1 analyticAt_fst i) j) (a1.comp_of_eq analyticAt_snd rfl)
  have e2 : g₀ *ᵥ aux_sym_4184 D.L c (π 0) = c := by rw [e1, g1]
  have d2 := (a2.continuousAt.tendsto.mono_right (congrArg 𝓝 e2).le).eventually (d1.and (aux_sym_3679 h))
  have aux_sym_8407 : ∀ᶠ v in 𝓝 0, π v ∈ L.aux_sym_3452 D.L c := ((π.continuous.tendsto' 0 0 (map_zero π)).eventually
    (nhds_mem_lem_5 h0 (aux_lem_11511 h0).1)).mono fun v k => k (p1 v)
  obtain ⟨ψ, s1, s2⟩ := aux_sym_4602 (E := Fin D.n → Fin D.n → ℝ) (f := fun p : (Fin D.n → Fin D.n → ℝ) × aux_sym_3583 D.n ℝ => aux_sym_246 c (of p.1 *ᵥ aux_sym_4184 D.L c (π p.2)) - p.2) (x := g₀)
    ((aux_sym_1303.comp_of_eq a2 e2).sub analyticAt_snd) (g₀.mulVecLin ∘ₗ π.toLinearMap - LinearMap.id)
    ((injective_iff_map_eq_zero _).2 fun v k => by
      have k : g₀ *ᵥ π v = v := sub_eq_zero.1 k
      have p := k ▸ aux_sym_838 v
      rw [p2 v p] at k
      exact aux_sym_638 v (aux_iff_lem_1984.1 p) k (by rw [g2, k]))
    ((aux_sym_8407.and ((Continuous.prodMk_right g₀).continuousAt.eventually d2)).mono fun v k => congrArg (· - v) (aux_eq_lem_12254 (aux_sym_838 v) (by
      have := congrArg (g₀ *ᵥ ·) ((aux_iff_lem_883 (z := c) k.1).1 rfl)
      simp only [add_mulVec, sub_mulVec, one_mulVec, mulVec_add, mulVec_sub, hm.aux_sym_1028, g1] at this ⊢
      exact this) k.2.1))
  obtain ⟨A, u1, B, aux_sym_8753, aux_sym_10939⟩ := eventually_prod_iff.1 ((nhds_prod_eq (x := g₀) (y := (0 : aux_sym_3583 D.n ℝ))).ge (s2.and d2))
  have aux_sym_768 : ∀ y ∈ D.X, (aux_sym_10006 c y).det ≠ 0 → aux_sym_4184 D.L c (π (aux_sym_246 c y)) = y := fun y m d => by
    obtain ⟨b, q, rfl⟩ := (aux_lem_2630 h0).1.le ((aux_eq_lem_12938 h).ge m)
    rw [aux_eq_lem_12254 q.1 ((aux_iff_lem_883 q).1 rfl) d, p2 b q.1]
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (d1.and ((aux_sym_1303.continuousAt.tendsto.mono_right (congrArg 𝓝
    (show aux_sym_246 c c = 0 by rw [aux_sym_246, sub_self, mulVec_zero])).le).eventually aux_sym_8753))), fun O o => ?_⟩
  have aux_sym_1718 : ∀ v, π v ∈ L.aux_sym_3452 D.L c → aux_sym_4184 D.L c (π v) ∈ D.X := fun v k => (aux_eq_lem_12938 h).le ((aux_lem_2630 h0).1.ge ⟨_, k, rfl⟩)
  filter_upwards [u1, s1.eventually (aux_sym_8753.and (aux_sym_8407.and ((tendsto_nhdsWithin_iff.2
    ⟨a1.continuousAt.tendsto.mono_right (congrArg 𝓝 e1).le, aux_sym_8407.mono aux_sym_1718⟩).eventually o)))] with g aux_sym_5336 aux_sym_5555 a
  obtain ⟨v1, v2, v3⟩ := aux_sym_10939 aux_sym_5336 aux_sym_5555.1
  refine ⟨_, aux_sym_5555.2.2, (aux_sym_768 _ (v3 (aux_sym_10576.aux_sym_8060 a.2 (mul_nonsing_inv g a.1) (aux_sym_10142 (aux_sym_1718 _ aux_sym_5555.2.1)))) v2).symm.trans
    (congrArg (fun v => aux_sym_4184 D.L c (π v)) (sub_eq_zero.1 (v1.2 rfl))), fun q m e => (aux_sym_768 q m.1 m.2.1).symm.trans
    (congrArg (fun v => aux_sym_4184 D.L c (π v)) ((aux_sym_10939 aux_sym_5336 m.2.2).1.1 (sub_eq_zero.2 ?_)).symm)⟩
  exact congrArg (aux_sym_246 c) ((congrArg (g *ᵥ ·) (aux_sym_768 q m.1 m.2.1)).trans e)

end aux_sym_6671.aux_sym_2962.AuxNs5499
