import Proofs.Matrix.MatrixFinrankSubmoduleDefs

set_option autoImplicit false
noncomputable section
open Filter Topology UniformSpace Complex
open scoped InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
open AuxNs1780
namespace aux_sym_1455
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {J : ℕ → S →L[ℂ] S} {X Y : Module.End ℂ S} {P : AuxNs1780 S} {u : Completion S}
def aux_sym_8606 (J : ℕ → S →L[ℂ] S) (X : Module.End ℂ S) : Prop := (∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖) ∧ ∃ C, ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C * ‖u‖
theorem aux_sym_8606.add (a : aux_sym_8606 J X) (b : aux_sym_8606 J Y) : aux_sym_8606 J (X + Y) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, p⟩ := a.1 k
    obtain ⟨C', q⟩ := b.1 k
    exact ⟨C + C', fun u => by rw [LinearMap.add_apply, add_mul]; exact (norm_add_le _ _).trans (add_le_add (p u) (q u))⟩
  · obtain ⟨C, p⟩ := a.2
    obtain ⟨C', q⟩ := b.2
    refine ⟨C + C', fun k u => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (p k u) (q k u))
theorem aux_sym_8606.smul (a : aux_sym_8606 J X) (c : ℂ) : aux_sym_8606 J (c • X) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, p⟩ := a.1 k
    exact ⟨‖c‖ * C, fun u => by rw [LinearMap.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (p u) (norm_nonneg c)⟩
  · obtain ⟨C, p⟩ := a.2
    exact ⟨‖c‖ * C, fun k u => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_sub, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (p k u) (norm_nonneg c)⟩
theorem aux_sym_8606.aux_lem_439 (a : aux_sym_8606 J X) (e : ∀ u, X u = Y u) : aux_sym_8606 J Y := (LinearMap.ext e : X = Y) ▸ a
def G (P : AuxNs1780 S) (J : ℕ → S →L[ℂ] S) (X : Module.End ℂ S) : Prop := ∀ a ∈ P.aux_sym_299, ∀ b ∈ P.aux_sym_299, aux_sym_8606 J (aux_sym_261 a * X * aux_sym_261 b)
theorem G.add (p : G P J X) (q : G P J Y) : G P J (X + Y) := fun a ha b hb => by rw [mul_add, add_mul]; exact (p a ha b hb).add (q a ha b hb)
theorem G.smul (p : G P J X) (c : ℂ) : G P J (c • X) := fun a ha b hb => by rw [mul_smul_comm, smul_mul_assoc]; exact (p a ha b hb).smul c
theorem G.aux_sym_191 (p : G P J X) : G P J (-X) := neg_one_smul ℂ X ▸ p.smul (-1)
theorem G.aux_sym_60 (p : G P J X) (q : G P J Y) : G P J (X - Y) := by rw [sub_eq_add_neg]; exact p.add q.aux_sym_191
theorem G.aux_sym_73 (p : G P J X) {c : S →L[ℂ] S} (hc : c ∈ P.aux_sym_299) : G P J (aux_sym_261 c * X) := fun a ha b hb => (p (a * c) (mul_mem ha hc) b hb).aux_lem_439 fun _ => rfl
theorem G.r (p : G P J X) {c : S →L[ℂ] S} (hc : c ∈ P.aux_sym_299) : G P J (X * aux_sym_261 c) := fun a ha b hb => (p a ha (c * b) (mul_mem hc hb)).aux_lem_439 fun _ => rfl
theorem G.aux_decl_173 (p : G P J X) : aux_sym_8606 J X := (p 1 (one_mem _) 1 (one_mem _)).aux_lem_439 fun _ => rfl
theorem aux_sym_4440 (C : ℝ) (b : S →L[ℂ] S) (u : S) : C * ‖b u‖ ≤ |C| * ‖b‖ * ‖u‖ := by
  rw [mul_assoc]; exact mul_le_mul (le_abs_self C) (b.le_opNorm u) (norm_nonneg _) (abs_nonneg C)
theorem aux_decl_343 (σ c a J : S →L[ℂ] S) (d : Module.End ℂ S) (C : ℝ) (hσ : ∀ u v, ⟪σ u, σ v⟫_ℂ = ⟪u, v⟫_ℂ) (ha : ∀ w z, ⟪w, σ (a z)⟫_ℂ = ⟪c w, σ z⟫_ℂ)
    (aux_sym_5952 : ∀ u v, ⟪J u, σ v⟫_ℂ = ⟪u, σ (J v)⟫_ℂ) (hd : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) (h : ∀ u, ‖d (c (J u) - J (c u))‖ ≤ C * ‖u‖) (v : S) :
    ‖a (J (d v)) - J (a (d v))‖ ≤ C * ‖v‖ := by
  have h_step_10489 : ∀ u, ‖σ u‖ = ‖u‖ := fun u => by rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hσ, ← norm_eq_sqrt_re_inner]
  have e : ∀ w, ⟪w, σ (a (J (d v)) - J (a (d v)))⟫_ℂ = ⟪d (c (J w) - J (c w)), σ v⟫_ℂ := fun w => by
    rw [map_sub σ, inner_sub_right, ha w, ← aux_sym_5952 (c w), ← aux_sym_5952 w, ha (J w), map_sub d, inner_sub_left, hd, hd]; ring
  generalize a (J (d v)) - J (a (d v)) = z at e
  have h1 : ‖z‖ * ‖z‖ ≤ ‖z‖ * (C * ‖v‖) := calc
    ‖z‖ * ‖z‖ = ‖⟪σ z, σ z⟫_ℂ‖ := by rw [hσ, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm]
    _ ≤ ‖d (c (J (σ z)) - J (c (σ z)))‖ * ‖σ v‖ := by rw [e]; exact norm_inner_le_norm _ _
    _ ≤ C * ‖σ z‖ * ‖σ v‖ := mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
    _ = _ := by rw [h_step_10489, h_step_10489]; ring
  rcases (norm_nonneg z).eq_or_lt with z0 | z0
  · exact z0.symm.trans_le ((norm_nonneg _).trans (h v))
  · exact le_of_mul_le_mul_left h1 z0
theorem aux_sym_1573 (A : P.AuxNs6412) (M : P.ComplexEventuallyFilterStruct J) (hσ : ∀ u v, ⟪P.σ u, v⟫_ℂ = ⟪u, P.σ v⟫_ℂ) (aux_sym_1322 : ∀ u, P.σ (P.σ u) = u) (h_step_28114 : P.σ ∈ P.aux_sym_299) (adj : ∀ y ∈ P.aux_sym_299, ∃ y' ∈ P.aux_sym_299, AuxStruct17 (aux_sym_261 y) (aux_sym_261 y')) : G P J P.d := by
  intro a ha b hb
  obtain ⟨a', ha', aux_sym_1895⟩ := adj a ha
  obtain ⟨C1, h1⟩ := M.comm b hb
  obtain ⟨aux_sym_2246, h2⟩ := M.norm_fld_3
  obtain ⟨aux_sym_6164, h3⟩ := M.comm (P.σ * a' * P.σ) (mul_mem (mul_mem h_step_28114 ha') h_step_28114)
  have h_step_46639 : ∀ u v, ⟪P.σ u, P.σ v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v => by rw [hσ, aux_sym_1322]
  refine ⟨fun k => ?_, ‖a‖ * (C1 + |aux_sym_2246| * ‖b‖) + |aux_sym_6164| * ‖b‖, fun k u => ?_⟩
  · obtain ⟨aux_sym_8862, h4⟩ := M.smooth k
    refine ⟨‖a‖ * (C1 + |aux_sym_8862| * ‖b‖), fun u => ?_⟩
    have e : P.d (b (J k u)) = P.d (b (J k u) - J k (b u)) + P.d (J k (b u)) := by rw [map_sub, sub_add_cancel]
    calc ‖a (P.d (b (J k u)))‖ ≤ ‖a‖ * ‖P.d (b (J k u))‖ := a.le_opNorm _
      _ ≤ ‖a‖ * (C1 * ‖u‖ + |aux_sym_8862| * ‖b‖ * ‖u‖) := mul_le_mul_of_nonneg_left ((congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add (h1 k u) ((h4 _).trans (aux_sym_4440 _ _ _))))) (norm_nonneg _)
      _ = _ := by ring
  · have e : a (P.d (b (J k u))) - J k (a (P.d (b u))) = a (P.d (b (J k u) - J k (b u)) + (P.d (J k (b u)) - J k (P.d (b u)))) + (a (J k (P.d (b u))) - J k (a (P.d (b u)))) := by
      simp only [map_add, map_sub]; abel
    have h5 := aux_decl_343 P.σ (P.σ * a' * P.σ) a (J k) P.d aux_sym_6164 h_step_46639 (fun w z => (hσ w _).symm.trans ((aux_sym_1895.symm _ _).symm.trans (h_step_46639 _ _).symm)) (M.symm k) A.aux_sym_9194 (h3 k) (b u)
    calc ‖a (P.d (b (J k u))) - J k (a (P.d (b u)))‖ ≤ ‖a‖ * (C1 * ‖u‖ + |aux_sym_2246| * ‖b‖ * ‖u‖) + |aux_sym_6164| * ‖b‖ * ‖u‖ := (congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add
          ((a.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h1 k u) ((h2 k _).trans (aux_sym_4440 _ _ _)))) (norm_nonneg _))) (h5.trans (aux_sym_4440 _ _ _))))
      _ = _ := by ring
theorem aux_decl_426 (M : P.ComplexEventuallyFilterStruct J) (aux_sym_4684 : AuxStruct17 P.d P.d') (s s' : S) : Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ) := Metric.tendsto_nhds.2 fun ε hε => by
  obtain ⟨δ, h_step_43142, h_step_18751⟩ : ∃ δ > 0, δ * (‖P.d' s'‖ * ‖s‖ + ‖s'‖ * ‖P.d s‖ + ‖s'‖ * ‖s‖ + 1) = ε := ⟨ε / _, div_pos hε (by positivity), div_mul_cancel₀ ε (by positivity)⟩
  refine (M.homotopy δ h_step_43142).mono fun k ⟨A, R, hA, hR, e⟩ => ?_
  have h : ∀ (B : S →L[ℂ] S) (v w : S), ‖B‖ ≤ δ → ‖⟪v, B w⟫_ℂ‖ ≤ ‖v‖ * (δ * ‖w‖) := fun B v w hB =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hB w) (norm_nonneg _))
  rw [dist_eq_norm, ← inner_sub_right, e, inner_add_right, inner_add_right, ← aux_sym_4684.symm s' (A s)]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h _ _ _ hA) (h _ _ _ hA))) (h _ _ _ hR))).trans_lt ?_
  nlinarith
theorem aux_sym_1099 {s : ℕ → S} (hs : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h : AuxStruct17 X Y) (hY : Tendsto (fun j => Y (s j)) atTop (𝓝 0)) : AuxNs2332 X u := fun v =>
  tendsto_nhds_unique ((tendsto_const_nhds (x := ((X v : S) : Completion S))).inner (𝕜 := ℂ) hs) (by
    simp only [Completion.inner_coe, h v]
    simpa only [inner_zero_right] using (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) hY)
theorem aux_lem_18243 (p : AuxNs2332 X u) (q : AuxNs2332 Y u) : AuxNs2332 (X + Y) u := fun s => by rw [LinearMap.add_apply, Completion.coe_add, inner_add_left, p s, q s, add_zero]
theorem aux_lem_6765 {X' Y' : Module.End ℂ S} (p : AuxStruct17 X X') (q : AuxStruct17 Y Y') : AuxStruct17 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, p, q]
theorem aux_lem_7928 (p : AuxStruct17 X Y) : AuxStruct17 (X + Y) (X + Y) := by
  have := aux_lem_6765 p p.symm
  rwa [add_comm Y X] at this
theorem complex_eq_lem_585 {y y' : S →L[ℂ] S} (h : AuxStruct17 (aux_sym_261 y') (aux_sym_261 y)) (w : S) (u : Completion S) : ⟪(w : Completion S), y.completion u⟫_ℂ = ⟪((y' w : S) : Completion S), u⟫_ℂ := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_const.inner y.completion.continuous) (continuous_const.inner continuous_id)
  | ih a => simpa using (h w a).symm
theorem aux_decl_445 {y y' : S →L[ℂ] S} {Z Z' : Module.End ℂ S} {c c' : ℂ} {s : ℕ → S} (hs : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h : AuxStruct17 X Y) (hy : AuxStruct17 (aux_sym_261 y') (aux_sym_261 y))
    (e : aux_sym_261 y * X - X * aux_sym_261 y = c • Z) (e' : aux_sym_261 y' * X - X * aux_sym_261 y' = c' • Z') (tX : Tendsto (fun j => X (s j)) atTop (𝓝 0)) (aux_sym_1990 : Tendsto (fun j => Z (s j)) atTop (𝓝 0))
    (aux_sym_861 : AuxNs2332 X u) (h_step_48014 : AuxNs2332 Z' u) : AuxNs2332 (X + Y) (y.completion u) := by
  refine aux_lem_18243 (fun v => ?_) (aux_sym_1099 (s := fun j => y (s j)) (by simpa [Function.comp_def] using (y.completion.continuous.tendsto u).comp hs) h.symm ?_)
  · have : y' (X v) = X (y' v) + c' • Z' v := eq_add_of_sub_eq' (LinearMap.congr_fun e' v)
    rw [complex_eq_lem_585 hy, this, Completion.coe_add, Completion.coe_smul, inner_add_left, inner_smul_left, aux_sym_861, h_step_48014, mul_zero, add_zero]
  · have : ∀ v, X (y v) = y (X v) - c • Z v := fun v => eq_sub_of_add_eq (eq_add_of_sub_eq' (LinearMap.congr_fun e v)).symm
    simp only [this]
    simpa [Function.comp_def] using ((y.continuous.tendsto 0).comp tX).sub (aux_sym_1990.const_smul c)
theorem aux_sym_828 (y z : S →L[ℂ] S) (u : Completion S) : (y * z).completion u = y.completion (z.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (y * z).completion.continuous (y.completion.continuous.comp z.completion.continuous)
  | ih a => simp
theorem aux_sym_10502 (y z : S →L[ℂ] S) (u : Completion S) : (y + z).completion u = y.completion u + z.completion u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (y + z).completion.continuous (y.completion.continuous.add z.completion.continuous)
  | ih a => simp [Completion.coe_add]
theorem alg_hom_complex_eq_lem_18 (c : ℂ) (u : Completion S) : (algebraMap ℂ (S →L[ℂ] S) c).completion u = c • u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (algebraMap ℂ (S →L[ℂ] S) c).completion.continuous (continuous_const_smul c)
  | ih a => simp [Completion.coe_smul]
end aux_sym_1455
open aux_sym_1455
theorem aux_lem_28246 : normDef_6 → complexInnerProdTendstoDef → auxDef_59 := by
  intro K F S _ _ P ⟨A, J, M⟩
  obtain ⟨aux_sym_5702, aux_sym_7311, h_step_19130, hσ, aux_sym_1322, h_step_28114, -, -, aux_sym_2733, -, -, -, aux_sym_1288, h_step_5298, -, adj, nm⟩ := K S P A
  have h_step_23725 : ∀ u, P.σ (P.σ u) = u := fun u => DFunLike.congr_fun aux_sym_1322 u
  have g := aux_sym_1573 A M hσ h_step_23725 h_step_28114 adj
  have aux_sym_1412 : P.N ∈ P.aux_sym_299 := Algebra.subset_adjoin (by simp)
  have gc : G P J P.aux_sym_7769 := (g.aux_sym_73 aux_sym_1412).aux_sym_60 (g.r aux_sym_1412)
  have g1 : G P J P.aux_sym_310 := (g.add gc).smul _
  have g2 : G P J P.aux_sym_2528 := (g.aux_sym_60 gc).smul _
  have aux_sym_8244 : G P J P.complexDef_409 := ((g2.aux_sym_73 h_step_28114).r h_step_28114).aux_sym_191
  have aux_sym_10718 : G P J P.complexDef_181 := ((g1.aux_sym_73 h_step_28114).r h_step_28114).aux_sym_191
  have aux_sym_1654 : G P J P.d' := ((g.aux_sym_73 h_step_28114).r h_step_28114).aux_sym_191
  have aux_sym_4684 : AuxStruct17 P.d P.d' := by rw [h_step_19130]; exact (congrArg (AuxStruct17 · _) aux_sym_7311).mpr (aux_lem_6765 aux_sym_5702.fld_9 aux_sym_5702.adj)
  have le : ∀ {a b : S}, ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 → ‖a‖ ≤ ‖b‖ := fun h => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have st : ∀ X Y : Module.End ℂ S, AuxStruct17 X Y → G P J X → G P J Y → (∀ v, ‖(P.aux_sym_2528 + P.complexDef_181) v‖ ≤ ‖(X + Y) v‖) → ∀ u, AuxNs2332 (X + Y) u → P.tendstoNhdsFilterDef u := fun X Y a p q l u h => by
    obtain ⟨s, hs, t⟩ := F S (X + Y) J (fun k => P.σ * J k * P.σ) (aux_lem_7928 a) (fun k u v => (congrArg (fun w => ⟪J k u, w⟫_ℂ) (h_step_23725 v)).symm.trans (M.symm k u (P.σ v))) M.bdd (aux_decl_426 M aux_sym_4684)
      (p.add q).aux_decl_173.1 (p.add q).aux_decl_173.2 u h
    have t' : Tendsto (fun j => ‖(X + Y) (s j)‖) atTop (𝓝 0) := by simpa only [Completion.norm_coe, norm_zero] using t.norm
    refine ⟨s, hs, fun Z aux_sym_5944 => squeeze_zero_norm (fun j => le_trans ?_ (l _)) t'⟩
    obtain ⟨-, n1, aux_sym_6544, -, aux_sym_1186⟩ := nm (s j)
    rw [aux_sym_1186] at aux_sym_6544
    simp only [List.mem_cons, List.not_mem_nil, or_false] at aux_sym_5944
    rcases aux_sym_5944 with rfl | rfl | rfl | rfl
    · exact le (aux_sym_6544.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
    · exact le (n1.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
    · exact le (aux_sym_6544.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
    · exact le (n1.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
  have four : ∀ u, P.tendstoNhdsFilterDef u → AuxNs2332 P.aux_sym_310 u ∧ AuxNs2332 P.aux_sym_2528 u ∧ AuxNs2332 P.complexDef_409 u ∧ AuxNs2332 P.complexDef_181 u := fun u ⟨s, hs, t⟩ =>
    ⟨aux_sym_1099 hs aux_sym_5702.fld_9 (t _ (by simp)), aux_sym_1099 hs aux_sym_5702.adj (t _ (by simp)), aux_sym_1099 hs aux_sym_5702.fld_9.symm (t _ (by simp)), aux_sym_1099 hs aux_sym_5702.adj.symm (t _ (by simp))⟩
  have s1 := st _ _ aux_sym_4684 g aux_sym_1654 fun v => le (by rw [(nm v).2.2.2.1]; nlinarith [sq_nonneg ‖(P.aux_sym_2528 + P.complexDef_181) v‖])
  have s2 := st _ _ aux_sym_5702.adj g2 aux_sym_10718 fun v => le_rfl
  have aux_sym_7098 := st _ _ aux_sym_5702.fld_9 g1 aux_sym_8244 fun v => (nm v).2.2.2.2.ge
  have hs : ∀ u, u ∈ P.AuxNs5091 ↔ P.tendstoNhdsFilterDef u := fun u => ⟨fun h => s1 u (aux_lem_18243 h.1 h.2), fun h => by
    obtain ⟨a, b, c, d⟩ := four u h
    exact ⟨(congrArg (AuxNs2332 · u) aux_sym_7311).mpr (aux_lem_18243 a b), (congrArg (AuxNs2332 · u) h_step_19130).mpr (aux_lem_18243 c d)⟩⟩
  refine ⟨fun u => ⟨hs u, (hs u).trans ⟨fun h => aux_lem_18243 (four u h).2.1 (four u h).2.2.2, s2 u⟩, (hs u).trans ⟨fun h => aux_lem_18243 (four u h).1 (four u h).2.2.1, aux_sym_7098 u⟩,
    fun h => aux_lem_18243 h.1 h.2, fun h => (hs u).2 (s1 u h)⟩, fun y hy => ?_⟩
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    intro u hu
    obtain ⟨-, b, c, -⟩ := four u ((hs u).1 hu)
    obtain ⟨s, aux_sym_7758, t⟩ := (hs u).1 hu
    have h_step_43083 : aux_sym_261 P.L * P.aux_sym_2528 - P.aux_sym_2528 * aux_sym_261 P.L = (0 : ℂ) • P.aux_sym_2528 := by rw [zero_smul, aux_sym_1288.eq, sub_self]
    have tb := t P.aux_sym_2528 (by simp)
    refine (hs _).2 (s2 _ ?_)
    rcases hy with rfl | rfl | rfl
    · exact aux_decl_445 aux_sym_7758 aux_sym_5702.adj A.fld_627 aux_sym_2733 aux_sym_2733 tb tb b b
    · exact aux_decl_445 aux_sym_7758 aux_sym_5702.adj A.fld_244.symm h_step_43083 h_step_5298 tb tb b c
    · exact aux_decl_445 aux_sym_7758 aux_sym_5702.adj A.fld_244 h_step_5298 h_step_43083 tb (t P.complexDef_409 (by simp)) b b
  | algebraMap c => exact fun u hu => by rw [alg_hom_complex_eq_lem_18]; exact P.AuxNs5091.smul_mem c hu
  | add y z _ _ p q => exact fun u hu => by rw [aux_sym_10502]; exact add_mem (p u hu) (q u hu)
  | mul y z _ _ p q => exact fun u hu => by rw [aux_sym_828]; exact p _ (q u hu)
end aux_sym_7646.aux_sym_8701
