import Proofs.Scheme.SchemeMvpolyMatrix3

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

def aux_sym_53 {G : ℕ} (F : AuxNs196 G ℂ) (A B : aux_sym_3628 G) : Matrix (aux_sym_6975 G) (Fin G) ℂ := F * (fromRows A B : Matrix (aux_sym_6975 G) (Fin G) ℂ)
theorem sum_lem_25 {G n : ℕ} (F : AuxNs196 G ℂ) (t : Fin n → ℂ) (Ξ : Fin n → aux_sym_3628 G) (a : aux_sym_6975 G) (j : Fin G) :
    aux_sym_53 F 1 (∑ s, t s • Ξ s) a j = aux_sym_53 F 1 0 a j + ∑ s, t s * aux_sym_53 F 0 (Ξ s) a j := by
  have : fromRows (1 : aux_sym_3628 G) (∑ s, t s • Ξ s) = fromRows 1 0 + ∑ s, t s • fromRows 0 (Ξ s) := by
    ext (a | a) a' <;> simp [Matrix.sum_apply]
  rw [aux_sym_53, this, Matrix.mul_add, Matrix.mul_sum, Matrix.add_apply, Matrix.sum_apply]
  simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, aux_sym_53]
theorem aux_eq_lem_9103 {G : ℕ} (T k : aux_sym_3628 G) (i j : Fin G) :
    (aux_sym_1179 T * k) (inl i) j = (T * k) i j ∧ (aux_sym_1179 T * k) (inr i) j = k i j := by simp [aux_sym_1179, fromRows_mul]
theorem aux_eq_lem_16126 {G n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (f : (Fin n → ℂ) →L[ℂ] complexDef_648 G) (Λ : aux_sym_3628 G →ₗ[ℂ] V)
    (a : Fin n → ℂ) : Λ (Matrix.of (f a)) = ∑ j, a j • Λ (Matrix.of (f (Pi.single j 1))) := by
  have : Matrix.of (f a) = ∑ j, a j • Matrix.of (f (Pi.single j 1)) := by
    conv_lhs => rw [pi_eq_sum_univ' a, map_sum]
    ext i j
    simp only [map_smul, of_apply, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply]
  simp only [this, map_sum, map_smul]
theorem aux_sym_2176 (l : aux_sym_3875) {M : ℕ} {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) {𝔮 : Lie (g + r)} (hu : aux_decl_215 g 𝔲 ≤ 𝔮) {u z : ℕ}
    {S : Fin u → AuxNs4330 r ℚ} (S1 : ∀ i, S i ∈ 𝔲) (aux_sym_7370 : ∀ a : Fin u → ℂ, ∑ i, a i • aux_sym_267 (aux_sym_4062 (S i)) = 0 → ∀ i, a i = 0)
    {p : aux_sym_3628 (g + r)} {β : (Fin z → ℂ) → aux_sym_3628 (g + r)} {ρ : ℝ} (hρ : 0 < ρ)
    (aux_sym_8407 : ∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ))
    (aux_sym_6691 : ∀ w ∈ Metric.ball (0 : Fin z → ℂ) ρ, aux_sym_7570 𝔮 (β w) ∧ β w ∈ D.aux_decl_367 F.aux_sym_4014 p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ aux_sym_5617 (aux_decl_215 g 𝔲) (β w) → y = 0) :
    ∃ B : (Fin (z + u) → ℂ) → complexDef_648 (g + r), ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ B w ∧
      (aux_sym_7570 𝔮 (Matrix.of (B w)) ∧ Matrix.of (B w) ∈ D.aux_decl_367 F.aux_sym_4014 p) ∧ (∀ a, fderiv ℂ B w a = 0 → ∀ i, a i = 0) ∧
      ∀ i, Matrix.of (fderiv ℂ B w (Pi.single (Fin.natAdd z i) 1)) = aux_sym_161 g ((Real.pi * I : ℂ)⁻¹ • aux_sym_267 (aux_sym_4062 (S i))) := by
  let S' : Fin u → aux_sym_3628 r := fun i => (Real.pi * I : ℂ)⁻¹ • aux_sym_267 (aux_sym_4062 (S i))
  let R : (Fin (z + u) → ℂ) →L[ℂ] Fin z → ℂ := ContinuousLinearMap.pi fun i => .proj (Fin.castAdd u i)
  let L : (Fin (z + u) → ℂ) →L[ℂ] complexDef_648 (g + r) :=
    ∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.natAdd z i)).smulRight (fun a a' => aux_sym_161 g (S' i) a a')
  have eL : ∀ w, Matrix.of (L w) = aux_sym_161 g (∑ i, w (Fin.natAdd z i) • S' i) := fun w => by
    refine Eq.trans ?_ (map_sum (linearMapComplexDef_49 g r) _ _).symm
    simp only [map_smul, L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  let B : (Fin (z + u) → ℂ) → complexDef_648 (g + r) := fun w => (fun a a' => β (R w) a a') + L w
  have hR : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, R w ∈ Metric.ball (0 : Fin z → ℂ) ρ := fun w hw => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hρ] at hw ⊢
    exact fun i => hw _
  have h_step_18317 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ (fun s a a' => β s a a') (R w) := fun w hw =>
    complex_analytic_of_norm_lem_11 fun i j => aux_sym_8407 i j _ (hR w hw)
  have aux_sym_2081 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ B w := fun w hw =>
    ((h_step_18317 w hw).comp (R.analyticAt w)).add (L.analyticAt w)
  have aux_sym_10569 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, ∀ y,
      fderiv ℂ B w y = fderiv ℂ (fun s a a' => β s a a') (R w) (R y) + L y := fun w hw y => by
    have : HasFDerivAt B _ w := ((h_step_18317 w hw).differentiableAt.hasFDerivAt.comp w R.hasFDerivAt).add L.hasFDerivAt
    rw [this.fderiv]; rfl
  have aux_sym_8287 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, aux_sym_7570 𝔮 (Matrix.of (B w)) ∧ Matrix.of (B w) ∈ D.aux_decl_367 F.aux_sym_4014 p :=
    fun w hw => by
      obtain ⟨x1, aux_sym_9368, -⟩ := aux_sym_6691 _ (hR w hw)
      have y : Matrix.of (B w) ∈ aux_sym_179 (aux_decl_215 g 𝔲) (β (R w)) := by
        rw [(((l.fld_1691 g r).2.2 _ x1.1).2.2.2.2.2 𝔲 D.symm).2.2.2]
        refine ⟨∑ i, w (Fin.natAdd z i) • S' i, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨S i, S1 i, by ext; simp [aux_sym_267, aux_sym_4062]⟩)), ?_⟩
        rw [← eL w]; rfl
      exact ⟨x1.aux_lem_26489.1 (aux_subset_lem_45 hu _ y), y.1, fun f hf h0 =>
        (aux_lem_28813 hf ((D.sep _ x1.1 _ y.1).2 (aux_mem_lem_2483 _ y))).2 (aux_sym_9368.2 f hf h0)⟩
  refine ⟨B, fun w hw => ⟨aux_sym_2081 w hw, aux_sym_8287 w hw, fun a e => ?_, fun i => ?_⟩⟩
  · have e2 : fderiv ℂ (fun s a a' => β s a a') (R w) (R a) + L a = 0 := (aux_sym_10569 w hw a).symm.trans e
    have aux_sym_7858 : R a = 0 := (aux_sym_6691 _ (hR w hw)).2.2 _ (by
      rw [eq_neg_of_add_eq_zero_left e2]
      refine neg_mem (?_ : Matrix.of (L a) ∈ _)
      rw [eL]
      change linearMapComplexDef_49 g r _ ∈ _
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      simp only [S', map_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (aux_mem_lem_928 (S1 i) _)))
    rw [aux_sym_7858, map_zero, zero_add] at e2
    have aux_sym_755 := aux_lem_22793 ((eL a).symm.trans (congrArg Matrix.of e2))
    have hp : (Real.pi * I : ℂ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero)
    have aux_sym_6595 := aux_sym_7370 (fun i => a (Fin.natAdd z i) * (Real.pi * I : ℂ)⁻¹) (by simpa only [mul_smul] using aux_sym_755)
    exact Fin.addCases (fun i => congrFun aux_sym_7858 i) fun i => (mul_eq_zero.1 (aux_sym_6595 i)).resolve_right hp
  · change _ = aux_sym_161 g (S' i)
    have aux_sym_6612 : R (Pi.single (Fin.natAdd z i) 1) = 0 := funext fun a => Pi.single_eq_of_ne (aux_ne_lem_95 a i) _
    rw [aux_sym_10569 w hw, aux_sym_6612, map_zero, zero_add, eL, Finset.sum_eq_single i (fun a _ h => by simp [h]) (by simp)]
    simp

theorem det_complex_ne_zero_lem_9 (l : aux_sym_3875) {ι : Type} {B : ι → aux_sym_3628 (g + r)} {O : Set ι} {o : ι} (ho : o ∈ O) {𝔮 : Lie (g + r)}
    (h : ∀ w ∈ O, aux_sym_7570 𝔮 (B w)) : ∃ (ω : ℕ) (aux_sym_2504 : AuxNs196 (g + r) ℂ) (Ξ : Fin ω → aux_sym_3628 (g + r)),
    (∀ w ∈ O, ∃ (t : Fin ω → ℂ) (aux_sym_2730 : aux_sym_3628 (g + r)), aux_sym_2730.det ≠ 0 ∧ aux_sym_1179 (B w) * aux_sym_2730 = aux_sym_53 aux_sym_2504 1 (∑ s, t s • Ξ s)) ∧
    ∀ h_step_24355 T, aux_sym_5787 h_step_24355 T → (∀ w ∈ O, B w ∈ aux_sym_179 h_step_24355 T) → ω ≤ aux_sym_5355 h_step_24355 T := by
  classical
  have ex : ∃ n, ∃ 𝔩, aux_sym_5787 𝔩 (B o) ∧ (∀ w ∈ O, B w ∈ aux_sym_179 𝔩 (B o)) ∧ aux_sym_5355 𝔩 (B o) = n :=
    ⟨_, 𝔮, (h o ho).aux_sym_9307 l, fun w hw => (h o ho).aux_lem_26489.2 (h w hw), rfl⟩
  obtain ⟨𝔩, n1, aux_sym_6544, aux_sym_1186⟩ := Nat.find_spec ex
  obtain ⟨Dc, Φ, Ξ, ch⟩ := l.fld_1393 g r 𝔩 _ n1
  refine ⟨_, aux_sym_7649 (B o), Ξ, fun w hw => ?_, fun h_step_24355 T x y => ?_⟩
  · have := aux_sym_6544 w hw
    rw [← ch.op.2.2.2.2] at this
    obtain ⟨t, ht, aux_sym_4369⟩ := this
    obtain ⟨aux_sym_2730, aux_sym_5336, aux_sym_5555⟩ := ch.rat t ht
    rw [aux_sym_4369] at aux_sym_5555
    exact ⟨t, aux_sym_2730, aux_sym_5336, aux_sym_5555⟩
  · obtain ⟨x1, aux_sym_9368, aux_sym_9616⟩ := (l.fld_256 g r h_step_24355 T x).2.1 _ (y o ho)
    rw [aux_sym_1186]; exact Nat.find_min' ex ⟨h_step_24355, x1, by rw [aux_sym_9368]; exact y, aux_sym_9616⟩

theorem aux_eq_lem_11721 {M : ℕ} (𝒥 : AuxNs536 g r M) (T Δ : aux_sym_3628 (g + r)) (k : aux_sym_3063 g r M) :
    aux_decl_308 𝒥.η T Δ (inr (inl k)) = aux_decl_308 (F.aux_sym_138 (co M) 𝒥.c₀) T Δ k := rfl
theorem aux_eq_lem_12149 {M : ℕ} (𝒥 : AuxNs536 g r M) (T : aux_sym_3628 (g + r)) (k : aux_sym_3063 g r M) : 𝒥.η T (inr (inl k)) = F.aux_sym_138 (co M) 𝒥.c₀ T k := rfl
theorem complex_eq_lem_125 {G ω : ℕ} (aux_sym_2504 : AuxNs196 G ℂ) (Ξ : Fin ω → aux_sym_3628 G) : ∃ aux_sym_2745 : aux_sym_584 G ω → ℂ, ∀ ε i j,
    aux_sym_2745 (ε, none, (i, j)) = aux_sym_53 aux_sym_2504 1 0 (cond ε (inr i) (inl i)) j ∧
      ∀ s, aux_sym_2745 (ε, some s, (i, j)) = aux_sym_53 aux_sym_2504 0 (Ξ s) (cond ε (inr i) (inl i)) j :=
  ⟨fun e => e.2.1.elim (aux_sym_53 aux_sym_2504 1 0) (fun s => aux_sym_53 aux_sym_2504 0 (Ξ s)) (cond e.1 (inr e.2.2.1) (inl e.2.2.1)) e.2.2.2,
    fun _ _ _ => ⟨by simp only [Option.elim_none], fun _ => by simp only [Option.elim_some]⟩⟩
theorem eval_eq_of_complex_lem_15 {M ω : ℕ} (𝒥 : AuxNs536 g r M) (aux_sym_2745 : aux_sym_584 (g + r) ω → ℂ) {f : (aux_sym_3063 g r M → ℂ) → ℂ} (h : aux_sym_7729 𝒥.k₀ f) :
    ∃ Q, Over 𝒥.k₀ Q ∧ ∀ T, f (F.aux_sym_138 (co M) 𝒥.c₀ T) = eval (Sum.elim (𝒥.η T) aux_sym_2745) Q := by
  obtain ⟨P, o, e⟩ := h
  obtain ⟨Q, h_step_12336, aux_sym_1855⟩ := aux_sym_7729.ev o (e := fun (x : auxDef_2886 𝒥 ⊕ aux_sym_584 (g + r) ω → ℂ) k => x (inl (inr (inl k)))) fun k => aux_sym_7729.aux_sym_353 _
  refine ⟨Q, h_step_12336, fun T => ?_⟩
  rw [e, ← aux_sym_1855]
  simp only [Sum.elim_inl, aux_eq_lem_12149]
theorem aux_decl_441 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) (aux_sym_4787 : matrixComplexDerivDef_24) : complexDef_459 := by
  intro g r M c 𝒯 hg 𝔲 D hs 𝔮 hu 𝒮 aux_sym_5928 u S S1 aux_sym_7370 p hp
  obtain ⟨β, ρ, hρ, aux_sym_8407, aux_sym_6691⟩ := aux_sym_4787 g r M c 𝒯 hg 𝔲 D 𝔮 hu p hp
  generalize D.aux_sym_7125 p = z at β aux_sym_8407 aux_sym_6691 ⊢
  obtain ⟨B, hB⟩ := aux_sym_2176 l D hu S1 aux_sym_7370 hρ aux_sym_8407 aux_sym_6691
  have aux_sym_2081 := fun w hw => (hB w hw).1
  have aux_sym_8287 := fun w hw => (hB w hw).2.1
  clear aux_sym_8407 aux_sym_6691 β
  have z0 := Metric.mem_ball_self (x := (0 : Fin (z + u) → ℂ)) hρ
  obtain ⟨𝒥, h_step_6528, m0⟩ := aux_sym_5928 _ (aux_sym_8287 0 z0).1.1
  have t0 : Tendsto (fun s => Matrix.of (B s)) (𝓝 0) (𝓝[aux_sym_10858 g r] (Matrix.of (B 0))) :=
    tendsto_nhdsWithin_iff.2 ⟨(aux_sym_2081 0 z0).continuousAt,
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 hρ) fun s hs => (aux_sym_8287 s hs).1.1⟩
  obtain ⟨ρ', h_step_39170, hb⟩ := Metric.mem_nhds_iff.1 ((t0.eventually (𝒥.op _ m0).2.2.1).and (Metric.ball_mem_nhds 0 hρ))
  have h_step_49841 := Metric.mem_ball_self (x := (0 : Fin (z + u) → ℂ)) h_step_39170
  have con : IsConnected (Metric.ball (0 : Fin (z + u) → ℂ) ρ') := (convex_ball _ _).isConnected ⟨0, h_step_49841⟩
  have aux_sym_10896 := fun w (hw : w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ') => matrix_complex_of_eventually_lem_2 b.hB1 𝒥 (aux_sym_2081 w (hb hw).2)
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun s hs => (hb hs).1)
  obtain ⟨ω, aux_sym_2504, Ξ, ch, aux_sym_9071⟩ := det_complex_ne_zero_lem_9 l (B := fun s => Matrix.of (B s)) h_step_49841 fun w hw => (aux_sym_8287 w (hb hw).2).1
  obtain ⟨aux_sym_2745, hc⟩ := complex_eq_lem_125 aux_sym_2504 Ξ
  have := 𝒥.aux_sym_4293.1
  obtain ⟨w, hw, gen⟩ := k.fld_2914 _ _ ((fun P s => eval (Sum.elim (𝒥.η (Matrix.of (B s))) aux_sym_2745) P) '' {P | Over 𝒥.k₀ P})
    Metric.isOpen_ball con ((mvpoly_complex_of_subfield_lem_3 _ _).image _) (by
      rintro _ ⟨P, -, rfl⟩ s hs
      exact complex_analytic_of_mvpoly_lem_9 (fun i => by
        cases i with
        | inl i => simp only [Sum.elim_inl]; exact (aux_sym_10896 s hs i).1
        | inr i => simp only [Sum.elim_inr]; exact analyticAt_const) P)
  obtain ⟨t, aux_sym_2730, aux_sym_5336, aux_sym_3657⟩ := ch w hw
  obtain ⟨aux_sym_9003, aux_sym_6212, -⟩ := 𝒥.op _ (hb hw).1
  obtain ⟨Λ, l1, aux_sym_1247⟩ := linear_map_complex_eq_zero_of_finset_lem b.hB1 (b.aux_sym_9596 g r M c 𝒯 hg) aux_sym_9003 aux_sym_6212
  have aux_sym_4960 := matrix_complex_of_eventually_lem (aux_sym_2081 w (hb hw).2).differentiableAt
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun s hs => (𝒥.op _ (hb hs).1).1.1)
  obtain ⟨lam, hl⟩ := aux_lem_558.1 (Fintype.linearIndependent_iff.2 fun a e =>
    (hB w (hb hw).2).2.2.1 a (aux_sym_1247 _ (aux_sym_4960 a) ((aux_eq_lem_16126 _ Λ a).trans e)) :
      LinearIndependent ℂ fun j => Λ (Matrix.of (fderiv ℂ B w (Pi.single j 1))))
  have aux_sym_2765 := fun 𝒳 x1 aux_sym_9368 aux_sym_9616 => l.fld_2917 g r _ _ (fun s => Matrix.of (B s)) 𝒳 Metric.isOpen_ball con
    (fun i j s hs => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (aux_sym_2081 s (hb hs).2 : AnalyticAt ℂ (fun s i j => B s i j) s) i) j) x1 aux_sym_9368 (by rintro _ ⟨s, hs, rfl⟩; exact (𝒥.op _ (hb hs).1).1)
    ⟨w, hw, Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) aux_sym_9616⟩
  have pf : ∀ s ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ', ∀ f, aux_sym_7729 𝒥.k₀ f → f (F.aux_sym_138 (co M) 𝒥.c₀ (Matrix.of (B w))) = 0 →
      f (F.aux_sym_138 (co M) 𝒥.c₀ (Matrix.of (B s))) = 0 := fun s hs f hf h0 => by
    obtain ⟨Q, h_step_12336, aux_sym_1855⟩ := eval_eq_of_complex_lem_15 𝒥 aux_sym_2745 hf
    rw [aux_sym_1855] at h0 ⊢
    exact gen _ ⟨Q, h_step_12336, rfl⟩ h0 s hs
  have mu : ∀ s ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ', Matrix.of (B s) ∈ aux_sym_179 (aux_sym_2974 𝔲 (Matrix.of (B w))) (Matrix.of (B w)) := by
    obtain ⟨_, ⟨γ, hγ, rfl⟩, y⟩ := aux_sym_2765 ((fun γ : aux_sym_5458 (g + r) => aux_sym_47 γ.1 '' aux_sym_179 (aux_sym_2974 𝔲 (Matrix.of (B w))) (Matrix.of (B w))) ''
      (aux_sym_5353 g r M : Set _)) ((Set.to_countable _).image _)
      (by rintro _ ⟨γ, hγ, rfl⟩; exact (aux_sym_5864 G l D.symm (aux_sym_9218 l hγ) aux_sym_9003).1) fun s hs => by
        obtain ⟨γ, hγ, T', x1, aux_sym_9368⟩ := ((G.f.fld_2746 _ _ _ D.θ D.𝒯 _ _ _ _ D.model ‹D.Spec›).2.1 F.aux_sym_4014 inferInstance _ aux_sym_9003).1
          (⟨(𝒥.op _ (hb hs).1).1, fun f hf h0 => by
            obtain ⟨e, P, h1, h2, rfl⟩ := ((b.aux_sym_10487 g r M c 𝒯 hg 𝔲 D).2.1 F.aux_sym_4014).1 hf
            have := pf s hs _ ⟨P, fun m => 𝒥.aux_sym_4293.2 (h2 m), fun _ => rfl⟩ (by
              rw [aux_lem_31831, aux_lem_5346 h1]; exact mul_eq_zero_of_right _ h0)
            rw [aux_lem_31831, aux_lem_5346 h1] at this
            exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero (𝒥.op _ (hb hs).1).2.1))⟩ :
              Matrix.of (B s) ∈ D.aux_decl_367 F.aux_sym_4014 _)
        exact ⟨_, ⟨γ, hγ, rfl⟩, T', x1, aux_sym_9368.symm⟩
    exact fun s hs => (aux_sym_5864 G l D.symm (aux_sym_9218 l hγ) aux_sym_9003).2 (y ⟨w, hw, rfl⟩) (y ⟨s, hs, rfl⟩)
  obtain ⟨x, v1, v2, v3, aux_sym_5719⟩ : ∃ x : aux_sym_6058 𝒥 (z + u) ω → ℂ, (∀ k, x (inl k) = Sum.elim (𝒥.η (Matrix.of (B w))) aux_sym_2745 k) ∧
      (∀ j k, x (inr (inl (j, k))) = aux_decl_308 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w (Pi.single j 1))) k) ∧
      (∀ s, x (inr (inr (inl s))) = t s) ∧ ∀ j k, x (inr (inr (inr (j, k)))) = lam j k :=
    ⟨Sum.elim (Sum.elim (𝒥.η (Matrix.of (B w))) aux_sym_2745)
      (Sum.elim (fun e => aux_decl_308 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w (Pi.single e.1 1))) e.2)
        (Sum.elim t fun e => lam e.1 e.2)), by simp only [Sum.elim_inl, Sum.elim_inr, implies_true, and_self]⟩
  have el : ∀ ε i j, aux_sym_378 x ε i j = (aux_sym_1179 (Matrix.of (B w)) * aux_sym_2730) (cond ε (inr i) (inl i)) j := fun ε i j => by
    rw [aux_sym_3657, sum_lem_25]
    simp only [aux_sym_378, of_apply, v1, v3, Sum.elim_inr, (hc _ _ _).1, (hc _ _ _).2]
  have e1 : aux_sym_378 x true = aux_sym_2730 := by ext i j; exact (el _ i j).trans (aux_eq_lem_9103 _ _ i j).2
  have e2 : aux_sym_378 x false = Matrix.of (B w) * aux_sym_2730 := by ext i j; exact (el _ i j).trans (aux_eq_lem_9103 _ _ i j).1
  refine ⟨𝒥, h_step_6528, ω, aux_sym_9071 𝔮 p (hp.aux_sym_9307 l) fun s hs => hp.aux_lem_26489.2 (aux_sym_8287 s (hb hs).2).1, Matrix.of (B w), x,
    (aux_sym_8287 w (hb hw).2).1, (hb hw).1, (aux_sym_8287 w (hb hw).2).2, fun k => by rw [v1, Sum.elim_inl], by rw [e1, e2], by rwa [e1],
    fun P o h0 j => ?_, fun j => ⟨_, aux_sym_4960 _, v2 j⟩, fun i k => ?_, fun j j' => ?_, fun 𝒳 x1 aux_sym_9368 aux_sym_9616 => ?_⟩
  · rw [funext v1] at h0 ⊢
    have d1 := deriv_of_complex_lem_4 (x := fun t : ℂ => Sum.elim (𝒥.η (Matrix.of (B (w + t • Pi.single j 1)))) aux_sym_2745)
      (x' := Sum.elim (fun k => x (inr (inl (j, k)))) fun _ => 0) (t := 0) (fun i => by
        cases i with
        | inl i => simp only [Sum.elim_inl, v2]; exact (aux_sym_10896 w hw i).2 _
        | inr i => simp only [Sum.elim_inr]; exact hasDerivAt_const _ _) P
    have c : Tendsto (fun t : ℂ => w + t • (Pi.single j 1 : Fin (z + u) → ℂ)) (𝓝 0) (𝓝 w) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 w (by simp)
    have d2 := d1.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
      ((c.eventually (Metric.isOpen_ball.mem_nhds hw)).mono fun s hs => gen _ ⟨P, o, rfl⟩ h0 _ hs))
    simp only [zero_smul, add_zero] at d2
    exact d2
  · rw [v2, v1, aux_eq_lem_11721, (hB w (hb hw).2).2.2.2 i, complex_lem_276 l b.hB1 aux_sym_9003 _ (D.symm _ (S1 i)), Sum.elim_inl, aux_eq_lem_12149]
  · simp only [aux_sym_5719, v2, aux_eq_lem_11721, l1]; exact hl j j'
  · obtain ⟨X, aux_sym_2778, y2⟩ := aux_sym_2765 𝒳 x1 aux_sym_9368 fun s hs => aux_sym_9616 _ (𝒥.op _ (hb hs).1).1 (𝒥.op _ (hb hs).1).2.1 (pf s hs)
    refine ⟨X, aux_sym_2778, y2 ⟨w, hw, rfl⟩, fun h_step_24355 h_step_28263 aux_sym_9215 => ?_⟩
    obtain ⟨h_step_20990, h_step_31393, -⟩ := (l.fld_256 g r h_step_24355 _ h_step_28263).2.2.2.1 _ ((((l.fld_1691 g r).2.2 _ aux_sym_9003).2.2.2.2.2 𝔲 D.symm).1.aux_sym_9307 l)
    exact aux_sym_9071 _ _ h_step_20990 fun s hs => by rw [h_step_31393]; exact ⟨aux_sym_9215 (y2 ⟨s, hs, rfl⟩), mu s hs⟩
end aux_sym_2832
