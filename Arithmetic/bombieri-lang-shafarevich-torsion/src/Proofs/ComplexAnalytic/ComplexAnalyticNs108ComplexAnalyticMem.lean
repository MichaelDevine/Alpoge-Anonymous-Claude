import Proofs.PolynomialRings.ComplexAnalyticNs108NormLe1182
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)

theorem CoreArithmeticNs586.complex_analytic_mem_lem_6 {P : Set ℂ} (hP : P.Finite) (hn : P.Nonempty) {s t : ℂ} (h : CoreArithmeticNs586 P s t) :
    t ∈ ball s (infDist s P) := by
  have h0 := norm_le_lem_1182 hP hn h.1
  have h1 := h.2.2
  have h2 := min_le_left (infDist s P) (infDist t P)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  linarith

theorem complex_analytic_mem_lem_90 : IsComplexAnalyticEqPred154 := by
  intro _ prop_fld_68 uniq lift g d e _ _ h S Γ b o hc hH hP hn
  have hnot : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, p.1 ∉ polynomial_rings_eq_lem_776 h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, 0 < infDist p.1 (polynomial_rings_eq_lem_776 h b o) := fun p hp => norm_le_lem_1182 hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∃ β : ℂ → TensorLiouvilleUltraNs g e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (polynomial_rings_eq_lem_776 h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (polynomial_rings_eq_lem_776 h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift g d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P el r
  have coreArithmeticDef_224 : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ q, r p q → q ∈ matrix_linear_eventually_lem_124 S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.complex_analytic_mem_lem_6 hP hn)⟩
  have agree : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := coreArithmeticDef_224 p hp q hr
    uniq g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.complex_analytic_mem_lem_6 hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have IsMatrixSumEqPred2 : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).complex_analytic_mem_lem_6 hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ γ ∈ Γ, (p.1, IsAbsEqPred26 γ p.2) ∈ matrix_linear_eventually_lem_124 S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.schemes_curves_eq_lem_248 γ hγ _ hp.2⟩
  have matrix_linear_eq_lem_6810 : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ γ : IsMultiplicativeSpectrumPoint g,
      AnalyticOnNhd ℂ (fun t => IsAbsEqPred26 γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ t ht =>
    complex_analytic_prop_of_det_lem prop_fld_68 γ (h1 p hp t ht) (hH _ (h3 p hp t ht))
  have inv : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, IsAbsEqPred26 γ p.2)) (fun t => IsAbsEqPred26 γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    uniq g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn (matrix_linear_eq_lem_6810 p hp γ).continuousOn
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.schemes_curves_eq_lem_248 γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (IsAbsEqPred26 γ) (h2 p hp).symm))
  have ok : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, (el p).IsAnalyticLtPred := fun p hp =>
    ⟨hR p hp, fun t ht => analyticAt_fst.comp (h1 p hp t ht), fun t ht => hH _ (h3 p hp t ht)⟩
  refine ⟨fun p hp => ⟨⟨polynomial_rings_prop_of_norm_lem_10 hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨IsMatrixSumEqPred2 p hp q hr,
    ⟨ok p hp, ok q (coreArithmeticDef_224 p hp q hr), hr.1.2.2, ?_, fun t ht => congrArg Prod.fst (agree p hp q hr ht)⟩,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.complex_analytic_mem_lem_6 hP hn)).trans (congrArg (IsAbsEqPred26 γ) hr.2)⟩⟩,
    fun γ hγ => ⟨ok _ (st p hp γ hγ), ⟨hR p hp, fun t ht => analyticAt_fst.comp (matrix_linear_eq_lem_6810 p hp γ t ht),
      fun t ht => hH _ (hc.schemes_curves_eq_lem_248 γ hγ _ (h3 p hp t ht))⟩, ?_, ?_,
      fun t ht => congrArg Prod.fst (inv p hp γ hγ ht.1)⟩⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  · have := (lipschitz_infDist_pt P).dist_le_mul p.1 q.1
    rwa [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at this
  · show ‖p.1 - p.1‖ ≤ min (infDist p.1 P) (infDist p.1 P) / 10
    rw [sub_self, norm_zero, min_self]; exact div_nonneg infDist_nonneg (by norm_num)
  · show |infDist p.1 P - infDist p.1 P| ≤ ‖p.1 - p.1‖
    simp
  rintro A p q ⟨c, abs_eq_lem_1044⟩
  have hu : ∀ t, c t ∈ matrix_linear_eventually_lem_124 S b o Set.univ := fun t => ⟨trivial, (abs_eq_lem_1044 t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : matrix_linear_eq_lem_80 =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ matrix_linear_eventually_lem_124 S b o A ∧ y ∈ matrix_linear_eventually_lem_124 S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have matrix_linear_eq_lem_12938 : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    matrix_linear_eq_lem_12938.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  have complex_analytic_eq_lem_858 := polynomial_rings_prop_of_norm_lem_10 hP hn (hnot _ (hu s)) mvpoly_poly_eq_lem_1986.le
  have hr : r (c s) (c t) :=
    ⟨complex_analytic_eq_lem_858, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (complex_analytic_eq_lem_858.complex_analytic_mem_lem_6 hP hn), polynomial_rings_eq_lem_3516⟩ ⟨(hu t).2, polynomial_rings_eq_lem_4406⟩ rfl)⟩
  exact ⟨.single ⟨hr, abs_eq_lem_1044 s, abs_eq_lem_1044 t⟩, .single ⟨IsMatrixSumEqPred2 _ (hu s) _ hr, abs_eq_lem_1044 t, abs_eq_lem_1044 s⟩⟩

theorem complex_analytic_mem_lem_152 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) {g : ℕ} {e : Type} {q : TensorLiouvilleUltraNs g e} (hq : q.1 ∈ ArtinGaloisNs2080 g) : IsAbsEqPred26 1 q = q := by
  rw [IsAbsEqPred26, (core_arithmetic_eq_lem_9840 g).2.2.1 _ hq]
theorem complex_analytic_eq_lem_780 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) {g : ℕ} {e : Type} {q : TensorLiouvilleUltraNs g e} (hq : q.1 ∈ ArtinGaloisNs2080 g) (γ δ : IsMultiplicativeSpectrumPoint g) :
    IsAbsEqPred26 (γ * δ) q = IsAbsEqPred26 γ (IsAbsEqPred26 δ q) := by
  rw [IsAbsEqPred26, IsAbsEqPred26, IsAbsEqPred26, ((core_arithmetic_eq_lem_9840 g).2.2.2 δ _ hq).2.2.2 γ]

@[reducible] def mvpolyPolyDef_496 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (WittSubspaceNs134 g d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hc : AnalyticMvpolyPolyStruct h S Γ) (hH : IsComplexAnalyticMemPred16 S) (b o : d → ℂ) :
    MulAction Γ (matrix_linear_eventually_lem_124 S b o Set.univ) where
  smul γ x := ⟨(x.1.1, IsAbsEqPred26 γ.1 x.1.2), trivial, hc.schemes_curves_eq_lem_248 γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, IsAbsEqPred26 1 x.1.2) = x.1 by rw [complex_analytic_mem_lem_152 core_arithmetic_eq_lem_9840 (q := x.1.2) (hH _ x.2.2)])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, IsAbsEqPred26 (γ.1 * δ.1) x.1.2) = (x.1.1, IsAbsEqPred26 γ.1 (IsAbsEqPred26 δ.1 x.1.2)) by
    rw [complex_analytic_eq_lem_780 core_arithmetic_eq_lem_9840 (q := x.1.2) (hH _ x.2.2)])

theorem complex_analytic_eq_lem_212 : IsComplexAnalyticEqPred296 := by
  classical
  intro core_arithmetic_eq_lem_9840 complex_analytic_eq_lem_944 _ move ⟨C, two⟩ matrix_linear_le_lem_2338 complex_analytic_mem_lem_96
  refine ⟨6 * C + 10, fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY h_le_hyp_15186 hρ h_step_hyp_10712 ⟨q₀, hq₀⟩ hj => ?_⟩
  have IsNormLePred22 : ConvexMeasureNs1758 h S := ⟨fun p hp => (hc.mem p hp).1, complex_analytic_eq_lem_944 g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := complex_analytic_mem_lem_96 g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ matrix_linear_eventually_lem_124 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [matrix_linear_eventually_lem_124]
  let act := mvpolyPolyDef_496 core_arithmetic_eq_lem_9840 hc hH b o
  let el : matrix_linear_eventually_lem_124 S b o Set.univ → MatrixLinearNs2678 g := fun p => ⟨p.1.1, infDist p.1.1 (polynomial_rings_eq_lem_776 h b o), fun t => (σ p.1 t).1⟩
  let r : matrix_linear_eventually_lem_124 S b o Set.univ → matrix_linear_eventually_lem_124 S b o Set.univ → Prop := fun p q =>
    CoreArithmeticNs586 (polynomial_rings_eq_lem_776 h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : matrix_linear_eventually_lem_124 S b o Set.univ) s, CoreArithmeticNs908 (CoreArithmeticNs586 (polynomial_rings_eq_lem_776 h b o)) k x.1.1 s →
      ∃ y : matrix_linear_eventually_lem_124 S b o Set.univ, y.1.1 = s ∧ CoreArithmeticNs908 r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, combinatorics_graph_iff_lem_272.1 hs, combinatorics_graph_iff_lem_272.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := combinatorics_graph_iff_lem_448.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.complex_analytic_mem_lem_6 hP hn)⟩, rfl, combinatorics_graph_iff_lem_448.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, val_fld_5822, -, val_fld_5644⟩ := h_step_hyp_10712 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (matrix_linear_eventually_lem_124 S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : matrix_linear_eventually_lem_124 S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) val_fld_5822, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : matrix_linear_eventually_lem_124 S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := matrix_linear_le_lem_2338 Γ (matrix_linear_eventually_lem_124 S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ IsConvexMeasureLePred100 (polynomial_rings_eq_lem_776 h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_le_hyp_15186 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' IsNormLePred22 hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := val_fld_5644 q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨CoreArithmeticNs3954, G2⟩ := key
  have adj : ∀ x y, r x y → MatrixLinearNs42 (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, CoreArithmeticNs908 r k f₀ (γ • x) → CoreArithmeticNs908 MatrixLinearNs42 (k + 1) (el f₀) ((el x).map (complexAnalyticDef_36 γ.1)) :=
    fun k γ x a => combinatorics_graph_iff_lem_448.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (CoreArithmeticNs3954.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : TensorLiouvilleUltraNs g e => complexAnalyticDef_36 γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩

end MatrixLinearNs2372.ComplexAnalyticNs108
