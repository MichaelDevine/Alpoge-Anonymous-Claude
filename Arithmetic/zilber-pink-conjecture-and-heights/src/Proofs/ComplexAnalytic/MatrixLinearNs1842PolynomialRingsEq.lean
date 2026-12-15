import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalyticLe
import Proofs.ComplexAnalytic.MatrixLinearNs1842ExpNormLe
import Proofs.MatrixLinear.MatrixLinearNs1842ContEq248
import Proofs.ArtinGalois.MatrixLinearNs1842ArtinGaloisExists
import Proofs.PolynomialRings.NArtinGaloisNs42
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
open MvPolynomial (eval)

theorem polynomial_rings_eq_lem_402 (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (complex_analytic_eq_lem_944 : MatrixLinearNs1428.IsMvpolyPolyAbsNeZeroPred4) (uniq : IsMvpolyPolyContMemPred) (artin_galois_eq_lem_6632 : ComplexAnalyticNs108.IsCoreArithmeticExistsPred514) (move : PolynomialRingsStruct36) (two : IsExpNcardExistsPred2) (matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred296) (ch : PolynomialRingsMapsNs)
    (R₀ : ℕ) (hR₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀) : ∃ C : ℕ, C ≤ CoreArithmeticNs1418.E 2 R₀ ∧ ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
    (S : Set (WittSubspaceNs134 G d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)) (b o : d → ℂ) (ρ Y R : ℝ) (f : complexAnalyticDef_90 G → complexAnalyticDef_90 G') (π : Γ →* IsMultiplicativeSpectrumPoint G'),
    AnalyticMvpolyPolyStruct h S Γ → MvpolyPolyStruct310 S Γ f π R → ‖b‖ + Real.exp (C * Y ^ 3) * ‖o‖ ≤ R → (polynomial_rings_eq_lem_776 h b o).Finite → (polynomial_rings_eq_lem_776 h b o).Nonempty →
    IsMvpolyPolyNormEqZeroPred (polynomial_rings_eq_lem_776 h b o) ρ → 1 ≤ Y → ((polynomial_rings_eq_lem_776 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → IsCardExistsPred20 Y S Γ → (∃ q, (b, q) ∈ S) →
    (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, q) (0, q')) →
    ∃ (σ : ℂ → TensorLiouvilleUltraNs G e) (a : MatrixLinearNs2678 G') (k : ℕ), a.IsAnalyticLtPred ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
      (∀ t, a.β t = f (σ t).1) ∧ (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ R) ∧
      Submonoid.closure {γ : Γ | CoreArithmeticNs908 MatrixLinearNs42 k a (a.map (complexAnalyticDef_36 (π γ)))} = ⊤ ∧
      ∀ q, (b, q) ∈ S → ∃ γ : Γ, ∃ a', CoreArithmeticNs908 MatrixLinearNs42 k a a' ∧ a'.β a'.c = complexAnalyticDef_36 (π γ) (f q.1) := by
  classical
  obtain ⟨C, k₁, two⟩ := two R₀ hR₀
  refine ⟨6 * C + 11, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 1) k₁)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hR₀ ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun G G' d e _ _ h S Γ b o ρ Y R f π hc hf hR hP hn hsep hY h_le_hyp_15186 hρ h_step_hyp_10712 ⟨q₀, hq₀⟩ hj => ?_⟩
  clear k₁ hR₀
  have IsNormLePred22 : ComplexAnalyticNs108.ConvexMeasureNs1758 h S := ⟨fun p hp => (hc.mem p hp).1, complex_analytic_eq_lem_944 G d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := complex_analytic_prop_lem_68 h_step_hyp_16924 hc uniq artin_galois_eq_lem_6632 b o hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ matrix_linear_eventually_lem_124 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [matrix_linear_eventually_lem_124]
  let act := complexAnalyticDef_146 h_step_hyp_16924 hc b o
  let el : matrix_linear_eventually_lem_124 S b o Set.univ → MatrixLinearNs2678 G' := fun p => ⟨p.1.1, infDist p.1.1 (polynomial_rings_eq_lem_776 h b o), fun t => f (σ p.1 t).1⟩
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
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 + Y ≤ (6 * C + 11) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    have polynomial_rings_le_lem_1128 : Y ≤ Y ^ 3 := le_self_pow₀ hY three_ne_zero
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨CoreArithmeticNs3954, G2⟩ := key
  push_cast at hR ⊢
  let N : ℂ → ℝ := fun t => ‖t‖ + infDist t (polynomial_rings_eq_lem_776 h b o)
  have hM : 2 ^ K * Real.exp Y ≤ Real.exp ((6 * C + 11) * Y ^ 3) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (K : ℝ) + Y ≤ _ by linarith))
    rw [Real.exp_add, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have MatrixLinearNs996 : N 0 ≤ Real.exp Y := by
    obtain ⟨p, hp⟩ := hn
    have a1 := infDist_le_dist_of_mem (x := 0) hp
    rw [dist_comm, dist_zero_right] at a1
    have a2 : 1 / ρ ≤ Real.exp Y := by
      rw [div_le_iff₀ hsep.1]
      have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    simp only [N, norm_zero]
    linarith [(hsep.2.2.1 p hp).2]
  have nb : ∀ s, N s ≤ 2 ^ K * Real.exp Y → ∀ t ∈ ball s (infDist s (polynomial_rings_eq_lem_776 h b o)), ‖b + t • o‖ ≤ R := by
    intro s hs t ht
    rw [mem_ball, dist_eq_norm] at ht
    refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul]
    gcongr
    have := norm_sub_norm_le t s
    simp only [N] at hs
    linarith
  have ok : ∀ x : matrix_linear_eventually_lem_124 S b o Set.univ, N x.1.1 ≤ 2 ^ K * Real.exp Y → (el x).IsAnalyticLtPred := fun x hx =>
    ⟨norm_le_lem_1182 hP hn (H1 _ x.2).1.1.1, hf.matrix_linear_eq_lem_6810.comp (analytic_eq_lem_42 (H1 _ x.2).2.2.2.1) (Set.mapsTo_univ _ _),
      fun t ht => hf.mem _ ((H1 _ x.2).2.1 t ht) (nb _ hx t ht)⟩
  have up : ∀ k ≤ K, (2 : ℝ) ^ k * Real.exp Y ≤ 2 ^ K * Real.exp Y := fun k hk => by gcongr; exact one_le_two
  have chain : ∀ k ≤ K, ∀ y, CoreArithmeticNs908 r k f₀ y → N y.1.1 ≤ 2 ^ k * Real.exp Y ∧ CoreArithmeticNs908 MatrixLinearNs42 k (el f₀) (el y) := by
    intro k
    induction k with
    | zero => intro _ y hy; rw [← combinatorics_graph_iff_lem_272.1 hy]; exact ⟨by simpa using MatrixLinearNs996, combinatorics_graph_iff_lem_272.2 rfl⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨x, a1, a2⟩ := combinatorics_graph_iff_lem_448.1 hy
      obtain ⟨a3, polynomial_rings_le_lem_1128⟩ := ih (by omega) x a1
      have polynomial_rings_le_lem_1056 := (lipschitz_infDist_pt (polynomial_rings_eq_lem_776 h b o)).dist_le_mul x.1.1 y.1.1
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at polynomial_rings_le_lem_1056
      have polynomial_rings_exists_lem_148 : N y.1.1 ≤ 2 ^ (k + 1) * Real.exp Y := by
        have mvpoly_poly_eq_lem_1986 := a2.1.2.2
        have polynomial_rings_eq_lem_4406 := min_le_left (infDist x.1.1 (polynomial_rings_eq_lem_776 h b o)) (infDist y.1.1 (polynomial_rings_eq_lem_776 h b o))
        have polynomial_rings_eq_lem_3516 := norm_sub_norm_le y.1.1 x.1.1
        rw [norm_sub_rev] at polynomial_rings_eq_lem_3516
        have polynomial_rings_exists_lem_690 : 0 ≤ infDist x.1.1 (polynomial_rings_eq_lem_776 h b o) := infDist_nonneg
        simp only [N] at a3 ⊢
        rw [pow_succ]
        linarith [(abs_le.1 polynomial_rings_le_lem_1056).1, norm_nonneg x.1.1]
      exact ⟨polynomial_rings_exists_lem_148, combinatorics_graph_iff_lem_448.2 ⟨_, polynomial_rings_le_lem_1128, ok x (a3.trans (up k (by omega))), ok y (polynomial_rings_exists_lem_148.trans (up _ hk)), a2.1.2.2, polynomial_rings_le_lem_1056,
        fun t ht => congrArg (fun q : TensorLiouvilleUltraNs G e => f q.1) (((H1 _ x.2).2.2.1 _ a2).2.1 ht)⟩⟩
  have last : ∀ (γ : Γ) x, CoreArithmeticNs908 r K f₀ (γ • x) → CoreArithmeticNs908 MatrixLinearNs42 (K + 1) (el f₀) ((el x).map (complexAnalyticDef_36 (π γ))) := by
    intro γ x a
    obtain ⟨a1, a2⟩ := chain K le_rfl _ a
    refine combinatorics_graph_iff_lem_448.2 ⟨_, a2, (ch G' 0 _ (ok _ a1)).2.1 _ rfl rfl fun t ht => ?_⟩
    have a3 := hf.zmod_eq_lem_226 γ _ ((H1 _ x.2).2.1 t ht)
    have polynomial_rings_le_lem_1128 : σ (x.1.1, IsAbsEqPred26 γ.1 x.1.2) t = IsAbsEqPred26 γ.1 (σ x.1 t) := (H1 _ x.2).2.2.2.2 γ.1 γ.2 ht
    show f (σ (x.1.1, IsAbsEqPred26 γ.1 x.1.2) t).1 = complexAnalyticDef_36 (π γ) (f (σ x.1 t).1)
    rw [polynomial_rings_le_lem_1128]
    exact a3
  have WittSubspaceWeightNs10 : N f₀.1.1 ≤ 2 ^ K * Real.exp Y := MatrixLinearNs996.trans (by simpa using up 0 (Nat.zero_le _))
  refine ⟨σ f₀.1, el f₀, K + 1, ok _ WittSubspaceWeightNs10, rfl, ?_, ?_, fun _ => rfl,
    fun t ht => ⟨(H1 _ f₀.2).2.1 t ht, nb _ WittSubspaceWeightNs10 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; linarith
  · exact eq_top_iff.2 (CoreArithmeticNs3954.symm.le.trans (Submonoid.closure_mono fun γ hγ => last γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ, _, last γ _ a, congrArg (fun x : TensorLiouvilleUltraNs G e => complexAnalyticDef_36 (π γ) (f x.1)) (H1 _ ((fib _).2 hq)).1.2⟩

theorem complex_analytic_prop_lem_76 (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (core_arithmetic_eq_lem_7086 : MatrixLinearNs1428.MatrixZmodStruct) (complex_analytic_eq_lem_944 : MatrixLinearNs1428.IsMvpolyPolyAbsNeZeroPred4) (analytic_eq_lem_38 : MatrixLinearNs1428.IsMvpolyPolyAnalyticExistsPred2) (uniq : IsMvpolyPolyContMemPred) (artin_galois_eq_lem_6632 : ComplexAnalyticNs108.IsCoreArithmeticExistsPred514)
    (move : PolynomialRingsStruct36) (two : IsExpNcardExistsPred2) (matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred296) (h_step_hyp_28986 : MvpolyPolyStruct50) (h_step_hyp_27110 : MvpolyPolyAbsStruct36) (h_step_hyp_16652 : MvpolyPolyContStruct6) (matrix_linear_eq_lem_2406 : IsNormMemPred2) (matrix_linear_le_lem_506 : IsComplexAnalyticExistsPred14) (ch : PolynomialRingsMapsNs)
    (ind : ComplexAnalyticStruct) (bp : IsMvpolyPolyExistsPred212) : IsMvpolyPolyExpExistsPred10 := by
  classical
  intro R₀ hR₀
  obtain ⟨c₁, k₁, bp⟩ := bp R₀ hR₀
  obtain ⟨C, k₂, short⟩ := polynomial_rings_eq_lem_402 h_step_hyp_16924 complex_analytic_eq_lem_944 uniq artin_galois_eq_lem_6632 move two matrix_linear_le_lem_2338 ch R₀ hR₀
  obtain ⟨c, k₃, hc⟩ := complex_analytic_le_lem_26 c₁ C 0
  refine ⟨c, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 2) k₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 2) k₂)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hR₀ ?_)
    rw [k₃]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun G G' d e _ _ X h S Γ f π hX log_height_finrank_log_le_lem_8 hz hS hcon hO hf => ?_⟩
  clear k₁ k₂ k₃ hR₀
  obtain ⟨n1, -⟩ := hc X hX
  obtain ⟨r, ε, a, o, D, hr, hε, coeff_ne_zero_of_val_lem, hD, ho, hfin, hnon, hcard, hsep, log_height_finrank_le_lem_62⟩ :=
    bp d h X hX log_height_finrank_log_le_lem_8 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := coeff_ne_zero_of_val_lem a (mem_ball_self hε) I analytic_mem_lem_2
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_le_hyp_11368 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have h_step_hyp_39882 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have val_fld_1626 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  generalize X ^ (c₁ + 1) = Y at hXY h_le_hyp_11368 h_step_hyp_39882 val_fld_1626 n1
  generalize X ^ c = W at n1 hf ⊢
  have nb : ‖convex_measure_eq_lem_4730 r a I‖ ≤ Real.exp Y := by
    have := exp_norm_le_lem_10 (log_height_finrank_le_lem_62 0 1 one_pos zero_le_one)
    simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, Nat.cast_one, Real.log_one] at this
    exact this.trans (Real.exp_le_exp.2 h_le_hyp_11368)
  have no : ‖o‖ ≤ 2 * Real.exp Y := by
    have := exp_norm_le_lem_10 (log_height_finrank_le_lem_62 1 1 one_pos le_rfl)
    simp only [Nat.cast_one, div_one, one_smul, add_zero, Real.log_one] at this
    have a1 := norm_sub_le (convex_measure_eq_lem_4730 r a I + o) (convex_measure_eq_lem_4730 r a I)
    rw [add_sub_cancel_left] at a1
    linarith [Real.exp_le_exp.2 h_le_hyp_11368]
  have core_arithmetic_le_lem_1694 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have y2 : 1 ≤ Real.exp (C * Y ^ 3) := Real.one_le_exp val_fld_1626
  have h_val_hyp_172 : 3 * (Real.exp (C * Y ^ 3) * Real.exp Y) ≤ Real.exp W := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 2 + (C * Y ^ 3 + Y) ≤ W by linarith))
    rw [Real.exp_add, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have IsWittSubspaceLtPred50 : Real.exp Y ≤ Real.exp (C * Y ^ 3) * Real.exp Y := le_mul_of_one_le_left (by linarith) y2
  have h_eventually_hyp_96 : ‖convex_measure_eq_lem_4730 r a I‖ + 1 ≤ Real.exp W := by linarith
  obtain ⟨σ, a₀, k, h_step_hyp_7150, hc0, hR, hk, h_step_hyp_18782, h_step_hyp_45128, hgen, hrep⟩ := short _ _ _ e _ S Γ _ o _ Y _ f π hS hf
    (by nlinarith [mul_le_mul_of_nonneg_left no (zero_le_one.trans y2)]) hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_le_hyp_11368))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (core_arithmetic_eq_lem_7086 _ _ e _ S Γ hS hcon.nonempty _ hb)
    (complex_analytic_prop_of_mvpoly_poly_lem_18 h_step_hyp_16924 hS complex_analytic_eq_lem_944 h_step_hyp_28986 h_step_hyp_27110 h_step_hyp_16652 hcon.isPreconnected hD ho)
  have h_le_hyp_2840 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have prop_fld_1940 := (exp_le_lem_650 k 0 W (by linarith) (by simp; linarith)).1
  have h₀ : a₀.β 0 ∈ ArtinGaloisNs2080 G' := h_step_hyp_7150.2.2 (by rw [hc0]; exact mem_ball_self h_step_hyp_7150.1)
  obtain ⟨ε', hε', h_step_hyp_47996⟩ := lin_indep_submodule_exists_lem_2 h_step_hyp_16924 hS matrix_linear_eq_lem_2406 hf hb h_eventually_hyp_96
  obtain ⟨y, hy, hind⟩ := ind d a (min ε (min ε' 1)) (lt_min hε (lt_min hε' one_pos))
  have h_eq_hyp_4602 := coeff_ne_zero_of_val_lem y (ball_subset_ball (min_le_left _ _) hy)
  have hya : dist y a < min ε' 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : convex_measure_eq_lem_4730 r y I ∈ ball (convex_measure_eq_lem_4730 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_left _ _))
  have h_mem_hyp_3566 : ∀ u ∈ MatrixLinearNs4, ‖convex_measure_eq_lem_4730 r y u‖ ≤ Real.exp W := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos W).le).2 ?_
    rintro (_ | i)
    · have a1 : ‖(r : ℂ) * ex I‖ ≤ Real.exp Y := (norm_le_pi_norm (convex_measure_eq_lem_4730 r a I) none).trans nb
      show ‖(r : ℂ) * ex u‖ ≤ _
      rw [norm_mul, exp_norm_eq_lem_4, Complex.norm_real, Real.norm_of_nonneg hr.le] at a1 ⊢
      have hu' : 0 < u.im := hu
      have a2 : Real.exp (-(2 * Real.pi * u.im)) ≤ Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8 := by
        rw [← Real.exp_add, I_im]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, Real.pi_pos])
      calc _ ≤ r * (Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8) := by gcongr
        _ ≤ Real.exp Y * Real.exp 8 := by rw [← mul_assoc]; gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · have a1 : ‖a i‖ ≤ ‖convex_measure_eq_lem_4730 r a I‖ := norm_le_pi_norm (convex_measure_eq_lem_4730 r a I) (some i)
      have a2 := (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_right _ _))
      rw [dist_eq_norm] at a2
      show ‖y i‖ ≤ _
      linarith [norm_sub_norm_le (y i) (a i)]
  obtain ⟨h_finrank_le_hyp_52, h_step_hyp_47926⟩ := polynomial_rings_prop_lem_342 h_step_hyp_16924 analytic_eq_lem_38 uniq hS hO h_eq_hyp_4602
  obtain ⟨T₀, hT₀, hTS, h_step_hyp_50610⟩ := hO (convex_measure_eq_lem_4730 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, MatrixLinearNs118 S r y β ∧ β I = IsAbsEqPred26 γ (T₀.equivFin.symm i).1 ∧
      ∀ (G'' : ℕ) (F : complexAnalyticDef_90 G' → complexAnalyticDef_90 G''), AnalyticOnNhd ℂ F (ArtinGaloisNs2080 G') → Set.MapsTo F (ArtinGaloisNs2080 G') (ArtinGaloisNs2080 G'') →
        Eqv (Real.exp W) (sym (F (a₀.β 0))) (sym (F (f (β I).1))) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', matrix_linear_eq_lem_9940⟩ := h_step_hyp_47996 _ hyb _ hq
    obtain ⟨γ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_finrank_le_hyp_52 I analytic_mem_lem_2 _ (hS.schemes_curves_eq_lem_248 γ.1 γ.2 _ hq)
    refine ⟨β, γ.1, γ.2, hβ, e1, fun G'' F hF hF' => ?_⟩
    obtain ⟨_, -, E2⟩ := matrix_linear_le_lem_506 G''
    have m1 : f (IsAbsEqPred26 γ.1 q').1 ∈ ArtinGaloisNs2080 G' :=
      hf.mem (convex_measure_eq_lem_4730 r a I, IsAbsEqPred26 γ.1 q') (hS.schemes_curves_eq_lem_248 γ.1 γ.2 _ hq') (show ‖convex_measure_eq_lem_4730 r a I‖ ≤ _ by linarith)
    have log_sum_prod_exists_lem : f (β I).1 ∈ ArtinGaloisNs2080 G' := hf.mem _ (hβ.2 I analytic_mem_lem_2) (h_mem_hyp_3566 I analytic_mem_lem_2)
    obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := ((ch _ k a₀ h_step_hyp_7150).1 a' hst).2.2 G'' F hF hF'
    have e2 : Eqv (2 ^ k) (sym (F (a₀.β a₀.c))) (sym (F (a'.β a'.c))) := ((ch _ k _ matrix_linear_le_lem_2040).1 _ polynomial_rings_le_lem_1078).2.1
    have core_arithmetic_eq_lem_18972 : f (IsAbsEqPred26 γ.1 q').1 = complexAnalyticDef_36 (π γ) (f q'.1) := hf.zmod_eq_lem_226 γ (convex_measure_eq_lem_4730 r a I, q') hq'
    rw [hc0, e0, ← core_arithmetic_eq_lem_18972] at e2
    have matrix_linear_eq_lem_662 := matrix_linear_eq_lem_9940 γ.1 γ.2 G'' F hF hF'
    rw [← e1] at matrix_linear_eq_lem_662
    have matrix_linear_eq_lem_8308 := (((E2 _ (hF' h₀)).2.2.2 _ (hF' m1)).2 _ h_le_hyp_2840 e2).2.2.1 3 _ zero_le_three matrix_linear_eq_lem_662
    exact (((E2 _ (hF' h₀)).2.2.2 _ (hF' log_sum_prod_exists_lem)).2 _ (by linarith) matrix_linear_eq_lem_8308).2.1 _ prop_fld_1940
  choose β γ hγ hβ h_ideal_mem_hyp_56 h_step_hyp_9710 using h1
  have h2 := fun i => (h_step_hyp_47926 _ (hβ i)).2
  choose convex_measure_exists_lem_240 T hT hp0 hpX hper using h2
  refine ⟨r, y, T₀.card, β, convex_measure_exists_lem_240, fun i => ⟨T i, hT i⟩, _, _, o, σ, a₀, k,
    ⟨hind, hr, h_eq_hyp_4602, hT₀, hβ, fun β' hβ' => ?_, h_finrank_le_hyp_52, fun i => ⟨hp0 i, hpX i, hper i⟩⟩, h_mem_hyp_3566, by linarith, h_step_hyp_7150, hc0,
    le_trans (Real.exp_le_exp.2 (by linarith)) hR, h_step_hyp_18782, h_step_hyp_45128,
    fun m Q hQ hm => witt_subspace_prop_lem_1006 (log_height_finrank_le_lem_62 m Q hQ hm) (by linarith), hgen, by linarith, fun _ h => h, h_step_hyp_9710⟩
  have hq := hβ'.2 I analytic_mem_lem_2
  obtain ⟨δ, hδ, hmem⟩ := h_step_hyp_50610 _ hq
  refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
    (h_step_hyp_47926 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
  rw [h_ideal_mem_hyp_56, Equiv.symm_apply_apply, ← complex_analytic_eq_lem_104 h_step_hyp_16924 hS _ hδ hq, analytic_exists_lem h_step_hyp_16924 hS (Γ.mul_mem (hγ _) hδ) hq]

open MatrixLinearNs2372.CoreArithmeticNs3844
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840 (sum_mem_lem_1990 MatrixLinearStruct178 IsSubmoduleExpExistsPred)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem complex_analytic_eq_lem_770 {g r R₀ : ℕ} (hR₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hg : g ≤ R₀) (hr : r ≤ R₀) : ArtinGaloisNs1316 (g + g + (r + r)) (CoreArithmeticNs1418.E 1 R₀) :=
  ⟨hR₀.E 1, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hg)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hr)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hg)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hr)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done))⟩

set_option maxHeartbeats 1000000 in
theorem complex_analytic_eq_lem_924 (en : IsPolynomialRingsExistsPred302) (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (cont_sum_eq_lem_2 : IsComplexAnalyticExistsPred12) (matrix_det_le_of_cont_lem : MatrixLinearNs1428.IsComplexAnalyticExistsPred48) (ht : IsComplexAnalyticExistsPred28)
    (linear_recurrence_eq_lem_844 : MatrixLinearNs1428.MatrixLinearNs2844) (mon : MatrixLinearNs1428.IsMatrixLinearNeZeroPred52) (val_fld_2452 : MatrixLinearNs1428.IsComplexAnalyticIffPred10) (matrix_linear_le_lem_506 : IsComplexAnalyticExistsPred14) (ch : PolynomialRingsMapsNs) (prod_eq_lem_506 : IsAnalyticExistsPred10) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6)
    (val_fld_146 : IsMatrixLinearIffPred48) (complex_analytic_prop_lem_84 : IsMvpolyPolyExpExistsPred10) (h_step_hyp_55196 : IsMvpolyPolyExpExistsPred) (mvpolyPolySuppDef_90 : IsSubmoduleExpExistsPred) : IsMvpolyPolyCardExistsPred16 := by
  intro g r c₀ d _ R₀ hR₀ hg₀ hr₀ k₀ _
  have hF₀ := complex_analytic_eq_lem_770 hR₀ hg₀ hr₀
  obtain ⟨c₁, k₁, complex_analytic_prop_lem_84⟩ := complex_analytic_prop_lem_84 R₀ hR₀
  obtain ⟨c₂, k₂, g2⟩ := N.abs_le_lem_2334 l1 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 g r _ (hF₀.mono (by omega))
  obtain ⟨c₃, k₃, coreArithmeticDef_2204⟩ := N.abs_le_lem_2334 l1 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 (g + g) (r + r) _ hF₀
  obtain ⟨c₄, k₄, mvpolyPolySuppDef_90⟩ := mvpolyPolySuppDef_90 (g + g) (r + r) c₀ _ hF₀ (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 k₀)
  obtain ⟨C, h_le_hyp_6352, hC, matrixLinearDef_962⟩ := N.polynomial_rings_le_lem_1668 sqrtNormIntegralDef en (g + r) _ (hF₀.mono (by omega))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_6352
  obtain ⟨c, h_step_hyp_1334, hc⟩ := N.polynomial_rings_le_lem_986 c₀ c₁ (c₂ + c₃ + 1) c₄ C (CoreArithmeticNs1418.E 31 R₀) (hR₀.E 31) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 31 k₀) (CoreArithmeticNs1418.up k₁) (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 2) (matrixDef_724 k₂))
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 2) (matrixDef_724 k₃))
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hR₀ ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done))
    (CoreArithmeticNs1418.up (matrixDef_724 k₄)) (zero_le_one.trans hC) (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 h_le_hyp_6352)
  refine ⟨c, CoreArithmeticNs1418.up (matrixDef_724 h_step_hyp_1334), fun X e _ h S Γ ρ hX hz IsNormLePred22 => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ h_le_hyp_6352 h_step_hyp_1334 hF₀ hg₀ hr₀ hR₀
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨⟨π, hF⟩, ⟨π₂, hπ₂, hF₂⟩, h_step_hyp_18768⟩ := polynomial_rings_exists_lem_196 IsNormLePred22 sqrtNormIntegralDef core_arithmetic_le_lem_6338 core_arithmetic_eq_lem_9840 prop_fld_68 h_step_hyp_16924 cont_sum_eq_lem_2 matrix_det_le_of_cont_lem ht linear_recurrence_eq_lem_844 mon val_fld_2452 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_146 h_step_hyp_55196
  have hW : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
  obtain ⟨lam, val_fld_4140⟩ : ∃ lam : ℝ, lam = X * X ^ c₁ := ⟨_, rfl⟩
  have mvpoly_poly_ideal_exists_lem_42 := fun p (hp : p ∈ S) => polynomial_rings_prop_of_exp_norm_lem IsNormLePred22 abelian_heights_eq_lem_2914 val_fld_146 hp hW
  obtain ⟨s, y, n, β, convex_measure_exists_lem_240, T, A, b, o, σ, a, k, P0, h_mem_hyp_3566, h_le_hyp_4652, h_step_hyp_7150, hc0, hR, h_step_hyp_18782, h_step_hyp_45128, log_height_finrank_le_lem_62, hgen, hk, hch, hE⟩ :=
    complex_analytic_prop_lem_84 _ _ d e X h S Γ (zmodDef_72 (g := g + g) (r := r + r) (lam + 1)) Γ.subtype hX' IsNormLePred22.size hz IsNormLePred22.polynomial_rings_iff_lem_290 IsNormLePred22.conn IsNormLePred22.val_fld_2222
      ⟨fun _ _ => analyticAt_id.add analyticAt_const, fun p hp h2 => show sym _ ∈ absDef_314 _ by
        rw [mvpoly_poly_eq_lem_1154, val_fld_4140]; exact convex_measure_lt_lem_304 (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).1 (matrix_linear_eq_lem_3258 (mvpoly_poly_ideal_exists_lem_42 p hp h2).1), fun γ p hp => by
        show _ = mvpolyPolySuppDef_10 (arithmeticAction γ.1.1 (sym (zmodDef_72 (g := g + g) (r := r + r) (lam + 1) p.2.1)))
        rw [mvpoly_poly_eq_lem_1154, up, (matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 (polynomial_rings_eq_lem_5176 IsNormLePred22 val_fld_146 γ) (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).1).2.2 _ (matrix_linear_eq_lem_5962 _)]
        rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = _ := ⟨_, rfl⟩
  replace hc := hc X Y hX' hY
  rw [← val_fld_4140] at mvpoly_poly_ideal_exists_lem_42 hY
  have convexMeasureDef_642 : 0 ≤ lam := by rw [val_fld_4140]; positivity
  clear val_fld_4140
  generalize (X : ℝ) ^ c₁ = W at *
  have v0 : 0 ≤ (X + W) ^ c₀ := by positivity
  obtain ⟨V₀, hV⟩ : ∃ V₀ : ℝ, V₀ = (X + W) ^ c₀ + lam + 1 := ⟨_, rfl⟩
  rw [← hV] at hY
  push_cast at hY
  have v2 : 0 ≤ c₂ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have v3 : 0 ≤ c₃ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have sumDef_200 : 0 ≤ Y ^ c₄ := pow_nonneg (by linarith) _
  have polynomial_rings_eq_lem_4406 : 2 ≤ Real.exp V₀ := by linarith [Real.add_one_le_exp V₀]
  have matrixLinearDef_486 : |lam + 1| ≤ Real.exp V₀ := by rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp V₀]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (W + 2 * X + 2) := ⟨_, rfl⟩
  have linear_recurrence_eq_lem_486 : 1 ≤ K := hK ▸ Real.one_le_exp (by linarith)
  have linear_recurrence_eq_lem_476 : 0 ≤ K := by linarith
  have linear_recurrence_eq_lem_500 : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_486
  have h_le_hyp_4686 : 1 ≤ K * K * (K * K) := one_le_mul_of_one_le_of_one_le linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_500
  have core_arithmetic_exists_lem_766 : Real.exp W ≤ K := hK ▸ Real.exp_le_exp.2 (by linarith)
  have fin : C * Real.exp V₀ ^ c₂ * (K * K * (K * K)) ≤ 2 ^ X ^ c := by
    refine le_trans ?_ (sum_eq_lem_1124 (t := C + c₂ * V₀ + 4 * (W + 2 * X + 2)) (by push_cast; linarith))
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, hK, ← Real.exp_add, ← Real.exp_add]
    gcongr
    · linarith [Real.add_one_le_exp C]
    · linarith
  let F : Bool → complexAnalyticDef_90 (SchemesCurvesNs400 g r) → complexAnalyticDef_90 (g + r) := fun j v => core_arithmetic_eq_lem_2602 (primeDef_258 j) (zmodDef_72 (g := g + g) (r := r + r) (lam + 1) v)
  have sF : ∀ j v, sym (F j v) = up (lam + 1) (norm_abs_exists_lem_4 j v) := fun j v => by
    simp only [F]; rw [matrix_linear_eq_lem_1142, mvpoly_poly_eq_lem_1154, matrix_linear_eq_lem_8234]; rfl
  have cF : ∀ j v, F j v = mvpolyPolySuppDef_10 (up (lam + 1) (norm_abs_exists_lem_4 j v)) := fun j v => by rw [← sF, ((core_arithmetic_eq_lem_9840 _).2.1 _).1]
  have polynomial_rings_le_lem_80 : ∀ j v, AnalyticAt ℂ (F j) v := fun j v => (cont_eq_lem_360 _ _).comp (analyticAt_id.add analyticAt_const)
  have mF : ∀ p ∈ S, ‖p.1‖ ≤ Real.exp W → ∀ j, up (lam + 1) (norm_abs_exists_lem_4 j p.2.1) ∈ absDef_314 (g + r) := fun p hp h2 j =>
    convex_measure_lt_lem_304 (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp j) (matrix_linear_eq_lem_3258 ((mvpoly_poly_ideal_exists_lem_42 p hp h2).2 j))
  have IsArtinGaloisLtPred82 : ∀ p ∈ S, ∀ (γ : Γ) j, up (lam + 1) (norm_abs_exists_lem_4 j (complexAnalyticDef_36 γ.1 p.2.1)) = arithmeticAction (ρ j γ).1 (up (lam + 1) (norm_abs_exists_lem_4 j p.2.1)) :=
    fun p hp γ j => by
      rw [polynomial_rings_eq_lem_2846 IsNormLePred22 h_step_hyp_16924 val_fld_146 γ hp, up, up, (matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 ((IsNormLePred22.grp γ).2.2 j) (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp j)).2.2 _ (matrix_linear_eq_lem_5962 _)]
  have h_eq_hyp_2298 : ∀ i, ∀ u ∈ MatrixLinearNs4, (convex_measure_eq_lem_4730 s y u, β i u) ∈ S := fun i => (P0.matrix_linear_le_of_matrix_lem_2 i).2
  have hM := fun i j => prod_eq_lem_506 (g + r) (convex_measure_exists_lem_240 i) (fun u => F j (β i u).1) (ρ j (T i))
    (fun u hu => (polynomial_rings_le_lem_80 j _).comp (analytic_eq_lem_42 (P0.matrix_linear_le_of_matrix_lem_2 i).1 u hu))
    (fun u hu => show sym _ ∈ absDef_314 _ by rw [sF]; exact mF _ (h_eq_hyp_2298 i u hu) (h_mem_hyp_3566 u hu) j) (P0.convex_measure_exists_lem_240 i).1 (polynomial_rings_eq_lem_3568 IsNormLePred22 j _)
    fun u hu => by
      rw [(P0.convex_measure_exists_lem_240 i).2.2 u hu, complexAnalyticDef_36, sF, cF]
      exact congrArg mvpolyPolySuppDef_10 (IsArtinGaloisLtPred82 _ (h_eq_hyp_2298 i u hu) (T i) j)
  obtain ⟨h₀, n₀⟩ := h_step_hyp_45128 0 (mem_ball_self h_step_hyp_7150.1)
  have r₀ := log_height_finrank_le_lem_62 0 1 one_pos zero_le_one
  rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at r₀
  choose α hα h_step_hyp_61214 using (IsNormLePred22.artin_galois_eq_lem_3910 W (by linarith) _ h₀ r₀).2
  replace h_step_hyp_61214 : ∀ j, AbelianHeightsNs314 (Real.exp V₀) (matrixLinearDef_1292 (arithmeticAction (α j).1 (norm_abs_exists_lem_4 j (σ 0).1))) := fun j =>
    artin_galois_le_lem_50 (h_step_hyp_61214 j) (Real.exp_le_exp.2 (by linarith))
  have m₀ : ∀ j, norm_abs_exists_lem_4 j (σ 0).1 ∈ absDef_574 g r := polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 h₀
  have s₀ : ∀ j, up (lam + 1) (norm_abs_exists_lem_4 j (σ 0).1) ∈ absDef_314 (g + r) := mF _ h₀ n₀
  have f₀ := fun j => g2 _ (m₀ j) lam _ (α j) (hα j) polynomial_rings_eq_lem_4406 matrixLinearDef_486 ((mvpoly_poly_ideal_exists_lem_42 _ h₀ n₀).2 j) (h_step_hyp_61214 j)
  have h_step_hyp_18216 : ∀ i j (κ : IsMultiplicativeSpectrumPoint (g + r)), Eqv (K * K * (K * K)) (up (lam + 1) (norm_abs_exists_lem_4 j (σ 0).1))
      (arithmeticAction κ.1 (up (lam + 1) (norm_abs_exists_lem_4 i (σ 0).1))) → AbelianHeightsNs314 (2 ^ X ^ c) (α j * κ * (α i)⁻¹).1 := fun i j κ a =>
    artin_galois_le_lem_50 (matrixLinearDef_962 _ (s₀ i) _ (s₀ j) _ _ κ _ _ h_le_hyp_4686 (f₀ i) (f₀ j) a) fin
  have h_step_hyp_15034 : ∀ i j, up (lam + 1) (norm_abs_exists_lem_4 j (β i I).1) ∈ absDef_314 (g + r) := fun i => mF _ (h_eq_hyp_2298 i I analytic_mem_lem_2) (h_mem_hyp_3566 I analytic_mem_lem_2)
  have e1 : ∀ i j, Eqv K (up (lam + 1) (norm_abs_exists_lem_4 j (σ 0).1)) (up (lam + 1) (norm_abs_exists_lem_4 j (β i I).1)) := fun i j => by
    have := hE i _ (core_arithmetic_eq_lem_2602 (primeDef_258 j)) (fun v _ => cont_eq_lem_360 _ v) (cont_mem_of_inj_lem (inj_lt_lem_36 j))
    rw [h_step_hyp_18782] at this
    refine abs_le_lem_1372 ?_ (s₀ j) (h_step_hyp_15034 i j) core_arithmetic_exists_lem_766
    rw [← sF, ← sF]; exact this
  have abs_ne_zero_lem_140 : ∀ i, (convex_measure_exists_lem_240 i : ℝ) ^ 2 + 4 ≤ K := fun i =>
    hK ▸ (exp_le_lem_650 0 (convex_measure_exists_lem_240 i) _ (by push_cast; linarith) (by linarith [(P0.convex_measure_exists_lem_240 i).2.1])).2
  have e2 : ∀ i j b, IsTendstoMemPred (fun u => norm_abs_exists_lem_4 j (β i u).1) b → up (lam + 1) b ∈ absDef_314 (g + r) ∧
      Eqv (K * K) (up (lam + 1) (norm_abs_exists_lem_4 j (σ 0).1)) (up (lam + 1) b) := fun i j b hb => by
    obtain ⟨a1, a2⟩ := tendsto_mem_lem lam hb fun u hu => (mvpoly_poly_ideal_exists_lem_42 _ (h_eq_hyp_2298 i u hu) (h_mem_hyp_3566 u hu)).2 j
    have := (hM i j).2.2.2.2.2 (mvpolyPolySuppDef_10 (up (lam + 1) b)) ⟨show sym _ ∈ absDef_314 _ by rwa [matrix_eq_lem_2478 a1.1], by
      simpa only [cF] using a2⟩
    rw [sF, matrix_eq_lem_2478 a1.1] at this
    exact ⟨a1, tensor_liouville_eq_lem_122 (e1 i j) (abs_le_lem_1372 this (h_step_hyp_15034 i j) a1
      (le_trans (by nlinarith [sq_nonneg ((convex_measure_exists_lem_240 i : ℝ) - 2)]) (abs_ne_zero_lem_140 i))) linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_476⟩
  obtain ⟨δ, hδ, -, h_ne_zero_hyp_1834⟩ := (val_fld_146 g r g r).2.1 _ _ (hα false) (hα true)
  have IsZmodEqPred32 : ∀ p ∈ S, arithmeticAction δ.1 (sym p.2.1) = zmodDef_96 (arithmeticAction (α false).1 (norm_abs_exists_lem_4 false p.2.1)) (arithmeticAction (α true).1 (norm_abs_exists_lem_4 true p.2.1)) :=
    fun p hp => by rw [← h_ne_zero_hyp_1834 _ (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp false) _ (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp true), ← (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).2]
  have sh : ∀ t, sum_mem_lem_1990 (lam + 1) (a.β t) = sym (σ t).1 := fun t => by rw [h_step_hyp_18782, sum_mem_lem_1990, mvpoly_poly_eq_lem_1154, matrix_linear_eq_zero_lem_8]
  obtain ⟨_, ⟨p, hp, rfl⟩, N, N', n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := mvpolyPolySuppDef_90 Γ Γ.subtype π₂ ((fun p => sym p.2.1) '' S) A a (lam + 1) Y δ
    ⟨by linarith, matrixLinearDef_486.trans (Real.exp_le_exp.2 (by linarith)), by rintro _ ⟨p, hp, rfl⟩; exact (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).1,
      fun γ => ⟨polynomial_rings_eq_lem_5176 IsNormLePred22 val_fld_146 γ, hπ₂ γ⟩,
      by rintro γ _ ⟨p, hp, rfl⟩; exact ⟨_, IsNormLePred22.polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 γ.1 γ.2 p hp, polynomial_rings_mem_lem_406 IsNormLePred22 h_step_hyp_16924 γ hp⟩, hF₂, by
        rintro U hU _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
        obtain ⟨n, c, γ, H⟩ := h_step_hyp_18768 p hp q hq
        rw [H x (hU x hx).1]
        exact sum_mem fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, U.sub_mem ((hU x hx).2 (γ i)) hx, rfl⟩),
      hgen, ⟨h_step_hyp_7150, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR⟩, ⟨k, by linarith, hch⟩, fun m Q hQ hm hlt => by
        obtain ⟨hξ, -⟩ := h_step_hyp_45128 ((m : ℂ) / Q) (by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
        have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
        obtain ⟨N, a1, a2⟩ := (IsNormLePred22.artin_galois_eq_lem_3910 _ (by linarith) _ hξ (log_height_finrank_le_lem_62 m Q hQ hm)).1
        rw [sh]
        exact ⟨⟨_, hξ, rfl⟩, N, a1, a2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩⟩ hδ (by
      have a1 := (matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 hδ (IsNormLePred22.core_arithmetic_eq_lem_17920 _ h₀).1).1
      have a2 := coreArithmeticDef_2204 _ (IsNormLePred22.core_arithmetic_eq_lem_17920 _ h₀).1 lam _ δ hδ polynomial_rings_eq_lem_4406 matrixLinearDef_486 (mvpoly_poly_ideal_exists_lem_42 _ h₀ n₀).1 (by
        rw [IsZmodEqPred32 _ h₀] at a1 ⊢
        rw [((val_fld_146 g r g r).1 _ _).2.2 a1]
        exact matrix_linear_eq_lem_8484 (Real.exp_pos _).le (h_step_hyp_61214 false) (h_step_hyp_61214 true))
      show AbelianHeightsNs314 _ (artinGaloisDef_132 (sym (complexAnalyticDef_36 δ (a.β 0))))
      rw [polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 δ _ (h_step_hyp_7150.2.2 (by rw [hc0]; exact mem_ball_self h_step_hyp_7150.1)), h_step_hyp_18782, mvpoly_poly_eq_lem_1154]
      refine artin_galois_le_lem_50 a2 ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith))
  refine ⟨s, y, n, β, convex_measure_exists_lem_240, T, π, A, α, ⟨P0.ind, P0.pos, P0.ne, P0.card, P0.matrix_linear_le_of_matrix_lem_2, P0.all, P0.monoAbsDef, P0.convex_measure_exists_lem_240,
    fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => ⟨fun ⟨B, hB⟩ => ?_, fun h1 => ?_⟩⟩, hF, hgen,
    fun j => ⟨hα j, fun γ hγ => ?_⟩, fun i κ b hκ h1 h2 => h_step_hyp_18216 _ _ κ ?_, _, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · have key := (hM i j).2.2.1 ((hM i j).2.2.2.1 ⟨max B (Real.exp V₀) ^ c₂,
      (hB.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨⟨γ, hγ, a1⟩, ht⟩ => ⟨γ, ?_⟩⟩)
    · obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516⟩ := key
      refine ⟨sum_mem_lem_1990 (lam + 1) b, matrix_linear_mem_lem_1534 (matrix_linear_mem_lem_1084 mvpoly_poly_eq_lem_1986) (matrix_linear_eq_lem_5962 _), ?_⟩
      refine (((cont_eq_lem_58.add continuous_const).tendsto b).comp polynomial_rings_eq_lem_3516).congr fun t => ?_
      show sym (F j _) + _ = _
      rw [sF, matrix_linear_eq_zero_lem_8]
    · have hu : (t : ℂ) * I ∈ MatrixLinearNs4 := by simpa [MatrixLinearNs4] using ht
      show AbelianHeightsNs314 _ (artinGaloisDef_132 (sym (complexAnalyticDef_36 γ (F j (β i (t * I)).1))))
      rw [polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 γ _ (show sym _ ∈  absDef_314 _ by rw [sF]; exact mF _ (h_eq_hyp_2298 i _ hu) (h_mem_hyp_3566 _ hu) j), sF]
      exact g2 _ (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 (h_eq_hyp_2298 i _ hu) j) lam _ γ hγ (le_max_of_le_right polynomial_rings_eq_lem_4406) (le_max_of_le_right matrixLinearDef_486)
        ((mvpoly_poly_ideal_exists_lem_42 _ (h_eq_hyp_2298 i _ hu) (h_mem_hyp_3566 _ hu)).2 j) (artin_galois_le_lem_50 a1 (le_max_left _ _))
  · have artinGaloisDef_1286 : ∀ v : complexAnalyticDef_90 (SchemesCurvesNs400 g r), sym (core_arithmetic_eq_lem_2602 (primeDef_258 j ∘ Fin.castAdd r) v) = tau_2 (norm_abs_exists_lem_4 j v) := fun v => matrix_linear_eq_lem_1142 _ v
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516⟩ := (prod_eq_lem_506 g (convex_measure_exists_lem_240 i) (fun u => core_arithmetic_eq_lem_2602 (primeDef_258 j ∘ Fin.castAdd r) (β i u).1) 1
      (fun u hu => (cont_eq_lem_360 _ _).comp (analytic_eq_lem_42 (P0.matrix_linear_le_of_matrix_lem_2 i).1 u hu))
      (fun u hu => show sym _ ∈ absDef_314 _ by rw [artinGaloisDef_1286]; exact (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 (h_eq_hyp_2298 i u hu) j).2) (P0.convex_measure_exists_lem_240 i).1
      (fun _ _ => by simp) fun u hu => by
        have a1 := congrArg tau_2 (polynomial_rings_eq_lem_2846 IsNormLePred22 h_step_hyp_16924 val_fld_146 (T i) (h_eq_hyp_2298 i u hu) j)
        rw [(matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 ((IsNormLePred22.grp _).2.2 j) (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 (h_eq_hyp_2298 i u hu) j)).2.1, h1] at a1
        rw [(P0.convex_measure_exists_lem_240 i).2.2 u hu, complexAnalyticDef_36, artinGaloisDef_1286]
        exact congrArg mvpolyPolySuppDef_10 a1).2.2.1 rfl
    exact ⟨sym b, mvpoly_poly_eq_lem_1986, ((cont_eq_lem_58.tendsto b).comp polynomial_rings_eq_lem_3516).congr fun t => artinGaloisDef_1286 _⟩
  · have a1 : Eqv (K * K * (K * K)) (up (lam + 1) (norm_abs_exists_lem_4 j (σ 0).1)) (arithmeticAction (ρ j γ).1 (up (lam + 1) (norm_abs_exists_lem_4 j (σ 0).1))) := by
      rcases hγ with hγ | ⟨i, rfl⟩
      · obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := ((ch _ k a h_step_hyp_7150).1 _ (hch γ hγ)).2.2 _ (core_arithmetic_eq_lem_2602 (primeDef_258 j)) (fun v _ => cont_eq_lem_360 _ v)
          (cont_mem_of_inj_lem (inj_lt_lem_36 j))
        have a2 : Eqv (2 ^ k) (sym (core_arithmetic_eq_lem_2602 (primeDef_258 j) (a.β a.c))) (sym (core_arithmetic_eq_lem_2602 (primeDef_258 j) (complexAnalyticDef_36 γ.1 (a.β a.c)))) :=
          ((ch _ k _ matrix_linear_le_lem_2040).1 _ polynomial_rings_le_lem_1078).2.1
        rw [matrix_linear_eq_lem_1142, matrix_linear_eq_lem_1142, polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 _ _ (h_step_hyp_7150.2.2 (mem_ball_self h_step_hyp_7150.1)), hc0, h_step_hyp_18782, mvpoly_poly_eq_lem_1154, matrix_linear_eq_lem_8234] at a2
        have a3 : arithmeticAction γ.1.1 (up (g := g + g) (r := r + r) (lam + 1) (sym (σ 0).1)) =
            up (g := g + g) (r := r + r) (lam + 1) (sym (complexAnalyticDef_36 γ.1 (σ 0).1)) := by
          rw [polynomial_rings_mem_lem_406 IsNormLePred22 h_step_hyp_16924 γ h₀]
          exact (matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 (polynomial_rings_eq_lem_5176 IsNormLePred22 val_fld_146 γ) (IsNormLePred22.core_arithmetic_eq_lem_17920 _ h₀).1).2.2 _ (matrix_linear_eq_lem_5962 _)
        rw [a3, matrix_linear_eq_lem_8234] at a2
        have polynomial_rings_le_lem_1128 := (exp_le_lem_650 k 0 (W + 2 * X + 2) (by linarith) (by push_cast; linarith)).1
        have polynomial_rings_le_lem_1056 : (0 : ℝ) ≤ 2 ^ k := by positivity
        refine abs_le_lem_1372 (κ := 2 ^ k) ?_ (s₀ j) (polynomial_rings_mem_lem_572 sqrtNormIntegralDef _ (s₀ j)).1 (by nlinarith)
        rw [← IsArtinGaloisLtPred82 _ h₀ γ j]; exact a2
      · have a2 := (hM i j).2.2.2.2.1
        rw [sF] at a2
        exact tensor_liouville_eq_lem_122 (tensor_liouville_eq_lem_122 (e1 i j) (abs_le_lem_1372 a2 (h_step_hyp_15034 i j) (polynomial_rings_mem_lem_572 sqrtNormIntegralDef _ (h_step_hyp_15034 i j)).1 (abs_ne_zero_lem_140 i)) linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_476)
          (polynomial_rings_prop_lem_428 matrix_linear_le_lem_506 (abs_le_lem_1372 (tensor_liouville_eq_lem_148 (e1 i j)) (h_step_hyp_15034 i j) (s₀ j) (by nlinarith)) (h_step_hyp_15034 i j) (s₀ j) linear_recurrence_eq_lem_500 _)
          (by linarith) (by linarith)
    refine ⟨h_step_hyp_18216 j j _ a1, h_step_hyp_18216 j j _ (tensor_liouville_eq_lem_148 ?_)⟩
    have a2 := polynomial_rings_prop_lem_428 matrix_linear_le_lem_506 a1 (s₀ j) (polynomial_rings_mem_lem_572 sqrtNormIntegralDef _ (s₀ j)).1 h_le_hyp_4686 (ρ j γ)⁻¹
    rwa [(polynomial_rings_mem_lem_572 sqrtNormIntegralDef _ (s₀ j)).2] at a2
  · obtain ⟨a1, a2⟩ := e2 i false b h1
    obtain ⟨-, a3⟩ := e2 i true _ h2
    rw [show up (lam + 1) (arithmeticAction κ.1 b) = arithmeticAction κ.1 (up (lam + 1) b) from
      ((matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 hκ h1.1).2.2 _ (matrix_linear_eq_lem_5962 _)).symm] at a3
    exact tensor_liouville_eq_lem_122 a3 (polynomial_rings_prop_lem_428 matrix_linear_le_lem_506 (tensor_liouville_eq_lem_148 a2) a1 (s₀ false) linear_recurrence_eq_lem_500 κ) (by linarith) (by linarith)
  · have : N ≤ X ^ c := by exact_mod_cast (show (N : ℝ) ≤ X ^ c by linarith)
    obtain ⟨γ, a1, a2⟩ := convexMeasureDef_106
    simp only [← (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).2]
    exact ⟨γ, a1, a2.trans (Submodule.span_mono fun _ ⟨a3, B, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ =>
      ⟨a3, B, fun i j => (polynomial_rings_le_lem_1128 i j).trans (Nat.cast_le.2 this), polynomial_rings_le_lem_1056⟩)⟩
  · have : N' ≤ 2 ^ X ^ c := by exact_mod_cast polynomial_rings_not_lem_24.trans (sum_eq_lem_1124 (n := X ^ c) (by push_cast; linarith))
    simp only [← IsZmodEqPred32 p hp]
    exact le_trans polynomial_rings_le_lem_1608 (Submodule.span_mono fun _ ⟨a3, B, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ =>
      ⟨a3, B, fun i j => (polynomial_rings_le_lem_1128 i j).trans (Nat.cast_le.2 this), polynomial_rings_le_lem_1056⟩)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [← (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).2, ← (IsNormLePred22.core_arithmetic_eq_lem_17920 q hq).2]
    exact polynomial_rings_le_lem_1756 _ ⟨q, hq, rfl⟩

end OptimalSubvarieties.MatrixLinearNs1842
