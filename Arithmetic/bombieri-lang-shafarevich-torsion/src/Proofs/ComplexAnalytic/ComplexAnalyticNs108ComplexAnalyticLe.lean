import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticEqPart4
import Proofs.PolynomialRings.ComplexAnalyticNs108ExpNcardExists
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsExistsPart2
import Proofs.PolynomialRings.ComplexAnalyticNs108NormLe1182
import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalyticMem
import Proofs.MatrixLinear.ComplexAnalyticNs108MatrixEq2256
import Proofs.PolynomialRings.ComplexAnalyticNs108TotDegNe
import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalyticLePart2
set_option autoImplicit false
noncomputable section
section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
theorem complex_analytic_le_lem_64 : IsLogNcardNormLePred → IsExpNcardExistsPred2 := by
  intro artin_galois_exists_lem_240 R₀ hR
  refine ⟨80804, CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (CoreArithmeticNs1418.Le.core_arithmetic_le_lem_78 (by norm_num) (CoreArithmeticNs1418.Le.add (CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126 le_rfl) (CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126 le_rfl))), fun P ρ Y t k hP hn ⟨h0, h1, h2, _⟩ hY h_le_hyp_15186 hρ ht hk => ?_⟩
  have h_le_hyp_10326 : 1 ≤ 1 / ρ := by rw [le_div_iff₀ h0]; linarith
  have e2 : 2 / ρ = 2 * (1 / ρ) := by ring
  have matrix_linear_eq_lem_662 : 4 / ρ = 4 * (1 / ρ) := by ring
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ρ / (100 * (P.ncard + 1)) := ⟨_, rfl⟩
  have val_fld_3528 : 0 < η := by rw [hη]; positivity
  have small : ∀ j : ℕ, j ≤ P.ncard → 2 * j * η ≤ ρ / 50 := fun j hj => by
    have : (j : ℝ) ≤ P.ncard := by exact_mod_cast hj
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨k₁, hk₁, hk₂⟩ : ∃ k₁ : ℕ, 100 * P.ncard * Real.log (2 + 4 / ρ / η) ≤ k₁ ∧ 1 + k₁ + k₁ + 1 ≤ k := by
    refine ⟨⌈40400 * Y ^ 2⌉₊, le_trans ?_ (Nat.le_ceil _), ?_⟩
    · have a1 : 1 / ρ ≤ Real.exp Y := by
        rw [div_le_iff₀ h0]
        have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have a2 : (P.ncard : ℝ) + 1 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
      have a3 : (402 : ℝ) ≤ Real.exp (401 * Y) := by linarith [Real.add_one_le_exp (401 * Y)]
      have polynomial_rings_le_lem_1128 : 1 ≤ (P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by simp) h_le_hyp_10326) h_le_hyp_10326
      have polynomial_rings_le_lem_1056 : Real.log (2 + 4 / ρ / η) ≤ 404 * Y := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        calc 2 + 4 / ρ / η = 2 + 400 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by rw [hη]; field_simp; ring
          _ ≤ 402 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by linarith
          _ ≤ Real.exp (401 * Y) * (Real.exp Y * Real.exp Y * Real.exp Y) := by gcongr
          _ = _ := by simp only [← Real.exp_add]; congr 1; ring
      calc _ ≤ 100 * (P.ncard : ℝ) * (404 * Y) := by gcongr
        _ ≤ 100 * Y * (404 * Y) := by gcongr
        _ = _ := by ring
    · have a1 := Nat.ceil_lt_add_one (show 0 ≤ 40400 * Y ^ 2 by positivity)
      have a2 : (1 : ℝ) + ⌈40400 * Y ^ 2⌉₊ + ⌈40400 * Y ^ 2⌉₊ + 1 ≤ k := by push_cast at hk; nlinarith
      exact_mod_cast a2
  have h_step_hyp_52218 : ∀ (a u : ℂ) (x : ℝ), ‖u‖ = 1 → (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im|) → ‖a‖ ≤ 3 * (1 / ρ) →
      |x| ≤ 4 / ρ → CoreArithmeticNs908 (CoreArithmeticNs586 P) k₁ a (a + x * u) := by
    intro a u x hu hp ha hx
    have hL : ∀ p ∈ P, ‖p - a‖ ≤ 4 / ρ := fun p hpP => by linarith [norm_sub_le p a, (h2 p hpP).2]
    rcases le_total 0 x with x0 | x0
    · exact artin_galois_exists_lem_240 P a u η _ x k₁ hP hn hu val_fld_3528 (fun p hpP => ⟨hp p hpP, hL p hpP⟩) x0 (abs_le.1 hx).2 hk₁
    · have := artin_galois_exists_lem_240 P a (-u) η _ (-x) k₁ hP hn (by rwa [norm_neg]) val_fld_3528
        (fun p hpP => ⟨by rw [map_neg, mul_neg, neg_im, abs_neg]; exact hp p hpP, hL p hpP⟩) (by linarith)
        (by linarith [(abs_le.1 hx).1]) hk₁
      simpa using this
  have complex_analytic_eq_lem_858 : ∀ s s' : ℂ, (∀ p ∈ P, ρ / 4 ≤ ‖s - p‖) → ‖s - s'‖ ≤ ρ / 50 → CoreArithmeticNs586 P s s' := fun s s' hs hd => by
    refine polynomial_rings_prop_of_norm_lem_10 hP hn (fun h => by have := hs s h; rw [sub_self, norm_zero] at this; linarith) ?_
    have : ρ / 4 ≤ infDist s P := (le_infDist hn).2 fun p hp => by rw [dist_eq_norm]; exact hs p hp
    linarith
  have polynomialRingsDef_754 : ∀ p ∈ P, ρ / 4 ≤ ‖0 - p‖ := fun p hp => by rw [zero_sub, norm_neg]; linarith [(h2 p hp).1]
  obtain ⟨j, hj, h_step_hyp_2880⟩ := artin_galois_exists_lem_6 hP (fun p => p.im - t.im) η val_fld_3528
  obtain ⟨i, hi, h_mem_hyp_1152⟩ := artin_galois_exists_lem_6 hP (fun p => p.re) η val_fld_3528
  have hy := small j hj
  have hx := small i hi
  have sumDef_200 : 0 ≤ 2 * j * η := by positivity
  have x0 : 0 ≤ 2 * i * η := by positivity
  generalize 2 * j * η = y at hy sumDef_200 h_step_hyp_2880
  generalize 2 * i * η = x at hx x0 h_mem_hyp_1152
  have ny : ‖(y : ℂ) * I‖ = y := by simp [abs_of_nonneg sumDef_200]
  have IsCombinatoricsGraphLePred60 : ‖(x : ℂ)‖ = x := by simp [abs_of_nonneg x0]
  have tr := abs_le.1 ((abs_re_le_norm t).trans ht.1)
  have convexMeasureDef_126 := abs_le.1 ((abs_im_le_norm t).trans ht.1)
  have s1 : CoreArithmeticNs586 P t (t + y * I) := complex_analytic_eq_lem_858 _ _ ht.2 (by rw [sub_add_cancel_left, norm_neg, ny]; exact hy)
  have s2 := h_step_hyp_52218 (t + y * I) 1 (x - t.re) norm_one (fun p hp => by simpa [sub_sub] using h_step_hyp_2880 p hp)
    (by linarith [norm_add_le t (y * I), ht.1]) (abs_le.2 ⟨by linarith [tr.2], by linarith [tr.1]⟩)
  have witt_subspace_eq_lem_2272 := h_step_hyp_52218 x I (t.im + y) norm_I (fun p hp => by simpa [abs_sub_comm] using h_mem_hyp_1152 p hp)
    (by linarith) (abs_le.2 ⟨by linarith [convexMeasureDef_126.1], by linarith [convexMeasureDef_126.2]⟩)
  have witt_subspace_eq_lem_3180 : CoreArithmeticNs586 P 0 x := complex_analytic_eq_lem_858 _ _ polynomialRingsDef_754 (by rw [zero_sub, norm_neg, IsCombinatoricsGraphLePred60]; exact hx)
  rw [show (x : ℂ) + ((t.im + y : ℝ) : ℂ) * I = t + y * I + ((x - t.re : ℝ) : ℂ) * 1 from
    Complex.ext (by simp) (by simp)] at witt_subspace_eq_lem_2272
  exact ((((combinatorics_graph_iff_lem_126.2 s1).trans s2).trans (witt_subspace_eq_lem_2272.symm CoreArithmeticNs586.symm)).trans (combinatorics_graph_iff_lem_126.2 (witt_subspace_eq_lem_3180.symm _ _))).IsWittSubspaceLtPred2 hk₂
    (complex_analytic_eq_lem_858 _ _ polynomialRingsDef_754 (by rw [sub_self, norm_zero]; positivity))
end MatrixLinearNs2372.ComplexAnalyticNs108
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
theorem complex_analytic_eq_lem_78 : MatrixLinearNs1428.CoreArithmeticNs820 → MatrixLinearNs1428.IsMvpolyPolyAbsNeZeroPred4 → PolynomialRingsStruct36 → IsExpNcardExistsPred2 → IsMatrixLinearExistsPred296 → IsMvpolyPolyExistsPred26 → IsMvpolyPolyExpExistsPred20 := by
  classical
  intro core_arithmetic_eq_lem_9840 complex_analytic_eq_lem_944 move two matrix_linear_le_lem_2338 complex_analytic_mem_lem_96 R₀ hR
  obtain ⟨C, coreArithmeticDef_2754, two⟩ := two R₀ hR
  refine ⟨6 * C + 10, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 1) coreArithmeticDef_2754)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hR ?_)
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
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY h_le_hyp_15186 hρ h_step_hyp_10712 ⟨q₀, hq₀⟩ hj => ?_⟩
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
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
variable {g : ℕ}
theorem complex_analytic_le_lem_50 : coefficientNorm → ArtinGaloisNs94 → IsPolynomialRingsExistsPred302 := by
  intro l1 sqrtNormIntegralDef g R₀ hR hg₀
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ absDef_314 g, ∀ x, 0 ≤ complexAnalyticDef τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : IsMultiplicativeSpectrumPoint g) (x : artinGaloisDef_1040 g → ℝ), complexAnalyticDef_30 ℝ γ *ᵥ (complexAnalyticDef_30 ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← matrix_eq_lem_2256, mul_inv_cancel, matrix_eq_lem_336, one_mulVec]
  have IsConvexMeasureExistsPred82 : ∀ (γ : IsMultiplicativeSpectrumPoint g) (B : ℝ), AbelianHeightsNs314 B (complexAnalyticDef_30 ℝ γ) → AbelianHeightsNs314 B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hg₀)
    refine CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 0) hR ?_)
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
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), hC, fun τ hτ => ⟨fun γ x => matrix_linear_eq_lem_5132 sqrtNormIntegralDef γ τ hτ x, matrix_linear_eq_lem_12954 τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => matrix_linear_prop_lem_950 l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' h_exp_le_hyp_114 x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨IsConvexMeasureExistsPred82 _ _ ?_, IsConvexMeasureExistsPred82 _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (h_exp_le_hyp_114 x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (h_exp_le_hyp_114 x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change complexAnalyticDef _ _ ≤ κ * complexAnalyticDef _ _ ∧ complexAnalyticDef _ _ ≤ κ * complexAnalyticDef _ _
    rw [← hx γ x, matrix_linear_eq_lem_5132 sqrtNormIntegralDef γ τ hτ, matrix_linear_eq_lem_5132 sqrtNormIntegralDef γ τ' hτ']
    exact hE _
  · have e : artinGaloisDef_132 τ' = J (Fin g) ℝ * matrixMatrixDef_250 τ' := by
      unfold matrixMatrixDef_250
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine matrix_abs_eq_lem_28 _ _ (matrix_linear_prop_of_matrix_lem_154 _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← matrix_linear_le_lem_798]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (matrix_linear_le_lem_242 τ B h i) (by linarith))
  · refine matrix_linear_prop_lem_950 l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : complexAnalyticDef τ _ ≤ κ * complexAnalyticDef τ' _ := (hE (complexAnalyticDef_30 ℝ γ *ᵥ x)).2
    rw [e, matrix_linear_eq_lem_5132 sqrtNormIntegralDef γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine matrix_linear_prop_lem_950 l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← matrix_linear_eq_lem_5132 sqrtNormIntegralDef γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
end MatrixLinearNs2372.ComplexAnalyticNs108
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
theorem complex_analytic_eq_lem_424 : IsMatrixLinearEqPred1560 → IsPolyCoeffNatDegNeZeroPred8 → CoreArithmeticNs1856 → MvpolyPolyExpStruct8 → IsMvpolyPolyExistsPred212 := by
  classical
  intro matrix_linear_eq_lem_10600 sep res mvpoly_poly_exp_ne_zero_lem R₀ hR
  refine ⟨14, le_trans (by norm_num) hR, fun d _ h X hX hS h0 hz => ?_⟩
  obtain ⟨a, ε, hε, ha, coeff_ne_zero_of_val_lem⟩ := mvpoly_poly_exp_ne_zero_lem d h X hX hS h0
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z, Z = X ^ 3 + X + 8 := ⟨_, rfl⟩
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := polynomial_rings_le_lem_1340 X Z hX IsConvexMeasureExistsPred82
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ : ∃ q : ℕ, Real.exp (X ^ 3 + 7) ≤ q ∧ (q : ℝ) ≤ Real.exp (X ^ 3 + 8) := by
    refine ⟨⌈Real.exp (X ^ 3 + 7)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_⟩
    have h1 : 1 ≤ Real.exp (X ^ 3 + 7) := Real.one_le_exp (by positivity)
    rw [show X ^ 3 + 8 = X ^ 3 + 7 + 1 by ring, Real.exp_add _ 1]
    nlinarith [Real.add_one_le_exp 1]
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := (Real.exp_pos _).trans_le polynomial_rings_eq_lem_774
  have matrix_linear_lt_lem_254 : 0 < q := by exact_mod_cast polynomial_rings_eq_lem_1442
  have h_ne_zero_hyp_136 : (q : ℂ) ≠ 0 := by exact_mod_cast matrix_linear_lt_lem_254.ne'
  have h_exp_le_hyp_120 : (q : ℝ) ≤ Real.exp Z := norm_le_lem_540.trans (Real.exp_le_exp.2 (by linarith))
  have val_fld_588 : 1 ≤ Real.exp Z := Real.one_le_exp (by linarith)
  have hr : 0 < Real.exp (2 * Real.pi) / q := by positivity
  have h_mem_hyp_3566 : ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ u ∈ MatrixLinearNs4,
      eval (convex_measure_eq_lem_4730 (Real.exp (2 * Real.pi) / q) y u) (mvpolyPolyMvpolyDef_446 h) ≠ 0 := by
    intro y hy u hu
    refine coeff_ne_zero_of_val_lem y hy _ (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)) ?_
    have hu' : 0 < u.im := hu
    have e1 : ‖ex u‖ ≤ 1 := by
      unfold ex
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine (mul_le_of_le_one_right hr.le e1).trans ?_
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_774 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  let A : Option d → ℤ := fun i => i.elim 1 fun j => a j * q
  have hb : convex_measure_eq_lem_4730 (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I = fun i => (A i : ℂ) / q := by
    funext i
    rcases i with _ | i
    · change ((Real.exp (2 * Real.pi) / q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * I) = ((1 : ℤ) : ℂ) / q
      rw [mul_assoc, I_mul_I]
      push_cast
      rw [div_mul_eq_mul_div, ← Complex.exp_add]
      simp
    · change (a i : ℂ) = ((a i * q : ℤ) : ℂ) / q
      push_cast
      rw [mul_div_cancel_right₀ _ h_ne_zero_hyp_136]
  have hA : ∀ i, |(A i : ℝ)| ≤ Real.exp Z := by
    rintro (_ | i)
    · simpa [A] using val_fld_588
    · change |((a i * q : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_pos polynomial_rings_eq_lem_1442, IsConvexMeasureExistsPred82, show X ^ 3 + X + 8 = X + (X ^ 3 + 8) by ring, Real.exp_add]
      exact mul_le_mul ((ha i).trans (by linarith [Real.add_one_le_exp X])) norm_le_lem_540 polynomial_rings_eq_lem_1442.le (Real.exp_pos _).le
  have polynomial_rings_eq_lem_496 := h_mem_hyp_3566 _ (mem_ball_self hε) I (by simp [MatrixLinearNs4])
  obtain ⟨hfin, D, hD0, h_le_hyp_4568, hD⟩ := matrix_linear_eq_lem_10600 _ _ _ polynomial_rings_eq_lem_496
  have IsPolyCoeffNatDegLePred6 : ((mvpolyPolyMvpolyDef_446 h).totalDegree : ℝ) ≤ X :=
    le_trans (Nat.cast_le.2 (Finset.sup_mono (MvPolynomial.support_map_subset _ _))) hS.1
  obtain ⟨o, ho, h_le_hyp_14478⟩ := tot_deg_ne_zero_of_mvpoly_poly_lem_10 D hD0
  have h_step_hyp_36296 : ∀ i, (o i : ℝ) ≤ Real.exp Z := by
    intro i
    have a1 : (o i : ℝ) ≤ 4 * (((mvpolyPolyMvpolyDef_446 h).totalDegree : ℝ) + 1) ^ 2 := by exact_mod_cast (ho i).trans h_le_hyp_4568
    refine a1.trans (le_trans ?_ (Real.exp_le_exp.2 n1))
    rw [add_comm (2 * X), Real.exp_add, two_mul, Real.exp_add, ← sq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 3])
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp X]) 2) (by positivity) (by positivity)
  refine ⟨_, ε, _, fun i => (o i : ℂ), D, hr, hε, h_mem_hyp_3566, hD, h_le_hyp_14478, (hfin _).1, ?_,
    le_trans (Nat.cast_le.2 (hfin _).2) IsPolyCoeffNatDegLePred6, ?_, fun m Q hQ hm => ?_⟩
  · refine Set.nonempty_of_ncard_ne_zero (lt_of_lt_of_le ?_ (hD _ h_le_hyp_14478 (Pi.single none 1))).ne'
    refine (Set.ncard_pos (hfin _).1).2 ⟨-convex_measure_eq_lem_4730 (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I none, ?_⟩
    obtain ⟨h', rfl⟩ := hz
    simp [polynomial_rings_eq_lem_776, mvpolyPolyMvpolyDef_446]
  · obtain ⟨f, hf1, hf2, h_step_hyp_44570⟩ := res _ h X Z q A (fun i => o i) hS matrix_linear_lt_lem_254 h_exp_le_hyp_120 fun i => ⟨hA i, by simpa using h_step_hyp_36296 i⟩
    simp only [Int.cast_natCast, ← hb] at h_step_hyp_44570
    have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
      rintro rfl
      have := h_step_hyp_44570 0
      rw [map_zero, zero_smul, add_zero] at this
      exact mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_136) polynomial_rings_eq_lem_496 this.symm
    have hs := sep (Polynomial.X * f) (f.natDegree + 1) _ (mul_ne_zero Polynomial.X_ne_zero core_arithmetic_eq_zero_lem_46)
      (Polynomial.natDegree_X_mul core_arithmetic_eq_zero_lem_46).le (fun i => by
        rcases i with _ | i
        · simpa using (Real.exp_pos (X * (2 * Z + 2))).le
        · rw [Polynomial.coeff_X_mul]; exact hf2 i)
    have hH : 1 ≤ Real.exp (X * (2 * Z + 2)) := Real.one_le_exp (by nlinarith)
    have h4 : 4 * Real.exp (X * (2 * Z + 2)) ≤ Real.exp (X ^ 9) := by
      refine le_trans ?_ (Real.exp_le_exp.2 convexMeasureDef_106)
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    have h5 : (4 * Real.exp (X * (2 * Z + 2))) ^ (2 * (f.natDegree + 1) ^ 2) ≤ Real.exp (X ^ 14) := by
      refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
      rw [← Real.exp_nat_mul, show X ^ 14 = X ^ 5 * X ^ 9 by ring]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_trans ?_ polynomial_rings_le_lem_1608) (by positivity))
      push_cast
      gcongr
    have core_arithmetic_eq_lem_23628 : ∀ α β : ℂ, Polynomial.aeval α (Polynomial.X * f) = 0 → Polynomial.aeval β (Polynomial.X * f) = 0 →
        α ≠ β → Real.exp (-X ^ 14) ≤ ‖α - β‖ := by
      intro α β h1 h2 h3
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact ((hs α h1).2 β h2 h3).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
    have h7 : ∀ p ∈ polynomial_rings_eq_lem_776 (mvpolyPolyMvpolyDef_446 h) (convex_measure_eq_lem_4730 (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I) (fun i => (o i : ℂ)),
        Polynomial.aeval p (Polynomial.X * f) = 0 := by
      intro p hp
      rw [map_mul, h_step_hyp_44570, show eval _ (mvpolyPolyMvpolyDef_446 h) = 0 from hp, mul_zero, mul_zero]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)), fun p hp => ⟨?_, ?_⟩,
      fun p hp p' hp' => core_arithmetic_eq_lem_23628 p p' (h7 p hp) (h7 p' hp')⟩
    · have := core_arithmetic_eq_lem_23628 p 0 (h7 p hp) (by simp) (by
        rintro rfl
        exact polynomial_rings_eq_lem_496 (by simpa [polynomial_rings_eq_lem_776] using hp))
      rwa [sub_zero] at this
    · rw [Real.exp_neg, one_div, inv_inv]
      exact (hs p (h7 p hp)).1.trans (le_trans (by linarith) (h4.trans (Real.exp_le_exp.2 polynomial_rings_le_lem_1756)))
  · have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast hQ
    have h_ne_zero_hyp_1238 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have h_le_hyp_11174 : (m : ℝ) ≤ Q := by exact_mod_cast hm
    have h2 : Real.exp Z * Real.exp   Z * 2 ≤ Real.exp (X ^ 14) := by
      refine le_trans ?_ (Real.exp_le_exp.2 polynomial_rings_not_lem_24)
      rw [Real.exp_add, two_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
    have h3 : Real.exp Z ≤ Real.exp   Z * Real.exp Z := le_mul_of_one_le_right (by positivity) val_fld_588
    refine ⟨q * Q, fun i => A i *     Q + q * o i * m, by positivity, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [Real.exp_add, Real.exp_log  h_ne_zero_hyp_604]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_604.le
    · rw [Real.exp_add, Real.exp_log  h_ne_zero_hyp_604]
      push_cast
      refine (abs_add_le _ _).trans   ?_
      rw [abs_mul, abs_of_pos h_ne_zero_hyp_604, abs_of_nonneg (a := (q : ℝ) * o i * m) (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right ((hA i).trans h3) h_ne_zero_hyp_604.le
      have a2 : (q : ℝ) * o i * m     ≤ Real.exp Z * Real.exp Z * Q :=
        mul_le_mul (mul_le_mul h_exp_le_hyp_120 (h_step_hyp_36296 i) (by positivity) (by positivity)) h_le_hyp_11174 (by positivity) (by positivity)
      have a3 := mul_le_mul_of_nonneg_right h2 h_ne_zero_hyp_604.le
      linarith
    · rw [hb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
end MatrixLinearNs2372.ComplexAnalyticNs108
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
variable {g : ℕ}
theorem complex_analytic_le_lem_26 (c₁ C c₀ : ℕ) : ∃ c : ℕ, c = 3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀ ∧ ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, rfl, fun X hX => ⟨?_, ?_⟩⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]
theorem complex_analytic_eq_lem_924 : MatrixLinearNs1428.CoreArithmeticNs820 → MatrixLinearNs1428.CoreArithmeticNs2978 → MatrixLinearNs1428.MatrixZmodStruct → AnalyticZeroFree → IsMvpolyPolyNeZeroPred28 → IsMvpolyPolyExpExistsPred20 → IsComplexAnalyticExistsPred14 → PolynomialRingsMapsNs → IsAnalyticExistsPred10 → IsMvpolyPolyExistsPred142 → IsMvpolyPolyExistsPred150 → ComplexAnalyticStruct → IsMvpolyPolyExistsPred212 → IsComplexAnalyticExistsPred12 → IsMvpolyPolyMemPred → IsMvpolyPolyExistsPred284 := by
  classical
  intro core_arithmetic_eq_lem_9840 _ core_arithmetic_eq_lem_7086 abs_sum_eq_lem_10 matrixLinearDef_1552 short matrix_linear_le_lem_506 ch prod_eq_lem_506 matrix_linear_le_of_matrix_lem_2 sum_ne_zero_of_abs_lem ind bp h_step_hyp_45246 lin_indep_exists_lem g c₀ R₀ hR hg₀ h_le_hyp_7832
  obtain ⟨c₁, b₁, bp⟩ := bp R₀ hR
  obtain ⟨C, b₂, short⟩ := short R₀ hR
  obtain ⟨c, e₁, hc⟩ := complex_analytic_le_lem_26 c₁ C c₀
  obtain ⟨_, -, CoreArithmeticNs3744⟩ := matrix_linear_le_lem_506 g
  obtain ⟨_, -, E2⟩ := matrix_linear_le_lem_506 (g + g)
  refine ⟨c, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 2) b₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 2) b₂)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 h_le_hyp_7832)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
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
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun d e _ _ X h S Γ ρ hX log_height_finrank_log_le_lem_8 hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := hc X hX
  have hF := lin_indep_exists_lem g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, coeff_ne_zero_of_val_lem, hD, ho, hfin, hnon, hcard, hsep, log_height_finrank_le_lem_62⟩ :=
    bp d h X hX log_height_finrank_log_le_lem_8 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := coeff_ne_zero_of_val_lem a (mem_ball_self hε) I analytic_mem_lem_2
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_le_hyp_11368 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_step_hyp_7150, hc0, hR, hk, h_step_hyp_45128, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_le_hyp_11368))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (core_arithmetic_eq_lem_7086 _ _ e _ S Γ hS hcon.nonempty _ hb)
    (matrixLinearDef_1552 _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have h_step_hyp_39882 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have val_fld_1626 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have h_le_hyp_12146 : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have h_le_hyp_10942 : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have h_le_hyp_1582 : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at h_le_hyp_12146 h_le_hyp_10942 h_le_hyp_1582 n1
  generalize X ^ c = W at n1 polynomial_rings_not_lem_24 ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_exp_le_hyp_92 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_le_hyp_2840 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have prop_fld_1940 := (exp_le_lem_650 k 0 V h_le_hyp_12146 (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_45246 g
  have han : ∀ j (D : Set (complexAnalyticDef_90 (g + g))), AnalyticOnNhd ℂ (complexAnalyticDef_116 j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = complexAnalyticDef_56 fun j => complexAnalyticDef_116 j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (core_arithmetic_eq_lem_15176 v).1]
  have hm : ∀ p ∈ S, ∀ j, complexAnalyticDef_116 j p.2.1 ∈ ArtinGaloisNs2080 g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, complexAnalyticDef_116 j (complexAnalyticDef_36 γ.1 p.2.1) = complexAnalyticDef_36 (ρ j γ) (complexAnalyticDef_116 j p.2.1) := fun p hp γ j => by
    have := ((core_arithmetic_eq_lem_15176 _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (core_arithmetic_eq_lem_15176 _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (complexAnalyticDef_116 j p.2.1)) (sym (complexAnalyticDef_116 j q.2.1)) := fun p hp q hq κ hκ =>
    ((core_arithmetic_eq_lem_15176 _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨h_poly_hyp_58, h₀⟩ := h_step_hyp_45128 0 (mem_ball_self h_step_hyp_7150.1)
  obtain ⟨ε', hε', h_step_hyp_47996⟩ := sum_ne_zero_of_abs_lem _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have h_eq_hyp_4602 := coeff_ne_zero_of_val_lem y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : convex_measure_eq_lem_4730 r y I ∈ ball (convex_measure_eq_lem_4730 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_finrank_le_hyp_52, h_step_hyp_47926⟩ := matrix_linear_le_of_matrix_lem_2 _ d e _ S Γ X r y hS hH hO h_eq_hyp_4602
  obtain ⟨T₀, hT₀, hTS, h_step_hyp_50610⟩ := hO (convex_measure_eq_lem_4730 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, MatrixLinearNs118 S r y β ∧ β I = IsAbsEqPred26 γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', matrix_linear_eq_lem_9940⟩ := h_step_hyp_47996 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_finrank_le_hyp_52 I analytic_mem_lem_2 _ (hS.schemes_curves_eq_lem_248 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ h_step_hyp_7150).1 a' hst).2.1
    rw [hc0, e0] at e2
    have matrix_linear_eq_lem_662 := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) matrix_linear_eq_lem_9940).2.2.2.1 γ
    rw [← polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 γ _ (hH _ hq'), ← polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 γ _ (hH _ hq)] at matrix_linear_eq_lem_662
    have matrix_linear_eq_lem_8308 := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.schemes_curves_eq_lem_248 γ hγ _ hq'))).2 _ h_le_hyp_2840 e2).2.2.1 3 _ zero_le_three matrix_linear_eq_lem_662
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.schemes_curves_eq_lem_248 γ hγ _ hq))).2 _ (by linarith) matrix_linear_eq_lem_8308).2.1 _ prop_fld_1940
  choose β γ hγ hβ h_ideal_mem_hyp_56 h_step_hyp_9710 using h1
  have h2 := fun i => (h_step_hyp_47926 _ (hβ i)).2
  choose convex_measure_exists_lem_240 T hT hp0 hpX hper using h2
  have hM := fun i j => prod_eq_lem_506 g (convex_measure_exists_lem_240 i) (fun u => complexAnalyticDef_116 j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (analytic_eq_lem_42 (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (complexAnalyticDef_116 j (a₀.β 0)) ∈ absDef_314 g := hm _ h₀
  have hsa : ∀ v ∈ ArtinGaloisNs2080 g, ∀ δ : IsMultiplicativeSpectrumPoint g, arithmeticAction δ.1 (sym v) ∈ absDef_314 g := fun v core_arithmetic_eq_lem_15176 δ => by
    rw [← polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 δ v core_arithmetic_eq_lem_15176]
    exact ((core_arithmetic_eq_lem_9840 g).2.2.2 δ v core_arithmetic_eq_lem_15176).2.1
  have h_eq_hyp_4860 : (a₀.map (complexAnalyticDef_116 false)).IsAnalyticLtPred :=
    (((ch _ 0 a₀ h_step_hyp_7150).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, convex_measure_exists_lem_240, fun i => ⟨T i, hT i⟩, _, a₀.map (complexAnalyticDef_116 false), fun j => sym (complexAnalyticDef_116 j (a₀.β 0)),
    ⟨hind, hr, h_eq_hyp_4602, hT₀, hβ, fun β' hβ' => ?_, h_finrank_le_hyp_52, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨h_eq_hyp_4860, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ h_le_hyp_11174 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I analytic_mem_lem_2
    obtain ⟨δ, hδ, hmem⟩ := h_step_hyp_50610 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (h_step_hyp_47926 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_ideal_mem_hyp_56, Equiv.symm_apply_apply, ← matrix_det_prod_eq_lem_48 core_arithmetic_eq_lem_9840 _ _ _ (hH _ hq), complex_analytic_mem_lem_64 core_arithmetic_eq_lem_9840 _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ h_step_hyp_7150).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ h_eq_hyp_4860).1 _ s1).1).2.1 ((a₀.map (complexAnalyticDef_116 false)).map (complexAnalyticDef_36 (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := h_step_hyp_45128 t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (abs_sum_eq_lem_10 _ Unit MatrixLinearNs42 (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((abs_sum_eq_lem_10 _ Unit MatrixLinearNs42 (fun _ _ => True) k 1 _ _ (a₀.map (complexAnalyticDef_116 false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (complexAnalyticDef_36 δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ h_step_hyp_7150).1 _ hδ).2.1
    rw [hc0] at e2
    have matrix_linear_eq_lem_9940 : Eqv (2 ^ k) (sym (complexAnalyticDef_116 j (a₀.β 0))) (sym (complexAnalyticDef_116 j (complexAnalyticDef_36 δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.schemes_curves_eq_lem_248 δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 _ _ (hm _ h₀ j)] at matrix_linear_eq_lem_9940
    exact (((CoreArithmeticNs3744 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ h_le_hyp_2840 matrix_linear_eq_lem_9940).2.1 _
      (le_trans (by linarith) (prop_fld_1940.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := h_step_hyp_45128 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (log_height_finrank_le_lem_62 m Q hQ h_le_hyp_11174)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := log_height_finrank_le_lem_62 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 polynomial_rings_not_lem_24)
  · have hI := (hβ i).2 I analytic_mem_lem_2
    have e1 : Eqv (Real.exp V) (sym (complexAnalyticDef_116 j (a₀.β 0))) (sym (complexAnalyticDef_116 j (β i I).1)) := hE _ h₀ _ hI _ (h_step_hyp_9710 i) j
    have h_step_hyp_59778 : sym (complexAnalyticDef_116 j (β i I).1) ∈ absDef_314 g := hm _ hI j
    have hp := (exp_le_lem_650 k (convex_measure_exists_lem_240 i) V h_le_hyp_12146 (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ convex_measure_exists_lem_240 i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((CoreArithmeticNs3744 _ (hs₀ j)).2.2.2 _ h_step_hyp_59778).2 _ hV1 e1
    have h_exp_le_hyp_62 : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((CoreArithmeticNs3744 _ h_step_hyp_59778).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have matrix_linear_eq_lem_9940 := (((CoreArithmeticNs3744 _ h_step_hyp_59778).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have matrix_linear_eq_lem_662 := (((CoreArithmeticNs3744 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ h_exp_le_hyp_62 (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le matrix_linear_eq_lem_9940
      exact (((CoreArithmeticNs3744 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le h_exp_le_hyp_62 hV1) matrix_linear_eq_lem_662).2.1 _ hVW
    · have e2 := (((CoreArithmeticNs3744 _ h_step_hyp_59778).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((convex_measure_exists_lem_240 i : ℝ) - 2)]) hp)
      exact (((CoreArithmeticNs3744 _ (hs₀ j)).2.2.2 _ hb.1).2 _ h_exp_le_hyp_62 (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ h_exp_le_hyp_92
end MatrixLinearNs2372.ComplexAnalyticNs108
end
