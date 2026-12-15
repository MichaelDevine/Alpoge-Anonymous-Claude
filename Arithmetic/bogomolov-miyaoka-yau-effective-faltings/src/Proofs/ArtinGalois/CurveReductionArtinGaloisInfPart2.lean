module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisExistsPart2
public import Proofs.ArtinGalois.CurveReductionExpExists2
public import Proofs.ArtinGalois.CurveReductionArtinGaloisInf
public import Proofs.ArtinGalois.CurveReductionArtinGalois1046
import Proofs.AbelianHeights.CurveReductionIdealNormIdeal

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type}

private theorem ArtinGaloisNs2306.artin_galois_prop_of_inf_place_submodule_lem {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : ArtinGaloisNs2306 E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v t, 0 ≤ N v t) :
    ArtinGaloisNs2306 E Λ N Q' f lam := by
  obtain ⟨N₀, hN₀, h_step_hyp_43780, hc⟩ := h.index
  exact
    { linearIndependent := h.linearIndependent
      span_eq := h.span_eq
      mem := h.mem
      index := ⟨N₀, hN₀, h_step_hyp_43780.trans hQ, hc⟩
      norm_le := h.norm_le
      sum_le_lem_1390 := fun v c a => (h.sum_le_lem_1390 v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _)) }

theorem ArtinGaloisNs388.artin_galois_prop_of_discr_exp_lem (V : ArtinGaloisNs388 hT s d Ω) (o : Ω) {B : ℝ} (hB : 0 ≤ B)
    (hQ : V.IsLogPrimeEqPred * ((discr (V.X o).F).natAbs : ℝ) ^ V.IsLogPrimeEqPred ≤ Real.exp B)
    (h : ∀ a, V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩ ≤ Real.exp B)
    (h' : ∀ a, Real.exp (-B) ≤ V.lam o ⟨CoreArithmeticNs88.mvpoly_poly_nat_deg_le_lem s.σ.g s.σ.two_le, a⟩) : (V.X o).CoreArithmeticNs76 B := by
  set C := V.C o
  have hN : ∀ k v t, 0 ≤ (C.mvpolyPolyDef_368 hT).norm s.logSumDef_4 k v t := fun _ _ _ => MatrixLinearNs2866.abs_iff_lem _
  have h4 := (V.reduced o (CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le)).artin_galois_prop_of_inf_place_submodule_lem hQ (hN _)
  have h_dvd_hyp_98 := (V.reduced o (CoreArithmeticNs88.mvpoly_poly_nat_deg_le_lem s.σ.g s.σ.two_le)).artin_galois_prop_of_inf_place_submodule_lem hQ (hN _)
  refine ⟨_, _, _, _, _, _, _, _, _, h4, h_dvd_hyp_98, fun l hl => ?_, fun t ht => ?_, fun v t _ => hN _ v t,
    fun v t ht => ?_, h, h'⟩
  · have hb := ArtinGaloisNs1470.artin_galois_eq_lem_9740 C (V.admissible o) hl hT 4
    refine ⟨fun t ht => hb ▸ MatrixLinearNs2866.prime_spectrum_submodule_iff_lem.1 ht l, fun t ht => ?_⟩
    rw [← hb] at ht
    exact MatrixLinearNs2866.ideal_mem_of_submodule_lem h4.span_eq h4.mem ht
  · exact MatrixLinearNs2866.prod_mem_lem_356 ht (prod_mem_lem_30 fun i => MatrixLinearNs2866.artin_galois_mem_lem_704 (ht i))
  · calc _ ≤ ∏ i, (C.mvpolyPolyDef_368 hT).norm s.logSumDef_4 4 v (t i) := MatrixLinearNs2866.abs_prod_le_lem_2 t
      _ ≤ _ := le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => hN _ v _) (Real.one_le_exp hB)

theorem ArtinGaloisNs2982.artin_galois_exists_lem_800 (h_step_hyp_56518 : IsMvpolyPolyInfPlaceExistsPred2) (hT : CoreArithmeticStruct80) (hs : s.MatrixLinearNs220)
    (V : ArtinGaloisNs2982 s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o → (V.X o).CoreArithmeticNs76 (δ * V.J o) := by
  obtain ⟨W, rfl⟩ := V.artin_galois_eq_lem_4386 hT
  obtain ⟨ρ₁, h_le_hyp_12318, h₁⟩ := W.exp_exists_lem_8 h_step_hyp_56518 hs hδ
  obtain ⟨ρ₂, h_le_hyp_13762, h₂⟩ := W.exp_exists_lem_2 h_step_hyp_56518 hs hδ
  set L : ℝ := (W.IsLogPrimeEqPred : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (L + 1) := Real.log_nonneg (by linarith)
  set h_log_eq_hyp_38 := δ / (L + Real.log (L + 1) + 1)
  have h_lt_hyp_18 : 0 < h_log_eq_hyp_38 := div_pos hδ (by positivity)
  have h_step_hyp_37000 : h_log_eq_hyp_38 * (L + Real.log (L + 1)) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨min ρ₁ (min ρ₂ h_log_eq_hyp_38), lt_min h_le_hyp_12318 (lt_min h_le_hyp_13762 h_lt_hyp_18), fun o ho => ?_⟩
  have matrix_eq_zero_lem_168 := W.matrix_linear_le_lem_14 o
  have hs₁ := ho.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have hs₂ := ho.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
  have hs₃ := ho.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by linarith))
  have hsize := (W.X o).polynomial_rings_le_lem_1932
  have hD : 1 + Real.log |(discr (W.X o).F : ℝ)| ≤ (W.X o).size := discr_log_le_of_prime_spectrum_lem _
  have hpos : (0 : ℝ) < ((discr (W.X o).F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (W.X o).F)
  have h_log_abs_le_hyp_14 : Real.log ((discr (W.X o).F).natAbs : ℝ) ≤ h_log_eq_hyp_38 * W.J o := by
    rw [Nat.cast_natAbs]
    push_cast
    linarith
  refine W.artin_galois_prop_of_discr_exp_lem o (by positivity) ?_ (h₁ o hs₁) (h₂ o hs₂)
  calc L * ((discr (W.X o).F).natAbs : ℝ) ^ W.IsLogPrimeEqPred
      ≤ Real.exp (Real.log (L + 1)) * Real.exp (L * Real.log ((discr (W.X o).F).natAbs : ℝ)) := by
        rw [Real.exp_log (by linarith), ← Real.log_rpow hpos, Real.exp_log (by positivity), Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Real.exp (Real.log (L + 1) + L * Real.log ((discr (W.X o).F).natAbs : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (δ * W.J o) := by
        apply Real.exp_le_exp.2
        have h1 : Real.log (L + 1) ≤ Real.log (L + 1) * (h_log_eq_hyp_38 * W.J o) :=
          le_mul_of_one_le_right diff_on_diff_exists_lem_8 (by linarith)
        have h2 : L * Real.log ((discr (W.X o).F).natAbs : ℝ) ≤ L * (h_log_eq_hyp_38 * W.J o) :=
          mul_le_mul_of_nonneg_left h_log_abs_le_hyp_14 hL
        nlinarith

theorem artin_galois_exists_lem_544 (h_step_hyp_56518 : IsMvpolyPolyInfPlaceExistsPred2) (hT : CoreArithmeticStruct80) : WittSubspaceNs10 := by
  intro g d hg δ hδ
  refine ⟨wittSubspaceDef_332 g, ?_⟩
  by_contra H
  have H' : ∀ n : ℕ, ∃ X : SchemesCurvesNs262 g d, X.IsIdealLePred8 (wittSubspaceDef_332 g) ∧ ∃ (J : ℝ) (e : Fin (abelianHeightsDef_646 g d) → X.K),
      X.CoreArithmeticNs26 J e ∧ X.size ≤ 1 / ((n : ℝ) + 1) * J ∧ ¬X.CoreArithmeticNs76 (δ * J) := by
    intro n
    by_contra hn
    push Not at hn
    exact H ⟨1 / ((n : ℝ) + 1), by positivity, fun X hX J e he hs => hn X hX J e he hs⟩
  choose X hX J e he hs hnb using H'
  have hJ₀ : ∀ n, 0 ≤ J n := fun n =>
    (mul_nonneg_iff_of_pos_left (by positivity)).1 (zero_le_one.trans ((X n).polynomial_rings_le_lem_1932.trans (hs n)))
  have matrix_eq_zero_lem_168 : ∀ n, (X n).size ≤ J n := fun n =>
    (hs n).trans (mul_le_of_le_one_left (hJ₀ n) (div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
      (by positivity)))
  obtain ⟨ρ, hρ, hb⟩ := artin_galois_exists_lem_434 hg
    (fun _ _ hs' _ V => ArtinGaloisNs2982.artin_galois_exists_lem_800 h_step_hyp_56518 hT hs' V hδ) X J e hX matrix_eq_zero_lem_168 he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
  exact hnb n (hb n ((hs n).trans (mul_le_mul_of_nonneg_right hn.le (hJ₀ n))))

end Arithmetic2.CurveReduction
