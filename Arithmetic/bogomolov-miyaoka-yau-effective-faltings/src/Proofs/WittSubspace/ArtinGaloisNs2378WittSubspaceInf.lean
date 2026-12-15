import Proofs.WittSubspace.ArtinGaloisNs2378SchemesCurves8
import Proofs.CoreArithmetic.SchemesCurvesNs12Matrix20
import Proofs.WittSubspace.SmoothCurveSeriesDerivCoeffEq

noncomputable section
namespace Arithmetic2.SmoothCurve.ArtinGaloisNs2378
open MilnorWood Module NumberField CoreArithmeticNs2162.MatrixLinearDefsNs SmoothCurve.SchemesCurvesNs12 WittSubspaceSeriesNs
open LaurentSeries (derivative)
open scoped LaurentSeries

private theorem witt_subspace_prop_of_inf_place_fin_place_lem_20 {F : Type} [Field F] [NumberField F] {g n m : ℕ} {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F} {h c : ℝ} (hh : MarkedHeightLe g χ h) (a : InfinitePlace F → F)
    (a' : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (ha' : ∀ v, a' v ≠ 0)
    (hinf : ∀ (E : Type) [Field E] [Algebra F E] (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E),
      IsMarkedDisc g χ (InfinitePlace.mk σ).1 ι μ →
        ‖σ (μ ^ m * algebraMap F E (a (InfinitePlace.mk (σ.comp (algebraMap F E)))))‖ ≤ c)
    (hfin : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (v : FinitePlace F) (w : FinitePlace E)
      (ι : A →ₐ[F] E⸨X⸩) (μ : E), (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → IsMarkedDisc g χ w.1 ι μ →
        w (μ ^ m * algebraMap F E (a' v)) ≤ 1)
    (h_step_hyp_45156 : {v : FinitePlace F | v (a' v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤
      m * h + finrank ℚ F * Real.log c := by
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, h_fin_place_log_eq_hyp_24, hsum⟩ := hh
  obtain ⟨h_sum_hyp_260, r, hr, h_step_hyp_31710⟩ := WittSubspaceWeightsNs4.MatrixLinearNs858 F E
  have hI : ∀ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      (a (w.comap (algebraMap F E)))) ≤ w.mult * (Real.log c - m * Real.log (w (μ w))) := by
    intro w
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨ι, hι⟩ := hμ w
    have hσ : InfinitePlace.mk (w.embedding.comp (algebraMap F E)) = w.comap (algebraMap F E) := by
      rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
    have hdisc : IsMarkedDisc g χ (InfinitePlace.mk w.embedding).1 ι (μ w) := by rwa [InfinitePlace.mk_embedding]
    have hb := hinf E w.embedding ι (μ w) hdisc
    rw [hσ, map_mul, map_pow, norm_mul, norm_pow, InfinitePlace.norm_embedding_eq,
      InfinitePlace.norm_embedding_eq] at hb
    have h1 : 0 < w (μ w) := InfinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E (a (w.comap (algebraMap F E)))) :=
      InfinitePlace.pos_iff.2 ((map_ne_zero _).2 (ha _))
    have hl := Real.log_le_log (by positivity) hb
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow] at hl
    rw [InfinitePlace.comap_apply]
    linarith
  have hF : ∀ w : FinitePlace E, Real.log (w (algebraMap F E (a' (r w)))) ≤ -(m * Real.log (w (ν w))) := by
    intro w
    obtain ⟨ι, hι⟩ := hν w
    have hb := hfin E (r w) w ι (ν w) (fun x => hr w x) hι
    have h1 : 0 < w (ν w) := FinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E (a' (r w))) := FinitePlace.pos_iff.2 ((map_ne_zero _).2 (ha' _))
    have hb' : w (ν w) ^ m * w (algebraMap F E (a' (r w))) ≤ 1 := by
      simpa only [show ∀ x : E, w x = w.1 x from fun _ => rfl, map_mul, map_pow] using hb
    have hl := Real.log_le_log (by positivity) hb'
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow, Real.log_one] at hl
    linarith
  obtain ⟨hfinite, hfeq⟩ := h_step_hyp_31710 a' h_step_hyp_45156
  have hsupp : ∀ {ι : Type} (f : ι → ℝ) (s : Set ι), s.Finite → (∀ i ∉ s, f i = 0) →
      Function.HasFiniteSupport f := fun f s hs hf =>
    hs.subset (Function.support_subset_iff'.2 hf)
  have h_sum_hyp_220 : ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E (a' (r w)))) ≤
      -(m * ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) := by
    rw [mul_finsum, ← finsum_neg_distrib]
    refine finsum_le_finsum (hsupp _ _ hfinite fun w hw => ?_) (hsupp _ _ h_fin_place_log_eq_hyp_24 fun w hw => ?_) hF
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
  have h_sum_hyp_244 : ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      (a (w.comap (algebraMap F E)))) ≤
      Real.log c * finrank ℚ E - m * ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) := by
    refine (Finset.sum_le_sum fun w _ => hI w).trans_eq ?_
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have h_step_hyp_39802 := h_sum_hyp_260 fun v => Real.log (v (a v))
  have IsPolyCoeffNatDegLePred6 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E, Nat.cast_mul]
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
  have h_le_hyp_5840 : (m : ℝ) * -(∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ m * (finrank F E * h) :=
    mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)
  rw [IsPolyCoeffNatDegLePred6] at h_sum_hyp_244
  refine le_of_mul_le_mul_left ?_ hpos
  linarith

theorem witt_subspace_eq_lem_2648 : CoreArithmeticStruct526 → IsSchemesCurvesIffPred42 → IsDerivIffPred2 → IsDerivValIffPred → IsAbelianHeightsLtPred42 → IsWittSubspaceLtPred36 := by
  intro hK hE h_finrank_le_hyp_28 h_step_hyp_36616 matrix_linear_eq_lem_10600 g n hg m M N hm
  have hG := hK.toCoreArithmeticStruct36
  obtain ⟨c, -, hc⟩ := matrix_linear_eq_lem_10600 g m M N hg
  refine ⟨Real.log c, fun F₀ F _ _ _ _ _ P σ h hgen hh => ?_⟩
  obtain ⟨j₀, hj⟩ := (hG.val_fld_3682 F₀ P.C).1 P.x
  obtain ⟨hA, I, hI, h0, -, -⟩ := hG.core_arithmetic_eq_lem_8334 F₀ P j₀ hj
  have := CoreArithmeticNs2162.SchemesCurvesNs8.combinatorics_graph_eq_lem_3814 hG.cells F₀ _ _ I hA h0
  obtain ⟨i, j, L, χ, -, hχ, hk⟩ := inj_exists_lem_10 hG hE σ hj hI
  have val_fld_2332 : WittSubspaceWeightsNs4.CoreArithmeticEchelonNs g (regularOff j) := by
    rw [L.ring, ← hgen]
    exact (core_arithmetic_prop_lem_2590.val_fld_158 hG.cells WittSubspaceWeightsNs4.MatrixLinearNs858 F₀ F _ 0 _ Fin.elim0 hA.2).1
  have IsCoreArithmeticEqPred2836 := finrank_prop_of_ideal_lem WittSubspaceWeightsNs4.MatrixLinearNs858 L.ring hA.2.1 hk (hh.2 j₀ I (hgen ▸ hg) hj hI)
  rw [hgen] at IsCoreArithmeticEqPred2836
  have computable_eq_lem_264 : FinPlaceCoeffStruct := core_arithmetic_prop_lem_2590.val_fld_3754 (WittSubspaceWeightsNs4.matrix_linear_eq_lem_7854 Genus.PolynomialRingsNs50.card_le_lem_4) WittSubspaceWeightsNs4.witt_subspace_eq_lem_3162
    core_arithmetic_prop_lem_2590.val_fld_6438 core_arithmetic_prop_lem_2590.clear
  rw [σ.divisor]
  have h_mem_hyp_2840 : IsFunctionField F σ.C.field := (hG.words' F σ.C).1
  obtain ⟨-, e, matrix_linear_eq_zero_lem_1192⟩ := hG.val_fld_5968 F σ.C
  have he : ∀ x, (e x).1.toSubring = localRing x := fun x => (matrix_linear_eq_zero_lem_1192 x).1
  have hPx := hG.val_fld_4942 F σ.C σ.x j L.above
  let Q : Fin n → ValuationSubring σ.C.field := fun i => (e (σ.y i).polynomial_rings_prop_lem_22).1
  have hPc : ∀ i, Over F (Q i) ∧ ∀ f (c : regularOff j), j f = c.1 →
      (Q i).valuation (f - algebraMap F σ.C.field (χ i c)) < 1 := fun i =>
    ⟨(e (σ.y i).polynomial_rings_prop_lem_22).2, fun f c hf => val_lt_lem_134 e he _ (hχ i f c hf)⟩
  have matrix_linear_eq_lem_8968 := witt_subspace_iff_lem_24 e he (fun i => (σ.y i).polynomial_rings_prop_lem_22) m
  intro t s a s' a' ht hs hs' hfin
  have core_arithmetic_eq_lem_1284 := (hPx.1 t).1 ht
  obtain ⟨hw0, hw, hwc, hc0⟩ := deriv_coeff_ne_zero_lem (F := F) core_arithmetic_eq_lem_1284 m
  have h_ne_hyp_304 : Transcendental F t := by
    intro halg
    obtain ⟨b, rfl⟩ := h_mem_hyp_2840.2 t halg
    have := val_fld_2332.1 _ ((regularOff j).algebraMap_mem b)
    rw [AlgHom.commutes] at core_arithmetic_eq_lem_1284
    omega
  have h_eq_hyp_1140 := h_step_hyp_36616 F σ.C.field h_mem_hyp_2840 j t m ⟨t, core_arithmetic_eq_lem_1284⟩ h_ne_hyp_304 hm n χ Q hPc
  have h_eq_hyp_9590 := h_finrank_le_hyp_28 F σ.C.field h_mem_hyp_2840 j t m ⟨t, core_arithmetic_eq_lem_1284⟩ h_ne_hyp_304 hm
  have key : ∀ (g : σ.C.field) (b : F), VanishesAt σ.x.polynomial_rings_prop_lem_22 (g - algebraMap F _ b) →
      (j g * derivative F (j t) ^ m).coeff 0 = b * (j t).coeff 1 ^ m := by
    intro g b core_arithmetic_eq_lem_15176
    obtain ⟨h1, h2⟩ := (hPx.2 g b).1 core_arithmetic_eq_lem_15176
    rw [(witt_subspace_prop_of_mono_lem hw0 hw h1).2, hwc, h2]
  have hle := witt_subspace_prop_of_inf_place_fin_place_lem_20 (m := m) (c := c) IsCoreArithmeticEqPred2836 (fun v => a v * (j t).coeff 1 ^ m) (fun v => a' v * (j t).coeff 1 ^ m)
    (fun v => mul_ne_zero (hs v).1.2.2 (pow_ne_zero _ hc0)) (fun v => mul_ne_zero (hs' v).1.2.2 (pow_ne_zero _ hc0))
    (fun E _ _ ρ ι μ hd => by
      rw [← key _ _ (hs _).1.2.1]
      exact hc F _ h_mem_hyp_2840 E j n χ ρ ι μ _ t core_arithmetic_eq_lem_1284 val_fld_2332 hd ((h_eq_hyp_1140 _).2 ⟨_, rfl, (matrix_linear_eq_lem_8968 _).1 (hs _).1.1⟩) ((hs _).2 _ rfl))
    (fun E _ _ _ v w ι μ hvw hd => by
      rw [← key _ _ (hs' v).1.2.1]
      exact computable_eq_lem_264 F E g n m _ χ v.1 w ι μ _ hg hm val_fld_2332 hvw hd ((h_eq_hyp_1140 _).2 ⟨_, rfl, (matrix_linear_eq_lem_8968 _).1 (hs' v).1.1⟩)
        ((h_eq_hyp_9590 v.1 (s' v)).2 (hs' v).2))
    ((fin_place_abs_iff_lem hc0 m a').2 hfin)
  rw [matrix_linear_prop_of_sum_lem_120 hc0 m a a' (fun v => (hs v).1.2.2) (fun v => (hs' v).1.2.2) hfin] at hle
  refine hle.trans_eq ?_
  rw [← Module.finrank_mul_finrank ℚ F₀ F, Nat.cast_mul]
  ring

end Arithmetic2.SmoothCurve.ArtinGaloisNs2378
