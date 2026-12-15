module
public import Proofs.ConvexMeasure.ConvexMeasureNs1018ConvexMeasureZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs936ConvexMeasureZmod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1536

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.PolynomialRingsNs34

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

private theorem artin_galois_prop_lem_182 {Γ ι : Type} {T : towerBound → Γ} (f : ι → W.M.F) (hf : ∀ j, ConvexMeasureConeNs2 T (f j)) :
    ∀ l : List ι, ConvexMeasureConeNs2 T ((l.map f).foldr (· ⊞₂ ·) 0)
  | [] => (closed_abs_eq_lem_2 T).1.zero
  | a :: l => (closed_abs_eq_lem_2 T).1.box _ (hf a) _ (artin_galois_prop_lem_182 f hf l)

private theorem convex_measure_eq_of_abs_lem_26 {Γ ι : Type} {T : towerBound → Γ} (hT : Loc T) (η : CurveReduction p W.M)
    (h_step_hyp_15458 : ∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η) (s : OnePoint (AlgClosureLoc6 p)) (f : ι → W.M.F)
    (hf : ∀ j, ConvexMeasureConeNs2 T (f j)) (j₀ : ι) :
    ∀ l : List ι, j₀ ∈ l → ConvexMeasureNs1422.convex_measure_le_lem_46 s (f j₀) η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s ((l.map f).foldr (· ⊞₂ ·) 0) η
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    by_cases ha : a = j₀
    · subst ha
      have hb := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 η s (f a) ((l.map f).foldr (· ⊞₂ ·) 0)
      have h0 := h_step_hyp_15458 _ (ConvexMeasureConeNs2.convex_measure_eq_lem_7594 (artin_galois_prop_lem_182 f hf l) hT)
      linarith
    · have hl : j₀ ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm ha
        · exact h
      have ih := convex_measure_eq_of_abs_lem_26 hT η h_step_hyp_15458 s f hf j₀ l hl
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090]
      have hb := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 η s ((l.map f).foldr (· ⊞₂ ·) 0) (f a)
      have h0 := h_step_hyp_15458 _ (ConvexMeasureConeNs2.convex_measure_eq_lem_7594 (hf a) hT)
      linarith

private theorem convex_measure_le_lem_78 {Γ ι : Type} [Fintype ι] {T : towerBound → Γ} (hT : Loc T) (η : CurveReduction p W.M)
    (h_step_hyp_15458 : ∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η) (s : OnePoint (AlgClosureLoc6 p)) (f : ι → W.M.F)
    (hf : ∀ j, ConvexMeasureConeNs2 T (f j)) (j₀ : ι) {e : W.M.F} (he : ConvexMeasureNs956 e) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s (f j₀) η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (core_arithmetic_prop_lem_1546 Finset.univ f ⊞₂ e) η := by
  have h1 : ConvexMeasureNs1422.convex_measure_le_lem_46 s (f j₀) η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (core_arithmetic_prop_lem_1546 Finset.univ f) η :=
    convex_measure_eq_of_abs_lem_26 hT η h_step_hyp_15458 s f hf j₀ _ (Finset.mem_toList.2 (Finset.mem_univ _))
  have h2 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 η s (core_arithmetic_prop_lem_1546 Finset.univ f) e
  have h3 := h_step_hyp_15458 e he
  linarith

private theorem sum_le_of_zmod_lem_18 (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → W.M.F) (u : W.M.F)
    (s : OnePoint (ZMod p)) : ∑ w ∈ N, tensorLiouvilleDef_126 (z w) u ≤ tensorLiouvilleDef_126 (zmodDef_6 p N z s) u := by
  have h1 := sum_le_of_zmod_lem_36 N z u
  have h2 := ConvexMeasureNs1422.convex_measure_le_lem_186 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) (zmodDef_324 N z) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s)
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472, convex_measure_prop_of_zmod_lem_106] at h2
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (zmodDef_6 p N z s) u]
  linarith

private theorem core_arithmetic_eq_of_zmod_lem_212 {ι : Type} [Fintype ι] [DecidableEq ι] {G : towerBound → ι → ZMod (p ^ n)} (h : MatrixLinearNs1134 G)
    (i : ι) : MatrixLinearNs1134 fun ω => G ω i :=
  h.comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i) fun x => ⟨fun _ => x, rfl⟩)

private theorem convex_measure_eq_of_zmod_lem_432 {ι : Type} [Fintype ι] [DecidableEq ι] {G G' : towerBound → ι → ZMod (p ^ n)}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 G G')) (i : ι) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => G ω i) fun ω => G' ω i) :=
  h.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i).prodMap
    (Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i)) fun x => ⟨(fun _ => x.1, fun _ => x.2), rfl⟩)

private theorem convex_measure_eq_lem_1398 {Γ Δ Θ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ} {T : towerBound → Θ} (h : IsConvexMeasureEqPred184 Z Z')
    (h' : IsConvexMeasureEqPred184 Z' T) : IsConvexMeasureEqPred184 Z T :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

private theorem convex_measure_prop_of_zmod_lem_208 {Γ : Type} {T : towerBound → Γ} {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (hT : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E₁ E₂) T) (v : OnePoint (ZMod p)) :
    ConvexMeasureConeNs2 T (zmodDef_164 S n a c E₁ E₂ v) := by
  obtain ⟨hu, hf, -⟩ := matrix_linear_prop_of_zmod_lem_22 (p := p) hE v
  have h1 : ConvexMeasureConeNs2 T (primeZmodDef_20 S n a (absZmodDef_14 E₁ E₂ v)) :=
    (AnalyticZeroFree.ConvexMeasureNs682.convex_measure_prop_of_zmod_lem_124 S ha (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hu)).mono
      (convex_measure_eq_lem_1398 (convex_measure_eq_lem_1398 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _) hf) hT)
  have h2 : ConvexMeasureConeNs2 T (primeZmodDef_20 S n c (absZmodDef_26 E₁ E₂ v)) :=
    (AnalyticZeroFree.ConvexMeasureNs682.convex_measure_prop_of_zmod_lem_124 S hc (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hu)).mono
      (convex_measure_eq_lem_1398 (convex_measure_eq_lem_1398 (CombinatoricsGraphNs104.inj_eq_lem_156 _ _) hf) hT)
  exact (closed_abs_eq_lem_2 T).1.box _ h1 _ h2

open Classical in
private theorem convex_measure_prop_of_card_zmod_lem_60 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∀ η' : CurveReduction p W.M, (∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η') →
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (zmodDef_164 S n (σ • a) (σ • c) E₁ E₂ v) η' ≤
        ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z v) η')
    (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∀ η' : CurveReduction p W.M, (∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η') →
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (v₀ : OnePoint (ZMod p)))
          (zmodDef_164 S n (IsPrimeZmodLtPred4 n fun _ => lo) 0 E₁ E₂ (v₀ : OnePoint (ZMod p))) η' ≤
        ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (v₀ : OnePoint (ZMod p))) (z v₀) η')
    (s : OnePoint (ZMod p))
    (h_step_hyp_8682 : 8 * √(n : ℝ) * norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * primePrimeDef_20 p n a c - sumIntegralZmodDef_2 p n a c + lo * mass_2 p n a - 2 ≤
      tensorLiouvilleDef_126 (zmodDef_6 p (insert (v₀ : OnePoint (ZMod p)) N) z s) (zmodDef_164 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : zmodDef_164 S 0 a c E₁ E₂ s = 0 := by
      unfold zmodDef_164 convexMeasureDef_462
      rw [AnalyticZeroFree.Cone.ConvexMeasureNs448.convex_measure_eq_zero_of_zmod_lem_30, AnalyticZeroFree.Cone.ConvexMeasureNs448.convex_measure_eq_zero_of_zmod_lem_30, convex_measure_eq_lem_2852]
    rw [hl]
    simp [primePrimeDef_20, sumIntegralZmodDef_2, matrixMatrixDef_4, AnalyticZeroFree.Cone.mass_2]
  · have hcard : (insert (v₀ : OnePoint (ZMod p)) N).card = N.card + 1 := Finset.card_insert_of_notMem hv₀
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert (v₀ : OnePoint (ZMod p)) N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨artinGaloisDef_1574, h_ne_hyp_74⟩ : ∃ artinGaloisDef_1574 : OnePoint (ZMod p) → Fin 3,
        ∀ v, artinGaloisDef_1574 v = if v = (v₀ : OnePoint (ZMod p)) then 1 else 0 := ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert (v₀ : OnePoint (ZMod p)) N, ∀ η' : CurveReduction p W.M,
        (∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η') →
        ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (zmodDef_164 S n (ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasurePairNs.primeAbsAbsDef n σ lo hi a (artinGaloisDef_1574 v))
          (ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasurePairNs.absPrimeAbsDef_4 σ c (artinGaloisDef_1574 v)) E₁ E₂ v) η' ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z v) η' := by
      intro v core_arithmetic_eq_lem_15176
      rcases Finset.mem_insert.1 core_arithmetic_eq_lem_15176 with rfl | h_card_hyp_180
      · rw [h_ne_hyp_74, if_pos rfl]
        exact hz₀
      · have coeff_ne_zero_of_val_lem : v ≠ (v₀ : OnePoint (ZMod p)) := fun h => hv₀ (h ▸ h_card_hyp_180)
        rw [h_ne_hyp_74, if_neg coeff_ne_zero_of_val_lem]
        exact hz v h_card_hyp_180
    have h := ArtinDedekindLSeries.ConvexMeasureNs936.convex_measure_prop_of_card_zmod_lem_46 S hW ha hc hac polynomial_rings_lt_lem_106 hσ hlo hlh hhi hsupp hE hn
      (insert (v₀ : OnePoint (ZMod p)) N) artinGaloisDef_1574 hp' z hz' s h_step_hyp_8682
    rw [Finset.sum_insert hv₀] at h
    have hs : ∑ v ∈ N, ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasurePairNs.measurablePrimeAbsDef p n σ lo hi a c (artinGaloisDef_1574 v) =
        ∑ _v ∈ N, ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasurePairNs.measurablePrimeAbsDef p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v h_card_hyp_180 => by
        rw [h_ne_hyp_74, if_neg (fun h : v = (v₀ : OnePoint (ZMod p)) => hv₀ (h ▸ h_card_hyp_180))]
    have h0 : ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasurePairNs.measurablePrimeAbsDef p n σ lo hi a c 0 = σ * primePrimeDef_20 p n a c := rfl
    have h1 : ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasurePairNs.measurablePrimeAbsDef p n σ lo hi a c (artinGaloisDef_1574 (v₀ : OnePoint (ZMod p))) =
        lo * mass_2 p n a := by
      rw [h_ne_hyp_74, if_pos rfl]
      rfl
    have h2 : ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((a m μ : ℝ) - c m μ) * μ ∂zmodDef_38 p = sumIntegralZmodDef_2 p n a c := rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1, h2] at h
    linarith

open Classical in
theorem convex_measure_prop_lem_1368 (hW : IsConvexMeasureIffPred8) {Pl h_step_hyp_49496 : Type} [Fintype Pl] [Fintype h_step_hyp_49496]
    {a c : Pl → ℕ → ℝ → ℝ≥0} {d : h_step_hyp_49496 → ℕ → ℝ → ℝ≥0}
    (ha : ∀ π, ConvexMeasureNs1910 n (a π)) (hc : ∀ π, ConvexMeasureNs1910 n (c π)) (hd : ∀ i, ConvexMeasureNs1910 n (d i))
    (hac : ∀ π m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c π m μ ≤ a π m μ ∧ a π (m + 1) μ ≤ c π m μ)
    (polynomial_rings_lt_lem_106 : ∀ π m μ, a π m μ ≤ 1) (core_arithmetic_eq_lem_3242 : ∀ i m μ, d i m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ π m μ, a π m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)
    (h_ne_zero_hyp_1618 : ∀ i m μ, d i m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)
    (E₁ E₂ : Pl → towerBound → ZMod (p ^ n)) (F : h_step_hyp_49496 → towerBound → ZMod (p ^ n))
    (hE : MatrixLinearNs1134 fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
    (N : Finset (OnePoint (ZMod p))) (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, ConvexMeasureNs956 e ∧
      z v = core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim (fun π => zmodDef_164 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => primeZmodDef_20 S n (σ • d i) (F i))) ⊞₂ e)
    (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∃ e : W.M.F, ConvexMeasureNs956 e ∧
      z v₀ = core_arithmetic_prop_lem_1546 Finset.univ (fun π => zmodDef_164 S n (IsPrimeZmodLtPred4 n fun _ => lo) 0 (E₁ π) (E₂ π) v₀) ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert (v₀ : OnePoint (ZMod p)) N)
    (h_step_hyp_8682 : 8 * √(n : ℝ) * norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * (∑ π, primePrimeDef_20 p n (a π) (c π) + ∑ i, matrixMatrixDef_4 p n (d i) (d i)) - ∑ π, sumIntegralZmodDef_2 p n (a π) (c π) +
        lo * ∑ π, mass_2 p n (a π) - 2 * Fintype.card Pl ≤
      tensorLiouvilleDef_126 (zmodDef_6 p (insert (v₀ : OnePoint (ZMod p)) N) z s)
        (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim (fun π => zmodDef_164 S n (a π) (c π) (E₁ π) (E₂ π) s)
          (fun i => primeZmodDef_20 S n (d i) (F i)))) := by
  classical
  have hT : Loc fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)) := hE.1
  obtain ⟨h_mem_hyp_3324, h_step_hyp_44988, h_step_hyp_26658⟩ := (convex_measure_iff_lem_102 (E := fun o π => E₁ π o)
    (E' := mvpoly_poly_eq_lem_28 (fun o π => E₂ π o) fun o i => F i o)).1 hE
  have h_step_hyp_6948 : MatrixLinearNs1134 fun o π => E₂ π o := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_44988
  have h_det_ne_zero_hyp_60 : MatrixLinearNs1134 fun o i => F i o := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_44988
  have hAB : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o π => E₁ π o) fun o π => E₂ π o) :=
    convex_measure_iff_lem_102.2 ⟨h_mem_hyp_3324, h_step_hyp_6948, h_step_hyp_26658.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _)⟩
  have PolynomialRingsNs994 : ∀ π, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E₁ π) (E₂ π)) := fun π => convex_measure_eq_of_zmod_lem_432 hAB π
  have PolynomialRingsNs2000 : ∀ i, MatrixLinearNs1134 (F i) := fun i => core_arithmetic_eq_of_zmod_lem_212 h_det_ne_zero_hyp_60 i
  have h_step_hyp_44834 : ∀ π, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (E₁ π) (E₂ π))
      (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o))) := by
    intro π ω ω' h
    simp only [Prod.mk.injEq] at h
    show (E₁ π ω, E₂ π ω) = (E₁ π ω', E₂ π ω')
    rw [show E₁ π ω = E₁ π ω' from congrFun h.1 π, show E₂ π ω = E₂ π ω' from congrFun h.2.1 π]
  have h_step_hyp_10810 : ∀ i, IsConvexMeasureEqPred184 (F i) (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o))) := by
    intro i ω ω' h
    simp only [Prod.mk.injEq] at h
    exact congrFun h.2.2 i
  have h_step_hyp_21172 : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have hbl : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 n fun _ => lo) := ConvexMeasureNs794.ConvexMeasureNs1234.abs_lt_lem_156 n lo
  have artin_galois_le_lem_1872 : ∀ (v : OnePoint (ZMod p)) j, ConvexMeasureConeNs2 (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (Sum.elim (fun π => zmodDef_164 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => primeZmodDef_20 S n (σ • d i) (F i)) j) := by
    intro v j
    rcases j with π | i
    · exact convex_measure_prop_of_zmod_lem_208 S (AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 σ (ha π)) (AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 σ (hc π)) (PolynomialRingsNs994 π)
        (h_step_hyp_44834 π) v
    · exact (AnalyticZeroFree.ConvexMeasureNs682.convex_measure_prop_of_zmod_lem_124 S (AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 σ (hd i)) (PolynomialRingsNs2000 i)).mono (h_step_hyp_10810 i)
  have polynomial_rings_mem_lem_416 : ∀ π, ConvexMeasureConeNs2 (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (zmodDef_164 S n (IsPrimeZmodLtPred4 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p))) :=
    fun π => convex_measure_prop_of_zmod_lem_208 S hbl h_step_hyp_21172 (PolynomialRingsNs994 π) (h_step_hyp_44834 π) _
  have CombinatoricsGraphNs350 : ∀ π, (N.card : ℝ) * σ * primePrimeDef_20 p n (a π) (c π) - sumIntegralZmodDef_2 p n (a π) (c π) +
      lo * mass_2 p n (a π) - 2 ≤
      tensorLiouvilleDef_126 (zmodDef_6 p (insert (v₀ : OnePoint (ZMod p)) N) z s) (zmodDef_164 S n (a π) (c π) (E₁ π) (E₂ π) s) := by
    intro π
    refine convex_measure_prop_of_card_zmod_lem_60 S hW (ha π) (hc π) (hac π) (polynomial_rings_lt_lem_106 π) hlo hlh hhi (hsupp π) (PolynomialRingsNs994 π) N
      hσ hp z ?_ v₀ hv₀ ?_ s h_step_hyp_8682
    · intro v core_arithmetic_eq_lem_15176 η' matrix_linear_eq_lem_8968
      obtain ⟨e, he, h_step_hyp_40174⟩ := hz v core_arithmetic_eq_lem_15176
      rw [h_step_hyp_40174]
      exact convex_measure_le_lem_78 hT η' matrix_linear_eq_lem_8968 _ _ (artin_galois_le_lem_1872 v) (Sum.inl π) he
    · intro η' matrix_linear_eq_lem_8968
      obtain ⟨e, he, h_step_hyp_40174⟩ := hz₀
      rw [h_step_hyp_40174]
      exact convex_measure_le_lem_78 hT η' matrix_linear_eq_lem_8968 _ _ polynomial_rings_mem_lem_416 π he
  have idle : ∀ i, (N.card : ℝ) * σ * matrixMatrixDef_4 p n (d i) (d i) ≤
      tensorLiouvilleDef_126 (zmodDef_6 p (insert (v₀ : OnePoint (ZMod p)) N) z s) (primeZmodDef_20 S n (d i) (F i)) := by
    intro i
    have hu : ConvexMeasureNs956 (primeZmodDef_20 S n (d i) (F i)) :=
      ConvexMeasureConeNs2.convex_measure_eq_lem_7594 (AnalyticZeroFree.ConvexMeasureNs682.convex_measure_prop_of_zmod_lem_124 S (hd i) (PolynomialRingsNs2000 i)) (PolynomialRingsNs2000 i).1
    have hsum := sum_le_of_zmod_lem_18 (insert (v₀ : OnePoint (ZMod p)) N) z (primeZmodDef_20 S n (d i) (F i)) s
    rw [Finset.sum_insert hv₀] at hsum
    have hpos : ∀ {a' : ℕ → ℝ → ℝ≥0} {E : towerBound → ZMod (p ^ n)}, ConvexMeasureNs1910 n a' → MatrixLinearNs1134 E →
        0 ≤ tensorLiouvilleDef_126 (primeZmodDef_20 S n (d i) (F i)) (primeZmodDef_20 S n a' E) := fun ha' h_exp_le_hyp_114 => by
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
      exact core_arithmetic_lt_lem_72 S ha' h_exp_le_hyp_114 hu
    have h_step_hyp_45128 : ∀ {a' c' : ℕ → ℝ → ℝ≥0}, ConvexMeasureNs1910 n a' → ConvexMeasureNs1910 n c' → ∀ v π,
        0 ≤ tensorLiouvilleDef_126 (primeZmodDef_20 S n (d i) (F i)) (zmodDef_164 S n a' c' (E₁ π) (E₂ π) v) := by
      intro a' c' ha' hc' v π
      obtain ⟨h_log_le_hyp_854, -, -⟩ := matrix_linear_prop_of_zmod_lem_22 (p := p) (PolynomialRingsNs994 π) v
      have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (primeZmodDef_20 S n (d i) (F i)) (primeZmodDef_20 S n a' (absZmodDef_14 (E₁ π) (E₂ π) v))
        (primeZmodDef_20 S n c' (absZmodDef_26 (E₁ π) (E₂ π) v))
      have h2 := hpos ha' (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_log_le_hyp_854)
      have h3 := hpos hc' (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_log_le_hyp_854)
      exact le_trans (by linarith) h1
    have coreArithmeticDef_2740 : ∀ w ∈ N, (σ : ℝ) * matrixMatrixDef_4 p n (d i) (d i) ≤ tensorLiouvilleDef_126 (z w) (primeZmodDef_20 S n (d i) (F i)) := by
      intro w hw
      obtain ⟨e, he, h_step_hyp_40174⟩ := hz w hw
      rw [h_step_hyp_40174, CoreArithmeticNs3666.convex_measure_eq_lem_500]
      have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (primeZmodDef_20 S n (d i) (F i)) (core_arithmetic_prop_lem_1546 Finset.univ
        (Sum.elim (fun π => zmodDef_164 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w)
          (fun i => primeZmodDef_20 S n (σ • d i) (F i)))) e
      have h2 := PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 (primeZmodDef_20 S n (d i) (F i)) Finset.univ
        (Sum.elim (fun π => zmodDef_164 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w)
          (fun i => primeZmodDef_20 S n (σ • d i) (F i)))
      rw [Fintype.sum_sum_type] at h2
      simp only [Sum.elim_inl, Sum.elim_inr] at h2
      have h3 : 0 ≤ tensorLiouvilleDef_126 (primeZmodDef_20 S n (d i) (F i)) e := core_arithmetic_lt_lem_72 S (hd i) (PolynomialRingsNs2000 i) he
      have h4 : 0 ≤ ∑ π, tensorLiouvilleDef_126 (primeZmodDef_20 S n (d i) (F i)) (zmodDef_164 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w) :=
        Finset.sum_nonneg fun π _ =>
          h_step_hyp_45128 (AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 σ (ha π)) (AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 σ (hc π)) w π
      have h5 : tensorLiouvilleDef_126 (primeZmodDef_20 S n (d i) (F i)) (primeZmodDef_20 S n (σ • d i) (F i)) ≤
          ∑ i', tensorLiouvilleDef_126 (primeZmodDef_20 S n (d i) (F i)) (primeZmodDef_20 S n (σ • d i') (F i')) :=
        Finset.single_le_sum (f := fun i' => tensorLiouvilleDef_126 (primeZmodDef_20 S n (d i) (F i)) (primeZmodDef_20 S n (σ • d i') (F i')))
          (fun i' _ => hpos (AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 σ (hd i')) (PolynomialRingsNs2000 i')) (Finset.mem_univ i)
      have core_arithmetic_eq_lem_23628 : tensorLiouvilleDef_126 (primeZmodDef_20 S n (d i) (F i)) (primeZmodDef_20 S n (σ • d i) (F i)) = σ * matrixMatrixDef_4 p n (d i) (d i) := by
        rw [artin_galois_mem_lem_746 S (hd i) σ (PolynomialRingsNs2000 i), CoreArithmeticNs3666.convex_measure_eq_lem_5064, convex_measure_eq_lem_6076 S (hd i) (hd i) (PolynomialRingsNs2000 i)]
      linarith
    have schemes_curves_eq_lem_3492 : 0 ≤ tensorLiouvilleDef_126 (z v₀) (primeZmodDef_20 S n (d i) (F i)) := by
      obtain ⟨e, he, h_step_hyp_40174⟩ := hz₀
      rw [h_step_hyp_40174, CoreArithmeticNs3666.convex_measure_eq_lem_500]
      have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (primeZmodDef_20 S n (d i) (F i)) (core_arithmetic_prop_lem_1546 Finset.univ
        (fun π => zmodDef_164 S n (IsPrimeZmodLtPred4 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p)))) e
      have h2 := PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 (primeZmodDef_20 S n (d i) (F i)) Finset.univ
        (fun π => zmodDef_164 S n (IsPrimeZmodLtPred4 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p)))
      have h3 : 0 ≤ tensorLiouvilleDef_126 (primeZmodDef_20 S n (d i) (F i)) e := core_arithmetic_lt_lem_72 S (hd i) (PolynomialRingsNs2000 i) he
      have h4 : 0 ≤ ∑ π, tensorLiouvilleDef_126 (primeZmodDef_20 S n (d i) (F i))
          (zmodDef_164 S n (IsPrimeZmodLtPred4 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p))) :=
        Finset.sum_nonneg fun π _ => h_step_hyp_45128 hbl h_step_hyp_21172 _ π
      linarith
    have hN := Finset.sum_le_sum coreArithmeticDef_2740
    rw [Finset.sum_const, nsmul_eq_mul] at hN
    linarith
  have h_eq_hyp_1326 := PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 (zmodDef_6 p (insert (v₀ : OnePoint (ZMod p)) N) z s) Finset.univ
    (Sum.elim (fun π => zmodDef_164 S n (a π) (c π) (E₁ π) (E₂ π) s) (fun i => primeZmodDef_20 S n (d i) (F i)))
  rw [Fintype.sum_sum_type] at h_eq_hyp_1326
  simp only [Sum.elim_inl, Sum.elim_inr] at h_eq_hyp_1326
  have hP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => CombinatoricsGraphNs350 π
  have hI := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => idle i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hP hI
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1536
