module
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Chain2
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ} (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)

include hA in
theorem convex_measure_eq_zero_lem_510 (a : ℕ) : ConvexMeasureNs1472 d n C₀ 0 a 0 := by
  filter_upwards [convex_measure_le_lem_2518, convex_measure_lt_lem_288] with s ht pos 𝒮 V _ _
  refine ⟨0, (IsRat.mvpoly_poly_eq_lem_20 hA).mono (by linarith [ht.1]) (by simp),
    ConvexMeasureNs2124.core_arithmetic_eq_lem_180 (pos.1 a).le fun p E hE => le_of_eq_of_le ?_ (pos.1 a).le⟩
  change dist _ ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G 0 E)) = 0
  rw [(𝒮 p).T.convex_measure_eq_zero_lem_32 E hE.1, ConvexMeasureIncNs.convex_measure_eq_zero_lem_332, ← norm_integral_eq_of_measurable_lem, (convex_measure_eq_lem_1674 p.1 0).2]
  simp [norm_integral_eq_of_measurable_lem]

include h₀
theorem convex_measure_exists_lem_262 {j a c : ℕ} (h : ConvexMeasureNs1472 d n C₀ j a c) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ 𝒮 : ConvexMeasureNs1988 A n C₀ s,
    ∃ (B : convexMeasureDef_764 s n C₀ j) (G : A.M.F), ConvexMeasureNs2 d 𝒮 B G (s.coreArithmeticDef_1504 a) (s.lam ^ c) := by
  filter_upwards [h, convex_measure_le_lem_174 n h₀] with s hL h_eq_hyp_5914 𝒮
  set q := s.matrix_linear_le_lem_4 n C₀ (ex n j + 1)
  set q' := s.matrix_linear_le_lem_4 n C₀ (ex n j)
  have : NeZero q' := ⟨by have := s.convex_measure_le_lem_1610 n C₀ (ex n j); omega⟩
  have hV : ∀ ω, |(core_arithmetic_iff_lem_206 (artinGaloisDef_50 q' 0) ω : ℝ)| ≤ q' := fun ω => by
    rw [core_arithmetic_iff_lem_206, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  obtain ⟨G, hG, lift⟩ := hL 𝒮 _ (h_eq_hyp_5914 _ 0 (convex_measure_le_lem_2222 n j)) hV
  obtain ⟨I, hI⟩ := convex_measure_exists_lem_76 hG.fin
  obtain ⟨val_fld_4726, hX⟩ := convex_measure_exists_lem_64 q (insert (val_iff_lem_8 q' 0) I)
  obtain ⟨B, rfl, hY⟩ := polynomial_rings_exists_lem_66 (s.convex_measure_le_lem_1610 n C₀ _) (s.convex_measure_le_lem_1610 n C₀ _)
    (fun e => hX (Finset.mem_insert.2 (Or.inl e)))
  refine ⟨B, G, hG, ?_, I, hI, fun e => hX (Finset.mem_insert_of_mem e)⟩
  rw [Box.Y, hY]
  exact lift

theorem convex_measure_le_lem_2682 : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ)
    (G : A.M.F), 1 ≤ k → ε < 1 →
    ConvexMeasureNs256 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (core_arithmetic_iff_lem_206 (artinGaloisDef_50 (s.matrix_linear_le_lem_4 n C₀ k) l)) → norm_integral_eq_of_measurable_lem G ≤ 2 := by
  filter_upwards [convex_measure_lt_lem_312 h₀, zmod_prop_lem_40 n h₀, prime_le_lem n]
    with s hP hat hG 𝒮 j hj k l ε G hk hε hL
  obtain ⟨p, hp⟩ := ConvexMeasureNs2124.core_arithmetic_eventually_of_abs_lem hL hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  rw [← (convex_measure_eq_lem_1674 p.1 G).2]
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1, ((𝒮 p).convex_measure_eq_zero_lem_978 ((𝒮 p).T.G j E)).2,
    combinatorics_graph_le_lem_1850 (A.primeDef_126 p.1 G) ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E))]

include hA
theorem convex_measure_exists_lem_534 (k c : ℕ) (hk : 2 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s)
    {q q' : ℕ} (B : Box q q') (z : A.M.F) (R : ℝ) (coeff_exists_lem_24 : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' →
    ConvexMeasurePermNs s q → ConvexMeasurePermNs s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) (coeff_exists_lem_24 p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (absDef_484 B.X w) ≤ s.convexMeasureDef_126 2 ∧
      norm_integral_eq_of_measurable_lem w ≤ 3 * norm_integral_eq_of_measurable_lem z + s.lam * s.t / 5 + 20 ∧ ConvexMeasureNs2124 (s.convexMeasureDef_126 1) fun p =>
        let e := 3 * dist (A.primeDef_126 p.1 z) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p)) + 20
        let u := IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B (coeff_exists_lem_24 p)
        dist (B.g 6 • A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (absDef_484 B.MatrixLinearNs2568 u)) ≤ e ∧ norm_integral_eq_of_measurable_lem (absDef_564 u) ≤ e ∧
          norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 B.MatrixLinearNs2568 u)) ≤ e := by
  obtain ⟨C₁, hQ⟩ := log_eventually_lem_24 (n := n) hA h₀ k
  refine ⟨c + C₁ + 1, ?_⟩
  filter_upwards [convex_measure_lt_lem_328, hQ, convex_measure_le_lem_3066 1 c] with s hs hQ matrix_eq_zero_lem_168 𝒮 q q' B z R coeff_exists_lem_24 hq hq' sq sq' hz hR fix
  unfold ConvexMeasurePermNs at sq sq'
  have ht := hs.convex_measure_le_lem_750
  have root : √(Real.log q + Real.log q') ≤ s.t / 10 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  obtain ⟨w, hw, hX, hn, h_step_hyp_26672⟩ := hQ 𝒮 B z R _ coeff_exists_lem_24 hq hq' (by nlinarith) hz
    (by linarith [hs.convex_measure_le_lem_26 k]) (by linarith) fix
  refine ⟨w, hw.mono (by linarith [hs.convex_measure_le_lem_4136, hs.artin_galois_le_of_nat_deg_lem hk, hs.convex_measure_le_lem_26 k]) ?_,
    hX.trans (hs.convex_measure_le_lem_3056 hk), by nlinarith [hs.tendsto_eventually_lem_46], h_step_hyp_26672.mono (hs.convex_measure_le_lem_3056 (by omega)) fun _ h => h⟩
  linarith [hs.convex_measure_le_lem_766 (show c < c + C₁ + 1 by omega), hs.convex_measure_le_lem_766 (show C₁ < c + C₁ + 1 by omega),
    hs.convex_measure_le_lem_26 (c + C₁ + 1)]

omit hA h₀ in
theorem convex_measure_exists_of_prime_lem_2 {p : Nat.Primes} {lam η : ℝ} (S : ConvexMeasureIncNs (p := p) (A.res p) n lam η) {q q' : ℕ}
    [NeZero q] (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0}
    (hw : ConvexMeasureExactNs w R) (h_coeff_eq_hyp_48 : PolynomialRingsNs1658 S.T j δ (IsConvexMeasureIffPred24 B.MatrixLinearNs2568 (absDef_484 B.MatrixLinearNs2568 u)))
    (sum_ne_zero_of_abs_lem : dist (B.g 6 • A.primeDef_126 p w) (S.convexMeasureDef_4 (absDef_484 B.MatrixLinearNs2568 u)) ≤ e) :
    ∃ yo, PolynomialRingsNs1658 S.T j (δ + 4 * e) yo ∧ ConvexMeasureExactNs (yo B.X) R ∧
      dist (A.primeDef_126 p w) (S.convexMeasureDef_4 (yo B.X)) ≤ e := by
  set v := absDef_484 B.MatrixLinearNs2568 u
  have core_arithmetic_exists_of_abs_lem_6 : ConvexMeasureConeNs2 B.MatrixLinearNs2568 v := convex_measure_le_lem_1530 B.MatrixLinearNs2568 u
  have back : IsConvexMeasureIffPred24 B.MatrixLinearNs2568 v B.X = (B.g 6)⁻¹ • v := by
    have := convex_measure_exists_lem_258 core_arithmetic_exists_of_abs_lem_6 (B.g 6)⁻¹
    rwa [show convex_measure_eq_lem_1760 (B.g 6)⁻¹ B.MatrixLinearNs2568 = B.X by rw [Box.MatrixLinearNs2568, core_arithmetic_eq_lem_12090]] at this
  set r := A.primeDef_126 p w
  have hr : r.convex_measure_le_lem_8 R = r := ConvexMeasureExactNs.convex_measure_le_lem_2782 ((convex_measure_prop_lem_1016 p (δ := 0)).1 hw)
  have hx : dist r (S.convexMeasureDef_4 (IsConvexMeasureIffPred24 B.MatrixLinearNs2568 v B.X)) ≤ e := by
    rwa [back, ConvexMeasureIncNs.convex_measure_eq_lem_6066, ← dist_smul (B.g 6), smul_inv_smul]
  have IsSumZmodLePred8 : ∀ x y : (A.res p).M.F, dist (x.convex_measure_le_lem_8 R) (y.convex_measure_le_lem_8 R) ≤ dist x y := fun x y => by
    simpa using (FilteredRingGrading.abs_integral_eq_lem_10 R).dist_le_mul x y
  have hc : dist r (S.convexMeasureDef_4 ((IsConvexMeasureIffPred24 B.MatrixLinearNs2568 v B.X).convex_measure_le_lem_8 R)) ≤ e := by
    rw [ConvexMeasureIncNs.convex_measure_eq_lem_3000, ← hr]
    exact (IsSumZmodLePred8 _ _).trans (hr.symm ▸ hx)
  have move : dist (IsConvexMeasureIffPred24 B.MatrixLinearNs2568 v B.X) ((IsConvexMeasureIffPred24 B.MatrixLinearNs2568 v B.X).convex_measure_le_lem_8 R) ≤ 2 * e := by
    rw [← ConvexMeasureIncNs.prime_iff_lem_38 S, ConvexMeasureIncNs.convex_measure_eq_lem_3000]
    linarith [dist_triangle_left (S.convexMeasureDef_4 (IsConvexMeasureIffPred24 B.MatrixLinearNs2568 v B.X)) ((S.convexMeasureDef_4 (IsConvexMeasureIffPred24 B.MatrixLinearNs2568 v B.X)).convex_measure_le_lem_8 R) r,
      (ConvexMeasureIncNs.convex_measure_eq_lem_3000 S R _) ▸ hc]
  have eqv : Eqv fun X : towerBound → ZMod q => (IsConvexMeasureIffPred24 B.MatrixLinearNs2568 v X).convex_measure_le_lem_8 R := fun g X hX => by
    rw [convex_measure_eq_lem_6926, h_coeff_eq_hyp_48.eqv g X hX]
  refine ⟨fun X => (IsConvexMeasureIffPred24 B.MatrixLinearNs2568 v X).convex_measure_le_lem_8 R, ?_, convex_measure_eq_lem_1712 R _, hc⟩
  exact (PolynomialRingsNs1658.sum_ne_zero_of_abs_lem h_coeff_eq_hyp_48 eqv (convex_measure_eq_lem_2088 hq _) move).mono (by linarith)

theorem mvpoly_poly_eq_lem (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j : ℕ),
    j < n →
    ∀ (B : convexMeasureDef_764 s n C₀ j) (G : A.M.F), ConvexMeasureNs2 d 𝒮 B G (s.coreArithmeticDef_1504 a) (s.lam ^ c) →
    ∃ y, MatrixLinearStateNs d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.coreArithmeticDef_1504 a') ∧ norm_integral_eq_of_measurable_lem y ≤ s.t * s.lam := by
  obtain ⟨a₁, loc⟩ := convex_measure_le_lem_4100 n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, box⟩ := zmod_eventually_lem hA h₀ 2
  obtain ⟨C₂, word⟩ := convex_measure_exists_lem_534 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl
  refine ⟨C₂, ?_⟩
  filter_upwards [convex_measure_lt_lem_328, loc, box, word, convex_measure_le_lem_1438 n h₀, zmod_prop_lem_40 n h₀,
    convex_measure_le_lem_2682 (A := A) (n := n) h₀, convex_measure_le_lem_3066 1 (c + 1), convex_measure_eventually_lem_138 (a₁ + a' + 2), convex_measure_le_lem_2824 1 (a' + 1)]
    with s hs loc box word small hat prop_fld_622 matrix_eq_zero_lem_168 one convexMeasureDef_126 𝒮 j hj B G hG
  set ε := s.coreArithmeticDef_1504 (a₁ + a' + 2)
  have hl := hs.tendsto_eventually_lem_46
  have hq := s.convex_measure_le_lem_1610 n C₀ (ex n j + 1)
  have h_le_hyp_11280 : 100 ≤ s.t := by nlinarith [hs.convex_measure_le_lem_3398, hs.convex_measure_le_lem_750]
  have e₂ := hs.convex_measure_le_lem_2836 (show a' + 1 < a₁ + a' + 2 by omega)
  have e₃ := hs.convex_measure_le_lem_452 a'
  have h_step_hyp_53102 := hG.rat.smul hA s.idealNormIdealDiscrDef_2
  rw [hs.idealNormIdealDiscrDef_2, ← pow_succ'] at h_step_hyp_53102
  obtain ⟨z, hz, nz, separable_eq_lem_16⟩ := box B.X _ _ _ (convex_measure_eq_lem_2088 hq _) (small _ (combinatorics_graph_le_lem_722 n j)) h_step_hyp_53102
    (by nlinarith [hs.convex_measure_le_lem_4136, hs.convex_measure_le_lem_750]) (by linarith)
  rw [convex_measure_eq_lem_6884, hs.idealNormIdealDiscrDef_2] at nz
  have h_le_hyp_672 := prop_fld_622 𝒮 j hj.le _ B.val_fld_2586 ε G (convex_measure_le_lem_2222 n j)
    (by linarith [hs.convex_measure_le_lem_4186 (show 0 < a₁ + a' + 2 by omega)]) hG.lift
  choose coeff_exists_lem_24 fix h_step_hyp_37064 h_step_hyp_18328 using fun p => loc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, prop_fld_452, ny, ry⟩ := word 𝒮 B z _ coeff_exists_lem_24 hq (s.convex_measure_le_lem_1610 n C₀ _) (small _ (combinatorics_graph_le_lem_722 n j))
    (small _ ((Nat.le_succ _).trans (combinatorics_graph_le_lem_722 n j)))
    (hz.mono le_rfl (hs.convex_measure_le_lem_3190 (by omega) (by omega)))
    (by nlinarith [hs.convex_measure_le_lem_4136, hs.matrix_linear_mem_of_mvpoly_poly_lem_134, hs.convex_measure_le_lem_750]) fix
  refine ⟨y, ⟨hy, prop_fld_452, ((separable_eq_lem_16.core_arithmetic_eq_lem_264 hG.lift).core_arithmetic_eq_lem_264 ry).mono (by linarith [hs.convex_measure_lt_lem_126 (a' + 1)])
    fun p hp => ?_⟩, by nlinarith [hs.matrix_linear_mem_of_mvpoly_poly_lem_134]⟩
  obtain ⟨⟨h_step_hyp_7814, lift⟩, h_step_hyp_20314, h_step_hyp_60914, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.val_fld_2586 (convex_measure_le_lem_2222 n j) p
  have mvpoly_poly_tot_deg_le_lem_236 : dist (A.primeDef_126 p.1 z) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p)) ≤ 4 * (ε * s.lam) := by
    have a := h_step_hyp_37064 p E hE
    rw [← (𝒮 p).prime_iff_lem_38, convex_measure_eq_lem_5090, ConvexMeasureIncNs.convex_measure_eq_lem_510, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566,
      ConvexMeasureIncNs.convex_measure_iff_lem_276 _ (convex_measure_eq_lem_2088 hq _).1, dist_comm] at a
    have b := convex_measure_eq_lem_7224 (A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • G)) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) B.X)
      (s.idealNormIdealDiscrDef_2 • (𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E)) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) B.X)
    rw [dist_self, MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, hs.idealNormIdealDiscrDef_2, ← MatrixLinearNs110.convex_measure_eq_lem_6320] at b
    have c := mul_le_mul_of_nonneg_left (lift E hE) hl.le
    linarith [dist_triangle4 (A.primeDef_126 p.1 z) (A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2 • G) ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) B.X)
      (s.idealNormIdealDiscrDef_2 • (𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E) ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (A.res p.1) B.X) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p))]
  have m₁ := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_2836 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have m₂ := mul_le_mul_of_nonneg_right e₂ hl.le
  have m₃ := mul_le_mul_of_nonneg_right e₃ hl.le
  have ArtinGaloisNs2232 : ConvexMeasureExactNs y (s.lam ^ 2).toNNReal := by
    rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, sh, h_step_hyp_21846, matrix_exists_lem_224⟩ := convex_measure_exists_of_prime_lem_2 (𝒮 p) hq B ArtinGaloisNs2232 (h_step_hyp_18328 p (by linarith))
    (h_step_hyp_20314.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at h_step_hyp_21846
  exact ⟨yo, sh.mono (by linarith), h_step_hyp_21846, by linarith⟩

end PlacedTensorLiouville.MatrixLinearNs370.Chain2
