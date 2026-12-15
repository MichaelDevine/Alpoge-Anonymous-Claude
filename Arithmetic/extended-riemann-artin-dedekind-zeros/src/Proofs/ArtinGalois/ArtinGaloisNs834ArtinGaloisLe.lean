module
public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ArtinGalois.ArtinGaloisNs3158ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2710ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs508ConvexMeasureMatrix
public import Proofs.ArtinGalois.QuantitativeCardLt12
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs834
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs36

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem artin_galois_le_lem_3076 (hω : w.ArtinGaloisNs846 sc.ω) (h_card_hyp_30 : w.artinGaloisDef_1328 ≤ sc.T) {x x' : w.W.M.F} {R' B' e' η ε : ℝ}
    (hx : w.ConvexMeasureNs14 x sc.G sc.G (sc.e / sc.T ^ 2)) (hx' : w.ConvexMeasureNs14 x' R' B' e') (hR' : R' ≤ 5 * sc.G)
    (hB' : B' ≤ 100 * sc.G ^ 5 / sc.e) (matrix_linear_eq_zero_lem_1192 : e' ≤ sc.e / sc.T) (hε : ε ≤ 1 / 2)
    (h : sc.ω.ConvexMeasureNs2124 ε fun P => dist (w.zmodZmodDef P x) (w.zmodZmodDef P x') ≤ η) :
    dist x x' ≤ η + 10 * sc.e := by
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have he0 := sc.polynomial_rings_lt_lem_40
  have hG : 100 ≤ sc.G := hT.trans h_step_hyp_47444
  have he1 : sc.e ≤ 1 / 100 := sc.tot_deg_le_lem_36.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have hK : 0 < sc.e ^ 2 / (8 * (6 * sc.G)) := by positivity
  have h_step_hyp_18880 : sc.G ≤ 100 * sc.G ^ 5 / sc.e := by
    have h1 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : sc.G ^ 5 ≤ sc.G ^ 5 / sc.e := le_div_self (by positivity) he0 (by linarith)
    have h3 : 100 * sc.G ^ 5 / sc.e = 100 * (sc.G ^ 5 / sc.e) := by ring
    rw [h3]
    nlinarith
  have h_step_hyp_34028 := ArtinGaloisNs508.convex_measure_prop_of_matrix_sum_lem (d := (Fintype.card w.D : ℝ)) (cl := w.artinGaloisDef_1328) (B₁ := sc.G) (B₂ := B')
    (Λ := sc.ω.Λ) hG he0 he1 (by linarith) (by linarith) (by linarith) h_step_hyp_18880 hB' sc.prop_fld_1558
  have hε' : ε + (Fintype.card w.D : ℝ) * (sc.G + B' + w.artinGaloisDef_1328 * (6 * sc.G) * (2 * (6 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (8 * (6 * sc.G)) * sc.ω.Λ) < 1 := by linarith
  have hd := w.sqrt_le_of_card_lem hx hx' he0 (by linarith) (by linarith) hK sc.ω hω h hε'
  have hsq : Real.sqrt (8 * (6 * sc.G) * (sc.e ^ 2 / (8 * (6 * sc.G)))) = sc.e := by
    rw [mul_div_cancel₀ _ (by positivity : (8 * (6 * sc.G) : ℝ) ≠ 0)]
    exact Real.sqrt_sq he0.le
  rw [hsq] at hd
  have val_fld_5822 : sc.e / sc.T ≤ sc.e / 100 := div_le_div_of_nonneg_left he0.le (by norm_num) hT
  have val_fld_6406 : sc.e / sc.T ^ 2 ≤ sc.e / 100 := div_le_div_of_nonneg_left he0.le (by norm_num) (by nlinarith)
  linarith

theorem artin_galois_eq_lem_7154 {m : ℕ} {a : ConvexMeasureNs884 L} (ha : ArtinGaloisNs2378 w sc c B m a) : ∀ τ, ConvexMeasureNs1910 m (a τ) := by
  obtain ⟨-, -, g, -, -, h_mem_hyp_1824⟩ := ha
  exact fun τ => (h_mem_hyp_1824 τ).1

theorem convex_measure_prop_of_zmod_lem_250 {P : Nat.Primes} {n : ℕ} {E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)}
    {V : Unit → towerBound → 𝓞 L} (h : w.IsPrimeZmodPropPred2 P n (sc.τ / 4) E V) : w.IsPrimeZmodPropPred2 P n sc.τ E V :=
  ⟨h.1, fun α τ' => (h.2 α τ').trans (by linarith [sc.core_arithmetic_lt_lem_244])⟩

open Classical in
theorem artin_galois_le_lem_1138 {m q : ℕ} [NeZero q] {a a' : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a)
    (ha' : ArtinGaloisNs2378 w sc c B m a') (prop_fld_1970 : ArtinGaloisNs2378 w sc c B m (a + a')) (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q}
    (hX : MatrixLinearNs1134 X) : dist (R.matrix_linear_exists_lem_470 (a + a') q X) (R.matrix_linear_exists_lem_470 a q X ⊞₂ R.matrix_linear_exists_lem_470 a' q X) ≤ 15 * sc.e := by
  obtain ⟨h_card_hyp_30, hIn, hn⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha
  obtain ⟨-, -, M0⟩ := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R prop_fld_1970 hq hX
  obtain ⟨hy0, -, MatrixLinearNs328⟩ := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R ha hq hX
  obtain ⟨h_ne_zero_hyp_98, -, M2⟩ := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R ha' hq hX
  rw [hn] at M0 MatrixLinearNs328 M2
  obtain ⟨hA, hC⟩ := ArtinGaloisNs2710.artin_galois_le_lem_1460 sc hIn h_card_hyp_30 hy0 h_ne_zero_hyp_98 (R.approx X ha hq hX) (R.approx X ha' hq hX)
  have he0 := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / 100 := sc.tot_deg_le_lem_36.trans (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)
  have hM := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω M0 MatrixLinearNs328) M2) hC
  have h_eq_hyp_322 : sc.ω.ConvexMeasureNs2124 (1 / 10 + 1 / 10 + 1 / 10 + sc.e) fun P =>
      dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 (a + a') q X)) (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X ⊞₂ R.matrix_linear_exists_lem_470 a' q X)) ≤ 5 * sc.e := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω hM le_rfl ?_
    rintro P hP ⟨⟨⟨d0, d1⟩, d2⟩, d3⟩
    obtain ⟨E, hE⟩ := ArtinGaloisNs2488.prime_zmod_eventually_lem hc prop_fld_1970 hq hX P hP
    have h_exp_le_hyp_114 := convex_measure_prop_of_zmod_lem_250 (sc := sc) hE
    have e0 : dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 (a + a') q X))
        (core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m ((a + a') p.2) (E p)) ≤ sc.e := d0 E h_exp_le_hyp_114
    have e1 : dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X))
        (core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m (a p.2) (E p)) ≤ sc.e := d1 E h_exp_le_hyp_114
    have e2 : dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a' q X))
        (core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m (a' p.2) (E p)) ≤ sc.e := d2 E h_exp_le_hyp_114
    have hCA := ArtinGaloisNs3158.artin_galois_eq_of_prime_zmod_lem_24 (w := w) P (artin_galois_eq_lem_7154 ha) (artin_galois_eq_lem_7154 ha') E (by convert hE.1)
    replace e0 : dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 (a + a') q X))
        ((core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m (a p.2) (E p)) ⊞₂
          (core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m (a' p.2) (E p))) ≤ sc.e :=
      (congrArg (dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 (a + a') q X))) hCA.symm).trans_le e0
    have h_eq_hyp_8098 := convex_measure_eq_lem_7224 (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X)) (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a' q X))
      (core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m (a p.2) (E p))
      (core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m (a' p.2) (E p))
    have t1 := dist_triangle (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 (a + a') q X))
      ((core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m (a p.2) (E p)) ⊞₂
        (core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m (a' p.2) (E p)))
      (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X) ⊞₂ w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a' q X))
    have t2 := dist_triangle (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 (a + a') q X)) (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X) ⊞₂ w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a' q X))
      (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X ⊞₂ R.matrix_linear_exists_lem_470 a' q X))
    rw [dist_comm] at h_eq_hyp_8098 d3
    linarith
  have := artin_galois_le_lem_3076 hIn h_card_hyp_30 (R.approx X prop_fld_1970 hq hX) hA le_rfl le_rfl le_rfl (by linarith) h_eq_hyp_322
  linarith

open Classical in
theorem artin_galois_le_lem_1118 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c)
    (ha : ArtinGaloisNs2378 w sc c B m a) (h_step_hyp_23748 : ArtinGaloisNs2378 w sc c B m (κ • a)) (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q}
    (hX : MatrixLinearNs1134 X) : dist (R.matrix_linear_exists_lem_470 (κ • a) q X) (κ • R.matrix_linear_exists_lem_470 a q X) ≤ 12 * sc.e := by
  obtain ⟨h_card_hyp_30, hIn, hn⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha
  obtain ⟨-, -, M0⟩ := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R h_step_hyp_23748 hq hX
  obtain ⟨-, -, MatrixLinearNs328⟩ := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R ha hq hX
  rw [hn] at M0 MatrixLinearNs328
  have hT := sc.artin_galois_le_lem_1846
  have he0 := sc.polynomial_rings_lt_lem_40
  have hG : 100 ≤ sc.G := hT.trans sc.polynomial_rings_le_lem_1844
  have hA := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.convex_measure_prop_lem_1710 w (R.approx X ha hq hX) hκ (by linarith)
  have hM := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω M0 MatrixLinearNs328
  have h_eq_hyp_322 : sc.ω.ConvexMeasureNs2124 (1 / 10 + 1 / 10) fun P =>
      dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 (κ • a) q X)) (w.zmodZmodDef P (κ • R.matrix_linear_exists_lem_470 a q X)) ≤ 2 * sc.e := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω hM le_rfl ?_
    rintro P hP ⟨d0, d1⟩
    obtain ⟨E, hE⟩ := ArtinGaloisNs2488.prime_zmod_eventually_lem hc ha hq hX P hP
    have h_exp_le_hyp_114 := convex_measure_prop_of_zmod_lem_250 (sc := sc) hE
    have e0 : dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 (κ • a) q X))
        (core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m ((κ • a) p.2) (E p)) ≤ sc.e := d0 E h_exp_le_hyp_114
    have e1 : dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X))
        (core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m (a p.2) (E p)) ≤ sc.e := d1 E h_exp_le_hyp_114
    have hCS := ArtinGaloisNs508.artin_galois_eq_of_prime_zmod_lem_56 w P (artin_galois_eq_lem_7154 ha) κ E (by convert hE.1)
    replace e0 : dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 (κ • a) q X))
        (κ • core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m (a p.2) (E p)) ≤ sc.e :=
      (congrArg (dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 (κ • a) q X))) hCS.symm).trans_le e0
    rw [AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.matrix_linear_eq_lem_886]
    have h_step_hyp_50370 : dist (κ • w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X))
        (κ • core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m (a p.2) (E p)) ≤ sc.e := by
      refine (le_of_eq (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem κ _ _)).trans ?_
      have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
      exact (mul_le_of_le_one_left dist_nonneg hκ').trans e1
    exact (dist_triangle _ (κ • core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m (a p.2) (E p))
      _).trans ((add_le_add e0 ((dist_comm _ _).trans_le h_step_hyp_50370)).trans (by linarith))
  have h_step_hyp_45116 : sc.e / sc.T ^ 2 ≤ sc.e / sc.T := div_le_div_of_nonneg_left he0.le (by linarith) (by nlinarith)
  have h_step_hyp_18880 : sc.G ≤ 100 * sc.G ^ 5 / sc.e := by
    have h1 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : sc.G ^ 5 ≤ sc.G ^ 5 / sc.e :=
      le_div_self (by positivity) he0 (sc.tot_deg_le_lem_36.trans (by rw [div_le_one (by linarith)]; linarith))
    have h3 : 100 * sc.G ^ 5 / sc.e = 100 * (sc.G ^ 5 / sc.e) := by ring
    rw [h3]
    nlinarith
  have := artin_galois_le_lem_3076 hIn h_card_hyp_30 (R.approx X h_step_hyp_23748 hq hX) hA (by linarith) h_step_hyp_18880 h_step_hyp_45116 (by norm_num) h_eq_hyp_322
  linarith

theorem artin_galois_le_of_sum_lem_8 {ν : Type} [DecidableEq ν] {m q : ℕ} [NeZero q] {a : ν → ConvexMeasureNs884 L} (hc : 1 ≤ c)
    (ha : ∀ i, ArtinGaloisNs2378 w sc c B m (a i)) (core_arithmetic_le_lem_6836 : ∀ s : Finset ν, ArtinGaloisNs2378 w sc c B m (∑ i ∈ s, a i))
    (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) (l : List ν) (hl : l.Nodup) :
    dist (R.matrix_linear_exists_lem_470 (l.map a).sum q X) ((l.map fun i => R.matrix_linear_exists_lem_470 (a i) q X).foldr (· ⊞₂ ·) 0) ≤
      15 * sc.e * l.length := by
  induction l with
  | nil => simp [R.zero q X]
  | cons i l ih =>
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    have hS : ArtinGaloisNs2378 w sc c B m (l.map a).sum := by
      have h := core_arithmetic_le_lem_6836 l.toFinset
      rwa [List.sum_toFinset _ hl'] at h
    have hiS : ArtinGaloisNs2378 w sc c B m (a i + (l.map a).sum) := by
      have h := core_arithmetic_le_lem_6836 (i :: l).toFinset
      rwa [List.sum_toFinset _ hl, List.map_cons, List.sum_cons] at h
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.length_cons]
    have h1 := artin_galois_le_lem_1138 R hc (ha i) hS hiS hq hX
    have h2 := convex_measure_eq_lem_7224 (R.matrix_linear_exists_lem_470 (a i) q X) (R.matrix_linear_exists_lem_470 (l.map a).sum q X) (R.matrix_linear_exists_lem_470 (a i) q X)
      ((l.map fun i => R.matrix_linear_exists_lem_470 (a i) q X).foldr (· ⊞₂ ·) 0)
    rw [dist_self, zero_add] at h2
    have h3 := dist_triangle (R.matrix_linear_exists_lem_470 (a i + (l.map a).sum) q X) (R.matrix_linear_exists_lem_470 (a i) q X ⊞₂ R.matrix_linear_exists_lem_470 (l.map a).sum q X)
      (R.matrix_linear_exists_lem_470 (a i) q X ⊞₂ (l.map fun i => R.matrix_linear_exists_lem_470 (a i) q X).foldr (· ⊞₂ ·) 0)
    have ih' := ih hl'
    push_cast
    linarith

theorem artin_galois_le_lem_3156 {m q : ℕ} [NeZero q] {a a' : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (ha' : ArtinGaloisNs2378 w sc c B m a')
    (prop_fld_1970 : ArtinGaloisNs2378 w sc c B m (a + a')) (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    dist (R.matrix_linear_exists_lem_470 (a + a') q X) (R.matrix_linear_exists_lem_470 a q X ⊞₂ R.matrix_linear_exists_lem_470 a' q X) ≤ sc.e * sc.T ^ 2 := by
  have h := artin_galois_le_lem_1138 R hc ha ha' prop_fld_1970 hq hX
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have val_fld_6406 : (15 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith

theorem convex_measure_le_lem_38 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a)
    (h_step_hyp_23748 : ArtinGaloisNs2378 w sc c B m (κ • a)) (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    dist (R.matrix_linear_exists_lem_470 (κ • a) q X) (κ • R.matrix_linear_exists_lem_470 a q X) ≤ sc.e * sc.T ^ 2 := by
  have h := artin_galois_le_lem_1118 R hκ hc ha h_step_hyp_23748 hq hX
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have val_fld_6406 : (12 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith

theorem sum_le_of_card_lem_22 {ν : Type} [Fintype ν] {m q : ℕ} [NeZero q] {a : ν → ConvexMeasureNs884 L}
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, ArtinGaloisNs2378 w sc c B m (a i)) (hs : ArtinGaloisNs2378 w sc c B m (∑ i, a i))
    (core_arithmetic_le_lem_6836 : ∀ s : Finset ν, ArtinGaloisNs2378 w sc c B m (∑ i ∈ s, a i))
    (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    dist (R.matrix_linear_exists_lem_470 (∑ i, a i) q X) (core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) q X) ≤ sc.e * sc.T ^ 2 := by
  classical
  have h := artin_galois_le_of_sum_lem_8 R hc ha core_arithmetic_le_lem_6836 hq hX (Finset.univ : Finset ν).toList (Finset.nodup_toList _)
  rw [Finset.sum_map_toList, Finset.length_toList, Finset.card_univ] at h
  have hb : (core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) q X) =
      (((Finset.univ : Finset ν).toList.map fun i => R.matrix_linear_exists_lem_470 (a i) q X).foldr (· ⊞₂ ·) 0) := rfl
  rw [hb]
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have h1 : 15 * sc.e * (Fintype.card ν : ℝ) ≤ 15 * sc.e * sc.T := mul_le_mul_of_nonneg_left hν (by positivity)
  have hp : 0 ≤ sc.e * sc.T := by positivity
  have h2 : 15 * sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show (15 : ℝ) ≤ sc.T by linarith) hp
    nlinarith
  refine h.trans ?_
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs834
