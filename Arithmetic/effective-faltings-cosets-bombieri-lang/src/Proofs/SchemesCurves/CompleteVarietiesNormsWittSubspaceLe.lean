module
public import Proofs.SchemesCurves.CompleteVarietiesLogStruct14
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry NumberField Polynomial Finset SchemesCurvesPointsNs Arithmetic2.V.SchemeSetting

namespace SchemesCurvesNormsNs2

section Norms
variable (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F)
include hL

private theorem witt_subspace_le_lem_860 {N M : ℕ+} (h : N ∣ M) : w.bound N ≤ w.bound M := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := (hL F).2.1 w N c
  obtain ⟨h3, -⟩ := (hL F).2.1 w c c
  rw [h2]
  exact le_mul_of_one_le_right (zero_le_one.trans h1) h3

private theorem card_abs_sum_le_lem_14 (N : ℕ+) (n : ℕ) : w.bound 2 ^ n * w.bound N = w.bound (2 ^ n *
    N) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← ((hL F).2.1 w 2 _).2.1, pow_succ', mul_assoc]

private theorem core_arithmetic_eq_lem_222 : w.norm 1 = 1 := by
  obtain ⟨hm, -, -, hz, -⟩ := (hL F).1 w 1 1
  have coeff_ne_zero_of_val_lem : w.norm 1 ≠ 0 := fun h => one_ne_zero (hz.1 h)
  rw [mul_one] at hm
  exact (mul_eq_left₀ coeff_ne_zero_of_val_lem).1 hm.symm

private theorem core_arithmetic_eq_lem_204 (y : F) (n : ℕ) : w.norm (y ^ n) = w.norm y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, core_arithmetic_eq_lem_222 hL]
  | succ n ih => rw [pow_succ, ((hL F).1 w _ _).1, ih, pow_succ]

private theorem coeff_deg_norm_le_lem (x : ℕ → F) (M : ℝ) (hM : 0 ≤ M) (n : ℕ) (hx : ∀ m < n, w.norm (x m)
    ≤ M) :
    w.norm (∑ m ∈ range n, x m) ≤ w.bound 2 ^ n * M := by
  induction n with
  | zero => simpa using ((hL F).1 w 0 0).2.2.2.1.2 rfl ▸ hM
  | succ n ih =>
    have hb := ((hL F).2.1 w 2 2).1
    rw [sum_range_succ]
    calc w.norm (∑ m ∈ range n, x m + x n)
        ≤ w.bound 2 * max (w.norm (∑ m ∈ range n, x m)) (w.norm (x n)) := ((hL F).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ n * M) :=
          mul_le_mul_of_nonneg_left (max_le (ih fun m hm => hx m (hm.trans n.lt_succ_self))
            ((hx n n.lt_succ_self).trans (le_mul_of_one_le_left hM (one_le_pow₀ hb))))
            (zero_le_one.trans hb)
      _ = w.bound 2 ^ (n + 1) * M := by ring

private theorem norm_le_of_sum_lem_18 (n : ℕ) (hn : 0 < n) (y : F) (d : ℕ → F) (A : ℝ) (hA : 1 ≤ A)
    (hd : ∀ m < n, w.norm (d m) ≤ A) (h : y ^ n = ∑ m ∈ range n, d m * y ^ m) :
    w.norm y ≤ w.bound 2 ^ n * A := by
  have hb := ((hL F).2.1 w 2 2).1
  have h1 : 1 ≤ w.bound 2 ^ n * A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) hA
  by_cases hr : w.norm y ≤ 1
  · exact hr.trans h1
  rw [not_le] at hr
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hsum := coeff_deg_norm_le_lem hL w (fun m => d m * y ^ m) (A * w.norm y ^ n)
    (mul_nonneg (zero_le_one.trans hA) (pow_nonneg (zero_le_one.trans hr.le) _)) (n + 1) fun m hm
        => by
      rw [((hL F).1 w _ _).1, core_arithmetic_eq_lem_204 hL]
      exact mul_le_mul (hd m hm) (pow_le_pow_right₀ hr.le (Nat.lt_succ_iff.1 hm))
        (pow_nonneg (zero_le_one.trans hr.le) _) (zero_le_one.trans hA)
  rw [← h, core_arithmetic_eq_lem_204 hL] at hsum
  have key : w.norm y * w.norm y ^ n ≤ (w.bound 2 ^ (n + 1) * A) * w.norm y ^ n := by
    calc w.norm y * w.norm y ^ n = w.norm y ^ (n + 1) := by ring
      _ ≤ w.bound 2 ^ (n + 1) * (A * w.norm y ^ n) := hsum
      _ = (w.bound 2 ^ (n + 1) * A) * w.norm y ^ n := by ring
  exact le_of_mul_le_mul_right key (pow_pos (one_pos.trans hr) _)

end Norms

section Integral
variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k K]

private theorem sum_exists_lem_270 {ι : Type} (T : ι → K) (g : K)
    (hg : ∀ O : ValuationSubring K, (∀ j, T j ∈ O) → (∀ c, algebraMap k K c ∈ O) → g ∈ O) :
    ∃ (n : ℕ) (d : ℕ → K), 0 < n ∧ (∀ m, d m ∈ Algebra.adjoin k (Set.range T)) ∧
      g ^ n = ∑ m ∈ range n, d m * g ^ m := by
  set S := Set.range T ∪ Set.range (algebraMap k K)
  have hint : IsIntegral (Subring.closure S) g := by
    have h : g ∈ (integralClosure (Subring.closure S) K).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      rintro ⟨O, hO⟩
      exact hg O (fun j => hO (Or.inl ⟨j, rfl⟩)) fun c => hO (Or.inr ⟨c, rfl⟩)
    exact h
  obtain ⟨p, hp, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hint
  have hle : Subring.closure S ≤ (Algebra.adjoin k (Set.range T)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    · exact Algebra.subset_adjoin ⟨j, rfl⟩
    · exact Subalgebra.algebraMap_mem _ c
  have hn : 0 < p.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Polynomial.Monic.natDegree_eq_zero hp] at h0
    rw [h0, eval₂_one] at matrix_linear_eq_of_mvpoly_poly_lem_12
    exact one_ne_zero matrix_linear_eq_of_mvpoly_poly_lem_12
  refine ⟨p.natDegree, fun m => -((p.coeff m : Subring.closure S) : K), hn,
    fun m => neg_mem (hle (p.coeff m).2), ?_⟩
  rw [eval₂_eq_sum_range, sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at matrix_linear_eq_of_mvpoly_poly_lem_12
  simp only [neg_mul, sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right matrix_linear_eq_of_mvpoly_poly_lem_12

end Integral

section WittSubspaceNs1084
variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

private theorem polynomial_rings_prop_lem_262 {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht :
    MvpolyPolyIdealStruct80 U t)
    (j : Fin s) {x : V.X} (hx : x ∈ U.1) : PolynomialRingsNs314 x (t j) :=
  (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

private theorem schemes_curves_exists_lem_210 (hC : SchemesCurvesNs816) (hU : SchemesCurvesNs266) {U U' :
    V.X.affineOpens} {s s' : ℕ}
    {t : Fin s → V.K} {t' : Fin s' → V.K} (ht : MvpolyPolyIdealStruct80 U t) (ht' : MvpolyPolyIdealStruct80 U' t')
    (coeff_ne_zero_of_val_lem : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1) (O : ValuationSubring V.K)
    (hO : ∀ j, Sum.elim t t' j ∈ O) (hk : ∀ c, algebraMap k V.K c ∈ O) :
    ∃ x ∈ U.1, x ∈ U'.1 ∧ ∀ g, PolynomialRingsNs314 x g → g ∈ O := by
  have hadj : ∀ {r : ℕ} (u : Fin r → V.K), (∀ j, u j ∈ O) → ∀ f ∈ Algebra.adjoin k (Set.range u),
      f ∈ O := by
    intro r u hu f hf
    induction hf using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hu j
    | algebraMap c => exact hk c
    | add _ _ _ _ ha hb => exact O.add_mem _ _ ha hb
    | mul _ _ _ _ ha hb => exact O.mul_mem _ _ ha hb
  obtain ⟨x, hx, hdx⟩ := hC k V U O coeff_ne_zero_of_val_lem fun f hf =>
    hadj t (fun j => hO (Sum.inl j)) f ((ht f).1 hf)
  obtain ⟨y, hy, hdy⟩ := hC k V U' O hne' fun f hf =>
    hadj t' (fun j => hO (Sum.inr j)) f ((ht' f).1 hf)
  obtain rfl := hU k V O x y hdx hdy
  exact ⟨x, hx, hy, fun g ⟨a, ha⟩ => ha ▸ hdx.1 a⟩

private theorem core_arithmetic_prop_lem_3926 {D : V.SchemesCurvesNs8} {U U' : V.X.affineOpens} {f f' : V.K} (hf :
    D.IsSchemesCurvesMemPred18 U f)
    (hf' : D.IsSchemesCurvesMemPred18 U' f') {x : V.X} (hx : x ∈ U.1) (hx' : x ∈ U'.1) : IsUnitAt x (f' / f)
        := by
  have h := (hf' x hx').mul (hf x hx).core_arithmetic_eq_lem_90
  have he := D.schemes_curves_ne_zero_lem_142 x
  convert h using 1
  rw [inv_div, div_mul_div_cancel₀ he]

end WittSubspaceNs1084

section Values
variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {F : Type} [Field F] [Algebra k F]

private theorem core_arithmetic_eq_lem_20810 (P : V.CoreArithmeticNs62 F) {g : V.K} (hg : PolynomialRingsNs314 P.pt g) (n : ℕ) :
    P.value_2 (g ^ n) = P.value_2 g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), CoreArithmeticNs62.polynomial_rings_eq_zero_lem_12, map_one]
  | succ n ih =>
    rw [pow_succ, P.core_arithmetic_ne_zero_lem_250 ((localRing P.pt).pow_mem hg n) hg, ih, pow_succ]

private theorem sum_eq_lem_2572 (P : V.CoreArithmeticNs62 F) {ι : Type} (S : Finset ι) {u : ι → V.K}
    (hu : ∀ i, PolynomialRingsNs314 P.pt (u i)) : P.value_2 (∑ i ∈ S, u i) = ∑ i ∈ S, P.value_2 (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← map_zero (algebraMap k V.K), CoreArithmeticNs62.polynomial_rings_eq_zero_lem_12, map_zero]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha, P.schemes_curves_eq_lem_556 (hu a) ((localRing P.pt).sum_mem fun i _ => hu
        i), ih]

private theorem sum_mem_lem_1578 (P : V.CoreArithmeticNs62 F) {g : V.K} {d : ℕ → V.K} {n : ℕ} (hg : PolynomialRingsNs314 P.pt g)
    (hd : ∀ m, PolynomialRingsNs314 P.pt (d m)) (h : g ^ n = ∑ m ∈ range n, d m * g ^ m) :
    P.value_2 g ^ n = ∑ m ∈ range n, P.value_2 (d m) * P.value_2 g ^ m := by
  have hm : ∀ m, PolynomialRingsNs314 P.pt (d m * g ^ m) := fun m =>
    (localRing P.pt).mul_mem (hd m) ((localRing P.pt).pow_mem hg m)
  have := congrArg P.value_2 h
  rw [core_arithmetic_eq_lem_20810 P hg, sum_eq_lem_2572 P _ hm] at this
  rw [this]
  exact sum_congr rfl fun m _ => by rw [P.core_arithmetic_ne_zero_lem_250 (hd m) ((localRing P.pt).pow_mem hg m),
      core_arithmetic_eq_lem_20810 P hg]

end Values

private theorem SchemesCurvesStruct218 (hL : WittSubspaceNs188) (h_le_hyp_15198 : PolynomialRingsStruct262) (hC : SchemesCurvesNs816) (hU
    : SchemesCurvesNs266)
    {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {U U' : V.X.affineOpens} {s s' : ℕ} {t :
        Fin s → V.K}
    {t' : Fin s' → V.K} (ht : MvpolyPolyIdealStruct80 U t) (ht' : MvpolyPolyIdealStruct80 U' t') (hne' : ∃ x, x ∈ U'.1)
    {D : V.SchemesCurvesNs8} {f f' : V.K} (hf : D.IsSchemesCurvesMemPred18 U f) (hf' : D.IsSchemesCurvesMemPred18 U' f') (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F),
      P.pt ∈ U.1 → P.pt ∈ U'.1 → (∀ j, w.norm (P.value_2 (t j)) ≤ w.bound N) →
        (∀ j, w.norm (P.value_2 (t' j)) ≤ w.bound N) →
          w.norm (P.value_2 (f' / f)) ≤ w.bound M ∧ w.norm (P.value_2 (f / f')) ≤ w.bound M := by
  by_cases coeff_ne_zero_of_val_lem : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ coeff_ne_zero_of_val_lem⟩
  set T : Fin s ⊕ Fin s' → V.K := Sum.elim t t'
  have hmem : ∀ g, (∀ x ∈ U.1, x ∈ U'.1 → PolynomialRingsNs314 x g) →
      ∀ O : ValuationSubring V.K, (∀ j, T j ∈ O) → (∀ c, algebraMap k V.K c ∈ O) → g ∈ O := by
    intro g hg O hO hk
    obtain ⟨x, hx, hx', h_eq_hyp_5250⟩ := schemes_curves_exists_lem_210 hC hU ht ht' coeff_ne_zero_of_val_lem hne' O hO hk
    exact h_eq_hyp_5250 g (hg x hx hx')
  have matrix_linear_le_lem_796 : ∀ g, (∀ x ∈ U.1, x ∈ U'.1 → PolynomialRingsNs314 x g) → ∃ M : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F),
        (∀ j, PolynomialRingsNs314 P.pt (T j)) → (∀ j, w.norm (P.value_2 (T j)) ≤ w.bound N) → PolynomialRingsNs314
            P.pt g →
          w.norm (P.value_2 g) ≤ w.bound M := by
    intro g hg
    obtain ⟨n, d, hn, hd, heq⟩ := sum_exists_lem_270 (k := k) T g (hmem g hg)
    choose CombinatoricsGraphNs1088 h_tot_deg_le_hyp_6 using fun m => h_le_hyp_15198 k V _ T (d m) (hd m) N
    refine ⟨2 ^ n * ∏ m ∈ range n, CombinatoricsGraphNs1088 m, fun F _ _ _ P w hreg supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_13988 => ?_⟩
    have zmodDef_48 := sum_mem_lem_1578 P h_step_hyp_13988 (fun m => (h_tot_deg_le_hyp_6 m F P w hreg supp_coeff_le_of_mvpoly_poly_lem_80).1) heq
    rw [← card_abs_sum_le_lem_14 hL]
    refine norm_le_of_sum_lem_18 hL w n hn _ _ _ ((hL F).2.1 w _ 1).1 (fun m hm => ?_) zmodDef_48
    exact (h_tot_deg_le_hyp_6 m F P w hreg supp_coeff_le_of_mvpoly_poly_lem_80).2.trans (witt_subspace_le_lem_860 hL w (dvd_prod_of_mem _ (mem_range.2 hm)))
  obtain ⟨M₁, hM₁⟩ := matrix_linear_le_lem_796 (f' / f) fun x hx hx' => (core_arithmetic_prop_lem_3926 hf hf' hx hx').2.1
  obtain ⟨M₂, hM₂⟩ := matrix_linear_le_lem_796 (f / f') fun x hx hx' => (core_arithmetic_prop_lem_3926 hf' hf hx' hx).2.1
  refine ⟨M₁ * M₂, fun F _ _ _ P w hP hP' hb hb' => ?_⟩
  have hreg : ∀ j, PolynomialRingsNs314 P.pt (T j) := by
    rintro (j | j)
    · exact polynomial_rings_prop_lem_262 ht j hP
    · exact polynomial_rings_prop_lem_262 ht' j hP'
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ j, w.norm (P.value_2 (T j)) ≤ w.bound N := by
    rintro (j | j)
    · exact hb j
    · exact hb' j
  exact ⟨(hM₁ F P w hreg supp_coeff_le_of_mvpoly_poly_lem_80 (core_arithmetic_prop_lem_3926 hf hf' hP hP').2.1).trans
      (witt_subspace_le_lem_860 hL w (dvd_mul_right _ _)),
    (hM₂ F P w hreg supp_coeff_le_of_mvpoly_poly_lem_80 (core_arithmetic_prop_lem_3926 hf' hf hP' hP).2.1).trans (witt_subspace_le_lem_860 hL w
        (dvd_mul_left _ _))⟩

end SchemesCurvesNormsNs2

open SchemesCurvesNormsNs2 in
theorem schemes_curves_eq_lem_2270 : SchemesCurvesNormsNs2 := by
  intro hL h_le_hyp_15198 hC hU k _ _ V q s 𝒜 D f l hf h_step_hyp_7160 x
  obtain ⟨i₀, hx⟩ := 𝒜.covers x
  refine ⟨𝒜.U i₀, f i₀, s, 𝒜.t i₀, hx, hf i₀, 𝒜.mvpolyPolyDef_1202 i₀, fun N => ?_⟩
  choose M hM using fun i => SchemesCurvesStruct218 hL h_le_hyp_15198 hC hU (𝒜.mvpolyPolyDef_1202 i) (𝒜.mvpolyPolyDef_1202 i₀)
      ⟨x, hx⟩
    (hf i) (hf i₀) N
  refine ⟨∏ i, M i, fun F _ _ _ P w hP hsupp supp_coeff_le_of_mvpoly_poly_lem_80 => ?_⟩
  obtain ⟨i, hi, hl⟩ := h_step_hyp_7160 F P w
  have hti : ∀ j, w.norm (P.value_2 (𝒜.t i j)) ≤ w.bound N :=
    hi.2 i₀ hP _ ((hL F).2.1 w N 1).1 supp_coeff_le_of_mvpoly_poly_lem_80
  obtain ⟨h₁, h₂⟩ := hM i F P w hi.1 hP hti supp_coeff_le_of_mvpoly_poly_lem_80
  have hdvd := witt_subspace_le_lem_860 hL w (dvd_prod_of_mem M (mem_univ i))
  have h_mem_hyp_4246 : IsUnitAt P.pt (D.eqn P.pt) := by
    by_contra h
    exact hsupp h
  have hui : IsUnitAt P.pt (f i) := by
    have := (hf i P.pt hi.1).mul h_mem_hyp_4246
    rwa [div_mul_cancel₀ _ (D.schemes_curves_ne_zero_lem_142 _)] at this
  have hg := core_arithmetic_prop_lem_3926 (hf i) (hf i₀) hi.1 hP
  have zmodDef_48 : P.value_2 (f i₀) = P.value_2 (f i₀ / f i) * P.value_2 (f i) := by
    rw [← P.core_arithmetic_ne_zero_lem_250 hg.2.1 hui.2.1, div_mul_cancel₀ _ hui.1]
  have hinv : P.value_2 (f i / f i₀) = (P.value_2 (f i₀ / f i))⁻¹ := by
    rw [← P.schemes_curves_mem_lem_108 hg, inv_div]
  have h_step_hyp_28838 := (hL F).1 w
  have hpos : 0 < w.norm (P.value_2 (f i₀ / f i)) :=
    lt_of_le_of_ne (h_step_hyp_28838 _ 0).2.2.1 fun h => (P.schemes_curves_iff_lem_154.2 hg) ((h_step_hyp_28838 _ 0).2.2.2.1.1
        h.symm)
  have h_lt_hyp_1396 : 0 < w.norm (P.value_2 (f i)) :=
    lt_of_le_of_ne (h_step_hyp_28838 _ 0).2.2.1 fun h => (P.schemes_curves_iff_lem_154.2 hui) ((h_step_hyp_28838 _ 0).2.2.2.1.1
        h.symm)
  rw [hl, zmodDef_48, (h_step_hyp_28838 _ _).1, Real.log_mul hpos.ne' h_lt_hyp_1396.ne',
    show ∀ a b : ℝ, -a + (b + a) = b from fun a b => by ring]
  rw [hinv, (h_step_hyp_28838 _ 0).2.1] at h₂
  rw [abs_le]
  constructor
  · rw [neg_le, ← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 hpos) (h₂.trans hdvd)
  · exact Real.log_le_log hpos (h₁.trans hdvd)

end Arithmetic2.CompleteVarieties
