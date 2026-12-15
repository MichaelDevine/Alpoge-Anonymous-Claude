module
public import Proofs.AbelianHeights.CoreArithmeticNs1714LogHeightLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714

section Point
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_264 {ι : Type} (u : ι → K) (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval u p ∈ z.A ∧ z.val (aeval u p) = aeval (z.val ∘ u) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, artin_galois_eq_lem_28 z a⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by rw [artin_galois_mem_lem_22 z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu i), by rw [artin_galois_mem_lem_24 z hp.1 (hu i), hp.2]; rfl⟩

private theorem mvpoly_poly_ne_zero_lem_324 {ι : Type} (u : ι → K) (hu : ∀ l, u l ∈ z.A) : Specialises u (z.val ∘ u) :=
  fun f hf => by rw [← (polynomial_rings_mem_of_mvpoly_poly_lem_264 z u hu f).2, hf, artin_galois_eq_zero_lem_6]

private theorem artin_galois_mem_of_mvpoly_poly_lem_86 (hz : MatrixLinearNs82 z) {ι : Type} {u : ι → K} (hu : ∀ l, u l ∈ z.A) {e : ℕ} {x : K}
    {a b : MvPolynomial ι ℤ} (ha : Bounded2 e a) (hb : Bounded2 e b) (polynomial_rings_eq_lem_496 : aeval u b ≠ 0)
    (hx : aeval u b * x = aeval u a) (core_arithmetic_eq_lem_15176 : z.val (aeval u b) ≠ 0) :
    x ∈ z.A ∧ QuotOfSize e (z.val ∘ u) (z.val x) := by
  obtain ⟨h_mvpoly_poly_mem_hyp_4, hbv⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_264 z u hu b
  obtain ⟨h_le_hyp_12114, hav⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_264 z u hu a
  have hxe : x = aeval u a / aeval u b := eq_div_of_mul_eq polynomial_rings_eq_lem_496 (by rw [mul_comm]; exact hx)
  obtain ⟨hxA, hxv⟩ := polynomial_rings_mem_lem_6 z hz h_le_hyp_12114 h_mvpoly_poly_mem_hyp_4 core_arithmetic_eq_lem_15176
  rw [← hxe] at hxA hxv
  refine ⟨hxA, a, b, ha, hb, by rw [← hbv]; exact core_arithmetic_eq_lem_15176, ?_⟩
  rw [← hbv, ← hav, hxv]
  field_simp

end Point

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (k : ℕ) : Bounded2 k (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

namespace ComplexAnalyticNs64
variable (X : ComplexAnalyticNs64)

private def complex_analytic_eq_lem_98 : (X.γ ⊕ X.ι) ⊕ Fin X.s → X.K := Sum.elim (Sum.elim X.c X.w) X.T

variable {X}

private theorem abs_mem_lem_98 : ∀ l, X.complex_analytic_eq_lem_98 l ∈ X.z.A := by
  rintro ((k | l) | i)
  exacts [X.mem.1 k, X.mem.2.1 l, X.mem.2.2 i]

private theorem abs_eq_lem_118 {g : ℕ} (hS : X.PolynomialRingsNs10 g) : ∀ l, AlgOfSize g X.y (X.complex_analytic_eq_lem_98 l) := by
  rintro ((k | l) | i)
  exacts [hS.size.1 k, hS.size.2.1 l, hS.size.2.2 i]

private theorem abs_lt_lem_80 : X.complex_analytic_eq_lem_98 ∘ Sum.elim (fun i => Sum.inl (Sum.inl (X.j i))) Sum.inr = X.y := by
  funext i
  rcases i with i | i <;> rfl

private theorem card_le_lem_726 {g : ℕ} (hS : X.PolynomialRingsNs10 g) : gen X.complex_analytic_eq_lem_98 = ⊤ := by
  refine eq_top_iff.2 (hS.top ▸ IntermediateField.adjoin.mono _ _ _ ?_)
  rintro _ ⟨l, rfl⟩
  exact ⟨Sum.inl l, rfl⟩

private theorem card_le_lem_592 {g : ℕ} (hS : X.PolynomialRingsNs10 g) : Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by
  have := hS.card_le; omega

private theorem card_le_lem_570 {g : ℕ} (hS : X.PolynomialRingsNs10 g) : Fintype.card ((X.γ ⊕ X.ι) ⊕ Fin X.s) ≤ g := by
  have := hS.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
  omega

variable {G : ℕ → ℕ}

private theorem artin_galois_prop_of_card_lem_30 (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ} (hS : X.PolynomialRingsNs10 g) {ι : Type} [Fintype ι] (u : ι → X.K)
    (hc : Fintype.card ι ≤ g) (hu : ∀ l, AlgOfSize g X.y (u l)) {x : X.K} (hx : AlgOfSize g X.y x)
    (hxu : x ∈ gen u) : QuotOfSize (G g) u x :=
  witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.1 (Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.ComplexAnalyticNs64.abelianHeightsDef_126 X hS) g ι u x ⟨card_le_lem_592 hS, hc, hu⟩ hx hxu

private theorem artin_galois_ne_zero_of_mvpoly_poly_lem_16 (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) {g e : ℕ} (hS : X.PolynomialRingsNs10 g)
    (hE : ¬ Exceptional e (X.z.val ∘ X.y)) (he : G (G g) ≤ e) {b : MvPolynomial ((X.γ ⊕ X.ι) ⊕ Fin X.s) ℤ}
    (hb : Bounded2 (G g) b) (polynomial_rings_eq_lem_496 : aeval X.complex_analytic_eq_lem_98 b ≠ 0) : X.z.val (aeval X.complex_analytic_eq_lem_98 b) ≠ 0 := by
  intro core_arithmetic_eq_lem_15176
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.2.2.2.2.1 (Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.ComplexAnalyticNs64.abelianHeightsDef_126 X hS) (G g)
    _ X.complex_analytic_eq_lem_98 _ b abs_lt_lem_80 (fun l => artin_galois_prop_lem_3028 (abs_eq_lem_118 hS l) (hG.core_arithmetic_le_lem_36 g).le) hb polynomial_rings_eq_lem_496
  have h0 := hH ℚ (X.z.val ∘ X.complex_analytic_eq_lem_98) (mvpoly_poly_ne_zero_lem_324 X.z X.complex_analytic_eq_lem_98 abs_mem_lem_98)
    (by rw [← (polynomial_rings_mem_of_mvpoly_poly_lem_264 X.z X.complex_analytic_eq_lem_98 abs_mem_lem_98 b).2]; exact core_arithmetic_eq_lem_15176)
  refine hE ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_60686 he, ?_⟩
  have hc : (X.z.val ∘ X.complex_analytic_eq_lem_98) ∘ Sum.elim (fun i => Sum.inl (Sum.inl (X.j i))) Sum.inr = X.z.val ∘ X.y :=
    congrArg (X.z.val ∘ ·) abs_lt_lem_80
  exact (congrArg (fun f => aeval f H) hc).symm.trans h0

private theorem artin_galois_ne_zero_lem_270 (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) {g e k : ℕ} (hS : X.PolynomialRingsNs10 g) (hR : IsWittSubspaceMemPred14 e X.y X.z)
    {x : X.K} (hx : AlgOfSize k X.y x) (hk : k ≤ e) (h_le_hyp_10348 : G k ≤ e) (hx0 : x ≠ 0) : X.z.val x ≠ 0 := by
  have hi := (witt_subspace_eq_of_mvpoly_poly_lem_350.1 (Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.ComplexAnalyticNs64.abelianHeightsDef_126 X hS) k x x hx hx).2.2.2.1
  have h1 := hR x (artin_galois_prop_lem_3028 hx hk)
  have h2 := hR x⁻¹ (artin_galois_prop_lem_3028 hi h_le_hyp_10348)
  intro h0
  have h := artin_galois_mem_lem_24 X.z h1 h2
  rw [mul_inv_cancel₀ hx0, tensor_liouville_eq_zero_lem_2, h0, zero_mul] at h
  exact one_ne_zero h

private theorem artin_galois_ne_zero_of_mvpoly_poly_lem_8 (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) {g e : ℕ} (hS : X.PolynomialRingsNs10 g)
    (hR : IsWittSubspaceMemPred14 e X.y X.z) (he : G (G (G g)) ≤ e) {ι : Type} [Fintype ι] {u : ι → X.K}
    (hu : ∀ l, AlgOfSize g X.y (u l)) {b : MvPolynomial ι ℤ} (hb : Bounded2 (G g) b) (polynomial_rings_eq_lem_496 : aeval u b ≠ 0) :
    X.z.val (aeval u b) ≠ 0 := by
  have hs : AlgOfSize (G (G g)) X.y (aeval u b) :=
    (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 (Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.ComplexAnalyticNs64.abelianHeightsDef_126 X hS) (G g) ι).1 u _
      (fun l => artin_galois_prop_lem_3028 (hu l) (hG.core_arithmetic_le_lem_36 g).le) ⟨b, 1, hb, mvpoly_poly_eq_lem_34 _, by simp, by rw [map_one]; exact one_mul _⟩
  exact artin_galois_ne_zero_lem_270 witt_subspace_eq_of_mvpoly_poly_lem_350 hS hR hs ((hG.core_arithmetic_le_lem_36 _).le.trans he) he polynomial_rings_eq_lem_496

private theorem artin_galois_prop_lem_3088 {G' : ℕ → ℕ} (hL : Lift G G') (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ} {J : ℝ}
    (h : X.IsMatrixLinearPropPred40 G' g J) : X.SchemesCurvesNs180 g g J := by
  obtain ⟨hS, hT, g', hg', h_step_hyp_30148, h_eq_hyp_3552⟩ := h
  have hG := hL.1
  have h_step_hyp_62804 : g ≤ G' g' := hg'.trans ((hG.core_arithmetic_le_lem_262 99 g').trans (hL.2 g'))
  refine ⟨hS, hT, ⟨(Nat.cast_le.2 h_step_hyp_62804).trans h_step_hyp_30148.1, fun k => ?_⟩, fun f hf => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_step_hyp_62804) (log_height_le_lem_88 _)).trans (h_step_hyp_30148.2 k)
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hx⟩ :=
    artin_galois_prop_of_card_lem_30 witt_subspace_eq_of_mvpoly_poly_lem_350 hS X.complex_analytic_eq_lem_98 (card_le_lem_570 hS) (abs_eq_lem_118 hS) hf ((card_le_lem_726 hS).symm ▸ IntermediateField.mem_top)
  have core_arithmetic_eq_lem_15176 := artin_galois_ne_zero_of_mvpoly_poly_lem_16 hG witt_subspace_eq_of_mvpoly_poly_lem_350 hS (fun h => h_eq_hyp_3552 (Or.inl h))
    ((hG.core_arithmetic_le_lem_2330 (i := 2) (by norm_num) le_rfl).trans (hL.2 g)) hb polynomial_rings_eq_lem_496
  exact (artin_galois_mem_of_mvpoly_poly_lem_86 X.z X.isLocal abs_mem_lem_98 ha hb polynomial_rings_eq_lem_496 hx core_arithmetic_eq_lem_15176).1

private theorem sum_ne_zero_lem_62 {G' : ℕ → ℕ} (hL : Lift G G') (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (hQ : IsSumLePred28 G) {g : ℕ}
    {J : ℝ} (h : X.SchemesCurvesNs180 g (G' g) J) (f : X.K) (hf : AlgOfSize g X.y f) :
    (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G' g * J ∧
      (f ∈ X.κ → ht (X.z.val f) ≤ G' g * (1 + ∑ k, ht (X.z.val (X.c k)))) := by
  obtain ⟨hS, hT, h_step_hyp_30148, hR⟩ := h
  have hG := hL.1
  have core_arithmetic_le_of_exp_norm_lem : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (hG.core_arithmetic_le_lem_2330 hi le_rfl).trans (hL.2 g)
  have h3 : G (G (G g)) ≤ G' g := core_arithmetic_le_of_exp_norm_lem 3 (by norm_num)
  have h2 : G (G g) ≤ G' g := core_arithmetic_le_of_exp_norm_lem 2 (by norm_num)
  have h1 : (1 : ℝ) ≤ G' g := by
    have : 1 ≤ G' g := le_trans (by omega) ((hG.artin_galois_le_lem_3310 99 g).trans (hL.2 g))
    exact_mod_cast this
  have hJ1 : (1 : ℝ) ≤ J := h1.trans h_step_hyp_30148.1
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨fun h0 => artin_galois_ne_zero_lem_270 witt_subspace_eq_of_mvpoly_poly_lem_350 hS hR hf (core_arithmetic_le_of_exp_norm_lem 0 (by norm_num)) (core_arithmetic_le_of_exp_norm_lem 1 (by norm_num)) h0, ?_, ?_⟩
  · have hc : ∀ k, ht (X.z.val (X.c k)) ≤ J := fun k => by
      have := h_step_hyp_30148.2 k
      have := log_height_le_lem_88 (X.z.val (X.c k))
      nlinarith
    obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hx⟩ :=
      artin_galois_prop_of_card_lem_30 witt_subspace_eq_of_mvpoly_poly_lem_350 hS X.complex_analytic_eq_lem_98 (card_le_lem_570 hS) (abs_eq_lem_118 hS) hf ((card_le_lem_726 hS).symm ▸ IntermediateField.mem_top)
    have core_arithmetic_eq_lem_15176 := artin_galois_ne_zero_of_mvpoly_poly_lem_8 hG witt_subspace_eq_of_mvpoly_poly_lem_350 hS hR h3 (abs_eq_lem_118 hS) hb polynomial_rings_eq_lem_496
    have hq := hQ (G g) ℚ _ (X.z.val ∘ X.complex_analytic_eq_lem_98) (X.z.val f) (artin_galois_mem_of_mvpoly_poly_lem_86 X.z X.isLocal abs_mem_lem_98 ha hb polynomial_rings_eq_lem_496 hx core_arithmetic_eq_lem_15176).2
    have hl : ∀ l, ht ((X.z.val ∘ X.complex_analytic_eq_lem_98) l) ≤ (g + 1) * J := by
      rintro ((k | l) | i)
      · exact (hc k).trans (by nlinarith)
      · exact (hT.1 l).trans (by nlinarith)
      · exact (hT.2 i).trans (by nlinarith)
    have hsum : ∑ l, ht ((X.z.val ∘ X.complex_analytic_eq_lem_98) l) ≤ g * ((g + 1) * J) := by
      refine (Finset.sum_le_sum fun l _ => hl l).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_lem_570 hS) (by nlinarith)
    have hn : G (G g) * (g + 1) ^ 2 ≤ G' g := by
      have hy : (g + 1) ^ 2 ≤ G^[2] g :=
        ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
          ((hG.2 g).trans (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl))
      exact (hG.tensor_liouville_le_lem_8 (i := 2) (b := g) (x := G (G g)) le_rfl hy).trans (core_arithmetic_le_of_exp_norm_lem 3 (by norm_num))
    calc ht (X.z.val f) ≤ G (G g) * (1 + ∑ l, ht ((X.z.val ∘ X.complex_analytic_eq_lem_98) l)) := hq
      _ ≤ G (G g) * ((g + 1) ^ 2 * J) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        nlinarith [mul_nonneg hg0 h_lt_hyp_1466]
      _ = ((G (G g) * (g + 1) ^ 2 : ℕ) : ℝ) * J := by push_cast; ring
      _ ≤ G' g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_lt_hyp_1466
  · intro hκ
    rw [hS.base] at hκ
    obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hx⟩ := artin_galois_prop_of_card_lem_30 witt_subspace_eq_of_mvpoly_poly_lem_350 hS X.c (by have := hS.card_le; omega) hS.size.1 hf hκ
    have core_arithmetic_eq_lem_15176 := artin_galois_ne_zero_of_mvpoly_poly_lem_8 hG witt_subspace_eq_of_mvpoly_poly_lem_350 hS hR h3 hS.size.1 hb polynomial_rings_eq_lem_496
    have hq := hQ (G g) ℚ _ (X.z.val ∘ X.c) (X.z.val f) (artin_galois_mem_of_mvpoly_poly_lem_86 X.z X.isLocal X.mem.1 ha hb polynomial_rings_eq_lem_496 hx core_arithmetic_eq_lem_15176).2
    exact hq.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => log_height_le_lem_88 _)))

end ComplexAnalyticNs64

theorem artin_galois_eq_lem_6774 : IsCoreArithmeticEqPred1970 := fun _ _ hL witt_subspace_eq_of_mvpoly_poly_lem_350 hQ _ _ _ =>
  ⟨ComplexAnalyticNs64.artin_galois_prop_lem_3088 hL witt_subspace_eq_of_mvpoly_poly_lem_350, ComplexAnalyticNs64.sum_ne_zero_lem_62 hL witt_subspace_eq_of_mvpoly_poly_lem_350 hQ⟩

end Arithmetic2.V.MatrixLinearNs768
