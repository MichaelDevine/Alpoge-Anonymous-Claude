import Proofs.PolynomialRings.RSchemesCurvesEq
import Proofs.PolynomialRings.ArtinGaloisNs1126PolynomialRings22
import Proofs.PolynomialRings.PolynomialRingsNs768PolynomialRingsExists

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.H.U.ArtinGaloisNs1126
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisNs1728)
open OptimalSubvarieties.MatrixLinearNs1842 (ht ConvexMeasureNs1494)
open MixedShimura.R (CoreArithmeticNs226)
open NumberField PureShimura.H.PolynomialRingsNs2178 Height Module Classical
open PureShimuraBounds.PolynomialRingsNs768 (CoreArithmeticNs3798 PolynomialRingsNs1590 abelian_heights_eq_lem_14 coreArithmeticDef_306 polynomial_rings_eq_lem_2122 polynomial_rings_le_lem_1154 polynomial_rings_exists_of_card_lem_4 matrix_linear_le_lem_576 core_arithmetic_le_lem_2860)
open CoreArithmeticNs1418 (core_arithmetic_le_lem_4468 abs_le_lem_1444 matrix_linear_le_lem_1746 core_arithmetic_le_lem_5820)
attribute [local irreducible] CoreArithmeticNs1418.E
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} {m m₀ : ℕ}
theorem log_height_card_le_of_mvpoly_poly_lem {κ : Type} [Fintype κ] {f : MvPolynomial κ ℤ} {Y : ℕ} (p : MatrixLinearNs1270 f Y (2 ^ Y)) (k : AlgClosureLoc10) [NumberField k] (u : κ → k) (H : ℝ)
    (d : (finrank ℚ k : ℝ) ≤ H) (h : ∀ c, logHeight₁ (u c) ≤ H) :
    logHeight₁ (aeval u f) ≤ ((Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) : ℕ) * H := by
  obtain ⟨p1, p2⟩ := MatrixLinearNs2372.CurveReduction.ArtinGaloisNs678.submoduleAbsDef_2 κ f Y _ p
  have H0 := (finrank_le_lem_6.trans_le d).le
  have matrix_linear_le_lem_2338 : ∀ {ι : Type} (x : ι → k) (g : ℝ) (s : Finset ι), (∀ i ∈ s, logHeight₁ (x i) ≤ g) →
      logHeight₁ (∑ i ∈ s, x i) ≤ s.card * (g + H) ∧ logHeight₁ (∏ i ∈ s, x i) ≤ s.card * g := fun x g s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s m ih =>
      intro w
      obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := ih fun i c => w i (Finset.mem_cons_of_mem c)
      have := w a (Finset.mem_cons_self a s)
      rw [Finset.sum_cons, Finset.prod_cons, Finset.card_cons]
      push_cast
      exact ⟨by linarith [matrix_linear_le_lem_250 d (x a) (∑ i ∈ s, x i)], by linarith [logHeight₁_mul_le (x a) (∏ i ∈ s, x i)]⟩
  have dg : ∀ μ ∈ f.support, ∀ i, μ i ≤ Y := fun μ m i =>
    (MvPolynomial.monomial_le_degreeOf i m).trans ((MvPolynomial.degreeOf_le_totalDegree f i).trans p1)
  have cd : f.support.card ≤ (Y + 1) ^ Fintype.card κ := (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (Y + 1))
    (fun μ : κ →₀ ℕ => ⇑μ) (fun μ m => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (dg μ m i)))
    DFunLike.coe_injective.injOn).trans_eq (by simp)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (matrix_linear_le_lem_2338 _ (2 * 2 ^ Y * H + Fintype.card κ * (Y * H)) _ fun μ m => (logHeight₁_mul_le _ _).trans (add_le_add ?_
    (matrix_linear_le_lem_2338 _ _ _ fun i _ => ?_).2)).1.trans ?_
  · have a := (matrix_linear_le_lem_2338 (fun _ => 1) H (Finset.range (f.coeff μ).natAbs) fun _ _ => by simpa using H0).1
    have b : ((f.coeff μ).natAbs : ℝ) ≤ 2 ^ Y := by rw [Nat.cast_natAbs, Int.cast_abs]; exact p2 μ
    rw [Finset.sum_const, Finset.card_range, nsmul_one] at a
    have c : logHeight₁ (algebraMap ℤ k (f.coeff μ)) = logHeight₁ ((f.coeff μ).natAbs : k) := by
      rcases Int.natAbs_eq (f.coeff μ) with e | e <;> conv_lhs => rw [e]
      · rw [map_natCast]
      · rw [map_neg, map_natCast, logHeight₁_neg]
    nlinarith
  · rw [logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (dg μ m i)) (h i) (by rw [logHeight₁_eq_logHeight]; exact logHeight_nonneg _) Y.cast_nonneg
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 cd) (by positivity)).trans_eq ?_
    push_cast
    ring
theorem log_height_finrank_exists_of_mvpoly_poly_lem {κ : Type} [Fintype κ] {Y : ℕ} {q : Polynomial (MvPolynomial κ ℤ)} (hs : IsCoeffNatDegMvpolyLePred q Y) :
    ∃ g ≤ (2 * Y + 1) * ((Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) + 1), ∀ (k : AlgClosureLoc10) [NumberField k] (u : κ → k) (b : k)
    (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) → q.eval₂ (mvpolyPolyDef_146 u) b = 0 → logHeight₁ b ≤ g * H := by
  have hq := hs.1
  have hg := fun i => log_height_card_le_of_mvpoly_poly_lem (hs.2.2 i)
  generalize (Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) = G at hg ⊢
  have hG : ∀ i < q.natDegree, G ≤ G := fun _ _ => le_rfl
  refine ⟨(2 * q.natDegree + 1) * (G + 1), Nat.mul_le_mul_right _ (by have := hs.2.1; omega), fun k _ u b H d h e => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one, one_mul] at e
  generalize q.natDegree = n at hG e ⊢
  rcases n with _ | n
  · simp at e
  have H0 := (finrank_le_lem_6.trans_le d).le
  have MatrixLinearNs1222 := mul_nonneg G.cast_nonneg H0
  have := coeff_dvd_lem_14 (H := (G + 1) * H) (by linarith) b n (fun i => mvpolyPolyDef_146 u (q.coeff i)) fun i a => (hg i k u H d h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (hG i (Nat.lt_succ_of_le a)).trans (Nat.le_succ G)) H0)
  rw [eq_neg_of_add_eq_zero_left e, logHeight₁_neg, logHeight₁_pow] at this
  push_cast at this ⊢
  linarith
section
variable (loc : MixedShimura.R.IsSchemesCurvesEqPred352) (wt : OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3752) (z : IsArtinGaloisMemPred14 C ζ) (G : MatrixLinearNs556 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (MatrixLinearNs996 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 G.x) (artin_galois_le_lem_2234 : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ p₀))
  (E : MatrixLinearNs1768 (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m) {X : ℕ} (hX : CoreArithmeticNs1418.ContainsSpecialLinear X)
  (sz : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card < X) (fr : PolynomialRingsNs1590 C ζ m₀ X)
include loc wt z MatrixLinearNs996 e0 hΨ artin_galois_le_lem_2234 x0 n₀ hj E hX sz fr
theorem polynomial_rings_ne_zero_lem_138 {c : ℕ} (mvpoly_poly_eq_lem_1066 : c = CoreArithmeticNs1418.E 9 X) (t : Fin G.n → G.K) (matrix_linear_le_lem_2338 : ∀ ψ ∈ Ψ, CoreArithmeticNs3798 t (N * ψ) X) :
    ∀ a, CoreArithmeticNs786 Ψ N e a t → ∀ y (k₀ k : AlgClosureLoc10) [NumberField k₀] [NumberField k] (η : ℝ) (s : CoreArithmeticNs226)
    (pt : mvpolyPolyDef_588 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → k₀ ≤ k → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : AlgClosureLoc10) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1))) → finrank ℚ k * A ≤ d * finrank ℚ k₀ → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * g) + d + (C.r 3 + 1) * A + A' + c ≤ B → (∃ O, s O) →
    (∀ p, s p → IsValProdExistsPred (C.𝒯 3) (linear_recurrence_le_lem (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → CoreArithmeticNs96 k₀ (ConvexMeasureGenNs C ζ m₀ m c B η k₀ y) 1 (d * (g * (η + 1)) / A' + 0) s := by
  intro a tow y k₀ k _ _ η s pt g d A A' B hy val_fld_3528 l₀ n0 hp h0 hb hd PolynomialRingsNs498 hc ⟨p₁, h₁⟩ hQ
  have hL := loc D C ζ z m₀ G.n N e G.M X G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 MatrixLinearNs996 e0 G.pos n₀
    (tow.1.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) (fun o => ⟨artin_galois_le_lem_2234 o, by rw [map_mul, map_natCast, hj]⟩)
    hX sz fr matrix_linear_le_lem_2338
  rw [← mvpoly_poly_eq_lem_1066] at hL
  clear mvpoly_poly_eq_lem_1066 sz
  rw [add_mul _ 1 A, one_mul] at hc
  choose! π h_eq_hyp_8952 h_step_hyp_35446 mem schemes_curves_prop_lem_1272 ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y) := fun o => by
    rw [artin_galois_mem_lem_24 pt (natCast_mem _ _) (G.artin_galois_le_lem_2152 o), sum_mem_lem, hp]
  obtain ⟨T, hT, MatrixLinearNs2180⟩ := (C.base 3 three_pos dvd_rfl).1.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y hy
  replace MatrixLinearNs2180 : ∀ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 MatrixLinearNs2180 c h) n0
  have h_mem_hyp_2240 : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (artin_galois_le_lem_2234 _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (MatrixLinearNs2180 c h) ((vb (some c)).symm.trans (by rw [q, artin_galois_eq_zero_lem_6]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, CoreArithmeticNs2740⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p, s p → p.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) = p.valuation (π p) ^ S := by
    have k : ∀ p, s p → p.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) = p.valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
      fun p h => by
      rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun c b => by rw [← ord p h _ (h_mem_hyp_2240 c b), vb, map_mul, h_eq_hyp_8952 p h, one_mul]; rfl
    obtain ⟨c, b, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun q => ((schemes_curves_prop_lem_1272 p₁ h₁ T hT).trans_lt (h_step_hyp_35446 p₁ h₁)).ne
      ((k p₁ h₁).trans ((congrArg _ q).trans (pow_zero _)))
    exact ⟨_, (Finset.sum_le_card_nsmul _ _ _ fun c b => (h0 _ (h_mem_hyp_2240 c b)).2.le).trans
      (Nat.mul_le_mul_right _ (T.card_le_univ.trans_eq (Fintype.card_fin _))), ⟨_, h_mem_hyp_2240 c b, q⟩, k⟩
  have i₁ := fun {ψ} (h : ψ ∈ Ψ) => Finset.mem_insert_of_mem (b := 0) h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (val pt ψ₁) (Nat.pos_of_ne_zero a₁)
  obtain ⟨k', _, le, core_arithmetic_eq_lem_20546, rk⟩ := finrank_card_exists_of_mvpoly_poly_lem k (Polynomial.monic_X_pow_sub_C (MvPolynomial.X ()) a₁) (u := fun _ => val pt ψ₁)
    (fun _ => (hb _ (.inl (i₁ q₁))).1) (a := fun _ : Unit => w) fun _ => by simp [mvpolyPolyDef_146, hw]
  rw [Polynomial.natDegree_X_pow_sub_C, Fintype.card_unit, pow_one] at rk
  replace rk := (rk.trans (Nat.mul_le_mul_left _ (h0 _ q₁).2.le)).trans hd
  lift w to k' using core_arithmetic_eq_lem_20546 ()
  have polynomial_rings_lt_lem_158 : w ≠ 0 := by rintro rfl; exact (h0 _ q₁).1 (hw.symm.trans (zero_pow a₁))
  have matrixDetDef_36 : ∀ p, s p → p.valuation (π p) = p.valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have h_step_hyp_50782 : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have artinGaloisDef_540 : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c := fun T => by simp [h_step_hyp_50782]
  obtain ⟨H, coreArithmeticDef_776⟩ : ∃ H : ℝ, H = finrank ℚ k' * (g * (η + 1)) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [coreArithmeticDef_776]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → logHeight₁ (f b) ≤ H := fun b h =>
    coreArithmeticDef_776 ▸ (hb b h).2 k' le _ (hf b h)
  have hz : logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have h_norm_lt_hyp_2 : ∀ {i j : ℕ}, i ≤ j → logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := log_height_prod_le_lem_4 (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine CoreArithmeticNs96.core_arithmetic_eq_lem_128 wt (matrix_linear_mem_of_mvpoly_poly_lem_134 wt (l₀.trans le) rk PolynomialRingsNs498 polynomial_rings_lt_lem_158 (coreArithmeticDef_776 ▸ hz)) (.mvpoly_poly_eq_lem wt ?_)
  obtain ⟨y', yz, h_step_hyp_56290, h_step_hyp_52004, log_eventually_fld, -, h_step_hyp_49678, h_step_hyp_13348, core_arithmetic_eq_lem_7230⟩ := combinatorics_graph_eq_of_finrank_lem E c₀ false w (f (G.ξ none)) (fun _ => w ^ S / ∏ c ∈ T, f (G.ξ (some c)))
    (fun _ c => f (G.ξ (some c))) (fun _ => 0) (fun T => if T ∈ C.𝒯 3 then (∏ c ∈ T, f (G.ξ (some c))) / w else 0)
    (Sum.elim (fun ψ => f ψ.1) fun i => f (t i) / w ^ a (t i))
  have hat : ArtinGaloisNs1958 (coreArithmeticDef_924 E c₀ false) ζ (fun _ => y) fun i => y' i := ⟨by simp only [h_step_hyp_56290, h_step_hyp_50782]; rfl, fun j => ⟨hy, n0, fun c => by
    simp only [log_eventually_fld, h_step_hyp_50782]; rfl⟩⟩
  obtain ⟨σ, artinGaloisDef_1116⟩ : ∃ σ : G.K → Fin m, ∀ ψ ∈ insert 0 Ψ, y' (σ ψ) = f ψ :=
    ⟨fun ψ => if h : _ then E (.inr (.inr (.inr (.inr (.inr (.inl ⟨ψ, h⟩)))))) else E (.inl true), fun ψ h => by simp only [dif_pos h, h_step_hyp_13348]; rfl⟩
  have r1 := mul_nonneg (C.r 3).cast_nonneg H0
  have r2 := mul_nonneg A.cast_nonneg H0
  have matrix_linear_le_lem_238 := mul_nonneg (C.r 3 * A).cast_nonneg H0
  refine ⟨coreArithmeticDef_924 E c₀ false, fun _ => y, k', ‹_›, y', l₀.trans le, rfl, hat, by rwa [yz], rk.trans (Nat.mul_le_mul_right _ (by omega)),
    val_iff_lem_104 (core_arithmetic_eq_lem_7230 (logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (log_height_le_lem_154 _ _).trans (by linarith [h_norm_lt_hyp_2 S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(log_height_le_lem_154 _ _).trans (by linarith [hP T]), by rw [logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (log_height_le_lem_154 _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), h_norm_lt_hyp_2 (h0 _ (tow.2.1 i)).2.le])⟩)) ?_, fun P MatrixLinearNs1156 => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [log_eventually_fld, yz, h_step_hyp_49678, if_pos h, mul_div_cancel₀ _ polynomial_rings_lt_lem_158]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' P _ tow rfl nofun hat (by omega) (by rwa [yz])
      (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [artinGaloisDef_1116 _ (i₁ (tow.2.1 i)), yz, h_step_hyp_13348, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ polynomial_rings_lt_lem_158)]) fun p ⟨b, nb⟩ => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * g) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) finrank_le_lem_6.le)
    rw [coreArithmeticDef_776]; push_cast; ring
  · simp only [h_step_hyp_52004, log_eventually_fld, yz]
    exact div_mul_cancel₀ _ fun q => Finset.prod_ne_zero_iff.2 MatrixLinearNs2180 ((artinGaloisDef_540 T).symm.trans (congrArg Subtype.val q))
  · have := mvpoly_poly_mem_lem_304 pt (fun ψ : ↥(insert 0 Ψ) => artin_galois_mem_lem_1018 (hΨ _ ψ.2)) F
    rw [q, artin_galois_eq_zero_lem_6] at this
    rw [map_zero, this]
    exact (MvPolynomial.comp_aeval_apply _ (algebraMap k' ℂ).toIntAlgHom F).trans
      (congrArg (aeval · F) (funext fun ψ => (congrArg Subtype.val (artinGaloisDef_1116 _ ψ.2)).trans (hf _ (.inl ψ.2))))
  · rw [artinGaloisDef_1116 _ (artin_galois_le_lem_2234 o), hf _ (.inl (artin_galois_le_lem_2234 o)), vb]
    cases o <;> simp [h_step_hyp_56290, log_eventually_fld, h_step_hyp_50782]
  have abelianHeightsDef_260 := (matrixDetDef_36 p b).ge.trans_lt (h_step_hyp_35446 p b)
  have val_le_lem_110 : ∀ ψ ∈ Ψ, p.valuation (f ψ) = p.valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, matrixDetDef_36 p b]
  obtain ⟨ϖ, -, h_step_hyp_40416, IsMatrixLinearLePred76, IsPolynomialRingsIffPred48⟩ := deriv_norm_eventually_lem _ polynomial_rings_lt_lem_158 ((val_iff_lem_312 (algebraMap k' ℂ) p w).2 abelianHeightsDef_260)
  obtain ⟨i, hi⟩ := IsPolynomialRingsIffPred48 w ((p.valuation_le_one_iff _).1 abelianHeightsDef_260.le) polynomial_rings_lt_lem_158
  refine ⟨core_arithmetic_eq_lem_7230 (fun x => (x : ℂ) ∈ p) (zero_mem _) ((p.valuation_le_one_iff _).1 abelianHeightsDef_260.le)
    (h_step_hyp_50782 none ▸ MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_mem_lem_808 _ z.1) (fun _ => ?_) (fun _ c => h_step_hyp_50782 (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [artinGaloisDef_1116 _ (i₁ q), yz, ← map_pow, MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_20, map_pow, map_pow]; exact val_le_lem_110 ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((val_iff_lem_312 _ _ _).2 abelianHeightsDef_260).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb (polynomial_rings_prop_of_val_lem_22 h_step_hyp_40416
      (hi.trans_le (pow_le_pow_right_of_le_one' h_step_hyp_40416.le (by omega)))), h_step_hyp_40416, IsMatrixLinearLePred76, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
  · rw [IntermediateField.coe_div, artinGaloisDef_540, IntermediateField.coe_pow, map_div₀, map_pow, CoreArithmeticNs2740 p b, matrixDetDef_36 p b]
    exact div_le_one_of_le₀ le_rfl zero_le
  · split_ifs with q
    · rw [IntermediateField.coe_div, artinGaloisDef_540, map_div₀]
      exact div_le_one_of_le₀ ((schemes_curves_prop_lem_1272 p b T q).trans_eq (matrixDetDef_36 p b)) zero_le
    · simp
  · rcases Finset.mem_insert.1 ψ.2 with q | q
    · rw [Sum.elim_inl, hf _ (.inl ψ.2), q, artin_galois_eq_zero_lem_6, map_zero]; exact zero_le
    · exact (val_le_lem_110 _ q).trans_le (pow_le_one' abelianHeightsDef_260.le _)
  · rw [Sum.elim_inr, IntermediateField.coe_div, IntermediateField.coe_pow, map_div₀, map_pow, val_le_lem_110 _ (tow.2.1 i)]
    exact div_le_one_of_le₀ le_rfl zero_le
theorem polynomial_rings_exists_lem_796 (matrixDef_896 : PureShimuraBounds.PolynomialRingsNs768.IsFinrankValExistsPred4) (al : PureShimuraBounds.PolynomialRingsNs410 X ζ) (mvpolyPolyProdDef_8 : m ≤ X) (h_eq_hyp_6174 : ∀ ψ ∈ insert 0 Ψ, CoreArithmeticNs3798 G.ξ ψ X)
    (tow : ∀ a, ∃ t : Fin G.n → G.K, CoreArithmeticNs786 Ψ N e a t ∧ ∀ ψ ∈ Ψ, CoreArithmeticNs3798 t (N * ψ) X) : ∃ c ≤ CoreArithmeticNs1418.E 12 X,
    ∀ y (k : AlgClosureLoc10) [NumberField k] η (P : ℕ) (s : CoreArithmeticNs226) (pt : mvpolyPolyDef_588 G.x →+* ℂ),
    C.ArtinGaloisNs846 k y → 0 ≤ η → (∀ c, CoreArithmeticNs2000 η (linear_recurrence_le_lem (C.θ 3) c₀ y c)) → 2 ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ O, s O → (∀ c, linear_recurrence_le_lem (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) < 1) →
    CoreArithmeticNs96 k (ConvexMeasureGenNs C ζ m₀ m c (P ^ c) η k y) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  obtain ⟨c₁, e₁⟩ : ∃ c₁, c₁ = CoreArithmeticNs1418.E 9 X := ⟨_, rfl⟩
  have polynomial_rings_eq_lem_148 := polynomial_rings_ne_zero_lem_138 loc wt z G MatrixLinearNs996 e0 hΨ artin_galois_le_lem_2234 x0 n₀ hj E hX sz fr e₁
  obtain ⟨a, a1, a0, ho, -, polynomialRingsDef_528⟩ := matrixDef_896 ζ X hX z.1 al
  have MatrixLinearNs1222 := G.pos
  obtain ⟨F, cF, hF⟩ : ∃ F : Finset G.K, Fintype.card F ≤ X ∧ ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, (Fintype.card_coe _).trans_le ((Finset.card_union_le _ _).trans ((add_le_add
      (Finset.card_insert_le _ _) Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))),
      fun b => by rw [Finset.mem_union]; simp⟩
  have IsCoeffExistsPred14 : ∀ b : F, b.1 ∈ mvpolyPolyDef_588 G.x ∧ CoreArithmeticNs3798 G.ξ b.1 X := fun b => ((hF _).1 b.2).elim (fun h => ⟨artin_galois_mem_lem_1018 (hΨ _ h), h_eq_hyp_6174 _ h⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.artin_galois_le_lem_2152 o, polynomial_rings_eq_lem_2122 hX o⟩
  obtain ⟨M, M0, MatrixLinearNs328, hM⟩ : ∃ M : ℕ, 0 < M ∧ M ≤ 1 ∧ ∀ b : F, CoreArithmeticNs3798 G.ξ (M * b.1) X :=
    ⟨1, one_pos, le_rfl, fun b => by rw [Nat.cast_one, one_mul]; exact (IsCoeffExistsPred14 b).2⟩
  obtain ⟨q, hq, IsMvpolyPolyCoeffNeZeroPred⟩ := polynomial_rings_exists_of_card_lem_4 hX cF hM
  have MatrixLinearNs1718 : CoreArithmeticNs1418.E 1 X ≤ c₁ := e₁ ▸ core_arithmetic_le_lem_5820 (by omega) X
  generalize CoreArithmeticNs1418.E 1 X = Y at hq MatrixLinearNs1718
  obtain ⟨g₁, q₁, hg₁⟩ := log_height_finrank_exists_of_mvpoly_poly_lem hq
  obtain ⟨g, hg⟩ : ∃ g, g = g₁ * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = a * Y ^ Fintype.card F := ⟨_, rfl⟩
  obtain ⟨c, mvpoly_poly_coeff_le_lem_128, hc⟩ : ∃ c, c + c₁ ≤ CoreArithmeticNs1418.E 12 X ∧ ∀ P, 2 ≤ P → (fun A => m * ((C.r 3 + 1) * (A + 1) * g) + d * A +
      (C.r 3 + 1) * A + cont_mem_lem_4 (A ^ Ψ.card) (d * A * g) P + (A ^ Ψ.card + (c₁ + (M * G.M + 1)))) (cont_mem_lem_4 Ψ.card (d * g) P) ≤ P ^ c := by
    have PolynomialRingsNs1846 : X ≤ c₁ := e₁ ▸ core_arithmetic_le_lem_4468 9 X
    have h₁ := hX.mono PolynomialRingsNs1846
    replace a1 : a ≤ c₁ := a1.trans (e₁ ▸ core_arithmetic_le_lem_5820 (by omega) X)
    have abelianHeightsDef_260 : d ≤ CoreArithmeticNs1418.E 1 c₁ := by rw [hd]; exact abelian_heights_eq_lem_14 h₁
    have complexAnalyticDef_38 : g ≤ CoreArithmeticNs1418.E 1 c₁ := by
      rw [Fintype.card_option, Fintype.card_fin] at q₁
      exact hg.trans_le ((Nat.add_le_add_right (Nat.mul_le_mul_right _ q₁) _).trans (abelian_heights_eq_lem_14 h₁))
    have complexAnalyticDef_128 : c₁ + (M * G.M + 1) ≤ CoreArithmeticNs1418.E 1 c₁ := abelian_heights_eq_lem_14 h₁
    have hW := h₁.E 1
    have complexAnalyticDef_66 := (core_arithmetic_le_lem_4468 1 c₁).trans (core_arithmetic_le_lem_4468 1 _)
    have h_le_hyp_11112 : CoreArithmeticNs1418.E 1 (CoreArithmeticNs1418.E 1 c₁) + c₁ ≤ CoreArithmeticNs1418.E 12 X := le_trans (abelian_heights_eq_lem_14 (hW.E 1)) (by rw [e₁, abs_le_lem_1444, abs_le_lem_1444, abs_le_lem_1444])
    generalize CoreArithmeticNs1418.E 1 c₁ = W at abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 h_le_hyp_11112 hW
    have core_arithmetic_exists_lem_772 := coreArithmeticDef_306 hW
    have pd := PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226.const (X := W) d
    have logSuppCoeffDef := fun {j j' n d} (n' : PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226 j W n) (d' : PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226 j' W d) => show PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226 _ W (fun P => cont_mem_lem_4 (n P) (d P) P) from
      (((PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226.const 2).mul .polynomial_rings_eq_lem_6).mul (n'.mul d')).add (.const 1)
    have polynomial_rings_eq_lem_1446 := logSuppCoeffDef (.const Ψ.card) (pd.mul (.const g))
    have pr := PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226.const (X := W) (C.r 3 + 1)
    exact ⟨_, h_le_hyp_11112, ((((((PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226.const m).mul ((pr.mul (polynomial_rings_eq_lem_1446.add (.const 1))).mul (.const g))).add (pd.mul polynomial_rings_eq_lem_1446)).add
      (pr.mul polynomial_rings_eq_lem_1446)).add (logSuppCoeffDef (polynomial_rings_eq_lem_1446.pow Ψ.card) ((pd.mul polynomial_rings_eq_lem_1446).mul (.const g)))).add ((polynomial_rings_eq_lem_1446.pow Ψ.card).add
        (.const (c₁ + (M * G.M + 1))))).ex hW⟩
  refine ⟨c + c₁, mvpoly_poly_coeff_le_lem_128, fun y k _ η P s pt core_arithmetic_prop_lem_2620 val_fld_3528 hs BinaryPolynomial n0 hp h0 hQ => ?_⟩
  clear mvpoly_poly_coeff_le_lem_128 e₁ sz q₁
  replace hc := (hc P BinaryPolynomial).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have abelianHeightsDef_240 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace IsMvpolyPolyCoeffNeZeroPred : ∀ b : F, q.eval₂ (mvpolyPolyDef_146 fun o : Option _ => o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := PolynomialRingsNs296.val_eq_lem_260 pt G.artin_galois_le_lem_2152 (mul_mem (natCast_mem _ M) (IsCoeffExistsPred14 b).1) (IsMvpolyPolyCoeffNeZeroPred b)
    rwa [funext hp, artin_galois_mem_lem_24 pt (natCast_mem _ M) (IsCoeffExistsPred14 b).1, sum_mem_lem] at this
  obtain ⟨k₀, _, l₀, abs_mem_lem_412, r₀⟩ := polynomialRingsDef_528 k
  have h_exists_hyp_138 : ∀ o : Option _, o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y) ∈ k₀ := Option.forall.2 ⟨abs_mem_lem_412, fun c => l₀ (core_arithmetic_prop_lem_2620.2.2.2 c c₀)⟩
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := finrank_card_exists_of_mvpoly_poly_lem k₀ hq.1 h_exists_hyp_138 IsMvpolyPolyCoeffNeZeroPred
  replace r₁ : finrank ℚ k₁ ≤ d * finrank ℚ k :=
    (r₁.trans (Nat.mul_le_mul r₀ (Nat.pow_le_pow_left hq.2.1 _))).trans_eq (by rw [hd]; ring)
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : AlgClosureLoc10) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ abelianHeightsDef_240] at i
    have wittMvpolyPolyDef_84 : WittSubspaceNs114 M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    refine ⟨i, fun k' _ le x e => ?_⟩
    have d0 := (finrank_le_lem_6 (k := k')).le
    have d1 := mul_nonneg d0 val_fld_3528
    have d2 := mul_nonneg d0 a.cast_nonneg
    have d3 := mul_nonneg d2 val_fld_3528
    have u1 := hg₁ k' (fun o => ⟨_, le (l₁ (h_exists_hyp_138 o))⟩) (M * x) (finrank ℚ k' * ((a + 1) * (η + 1))) (by linarith) (Option.forall.2
      ⟨(artin_galois_eq_lem_5498 _ (one_mem _) one_ne_zero (log_height_finrank_ne_zero_lem.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith),
        fun c => (hs c k' _ rfl).trans (by linarith)⟩) ((map_eq_zero _).1 ((witt_subspace_eq_of_mvpoly_poly_lem_4 (algebraMap k' ℂ)).symm.trans (by
          rw [map_mul, map_natCast, show algebraMap k' ℂ x = val pt b from e]; exact IsMvpolyPolyCoeffNeZeroPred ⟨b, (hF b).2 h⟩)))
    have core_arithmetic_eq_lem_20322 := artin_galois_eq_lem_5498 (M : k') (one_mem _) one_ne_zero (log_height_finrank_ne_zero_lem.mono M.cast_nonneg) (by simpa using wittMvpolyPolyDef_84)
    have u4 := log_height_le_lem_154 (M * x) M
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')] at u4
    rw [hg]; push_cast
    linarith [mul_nonneg d1 M.cast_nonneg]
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have linear_recurrence_eq_lem_96 : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have mvpoly_poly_eq_lem_1986 := det_eq_lem_278 (n := Ψ.card) (d := d * g) val_fld_3528 BinaryPolynomial (A := cont_mem_lem_4 _ _ P) rfl
  have PolynomialRingsNs498 : 0 < cont_mem_lem_4 Ψ.card (d * g) P := Nat.succ_pos _
  generalize cont_mem_lem_4 Ψ.card (d * g) P = A at hc mvpoly_poly_eq_lem_1986 PolynomialRingsNs498
  have polynomial_rings_eq_lem_4406 := det_eq_lem_278 (n := A ^ Ψ.card) (d := d * A * g) val_fld_3528 BinaryPolynomial (A := cont_mem_lem_4 _ _ P) rfl
  have A1 : 0 < cont_mem_lem_4 (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize cont_mem_lem_4 (A ^ Ψ.card) (d * A * g) P = A' at hc polynomial_rings_eq_lem_4406 A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (CoreArithmeticNs96.core_arithmetic_eq_lem_128 wt (log_height_finrank_log_ne_zero_lem_2 wt (Nat.mul_pos M0 G.pos)) (CoreArithmeticNs96.core_arithmetic_eq_lem_128 wt (R := fun O => ∃ ψ, ArtinGaloisNs2846 k₁ (f ψ) A O) (b := (η / P + 1) / 2)
    (b' := (η / P + 1) / 2) (n := B) (combinatorics_graph_le_lem_994 ((wt k).1 Ψ Finset.univ (fun ψ => ArtinGaloisNs2846 k₁ (f ψ) A) (fun _ => d * (g * (η + 1)) / A) _
      (fun ψ _ => matrix_linear_mem_of_mvpoly_poly_lem_134 wt (l₀.trans l₁) r₁ PolynomialRingsNs498 (linear_recurrence_eq_lem_96 ψ) ((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)))
      fun O _ h => h.imp fun ψ b => ⟨Finset.mem_univ ψ, b⟩) (fun _ => id) (by simpa [mul_assoc] using mvpoly_poly_eq_lem_1986))
    ((CoreArithmeticNs96.convex_measure_prop_of_measurable_lem wt (ι := Ψ → Fin A) (n := 1) (b := (d * A : ℕ) * (g * (η + 1)) / A' + 0)
      (fun a => IsValProdExistsPred (C.𝒯 3) (linear_recurrence_le_lem (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun O ⟨p, pp, vp⟩ ⟨⟨b, nd⟩, nb⟩ => ?_)
      fun a ne => ?_).mono (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa [mul_assoc] using polynomial_rings_eq_lem_4406)))).mono
    (fun _ => id) le_rfl ?_
  rotate_right
  · obtain ⟨mem, schemes_curves_prop_lem_1272⟩ := hQ O b
    have wp := (val_iff_lem_312 (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, h_step_hyp_35446, IsMatrixLinearLePred76, IsPolynomialRingsIffPred48⟩ := deriv_norm_eventually_lem _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => IsPolynomialRingsIffPred48 (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (artin_galois_iff_lem_48.1 (poly_coeff_iff_lem_4.2 ⟨q, hq.1, IsMvpolyPolyCoeffNeZeroPred ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_mem_lem_808 O z.1, mem⟩))
      rwa [map_mul, PolynomialRingsNs296.polynomial_rings_prop_of_supp_lem_6 (dvd_mul_right _ _) (tensor_liouville_prop_lem_2 nd), one_mul, O.valuation_le_one_iff, ← hf] at this) (linear_recurrence_eq_lem_96 ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, polynomial_rings_prop_of_val_lem_22 h_step_hyp_35446 ((hj ψ).trans_le (pow_le_pow_right_of_le_one' h_step_hyp_35446.le c))⟩⟩,
      π, PolynomialRingsNs296.polynomial_rings_prop_of_supp_lem_6 (dvd_mul_left _ _) (tensor_liouville_prop_lem_2 nd), (val_iff_lem_312 _ O π).1 h_step_hyp_35446, mem, fun T h => (val_iff_lem_42 _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (core_arithmetic_prop_lem_2620.2.2.2 c c₀))⟩ π).1 (IsMatrixLinearLePred76 _ ((val_iff_lem_312 _ O _).2 (schemes_curves_prop_lem_1272 T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_20, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, absDef_436, matrix_linear_le_lem_2338⟩ := tow (ex a)
    exact (polynomial_rings_eq_lem_148 t matrix_linear_le_lem_2338 _ absDef_436 y k k₁ η _ pt g _ A A' B core_arithmetic_prop_lem_2620.1 val_fld_3528 (l₀.trans l₁) n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb ((Nat.mul_le_mul_right A r₁).trans_eq (mul_right_comm _ _ _)) A1 (by omega) ne fun _ => id).mono (fun _ h => h.mono val_fld_3528 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end
theorem polynomial_rings_prop_lem_1080 (wt : OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3752) (hh : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) (abelian_heights_eq_lem_3072 : PureShimuraBounds.PolynomialRingsNs768.IsArtinGaloisExistsPred130) (mono : PureShimuraBounds.PolynomialRingsNs768.IsCardExistsPred54) (matrixDef_896 : PureShimuraBounds.PolynomialRingsNs768.IsFinrankValExistsPred4) (free : PureShimuraBounds.PolynomialRingsNs768.ConvexMeasureStruct12)
    (loc : MixedShimura.R.IsSchemesCurvesEqPred352) : MixedShimuraBounds.R.IsCoreArithmeticExistsPred242 false := by
  intro D C ζ z m₀ R submoduleDef_248 submodule_iff_lem_122
  have matrix_linear_eq_lem_13958 := PureShimuraBounds.PolynomialRingsNs768.matrix_linear_eq_lem_13958
  have fr := free D C ζ z m₀ R submoduleDef_248 submodule_iff_lem_122
  have ArtinGaloisNs1956 := matrix_linear_le_lem_576 3 R
  have MatrixLinearNs1014 : PureShimuraBounds.A 3 (PureShimuraBounds.A 3 R) ≤ PureShimuraBounds.A 9 R := (matrix_linear_le_lem_576 3 _).trans_eq (by rw [core_arithmetic_le_lem_2860, core_arithmetic_le_lem_2860])
  generalize PureShimuraBounds.A 3 R = R₁ at fr ArtinGaloisNs1956 MatrixLinearNs1014
  have h₁ : CoreArithmeticNs1418.ContainsSpecialLinear R₁ := le_trans submoduleDef_248.1 ArtinGaloisNs1956
  have rR := submoduleDef_248.2.1.trans ArtinGaloisNs1956
  obtain ⟨Y, zmodDef_270⟩ : ∃ Y, Y = CoreArithmeticNs1418.E (20 * R₁ + 20) (CoreArithmeticNs1418.E ((20 * R₁ + 20 + R₁ + 9) * (R₁ + 1)) R₁) := ⟨_, rfl⟩
  have h_le_hyp_8076 : R₁ ≤ Y := zmodDef_270 ▸ (core_arithmetic_le_lem_4468 _ _).trans (core_arithmetic_le_lem_4468 _ _)
  have hY := h₁.mono h_le_hyp_8076
  have top : CoreArithmeticNs1418.E 15 Y ≤ PureShimuraBounds.A 9 R := le_trans (by rw [zmodDef_270, abs_le_lem_1444, abs_le_lem_1444]; exact matrix_linear_eq_lem_13958 _ R₁ h₁ (abelian_heights_eq_lem_14 h₁)) MatrixLinearNs1014
  obtain ⟨m, em⟩ : ∃ m, m = CoreArithmeticNs1418.E 1 Y := ⟨_, rfl⟩
  have h_mem_hyp_3988 : Y ≤ m := em ▸ core_arithmetic_le_lem_4468 1 Y
  have hm := hY.mono h_mem_hyp_3988
  obtain ⟨c, mvpoly_poly_eq_lem_1066⟩ : ∃ c, c = CoreArithmeticNs1418.E 12 m := ⟨_, rfl⟩
  have polynomial_rings_eq_of_matrix_lem_166 : m ≤ c := mvpoly_poly_eq_lem_1066 ▸ core_arithmetic_le_lem_4468 12 m
  obtain ⟨d, supp_coeff_eq_lem_16, hd⟩ : ∃ d, d + c ≤ PureShimuraBounds.A 9 R ∧ ∀ P, 2 ≤ P → (C.r 3 + 1) * ((C.r 3 + 1) * P) ^ c ≤ P ^ d := by
    have := core_arithmetic_le_lem_4468 1 c
    exact ⟨CoreArithmeticNs1418.E 1 c, le_trans (abelian_heights_eq_lem_14 ((hm.mono polynomial_rings_eq_of_matrix_lem_166).E 1)) (le_trans (by rw [mvpoly_poly_eq_lem_1066, em, abs_le_lem_1444, abs_le_lem_1444, abs_le_lem_1444]) top),
      ((PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226.const (X := c) (C.r 3 + 1)).mul (((PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs226.const (C.r 3 + 1)).mul .polynomial_rings_eq_lem_6).pow c)).ex (hm.mono polynomial_rings_eq_of_matrix_lem_166)⟩
  refine ⟨m, d + c, by omega, supp_coeff_eq_lem_16, fun y y' k _ ξ P polynomialRingsDef_452 _ BinaryPolynomial => ?_⟩
  have core_arithmetic_prop_lem_2620 := polynomialRingsDef_452.1
  have hs := fun c₀ c => abelian_heights_prop_lem_576 hh polynomialRingsDef_452 c₀ c (.refl ℂ)
  replace hd := (hd P BinaryPolynomial).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have val_fld_3528 := log_height_finrank_le_lem_42 ξ
  generalize ht ξ = η at hs val_fld_3528 ⊢
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  suffices key : CoreArithmeticNs96 k (ConvexMeasureGenNs C ζ m₀ m (d + c) B η k y) B (η / P + B) (ArtinGaloisNs2700 C y) from
    let ⟨F, f1, f2, linear_recurrence_eq_lem_228⟩ := key; ⟨F, f1, combinatorics_graph_le_lem_994 f2 (fun O b => ⟨b.1.2 nofun, b.2.2⟩) le_rfl, linear_recurrence_eq_lem_228⟩
  refine (CoreArithmeticNs96.convex_measure_prop_of_measurable_lem wt (W := ConvexMeasureGenNs C ζ m₀ m (d + c) B η k y) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ O => C.θ 3 y c₀ ≠ 0 ∧
      (∀ c, linear_recurrence_le_lem (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun O _ ⟨c₀, a1, a2, a3⟩ => ⟨c₀, a2, a1, a3⟩) fun c₀ ⟨_, n0, _⟩ => ?_).mono (fun _ => id)
    (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨G, pt, X, h_step_hyp_16072, IsArtinGaloisExistsPred550, nR, q⟩ := abelian_heights_eq_lem_3072 _ (fun o : Option _ => o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y)) (20 * R₁ + 20) R₁ h₁
      (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    obtain ⟨p₀, x0, n₀, hj⟩ := PureShimuraBounds.PolynomialRingsNs768.matrix_linear_eq_lem_8760 submoduleDef_248 (ArtinGaloisNs1956.trans h_step_hyp_16072) q Function.injective_id core_arithmetic_prop_lem_2620.1 n0 fun _ => rfl
    obtain ⟨Ψ, N, e, sub, MatrixLinearNs996, e0, WittSubspaceWeightNs10, h_step_hyp_50370, c1, hΨ, tow⟩ := mono G.n G.K G.x ((Finset.univ.image fun o => G.M * G.ξ o).erase 0) X _
      (h₁.mono h_step_hyp_16072) q.le.1 (core_arithmetic_le_lem_5820 (show 20 * G.n + 20 ≤ 20 * R₁ + 20 by omega) X) G.bas.1 (Finset.card_erase_le.trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))) fun φ h => by
      obtain ⟨a, h⟩ := Finset.mem_erase.1 h
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨a, q.int o⟩
    have l1 : CoreArithmeticNs1418.E (20 * R₁ + 20) X ≤ Y := zmodDef_270 ▸ matrix_linear_le_lem_1746 _ IsArtinGaloisExistsPred550
    have convexMeasureDef_642 := (core_arithmetic_le_lem_4468 _ X).trans l1
    have MatrixLinearNs328 := q.le.2
    have ci := Finset.card_insert_le 0 Ψ
    have s1 : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card + 1 ≤ CoreArithmeticNs1418.E 1 Y := abelian_heights_eq_lem_14 hY
    have s2 : 2 + (2 + (2 * C.r 3 + (C.r 3 + (2 ^ C.r 3 + (Ψ.card + 1 + G.n))))) ≤ CoreArithmeticNs1418.E 1 Y := abelian_heights_eq_lem_14 hY
    rw [← em] at s1 s2
    obtain ⟨c', l, hcc⟩ := polynomial_rings_exists_lem_796 (m := m) loc wt z G MatrixLinearNs996 e0 ((Finset.forall_mem_insert _ _ _).2 ⟨zero_mem _, fun ψ h => (hΨ ψ h).2.matrixLinearDef_44⟩)
      (fun o => Finset.mem_insert.2 (or_iff_not_imp_left.2 fun a => sub (Finset.mem_erase.2
        ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ o)⟩))) x0 n₀ hj (Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset, Fintype.card_coe]
          omega)).some hm s1 (fr.mono (h_le_hyp_8076.trans h_mem_hyp_3988)) matrixDef_896 (PureShimuraBounds.PolynomialRingsNs768.polynomial_rings_le_lem_1476 submoduleDef_248.2.2.1 (by omega)) le_rfl
      ((Finset.forall_mem_insert _ _ _).2 ⟨polynomial_rings_le_lem_1154 hm, fun ψ h => em ▸ ((hΨ ψ h).2.mono l1).mvpoly_poly_eq_lem_4 hY (by rw [Fintype.card_fin]; omega)
        fun i => (q.matrix_linear_eq_of_mvpoly_poly_lem_274 i).mono convexMeasureDef_642⟩) fun a => (tow a).imp fun t h => ⟨h.1, fun ψ u => (h.2 ψ u).mono (l1.trans h_mem_hyp_3988)⟩
    rw [← mvpoly_poly_eq_lem_1066] at l
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc y k η _ _ pt core_arithmetic_prop_lem_2620 val_fld_3528 (hs c₀) (BinaryPolynomial.trans PP) n0 q.ev
      (fun ψ h u => (hΨ ψ h).1 (q.abelian_heights_eq_lem_3072 ψ (hΨ ψ h).2 u)) fun p b => b.2).mono (fun _ h => h.mono val_fld_3528 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg val_fld_3528 P0.le]
end PureShimura.H.U.ArtinGaloisNs1126
