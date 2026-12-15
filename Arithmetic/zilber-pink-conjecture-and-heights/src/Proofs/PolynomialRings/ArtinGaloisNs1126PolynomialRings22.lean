import Proofs.AbelianHeights.ArtinGaloisNs1126MatrixLinearNs16

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U.ArtinGaloisNs1126
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisNs1728)
open OptimalSubvarieties.MatrixLinearNs1842 (ht ConvexMeasureNs1494)
open MixedShimura.R (CoreArithmeticNs226)
open NumberField PureShimura.H.PolynomialRingsNs2178 Height Module Classical
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} {m m₀ : ℕ}

theorem polynomial_rings_prop_of_val_lem_22 {k : AlgClosureLoc10} {x π : k} {A : ℕ} {O : ValuationSubring ℂ} (a : (O.comap (algebraMap k ℂ)).valuation π < 1)
    (b : (O.comap (algebraMap k ℂ)).valuation x ≤ (O.comap (algebraMap k ℂ)).valuation π ^ A) : ArtinGaloisNs2846 k x A O :=
  ⟨π, (val_iff_lem_312 _ _ _).1 a, by rwa [← map_pow, val_iff_lem_42, map_pow, map_pow] at b⟩
def IsValProdExistsPred {K : Type} {r : ℕ} (𝒯 : Finset (Finset (Fin r))) (u : Fin r → ℂ) (M : ℕ) (Ψ : Finset K) (f : K → ℂ) (a : K → ℕ) : CoreArithmeticNs226 := fun O =>
  ∃ π : ℂ, O.valuation (M : ℂ) = 1 ∧ O.valuation π < 1 ∧ (∀ c, u c ∈ O) ∧
    (∀ T ∈ 𝒯, O.valuation (∏ c ∈ T, u c) ≤ O.valuation π) ∧ ∀ ψ ∈ Ψ, O.valuation (f ψ) = O.valuation π ^ a ψ
section
variable (loc : MixedShimura.R.TensorLiouvilleNs18) (wt : OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3752) (z : IsArtinGaloisMemPred14 C ζ) (G : MatrixLinearNs556 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (MatrixLinearNs996 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 G.x) (artin_galois_le_lem_2234 : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ p₀))
  (E : MatrixLinearNs1768 (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc wt z MatrixLinearNs996 e0 hΨ artin_galois_le_lem_2234 x0 n₀ hj E
theorem log_height_finrank_exists_lem_10 (t : Fin G.n → G.K) : ∃ c : ℕ, ∀ a, CoreArithmeticNs786 Ψ N e a t → ∀ y (k₀ k : AlgClosureLoc10) [NumberField k₀] [NumberField k] (η : ℝ) (s : CoreArithmeticNs226)
    (pt : mvpolyPolyDef_588 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → k₀ ≤ k → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : AlgClosureLoc10) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1))) → finrank ℚ k * A ≤ d * finrank ℚ k₀ → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * g) + d + (C.r 3 + 1) * A + A' + c ≤ B → (∃ O, s O) →
    (∀ p, s p → IsValProdExistsPred (C.𝒯 3) (linear_recurrence_le_lem (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → CoreArithmeticNs96 k₀ (ConvexMeasureGenNs C ζ m₀ m c B η k₀ y) 1 (d * (g * (η + 1)) / A' + 0) s := by
  by_cases ht : AlgebraicIndependent ℚ t
  swap
  · exact ⟨0, fun a h => absurd h.1 ht⟩
  obtain ⟨c, hL⟩ := loc D C ζ z m₀ G.n N e G.M G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 MatrixLinearNs996 e0 G.pos n₀
    (ht.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) fun o => ⟨artin_galois_le_lem_2234 o, by rw [map_mul, map_natCast, hj]⟩
  refine ⟨c, fun a tow y k₀ k _ _ η s pt g d A A' B hy val_fld_3528 l₀ n0 hp h0 hb hd PolynomialRingsNs498 hc ⟨p₁, h₁⟩ hQ => ?_⟩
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

theorem core_arithmetic_eq_lem_18438 (tow : ∀ a, ∃ t : Fin G.n → G.K, CoreArithmeticNs786 Ψ N e a t) : ∃ c : ℕ, ∀ y (k : AlgClosureLoc10) [NumberField k] η (P : ℕ) (s : CoreArithmeticNs226) (pt : mvpolyPolyDef_588 G.x →+* ℂ),
    C.ArtinGaloisNs846 k y → 0 ≤ η → (∀ c, CoreArithmeticNs2000 η (linear_recurrence_le_lem (C.θ 3) c₀ y c)) → 2 ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ O, s O → (∀ c, linear_recurrence_le_lem (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) < 1) →
    CoreArithmeticNs96 k (ConvexMeasureGenNs C ζ m₀ m c (P ^ c) η k y) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  choose cl polynomial_rings_eq_lem_148 using log_height_finrank_exists_lem_10 (m₀ := m₀) loc wt z G MatrixLinearNs996 e0 hΨ artin_galois_le_lem_2234 x0 n₀ hj E
  obtain ⟨a, a0, ho, -, polynomialRingsDef_528⟩ := zeta z.1
  obtain ⟨F, hF⟩ : ∃ F : Finset G.K, ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, fun b => by rw [Finset.mem_union]; simp⟩
  have tot_deg_exists_of_mvpoly_poly_lem_8 : ∀ i, G.x i ∈ mvpolyPolyDef_588 G.ξ := fun i => by
    obtain ⟨f, h⟩ := G.matrix_linear_eq_of_mvpoly_poly_lem_274 i
    have := mul_mem (mvpoly_poly_mem_lem_24 G.ξ (G.M : ℚ)⁻¹) (h ▸ artin_galois_mem_of_mvpoly_poly_lem_90 (mvpolyPolyDef_588 G.ξ) (artin_galois_mem_lem_198 _) f : (G.M : G.K) * G.x i ∈ mvpolyPolyDef_588 G.ξ)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this
  have IsCoeffExistsPred14 : ∀ b : F, b.1 ∈ mvpolyPolyDef_588 G.x ∧ b.1 ∈ mvpolyPolyDef_588 G.ξ := fun b => ((hF _).1 b.2).elim (fun h => ⟨artin_galois_mem_lem_1018 (hΨ _ h), polynomial_rings_le_lem_1832 tot_deg_exists_of_mvpoly_poly_lem_8 (hΨ _ h)⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.artin_galois_le_lem_2152 o, artin_galois_mem_lem_198 _ o⟩
  obtain ⟨M, M0, hM⟩ := polynomial_rings_lt_lem_270 (ι := F) Finset.univ (polynomial_rings_mem_of_mvpoly_poly_lem_112 G.ξ) fun b => polynomial_rings_lt_lem_218 (IsCoeffExistsPred14 b).2
  obtain ⟨q, Y, hq, IsMvpolyPolyCoeffNeZeroPred⟩ := poly_supp_coeff_exists_lem fun b : F => hM b (Finset.mem_univ b)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, ∀ t, (∀ i, t i ∈ Ψ) → cl t ≤ c₁ :=
    ⟨(Fintype.piFinset fun _ => Ψ).sup cl, fun t h => Finset.le_sup (Fintype.mem_piFinset.2 h)⟩
  obtain ⟨g₁, hg₁⟩ := log_height_finrank_eq_zero_of_mvpoly_poly_lem hq.1
  obtain ⟨g, hg⟩ : ∃ g, g = g₁ * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = a * Y ^ Fintype.card F := ⟨_, rfl⟩
  have pd := MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const d
  have logSuppCoeffDef : ∀ {n d}, MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260 n → MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260 d → MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260 fun P => cont_mem_lem_4 (n P) (d P) P := fun n d =>
    (((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const 2).mul .polynomial_rings_eq_lem_6).mul (n.mul d)).add (.const 1)
  have polynomial_rings_eq_lem_1446 := logSuppCoeffDef (.const Ψ.card) (pd.mul (.const g))
  have pr := MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const (C.r 3 + 1)
  obtain ⟨c, hc⟩ := (((((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const m).mul ((pr.mul (polynomial_rings_eq_lem_1446.add (.const 1))).mul (.const g))).add (pd.mul polynomial_rings_eq_lem_1446)).add
    (pr.mul polynomial_rings_eq_lem_1446)).add (logSuppCoeffDef (polynomial_rings_eq_lem_1446.pow Ψ.card) ((pd.mul polynomial_rings_eq_lem_1446).mul (.const g)))).add ((polynomial_rings_eq_lem_1446.pow Ψ.card).add (.const (c₁ + (M * G.M + 1))))
  refine ⟨c + c₁, fun y k _ η P s pt core_arithmetic_prop_lem_2620 val_fld_3528 hs BinaryPolynomial n0 hp h0 hQ => ?_⟩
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
  · obtain ⟨t, absDef_436⟩ := tow (ex a)
    have := hc₁ t absDef_436.2.1
    exact (polynomial_rings_eq_lem_148 t _ absDef_436 y k k₁ η _ pt g _ A A' B core_arithmetic_prop_lem_2620.1 val_fld_3528 (l₀.trans l₁) n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb ((Nat.mul_le_mul_right A r₁).trans_eq (mul_right_comm _ _ _)) A1 (by omega) ne fun _ => id).mono (fun _ h => h.mono val_fld_3528 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

theorem _root_.MixedShimura.R.matrix_linear_le_lem_1930 (core_arithmetic_eq_lem_22208 : IsPolynomialRingsExistsPred142) (eqn : IsMvpolyPolyExistsPred210) (mono : IsArtinGaloisExistsPred304) : MixedShimura.R.IsMatrixLinearEqPred1704 := by
  intro wt hh loc D C ζ z m₀
  choose Ψ N e h MatrixLinearNs996 e0 hΨ artin_galois_le_lem_2234 tow h0 nz using matrix_linear_eq_lem_14106 mono (κ := Option (Fin (C.r 3)))
  choose ℒ fin gen polynomial_rings_iff_lem_290 using fun c₀ => matrix_linear_eq_zero_lem_982 core_arithmetic_eq_lem_22208 z.1 none
    {s | ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ s = fun o : Option _ => o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ x)} (by rintro _ ⟨_, _, _, rfl⟩; rfl) h h0
  have off : ∀ c₀, ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → MatrixLinearNs2764 C (linear_recurrence_le_lem (C.θ 3) c₀ x) := fun c₀ x a b =>
    ((C.base 3 three_pos dvd_rfl).1.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 x a).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 t.2 c d) b⟩
  let ι := {i : Fin (C.r 3) × MatrixLinearNs556 (Option (Fin (C.r 3))) | i.2 ∈ ℒ i.1 ∧ MatrixLinearNs2764 C fun c => i.2.j (i.2.ξ (some c))}
  have : Finite ι := ((Set.finite_univ.prod (Set.finite_iUnion fin)).subset fun i a => ⟨trivial, Set.mem_iUnion.2 ⟨_, a.1⟩⟩).to_subtype
  choose p₀ x0 n₀ hj using fun i : ι => show ∃ p ∈ D.X, C.θ 3 p i.1.1 ≠ 0 ∧ ∀ o, i.1.2.j (i.1.2.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) i.1.1 p) by
    obtain ⟨⟨c₀, G⟩, a, b⟩ := i
    obtain ⟨𝓔, q⟩ := eqn D C ζ z c₀
    obtain ⟨g1, g2⟩ := gen c₀ G a
    obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := (q _ b).1 fun f c => by
      have := congrArg G.j.toIntAlgHom (g2 f (by rintro _ ⟨x, d, d', rfl⟩; exact (q _ (off _ x d d')).2 ⟨x, d, d', rfl⟩ f c))
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      rw [← this]
      exact congrArg (aeval · f) (funext fun o => by cases o; exacts [g1.symm, rfl])
    exact ⟨p, p1, p2, Option.forall.2 ⟨g1, fun c => (congrFun core_arithmetic_ne_zero_lem_70 c).symm⟩⟩
  obtain ⟨m, hm⟩ := Finite.bddAbove_range fun i : ι => Fintype.card (MatrixLinearNs1768 (C.r 3) (↥(insert 0 (Ψ i.1.2)) ⊕ Fin i.1.2.n))
  choose cc hcc using fun i : ι => core_arithmetic_eq_lem_18438 (m := m) (m₀ := m₀) loc wt z i.1.2 (MatrixLinearNs996 _) (e0 _) (hΨ _) (artin_galois_le_lem_2234 _) (x0 i) (n₀ i) (hj i)
    (Function.Embedding.nonempty_of_card_le ((hm ⟨i, rfl⟩).trans_eq (Fintype.card_fin m).symm)).some (tow _)
  obtain ⟨c, hc⟩ := Finite.bddAbove_range cc
  obtain ⟨d, hd⟩ := (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const (C.r 3 + 1)).mul (((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const (C.r 3 + 1)).mul .polynomial_rings_eq_lem_6).pow c)
  refine ⟨m, d + c, fun y y' k _ ξ P polynomialRingsDef_452 _ BinaryPolynomial => ?_⟩
  have core_arithmetic_prop_lem_2620 := polynomialRingsDef_452.1
  have hs := fun c₀ c => abelian_heights_prop_lem_576 hh polynomialRingsDef_452 c₀ c (.refl ℂ)
  replace hd := (hd P BinaryPolynomial).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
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
  · obtain ⟨G, a1, a2, pt, a3⟩ := polynomial_rings_iff_lem_290 c₀ _ ⟨y, core_arithmetic_prop_lem_2620.1, n0, rfl⟩
    have o : MatrixLinearNs2764 C fun c => G.j (G.ξ (some c)) := (off c₀ y core_arithmetic_prop_lem_2620.1 n0).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      (map_ne_zero G.j).2 fun q => Finset.prod_ne_zero_iff.1 t.2 c d ((a3 (some c)).symm.trans (by rw [q, artin_galois_eq_zero_lem_6]))⟩
    have l := hc ⟨⟨(c₀, G), a1, o⟩, rfl⟩
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc ⟨(c₀, G), a1, o⟩ y k η _ _ pt core_arithmetic_prop_lem_2620 val_fld_3528 (hs c₀) (BinaryPolynomial.trans PP) n0 a3
      (nz G pt (by rwa [funext a3])) fun p b => b.2).mono (fun _ h => h.mono val_fld_3528 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg val_fld_3528 P0.le]

end PureShimura.H.U.ArtinGaloisNs1126
