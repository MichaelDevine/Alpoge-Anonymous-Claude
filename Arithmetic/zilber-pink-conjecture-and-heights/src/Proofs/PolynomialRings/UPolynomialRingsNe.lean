import Proofs.PolynomialRings.PolynomialRingsNs768PolynomialRingsExists
import Proofs.ArtinGalois.UDetEq278

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 ArtinGaloisNs1728 mvpoly_poly_coeff_ne_zero_lem)
open scoped IntermediateField
open NumberField PureShimura.H.PolynomialRingsNs2178 Classical
open PureShimuraBounds.PolynomialRingsNs768 (CoreArithmeticNs3798 CoreArithmeticNs226 PolynomialRingsNs1590 abelian_heights_eq_lem_14 coreArithmeticDef_306 polynomial_rings_eq_lem_2122 polynomial_rings_le_lem_1154 polynomial_rings_exists_of_card_lem_4 matrix_linear_le_lem_576 core_arithmetic_le_lem_2860)
open CoreArithmeticNs1418 (core_arithmetic_le_lem_4468 abs_le_lem_1444 matrix_linear_le_lem_1746 core_arithmetic_le_lem_5820)
attribute [local irreducible] CoreArithmeticNs1418.E
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} {m m₀ : ℕ}

section
variable (loc : PureShimuraBounds.PolynomialRingsNs768.IsCompactNormExistsPred) (hB : MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankExistsPred134) (hH : MatrixLinearNs2372.ComplexAnalyticNs108.FinrankCardStruct) (z : IsArtinGaloisMemPred14 C ζ) (matrix_linear_le_lem_378 : IsPolynomialRingsLtPred34 C) (G : MatrixLinearNs556 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (MatrixLinearNs996 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 G.x) (artin_galois_le_lem_2234 : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ p₀))
  (E : MatrixLinearNs1768 (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m) {X : ℕ} (hX : CoreArithmeticNs1418.ContainsSpecialLinear X)
  (sz : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card < X) (fr : PolynomialRingsNs1590 C ζ m₀ X)
include loc hB hH z matrix_linear_le_lem_378 MatrixLinearNs996 e0 hΨ artin_galois_le_lem_2234 x0 n₀ hj E hX sz fr
theorem polynomial_rings_ne_zero_lem_138 {c : ℕ} (mvpoly_poly_eq_lem_1066 : c = CoreArithmeticNs1418.E 9 X) (t : Fin G.n → G.K) (matrix_linear_le_lem_2338 : ∀ ψ ∈ Ψ, CoreArithmeticNs3798 t (N * ψ) X) : ∀ a, CoreArithmeticNs786 Ψ N e a t → ∀ y (k : AlgClosureLoc10) [NumberField k] (η : ℝ) U N₀ v (s : Finset ℕ)
    (pt : mvpolyPolyDef_588 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → IsComplexAnalyticMemPred8 D U y → D.MatrixLinearNs80 U N₀ v → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : AlgClosureLoc10) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1))) → Module.finrank ℚ k * A ≤ d → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * (d * g)) + d + (C.r 3 + 1) * A + A' + c ≤ B → s.Nonempty →
    (∀ p ∈ s, IsValProdExistsPred (C.𝒯 3) (linear_recurrence_le_lem (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → CoreArithmeticNs96 (ConvexMeasureGenNs C ζ m₀ m c B η y v) 1 ((d * g : ℕ) * (η + 1) / A' + 0) s := by
  intro a tow y k _ η U N₀ v s pt g d A A' B hy val_fld_3528 matrix_det_le_of_cont_lem hpr n0 hp h0 hb hd PolynomialRingsNs498 hc ⟨p₁, h₁⟩ hQ
  have hL := loc D C ζ z m₀ G.n N e G.M X G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 matrix_linear_le_lem_378 MatrixLinearNs996 e0 G.pos n₀
    (tow.1.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) (fun o => ⟨artin_galois_le_lem_2234 o, by rw [map_mul, map_natCast, hj]⟩)
    hX sz fr matrix_linear_le_lem_2338
  rw [← mvpoly_poly_eq_lem_1066] at hL
  clear mvpoly_poly_eq_lem_1066 sz
  rw [add_mul _ 1 A, one_mul] at hc
  choose! pp O π vp h_eq_hyp_8952 h_step_hyp_35446 mem schemes_curves_prop_lem_1272 ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y) := fun o => by
    rw [artin_galois_mem_lem_24 pt (natCast_mem _ _) (G.artin_galois_le_lem_2152 o), sum_mem_lem, hp]
  obtain ⟨T, hT, MatrixLinearNs2180⟩ := (C.base 3 three_pos dvd_rfl).1.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y hy
  replace MatrixLinearNs2180 : ∀ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 MatrixLinearNs2180 c h) n0
  have h_mem_hyp_2240 : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (artin_galois_le_lem_2234 _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (MatrixLinearNs2180 c h) ((vb (some c)).symm.trans (by rw [q, artin_galois_eq_zero_lem_6]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, CoreArithmeticNs2740⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p ∈ s, (O p).valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ S := by
    have k : ∀ p ∈ s, (O p).valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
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
  have matrixDetDef_36 : ∀ p ∈ s, (O p).valuation (π p) = (O p).valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have h_step_hyp_50782 : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have artinGaloisDef_540 : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c := fun T => by simp [h_step_hyp_50782]
  obtain ⟨H, coreArithmeticDef_776⟩ : ∃ H : ℝ, H = (d * g : ℕ) * (η + 1) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [coreArithmeticDef_776]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → Height.logHeight₁ (f b) ≤ H := fun b h =>
    ((hb b h).2 k' le _ (hf b h)).trans (by rw [coreArithmeticDef_776, Nat.cast_mul, mul_assoc]; gcongr)
  have hz : Height.logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), Height.logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (Height.zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have h_norm_lt_hyp_2 : ∀ {i j : ℕ}, i ≤ j → Height.logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [Height.logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := log_height_prod_le_lem_4 (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine CoreArithmeticNs96.core_arithmetic_eq_lem_128 (ArtinGaloisNs1226 k' w A') (by positivity) le_rfl (fun s h => polynomial_rings_le_lem_736 hB PolynomialRingsNs498 (coreArithmeticDef_776 ▸ hz) polynomial_rings_lt_lem_158 s fun p b => (h p b).2) fun s' _ h => .mvpoly_poly_eq_lem ?_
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
  refine ⟨coreArithmeticDef_924 E c₀ false, fun _ => y, k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz], by omega,
    (log_height_le_lem_18 hH (core_arithmetic_eq_lem_7230 (Height.logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [Height.logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (log_height_le_lem_154 _ _).trans (by linarith [h_norm_lt_hyp_2 S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [Height.logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(log_height_le_lem_154 _ _).trans (by linarith [hP T]), by rw [Height.logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (log_height_le_lem_154 _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), h_norm_lt_hyp_2 (h0 _ (tow.2.1 i)).2.le])⟩))).trans ?_, fun P MatrixLinearNs1156 => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [log_eventually_fld, yz, h_step_hyp_49678, if_pos h, mul_div_cancel₀ _ polynomial_rings_lt_lem_158]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' U N₀ P v s' _ tow rfl nofun hat (by omega) (by rwa [yz])
      matrix_det_le_of_cont_lem hpr (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [artinGaloisDef_1116 _ (i₁ (tow.2.1 i)), yz, h_step_hyp_13348, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ polynomial_rings_lt_lem_158)]) fun p b => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * (d * g)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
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
  obtain ⟨b, nb⟩ := h p b
  have wp := (val_iff_lem_312 (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p b)
  have abelianHeightsDef_260 := (matrixDetDef_36 p b).ge.trans_lt (h_step_hyp_35446 p b)
  have val_le_lem_110 : ∀ ψ ∈ Ψ, (O p).valuation (f ψ) = (O p).valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, matrixDetDef_36 p b]
  obtain ⟨ϖ, -, h_step_hyp_40416, IsMatrixLinearLePred76, IsPolynomialRingsIffPred48⟩ := deriv_norm_eventually_lem _ (Nat.cast_ne_zero.2 (pp p b).ne_zero) wp
  obtain ⟨i, hi⟩ := IsPolynomialRingsIffPred48 w (((O p).valuation_le_one_iff _).1 abelianHeightsDef_260.le) polynomial_rings_lt_lem_158
  refine ⟨pp p b, wp, core_arithmetic_eq_lem_7230 (fun x => (x : ℂ) ∈ O p) (zero_mem _) (((O p).valuation_le_one_iff _).1 abelianHeightsDef_260.le)
    (h_step_hyp_50782 none ▸ MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_mem_lem_808 _ z.1) (fun _ => ?_) (fun _ c => h_step_hyp_50782 (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [artinGaloisDef_1116 _ (i₁ q), yz, ← map_pow, MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_20, map_pow, map_pow]; exact val_le_lem_110 ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((val_iff_lem_312 _ _ _).2 abelianHeightsDef_260).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb ⟨polynomial_rings_lt_lem_158, pp p b, _, ϖ, wp, h_step_hyp_40416,
      hi.trans_le (pow_le_pow_right_of_le_one' h_step_hyp_40416.le (by omega))⟩, h_step_hyp_40416, IsMatrixLinearLePred76, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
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
    (tow : ∀ a, ∃ t : Fin G.n → G.K, CoreArithmeticNs786 Ψ N e a t ∧ ∀ ψ ∈ Ψ, CoreArithmeticNs3798 t (N * ψ) X) : ∃ c ≤ CoreArithmeticNs1418.E 12 X, ∀ y (k : AlgClosureLoc10) η U N₀ v (P : ℕ) (s : Finset ℕ) (pt : mvpolyPolyDef_588 G.x →+* ℂ),
    C.ArtinGaloisNs846 k y → C.PolynomialRingsNs56 k y η → IsComplexAnalyticMemPred8 D U y → D.MatrixLinearNs80 U N₀ v → 2 ≤ P → Module.finrank ℚ k ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ p ∈ s, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (∀ c, linear_recurrence_le_lem (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) < 1) →
    CoreArithmeticNs96 (ConvexMeasureGenNs C ζ m₀ m c (P ^ c) η y v) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  obtain ⟨c₁, e₁⟩ : ∃ c₁, c₁ = CoreArithmeticNs1418.E 9 X := ⟨_, rfl⟩
  have polynomial_rings_eq_lem_148 := polynomial_rings_ne_zero_lem_138 loc hB hH z matrix_linear_le_lem_378 G MatrixLinearNs996 e0 hΨ artin_galois_le_lem_2234 x0 n₀ hj E hX sz fr e₁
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
  obtain ⟨g, hg⟩ : ∃ g, g = (Y + 1) * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨c, mvpoly_poly_coeff_le_lem_128, hc⟩ : ∃ c, c + c₁ ≤ CoreArithmeticNs1418.E 12 X ∧ ∀ P, 2 ≤ P → (fun d => (fun A => m * ((C.r 3 + 1) * (A + 1) * (d * A * g)) + d * A +
      (C.r 3 + 1) * A + cont_mem_lem_4 (A ^ Ψ.card) (d * A * g) P + (A ^ Ψ.card + (c₁ + (M * G.M + 1)))) (cont_mem_lem_4 Ψ.card (d * g) P))
        (P * a * Y ^ Fintype.card F) ≤ P ^ c := by
    have PolynomialRingsNs1846 : X ≤ c₁ := e₁ ▸ core_arithmetic_le_lem_4468 9 X
    have h₁ := hX.mono PolynomialRingsNs1846
    replace a1 : a ≤ c₁ := a1.trans (e₁ ▸ core_arithmetic_le_lem_5820 (by omega) X)
    have abelianHeightsDef_260 : Y ^ Fintype.card F ≤ CoreArithmeticNs1418.E 1 c₁ := abelian_heights_eq_lem_14 h₁
    have complexAnalyticDef_38 : g ≤ CoreArithmeticNs1418.E 1 c₁ := by rw [hg]; exact abelian_heights_eq_lem_14 h₁
    have complexAnalyticDef_128 : c₁ + (M * G.M + 1) ≤ CoreArithmeticNs1418.E 1 c₁ := abelian_heights_eq_lem_14 h₁
    have hW := h₁.E 1
    have complexAnalyticDef_66 := (core_arithmetic_le_lem_4468 1 c₁).trans (core_arithmetic_le_lem_4468 1 _)
    have h_le_hyp_11112 : CoreArithmeticNs1418.E 1 (CoreArithmeticNs1418.E 1 c₁) + c₁ ≤ CoreArithmeticNs1418.E 12 X := le_trans (abelian_heights_eq_lem_14 (hW.E 1)) (by rw [e₁, abs_le_lem_1444, abs_le_lem_1444, abs_le_lem_1444])
    generalize CoreArithmeticNs1418.E 1 c₁ = W at abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 h_le_hyp_11112 hW
    have core_arithmetic_exists_lem_772 := coreArithmeticDef_306 hW
    have pd := ((CoreArithmeticNs226.polynomial_rings_eq_lem_6 (X := W)).mul (.const a)).mul (.const (Y ^ Fintype.card F))
    have logSuppCoeffDef := fun {j j' n d} (n' : CoreArithmeticNs226 j W n) (d' : CoreArithmeticNs226 j' W d) => show CoreArithmeticNs226 _ W (fun P => cont_mem_lem_4 (n P) (d P) P) from
      (((CoreArithmeticNs226.const 2).mul .polynomial_rings_eq_lem_6).mul (n'.mul d')).add (.const 1)
    have polynomial_rings_eq_lem_1446 := logSuppCoeffDef (.const Ψ.card) (pd.mul (.const g))
    have pr := CoreArithmeticNs226.const (X := W) (C.r 3 + 1)
    exact ⟨_, h_le_hyp_11112, ((((((CoreArithmeticNs226.const m).mul ((pr.mul (polynomial_rings_eq_lem_1446.add (.const 1))).mul ((pd.mul polynomial_rings_eq_lem_1446).mul (.const g)))).add (pd.mul polynomial_rings_eq_lem_1446)).add
      (pr.mul polynomial_rings_eq_lem_1446)).add (logSuppCoeffDef (polynomial_rings_eq_lem_1446.pow Ψ.card) ((pd.mul polynomial_rings_eq_lem_1446).mul (.const g)))).add ((polynomial_rings_eq_lem_1446.pow Ψ.card).add
        (.const (c₁ + (M * G.M + 1))))).ex hW⟩
  refine ⟨c + c₁, mvpoly_poly_coeff_le_lem_128, fun y k η U N₀ v P s pt core_arithmetic_prop_lem_2620 hs matrix_det_le_of_cont_lem hpr BinaryPolynomial hk n0 hp h0 hQ => ?_⟩
  clear mvpoly_poly_coeff_le_lem_128 e₁ sz
  replace hc := (hc P BinaryPolynomial).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have := core_arithmetic_prop_lem_2620.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  have val_fld_3528 := hs.1
  have abelianHeightsDef_240 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace IsMvpolyPolyCoeffNeZeroPred : ∀ b : F, q.eval₂ (mvpolyPolyDef_146 fun o : Option _ => o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := PolynomialRingsNs296.val_eq_lem_260 pt G.artin_galois_le_lem_2152 (mul_mem (natCast_mem _ M) (IsCoeffExistsPred14 b).1) (IsMvpolyPolyCoeffNeZeroPred b)
    rwa [funext hp, artin_galois_mem_lem_24 pt (natCast_mem _ M) (IsCoeffExistsPred14 b).1, sum_mem_lem] at this
  obtain ⟨k₀, _, l₀, abs_mem_lem_412, r₀⟩ := polynomialRingsDef_528 k
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := finrank_card_exists_of_mvpoly_poly_lem k₀ hq.1 (Option.forall.2 ⟨abs_mem_lem_412, fun c => l₀ (core_arithmetic_prop_lem_2620.2.2.2 c c₀)⟩) IsMvpolyPolyCoeffNeZeroPred
  replace r₁ := r₁.trans (Nat.mul_le_mul (r₀.trans (Nat.mul_le_mul_right a hk)) (Nat.pow_le_pow_left hq.2.1 _))
  generalize P * a * Y ^ Fintype.card F = d at hc r₁
  obtain ⟨t, idealDef_134, t0, t1, t2⟩ := mvpoly_poly_coeff_le_lem_2 hs n0
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : AlgClosureLoc10) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ abelianHeightsDef_240] at i
    have l := le_add_of_nonneg_right (a := η) a.cast_nonneg
    obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 hq (val_fld_3528.trans l) t0 (IsMvpolyPolyCoeffNeZeroPred ⟨b, (hF b).2 h⟩) (t1.mono l) (Option.forall.2 ⟨t1.mul ho, fun c => (t2 c).mono l⟩)
    have wittMvpolyPolyDef_84 : WittSubspaceNs114 M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    have u4 : ((Y + 1 : ℕ) : ℝ) * (η + a + 1) + M ≤ g * (η + 1) := by
      rw [hg]; push_cast
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ Y + 1 by positivity) a.cast_nonneg) val_fld_3528, mul_nonneg M.cast_nonneg val_fld_3528]
    exact ⟨i, fun k' _ le x e => artin_galois_eq_lem_5498 x (mul_mem (pow_mem (le (l₁ (l₀ idealDef_134))) Y) (natCast_mem k' M)) (mul_ne_zero (pow_ne_zero Y t0) abelianHeightsDef_240)
      ((u1.mul wittMvpolyPolyDef_84).mono u4) (by rw [e, mul_assoc]; exact core_arithmetic_eq_lem_20322.mono ((le_add_of_nonneg_right M.cast_nonneg).trans u4))⟩
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have linear_recurrence_eq_lem_96 : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have mvpoly_poly_eq_lem_1986 := det_eq_lem_278 (n := Ψ.card) (d := d * g) val_fld_3528 BinaryPolynomial (A := cont_mem_lem_4 _ _ P) rfl
  have PolynomialRingsNs498 : 0 < cont_mem_lem_4 Ψ.card (d * g) P := Nat.succ_pos _
  generalize cont_mem_lem_4 Ψ.card (d * g) P = A at hc mvpoly_poly_eq_lem_1986 PolynomialRingsNs498
  have polynomial_rings_eq_lem_4406 := det_eq_lem_278 (n := A ^ Ψ.card) (d := d * A * g) val_fld_3528 BinaryPolynomial (A := cont_mem_lem_4 _ _ P) rfl
  have A1 : 0 < cont_mem_lem_4 (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize cont_mem_lem_4 (A ^ Ψ.card) (d * A * g) P = A' at hc polynomial_rings_eq_lem_4406 A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (CoreArithmeticNs96.core_arithmetic_eq_lem_128 (· ∣ M * G.M) (M * G.M).cast_nonneg (by positivity)
    (fun s h => log_sum_le_of_prime_lem_14 (Nat.mul_pos M0 G.pos) s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s₁ _ h₁ =>
    CoreArithmeticNs96.core_arithmetic_eq_lem_128 (fun p => ∃ ψ, ArtinGaloisNs1226 k₁ (f ψ) A p) (b := (η / P + 1) / 2) (b' := (η / P + 1) / 2) (n := B) (by positivity) (by positivity)
      (fun s h => (SchemesCurvesNs32 (fun ψ => ArtinGaloisNs1226 k₁ (f ψ) A) (fun _ => (d * g : ℕ) * (η + 1) / A) s (fun p b => (h p b).2) fun ψ => polynomial_rings_le_lem_736 hB PolynomialRingsNs498
        (((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)).trans (by rw [Nat.cast_mul, mul_assoc]; gcongr))
        (linear_recurrence_eq_lem_96 ψ)).trans (by simpa using mvpoly_poly_eq_lem_1986)) fun s₂ _ h₂ => (CoreArithmeticNs96.card_prop_lem_14 (ι := Ψ → Fin A) (n := 1) (b := (d * A * g : ℕ) * (η + 1) / A' + 0)
      (fun a => IsValProdExistsPred (C.𝒯 3) (linear_recurrence_le_lem (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun p b => ?_) fun a s ne h => ?_).mono
      (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa using polynomial_rings_eq_lem_4406)).mono (fun _ => id) le_rfl ?_
  · obtain ⟨b, nb⟩ := h₂ p b
    obtain ⟨b, nd⟩ := h₁ p b
    obtain ⟨pp, O, vp, mem, schemes_curves_prop_lem_1272⟩ := hQ p b
    have wp := (val_iff_lem_312 (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, h_step_hyp_35446, IsMatrixLinearLePred76, IsPolynomialRingsIffPred48⟩ := deriv_norm_eventually_lem _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => IsPolynomialRingsIffPred48 (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (artin_galois_iff_lem_48.1 (poly_coeff_iff_lem_4.2 ⟨q, hq.1, IsMvpolyPolyCoeffNeZeroPred ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_mem_lem_808 O z.1, mem⟩))
      rwa [map_mul, val_eq_of_prime_lem_42 O vp pp fun h => nd (h.mul_right _), one_mul, O.valuation_le_one_iff, ← hf] at this) (linear_recurrence_eq_lem_96 ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, linear_recurrence_eq_lem_96 ψ, pp, _, π, wp, h_step_hyp_35446, (hj ψ).trans_le (pow_le_pow_right_of_le_one' h_step_hyp_35446.le c)⟩⟩,
      pp, O, π, vp, val_eq_of_prime_lem_42 O vp pp fun h => nd (h.mul_left _), (val_iff_lem_312 _ O π).1 h_step_hyp_35446, mem, fun T h => (val_iff_lem_42 _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (core_arithmetic_prop_lem_2620.2.2.2 c c₀))⟩ π).1 (IsMatrixLinearLePred76 _ ((val_iff_lem_312 _ O _).2 (schemes_curves_prop_lem_1272 T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_20, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, absDef_436, matrix_linear_le_lem_2338⟩ := tow (ex a)
    exact (polynomial_rings_eq_lem_148 t matrix_linear_le_lem_2338 _ absDef_436 y k₁ η U N₀ v s pt g _ A A' B core_arithmetic_prop_lem_2620.1 val_fld_3528 matrix_det_le_of_cont_lem hpr n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb (Nat.mul_le_mul_right A r₁) A1 (by omega) ne h).mono (fun _ h => h.mono val_fld_3528 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

theorem _root_.PureShimuraBounds.PolynomialRingsNs768.matrix_linear_le_lem_1930 : PureShimuraBounds.PolynomialRingsNs768.IsMatrixLinearEqPred1704 := by
  intro matrix_linear_eq_lem_13958 _ _ abelian_heights_eq_lem_3072 mono matrixDef_896 free loc hB hH D C ζ z m₀ R submoduleDef_248 submodule_iff_lem_122 matrix_linear_le_lem_378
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
      ((CoreArithmeticNs226.const (X := c) (C.r 3 + 1)).mul (((CoreArithmeticNs226.const (C.r 3 + 1)).mul .polynomial_rings_eq_lem_6).pow c)).ex (hm.mono polynomial_rings_eq_of_matrix_lem_166)⟩
  refine ⟨m, d + c, by omega, supp_coeff_eq_lem_16, fun y k η U N₀ P v 𝒬 core_arithmetic_prop_lem_2620 hs matrix_det_le_of_cont_lem hpr BinaryPolynomial hk hQ => ?_⟩
  replace hd := (hd P BinaryPolynomial).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have val_fld_3528 := hs.1
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  refine (CoreArithmeticNs96.card_prop_lem_14 (W := ConvexMeasureGenNs C ζ m₀ m (d + c) B η y v) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ p => C.θ 3 y c₀ ≠ 0 ∧ p.Prime ∧ ∃ O : ValuationSubring ℂ,
      O.valuation (p : ℂ) < 1 ∧ (∀ c, linear_recurrence_le_lem (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun p b => ?_) fun c₀ s ⟨p, b⟩ g => ?_).mono (fun _ => id) (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨pp, O, vp, schemes_curves_prop_lem_1272, -⟩ := hQ p b
    obtain ⟨c₀, a1, a2, a3⟩ := schemes_curves_prop_lem_1272.2 nofun
    exact ⟨c₀, a2, pp, O, vp, a1, a3⟩
  · obtain ⟨G, pt, X, h_step_hyp_16072, IsArtinGaloisExistsPred550, nR, q⟩ := abelian_heights_eq_lem_3072 _ (fun o : Option _ => o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y)) (20 * R₁ + 20) R₁ h₁
      (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    obtain ⟨p₀, x0, n₀, hj⟩ := PureShimuraBounds.PolynomialRingsNs768.matrix_linear_eq_lem_8760 submoduleDef_248 (ArtinGaloisNs1956.trans h_step_hyp_16072) q Function.injective_id core_arithmetic_prop_lem_2620.1 (g p b).1 fun _ => rfl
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
    obtain ⟨c', l, hcc⟩ := polynomial_rings_exists_lem_796 (m := m) loc hB hH z matrix_linear_le_lem_378 G MatrixLinearNs996 e0 ((Finset.forall_mem_insert _ _ _).2 ⟨zero_mem _, fun ψ h => (hΨ ψ h).2.matrixLinearDef_44⟩)
      (fun o => Finset.mem_insert.2 (or_iff_not_imp_left.2 fun a => sub (Finset.mem_erase.2
        ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ o)⟩))) x0 n₀ hj (Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset, Fintype.card_coe]
          omega)).some hm s1 (fr.mono (h_le_hyp_8076.trans h_mem_hyp_3988)) matrixDef_896 (PureShimuraBounds.PolynomialRingsNs768.polynomial_rings_le_lem_1476 submoduleDef_248.2.2.1 (by omega)) le_rfl
      ((Finset.forall_mem_insert _ _ _).2 ⟨polynomial_rings_le_lem_1154 hm, fun ψ h => em ▸ ((hΨ ψ h).2.mono l1).mvpoly_poly_eq_lem_4 hY (by rw [Fintype.card_fin]; omega)
        fun i => (q.matrix_linear_eq_of_mvpoly_poly_lem_274 i).mono convexMeasureDef_642⟩) fun a => (tow a).imp fun t h => ⟨h.1, fun ψ u => (h.2 ψ u).mono (l1.trans h_mem_hyp_3988)⟩
    rw [← mvpoly_poly_eq_lem_1066] at l
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc y k η U N₀ v _ s pt core_arithmetic_prop_lem_2620 hs matrix_det_le_of_cont_lem hpr (BinaryPolynomial.trans PP) (hk.trans PP) (g p b).1 q.ev
      (fun ψ h u => (hΨ ψ h).1 (q.abelian_heights_eq_lem_3072 ψ (hΨ ψ h).2 u)) fun p b => (g p b).2).mono (fun _ h => h.mono val_fld_3528 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg val_fld_3528 P0.le]

end PureShimura.H.U
