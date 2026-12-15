import Proofs.ArtinGalois.UMatrixZmodEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 ArtinGaloisNs1728 mvpoly_poly_coeff_ne_zero_lem)
open scoped IntermediateField
open NumberField PureShimura.H.PolynomialRingsNs2178 Classical
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} {m m₀ : ℕ}

theorem polynomial_rings_le_lem_736 (hB : MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankExistsPred134) {k : AlgClosureLoc10} [NumberField k] {x : k} {A : ℕ} {H : ℝ} (PolynomialRingsNs498 : 0 < A) (h : Height.logHeight₁ x ≤ H)
    (x0 : x ≠ 0) (s : Finset ℕ) (hs : ∀ p ∈ s, ArtinGaloisNs1226 k x A p) : ∑ p ∈ s, Real.log p ≤ H / A :=
  (le_div_iff₀' (Nat.cast_pos.2 PolynomialRingsNs498)).2 ((hB k x A s x0 fun p b => (hs p b).2).trans h)
def IsValProdExistsPred {K : Type} {r : ℕ} (𝒯 : Finset (Finset (Fin r))) (u : Fin r → ℂ) (M : ℕ) (Ψ : Finset K) (f : K → ℂ) (a : K → ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (O : ValuationSubring ℂ) (π : ℂ), O.valuation (p : ℂ) < 1 ∧ O.valuation (M : ℂ) = 1 ∧ O.valuation π < 1 ∧ (∀ c, u c ∈ O) ∧
    (∀ T ∈ 𝒯, O.valuation (∏ c ∈ T, u c) ≤ O.valuation π) ∧ ∀ ψ ∈ Ψ, O.valuation (f ψ) = O.valuation π ^ a ψ
variable (loc : TensorLiouvilleNs18) (hB : MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankExistsPred134) (hH : MatrixLinearNs2372.ComplexAnalyticNs108.FinrankCardStruct) (z : IsArtinGaloisMemPred14 C ζ) (matrix_linear_le_lem_378 : IsPolynomialRingsLtPred34 C) (G : MatrixLinearNs556 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (MatrixLinearNs996 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 G.x) (artin_galois_le_lem_2234 : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ p₀))
  (E : MatrixLinearNs1768 (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc hB hH z matrix_linear_le_lem_378 MatrixLinearNs996 e0 hΨ artin_galois_le_lem_2234 x0 n₀ hj E
theorem log_height_finrank_exists_lem_10 (t : Fin G.n → G.K) : ∃ c : ℕ, ∀ a, CoreArithmeticNs786 Ψ N e a t → ∀ y (k : AlgClosureLoc10) [NumberField k] (η : ℝ) U N₀ v (s : Finset ℕ)
    (pt : mvpolyPolyDef_588 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → IsComplexAnalyticMemPred8 D U y → D.MatrixLinearNs80 U N₀ v → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : AlgClosureLoc10) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1))) → Module.finrank ℚ k * A ≤ d → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * (d * g)) + d + (C.r 3 + 1) * A + A' + c ≤ B → s.Nonempty →
    (∀ p ∈ s, IsValProdExistsPred (C.𝒯 3) (linear_recurrence_le_lem (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → CoreArithmeticNs96 (ConvexMeasureGenNs C ζ m₀ m c B η y v) 1 ((d * g : ℕ) * (η + 1) / A' + 0) s := by
  by_cases ht : AlgebraicIndependent ℚ t
  swap
  · exact ⟨0, fun a h => absurd h.1 ht⟩
  obtain ⟨c, hL⟩ := loc D C ζ z m₀ G.n N e G.M G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 matrix_linear_le_lem_378 MatrixLinearNs996 e0 G.pos n₀
    (ht.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) fun o => ⟨artin_galois_le_lem_2234 o, by rw [map_mul, map_natCast, hj]⟩
  refine ⟨c, fun a tow y k _ η U N₀ v s pt g d A A' B hy val_fld_3528 matrix_det_le_of_cont_lem hpr n0 hp h0 hb hd PolynomialRingsNs498 hc ⟨p₁, h₁⟩ hQ => ?_⟩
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

end PureShimura.H.U
