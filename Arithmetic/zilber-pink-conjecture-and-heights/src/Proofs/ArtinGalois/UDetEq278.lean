import Proofs.PolynomialRings.UPolynomialRingsLe
import Proofs.PolynomialRings.PolynomialRingsNs856PolynomialRingsInj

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

theorem det_eq_lem_278 {n d A P : ℕ} {η : ℝ} (val_fld_3528 : 0 ≤ η) (BinaryPolynomial : 2 ≤ P) (h : A = 2 * P * (n * d) + 1) :
    n * ((d : ℝ) * (η + 1) / A) ≤ (η / P + 1) / 2 := by
  have PolynomialRingsNs244 : (2 : ℝ) ≤ P := by exact_mod_cast BinaryPolynomial
  have e : η / P * P = η := div_mul_cancel₀ _ (by linarith)
  have a := div_nonneg val_fld_3528 P.cast_nonneg
  have b := mul_nonneg (n.cast_nonneg (α := ℝ)) d.cast_nonneg
  rw [← mul_div_assoc, div_le_iff₀ (by rw [h]; positivity), h]
  push_cast
  generalize η / P = q at e a
  subst e
  nlinarith [mul_nonneg b (show (0 : ℝ) ≤ P - 1 by linarith)]
def cont_mem_lem_4 (n d P : ℕ) : ℕ := 2 * P * (n * d) + 1
section
variable (loc : TensorLiouvilleNs18) (hB : MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankExistsPred134) (hH : MatrixLinearNs2372.ComplexAnalyticNs108.FinrankCardStruct) (z : IsArtinGaloisMemPred14 C ζ) (matrix_linear_le_lem_378 : IsPolynomialRingsLtPred34 C) (G : MatrixLinearNs556 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (MatrixLinearNs996 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 G.x) (artin_galois_le_lem_2234 : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ p₀))
  (E : MatrixLinearNs1768 (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc hB hH z matrix_linear_le_lem_378 MatrixLinearNs996 e0 hΨ artin_galois_le_lem_2234 x0 n₀ hj E
theorem core_arithmetic_eq_lem_18438 (tow : ∀ a, ∃ t : Fin G.n → G.K, CoreArithmeticNs786 Ψ N e a t) : ∃ c : ℕ, ∀ y (k : AlgClosureLoc10) η U N₀ v (P : ℕ) (s : Finset ℕ) (pt : mvpolyPolyDef_588 G.x →+* ℂ),
    C.ArtinGaloisNs846 k y → C.PolynomialRingsNs56 k y η → IsComplexAnalyticMemPred8 D U y → D.MatrixLinearNs80 U N₀ v → 2 ≤ P → Module.finrank ℚ k ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ p ∈ s, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (∀ c, linear_recurrence_le_lem (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) < 1) →
    CoreArithmeticNs96 (ConvexMeasureGenNs C ζ m₀ m c (P ^ c) η y v) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  choose cl polynomial_rings_eq_lem_148 using log_height_finrank_exists_lem_10 (m₀ := m₀) loc hB hH z matrix_linear_le_lem_378 G MatrixLinearNs996 e0 hΨ artin_galois_le_lem_2234 x0 n₀ hj E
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
  obtain ⟨g, hg⟩ : ∃ g, g = (Y + 1) * (a + 1) + M := ⟨_, rfl⟩
  have pd := (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.polynomial_rings_eq_lem_6.mul (.const a)).mul (.const (Y ^ Fintype.card F))
  have logSuppCoeffDef : ∀ {n d}, MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260 n → MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260 d → MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260 fun P => cont_mem_lem_4 (n P) (d P) P := fun n d =>
    (((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const 2).mul .polynomial_rings_eq_lem_6).mul (n.mul d)).add (.const 1)
  have polynomial_rings_eq_lem_1446 := logSuppCoeffDef (.const Ψ.card) (pd.mul (.const g))
  have pr := MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const (C.r 3 + 1)
  obtain ⟨c, hc⟩ := (((((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const m).mul ((pr.mul (polynomial_rings_eq_lem_1446.add (.const 1))).mul ((pd.mul polynomial_rings_eq_lem_1446).mul (.const g)))).add (pd.mul polynomial_rings_eq_lem_1446)).add
    (pr.mul polynomial_rings_eq_lem_1446)).add (logSuppCoeffDef (polynomial_rings_eq_lem_1446.pow Ψ.card) ((pd.mul polynomial_rings_eq_lem_1446).mul (.const g)))).add ((polynomial_rings_eq_lem_1446.pow Ψ.card).add (.const (c₁ + (M * G.M + 1))))
  refine ⟨c + c₁, fun y k η U N₀ v P s pt core_arithmetic_prop_lem_2620 hs matrix_det_le_of_cont_lem hpr BinaryPolynomial hk n0 hp h0 hQ => ?_⟩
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
  · obtain ⟨t, absDef_436⟩ := tow (ex a)
    have := hc₁ t absDef_436.2.1
    exact (polynomial_rings_eq_lem_148 t _ absDef_436 y k₁ η U N₀ v s pt g _ A A' B core_arithmetic_prop_lem_2620.1 val_fld_3528 matrix_det_le_of_cont_lem hpr n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb (Nat.mul_le_mul_right A r₁) A1 (by omega) ne h).mono (fun _ h => h.mono val_fld_3528 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

end PureShimura.H.U
