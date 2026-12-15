module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois108
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNePart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.CoreArithmetic.FieldZmodEq1158

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.CoreArithmeticNs3528
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : CoreArithmeticNs2422} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem convex_measure_eq_zero_lem_466 {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, (u i).integrable_integral_eq_of_tendsto_lem = 0) : (core_arithmetic_prop_lem_1546 s u).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).integrable_integral_eq_of_tendsto_lem = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : w.W.M.F).integrable_integral_eq_of_tendsto_lem = 0
      rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 (0 : w.W.M.F), FilteredRingGrading.integral_le_lem_12]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem card_eq_lem_112 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.finrank_card_le_lem_2]
  rw [← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem convex_measure_eq_of_zmod_lem_88 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328)
    (C : Chain2 g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : CoreArithmeticNs226 L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.MatrixLinearNs364 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (MatrixLinearNs1768 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω τ' (G.CoreArithmeticNs3984 k) sc.n (C.S r τ').convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ k, towerBound → convexMeasureDef_696 w.D (G.CoreArithmeticNs3984 k)) (IsConvexMeasureExistsPred82 : ∀ k < G.n, MatrixLinearNs1134 (Z k)) (V : Fin G.n → towerBound → 𝓞 L)
    (hV : ∀ k : Fin G.n, V k = w.artinGaloisDef_1058 1 (Z k)) :
    w.ArtinGaloisNs2986 sc (fun i : Fin G.n × (L ≃ₐ[ℚ] L) => (C.S (G.n - i.1) i.2).convex_measure_eq_lem_2594) V
      (core_arithmetic_prop_lem_1546 (Finset.range G.n ×ˢ Finset.univ) fun h_step_hyp_13470 => (MatrixLinearNs1768 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y (Z h_step_hyp_13470.1)) := by
  classical
  have hε₀ : 0 ≤ ε₀ := le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P)
    ((MatrixLinearNs1768 (G.n - 0) 0 1).names (Z 0) (IsConvexMeasureExistsPred82 0 hnpos))
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_39660 : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i => (C.S (G.n - i.1) i.2).convex_measure_eq_lem_2594
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun h_step_hyp_13470 => (if h : h_step_hyp_13470.1 < G.n then ⟨h_step_hyp_13470.1, h⟩ else ⟨0, hnpos⟩, h_step_hyp_13470.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi => Finset.mem_range.1 (Finset.mem_product.1 hi).1
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω (e i).2 (G.CoreArithmeticNs3984 i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i => MatrixLinearNs1768 (G.n - ((e i).1 : ℕ)) i.1 i.2
  have matrix_linear_exists_lem_288 : (core_arithmetic_prop_lem_1546 s fun i => (J i).Y (Z i.1)) =
      core_arithmetic_prop_lem_1546 s fun h_step_hyp_13470 => (MatrixLinearNs1768 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y (Z h_step_hyp_13470.1) := by
    refine convex_measure_eq_lem_5068 fun i hi => ?_
    obtain ⟨k, τ'⟩ := i
    show (MatrixLinearNs1768 (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (Z k) = _
    rw [he k (hmem _ hi) τ']
  have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
    rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
    rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
    rw [hij.1, hij.2]
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
    rintro ⟨k, τ'⟩ hα
    refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
    rw [he k k.2]
  have ha : ∀ α, ConvexMeasureNs1910 sc.n (a α) := fun α => C.artin_galois_prop_lem_108 _ _
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, card_eq_lem_112 w]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.card_lt_lem.ne')
  have hZ' : ∀ i ∈ s, MatrixLinearNs1134 (Z i.1) := fun i hi => IsConvexMeasureExistsPred82 i.1 (hmem i hi)
  have hV' : ∀ i ∈ s, V (e i).1 = w.artinGaloisDef_1058 1 (Z i.1) := by
    rintro ⟨k, τ'⟩ hi
    rw [he k (hmem _ hi)]
    exact hV ⟨k, hmem _ hi⟩
  have h_mvpoly_poly_ne_zero_hyp_4 := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.card_le_fld_24]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [h_mvpoly_poly_ne_zero_hyp_4, h_step_hyp_39660, core_arithmetic_exists_lem_828]
  have h4 : 50 * w.artinGaloisDef_1328 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.card_le_fld_4]
  have key := w.artin_galois_prop_of_card_lem_80 (sc := sc) (q := fun i => G.CoreArithmeticNs3984 i.1) s hcard hN1 e hinj a ha0 ha J
    hF.exp_eventually_lem_18.2.2.1.2.1 hε₀ (fun i => Z i.1) hZ' V hV' hF.val_fld_4774 h1 h2 hF.prop_fld_4 hF.log_le_fld_8 h3 h4
  rw [matrix_linear_exists_lem_288] at key
  exact key

theorem convex_measure_prop_lem_1230 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328)
    (C : Chain2 g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : CoreArithmeticNs226 L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.MatrixLinearNs364 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (MatrixLinearNs1768 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω τ' (G.CoreArithmeticNs3984 k) sc.n (C.S r τ').convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
    (γ γ₀ : convexMeasureDef_312)
    (hγ : ∀ k < G.n, convex_measure_eq_lem_1760 γ (G.X k) = w.zmodDef_188 1 (G.X k) fun o => G.prodDef_2 k * w.artinGaloisDef_1058 1 G.R o)
    (h_step_hyp_46566 : ∀ k < G.n, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 γ₀ (w.zmodDef_188 1 (G.X k) fun o => G.prodDef_2 k * w.artinGaloisDef_1058 1 G.R o)) o ≠
      G.small (w.artinGaloisDef_1058 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) :
    dist (core_arithmetic_prop_lem_1546 (Finset.range G.n ×ˢ Finset.univ) fun h_step_hyp_13470 => (MatrixLinearNs1768 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X h_step_hyp_13470.1))))
      (core_arithmetic_prop_lem_1546 (Finset.range G.n ×ˢ Finset.univ) fun h_step_hyp_13470 =>
        (MatrixLinearNs1768 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 h_step_hyp_13470.1) (G.small (G.coreArithmeticDef_1846 1) h_step_hyp_13470.1 o)) ≤
      20 * sc.e := by
  classical
  have hω : w.ArtinGaloisNs846 sc.ω := hF.exp_eventually_lem_18.2.2.1.2.1
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_le_lem_8
  have prop_fld_2202 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans w.finrank_card_le_lem_22
  have hc : w.artinGaloisDef_1328 ≤ sc.T := by
    have h_step_hyp_48100 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := hF.exp_eventually_lem_18.2.2.2
    have : w.artinGaloisDef_1328 ≤ w.artinGaloisDef_1328 ^ 10 := le_self_pow₀ prop_fld_2202 (by norm_num)
    linarith
  have h_step_hyp_21644 : G.coreArithmeticDef_1846 1 = w.artinGaloisDef_1058 1 G.R := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have poly_eq_of_mvpoly_lem_166 := convex_measure_eq_of_zmod_lem_88 w G C hF hnpos MatrixLinearNs1768 (fun k => convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X k)))
    (fun k hk => ((G.artin_galois_eq_lem_5580 hk).convex_measure_eq_lem_1760 γ).convex_measure_eq_lem_1760 γ₀) (fun α => w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X α)))) (fun α => rfl)
  have mvpoly_poly_eq_lem_1896 := convex_measure_eq_of_zmod_lem_88 w G C hF hnpos MatrixLinearNs1768 (fun k o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 k) (G.small (G.coreArithmeticDef_1846 1) k o))
    (fun k hk => G.core_arithmetic_eq_lem_3608 (Or.inr rfl) hk) (fun α => G.small (G.coreArithmeticDef_1846 1) α)
    (fun α => (G.core_arithmetic_eq_lem_14672 (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have h_step_hyp_4998 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ sc.τ * G.u := (div_le_iff₀ hu).1 hF.card_le_fld_20
  have hτ1 : sc.τ ≤ 1 := by
    have hT : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
    have h_ideal_eq_hyp_18 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT]
      have : sc.e ≤ 1 / sc.T := sc.tot_deg_le_lem_36
      have : 1 / sc.T ≤ 1 := by rw [div_le_one hT]; linarith [sc.artin_galois_le_lem_1846]
      linarith [sc.artin_galois_le_lem_1846]
    exact sc.prop_fld_2020.trans (pow_le_one₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le hT.le) h_ideal_eq_hyp_18)
  refine AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs2986.integral_le_lem w poly_eq_of_mvpoly_lem_166 mvpoly_poly_eq_lem_1896 hω hc (fun α => ?_) (fun P hP => ?_)
  · have h := h_step_hyp_46566 α α.2
    rw [← hγ α α.2, ← h_step_hyp_21644] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    nlinarith
  · have h_step_hyp_36616 : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
    have hQR : (0 : ℝ) < (G.PolynomialRingsNs134 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.PolynomialRingsNs134)
    have h_le_hyp_7570 : (G.PolynomialRingsNs134 : ℝ) ≤ (G.B₀ : ℝ) := by
      have hB := G.prop_fld_1816
      have h4 : (1 : ℝ) ≤ w.artinGaloisDef_1328 ^ 4 * G.val_fld_1494 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ prop_fld_2202) G.prop_fld_2388
      have hS : (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ) : ℝ) = (G.PolynomialRingsNs134 : ℝ) := rfl
      rw [hS] at hB
      nlinarith
    have hh := hF.artin_galois_ne_lem_14 P hP
    have h_mem_hyp_3346 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.PolynomialRingsNs134 : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.PolynomialRingsNs134 : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.PolynomialRingsNs134 : ℝ)) := by ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.PolynomialRingsNs134 : ℝ) := by positivity
      have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      nlinarith
    have h_le_hyp_15198 : (P : ℕ) ^ sc.n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ (G.PolynomialRingsNs134 : ℝ) := by
        have h' : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ / 32 * G.PolynomialRingsNs134 := (div_le_iff₀ hQR).1 hX
        nlinarith
      exact_mod_cast this.trans h_le_hyp_7570
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.CoreArithmeticNs3984 α := fun α => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    have h_step_hyp_25760 : MatrixLinearNs1134 fun o (α : Fin G.n) => G.X α o := by
      have h0 := G.deriv_norm_eventually_lem.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.fst _ _) Prod.fst_surjective)
      exact h0
    obtain ⟨E, hE⟩ := w.card_zmod_eq_of_prime_lem_6 h_step_hyp_36616 sc.n (q := fun α : Fin G.n => G.CoreArithmeticNs3984 α) G.B₀ h_le_hyp_15198 hBN
      (fun α => convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X α))) ((h_step_hyp_25760.convex_measure_eq_lem_1760 γ).convex_measure_eq_lem_1760 γ₀)
    have h_sum_hyp_8 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤ sc.τ / 4 := by
      push_cast
      have hB0 : (0 : ℝ) < G.B₀ := hQR.trans_le h_le_hyp_7570
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.PolynomialRingsNs134 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR h_le_hyp_7570
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.core_arithmetic_lt_lem_244]
    exact ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans h_sum_hyp_8⟩

end AnalyticZeroFree.Field.CoreArithmeticNs3528
