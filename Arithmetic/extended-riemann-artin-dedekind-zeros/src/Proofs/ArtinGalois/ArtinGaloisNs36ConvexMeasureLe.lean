module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe100
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13
public import Proofs.ArtinGalois.ArtinGaloisNs2976ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs982CardZmodPrime
public import Proofs.ArtinGalois.ArtinGaloisNs2484ZmodZmod248

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem convex_measure_le_of_zmod_lem_128 {m q q' q'' : ℕ} [NeZero q] [NeZero q'] [NeZero q''] {a a' : ConvexMeasureNs884 L}
    (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (ha' : ArtinGaloisNs2378 w sc c B m a') (hle : ∀ τ k μ, a τ k μ ≤ a' τ k μ)
    (hq : ConvexMeasureNs1540 w sc m q) (hq' : ConvexMeasureNs1540 w sc m q') (hq'' : ConvexMeasureNs1540 w sc m q'') {X : towerBound → convexMeasureDef_696 w.D q}
    {Y : towerBound → convexMeasureDef_696 w.D q'} {X' : towerBound → convexMeasureDef_696 w.D q''} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (hX' : MatrixLinearNs1134 X') (s : 𝓞 L)
    (hs : s = 1 ∨ s = -1) (h : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 X' o ≠ w.artinGaloisDef_1058 1 X o + s * w.artinGaloisDef_1058 1 Y o) ≤ sc.τ / 8) :
    dist (R.matrix_linear_exists_lem_470 a q'' X' ⊞₂ R.matrix_linear_exists_lem_470 a' q' Y) (R.matrix_linear_exists_lem_470 a q X ⊞₂ R.matrix_linear_exists_lem_470 a' q' Y) ≤ sc.e * sc.T ^ 2 := by
  classical
  obtain ⟨hm1, hmn, g, h_card_lt_hyp, h_le_hyp_13302, hon⟩ := ha
  have ha₀ : ArtinGaloisNs2378 w sc c B m a := ⟨hm1, hmn, g, h_card_lt_hyp, h_le_hyp_13302, hon⟩
  obtain ⟨-, -, g', -, -, h_step_hyp_27716⟩ := id ha'
  obtain ⟨hX, hY, -⟩ := convex_measure_iff_lem_102.1 hXY
  have h_eq_hyp_50 : (CoreArithmeticNs3364.depth sc m).n = m := CoreArithmeticNs3364.artin_galois_eq_lem_5298 hm1 hmn
  have hx := ArtinGaloisNs2976.artin_galois_eq_lem_10434 R ha₀ ha' hq'' hq' hX' hY
  have hx' := ArtinGaloisNs2976.artin_galois_eq_lem_10434 R ha₀ ha' hq hq' hX hY
  obtain ⟨⟨⟨-, h_mem_hyp_2884⟩, -, -, h_step_hyp_55652, h_le_hyp_10894, -⟩, -, h_step_hyp_14172, prop_fld_2202⟩ := h_card_lt_hyp
  have core_arithmetic_prop_lem_2620 : w.ArtinGaloisNs846 sc.ω := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs718.artin_galois_le_lem_506 w h_step_hyp_14172
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have h_finrank_le_hyp_120 : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have h_ne_hyp_148 : 1 ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans h_finrank_le_hyp_120
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1864 : w.artinGaloisDef_1328 ≤ sc.T := (le_self_pow₀ h_ne_hyp_148 (by norm_num : (10 : ℕ) ≠ 0)).trans prop_fld_2202
  have h32 : 32 * w.artinGaloisDef_1328 ≤ sc.T := by
    rcases le_or_gt w.artinGaloisDef_1328 2 with h2 | h2
    · linarith
    · have h_eq_hyp_32 : (2 : ℝ) ^ 9 ≤ w.artinGaloisDef_1328 ^ 9 := pow_le_pow_left₀ (by norm_num) h2.le 9
      have h_step_hyp_48100 : w.artinGaloisDef_1328 ^ 10 = w.artinGaloisDef_1328 * w.artinGaloisDef_1328 ^ 9 := by ring
      nlinarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : sc.T ≤ g.β := (le_self_pow₀ val_fld_5822 hc0).trans h_step_hyp_55652
  have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_le_hyp_5008 hc0).trans h_le_hyp_10894
  have h_le_hyp_3136 : 1 ≤ sc.lo := h_le_hyp_5008.trans hlo
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have h_step_hyp_38728 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_mem_hyp_2884 h_ne_zero_hyp_1696.le
    rwa [inv_mul_cancel₀ h_ne_zero_hyp_1696.ne'] at this
  have h_card_le_hyp_274 : (Fintype.card w.D : ℝ) ≤ sc.τ / 32 * sc.lo := by
    have e1 : sc.τ * (g.β * sc.T) ≤ sc.τ * sc.lo := mul_le_mul_of_nonneg_left hlo hτ.le
    have e2 : sc.τ * g.β * (32 * w.artinGaloisDef_1328) ≤ sc.τ * g.β * sc.T :=
      mul_le_mul_of_nonneg_left h32 (by positivity)
    have matrix_linear_eq_lem_9940 : w.artinGaloisDef_1328 ≤ sc.τ * g.β * w.artinGaloisDef_1328 := le_mul_of_one_le_left (by linarith) h_step_hyp_38728
    linarith
  have h_step_hyp_52250 : Loc (fun _ : towerBound => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have h_ne_zero_hyp_280 : H (fun _ : towerBound => ()) ≤ (CoreArithmeticNs3364.depth sc m).T ^ 2 := by
    have : H (fun _ : towerBound => ()) = 0 := by simp [H, card_abs_prod_le_lem]
    rw [this]
    positivity
  have key := artin_galois_prop_lem_1084 (sd := CoreArithmeticNs3364.depth sc m) h_lt_hyp_1864 core_arithmetic_prop_lem_2620 hx hx' h_step_hyp_52250 h_step_hyp_52250 h_ne_zero_hyp_280 h_ne_zero_hyp_280
    (s := 0) (s' := 0) zero_le_one zero_le_one (η := 0) ?_
  · simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at key
    calc _ ≤ 0 + (CoreArithmeticNs3364.depth sc m).e * (CoreArithmeticNs3364.depth sc m).T ^ 2 := key
      _ = sc.e * sc.T ^ 2 := by rw [zero_add]; rfl
  intro P hP
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := core_arithmetic_prop_lem_2620 hP
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have h_mem_hyp_2608 : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans h_step_hyp_49020
  have h_step_hyp_1450 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 m
  have h_le_hyp_13416 : 0 ≤ sc.Y ^ m := pow_nonneg h_mem_hyp_2608 m
  have hQ : sc.Y ^ m * sc.lo ≤ min (q : ℝ) (q' : ℝ) := le_min hq.1 hq'.1
  have h_lt_hyp_742 : (0 : ℝ) < ((min q q' : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_min (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.pos_of_ne_zero (NeZero.ne q')))
  have hPQ : (P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ min q q' := by
    rw [h_eq_hyp_50]
    have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ ((min q q' : ℕ) : ℝ) := by
      push_cast
      calc ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := h_step_hyp_1450
        _ ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right h_le_hyp_13416 h_le_hyp_3136
        _ ≤ _ := hQ
    exact_mod_cast this
  have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n : ℕ) : ℝ) / ((min q q' : ℕ) : ℝ) ≤
      sc.τ / 32 := by
    rw [div_le_iff₀ h_lt_hyp_742, h_eq_hyp_50]
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
          mul_le_mul_of_nonneg_left h_step_hyp_1450 (by positivity)
      _ ≤ sc.τ / 32 * sc.lo * sc.Y ^ m := mul_le_mul_of_nonneg_right h_card_le_hyp_274 h_le_hyp_13416
      _ = sc.τ / 32 * (sc.Y ^ m * sc.lo) := by ring
      _ ≤ sc.τ / 32 * min (q : ℝ) (q' : ℝ) := mul_le_mul_of_nonneg_left hQ (by positivity)
  obtain ⟨E', h_exp_le_hyp_114⟩ := ArtinGaloisNs982.card_zmod_prop_of_prime_lem w hSp (CoreArithmeticNs3364.depth sc m).n (min q q') hPQ
    (min_le_left _ _) (min_le_right _ _) hXY
  have hE := ArtinGaloisNs982.artin_galois_prop_of_prime_zmod_lem_14 w hSp h_exp_le_hyp_114 s hs h
  have hA : ∀ i : Fin 2 × (L ≃ₐ[ℚ] L), ConvexMeasureNs1910 (CoreArithmeticNs3364.depth sc m).n (![a, a'] i.1 i.2) := by
    rintro ⟨i, τ⟩
    rw [h_eq_hyp_50]
    fin_cases i
    · simpa using (hon τ).1
    · simpa using (h_step_hyp_27716 τ).1
  have hle' : ∀ τ k μ, ![a, a'] (0 : Fin 2) τ k μ ≤ ![a, a'] (1 : Fin 2) τ k μ := by
    intro τ k μ
    simpa using hle τ k μ
  refine ⟨ArtinGaloisNs200.zmodPrimeZmodDef (w.matrix_linear_exists_lem_470 P (CoreArithmeticNs3364.depth sc m).n s) E', E',
    ⟨hE.1, fun α τ => (hE.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩,
    ⟨h_exp_le_hyp_114.1, fun α τ => (h_exp_le_hyp_114.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩, ?_⟩
  have hcone := ArtinGaloisNs200.artin_galois_eq_of_prime_zmod_lem_38 w hSp hA hle' h_exp_le_hyp_114 (w.matrix_linear_exists_lem_470 P (CoreArithmeticNs3364.depth sc m).n s)
  simp only [hcone, dist_self, le_refl]

theorem artin_galois_prop_of_card_lem_42 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' q'' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)] {a a' : ν → ConvexMeasureNs884 L}
    (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, ArtinGaloisNs2378 w sc c B m (a i)) (ha' : ∀ i, ArtinGaloisNs2378 w sc c B m (a' i))
    (hle : ∀ i τ k μ, a i τ k μ ≤ a' i τ k μ) (hq : ∀ i, ConvexMeasureNs1540 w sc m (q i)) (hq' : ∀ i, ConvexMeasureNs1540 w sc m (q' i))
    (hq'' : ∀ i, ConvexMeasureNs1540 w sc m (q'' i)) {X : ∀ i, towerBound → convexMeasureDef_696 w.D (q i)} {Y : ∀ i, towerBound → convexMeasureDef_696 w.D (q' i)}
    {X' : ∀ i, towerBound → convexMeasureDef_696 w.D (q'' i)} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => X i o) (fun o i => Y i o)))
    (h_step_hyp_35772 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => X' i o) (fun o i => Y i o))) (s : ν → 𝓞 L) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ i, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (X' i) o ≠ w.artinGaloisDef_1058 1 (X i) o + s i * w.artinGaloisDef_1058 1 (Y i) o) ≤ sc.τ / 8) :
    dist ((core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) (q'' i) (X' i)) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a' i) (q' i) (Y i))
      ((core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) (q i) (X i)) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a' i) (q' i) (Y i)) ≤
      sc.e * sc.T ^ 2 := by
  exact ArtinGaloisNs2484.artin_galois_prop_of_card_lem_42 R hν hc ha ha' hle hq hq' hq'' hXY h_step_hyp_35772 s hs h

end ArtinDedekindLSeries.ArtinGaloisNs36
