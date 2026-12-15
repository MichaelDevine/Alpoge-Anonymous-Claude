module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.CoreArithmetic.FieldDigitsZmodZmodLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLogPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNePart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart88
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart51
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardZmodEq
public import Proofs.CoreArithmetic.ArtinGaloisNs1880CoreArithmeticEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisPrimePart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1880
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem convex_measure_mem_lem_426 (n : ℕ) : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem artin_galois_prop_of_prime_zmod_lem_10 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε ε' : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)} {V : ν → towerBound → 𝓞 L} (h : w.IsPrimeZmodPropPred2 P n ε E V)
    (hε : ε ≤ ε') : w.IsPrimeZmodPropPred2 P n ε' E V :=
  ⟨h.1, fun α τ' => (h.2 α τ').trans hε⟩

theorem artin_galois_le_of_prime_lem_58 {sc : CoreArithmeticNs3364} {P : Nat.Primes} (hP : P ∈ sc.ω.S) {q : ℕ} [NeZero q] {d : ℕ} (hd : 1 ≤ d)
    (h : 10 * (d : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) :
    (d : ℝ) * ((P : ℕ) ^ sc.n : ℕ) / q ≤ sc.τ / 4 ∧ (P : ℕ) ^ sc.n ≤ q := by
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have deriv_coeff_nat_deg_le_lem_6 : ((P : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_hyp_49020 _
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hτ := sc.core_arithmetic_lt_lem_244
  have hτ1 : sc.τ ≤ 1 := by
    have h1 := sc.prop_fld_2020
    have he := sc.tot_deg_le_lem_36
    have hT := sc.artin_galois_le_lem_1846
    have he0 := sc.polynomial_rings_lt_lem_40
    have h_ideal_eq_hyp_18 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg he0.le (by linarith)) h_ideal_eq_hyp_18
    linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_mem_hyp_2608 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := pow_nonneg hP0 _
  push_cast
  constructor
  · rw [div_le_iff₀ hq]
    nlinarith
  · have : ((P : ℝ)) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this

theorem artin_galois_eq_lem_1702 {sc : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc β q a) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    w.ArtinGaloisNs2986 sc (artinGaloisDef_706 β fun _ : Unit => a) (fun _ => w.artinGaloisDef_1058 1 X) (J.Y X) := by
  classical
  have he : sc.e ≤ 1 / 10 := by
    have h1 := sc.tot_deg_le_lem_36
    have hT := sc.artin_galois_le_lem_1846
    have : 1 / sc.T ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  refine ⟨CombinatoricsGraphNs232.ArtinGaloisNs814.integrable_integral_eq_of_tendsto_lem w J.toArtinGaloisNs814 hX, J.approx X hX, ?_⟩
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (J.names X hX) he fun P _ hP E hE => ?_
  have hu : MatrixLinearNs1134 (E ((), β)) :=
    @convex_measure_prop_of_zmod_lem_218 _ _ (@instDecidableEqProd _ _ (fun a b => Classical.propDecidable (a = b))
      (fun a b => Classical.propDecidable (a = b))) _ _ _ hE.1 ((), β)
  have val_fld_2826 : w.ConvexMeasureNs1418 P sc.n sc.τ (E ((), β)) (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o)) := by
    refine ⟨hu, ?_⟩
    have h2 := hE.2 () β
    have e : ∀ o, β • w.artinGaloisDef_1058 1 X o = core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o) := fun o => (w.artin_galois_eq_lem_4820 β X o).symm
    simpa only [e] using h2
  have h_ncard_lt_hyp := w.artin_galois_eq_of_prime_zmod_lem_4 β P sc.n (b := fun _ : Unit => a) (fun _ => J.convex_measure_eq_lem_2594) E hE.1
  change dist _ (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n _ E) ≤ _
  rw [h_ncard_lt_hyp]
  rw [Finset.univ_unique]
  simp only [core_arithmetic_prop_lem_1546, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, convex_measure_eq_lem_2852]
  exact hP _ val_fld_2826


theorem artin_galois_prop_of_log_card_lem_8 (sc sc' : CoreArithmeticNs3364) (h_step_hyp_25444 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hτ' : sc'.τ ≤ sc.τ)
    (h_step_hyp_26376 : sc.T ≤ sc'.T) (hc : w.artinGaloisDef_1328 ≤ sc.T) (matrix_linear_eq_zero_lem_1192 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_le_hyp_1266 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G)
    (diff_on_diff_exists_lem_8 : Real.log (sc.G / sc.e) ≤ sc'.T) {M : ℕ} [NeZero M] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.PolynomialRingsNs1196 sc M a) {Y : towerBound → convexMeasureDef_696 w.D M} (hY : MatrixLinearNs1134 Y) :
    w.ArtinGaloisNs2986 sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) (fun _ => w.artinGaloisDef_1058 1 Y) (w.mvpoly_poly_matrix_eq_lem_62 J Y) := by
  classical
  have core_arithmetic_eq_lem_3242 : 1 ≤ Fintype.card w.D := by rw [w.finrank_card_le_lem_2]; exact Module.finrank_pos
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.convex_measure_le_lem_1108
  have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
    rw [Finset.card_univ, w.finrank_card_le_lem_2, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have h_le_hyp_13692 := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have he0 := sc.polynomial_rings_lt_lem_40
  have prop_fld_972 : ∀ τ₀ : L ≃ₐ[ℚ] L, ∃ ζ : w.ArtinGaloisNs814 sc'.ω τ₀ M sc'.n (a τ₀) sc.G sc.G sc.e sc'.τ sc.e,
      ζ.Y = (J τ₀).Y := fun τ₀ => by
    rw [h_step_hyp_25444, hn']
    exact CombinatoricsGraphNs232.ArtinGaloisNs814.mono w (J τ₀).toArtinGaloisNs814 le_rfl le_rfl le_rfl hτ' le_rfl
  choose ζ hζ using prop_fld_972
  have matrix_linear_exists_lem_288 : w.mvpoly_poly_matrix_eq_lem_62 J Y = core_arithmetic_prop_lem_1546 Finset.univ fun τ₀ => (ζ τ₀).Y Y := by
    simp only [CombinatoricsGraphNs232.mvpoly_poly_matrix_eq_lem_62, hζ]
  rw [matrix_linear_exists_lem_288]
  have hN' : (Fintype.card w.D : ℝ) ≤ Real.exp sc'.T := by
    have := Real.add_one_le_exp sc'.T
    linarith
  have hG : 50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G ≤ sc'.G := by
    have hN2 : ((Fintype.card w.D : ℕ) : ℝ) ^ 2 ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have h_ne_zero_hyp_1368 : 0 ≤ 50 * w.artinGaloisDef_1328 := by linarith
    have h_le_hyp_10898 : 0 ≤ sc'.T * sc.G := mul_nonneg (by linarith) (by linarith)
    calc 50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G
        = (50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℕ) : ℝ) ^ 2) * (sc'.T * sc.G) := by ring
      _ ≤ (50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℝ) + 2) ^ 2) * (sc'.T * sc.G) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 h_ne_zero_hyp_1368) h_le_hyp_10898
      _ = 50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G := by ring
      _ ≤ sc'.G := hG'
  have core_arithmetic_prop_lem_2620 : w.ArtinGaloisNs846 sc'.ω := by rw [h_step_hyp_25444]; exact (J 1).artin_galois_le_lem_506
  have hst : ∀ α : Unit × (L ≃ₐ[ℚ] L), ConvexMeasureNs1910 sc'.n (a α.2) := fun α => by
    rw [hn']; exact (J α.2).convex_measure_eq_lem_2594
  have ha0 : ∀ α : Unit × (L ≃ₐ[ℚ] L), (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ((), i) ≠ α) →
      a α.2 = 0 := fun α h => absurd rfl (h α.2 (Finset.mem_univ _))
  exact CombinatoricsGraphNs232.artin_galois_prop_of_card_lem_80 w (sc := sc') (ν := Unit) (ι := L ≃ₐ[ℚ] L) Finset.univ
    (N := Fintype.card w.D) hcard core_arithmetic_eq_lem_3242 (fun τ₀ => ((), τ₀)) (fun i _ j _ h => congrArg Prod.snd h)
    (fun i => a i.2) ha0 hst (q := fun _ => M) (G₀ := sc.G) (e₀ := sc.e) (ε₀ := sc.e) ζ core_arithmetic_prop_lem_2620 he0.le
    (fun _ => Y) (fun _ _ => hY) (fun _ => w.artinGaloisDef_1058 1 Y) (fun _ _ => rfl) he0 h_le_hyp_1266 matrix_linear_eq_zero_lem_1192 (by linarith) diff_on_diff_exists_lem_8 hN' hG

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1880

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem CombinatoricsGraphNs232.artin_galois_le_lem_3574 (sc : CoreArithmeticNs3364) (hc : w.artinGaloisDef_1328 ≤ sc.T) (hlo : 1 < sc.lo)
    {β : L ≃ₐ[ℚ] L} {b : ℕ → ℝ → ℝ≥0} {sumDef_204 v' q : ℕ} [NeZero sumDef_204] [NeZero v'] [NeZero q] (hq : q = sumDef_204 * v')
    (JB : w.ConvexMeasureNs1206 sc β q b) (h_step_hyp_10880 : w.ConvexMeasureNs1206 sc β sumDef_204 b) (X : towerBound → convexMeasureDef_696 w.D q) (hX : MatrixLinearNs1134 X) :
    dist (JB.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => zmodDef_248 sumDef_204 v' (X o)))
      (h_step_hyp_10880.Y (fun o => IsZmodZmodLePred sumDef_204 (X o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => zmodDef_248 sumDef_204 v' (X o))) ≤ 50 * sc.e := by
  classical
  have polynomial_rings_eq_lem_774 : sumDef_204 = 1 * sumDef_204 * 1 := by ring
  obtain ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, htop, hind⟩ :=
    convex_measure_iff_lem_102.1 (core_arithmetic_eq_lem_20604 (m0 := 1) (M := sumDef_204) (v₁ := 1) polynomial_rings_eq_lem_774 hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.finrank_card_le_lem_2]; exact Module.finrank_pos
  have hx := ArtinGaloisNs1880.artin_galois_eq_lem_1702 w h_step_hyp_10880 polynomial_rings_le_of_mvpoly_poly_lem_152
  have hx' := ArtinGaloisNs1880.artin_galois_eq_lem_1702 w JB hX
  refine w.artin_galois_prop_of_log_card_lem_22 JB.artin_galois_le_lem_506 hc (ν := Unit) (a := artinGaloisDef_706 β fun _ => b) ?_ ?_ hx hx' htop.1 htop ?_
    (fun _ c => (sumDef_204 : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) c) (m := 1) one_pos (by exact_mod_cast hlo) ?_ ?_
  · intro i
    unfold artinGaloisDef_706
    split_ifs
    · exact JB.convex_measure_eq_lem_2594
    · exact ArtinGaloisNs1880.convex_measure_mem_lem_426 _
  · intro i k μ
    unfold artinGaloisDef_706
    split_ifs
    · exact JB.le_one k μ
    · simp
  · rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h_mem_hyp_18 : (1 : ℝ) ≤ sumDef_204 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne sumDef_204)
    have abs_sum_le_lem_246 : (0 : ℝ) < v' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v')
    have core_arithmetic_eq_lem_15176 : (v' : ℝ) ≤ q := by
      rw [hq]; push_cast; nlinarith
    have hl := Real.log_le_log abs_sum_le_lem_246 core_arithmetic_eq_lem_15176
    have hlq := JB.log_le_fld_12
    have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    push_cast at this ⊢
    linarith
  · intro _
    have h0 : ∀ t, ¬ (w.artinGaloisDef_1058 1 X t ≠ ((1 : ℕ) : 𝓞 L) * w.artinGaloisDef_1058 1 (fun o => IsZmodZmodLePred sumDef_204 (X o)) t +
        (sumDef_204 : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_248 sumDef_204 v' (X t))) := fun t => by
      simp only [ne_eq, not_not, Nat.cast_one, one_mul]
      exact ArtinGaloisNs1880.core_arithmetic_eq_lem_5238 hq (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X t)
    have hτ := sc.core_arithmetic_lt_lem_244
    have hp : card_abs_prod_le_lem (fun t => w.artinGaloisDef_1058 1 X t ≠ ((1 : ℕ) : 𝓞 L) * w.artinGaloisDef_1058 1 (fun o => IsZmodZmodLePred sumDef_204 (X o)) t +
        (sumDef_204 : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_248 sumDef_204 v' (X t))) = 0 := by
      simp only [card_abs_prod_le_lem, h0, Set.setOf_false, measureReal_empty]
    rw [hp]
    linarith
  · intro P hP
    obtain ⟨hr, h_eq_hyp_1520⟩ := ArtinGaloisNs1880.artin_galois_le_of_prime_lem_58 hP (q := sumDef_204) hd h_step_hyp_10880.hat
    obtain ⟨E, hE, hI⟩ := ArtinGaloisNs1880.card_zmod_eq_of_prime_lem_4 w (JB.artin_galois_le_lem_506 hP) sc.n h_eq_hyp_1520 polynomial_rings_le_of_mvpoly_poly_lem_152 htop.1 hind
    exact ⟨E, ArtinGaloisNs1880.artin_galois_prop_of_prime_zmod_lem_10 w hE hr, hI⟩

theorem CombinatoricsGraphNs232.artin_galois_prop_of_card_lem_36 (sc sc₁ sc' : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y)
    (hc : w.artinGaloisDef_1328 ≤ sc.T) (h_step_hyp_26376 : sc.T ≤ sc'.T) (h_step_hyp_25444 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (h_step_hyp_56588 : sc'.lo = sc.lo) (hY' : sc'.Y = sc.Y)
    (hτ' : sc'.τ ≤ sc.τ) (matrix_linear_eq_zero_lem_1192 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_le_hyp_1266 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (diff_on_diff_exists_lem_8 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (scheme_eq_lem_284 : TowerConstants g Lp) (iA artinGaloisDef_970 : ℕ) (h_step_hyp_3272 : iA ≤ artinGaloisDef_970) (htA : artinGaloisDef_970 ≤ g.K) {sumDef_204 : ℕ} [NeZero sumDef_204]
    (prod_prop_lem : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * sumDef_204)
    (prop_fld_1008 : w.ConvexMeasureNs1206 sc₁ 1 sumDef_204 (g.sumDef_520 iA artinGaloisDef_970)) (h_step_hyp_10880 : w.ConvexMeasureNs1206 sc σ sumDef_204 (scheme_eq_lem_284.IsSumLtPred4 iA))
    (Y : towerBound → convexMeasureDef_696 w.D sumDef_204) (h_mem_hyp_1758 : MatrixLinearNs1134 Y) :
    w.ArtinGaloisNs2986 sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => (artinGaloisDef_316 σ (g.convexMeasureDef_346 iA artinGaloisDef_970) (scheme_eq_lem_284.convexMeasureDef_840 iA) i.2).convex_measure_eq_lem_2594)
      (fun _ => w.artinGaloisDef_1058 1 Y) (prop_fld_1008.Y Y ⊞₂ h_step_hyp_10880.Y Y) := by
  exact ArtinGaloisNs1880.artin_galois_prop_of_card_lem_2 w sc sc₁ sc' g h1 hω hT he hτ hG hlo hY hc h_step_hyp_26376 h_step_hyp_25444 hn' h_step_hyp_56588 hY' hτ' matrix_linear_eq_zero_lem_1192 h_le_hyp_1266
    hG' diff_on_diff_exists_lem_8 σ scheme_eq_lem_284 iA artinGaloisDef_970 h_step_hyp_3272 htA prod_prop_lem prop_fld_1008 h_step_hyp_10880 Y h_mem_hyp_1758

theorem CombinatoricsGraphNs232.artin_galois_prop_of_card_lem_96 (sc sc₁ sc' : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) (hc : w.artinGaloisDef_1328 ≤ sc.T) (h_step_hyp_26376 : sc.T ≤ sc'.T) (h_step_hyp_25444 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n)
    (h_step_hyp_56588 : sc'.lo = sc.lo)
    (hY' : sc'.Y = sc.Y) (hτ' : sc'.τ ≤ sc.τ) (matrix_linear_eq_zero_lem_1192 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_le_hyp_1266 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (diff_on_diff_exists_lem_8 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (scheme_eq_lem_284 : TowerConstants g Lp) (iA artinGaloisDef_970 : ℕ) (h_step_hyp_3272 : iA ≤ artinGaloisDef_970) (htA : artinGaloisDef_970 ≤ g.K)
    {m0 M v₁ v' sumDef_204 q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero sumDef_204] [NeZero q]
    (hA : sumDef_204 = m0 * M * v₁) (hq : q = sumDef_204 * v') (hm0 : (m0 : ℝ) ≤ w.artinGaloisDef_1328) (hclo : w.artinGaloisDef_1328 < sc.lo)
    (prod_prop_lem : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * M)
    (prop_fld_1008 : w.ConvexMeasureNs1206 sc₁ 1 sumDef_204 (g.sumDef_520 iA artinGaloisDef_970)) (h_step_hyp_10880 : w.ConvexMeasureNs1206 sc σ sumDef_204 (scheme_eq_lem_284.IsSumLtPred4 iA))
    (J : w.PolynomialRingsNs1196 sc M (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 iA artinGaloisDef_970) (scheme_eq_lem_284.convexMeasureDef_840 iA) τ').convex_measure_eq_lem_2594))
    (X : towerBound → convexMeasureDef_696 w.D q) (hX : MatrixLinearNs1134 X) :
    dist ((prop_fld_1008.Y (fun o => IsZmodZmodLePred sumDef_204 (X o)) ⊞₂ h_step_hyp_10880.Y (fun o => IsZmodZmodLePred sumDef_204 (X o))) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => zmodDef_24 m0 M v₁ sumDef_204 (X o)))
      (w.mvpoly_poly_matrix_eq_lem_62 J (fun o => zmodDef_256 m0 M (X o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => zmodDef_24 m0 M v₁ sumDef_204 (X o))) ≤ 50 * sc'.e := by
  classical
  obtain ⟨hmid, h_eq_hyp_4572, hind⟩ := convex_measure_iff_lem_102.1 (core_arithmetic_eq_lem_17726 hA hq hX)
  obtain ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, -, -⟩ := convex_measure_iff_lem_102.1 (core_arithmetic_eq_lem_20604 hA hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.finrank_card_le_lem_2]; exact Module.finrank_pos
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have h_step_hyp_58120 : (1 : ℝ) ≤ m0 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m0)
  have h_eq_hyp_5722 : (1 : ℝ) ≤ v₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne v₁)
  have h_le_hyp_11832 := sc'.core_arithmetic_lt_lem_244
  have hMq : (M : ℝ) ≤ sumDef_204 := by
    have h1 : (1 : ℝ) ≤ m0 * v₁ := one_le_mul_of_one_le_of_one_le h_step_hyp_58120 h_eq_hyp_5722
    rw [hA]; push_cast; nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ M)]
  have h_step_hyp_35614 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * sumDef_204 :=
    prod_prop_lem.trans (mul_le_mul_of_nonneg_left hMq h_le_hyp_11832.le)
  have hx := ArtinGaloisNs1880.artin_galois_prop_of_log_card_lem_8 w sc sc' h_step_hyp_25444 hn' hτ' h_step_hyp_26376 hc matrix_linear_eq_zero_lem_1192 h_le_hyp_1266 hG' diff_on_diff_exists_lem_8 J hmid
  have hx' := w.artin_galois_prop_of_card_lem_36 sc sc₁ sc' g h1 hω hT he hτ hG hlo hY hc h_step_hyp_26376 h_step_hyp_25444 hn' h_step_hyp_56588 hY' hτ' matrix_linear_eq_zero_lem_1192 h_le_hyp_1266 hG' diff_on_diff_exists_lem_8
    σ scheme_eq_lem_284 iA artinGaloisDef_970 h_step_hyp_3272 htA h_step_hyp_35614 prop_fld_1008 h_step_hyp_10880 (fun o => IsZmodZmodLePred sumDef_204 (X o)) polynomial_rings_le_of_mvpoly_poly_lem_152
  have h_step_hyp_3468 : w.ArtinGaloisNs846 sc'.ω := by rw [h_step_hyp_25444, ← hω]; exact prop_fld_1008.artin_galois_le_lem_506
  have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ sc'.T := hc.trans h_step_hyp_26376
  refine w.artin_galois_prop_of_log_card_lem_22 h_step_hyp_3468 h_card_hyp_30 (ν := Unit)
    (a := fun i => (artinGaloisDef_316 σ (g.convexMeasureDef_346 iA artinGaloisDef_970) (scheme_eq_lem_284.convexMeasureDef_840 iA) i.2).convex_measure_eq_lem_2594) ?_
    (fun i k μ => (J i.2).le_one k μ) hx hx' h_eq_hyp_4572.1 h_eq_hyp_4572 ?_ (fun _ c => suppSumDef_6 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) m0 M c) (m := m0)
    (Nat.pos_of_ne_zero (NeZero.ne m0)) (by rw [h_step_hyp_56588]; linarith) ?_ ?_
  · intro i
    rw [hn']
    exact (J i.2).convex_measure_eq_lem_2594
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hvm : (v₁ : ℝ) * m0 ≤ sumDef_204 := by
      rw [hA]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ v₁ * m0)]
    have hl : Real.log v₁ + Real.log m0 ≤ Real.log sumDef_204 := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hvm
    have hlq := prop_fld_1008.log_le_fld_12
    rw [hT] at hlq
    have h_step_hyp_47444 := sc'.polynomial_rings_le_lem_1844
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    nlinarith
  · intro _
    have h0 : ∀ t, ¬ (w.artinGaloisDef_1058 1 (fun o => IsZmodZmodLePred sumDef_204 (X o)) t ≠ (m0 : 𝓞 L) * w.artinGaloisDef_1058 1 (fun o => zmodDef_256 m0 M (X o)) t +
        suppSumDef_6 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) m0 M (zmodDef_24 m0 M v₁ sumDef_204 (X t))) := fun t => by
      simp only [ne_eq, not_not]
      exact core_arithmetic_eq_lem_16224 hA hq (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X t)
    have hp : card_abs_prod_le_lem (fun t => w.artinGaloisDef_1058 1 (fun o => IsZmodZmodLePred sumDef_204 (X o)) t ≠ (m0 : 𝓞 L) *
        w.artinGaloisDef_1058 1 (fun o => zmodDef_256 m0 M (X o)) t + suppSumDef_6 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) m0 M (zmodDef_24 m0 M v₁ sumDef_204 (X t))) = 0 := by
      simp only [card_abs_prod_le_lem, h0, Set.setOf_false, measureReal_empty]
    rw [hp]
    linarith
  · intro P hP
    have h_mem_hyp_784 : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * M := by rw [hY', hn']; exact prod_prop_lem
    obtain ⟨hr, h_eq_hyp_1520⟩ := ArtinGaloisNs1880.artin_galois_le_of_prime_lem_58 hP (q := M) hd h_mem_hyp_784
    obtain ⟨E, hE, hI⟩ := ArtinGaloisNs1880.card_zmod_eq_of_prime_lem_4 w (h_step_hyp_3468 hP) sc'.n h_eq_hyp_1520 hmid h_eq_hyp_4572.1 hind
    exact ⟨E, ArtinGaloisNs1880.artin_galois_prop_of_prime_zmod_lem_10 w hE hr, hI⟩

end AnalyticZeroFree.Field.Quantitative
