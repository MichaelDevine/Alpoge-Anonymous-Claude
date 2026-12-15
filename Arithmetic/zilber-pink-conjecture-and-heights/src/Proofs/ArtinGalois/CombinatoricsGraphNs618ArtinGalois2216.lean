module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNePart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart11
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMemPart7
public import Proofs.CoreArithmetic.MatrixLinearNs2830LogLeExp
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BasicConvexMeasureEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

private theorem artin_galois_prop_lem_2216 {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.ConvexMeasureNs14 (0 : w.W.M.F) R B e := by
  have hr : ConvexMeasureExactNs (0 : w.W.M.F) 0 := ⟨(convex_measure_iff_lem_334 one_pos).2.1, (convex_measure_iff_lem_334 one_pos).2.2⟩
  refine ⟨(0 : w.W.M.F).matrix_linear_eq_lem_3254, (Ext.IsRat.matrix_linear_eq_lem_3254 (ConvexMeasureBasicNs2.polynomial_rings_exists_of_prime_lem_8 _) hr).mono ?_ ?_, ?_⟩
  · simp [FilteredRingGrading.convex_measure_eq_zero_lem_854]; linarith
  · rw [ConvexMeasureBasicNs2.log_height_eq_zero_lem_44]; linarith
  · have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (w.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact w.W.mass
    rw [ConvexMeasureNs64.abs_le_lem_2408 h_sum_hyp_258, FilteredRingGrading.convex_measure_eq_zero_lem_854, abs_zero];   exact he

private theorem artin_galois_eq_zero_lem_330 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} (u : σ → X) :
    core_arithmetic_prop_lem_1546 (∅ : Finset σ) u = 0 := by
  unfold core_arithmetic_prop_lem_1546
  simp

private theorem artin_galois_eq_zero_of_prime_zmod_lem_6 {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (n : ℕ)
    (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, ConvexMeasureNs1910 n (a α)) (E : σ → towerBound → ZMod ((P : ℕ) ^ n))
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (ha0 : ∀ α, a α = 0) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.combinatoricsGraphDef_32.cone_2 P n (a α) (E α)) = 0 := by
  rw [← w.convex_measure_eq_of_prime_zmod_lem_46 P n a ha E hE (∅ : Finset σ) id (fun i hi => absurd hi (Finset.notMem_empty i))
    fun α _ => ha0 α]
  exact artin_galois_eq_zero_lem_330 _

private theorem artin_galois_prop_lem_2532 {ν : Type} [Fintype ν] [DecidableEq ν] {sc : CoreArithmeticNs3364}
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hs : ∀ i, ConvexMeasureNs1910 sc.n (a i)) (ha : ∀ i, a i = 0)
    (V : ν → towerBound → 𝓞 L) : w.ArtinGaloisNs2986 sc a V 0 := by
  classical
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  refine ⟨FilteredRingGrading.convex_measure_eq_zero_lem_854, artin_galois_prop_lem_2216 w (by linarith) (by linarith) sc.polynomial_rings_lt_lem_40.le, ?_⟩
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := sc.ω) (ConvexMeasureNs10.matrix_linear_eq_lem_1110 (ω := sc.ω) fun P _ => ?_) (by norm_num)
    fun P _ h => h
  intro E hE
  have hb := artin_galois_eq_zero_of_prime_zmod_lem_6 w P sc.n a hs E (by convert hE.1) ha
  rw [w.core_arithmetic_eq_zero_lem_196]
  calc dist (0 : (w.A.res P).M.F) _ = dist (0 : (w.A.res P).M.F) 0 := by congr 1
    _ = 0 := dist_self _
    _ ≤ sc.e := sc.polynomial_rings_lt_lem_40.le

private theorem artin_galois_eq_lem_10056 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} (l : List σ)
    (u : σ → X) (q : σ → Bool) (hu : ∀ i ∈ l, q i = false → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = ((l.filter q).map u).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ih' := ih fun j hj => hu j (List.mem_cons_of_mem _ hj)
    cases hq : q i
    · simp [List.filter_cons, hq, hu i List.mem_cons_self hq, ih']
    · simp [List.filter_cons, hq, ih']

private theorem artin_galois_le_lem_2920 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} (l : List σ)
    (u v : σ → X) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem artin_galois_eq_lem_4908 {σ : Type} (l : List σ) (q : σ → Bool) (g : σ → ℝ) :
    ((l.filter q).map g).sum = (l.map fun i => if q i then g i else 0).sum := by
  induction l with
  | nil => simp
  | cons i l ih => cases hq : q i <;> simp [List.filter_cons, hq, ih]

private theorem card_eq_lem_524 {σ : Type} [DecidableEq σ] (s : Finset σ) (q : σ → Bool) :
    (s.toList.filter q).length = (s.filter fun i => q i).card := by
  have hnd := (Finset.nodup_toList s).filter q
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

private theorem artin_galois_eq_lem_9618 {σ : Type} (l : List σ) (g : σ → ℝ) (c d : ℝ) :
    (l.map fun i => g i * c + d).sum = (l.map g).sum * c + l.length * d := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring


open Classical in
def artinGaloisDef_1486 {sc' : CoreArithmeticNs3364} {ν : Type} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (injSumDef_2 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : injSumDef_2, w.ConvexMeasureNs1206 sc' i.1.2 (AlgebraicNumbers i.1.1) (a i.1)) (γ : ν) (X : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) : w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun τ' => if h : (γ, τ') ∈ injSumDef_2 then (J ⟨(γ, τ'), h⟩).Y X else 0

set_option maxHeartbeats 800000 in
theorem artin_galois_prop_of_card_lem_24 {sc sc' : CoreArithmeticNs3364} (hω : w.ArtinGaloisNs846 sc.ω) {ν : Type} [Fintype ν] [DecidableEq ν]
    {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (injSumDef_2 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (ha0 : ∀ i ∉ injSumDef_2, a i = 0) (hs : ∀ i, ConvexMeasureNs1910 sc.n (a i))
    (J : ∀ i : injSumDef_2, w.ConvexMeasureNs1206 sc' i.1.2 (AlgebraicNumbers i.1.1) (a i.1)) (h_step_hyp_54782 : sc'.ω = sc.ω) (hn : sc'.n = sc.n)
    (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hε : injSumDef_2.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * injSumDef_2.card * sc'.e ≤ sc.e) (h_step_hyp_26470 : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (injSumDef_2.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.artinGaloisDef_1328 * (injSumDef_2.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G)
    (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (hX : ∀ γ, MatrixLinearNs1134 (X γ)) :
    w.ArtinGaloisNs2986 sc a (fun γ => w.artinGaloisDef_1058 1 (X γ)) (core_arithmetic_prop_lem_1546 Finset.univ fun γ => w.artinGaloisDef_1486 injSumDef_2 J γ (X γ))  := by
  classical
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h_step_hyp_39114, h_le_hyp_3954, h_step_hyp_42070, hT', h_step_hyp_206, he'0, h_le_hyp_1266, h_le_hyp_11832, h_step_hyp_18092, h_eq_hyp_8132⟩ := sc'
  simp only at h_step_hyp_54782 hn hτ hε he h_step_hyp_26470 hG
  subst h_step_hyp_54782 hn hτ
  obtain ⟨N, h_step_hyp_57466⟩ : ∃ N, N = injSumDef_2.card := ⟨_, rfl⟩
  rw [← h_step_hyp_57466] at hε he hN hG
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have hep := sc.polynomial_rings_lt_lem_40
  have he1 := sc.tot_deg_le_lem_36
  have hΛ := sc.prop_fld_1558
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have h_le_hyp_11490 : (1 : ℝ) ≤ G' := by linarith
  have h_le_hyp_5002 : e' ≤ 1 := h_le_hyp_1266.trans (by rw [div_le_one (by linarith)]; linarith)
  let y : ν → (L ≃ₐ[ℚ] L) → w.W.M.F := fun γ τ' =>
    if h : (γ, τ') ∈ injSumDef_2 then (J ⟨(γ, τ'), h⟩).Y (X γ) else 0
  let convexMeasureDef_462 : ν → List (L ≃ₐ[ℚ] L) := fun γ =>
    (Finset.univ : Finset (L ≃ₐ[ℚ] L)).toList.filter fun τ' => decide ((γ, τ') ∈ injSumDef_2)
  let nm : List ν := (Finset.univ : Finset ν).toList.filter fun γ => decide (∃ τ', (γ, τ') ∈ injSumDef_2)
  let h_step_hyp_8764 : ν → w.W.M.F := fun γ => w.artinGaloisDef_1486 injSumDef_2 J γ (X γ)
  have h_mem_hyp_3720 : ∀ γ τ', τ' ∈ convexMeasureDef_462 γ → (γ, τ') ∈ injSumDef_2 := fun γ τ' h => by simpa [convexMeasureDef_462] using h
  have h_step_hyp_35450 : ∀ γ, (¬ ∃ τ', (γ, τ') ∈ injSumDef_2) → convexMeasureDef_462 γ = [] := fun γ hγ =>
    List.filter_eq_nil_iff.2 fun τ' _ h => hγ ⟨τ', by simpa using h⟩
  have hxy : ∀ γ, h_step_hyp_8764 γ = core_arithmetic_prop_lem_1546 Finset.univ (y γ) := by
    intro γ
    show w.artinGaloisDef_1486 injSumDef_2 J γ (X γ) = _
    unfold CombinatoricsGraphNs232.artinGaloisDef_1486
    congr 1
    funext τ'
    simp only [y]
  have core_arithmetic_prop_lem_2620 : ∀ γ, h_step_hyp_8764 γ = ((convexMeasureDef_462 γ).map (y γ)).foldr (· ⊞₂ ·) 0 := by
    intro γ
    rw [hxy γ]
    show ((Finset.univ.toList.map (y γ)).foldr (· ⊞₂ ·) 0) = _
    exact artin_galois_eq_lem_10056 _ _ _ fun τ' _ h => dif_neg (by simpa using h)
  have hout : (core_arithmetic_prop_lem_1546 Finset.univ fun γ => w.artinGaloisDef_1486 injSumDef_2 J γ (X γ)) = (nm.map h_step_hyp_8764).foldr (· ⊞₂ ·) 0 := by
    show ((Finset.univ.toList.map h_step_hyp_8764).foldr (· ⊞₂ ·) 0) = _
    exact artin_galois_eq_lem_10056 _ _ _ fun γ _ hγ => by
      rw [core_arithmetic_prop_lem_2620 γ, h_step_hyp_35450 γ (by simpa using hγ)]; rfl
  have h_eq_hyp_8354 : ∀ γ, (h_step_hyp_8764 γ).integrable_integral_eq_of_tendsto_lem = 0 := fun γ => by
    rw [hxy γ]
    refine w.convex_measure_eq_zero_lem_772 _ _ fun τ' _ => ?_
    by_cases h : (γ, τ') ∈ injSumDef_2
    · simp only [y, dif_pos h]; exact ((J _).coreArithmeticDef_824 _ (hX γ)).integrable_integral_eq_of_tendsto_lem
    · simp only [y, dif_neg h]; exact FilteredRingGrading.convex_measure_eq_zero_lem_854
  have h_mem_hyp_2514 : (core_arithmetic_prop_lem_1546 Finset.univ fun γ => w.artinGaloisDef_1486 injSumDef_2 J γ (X γ)).integrable_integral_eq_of_tendsto_lem = 0 :=
    w.convex_measure_eq_zero_lem_772 _ _ fun γ _ => h_eq_hyp_8354 γ
  rcases Nat.eq_zero_or_pos N with val_fld_4070 | hN1
  · have h_step_hyp_23722 : injSumDef_2 = ∅ := Finset.card_eq_zero.1 (h_step_hyp_57466 ▸ val_fld_4070)
    have hnm : nm = [] := List.filter_eq_nil_iff.2 fun γ _ h => by
      obtain ⟨τ', hτ'⟩ := of_decide_eq_true h
      simp [h_step_hyp_23722] at hτ'
    rw [hout, hnm]
    exact artin_galois_prop_lem_2532 w a hs (fun α => ha0 α (by simp [h_step_hyp_23722])) _
  have log_le_fld_16 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h_card_eq_hyp_38 : (0 : ℝ) < N := by linarith
  obtain ⟨h_step_hyp_49162, h_step_hyp_8948, h_step_hyp_7720, h_step_hyp_56598, h_step_hyp_37154⟩ :=
    MatrixLinearNs2830.log_le_of_exp_lem_26 core_arithmetic_eq_lem_3242 hdc log_le_fld_16 hT h_step_hyp_47444 hep he1 hΛ h_le_hyp_11490 he'0 h_le_hyp_5002 h_step_hyp_26470 hN hG
  have val_fld_5684 : ∀ γ, (convexMeasureDef_462 γ).length ≤ N := by
    intro γ
    rw [card_eq_lem_524, h_step_hyp_57466]
    refine Finset.card_le_card_of_injOn (fun τ' => (γ, τ')) ?_ ?_
    · intro τ' hτ'; simpa using hτ'
    · intro a _ b _ h; exact (Prod.mk.inj h).2
  have hnm : nm.length ≤ N := by
    rw [card_eq_lem_524, h_step_hyp_57466]
    calc _ ≤ (injSumDef_2.image Prod.fst).card := Finset.card_le_card (by
          intro γ hγ
          obtain ⟨τ', h⟩ := of_decide_eq_true (Finset.mem_filter.1 hγ).2
          exact Finset.mem_image.2 ⟨(γ, τ'), h, rfl⟩)
      _ ≤ injSumDef_2.card := Finset.card_image_le
  have hsum : (nm.map fun γ => ((convexMeasureDef_462 γ).length : ℝ)).sum ≤ N := by
    rw [artin_galois_eq_lem_4908, Finset.sum_map_toList]
    calc _ ≤ ∑ γ, ((convexMeasureDef_462 γ).length : ℝ) := Finset.sum_le_sum fun γ _ => by
          split_ifs <;> first | exact le_rfl | positivity
      _ = ∑ γ, ∑ τ' : L ≃ₐ[ℚ] L, (if (γ, τ') ∈ injSumDef_2 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [card_eq_lem_524, Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun τ' _ => ?_
          by_cases h : (γ, τ') ∈ injSumDef_2 <;> simp [h]
      _ = ∑ i : ν × (L ≃ₐ[ℚ] L), (if i ∈ injSumDef_2 then (1 : ℝ) else 0) := by
          rw [Fintype.sum_prod_type]
      _ = N := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, h_step_hyp_57466]
  have h_le_hyp_13134 : (nm.length : ℝ) ≤ N := by exact_mod_cast hnm
  have hinner : ∀ γ, w.ConvexMeasureNs14 (h_step_hyp_8764 γ) (2 * (N * (G' + 2)))
      (N * G' + w.artinGaloisDef_1328 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
      ((convexMeasureDef_462 γ).length * e' + 20 * N * (e' / N)) ∧
      sc.ω.ConvexMeasureNs2124 (sc.e / (4 * N)) fun P => dist (w.zmodZmodDef P (h_step_hyp_8764 γ))
        (((convexMeasureDef_462 γ).map fun τ' => w.zmodZmodDef P (y γ τ')).foldr (· ⊞₂ ·) 0) ≤
          2 * ((convexMeasureDef_462 γ).length * e') + 20 * N * (e' / N) + sc.e / (4 * N) := by
    intro γ
    obtain ⟨h1, h2⟩ := MatrixLinearNs2830.artin_galois_prop_of_log_card_lem_14 w (convexMeasureDef_462 γ) (val_fld_5684 γ) hN1 (y γ) (fun _ => e') sc.ω hω
      (R₀ := G') (B₀ := G') (e₀ := e' / N) (e₁ := sc.e / (4 * N)) (S := N * (G' + 2))
      (fun τ' h => by simp only [y, dif_pos (h_mem_hyp_3720 γ τ' h)]; exact ((J _).coreArithmeticDef_824 _ (hX γ)).integrable_integral_eq_of_tendsto_lem)
      (fun τ' h => by simp only [y, dif_pos (h_mem_hyp_3720 γ τ' h)]; exact (J _).approx _ (hX γ))
      h_le_hyp_11490 (by linarith) (div_pos he'0 h_card_eq_hyp_38) (by rw [div_le_one h_card_eq_hyp_38]; linarith) (by positivity) rfl h_step_hyp_8948
    have hs : ((convexMeasureDef_462 γ).map fun _ => e').sum = (convexMeasureDef_462 γ).length * e' := by simp
    rw [hs] at h1 h2
    rw [core_arithmetic_prop_lem_2620 γ]
    exact ⟨h1, h2⟩
  let f : ν → ℝ := fun γ => ((convexMeasureDef_462 γ).length : ℝ) * e' + 20 * N * (e' / N)
  obtain ⟨h_step_hyp_48210, h_step_hyp_568⟩ := MatrixLinearNs2830.artin_galois_prop_of_log_card_lem_14 w nm hnm hN1 h_step_hyp_8764 f sc.ω hω
    (R₀ := 2 * (N * (G' + 2)))
    (B₀ := N * G' + w.artinGaloisDef_1328 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
    (e₀ := e') (e₁ := sc.e / 4) (S := N * (2 * (N * (G' + 2)) + 2))
    (fun γ _ => h_eq_hyp_8354 γ) (fun γ _ => (hinner γ).1) (by nlinarith) h_step_hyp_49162 he'0 h_le_hyp_5002 (by positivity) rfl h_step_hyp_7720
  have h_le_hyp_11598 : 20 * (N : ℝ) * (e' / N) = 20 * e' := by field_simp
  have h_step_hyp_41832 : (nm.map f).sum =
      (nm.map fun γ => ((convexMeasureDef_462 γ).length : ℝ)).sum * e' + nm.length * (20 * N * (e' / N)) :=
    artin_galois_eq_lem_9618 nm _ e' _
  have h_step_hyp_12108 : (nm.map fun γ => ((convexMeasureDef_462 γ).length : ℝ)).sum * e' ≤ N * e' :=
    mul_le_mul_of_nonneg_right hsum he'0.le
  have h_step_hyp_3144 : (nm.length : ℝ) * e' ≤ N * e' := mul_le_mul_of_nonneg_right h_le_hyp_13134 he'0.le
  have hNe : 0 ≤ (N : ℝ) * e' := by positivity
  have hq : (nm.length : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 := by
    calc _ ≤ (N : ℝ) * (sc.e / (4 * N)) := mul_le_mul_of_nonneg_right h_le_hyp_13134 (by positivity)
      _ = sc.e / 4 := by field_simp
  refine ⟨h_mem_hyp_2514, ?_, ?_⟩
  · rw [hout]
    refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono w h_step_hyp_48210 (by linarith) h_step_hyp_37154 ?_
    rw [h_step_hyp_41832, h_le_hyp_11598]
    nlinarith
  have h_step_hyp_38256 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 (ω := sc.ω) (Finset.univ : Finset injSumDef_2) (fun _ => e')
    (fun i P => ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n),
      w.ConvexMeasureNs1418 P sc.n sc.τ E (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem i.1.2) (X i.1.1 o)) →
        dist (w.zmodZmodDef P ((J i).Y (X i.1.1))) (w.combinatoricsGraphDef_32.cone_2 P sc.n (a i.1) E) ≤ e')
    fun i _ => (J i).names (X i.1.1) (hX _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← h_step_hyp_57466] at h_step_hyp_38256
  have h_eq_hyp_4154 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 (ω := sc.ω) nm.toFinset (fun _ => sc.e / (4 * N))
    (fun γ P => dist (w.zmodZmodDef P (h_step_hyp_8764 γ)) (((convexMeasureDef_462 γ).map fun τ' => w.zmodZmodDef P (y γ τ')).foldr (· ⊞₂ ·) 0) ≤
      2 * ((convexMeasureDef_462 γ).length * e') + 20 * N * (e' / N) + sc.e / (4 * N))
    fun γ _ => (hinner γ).2
  simp only [Finset.sum_const, nsmul_eq_mul] at h_eq_hyp_4154
  have h_card_le_hyp_112 : (nm.toFinset.card : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast List.toFinset_card_le nm) (by positivity)) hq
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := sc.ω)
    (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) h_step_hyp_38256 h_eq_hyp_4154) h_step_hyp_568) (by linarith) ?_
  rintro P _ ⟨⟨hn, hi⟩, hm⟩ E hE
  have h_eq_hyp_4118 : ∀ i, MatrixLinearNs1134 (E i) := fun i => AnalyticZeroFree.convex_measure_prop_of_zmod_lem_218 (by convert hE.1) i
  let c : ν → (L ≃ₐ[ℚ] L) → (w.A.res P).M.F := fun γ τ' =>
    if (γ, τ') ∈ injSumDef_2 then w.combinatoricsGraphDef_32.cone_2 P sc.n (a (γ, τ')) (E (γ, τ')) else 0
  have hcin : ∀ γ, (core_arithmetic_prop_lem_1546 Finset.univ (c γ)) = ((convexMeasureDef_462 γ).map (c γ)).foldr (· ⊞₂ ·) 0 := by
    intro γ
    show ((Finset.univ.toList.map (c γ)).foldr (· ⊞₂ ·) 0) = _
    exact artin_galois_eq_lem_10056 _ _ _ fun τ' _ h => if_neg (by simpa using h)
  have h_step_hyp_48800 : (core_arithmetic_prop_lem_1546 Finset.univ fun γ => ((convexMeasureDef_462 γ).map (c γ)).foldr (· ⊞₂ ·) 0) =
      (nm.map fun γ => ((convexMeasureDef_462 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0 := by
    show ((Finset.univ.toList.map _).foldr (· ⊞₂ ·) 0) = _
    exact artin_galois_eq_lem_10056 _ _ _ fun γ _ hγ => by rw [h_step_hyp_35450 γ (by simpa using hγ)]; rfl
  have core_arithmetic_mem_lem_832 := MatrixLinearNs2830.artin_galois_mem_of_prime_zmod_lem w P sc.n a hs E (by convert hE.1) injSumDef_2 ha0
  have hcone : (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E i)) =
      (nm.map fun γ => ((convexMeasureDef_462 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0 := by
    rw [← h_step_hyp_48800, ← core_arithmetic_mem_lem_832]
    congr 1
    funext γ
    rw [← hcin γ]
    rfl
  rw [hout]
  suffices h_step_hyp_36980 : dist (w.zmodZmodDef P ((nm.map h_step_hyp_8764).foldr (· ⊞₂ ·) 0))
      ((nm.map fun γ => ((convexMeasureDef_462 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤ sc.e by
    calc _ = dist (w.zmodZmodDef P ((nm.map h_step_hyp_8764).foldr (· ⊞₂ ·) 0))
          ((nm.map fun γ => ((convexMeasureDef_462 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) := by
          congr 1
      _ ≤ sc.e := h_step_hyp_36980
  have h_step_hyp_35156 : ∀ γ τ', ∀ hl : (γ, τ') ∈ injSumDef_2,
      dist (w.zmodZmodDef P ((J ⟨(γ, τ'), hl⟩).Y (X γ))) (w.combinatoricsGraphDef_32.cone_2 P sc.n (a (γ, τ')) (E (γ, τ'))) ≤ e' := by
    intro γ τ' hl
    refine hn ⟨(γ, τ'), hl⟩ (Finset.mem_univ _) (E (γ, τ')) ⟨h_eq_hyp_4118 (γ, τ'), ?_⟩
    have h1 := hE.2 γ τ'
    convert h1 using 4 with o
    exact congrArg (w.matrix_linear_exists_lem_470 P sc.n) (w.artin_galois_eq_lem_4820 τ' (X γ) o)
  have h_abs_hyp_36 : ∀ γ ∈ nm, ∀ τ' ∈ convexMeasureDef_462 γ, dist (w.zmodZmodDef P (y γ τ')) (c γ τ') ≤ e' := by
    intro γ _ τ' hτ'
    have hl := h_mem_hyp_3720 γ τ' hτ'
    have hy : y γ τ' = (J ⟨(γ, τ'), hl⟩).Y (X γ) := dif_pos hl
    have hc : c γ τ' = w.combinatoricsGraphDef_32.cone_2 P sc.n (a (γ, τ')) (E (γ, τ')) := if_pos hl
    rw [hy, hc]
    exact h_step_hyp_35156 γ τ' hl
  have hB : dist ((nm.map fun γ => ((convexMeasureDef_462 γ).map fun τ' => w.zmodZmodDef P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0)
      ((nm.map fun γ => ((convexMeasureDef_462 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤
      (nm.map fun γ => ((convexMeasureDef_462 γ).length : ℝ)).sum * e' + nm.length * 0 := by
    rw [← artin_galois_eq_lem_9618]
    refine (artin_galois_le_lem_2920 _ _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    refine (artin_galois_le_lem_2920 _ _ _).trans ?_
    calc ((convexMeasureDef_462 γ).map fun τ' => dist (w.zmodZmodDef P (y γ τ')) (c γ τ')).sum ≤ ((convexMeasureDef_462 γ).map fun _ => e').sum :=
          List.sum_le_sum fun τ' hτ' => h_abs_hyp_36 γ hγ τ' hτ'
      _ = ((convexMeasureDef_462 γ).length : ℝ) * e' + 0 := by simp
  have hA : dist ((nm.map fun γ => w.zmodZmodDef P (h_step_hyp_8764 γ)).foldr (· ⊞₂ ·) 0)
      ((nm.map fun γ => ((convexMeasureDef_462 γ).map fun τ' => w.zmodZmodDef P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤
      (nm.map fun γ => ((convexMeasureDef_462 γ).length : ℝ)).sum * (2 * e') + nm.length * (20 * e' + sc.e / (4 * N)) := by
    rw [← artin_galois_eq_lem_9618]
    refine (artin_galois_le_lem_2920 _ _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    have := hi γ (List.mem_toFinset.2 hγ)
    rw [h_le_hyp_11598] at this
    linarith
  calc _ ≤ _ := dist_triangle4 _ ((nm.map fun γ => w.zmodZmodDef P (h_step_hyp_8764 γ)).foldr (· ⊞₂ ·) 0)
        ((nm.map fun γ => ((convexMeasureDef_462 γ).map fun τ' => w.zmodZmodDef P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) _
    _ ≤ (2 * (nm.map f).sum + 20 * N * e' + sc.e / 4) +
        ((nm.map fun γ => ((convexMeasureDef_462 γ).length : ℝ)).sum * (2 * e') + nm.length * (20 * e' + sc.e / (4 * N))) +
        ((nm.map fun γ => ((convexMeasureDef_462 γ).length : ℝ)).sum * e' + nm.length * 0) := add_le_add (add_le_add hm hA) hB
    _ ≤ sc.e := by
        rw [h_step_hyp_41832, h_le_hyp_11598]
        nlinarith

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
