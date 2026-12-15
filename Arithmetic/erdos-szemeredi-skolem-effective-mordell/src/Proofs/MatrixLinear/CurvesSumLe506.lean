module
public import Proofs.ArtinGalois.CurvesArtinGalois2054Part2
import Proofs.CombinatoricsGraph.CurvesMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Finset

namespace MatrixLinearNs1678
variable {F : Type} [Field F]
lemma sum_le_lem_506 (h_step_hyp_30772 : IsPolynomialRingsLePred138) {G G' : ℕ → ℕ} (h_step_hyp_58680 : Lift G G') (g k c : ℕ) (hc : c ≤ g) :
    let k' := 2 ^ c * (k + 1) - 1
    let D₀ := G (g + k')
    let D₁ := G (g + D₀)
    let g'' := D₁.factorial ^ 2 + (g + 1) * (D₁ + 1) + 2 * g +
      D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)
    let idealNormIdealDiscrDef_2 := G g''
    2 ^ idealNormIdealDiscrDef_2 * (4 * D₁).factorial ^ idealNormIdealDiscrDef_2 ≤ 2 ^ G' (g + k) ∧
      (3 * g + 3) * ((G g + 2 * g + 2) * (4 * D₁ + 2) + (D₁ ^ 2 + 1) ^ g) + g ^ 2 + 2 ≤ G' (g + k) ∧
      artinGaloisDef_1062^[4] (G g + 1) * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) ≤ G' (g + k) ∧
      G (g + D₁) + 2 * g + 1 ≤ G' (g + k) ∧
      D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) + g * (g + 1) + 2 ≤ G' (g + k) ∧
      G g ≤ G' g := by
  intro k' D₀ D₁ g'' idealNormIdealDiscrDef_2
  obtain ⟨hlt, -, -, hmono, core_arithmetic_exists_lem_630, h_eq_hyp_32, -⟩ := h_step_hyp_30772 G h_step_hyp_58680.1
  set b := g + k
  have up : ∀ {x i j}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have add' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b := fun hx hy => (core_arithmetic_exists_lem_630 _ b _ _ hx hy).1
  have mul' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x * y ≤ G^[i + 1] b := fun hx hy => (core_arithmetic_exists_lem_630 _ b _ _ hx hy).2.1
  have pow' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x ^ y ≤ G^[i + 1] b :=
    fun hx hy => (core_arithmetic_exists_lem_630 _ b _ _ hx hy).2.2.1
  have core_arithmetic_eq_lem_9458 : ∀ {x i}, x ≤ G^[i] b → 2 ^ x ≤ G^[i + 1] b := fun hx => (core_arithmetic_exists_lem_630 _ b _ _ hx hx).2.2.2.1
  have h_step_hyp_21972 : ∀ {x i}, x ≤ G^[i] b → x.factorial ≤ G^[i + 1] b := fun hx => (core_arithmetic_exists_lem_630 _ b _ _ hx hx).2.2.2.2.1
  have app' : ∀ {x i}, x ≤ G^[i] b → G x ≤ G^[i + 1] b := fun hx => (core_arithmetic_exists_lem_630 _ b _ _ hx hx).2.2.2.2.2
  have hG' : ∀ i ≤ 99, ∀ x ≤ G^[i] b, x ≤ G' b := fun i hi x hx => (up hx hi).trans (h_step_hyp_58680.2 b)
  have hg : g ≤ G^[0] b := by simp [b]
  have h_step_hyp_47216 : ∀ n ≤ 10 ^ 9, n ≤ G^[3] b := fun n hn => hn.trans (h_eq_hyp_32 b)
  have hg3 : g ≤ G^[3] b := up hg (by norm_num)
  have hc0 : c ≤ G^[0] b := hc.trans hg
  have schemes_curves_mem_lem_272 : k + 1 ≤ G^[1] b := by simp only [Function.iterate_one]; have := hlt b; omega
  have hk' : k' ≤ G^[2] b := (Nat.sub_le _ _).trans (mul' (core_arithmetic_eq_lem_9458 hc0) schemes_curves_mem_lem_272)
  have h_le_hyp_8430 : g + k' ≤ G^[3] b := add' (up hg (by norm_num)) hk'
  have h_eq_hyp_3386 : D₀ ≤ G^[4] b := app' h_le_hyp_8430
  have h_le_hyp_3566 : g + D₀ ≤ G^[5] b := add' (up hg (by norm_num)) h_eq_hyp_3386
  have h_le_hyp_11480 : D₁ ≤ G^[6] b := app' h_le_hyp_3566
  have h_lt_hyp_2168 : ∀ n ≤ 10 ^ 9, n ≤ G^[6] b := fun n hn => up (h_step_hyp_47216 n hn) (by norm_num)
  have h_le_hyp_6990 : g ≤ G^[6] b := up hg (by norm_num)
  have hL : 4 * D₁ ≤ G^[7] b := mul' (h_lt_hyp_2168 4 (by norm_num)) h_le_hyp_11480
  have hL2 : 4 * D₁ + 2 ≤ G^[8] b := add' hL (up (h_lt_hyp_2168 2 (by norm_num)) (by norm_num))
  have val_fld_5668 : 4 * D₁ + 1 ≤ G^[8] b := add' hL (up (h_lt_hyp_2168 1 (by norm_num)) (by norm_num))
  have h_step_hyp_39566 : (4 * D₁).factorial ≤ G^[8] b := h_step_hyp_21972 hL
  have h_le_hyp_13268 : D₁.factorial ≤ G^[7] b := h_step_hyp_21972 h_le_hyp_11480
  have h_le_hyp_1324 : D₁.factorial ^ 2 ≤ G^[8] b := pow' h_le_hyp_13268 (up (h_lt_hyp_2168 2 (by norm_num)) (by norm_num))
  have h_step_hyp_24724 : G (g + D₁) ≤ G^[8] b := app' (add' h_le_hyp_6990 h_le_hyp_11480)
  have h_le_hyp_304 : D₁ ^ 2 ≤ G^[7] b := pow' h_le_hyp_11480 (h_lt_hyp_2168 2 (by norm_num))
  have h_le_hyp_9358 : D₁ ^ 2 + 1 ≤ G^[8] b := add' h_le_hyp_304 (up (h_lt_hyp_2168 1 (by norm_num)) (by norm_num))
  have h_step_hyp_1412 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ G^[11] b :=
    mul' (up h_le_hyp_1324 (by norm_num)) (add' (up h_step_hyp_24724 (by norm_num)) (mul' h_le_hyp_9358 (up hg (by norm_num))))
  have hcard : (g + 1) * (D₁ + 1) ≤ G^[8] b :=
    mul' (add' h_le_hyp_6990 (h_lt_hyp_2168 1 (by norm_num))) (add' h_le_hyp_11480 (h_lt_hyp_2168 1 (by norm_num)))
  have h2g : 2 * g ≤ G^[4] b := mul' (h_step_hyp_47216 2 (by norm_num)) hg3
  have h_step_hyp_62804 : g'' ≤ G^[14] b :=
    add' (add' (add' (up h_le_hyp_1324 (by norm_num)) (up hcard (by norm_num))) (up h2g (by norm_num))) (up h_step_hyp_1412 (by norm_num))
  have h_log_ne_zero_hyp : idealNormIdealDiscrDef_2 ≤ G^[15] b := app' h_step_hyp_62804
  have hN : 2 ^ idealNormIdealDiscrDef_2 * (4 * D₁).factorial ^ idealNormIdealDiscrDef_2 ≤ G^[17] b := mul' (up (core_arithmetic_eq_lem_9458 h_log_ne_zero_hyp) le_rfl) (pow' (up h_step_hyp_39566 (by norm_num)) h_log_ne_zero_hyp)
  have h_le_hyp_724 : G g ≤ G^[1] b := app' hg
  refine ⟨?_, hG' 13 (by norm_num) _ ?_, hG' 21 (by norm_num) _ ?_, hG' 10 (by norm_num) _ ?_,
    hG' 13 (by norm_num) _ ?_, ?_⟩
  · calc _ ≤ G^[17] b := hN
      _ ≤ 2 ^ G^[17] b := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ G' b := Nat.pow_le_pow_right (by norm_num) (hG' 17 (by norm_num) _ le_rfl)
  · have h3g : 3 * g + 3 ≤ G^[5] b := add' (mul' (h_step_hyp_47216 3 (by norm_num)) hg3) (up (h_step_hyp_47216 3 (by norm_num)) (by norm_num))
    have hA : G g + 2 * g + 2 ≤ G^[6] b :=
      add' (add' (up h_le_hyp_724 (by norm_num)) h2g) (up (h_step_hyp_47216 2 (by norm_num)) (by norm_num))
    have hB : (G g + 2 * g + 2) * (4 * D₁ + 2) ≤ G^[9] b := mul' (up hA (by norm_num)) hL2
    have hC : (D₁ ^ 2 + 1) ^ g ≤ G^[9] b := pow' h_le_hyp_9358 (up hg (by norm_num))
    have h_le_hyp_9642 : g ^ 2 ≤ G^[4] b := pow' hg3 (h_step_hyp_47216 2 (by norm_num))
    exact add' (add' (mul' (up h3g (by norm_num)) (add' hB hC)) (up h_le_hyp_9642 (by norm_num)))
      (up (h_step_hyp_47216 2 (by norm_num)) (by norm_num))
  · have hrs : ∀ {x i}, 3 ≤ i → x ≤ G^[i] b → artinGaloisDef_1062 x ≤ G^[i + 3] b := by
      intro x i hi hx
      unfold artinGaloisDef_1062
      have h1 : x + 1 ≤ G^[i + 1] b := add' hx (up (h_step_hyp_47216 1 (by norm_num)) hi)
      have h4 : 4 * (x + 1) ≤ G^[i + 2] b := mul' (up (h_step_hyp_47216 4 (by norm_num)) (by omega)) h1
      exact pow' h4 (up (h_step_hyp_47216 4 (by norm_num)) (by omega))
    have hx0 : G g + 1 ≤ G^[4] b := add' (up h_le_hyp_724 (by norm_num)) (h_step_hyp_47216 1 (by norm_num))
    have r1 : artinGaloisDef_1062 (G g + 1) ≤ G^[7] b := hrs (by norm_num) hx0
    have r2 : artinGaloisDef_1062 (artinGaloisDef_1062 (G g + 1)) ≤ G^[10] b := hrs (by norm_num) r1
    have matrix_linear_le_lem_238 : artinGaloisDef_1062 (artinGaloisDef_1062 (artinGaloisDef_1062 (G g + 1))) ≤ G^[13] b := hrs (by norm_num) r2
    have matrix_linear_le_lem_1950 : artinGaloisDef_1062 (artinGaloisDef_1062 (artinGaloisDef_1062 (artinGaloisDef_1062 (G g + 1)))) ≤ G^[16] b :=
      hrs (by norm_num) matrix_linear_le_lem_238
    have hR : artinGaloisDef_1062^[4] (G g + 1) ≤ G^[16] b := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
      exact matrix_linear_le_lem_1950
    have hE : G g + 4 * D₁ + 2 ≤ G^[16] b := up
      (add' (add' (up h_le_hyp_724 (by norm_num)) (up hL (by norm_num))) (up (h_step_hyp_47216 2 (by norm_num)) (by norm_num)) :
        G g + 4 * D₁ + 2 ≤ G^[9] b) (by norm_num)
    have h_mem_hyp_3158 : 4 * D₁ + 1 ≤ G^[16] b := up val_fld_5668 (by norm_num)
    have hP1 : artinGaloisDef_1062^[4] (G g + 1) * (4 * D₁ + 1) ≤ G^[17] b := mul' hR h_mem_hyp_3158
    exact up (mul' hP1 (up hE (by norm_num) : G g + 4 * D₁ + 2 ≤ G^[17] b)) (by norm_num)
  · exact add' (add' (up h_step_hyp_24724 (by norm_num)) (up h2g (by norm_num))) (up (h_step_hyp_47216 1 (by norm_num)) (by norm_num))
  · have h_mem_hyp_16 : g * D₁ ^ 2 ≤ G^[8] b := mul' (up hg (by norm_num)) h_le_hyp_304
    have hC : (D₁ ^ 2 + 1) ^ g ≤ G^[9] b := pow' h_le_hyp_9358 (up hg (by norm_num))
    have core_arithmetic_prop_lem_2620 : 1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g ≤ G^[10] b :=
      add' (add' (up (h_step_hyp_47216 1 (by norm_num)) (by norm_num)) h_mem_hyp_16) hC
    have hgg : g * (g + 1) ≤ G^[5] b := mul' (up hg3 (by norm_num)) (add' hg3 (h_step_hyp_47216 1 (by norm_num)))
    exact add' (add' (mul' (up h_le_hyp_1324 (by norm_num)) core_arithmetic_prop_lem_2620) (up hgg (by norm_num)))
      (up (h_step_hyp_47216 2 (by norm_num)) (by norm_num))
  · have h1 : G g ≤ G^[99] g := by
      have := hmono 1 99 g g (by norm_num) le_rfl
      simpa using this
    exact h1.trans (h_step_hyp_58680.2 g)

lemma matrix_linear_ne_zero_lem_862 {k K ι : Type} [Field k] [Field K] [Algebra k K] (h_le_hyp_5934 : LinIndepMatrixDetStruct6) (𝓑 : CombinatoricsGraphNs10 k K)
    [DecidableEq ι] (P : MatrixLinearDefsNs2 𝓑.D ι) {i l : ι} (artin_galois_eq_lem_4524 : i ≠ l) : P.x i 𝓑.t - P.x l 𝓑.t ≠ 0 := by
  have hli : LinearIndependent k ![(1 : K), 𝓑.t] := by
    rw [LinearIndependent.pair_iff]
    intro s c h
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, add_zero, Algebra.smul_def, mul_one, map_eq_zero_iff _ (algebraMap k K).injective] at h
      exact ⟨h, rfl⟩
    · exfalso
      apply 𝓑.transcendental
      have ht : 𝓑.t = algebraMap k K (-s / c) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
        rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (algebraMap k K)).2 hc)]
        linear_combination h
      rw [ht]
      exact isAlgebraic_algebraMap _
  let e : Fin 2 ↪ ι := ⟨![i, l], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  have diff_det_eq_of_matrix_lem_6 := h_le_hyp_5934 k K 𝓑.D ι (Fin 2) P e ![1, 𝓑.t] hli
  rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
  change P.x i 1 * P.x l 𝓑.t - P.x i 𝓑.t * P.x l 1 ≠ 0 at diff_det_eq_of_matrix_lem_6
  rw [map_one, map_one, one_mul, mul_one] at diff_det_eq_of_matrix_lem_6
  intro h
  apply diff_det_eq_of_matrix_lem_6
  linear_combination -h

lemma matrix_det_ne_zero_lem_20 {k K M : Type} [Field k] [Field K] [Algebra k K] (h_le_hyp_5934 : LinIndepMatrixDetStruct6) (h_mem_hyp_3848 : LinIndepSubmoduleBijStruct)
    [CharZero k] (𝓑 : CombinatoricsGraphNs10 k K) [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M) :
    (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)).det ≠ 0 := by
  have h := h_le_hyp_5934 k K 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M) 𝓑.WittSubspaceNs16 P (j.trans ⟨Sum.inr, Sum.inr_injective⟩) 𝓑.s
    (h_mem_hyp_3848 k K 𝓑).1
  rw [← Matrix.det_transpose]
  exact h

lemma card_le_lem_618 {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K}
    (MatrixLinearNs1132 : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (sum_eq_lem_1310 : CoreArithmeticNs62 MatrixLinearNs1132.L F) (D₀ D₁ g : ℕ) (hg : Fintype.card 𝓑.WittSubspaceNs16 ≤ g) :
    (mvpolyPolyDef_1290 MatrixLinearNs1132 sum_eq_lem_1310 D₀ D₁).card ≤ (g + 1) * (D₁ + 1) := by
  classical
  unfold mvpolyPolyDef_1290
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
  exact Nat.mul_le_mul (by omega) (by omega)

omit [Field F] in
lemma card_supp_le_of_mvpoly_poly_lem_48 {R A : Type} [CommSemiring R] [Fintype A] {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) : H.support.card ≤ (d + 1) ^ Fintype.card A := by
  classical
  have hle : ∀ β ∈ H.support, ∀ a, β a ≤ d := by
    intro β hβ a
    have IsPolyCoeffNatDegLePred6 : ∑ i ∈ β.support, β i = d := by
      have := hH (MvPolynomial.mem_support_iff.1 hβ)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    by_cases ha : a ∈ β.support
    · rw [← IsPolyCoeffNatDegLePred6]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) ha
    · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
  let f : (A →₀ ℕ) → A → Fin (d + 1) := fun β a => ⟨min (β a) d, by omega⟩
  have hinj : Set.InjOn f H.support := by
    intro β hβ β' hβ' he
    ext a
    have := congr_arg (fun g => (g a : ℕ)) he
    simp only [f] at this
    rwa [min_eq_left (hle β hβ a), min_eq_left (hle β' hβ' a)] at this
  calc H.support.card ≤ (Finset.univ : Finset (A → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (d + 1) ^ Fintype.card A := by simp

lemma mvpoly_poly_card_prop_lem (h_step_hyp_44342 : CombinatoricsGraphNs518) {K L A τ : Type} [Field K] [Algebra F K] [Field L] [Algebra F L]
    [Fintype A] (x : K →ₐ[F] L) (s : A → K) (IsDiffOnDiffNormMemPred : MvPolynomial A F) {d : ℕ} (hH : IsDiffOnDiffNormMemPred.IsHomogeneous d)
    (W : τ → L) (schemesCurvesDef_504 : A → τ) (core_arithmetic_eq_lem_12256 : (A →₀ ℕ) → τ) (hs : ∀ a, W (schemesCurvesDef_504 a) = x (s a))
    (hc : ∀ β ∈ IsDiffOnDiffNormMemPred.support, W (core_arithmetic_eq_lem_12256 β) = x (algebraMap F K (IsDiffOnDiffNormMemPred.coeff β))) (p : ℕ) :
    QuotOfSize (p * (1 + Fintype.card A * d + (d + 1) ^ Fintype.card A)) W (x (MvPolynomial.aeval s IsDiffOnDiffNormMemPred) ^ p) := by
  classical
  set g₀ := 1 + Fintype.card A * d + (d + 1) ^ Fintype.card A
  let term : (A →₀ ℕ) → MvPolynomial τ ℤ := fun β =>
    MvPolynomial.X (core_arithmetic_eq_lem_12256 β) * ∏ a ∈ β.support, MvPolynomial.X (schemesCurvesDef_504 a) ^ β a
  let P0 : MvPolynomial τ ℤ := ∑ β ∈ IsDiffOnDiffNormMemPred.support, term β
  have hmono : ∀ {g g' : ℕ} {Q : MvPolynomial τ ℤ}, g ≤ g' → Bounded2 g Q → Bounded2 g' Q :=
    fun hg hQ => (h_step_hyp_44342 τ τ _ _ _ 0).1 hg hQ
  have hX : ∀ i, Bounded2 1 (MvPolynomial.X i : MvPolynomial τ ℤ) := (h_step_hyp_44342 τ τ 0 0 0 0).2.2.1
  have h_abs_hyp_36 : ∀ β ∈ IsDiffOnDiffNormMemPred.support, Bounded2 (1 + Fintype.card A * d) (term β) := by
    intro β hβ
    have h_eq_hyp_6626 : ∀ a, β a ≤ d := by
      intro a
      have IsPolyCoeffNatDegLePred6 : ∑ i ∈ β.support, β i = d := by
        have := hH (MvPolynomial.mem_support_iff.1 hβ)
        simpa [Finsupp.weight_apply, Finsupp.sum] using this
      by_cases ha : a ∈ β.support
      · rw [← IsPolyCoeffNatDegLePred6]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) ha
      · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
    have deriv_coeff_nat_deg_le_lem_6 : ∀ a ∈ β.support, Bounded2 d (MvPolynomial.X (schemesCurvesDef_504 a) ^ β a : MvPolynomial τ ℤ) := by
      intro a _
      have := (h_step_hyp_44342 τ τ 1 0 (MvPolynomial.X (schemesCurvesDef_504 a)) 0).2.2.2.2.2.2.2.1 (hX _) (β a)
      exact hmono (by simpa using h_eq_hyp_6626 a) this
    have mvpoly_poly_tot_deg_le_lem_206 := ((h_step_hyp_44342 τ A d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 β.support
      (fun a => MvPolynomial.X (schemesCurvesDef_504 a) ^ β a) deriv_coeff_nat_deg_le_lem_6).2
    have hcard : β.support.card * d ≤ Fintype.card A * d := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    exact (h_step_hyp_44342 τ τ 1 (Fintype.card A * d) (MvPolynomial.X (core_arithmetic_eq_lem_12256 β)) _).2.2.2.2.2.2.1 (hX _) (hmono hcard mvpoly_poly_tot_deg_le_lem_206)
  have hP0 : Bounded2 g₀ P0 := by
    have h := ((h_step_hyp_44342 τ (A →₀ ℕ) (1 + Fintype.card A * d) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 IsDiffOnDiffNormMemPred.support term
      h_abs_hyp_36).1
    exact hmono (by have := card_supp_le_of_mvpoly_poly_lem_48 hH; omega) h
  refine ⟨P0 ^ p, 1, (h_step_hyp_44342 τ τ g₀ 0 P0 0).2.2.2.2.2.2.2.1 hP0 p, ?_, by simp, ?_⟩
  · have := (h_step_hyp_44342 τ τ (p * g₀) 0 0 0).2.2.2.1 1 (by
      have : 1 ≤ 2 ^ (p * g₀) := Nat.one_le_two_pow
      simpa using this)
    simpa using this
  · rw [map_one, one_mul, map_pow]
    congr 1
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
    simp only [P0, term, map_sum, map_mul, map_prod, map_pow, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [hc β hβ]
    simp only [hs]


lemma mvpoly_poly_supp_exists_lem_4 (hV : SchemesCurvesNs258) {K : Type} [NumberField F] [Field K] [Algebra F K] (O : points_2 F K)
    {A : Type} (v : A → K) (core_arithmetic_eq_lem_15176 : ∀ a, v a ∈ O.1) (H : MvPolynomial A F) :
    MvPolynomial.aeval v H ∈ O.1 ∧
      value_2 O (MvPolynomial.aeval v H) = MvPolynomial.aeval (fun a => value_2 O (v a)) H := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact ⟨O.2.1 c, by simpa using hc c⟩
  | add p r hp hr =>
    have e := hφ (⟨_, hp.1⟩ + ⟨_, hr.1⟩)
    rw [map_add, hφ, hφ] at e
    refine ⟨by rw [map_add]; exact add_mem hp.1 hr.1, ?_⟩
    rw [map_add, map_add, ← hp.2, ← hr.2, e]; rfl
  | mul_X p a hp =>
    have e := hφ (⟨_, hp.1⟩ * ⟨_, core_arithmetic_eq_lem_15176 a⟩)
    rw [map_mul, hφ, hφ] at e
    refine ⟨by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp.1 (core_arithmetic_eq_lem_15176 a), ?_⟩
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← hp.2, e]; rfl

lemma artin_galois_eq_zero_lem_8 {L : Type} [Field L] (z : CoreArithmeticNs62 L F) {a : L} (ha : a ∈ z.A) (n : ℕ) :
    z.val (a ^ n) = z.val a ^ n := by
  have han : a ^ n ∈ z.A := z.A.pow_mem ha n
  simp only [CoreArithmeticNs62.val, ha, han, ↓reduceDIte]
  rw [← map_pow]; rfl

lemma mvpoly_poly_eq_lem_350 {R A : Type} [CommRing R] (v : A → R) {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    mvpolyPolyDerivDef_50 (fun _ : Unit => v) H = MvPolynomial.C (MvPolynomial.aeval v H) * MvPolynomial.X () ^ d := by
  unfold mvpolyPolyDerivDef_50
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  conv_lhs => rw [MvPolynomial.as_sum H]
  conv_rhs => rw [MvPolynomial.as_sum H]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hd : ∑ i ∈ β.support, β i = d := by
    have := hH (MvPolynomial.mem_support_iff.1 hβ)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd, MvPolynomial.algebraMap_eq,
    ← map_pow, ← map_prod]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, map_mul]
  ring

lemma mvpoly_poly_coeff_eq_lem_186 {R A : Type} [CommRing R] (v : A → R) {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    (mvpolyPolyDerivDef_50 (fun _ : Unit => v) H).coeff (Finsupp.single () d) = MvPolynomial.aeval v H := by
  rw [mvpoly_poly_eq_lem_350 v hH, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
  simp


lemma mvpoly_poly_eq_lem_896 (hV : SchemesCurvesNs258) {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K}
    {q : 𝓑.WittSubspaceNs16 → points_2 F K} {M : Type} [DecidableEq M] {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)} {z : CoreArithmeticNs62 P.L F}
    {x : M → points_2 F K} (hz : ArtinGaloisStruct94 P z (Sum.elim q x)) (i : M) (hs : ∀ a, 𝓑.s a ∈ (x i).1)
    (IsDiffOnDiffNormMemPred : MvPolynomial 𝓑.WittSubspaceNs16 F) (p : ℕ) :
    z.val (P.x (.inr i) (MvPolynomial.aeval 𝓑.s IsDiffOnDiffNormMemPred) ^ p) =
      MvPolynomial.aeval (fun a => z.val (suppCoeffDef P (.inr i) a)) IsDiffOnDiffNormMemPred ^ p := by
  obtain ⟨hmem, zmodDef_48⟩ := mvpoly_poly_supp_exists_lem_4 hV (x i) 𝓑.s hs IsDiffOnDiffNormMemPred
  have h1 := hz.mem (.inr i) _ hmem
  have core_arithmetic_eq_lem_15176 : ∀ a, z.val (suppCoeffDef P (.inr i) a) = value_2 (x i) (𝓑.s a) := fun a => (hz.mem (.inr i) _ (hs a)).2
  rw [artin_galois_eq_zero_lem_8 z h1.1, h1.2]
  simp only [Sum.elim_inr] at zmodDef_48 ⊢
  rw [zmodDef_48]
  simp_rw [core_arithmetic_eq_lem_15176]

lemma matrix_linear_prop_of_mvpoly_poly_lem_60 (hV : SchemesCurvesNs258) {K : Type} [NumberField F] [Field K] [Algebra F K]
    {𝓑 : CombinatoricsGraphNs10 F K} {q : 𝓑.WittSubspaceNs16 → points_2 F K} {M : Type} [DecidableEq M] {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)}
    {z : CoreArithmeticNs62 P.L F} {x : M → points_2 F K} (hz : ArtinGaloisStruct94 P z (Sum.elim q x)) (i : M)
    (hs : ∀ a, 𝓑.s a ∈ (x i).1) (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    {IsDiffOnDiffNormMemPred : MvPolynomial 𝓑.WittSubspaceNs16 F} {d : ℕ} (hH : IsDiffOnDiffNormMemPred.IsHomogeneous d) (hc : ∀ β, w (IsDiffOnDiffNormMemPred.coeff β) ≤ 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (core_arithmetic_eq_lem_15176 : ∀ a, w (z.val (suppCoeffDef P (.inr i) a)) ≤ μ) (p : ℕ) :
    w (z.val (P.x (.inr i) (MvPolynomial.aeval 𝓑.s IsDiffOnDiffNormMemPred) ^ p)) ≤ μ ^ (d * p) := by
  rw [mvpoly_poly_eq_lem_896 hV hz i hs IsDiffOnDiffNormMemPred p, map_pow, pow_mul]
  exact pow_le_pow_left₀ (w.nonneg _) (mvpoly_poly_le_lem_276 w hna hH hc hμ core_arithmetic_eq_lem_15176) p

lemma mvpoly_poly_le_lem_270 [CharZero F] {L : ℕ} {A : Type} (w : AbsoluteValue F ℝ) (S : IsSubadditiveTensorNorm F Unit L)
    (μ ν θ : ℝ) (hS : ∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ ^ α i) * ν ^ ρ)
    {IsDiffOnDiffNormMemPred : MvPolynomial A F} {d p : ℕ} (hH : IsDiffOnDiffNormMemPred.IsHomogeneous d) (v : A → F) {ρ : ℝ} {l : ℕ}
    (h_step_hyp_49282 : ∀ β : Unit →₀ ℕ, (mvpolyPolyDerivDef_50 (fun _ : Unit => v) (IsDiffOnDiffNormMemPred ^ p)).coeff β ∈
      S.V (β.sum fun i k => k • Pi.single i 1) ρ l) :
    w (MvPolynomial.aeval v IsDiffOnDiffNormMemPred ^ p) ≤ θ ^ l * μ ^ (d * p) * ν ^ ρ := by
  have hHp : (IsDiffOnDiffNormMemPred ^ p).IsHomogeneous (d * p) := by
    simpa [mul_comm] using hH.pow p
  have h := (hS _ _ _ _).1 (h_step_hyp_49282 (Finsupp.single () (d * p)))
  rw [mvpoly_poly_coeff_eq_lem_186 v hHp, map_pow] at h
  have hw : ((Finsupp.single () (d * p)).sum fun i k => k • (Pi.single i 1 : Unit → ℤ)) =
      fun _ => ((d * p : ℕ) : ℤ) := by
    rw [Finsupp.sum_single_index (by simp)]; ext u; simp
  rw [hw] at h
  simpa only [Finset.univ_unique, Finset.prod_singleton, zpow_natCast] using h

lemma log_height_le_lem_16 [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

lemma log_height_log_eq_zero_lem [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

lemma poly_prop_of_coeff_nat_deg_lem {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (p : F[X]) (hp : p.natDegree ≤ g) (hph : ∀ j, ht (p.coeff j) ≤ H) :
    CoreArithmeticNs42 F t y g H (Polynomial.aeval t p) := by
  refine ⟨Polynomial.C p, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hp
    · simp
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hph j
    · simpa [log_height_log_eq_zero_lem] using hH
  · rw [Polynomial.coeff_one]; split_ifs
    · simpa [ht, Height.logHeight₁_one] using hH
    · simpa [log_height_log_eq_zero_lem] using hH
  · simp

lemma matrix_linear_prop_lem_1186 {K : Type} [NumberField F] [Field K] [Algebra F K] {t y f : K} {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hf : CoreArithmeticNs42 F t y g H f) (j : ℕ) : CoreArithmeticNs42 F t y (g + j) H (t ^ j * f) := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := hf
  refine ⟨A * Polynomial.C (Polynomial.X ^ j), B, hB, ⟨?_, fun i => ?_⟩, h_step_hyp_16512.trans (Nat.le_add_right _ _),
    fun i n => ?_, h_mvpoly_poly_ne_zero_hyp, ?_⟩
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (hA.1.trans (Nat.le_add_right _ _))
  · rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_le).trans (add_le_add (hA.2 i) (by simp))
  · rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact h_step_hyp_20170 i _
    · simpa [log_height_log_eq_zero_lem] using hH
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← he]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
    ring

lemma mvpoly_poly_prop_lem_262 {τ L : Type} [CommRing L] [Nontrivial L] {g : ℕ} (w : τ → L)
    (Q : MvPolynomial τ ℤ) (hQ : Bounded2 g Q) : QuotOfSize g w (MvPolynomial.aeval w Q) := by
  refine ⟨Q, 1, hQ, ⟨by simp, ?_⟩, by simp, by simp⟩
  have h1 : (1 : MvPolynomial τ ℤ).support = {0} := by simp
  simp [h1, Nat.one_le_two_pow]

lemma det_mem_of_matrix_lem_30 {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (z : CoreArithmeticNs62 L F) (CombinatoricsGraphNs978 : Matrix ι ι L)
    (h : ∀ b c, CombinatoricsGraphNs978 b c ∈ z.A) : CombinatoricsGraphNs978.det ∈ z.A ∧ z.val CombinatoricsGraphNs978.det = (CombinatoricsGraphNs978.map z.val).det := by
  set IsPolyCardExistsPred : Matrix ι ι z.A := fun b c => ⟨CombinatoricsGraphNs978 b c, h b c⟩ with h_ne_zero_hyp_434
  have h1 : CombinatoricsGraphNs978 = IsPolyCardExistsPred.map z.A.subtype := by ext b c; rfl
  have h2 : CombinatoricsGraphNs978.map z.val = IsPolyCardExistsPred.map z.φ := by
    ext b c
    simp only [Matrix.map_apply, CoreArithmeticNs62.val, h b c, ↓reduceDIte, h_ne_zero_hyp_434]
    rfl
  have diff_det_eq_of_matrix_lem_6 : CombinatoricsGraphNs978.det = z.A.subtype IsPolyCardExistsPred.det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det h1
  refine ⟨by rw [diff_det_eq_of_matrix_lem_6]; exact (IsPolyCardExistsPred.det).2, ?_⟩
  rw [h2, ← (show z.φ IsPolyCardExistsPred.det = (IsPolyCardExistsPred.map z.φ).det from RingHom.map_det z.φ IsPolyCardExistsPred), diff_det_eq_of_matrix_lem_6]
  have hm : z.A.subtype IsPolyCardExistsPred.det ∈ z.A := (IsPolyCardExistsPred.det).2
  simp only [CoreArithmeticNs62.val, hm, ↓reduceDIte]
  rfl

lemma artin_galois_mem_lem_14 {L : Type} [Field L] (z : CoreArithmeticNs62 L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  have hab : a - b ∈ z.A := z.A.sub_mem ha hb
  simp only [CoreArithmeticNs62.val, ha, hb, hab, ↓reduceDIte]
  rw [← map_sub]; rfl

lemma finrank_log_le_lem_12 [NumberField F] (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have absDef_436 : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [absDef_436] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

lemma log_le_lem_758 [NumberField F] (c : ℕ) : ht (c : F) ≤ c := by
  induction c with
  | zero => simp [ht, Height.logHeight₁_zero]
  | succ c ih =>
    have h1 : ht (1 : F) = 0 := by simp [ht, Height.logHeight₁_one]
    have h := finrank_log_le_lem_12 (c : F) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    push_cast
    linarith

lemma log_height_le_lem_106 [NumberField F] (x : F) : ht (-x) = ht x := by
  simp [ht, Height.logHeight₁_neg]

lemma matrix_linear_prop_lem_2206 {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {Hc : ℝ} (c : F)
    (hc : ht c ≤ Hc) : CoreArithmeticNs42 F t y 1 Hc (t - algebraMap F K c) := by
  have h_ne_zero_hyp_124 : 0 ≤ Hc := (log_height_le_lem_16 c).trans hc
  have he : t - algebraMap F K c = Polynomial.aeval t (Polynomial.X - Polynomial.C c) := by simp
  rw [he]
  refine poly_prop_of_coeff_nat_deg_lem t y h_ne_zero_hyp_124 _ (Polynomial.natDegree_X_sub_C_le c) fun j => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs with h1 h2
  · omega
  · simpa [ht, Height.logHeight₁_one] using h_ne_zero_hyp_124
  · simpa [log_height_le_lem_106] using hc
  · simpa [log_height_log_eq_zero_lem] using h_ne_zero_hyp_124

lemma artin_galois_eventually_lem_128 {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {Hc : ℝ} (c : F)
    (hc : ht c ≤ Hc) : CoreArithmeticNs42 F t y 0 Hc (algebraMap F K c) := by
  have h_ne_zero_hyp_124 : 0 ≤ Hc := (log_height_le_lem_16 c).trans hc
  have he : algebraMap F K c = Polynomial.aeval t (Polynomial.C c) := by simp
  rw [he]
  refine poly_prop_of_coeff_nat_deg_lem t y h_ne_zero_hyp_124 _ (by simp) fun j => ?_
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hc
  · simpa [log_height_log_eq_zero_lem] using h_ne_zero_hyp_124

lemma witt_subspace_le_lem_422 {a H c : ℝ} (ha : a ≤ H) (hH : 0 ≤ H) (hc : 1 ≤ c) : a ≤ c * (1 + H) := by
  nlinarith

lemma log_le_lem_1540 {a H c : ℝ} (ha : a ≤ c) (h0 : 0 ≤ a) (hH : 0 ≤ H) : a ≤ c * (1 + H) := by
  nlinarith

lemma log_le_lem_1308 {R m D₁ Gg G'' : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm' : m + 1 ≤ 4 * D₁ + 1)
    (val_fld_2436 : R * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2) ≤ G'') :
    (R : ℝ) * ((m : ℝ) + 1) * (1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1)) ≤ G'' * (1 + H) := by
  have diff_on_diff_exists_lem_8 : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
  have h_abs_hyp_162 : ((m : ℝ) + 1) ≤ 4 * D₁ + 1 := by exact_mod_cast hm'
  have h_le_hyp_6156 : (R : ℝ) * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2) ≤ G'' := by exact_mod_cast val_fld_2436
  have h_step_hyp_14068 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ Gg := Nat.cast_nonneg _
  have hinner : 1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1) ≤ (Gg + 4 * D₁ + 2) * (1 + H) := by
    have : (m : ℝ) ≤ 4 * D₁ := by linarith
    nlinarith
  calc (R : ℝ) * ((m : ℝ) + 1) * (1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1))
      ≤ ((R : ℝ) * (4 * D₁ + 1)) * ((Gg + 4 * D₁ + 2) * (1 + H)) := by
        push_cast
        apply mul_le_mul (mul_le_mul_of_nonneg_left h_abs_hyp_162 h_step_hyp_14068) hinner
        · have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ m + 1); positivity
        · positivity
    _ = ((R : ℝ) * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2)) * (1 + H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h_le_hyp_6156 (by linarith)

lemma core_arithmetic_le_lem_5596 {τ L : Type} [CommRing L] {g g' : ℕ} {W : τ → L} {u : L} (hu : QuotOfSize g W u)
    (hg : g ≤ g') : QuotOfSize g' W u := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, he⟩ := hu
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans (Nat.pow_le_pow_right two_pos hg)⟩,
    ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, polynomial_rings_eq_lem_496, he⟩

lemma matrix_linear_eq_lem_13816 {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K}
    {q : 𝓑.WittSubspaceNs16 → points_2 F K} {M : Type} [DecidableEq M] {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)} {z : CoreArithmeticNs62 P.L F}
    {x : M → points_2 F K} (hz : ArtinGaloisStruct94 P z (Sum.elim q x)) (i : M) {f : K} (hf : f ∈ (x i).1)
    (hDf : 𝓑.D f ∈ (x i).1) (coeff_ne_zero_of_val_lem : value_2 (x i) f ≠ 0) :
    z.val (P.pd (.inr i) (P.x (.inr i) f) / P.x (.inr i) f) = value_2 (x i) (𝓑.D f) / value_2 (x i) f := by
  have h1 := hz.mem (.inr i) f hf
  have h2 := hz.mem (.inr i) _ hDf
  simp only [Sum.elim_inr] at h1 h2
  simp only [P.prop_fld_2364, ↓reduceIte]
  have hinv := hz.inv _ h1.1 (by rw [h1.2]; exact coeff_ne_zero_of_val_lem)
  have hmul : z.val (P.x (.inr i) (𝓑.D f) * (P.x (.inr i) f)⁻¹) =
      z.val (P.x (.inr i) (𝓑.D f)) * z.val (P.x (.inr i) f)⁻¹ := by
    have hab := z.A.mul_mem h2.1 hinv
    simp only [CoreArithmeticNs62.val, h2.1, hinv, hab, ↓reduceDIte]
    rw [← map_mul]; rfl
  have matrix_linear_le_lem_796 : z.val (P.x (.inr i) f) * z.val (P.x (.inr i) f)⁻¹ = 1 := by
    have hab := z.A.mul_mem h1.1 hinv
    have hx0 : P.x (.inr i) f ≠ 0 := by
      intro h0; apply coeff_ne_zero_of_val_lem; rw [← h1.2, h0]; simp only [CoreArithmeticNs62.val, z.A.zero_mem, ↓reduceDIte]; exact map_zero z.φ
    have : z.val (P.x (.inr i) f * (P.x (.inr i) f)⁻¹) = 1 := by
      rw [mul_inv_cancel₀ hx0]; simp only [CoreArithmeticNs62.val, z.A.one_mem, ↓reduceDIte]; exact map_one z.φ
    rw [← this]
    simp only [CoreArithmeticNs62.val, h1.1, hinv, hab, ↓reduceDIte]
    rw [← map_mul]; rfl
  rw [div_eq_mul_inv, hmul, h2.2, div_eq_mul_inv, eq_inv_of_mul_eq_one_right matrix_linear_le_lem_796, h1.2]

lemma matrix_linear_mem_lem_1230 {K : Type} [Field K] [Algebra F K] {D : Derivation F K K} {ι : Type} [DecidableEq ι]
    (P : MatrixLinearDefsNs2 D ι) (i : ι) (f : K) : P.x i f ∈ P.core_arithmetic_prop_lem_12 {i} :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨i, rfl, f, rfl⟩)

end MatrixLinearNs1678
end Corollaries.Curves
