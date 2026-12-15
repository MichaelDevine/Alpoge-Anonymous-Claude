module
public import Proofs.WittSubspace.DivisorialModelsExistsPred56
public import Proofs.PolynomialRings.PolynomialRingsNs1392ArtinGalois1890

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.V.SchemeSetting.PolynomialRingsNs1392 AbcStatement

namespace PolynomialRingsNs1572

theorem val_ne_zero_of_sum_lem {K : Type} [Field K] [CharZero K] {n m r : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)) (O : ValuationSubring K) (τ : Fin n → K)
    (hτ : ∀ l, O.valuation (τ l) = 1) (h_mem_hyp_3202 : polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem τ ≠ 0) (c : Fin r → K)
    (z : Fin r → Fin m → Fin n → K) (hc : ∀ a, c a ∈ O) (hz : ∀ a e l, z a e l ∈ O) (a : K)
    (ha : a = ∑ i, c i * ∏ e, polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem (z i e)) :
    ∃ u : Fin n → K, (∀ l, O.valuation (u l) = 1) ∧ polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem u ≠ 0 ∧
      a / (polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem u / ∏ l, u l) ^ m ∈ O := by
  classical
  let cand : Option (Fin r × Fin m) → Fin n → K := fun p => p.elim τ fun q => z q.1 q.2
  have h_step_hyp_40 : ∀ p l, cand p l ∈ O := by
    rintro (_ | ⟨i, e⟩) l
    · exact (O.valuation_le_one_iff _).1 (hτ l).le
    · exact hz i e l
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p => O.valuation (polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem (cand p))) ⟨none, Finset.mem_univ _⟩
  set y := cand p
  have h_mvpoly_poly_le_hyp_6 : polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem y ≠ 0 := by
    intro h0
    have h1 := hp none (Finset.mem_univ _)
    rw [h0, map_zero] at h1
    exact h_mem_hyp_3202 ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le'))
  have core_arithmetic_eq_lem_15176 : O.valuation (polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem y) ≠ 0 := (Valuation.ne_zero_iff _).2 h_mvpoly_poly_le_hyp_6
  let u : Fin n → K := fun l => if O.valuation (y l) = 1 then y l else 1 + y l
  have hu : ∀ l, O.valuation (u l) = 1 := by
    intro l
    by_cases h : O.valuation (y l) = 1
    · simp only [u, if_pos h]; exact h
    · simp only [u, if_neg h]; exact (val_eq_lem_174 O (h_step_hyp_40 p l)).resolve_left h
  have h_supp_ne_hyp : polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem u = polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem y := by
    refine (congrArg (polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem) (funext fun l => ?_)).trans
      (polynomial_rings_eq_lem_3402 deriv_sum_eq_of_coeff_lem y fun l => !decide (O.valuation (y l) = 1))
    by_cases h : O.valuation (y l) = 1 <;> simp [u, h]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ l, u l ∈ O := prod_mem fun l _ => (O.valuation_le_one_iff _).1 (hu l).le
  refine ⟨u, hu, h_supp_ne_hyp ▸ h_mvpoly_poly_le_hyp_6, ?_⟩
  rw [h_supp_ne_hyp, div_pow, div_div_eq_mul_div, mul_div_right_comm]
  refine O.mul_mem _ _ ?_ (pow_mem mvpoly_poly_tot_deg_le_lem_206 _)
  rw [ha, Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [mul_div_assoc, ← Fin.prod_const m (polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem y), ← Finset.prod_div_distrib]
  refine O.mul_mem _ _ (hc i) (prod_mem fun e _ => ?_)
  rw [← O.valuation_le_one_iff, map_div₀]
  have h1 : O.valuation (polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem (z i e)) ≤ O.valuation (polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem y) :=
    hp (some (i, e)) (Finset.mem_univ _)
  exact (div_le_one₀ (zero_lt_iff.2 core_arithmetic_eq_lem_15176)).2 h1

theorem polynomial_rings_prop_lem_1466 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (h_step_hyp_61088 : MatrixDetInjStruct2) (h_step_hyp_40508 : CompleteVarieties.CoreArithmeticNs2554.PolynomialRingsNs346) {ι : Type}
    [Fintype ι] (w : ι → K) (hw : gen w = ⊤) {n m : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K))
    (t : Fin n → K) (ht : ∀ l, t l ≠ 0) (hJt : polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t ≠ 0) (f : Fin (n + 1) → K)
    (hf : BigDivisorial k m t f) (i : Fin (n + 1)) :
    IsValExistsPred36 (polynomial_rings_eq_lem_1972 w hw deriv_sum_eq_of_coeff_lem) m 0 (f i * polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t ^ m) := by
  intro O b hO _
  have h_step_hyp_2238 : IsDivisorial k n (show ValuationSubring K from O) := h_step_hyp_40508 k K n _ hO
  obtain ⟨r, c, z, hc, hz, he⟩ := hf.2 i O h_step_hyp_2238
  obtain ⟨ev, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_step_hyp_61088 k K n m deriv_sum_eq_of_coeff_lem
  have ha : f i * polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t ^ m = ∑ a, c a * ∏ e, polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem (z a e) := by
    have h1 := congrArg ev he
    simp only [map_sum, map_smul, smul_eq_mul] at h1
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12 fun _ => t] at h1
    simp only [matrix_linear_eq_of_mvpoly_poly_lem_12] at h1
    simpa [polynomialRingsDef_408, Finset.prod_const] using h1
  choose d hd using fun l => val_exists_lem_140 O (t l)
  obtain ⟨u, hu, h_supp_ne_hyp, hmem⟩ := val_ne_zero_of_sum_lem deriv_sum_eq_of_coeff_lem O (fun l => polynomialRingsDef_1104 (t l) (d l)) hd
    (polynomial_rings_ne_zero_lem_198 deriv_sum_eq_of_coeff_lem t ht d hJt) c z hc hz _ ha
  refine ⟨u, ?_, ?_, fun _ l => hu l⟩
  · rw [abelian_heights_eq_lem_1862 (polynomial_rings_eq_lem_1972 w hw deriv_sum_eq_of_coeff_lem) u]
    exact div_ne_zero h_supp_ne_hyp (Finset.prod_ne_zero_iff.2 fun l _ => polynomial_rings_ne_zero_of_val_lem_2 O (hu l))
  · rw [abelian_heights_eq_lem_1862 (polynomial_rings_eq_lem_1972 w hw deriv_sum_eq_of_coeff_lem) u, pow_zero, one_mul]
    exact hmem

theorem polynomial_rings_prop_lem_648 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (h_step_hyp_61088 : MatrixDetInjStruct2) (h_step_hyp_40508 : CompleteVarieties.CoreArithmeticNs2554.PolynomialRingsNs346) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G)
    (h_step_hyp_45532 : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_step_hyp_53104 : DivisorialModels.LangVojtaWith G) {ι : Type} [Fintype ι] (w : ι → K)
    (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι) (ht : AlgebraicIndependent ℚ fun l => w (T l))
    (hw : ∀ o, AlgOfSize g (fun l => w (T l)) (w o)) (i0 : ι) (f : Fin (n + 1) → K)
    (hf : ∀ i, QuotOfSize g w (f i)) (h_eq_hyp_6070 : BigDivisorial k m (fun l => w (T l)) f)
    (val_prod_le_lem_4 : IsTranscendenceBasis ℚ fun l => w (T l)) (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K))
    (hι : Fintype.card ι ≤ g + 2) (ideal_iff_lem_88 : m ≤ g) (h_le_hyp_11278 : n ≤ g + 1) (F : Type) [Field F]
    [NumberField F] (w' : ι → F) (hspec : Specialises w w') :
    Exceptional (G (G (G (G (G (G g)))))) (fun l => w' (T l)) ∨
      Height.logHeight (combinatorics_graph_eq_of_finrank_lem w w') / finrank ℚ F ≤
        G (G (G (G (G (G g)))) + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l)
  have h_step_hyp_17044 : polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t ≠ 0 := polynomial_rings_ne_zero_lem_434 deriv_sum_eq_of_coeff_lem t val_prod_le_lem_4
  set P := polynomial_rings_eq_lem_1972 w hgen deriv_sum_eq_of_coeff_lem
  set f' : Fin (P.n + 1) → P.K := fun i => f i * polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t ^ m
  have h2 : ∀ b', b' ≤ G b' := fun b' => (by omega : b' ≤ b' + 2).trans (polynomial_rings_le_lem_1586 hG b')
  have h_le_hyp_724 : g + 2 ≤ G g := polynomial_rings_le_lem_1586 hG g
  have h_step_hyp_44150 : G g ≤ G (G g) := h2 _
  set s := G (G (G g)) with hs
  have det_eq_lem_132 : G (G g) ≤ s := h2 _
  have hgs : g ≤ s := by omega
  have hcard : 0 + n + Fintype.card ι ≤ s := by
    have := abelian_heights_le_lem_284 hG (a := n) (b := Fintype.card ι) (c := G g) (by omega) (by omega)
    omega
  have hmn : g + m * n ≤ s := by
    have h1 := abs_le_lem_204 hG (a := m) (b := n) (c := G g) (by omega) (by omega)
    exact abelian_heights_le_lem_284 hG (a := g) (b := m * n) (c := G (G g)) (by omega) h1
  obtain ⟨h_mem_hyp_2498, h_step_hyp_56674, -, -, h_step_hyp_23118, -⟩ := h_step_hyp_45532
  let E : ArtinGaloisNs758 := { K := K, τ := Fin n, y := t, indep := ht }
  set s1 := G s with hs1
  set s2 := G s1 with h_step_hyp_5602
  have h_le_hyp_426 : s + 2 ≤ s1 := polynomial_rings_le_lem_1586 hG s
  have h_step_hyp_28532 : s1 + 2 ≤ s2 := polynomial_rings_le_lem_1586 hG s1
  have h_le_hyp_1202 : G g ≤ s1 := hG.1 hgs
  have h_eq_hyp_7856 := h_mem_hyp_2498 E g (w i0) (w i0) (hw i0) (hw i0)
  have matrix_linear_le_lem_796 : AlgOfSize s1 t (1 : K) := by
    have h := h_eq_hyp_7856.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    exact artin_galois_prop_lem_3028 (by simpa using h) h_le_hyp_1202
  have h_eq_hyp_5400 : P.M ≤ Fintype.card ι := card_le_lem_408 w hgen deriv_sum_eq_of_coeff_lem
  have hPx : ∀ l, AlgOfSize s1 t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact matrix_linear_le_lem_796
    · exact artin_galois_prop_lem_3028 (hw _) (by omega)
  have matrix_linear_le_lem_2438 : E.ConvexMeasureNs1988 s1 P.x := by
    refine ⟨?_, ?_, fun l => hPx l⟩
    · change Fintype.card (Fin n) ≤ s1
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_fin]; omega
  have h_step_hyp_8946 : ∀ z : K, z ∈ gen (combinatorics_graph_eq_of_finrank_lem w w) := fun z => by
    rw [abelian_heights_eq_lem_358, hgen]; trivial
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', h_eq_hyp_9052, h_step_hyp_33536⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, combinatorics_graph_eq_of_finrank_lem w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), combinatorics_graph_eq_of_finrank_lem w w' (T' l) = w' (T l) :=
    ⟨fun l => cardDef_94 w (T l) (htne l), fun l => abelian_heights_eq_lem_2364 w w _ (htne l),
      fun _ _ w' l => abelian_heights_eq_lem_2364 w w' _ (htne l)⟩
  have h_step_hyp_50318 : (P.x ∘ T' : Fin P.n → P.K) = t := funext h_eq_hyp_9052
  have sumDef_264 : ∀ i, f' i / P.matrixDetDef_90 (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [abelian_heights_eq_lem_1862, show polynomialRingsDef_408 P.deriv_sum_eq_of_coeff_lem (P.x ∘ T') = polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t from
      congrArg (polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem) h_step_hyp_50318]
    change f i * polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t ^ m / (polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t / ∏ l, combinatorics_graph_eq_of_finrank_lem w w (T' l)) ^ m = _
    simp only [h_eq_hyp_9052]
    exact card_le_lem_516 h_step_hyp_17044
  have h_step_hyp_45608 : ∀ i, QuotOfSize s2 P.x (f' i / P.matrixDetDef_90 (P.x ∘ T') ^ m) := by
    intro i
    rw [sumDef_264 i]
    obtain ⟨a, b', ha, hb', polynomial_rings_eq_lem_496, hab⟩ := hf i
    have hq : QuotOfSize s w (f i * (∏ l, t l) ^ m) := by
      refine ⟨a * (∏ l, X (T l)) ^ m, b', witt_subspace_prop_of_mvpoly_poly_lem_190 (prod_prop_of_mvpoly_poly_lem_4 ha _ m) hmn,
        witt_subspace_prop_of_mvpoly_poly_lem_190 hb' (by omega), polynomial_rings_eq_lem_496, ?_⟩
      simp only [map_mul, map_pow, map_prod, aeval_X, ← hab]
      ring
    have hwt : ∀ l, AlgOfSize s t (w l) := fun l => artin_galois_prop_lem_3028 (hw l) hgs
    have h1 := (h_step_hyp_56674 E s ι).1 w _ hwt hq
    exact h_step_hyp_23118 E s1 (Fin (P.M + 1)) P.x _ matrix_linear_le_lem_2438 (artin_galois_prop_lem_3028 h1 (by omega)) (h_step_hyp_8946 _)
  have h_step_hyp_48964 : PolynomialRingsNs264.IsWittSubspaceLePred192 s2 P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => mvpoly_poly_eq_lem_34 _⟩, ?_, h_step_hyp_45608⟩
    · change P.M + 1 ≤ s2; omega
    · rw [h_step_hyp_50318]; exact ht
    · intro l; rw [h_step_hyp_50318]; exact artin_galois_prop_lem_3028 (hPx l) (by omega)
    · change m + 0 + (n + 1) ≤ s2
      have h_step_hyp_18864 : m + (n + 1) ≤ G (G g) := abelian_heights_le_lem_284 hG (by omega) (by omega)
      omega
  have log_height_le_lem_26 : ∀ i, DivisorialModels.IsValExistsPred36 P m 0 (f' i) :=
    polynomial_rings_prop_lem_1466 h_step_hyp_61088 h_step_hyp_40508 w hgen deriv_sum_eq_of_coeff_lem t htne h_step_hyp_17044 f h_eq_hyp_6070
  have h_eq_hyp_4880 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    polynomial_rings_eq_lem_1230 h_eq_hyp_6070 (pow_ne_zero m h_step_hyp_17044)
  rcases h_step_hyp_53104 s2 P T' m f' h_step_hyp_48964 log_height_le_lem_26 h_eq_hyp_4880 F (combinatorics_graph_eq_of_finrank_lem w w') (abelian_heights_prop_lem_256 hspec) with hE | hH
  · left
    exact polynomial_rings_prop_lem_578 (fun l => h_step_hyp_33536 F w' l) hE
  · right
    have h0 : P.IsPrimeSpectrumIdealNormIdealLtPred4 (combinatorics_graph_eq_of_finrank_lem w w') = 0 := abelian_heights_eq_zero_lem_156 w hgen deriv_sum_eq_of_coeff_lem _
    have h1 : (G s2 : ℝ) * P.IsPrimeSpectrumIdealNormIdealLtPred4 (combinatorics_graph_eq_of_finrank_lem w w') = 0 := by rw [h0, mul_zero]
    exact hH.trans_eq (by rw [h1, zero_add])

end PolynomialRingsNs1572

open PolynomialRingsNs1572 in
theorem polynomial_rings_eq_lem_314 : PolynomialRingsNs1572 := by
  intro h_le_hyp_5486 h_step_hyp_12012 h_step_hyp_61088 h_step_hyp_40508 G G' hL h_step_hyp_45532 h_step_hyp_53104 g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_eq_hyp_6070 F
    _ _ _ x hx hxb
  have hG := hL.1
  have hgen : gen w = ⊤ := abelian_heights_eq_lem_2726 V θ hb hθ
  have h_step_hyp_57886 : HasTrdeg k V.SchemesCurvesStruct8 n := polynomial_rings_prop_lem_1874 t w ht hw hgen
  have val_prod_le_lem_4 : IsTranscendenceBasis ℚ t := polynomial_rings_prop_lem_1934 t w ht hw hgen
  obtain ⟨deriv_sum_eq_of_coeff_lem⟩ := h_step_hyp_12012 _ n (h_le_hyp_5486 k _ n h_step_hyp_57886)
  have h_inj_hyp_230 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have h_le_hyp_11278 : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T h_inj_hyp_230
  obtain ⟨IsPolynomialRingsLtPred96, h_step_hyp_40286⟩ : ∃ IsPolynomialRingsLtPred96 : Option (Fin (V.M + 1)) → F,
      IsPolynomialRingsLtPred96 = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : Specialises w IsPolynomialRingsLtPred96 := h_step_hyp_40286 ▸ abelian_heights_eq_lem_2212 V θ hb x hx hxb
  rcases polynomial_rings_prop_lem_648 h_step_hyp_61088 h_step_hyp_40508 hG h_step_hyp_45532 h_step_hyp_53104 w hgen (fun l => some (T l)) ht hw none f hf h_eq_hyp_6070 val_prod_le_lem_4 deriv_sum_eq_of_coeff_lem
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega) (by omega) F IsPolynomialRingsLtPred96 hspec
    with hE | hH
  · left
    have hyT : (fun l => IsPolynomialRingsLtPred96 (some (T l))) = fun l => x (T l) / x b := by subst h_step_hyp_40286; rfl
    rw [hyT] at hE
    refine abelian_heights_prop_lem_178 hE ((?_ : _ ≤ G^[99] g).trans (hL.2 g))
    exact combinatorics_graph_le_lem_1586 hG (i := 6) (j := 99) (by norm_num) le_rfl
  · right
    set d := finrank ℚ F
    have h_lt_hyp_842 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
    have h_le_hyp_4022 : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
    have hxy : Height.logHeight x ≤ Height.logHeight (combinatorics_graph_eq_of_finrank_lem w IsPolynomialRingsLtPred96) := by
      rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxb)]
      refine log_height_le_lem_8 w IsPolynomialRingsLtPred96 _ fun l hl => ⟨some l, ?_, ?_⟩
      · rw [Ne, abelian_heights_iff_lem_176]
        intro hI
        apply hl
        have := hx.2 (X l) hI
        simp only [aeval_X] at this
        simp [this]
      · simp [h_step_hyp_40286, div_eq_inv_mul]
    have hG' : G (G^[5] g + d) ≤ G' (g + d) := by
      have ha : G^[5] g ≤ G^[5] (g + d) :=
        combinatorics_graph_le_lem_1586 hG (i := 5) (j := 5) le_rfl (Nat.le_add_right g d)
      have h_le_hyp_14844 : d ≤ G^[5] (g + d) :=
        combinatorics_graph_le_lem_1586 hG (i := 0) (j := 5) (by norm_num) (Nat.le_add_left d g)
      have hsum := abelian_heights_le_lem_284 hG ha h_le_hyp_14844
      refine (hG.1 hsum).trans ?_
      refine (?_ : G (G (G^[5] (g + d))) ≤ G^[99] (g + d)).trans (hL.2 _)
      exact combinatorics_graph_le_lem_1586 hG (i := 7) (j := 99) (by norm_num) le_rfl
    calc Height.logHeight x / d ≤ Height.logHeight (combinatorics_graph_eq_of_finrank_lem w IsPolynomialRingsLtPred96) / d :=
          div_le_div_of_nonneg_right hxy h_lt_hyp_842.le
      _ ≤ G (G^[5] g + d) * (1 + Real.log |(discr F : ℝ)|) := hH
      _ ≤ G' (g + d) * (1 + Real.log |(discr F : ℝ)|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG') h_le_hyp_4022

end Arithmetic2.DivisorialModels
