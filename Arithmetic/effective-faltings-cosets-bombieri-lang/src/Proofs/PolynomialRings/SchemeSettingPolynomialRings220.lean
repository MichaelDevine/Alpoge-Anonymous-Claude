module

public import Proofs.PolynomialRings.PolynomialRingsNs1392ArtinGalois1890

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting

open MvPolynomial NumberField Module Arithmetic2.V.EffectiveForm AbcStatement PolynomialRingsNs1392

private theorem polynomial_rings_prop_lem_220 {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] (h_step_hyp_61088 : MatrixDetInjStruct2) (hS : SumStruct170)
    (hR : PrimeStruct98) (h_mem_hyp_3848 : PrimeSumStruct6) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G)
    (h_step_hyp_45532 : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_step_hyp_13192 : IsCardExistsPred110 G) (h_step_hyp_53104 : PolynomialRingsNs264.LangVojtaWith G) {ι : Type}
    [Fintype ι] (w : ι → K) (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι)
    (ht : AlgebraicIndependent ℚ fun l => w (T l))
    (hw : ∀ o, AlgOfSize g (fun l => w (T l)) (w o)) (i0 : ι) (f : Fin (n + 1) → K)
    (hf : ∀ i, QuotOfSize g w (f i)) (h_eq_hyp_6070 : BigDivisorial k m (fun l => w (T l)) f)
    (h_step_hyp_57886 : HasTrdeg k K n) (val_prod_le_lem_4 : IsTranscendenceBasis ℚ fun l => w (T l))
    (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)) (hι : Fintype.card ι ≤ g + 2) (ideal_iff_lem_88 : m ≤ g)
    (h_le_hyp_11278 : n ≤ g + 1) (F : Type) [Field F] [NumberField F] (w' : ι → F)
    (hspec : Specialises w w') :
    Exceptional (G (G (G (G (G (G (G (G g)))))))) (fun l => w' (T l)) ∨
      Height.logHeight (combinatorics_graph_eq_of_finrank_lem w w') / finrank ℚ F ≤
        G (G (G (G (G (G (G (G g)))))) + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l) with h_step_hyp_29808
  have h_step_hyp_17044 : polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t ≠ 0 := polynomial_rings_ne_zero_lem_434 deriv_sum_eq_of_coeff_lem t val_prod_le_lem_4
  set P := polynomial_rings_eq_lem_1972 w hgen deriv_sum_eq_of_coeff_lem with hP
  set f' : Fin (P.n + 1) → P.K := fun i => f i * polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t ^ m with hf'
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
  set e0 := Equiv.emptySum (Fin 0) (Fin n) with he0
  set Y : Fin 0 ⊕ Fin n → K := t ∘ e0 with hY
  have h_tendsto_hyp_104 : Y ∘ e0.symm = t := by funext l; simp [hY]
  have h_eq_hyp_438 : AlgebraicIndependent ℚ Y := ht.comp _ e0.injective
  have h_step_hyp_40744 : ∀ o, AlgOfSize s Y (w o) := fun o =>
    artin_galois_prop_lem_3028 (matrix_linear_iff_lem_602 e0 (hw o)) hgs
  have h_step_hyp_28204 : gen (Sum.elim Y w) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨o, rfl⟩; exact ⟨.inr o, rfl⟩)
  obtain ⟨J, matrix_eq_zero_lem_168, A, hcomp, hA⟩ := h_step_hyp_13192 s K (ι) 0 n Y w hcard
    h_eq_hyp_438 h_step_hyp_40744 h_step_hyp_28204
  obtain ⟨h_mem_hyp_2498, h_step_hyp_56674, -, -, h_step_hyp_23118, -⟩ := h_step_hyp_45532
  let E : ArtinGaloisNs758 := { K := K, τ := Fin n, y := t, indep := ht }
  set s1 := G s with hs1
  set s2 := G s1 with h_step_hyp_5602
  set witt_subspace_eq_lem_2272 := G s2 with h_le_hyp_13608
  set witt_subspace_eq_lem_3180 := G witt_subspace_eq_lem_2272 with h_le_hyp_1842
  have h_le_hyp_426 : s ≤ s1 := h2 s
  have h_le_hyp_4806 : s + 2 ≤ s1 := polynomial_rings_le_lem_1586 hG s
  have h_le_hyp_9452 : s1 + 2 ≤ s2 := polynomial_rings_le_lem_1586 hG s1
  have h_le_hyp_5038 : s2 + 2 ≤ witt_subspace_eq_lem_2272 := polynomial_rings_le_lem_1586 hG s2
  have h_le_hyp_8900 : witt_subspace_eq_lem_2272 + 2 ≤ witt_subspace_eq_lem_3180 := polynomial_rings_le_lem_1586 hG witt_subspace_eq_lem_2272
  have h_step_hyp_28532 : s1 ≤ s2 := h2 s1
  have h_le_hyp_3828 : s2 ≤ witt_subspace_eq_lem_2272 := h2 s2
  have h_le_hyp_10336 : witt_subspace_eq_lem_2272 ≤ witt_subspace_eq_lem_3180 := h2 witt_subspace_eq_lem_2272
  have h_le_hyp_1202 : G g ≤ s1 := hG.1 hgs
  have h_eq_hyp_7856 := h_mem_hyp_2498 E g (w i0) (w i0) (hw i0) (hw i0)
  have matrix_linear_le_lem_796 : AlgOfSize s1 t (1 : K) := by
    have h := h_eq_hyp_7856.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    exact artin_galois_prop_lem_3028 (by simpa using h) h_le_hyp_1202
  have core_arithmetic_prop_lem_1342 : ∀ l, AlgOfSize s1 t (t l) := fun l => artin_galois_prop_lem_3028 (h_eq_hyp_7856.2.2.2.2.1 l) h_le_hyp_1202
  have h_step_hyp_260 : ∀ j i, AlgOfSize s1 t ((A j).x (.inl i)) := by
    intro j i
    have h := matrix_linear_iff_lem_602 e0.symm ((hA j).2.1 (.inl i))
    rwa [h_tendsto_hyp_104] at h
  have hfr : ∀ p, AlgOfSize witt_subspace_eq_lem_2272 t (matrixDef_10 A t p) := by
    rintro (⟨j, i, c⟩ | ⟨l, c⟩)
    · cases c
      · exact artin_galois_prop_lem_3028 (h_step_hyp_260 j i) (by omega)
      · exact artin_galois_prop_lem_3028 (h_mem_hyp_2498 E s1 1 _ matrix_linear_le_lem_796 (h_step_hyp_260 j i)).1 h_le_hyp_3828
    · fin_cases c
      · exact artin_galois_prop_lem_3028 (core_arithmetic_prop_lem_1342 l) (by omega)
      · exact artin_galois_prop_lem_3028 (h_mem_hyp_2498 E s1 1 _ matrix_linear_le_lem_796 (core_arithmetic_prop_lem_1342 l)).1 h_le_hyp_3828
      · have hinv := (h_mem_hyp_2498 E s1 (t l) (t l) (core_arithmetic_prop_lem_1342 l) (core_arithmetic_prop_lem_1342 l)).2.2.2.1
        exact (h_mem_hyp_2498 E s2 1 _ (artin_galois_prop_lem_3028 matrix_linear_le_lem_796 h_step_hyp_28532) hinv).1
  have h_eq_hyp_5400 : P.M ≤ Fintype.card ι := by
    exact card_le_lem_408 w hgen deriv_sum_eq_of_coeff_lem
  have hPx : ∀ l, AlgOfSize s1 t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact matrix_linear_le_lem_796
    · exact artin_galois_prop_lem_3028 (hw _) (by omega)
  have matrix_linear_le_lem_2438 : E.ConvexMeasureNs1988 witt_subspace_eq_lem_2272 P.x := by
    refine ⟨?_, ?_, fun l => artin_galois_prop_lem_3028 (hPx l) (by omega)⟩
    · change Fintype.card (Fin n) ≤ witt_subspace_eq_lem_2272
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_fin]; omega
  have h_step_hyp_8946 : ∀ z : K, z ∈ gen (combinatorics_graph_eq_of_finrank_lem w w) := fun z => by
    rw [abelian_heights_eq_lem_358, hgen]; trivial
  have h_step_hyp_49786 : ∀ p, QuotOfSize witt_subspace_eq_lem_3180 (combinatorics_graph_eq_of_finrank_lem w w) (matrixDef_10 A t p) := fun p =>
    h_step_hyp_23118 E witt_subspace_eq_lem_2272 (Fin (P.M + 1)) P.x _ matrix_linear_le_lem_2438 (hfr p) (h_step_hyp_8946 _)
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', h_eq_hyp_9052, h_step_hyp_33536⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, combinatorics_graph_eq_of_finrank_lem w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), combinatorics_graph_eq_of_finrank_lem w w' (T' l) = w' (T l) :=
    ⟨fun l => cardDef_94 w (T l) (htne l), fun l => abelian_heights_eq_lem_2364 w w _ (htne l),
      fun _ _ w' l => abelian_heights_eq_lem_2364 w w' _ (htne l)⟩
  have h_step_hyp_50318 : (P.x ∘ T' : Fin P.n → P.K) = t := funext h_eq_hyp_9052
  have h_prod_ne_zero_hyp_4 : ∏ l, t l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => htne l
  have sumDef_264 : ∀ i, f' i / P.matrixDetDef_90 (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [abelian_heights_eq_lem_1862, show polynomialRingsDef_408 P.deriv_sum_eq_of_coeff_lem (P.x ∘ T') = polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t from congrArg (polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem) h_step_hyp_50318]
    change f i * polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t ^ m / (polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t / ∏ l, combinatorics_graph_eq_of_finrank_lem w w (T' l)) ^ m = _
    simp only [h_eq_hyp_9052]
    exact card_le_lem_516 h_step_hyp_17044
  have h_step_hyp_45608 : ∀ i, QuotOfSize witt_subspace_eq_lem_3180 P.x (f' i / P.matrixDetDef_90 (P.x ∘ T') ^ m) := by
    intro i
    rw [sumDef_264 i]
    obtain ⟨a, b', ha, hb', polynomial_rings_eq_lem_496, hab⟩ := hf i
    have hq : QuotOfSize s w (f i * (∏ l, t l) ^ m) := by
      refine ⟨a * (∏ l, X (T l)) ^ m, b', witt_subspace_prop_of_mvpoly_poly_lem_190 (prod_prop_of_mvpoly_poly_lem_4 ha _ m) hmn,
        witt_subspace_prop_of_mvpoly_poly_lem_190 hb' (by omega), polynomial_rings_eq_lem_496, ?_⟩
      simp only [map_mul, map_pow, map_prod, aeval_X, ← hab]
      ring
    have hwt : ∀ l, AlgOfSize s t (w l) := fun l => artin_galois_prop_lem_3028 (hw l) hgs
    have h1 := (h_step_hyp_56674 E s (ι)).1 w _ hwt hq
    exact h_step_hyp_23118 E witt_subspace_eq_lem_2272 (Fin (P.M + 1)) P.x _ matrix_linear_le_lem_2438 (artin_galois_prop_lem_3028 h1 (by omega)) (h_step_hyp_8946 _)
  have h_step_hyp_48964 : PolynomialRingsNs264.IsWittSubspaceLePred192 witt_subspace_eq_lem_3180 P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => mvpoly_poly_eq_lem_34 _⟩, ?_, h_step_hyp_45608⟩
    · change P.M + 1 ≤ witt_subspace_eq_lem_3180; omega
    · rw [h_step_hyp_50318]; exact ht
    · intro l; rw [h_step_hyp_50318]; exact artin_galois_prop_lem_3028 (hPx l) (by omega)
    · change m + 0 + (n + 1) ≤ witt_subspace_eq_lem_3180
      have h_step_hyp_18864 : m + (n + 1) ≤ G (G g) := abelian_heights_le_lem_284 hG (by omega) (by omega)
      omega
  have h_card_hyp_184 : Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)) ≤ witt_subspace_eq_lem_3180 :=
    (card_le_lem_22 hG matrix_eq_zero_lem_168 (by
      have h_le_hyp_4224 : G g + 2 ≤ G (G g) := polynomial_rings_le_lem_1586 hG _
      have := abelian_heights_le_lem_284 hG (a := n + 1) (b := n + 2) (c := G (G g)) (by omega) (by omega)
      omega)).trans h_le_hyp_10336
  have hfb := polynomial_rings_prop_lem_34 h_step_hyp_61088 hS hR h_mem_hyp_3848 w hgen h_step_hyp_57886 deriv_sum_eq_of_coeff_lem t val_prod_le_lem_4 f h_eq_hyp_6070 (Y ∘ Sum.inl) A hcomp
  have h_step_hyp_61698 : PolynomialRingsNs264.CoreArithmeticNs2054 witt_subspace_eq_lem_3180 P m 0 f' :=
    ⟨Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)), h_card_hyp_184,
      (cardDef_38 A t : _ → K), fun l => h_step_hyp_49786 _,
      hfb⟩
  have h_eq_hyp_4880 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    polynomial_rings_eq_lem_1230 h_eq_hyp_6070 (pow_ne_zero m h_step_hyp_17044)
  rcases h_step_hyp_53104 witt_subspace_eq_lem_3180 P T' m f' h_step_hyp_48964 h_step_hyp_61698 h_eq_hyp_4880 F (combinatorics_graph_eq_of_finrank_lem w w') (abelian_heights_prop_lem_256 hspec) with
    hE | hH
  · left
    exact polynomial_rings_prop_lem_578 (fun l => h_step_hyp_33536 F w' l) hE
  · right
    have h0 : P.IsPrimeSpectrumIdealNormIdealLtPred4 (combinatorics_graph_eq_of_finrank_lem w w') = 0 := abelian_heights_eq_zero_lem_156 w hgen deriv_sum_eq_of_coeff_lem _
    have h1 : (G witt_subspace_eq_lem_3180 : ℝ) * P.IsPrimeSpectrumIdealNormIdealLtPred4 (combinatorics_graph_eq_of_finrank_lem w w') = 0 := by rw [h0, mul_zero]
    exact hH.trans_eq (by rw [h1, zero_add])

theorem polynomial_rings_eq_lem_5606 : IsArtinGaloisEqPred440 := by
  intro h_le_hyp_5486 h_step_hyp_12012 h_step_hyp_61088 hS hR h_mem_hyp_3848 G G' hL h_step_hyp_45532 h_step_hyp_13192 h_step_hyp_53104 g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_eq_hyp_6070 F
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
  rcases polynomial_rings_prop_lem_220 h_step_hyp_61088 hS hR h_mem_hyp_3848 hG h_step_hyp_45532 h_step_hyp_13192 h_step_hyp_53104 w hgen (fun l => some (T l)) ht hw none f
    hf h_eq_hyp_6070 h_step_hyp_57886 val_prod_le_lem_4 deriv_sum_eq_of_coeff_lem (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega)
    (by omega) F IsPolynomialRingsLtPred96 hspec with hE | hH
  · left
    have hyT : (fun l => IsPolynomialRingsLtPred96 (some (T l))) = fun l => x (T l) / x b := by subst h_step_hyp_40286; rfl
    rw [hyT] at hE
    refine abelian_heights_prop_lem_178 hE ((?_ : _ ≤ G^[99] g).trans (hL.2 g))
    exact combinatorics_graph_le_lem_1586 hG (i := 8) (j := 99) (by norm_num) le_rfl
  · right
    set d := finrank ℚ F with hd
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
    have hG' : G (G^[7] g + d) ≤ G' (g + d) := by
      have ha : G^[7] g ≤ G^[7] (g + d) := combinatorics_graph_le_lem_1586 hG (i := 7) (j := 7) le_rfl (Nat.le_add_right g d)
      have h_le_hyp_9744 : d ≤ G^[7] (g + d) :=
        combinatorics_graph_le_lem_1586 hG (i := 0) (j := 7) (by norm_num) (Nat.le_add_left d g)
      have hsum := abelian_heights_le_lem_284 hG ha h_le_hyp_9744
      refine (hG.1 hsum).trans ?_
      refine (?_ : G (G (G^[7] (g + d))) ≤ G^[99] (g + d)).trans (hL.2 _)
      exact combinatorics_graph_le_lem_1586 hG (i := 9) (j := 99) (by norm_num) le_rfl
    calc Height.logHeight x / d ≤ Height.logHeight (combinatorics_graph_eq_of_finrank_lem w IsPolynomialRingsLtPred96) / d :=
          div_le_div_of_nonneg_right hxy h_lt_hyp_842.le
      _ ≤ G (G^[7] g + d) * (1 + Real.log |(discr F : ℝ)|) := hH
      _ ≤ G' (g + d) * (1 + Real.log |(discr F : ℝ)|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG') h_le_hyp_4022

end Arithmetic2.V.SchemeSetting
