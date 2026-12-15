module
public import Proofs.WittSubspace.PolynomialRingsNs1842ArtinGaloisNs20
public import Proofs.PolynomialRings.DivisorialModelsNeZeroSum
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.V.SchemeSetting.PolynomialRingsNs1392 AbcStatement
open Arithmetic2.DivisorialModels Arithmetic2.DivisorialModels.PolynomialRingsNs1572

namespace PolynomialRingsNs1200

theorem polynomial_rings_prop_lem_778 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 2 y (1 : K) := by
  obtain ⟨-, -, hX, hC, -, matrix_linear_le_lem_250, -⟩ := combinatorics_graph_eq_lem_6106 (Option τ) τ 1 1 (X none) (C (-1))
  refine ⟨X none + C (-1), fun h => ?_, matrix_linear_le_lem_250 (hX none) (hC (-1) (by norm_num)), by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

open Classical in
def mvpolyPolyCardDef_14 {ι K : Type} [Fintype ι] [Zero K] (w : ι → K) (i : ι) :
    MvPolynomial (Fin (Nat.card (CardStruct116 w) + 1)) ℤ :=
  if h : w i = 0 then 0 else X (cardDef_94 w i h)

theorem polynomial_rings_eq_lem_6314 {ι K : Type} [Fintype ι] [Field K] (w : ι → K) (i : ι) :
    aeval (combinatorics_graph_eq_of_finrank_lem w w) (mvpolyPolyCardDef_14 w i) = w i := by
  unfold mvpolyPolyCardDef_14
  split_ifs with h
  · rw [map_zero, h]
  · rw [aeval_X, abelian_heights_eq_lem_2364]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1070 {ι K : Type} [Fintype ι] [Field K] (w : ι → K) {g : ℕ}
    {p : MvPolynomial ι ℤ} (hp : Bounded2 g p) :
    Bounded2 (2 * g) (aeval (mvpolyPolyCardDef_14 w) p) ∧ aeval (combinatorics_graph_eq_of_finrank_lem w w) (aeval (mvpolyPolyCardDef_14 w) p) = aeval w p := by
  obtain ⟨-, h0, hX, -, -, -, -, -, -, -, -, matrix_linear_eq_of_mvpoly_poly_lem_12, -⟩ :=
    combinatorics_graph_eq_lem_6106 ι (Fin (Nat.card (CardStruct116 w) + 1)) g 1 p 0
  obtain ⟨-, h_deriv_hyp_28, hX', -⟩ := combinatorics_graph_eq_lem_6106 (Fin (Nat.card (CardStruct116 w) + 1)) ι 1 1 0 0
  refine ⟨?_, ?_⟩
  · have hb := matrix_linear_eq_of_mvpoly_poly_lem_12 hp (mvpolyPolyCardDef_14 w) fun i => by
      unfold mvpolyPolyCardDef_14
      split_ifs
      · exact h_deriv_hyp_28
      · exact hX' _
    rwa [mul_one, ← two_mul] at hb
  · rw [aeval_eq_bind₁, aeval_bind₁]
    exact congrArg (fun v => aeval v p) (funext (polynomial_rings_eq_lem_6314 w))

theorem polynomial_rings_prop_lem_648 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (h_step_hyp_61088 : MatrixDetInjStruct2) (h_step_hyp_40508 : CompleteVarieties.CoreArithmeticNs2554.PolynomialRingsNs346) {A : ℕ → ℕ} {e : ℕ → ℕ → ℕ}
    {err : ℕ → ℕ → ℝ → ℝ} (h_log_hyp_276 : PolynomialRingsNs264.IsWittSubspacePropPred18 (fun _ P m f => ∀ i, IsValExistsPred36 P m 0 (f i)) A e err)
    {ι : Type} [Fintype ι] (w : ι → K) (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι)
    (ht : AlgebraicIndependent ℚ fun l => w (T l)) (hw : ∀ o, AlgOfSize g (fun l => w (T l)) (w o))
    (f : Fin (n + 1) → K) (hf : ∀ i, QuotOfSize g w (f i)) (h_eq_hyp_6070 : BigDivisorial k m (fun l => w (T l)) f)
    (val_prod_le_lem_4 : IsTranscendenceBasis ℚ fun l => w (T l)) (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K))
    (hι : Fintype.card ι ≤ g + 2) (hmn : m + n ≤ g + 1) (F : Type) [Field F] [NumberField F] (w' : ι → F)
    (hspec : Specialises w w') :
    Exceptional (e ((g + 2) ^ 2) (finrank ℚ F)) (fun l => w' (T l)) ∨
      Height.logHeight (combinatorics_graph_eq_of_finrank_lem w w') / finrank ℚ F ≤
        err ((g + 2) ^ 2) (finrank ℚ F) (Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l)
  have h_step_hyp_17044 : polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t ≠ 0 := polynomial_rings_ne_zero_lem_434 deriv_sum_eq_of_coeff_lem t val_prod_le_lem_4
  set P := polynomial_rings_eq_lem_1972 w hgen deriv_sum_eq_of_coeff_lem
  set f' : Fin (P.n + 1) → P.K := fun i => f i * polynomialRingsDef_408 deriv_sum_eq_of_coeff_lem t ^ m
  set s := (g + 2) ^ 2 with hs
  have hg3 : g + 3 ≤ s := by rw [hs]; nlinarith
  have h_le_hyp_12844 : 2 * g + m * n ≤ s := by
    have h1 : m * n ≤ (g + 1) * (g + 1) := (Nat.mul_le_mul (by omega) (by omega) : m * n ≤ _)
    rw [hs]; nlinarith
  have h_eq_hyp_5400 : P.M ≤ Fintype.card ι := card_le_lem_408 w hgen deriv_sum_eq_of_coeff_lem
  have hPx : ∀ l, AlgOfSize s t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · rw [P.x_zero]
      exact artin_galois_prop_lem_3028 (polynomial_rings_prop_lem_778 t) (by omega)
    · exact artin_galois_prop_lem_3028 (hw _) (by omega)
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
  have h_step_hyp_45608 : ∀ i, QuotOfSize s P.x (f' i / P.matrixDetDef_90 (P.x ∘ T') ^ m) := by
    intro i
    rw [sumDef_264 i]
    obtain ⟨a, b', ha, hb', polynomial_rings_eq_lem_496, hab⟩ := hf i
    obtain ⟨matrix_linear_eq_lem_2406, hae⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1070 w ha
    obtain ⟨hb2, hbe⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1070 w hb'
    let T'' : Fin n → Fin (Nat.card (CardStruct116 w) + 1) := fun l => cardDef_94 w (T l) (htne l)
    refine ⟨aeval (mvpolyPolyCardDef_14 w) a * (∏ l, X (T'' l)) ^ m, aeval (mvpolyPolyCardDef_14 w) b',
      witt_subspace_prop_of_mvpoly_poly_lem_190 (prod_prop_of_mvpoly_poly_lem_4 matrix_linear_eq_lem_2406 T'' m) h_le_hyp_12844, witt_subspace_prop_of_mvpoly_poly_lem_190 hb2 (by omega), ?_, ?_⟩
    · exact fun h => polynomial_rings_eq_lem_496 (hbe.symm.trans h)
    · have e1 : aeval (combinatorics_graph_eq_of_finrank_lem w w) (aeval (mvpolyPolyCardDef_14 w) b') * (f i * (∏ l, t l) ^ m) =
          aeval (combinatorics_graph_eq_of_finrank_lem w w) (aeval (mvpolyPolyCardDef_14 w) a * (∏ l, X (T'' l)) ^ m) := by
        rw [hbe, map_mul, map_pow, map_prod, hae]
        simp only [aeval_X, T'', abelian_heights_eq_lem_2364]
        rw [← mul_assoc, hab]
      exact e1
  have h_step_hyp_48964 : PolynomialRingsNs264.IsWittSubspaceLePred192 s P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => mvpoly_poly_eq_lem_34 _⟩, ?_, h_step_hyp_45608⟩
    · change P.M + 1 ≤ s
      omega
    · rw [h_step_hyp_50318]
      exact ht
    · intro l
      rw [h_step_hyp_50318]
      exact hPx l
    · change m + 0 + (n + 1) ≤ s
      omega
  have log_height_le_lem_26 : ∀ i, IsValExistsPred36 P m 0 (f' i) :=
    polynomial_rings_prop_lem_1466 h_step_hyp_61088 h_step_hyp_40508 w hgen deriv_sum_eq_of_coeff_lem t htne h_step_hyp_17044 f h_eq_hyp_6070
  have h_eq_hyp_4880 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    polynomial_rings_eq_lem_1230 h_eq_hyp_6070 (pow_ne_zero m h_step_hyp_17044)
  rcases h_log_hyp_276 s P T' m f' h_step_hyp_48964 log_height_le_lem_26 h_eq_hyp_4880 F (combinatorics_graph_eq_of_finrank_lem w w') (abelian_heights_prop_lem_256 hspec) with hE | hH
  · exact Or.inl (polynomial_rings_prop_lem_578 (fun l => h_step_hyp_33536 F w' l) hE)
  · right
    have h0 : P.IsPrimeSpectrumIdealNormIdealLtPred4 (combinatorics_graph_eq_of_finrank_lem w w') = 0 := abelian_heights_eq_zero_lem_156 w hgen deriv_sum_eq_of_coeff_lem _
    rw [h0, mul_zero, zero_add] at hH
    exact hH

end PolynomialRingsNs1200

open PolynomialRingsNs1200 in
theorem polynomial_rings_eq_lem_3372 : PolynomialRingsNs1200 := by
  intro h_le_hyp_5486 h_step_hyp_12012 h_step_hyp_61088 h_step_hyp_40508 A e err h_log_hyp_276 g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_eq_hyp_6070 F _ _ _ x hx hxb
  have hgen : gen w = ⊤ := abelian_heights_eq_lem_2726 V θ hb hθ
  have h_step_hyp_57886 : HasTrdeg k V.SchemesCurvesStruct8 n := polynomial_rings_prop_lem_1874 t w ht hw hgen
  have val_prod_le_lem_4 : IsTranscendenceBasis ℚ t := polynomial_rings_prop_lem_1934 t w ht hw hgen
  obtain ⟨deriv_sum_eq_of_coeff_lem⟩ := h_step_hyp_12012 _ n (h_le_hyp_5486 k _ n h_step_hyp_57886)
  have h_inj_hyp_230 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have h_le_hyp_11278 : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T h_inj_hyp_230
  obtain ⟨IsPolynomialRingsLtPred96, h_step_hyp_40286⟩ : ∃ IsPolynomialRingsLtPred96 : Option (Fin (V.M + 1)) → F,
      IsPolynomialRingsLtPred96 = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : Specialises w IsPolynomialRingsLtPred96 := h_step_hyp_40286 ▸ abelian_heights_eq_lem_2212 V θ hb x hx hxb
  rcases polynomial_rings_prop_lem_648 h_step_hyp_61088 h_step_hyp_40508 h_log_hyp_276 w hgen (fun l => some (T l)) ht hw f hf h_eq_hyp_6070 val_prod_le_lem_4 deriv_sum_eq_of_coeff_lem
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega) F IsPolynomialRingsLtPred96 hspec with hE | hH
  · left
    have hyT : (fun l => IsPolynomialRingsLtPred96 (some (T l))) = fun l => x (T l) / x b := by subst h_step_hyp_40286; rfl
    rw [hyT] at hE
    exact hE
  · right
    have h_lt_hyp_842 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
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
    exact (div_le_div_of_nonneg_right hxy h_lt_hyp_842.le).trans hH

end Arithmetic2.PolynomialRingsNs1842
