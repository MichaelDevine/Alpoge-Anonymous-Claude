module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
public import Proofs.ArtinGalois.ArtinGaloisNs2334ArtinGalois1734
public import Proofs.ArtinGalois.ArtinGaloisNs2334Le56
public import Proofs.ArtinGalois.PolynomialRingsNs858ArtinGaloisMem

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.DivisorialModels
open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.ArtinGaloisNs2334

namespace MatrixLinearNs1372

theorem matrix_linear_prop_of_mvpoly_poly_lem_360 {σ : Type} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ}
    (hm : p = monomial m 1) {g : ℕ} (hg : p.totalDegree ≤ g) : Bounded2 g p := by
  classical
  refine ⟨hg, ?_⟩
  rw [hm, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem mvpoly_poly_inj_le_lem_8 {σ : Type} (i : σ) {g : ℕ} (hg : 1 ≤ g) : Bounded2 g (X i : MvPolynomial σ ℤ) :=
  matrix_linear_prop_of_mvpoly_poly_lem_360 (p := X i) rfl (by rw [totalDegree_X]; exact hg)

theorem mvpoly_poly_eq_lem_34 {σ : Type} {g : ℕ} : Bounded2 g (1 : MvPolynomial σ ℤ) :=
  matrix_linear_prop_of_mvpoly_poly_lem_360 (p := 1) (m := 0) (by rw [← C_1, C_apply]) (by rw [totalDegree_one]; exact Nat.zero_le _)

theorem mvpoly_poly_mem_of_sum_lem {ι σ : Type} (s : Finset ι) (f : ι → σ) (e : ℕ) {g : ℕ}
    (hg : s.card * e ≤ g) : Bounded2 g (∏ c ∈ s, (X (f c) : MvPolynomial σ ℤ) ^ e) := by
  refine matrix_linear_prop_of_mvpoly_poly_lem_360 (m := ∑ c ∈ s, Finsupp.single (f c) e) ?_ ?_
  · rw [monomial_sum_one]
    exact Finset.prod_congr rfl fun c _ => X_pow_eq_monomial
  · refine (totalDegree_finset_prod _ _).trans ?_
    simp only [totalDegree_X_pow, Finset.sum_const, smul_eq_mul]
    exact hg

section
variable {M : Type} [Field M] [CharZero M] {n : ℕ}

theorem prod_eq_lem_406 (d : Fin n → Derivation ℚ M M) (w : Fin n → M) :
    MatrixLinearNs2526.matrixDetDef_90 d w = matrix_linear_eq_lem_128 d w * ∏ i, (w i)⁻¹ := by
  have h : (Matrix.of fun i j => d j (w i) / w i) =
      Matrix.diagonal (fun i => (w i)⁻¹) * Matrix.of fun i j => d j (w i) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, div_eq_inv_mul]
  simp only [MatrixLinearNs2526.matrixDetDef_90, matrix_linear_eq_lem_128]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  ring

theorem prod_eq_lem_364 (c : Fin n → M) (d : Fin n → Derivation ℚ M M) (w : Fin n → M) :
    MatrixLinearNs2526.matrixDetDef_90 (fun j => c j • d j) w = (∏ j, c j) * MatrixLinearNs2526.matrixDetDef_90 d w := by
  have h : (Matrix.of fun i j => (c j • d j) (w i) / w i) =
      (Matrix.of fun i j => d j (w i) / w i) * Matrix.diagonal c := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Derivation.smul_apply, smul_eq_mul]
    ring
  simp only [MatrixLinearNs2526.matrixDetDef_90]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  ring

theorem matrix_linear_eq_lem_8538 (d D' : Fin n → Derivation ℚ M M) (ξ : Fin n → M) (hξ : ∀ j, ξ j ≠ 0)
    (chain : ∀ u', matrix_linear_eq_lem_128 d u' = matrix_linear_eq_lem_128 D' u' * matrix_linear_eq_lem_128 d ξ) (w : Fin n → M) :
    MatrixLinearNs2526.matrixDetDef_90 d w =
      MatrixLinearNs2526.matrixDetDef_90 (fun j => ξ j • D' j) w * MatrixLinearNs2526.matrixDetDef_90 d ξ := by
  rw [prod_eq_lem_364, prod_eq_lem_406, prod_eq_lem_406, prod_eq_lem_406,
    chain w]
  have h : (∏ j, ξ j) * ∏ j, (ξ j)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hξ j)
  linear_combination (-(matrix_linear_eq_lem_128 D' w * matrix_linear_eq_lem_128 d ξ * ∏ i, (w i)⁻¹)) * h

end

theorem matrix_linear_eq_lem_12220 {P : Pair} {L : Type} [Field L] [CharZero L] [Algebra P.K L]
    (D : Fin P.n → Derivation ℚ L L)
    (hD : ∀ j a, D j (algebraMap P.K L a) = algebraMap P.K L (P.deriv_sum_eq_of_coeff_lem j a)) (u : Fin P.n → P.K) :
    MatrixLinearNs2526.matrixDetDef_90 D (fun i => algebraMap P.K L (u i)) = algebraMap P.K L (P.matrixDetDef_90 u) := by
  simp only [MatrixLinearNs2526.matrixDetDef_90, Pair.matrixDetDef_90]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hD, map_div₀]

theorem witt_subspace_eq_of_mvpoly_poly_lem_132 {σ K L : Type} [Field K] [Field L] (φ : K →+* L) (x : σ → K)
    (q : MvPolynomial σ ℤ) : aeval (φ ∘ x) q = φ (aeval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem matrix_linear_eq_lem_5502 {L : Type} [Field L] (x l j : L) (e : ℕ) (hx : x ≠ 0) (hj : j ≠ 0) :
    x * (l * j) ^ e * (x * j ^ e)⁻¹ = l ^ e := by
  calc x * (l * j) ^ e * (x * j ^ e)⁻¹ = l ^ e * (x * x⁻¹) * (j ^ e * (j ^ e)⁻¹) := by ring
    _ = l ^ e := by rw [mul_inv_cancel₀ hx, mul_inv_cancel₀ (pow_ne_zero e hj), mul_one, mul_one]

theorem matrix_linear_eq_lem_2312 {L : Type} [Field L] (x x' l j : L) (e : ℕ) (hx' : x' ≠ 0) (hl : l ^ e ≠ 0) :
    (x * j ^ e)⁻¹ = x' / x * l ^ e * (x' * (l * j) ^ e)⁻¹ := by
  calc (x * j ^ e)⁻¹ = (x * j ^ e)⁻¹ * (x' * x'⁻¹) * (l ^ e * (l ^ e)⁻¹) := by
        rw [mul_inv_cancel₀ hx', mul_inv_cancel₀ hl, mul_one, mul_one]
    _ = x' / x * l ^ e * (x' * (l * j) ^ e)⁻¹ := by ring

theorem matrix_linear_eq_lem_9654 {L : Type} [Field L] (x m j : L) (e : ℕ) (hj : j ≠ 0) :
    (x * m ^ e)⁻¹ = (x * j ^ e)⁻¹ * (j / m) ^ e := by
  calc (x * m ^ e)⁻¹ = (x * m ^ e)⁻¹ * (j ^ e * (j ^ e)⁻¹) := by
        rw [mul_inv_cancel₀ (pow_ne_zero e hj), mul_one]
    _ = (x * j ^ e)⁻¹ * (j / m) ^ e := by ring

theorem prod_prop_lem_10 {a : ℕ} {G : ℕ → ℕ} (hG : ArtinGaloisNs2378 a G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hT : IsPolynomialRingsLePred166 a P T) {g e : ℕ} (he : e ≤ g) {x : P.K}
    (hx : AlgOfSize g (P.x ∘ T) x) :
    AlgOfSize (G (G g)) (P.x ∘ T) (x * (∏ c, (P.x (T c))⁻¹) ^ e) := by
  classical
  let E₀ : ArtinGaloisNs758 := ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have hτ : ∀ c, AlgOfSize (G g) (P.x ∘ T) (P.x (T c)) := fun c =>
    ((hG.core_arithmetic_eq_lem_13166 E₀) g x x hx hx).2.2.2.2.1 c
  let w : Option (Fin P.n) → P.K := fun o => o.elim x (P.x ∘ T)
  have hw : ∀ l, AlgOfSize (G g) (P.x ∘ T) (w l) := by
    rintro (_ | c)
    · exact artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 1 g) hx
    · exact hτ c
  have hn := hT.2.1
  have hcard : Fintype.card (Option (Fin P.n)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)
  have IsPolyCoeffNatDegLePred6 : (Finset.univ : Finset (Fin P.n)).card * e ≤ G g := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc P.n * e ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (a + g + 2) ^ 4 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G g := hG.submodule_mem_lem_284 g
  have h1 : 1 ≤ G g := le_trans (by omega) (hG.log_le_lem_14 g)
  have hq : (∏ c, P.x (T c)) ^ e ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => P.x_ne _)
  refine (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot (G g) (Option (Fin P.n)) w _ hcard hw
    ⟨X none, ∏ c, X (some c) ^ e, mvpoly_poly_inj_le_lem_8 none h1, mvpoly_poly_mem_of_sum_lem _ some e IsPolyCoeffNatDegLePred6, ?_, ?_⟩
  · simp only [map_prod, map_pow, aeval_X, w, Option.elim, Function.comp_apply]
    rw [Finset.prod_pow]
    exact hq
  · simp only [map_prod, map_pow, aeval_X, w, Option.elim, Function.comp_apply]
    rw [Finset.prod_pow, Finset.prod_inv_distrib, inv_pow, mul_left_comm, mul_inv_cancel₀ hq, mul_one]

end MatrixLinearNs1372

open MatrixLinearNs1372 in
theorem matrix_linear_eq_lem_13376 : PolynomialRingsNs1842.MatrixLinearNs1372 := by
  classical
  intro lift core_arithmetic_eq_lem_14346 pole taylor a G G' hS model g P T e s nb t b hT hL O hO
  obtain ⟨h_le_hyp_15198, h_step_hyp_27566, he, ht, hb, ⟨i₀, hi₀⟩, log_height_le_lem_26⟩ := hL
  have hG := hS.1
  let E₀ : ArtinGaloisNs758 := ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have am := hG.core_arithmetic_eq_lem_13166 E₀
  have hg1 : g ≤ G g := hG.core_arithmetic_le_lem_262 1 g
  have hg2 : G g ≤ G (G g) := hG.core_arithmetic_le_lem_262 1 (G g)
  have hτ : ∀ c, AlgOfSize (G g) (P.x ∘ T) (P.x (T c)) := fun c =>
    (am g _ _ (hb i₀) (hb i₀)).2.2.2.2.1 c
  have hτi : ∀ c, AlgOfSize (G (G g)) (P.x ∘ T) (P.x (T c))⁻¹ := fun c =>
    (am _ _ _ (hτ c) (hτ c)).2.2.2.1
  have hquot : ∀ i i', AlgOfSize (G (G g)) (P.x ∘ T) (b i' / b i) := fun i i' => by
    rw [div_eq_mul_inv]
    exact (am (G g) _ _ (artin_galois_prop_lem_3028 hg1 (hb i')) (am g _ _ (hb i) (hb i)).2.2.2.1).2.1
  have : Nonempty (Fin nb) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (b i)
  have matrix_linear_eq_lem_7622 : b i ≠ 0 := by
    intro h0
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hi₀ h₁
  set ArtinGaloisNs3002 := b i * P.matrixDetDef_90 (P.x ∘ T) ^ e with h_step_hyp_7586
  have h_step_hyp_54428 : AlgOfSize (G (G g)) (P.x ∘ T) ArtinGaloisNs3002 := by
    rw [h_step_hyp_7586, prod_eq_lem_342 h_step_hyp_27566]
    exact prod_prop_lem_10 hG hT he (hb i)
  have h_mem_hyp_3202 : P.matrixDetDef_90 (P.x ∘ T) ≠ 0 := by
    rw [prod_eq_lem_342 h_step_hyp_27566]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  have h_ne_zero_hyp_1628 : ArtinGaloisNs3002 ≠ 0 := mul_ne_zero matrix_linear_eq_lem_7622 (pow_ne_zero _ h_mem_hyp_3202)
  obtain ⟨O', h_eq_hyp_4800⟩ := PolynomialRingsNs858.CoreArithmeticNs2054.tensor_liouville_iff_lem_76 O
  have h_step_hyp_44922 := PolynomialRingsNs858.CoreArithmeticNs2054.schemes_curves_prop_lem_1384 h_le_hyp_15198
  choose D hD using fun j => lift P.K (P.deriv_sum_eq_of_coeff_lem j)
  set φ := algebraMap P.K (AlgebraicClosure P.K)
  set y := φ ∘ P.x ∘ T
  have hQ' : ∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O' := fun q => by
    rw [show (q : AlgebraicClosure P.K) = φ q from (map_ratCast φ q).symm, h_eq_hyp_4800]
    exact hO.1 q
  have h_sum_hyp_218 : IsPolynomialRingsEqPred858 D y := fun k j => by
    show D k (φ (P.x (T j))) = _
    rw [hD, h_step_hyp_27566 j k]
    by_cases h : k = j
    · subst h; simp
    · simp [h, Ne.symm h]
  obtain ⟨α, R, h_eq_hyp_6180, h_step_hyp_45850, h_step_hyp_18912, h_mem_hyp_2030, h_step_hyp_38532⟩ :=
    model (AlgebraicClosure P.K) O' P.n (G (G g)) y hQ' h_step_hyp_44922 hT.2.1
  obtain ⟨h_mem_hyp_932, p, hp, core_arithmetic_eq_lem_15176⟩ := taylor (AlgebraicClosure P.K) O' P.n (G (G (G g))) y α D hQ' h_step_hyp_44922.1 h_sum_hyp_218 h_eq_hyp_6180
  set ξ := y - α
  set u : Fin P.n → P.K := fun l => aeval (P.x ∘ T) (p l)
  replace core_arithmetic_eq_lem_15176 : O'.valuation (MatrixLinearNs2526.matrixDetDef_90 D ξ) ≤ O'.valuation (φ (P.matrixDetDef_90 u)) :=
    core_arithmetic_eq_lem_15176.trans_eq (congrArg _ ((congrArg (MatrixLinearNs2526.matrixDetDef_90 D)
      (funext fun l => witt_subspace_eq_of_mvpoly_poly_lem_132 φ (P.x ∘ T) (p l))).trans (matrix_linear_eq_lem_12220 D hD u)))
  have h_step_hyp_5298 : matrix_linear_eq_lem_128 D ξ ≠ 0 := fun h => h_mem_hyp_932 (by rw [prod_eq_lem_406, h, zero_mul])
  obtain ⟨h_step_hyp_1366, D', hD', hchain⟩ := (core_arithmetic_eq_lem_14346 _ P.n D ξ).2 h_step_hyp_5298
  set E : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) :=
    fun j => ξ j • D' j
  have h_step_hyp_29468 : ∀ w, MatrixLinearNs2526.matrixDetDef_90 D w = MatrixLinearNs2526.matrixDetDef_90 E w * MatrixLinearNs2526.matrixDetDef_90 D ξ :=
    matrix_linear_eq_lem_8538 D D' ξ h_step_hyp_1366.ne_zero hchain
  have h_exists_hyp_14 : ∀ j k, ∃ c : ℚ, E j (ξ k) = c • ξ k := fun j k => by
    refine ⟨if j = k then 1 else 0, ?_⟩
    show (ξ j • D' j) (ξ k) = _
    rw [Derivation.smul_apply, smul_eq_mul, hD' j k]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  have hRE := fun j => h_step_hyp_38532 (E j) (h_exists_hyp_14 j)
  have h_step_hyp_21846 : ∀ (x : P.K) (m : ℕ), m ≤ G (G g) → AlgOfSize m (P.x ∘ T) x → φ x ∈ O' → φ x ∈ R :=
    fun x m hm hx hmem => h_mem_hyp_2030 _ ((PolynomialRingsNs858.CoreArithmeticNs2054.schemes_curves_iff_lem_208
      (L := AlgebraicClosure P.K) _ _ _).2 (artin_galois_prop_lem_3028 hm hx)) hmem
  have h_step_hyp_15358 : ∀ j (x : P.K) (m : ℕ), m ≤ G (G g) → AlgOfSize m (P.x ∘ T) x →
      IsIntegral R (E j (φ x) / φ x) :=
    fun j x m hm hx => (hRE j).2 _ ((PolynomialRingsNs858.CoreArithmeticNs2054.schemes_curves_iff_lem_208
      (L := AlgebraicClosure P.K) _ _ _).2 (artin_galois_prop_lem_3028 hm hx))
  set Lt := MatrixLinearNs2526.matrixDetDef_90 E y with h_le_hyp_12380
  have h_step_hyp_56406 : IsIntegral R Lt := by
    rw [h_le_hyp_12380]
    unfold MatrixLinearNs2526.matrixDetDef_90
    exact det_prop_of_matrix_lem_10 R _ fun k j => h_step_hyp_15358 j (P.x (T k)) (G g) hg2 (hτ k)
  have h_mvpoly_poly_le_hyp_6 : MatrixLinearNs2526.matrixDetDef_90 D y = φ (P.matrixDetDef_90 (P.x ∘ T)) :=
    matrix_linear_eq_lem_12220 D hD (P.x ∘ T)
  set h_eq_hyp_5862 := MatrixLinearNs2526.matrixDetDef_90 D ξ
  have h_step_hyp_20040 : φ (b i) ≠ 0 := (map_ne_zero φ).2 matrix_linear_eq_lem_7622
  have h_ne_zero_hyp_350 : φ ArtinGaloisNs3002 ≠ 0 := (map_ne_zero φ).2 h_ne_zero_hyp_1628
  set ρ := (φ (b i) * h_eq_hyp_5862 ^ e)⁻¹ with hρ
  have h_step_hyp_8886 : φ ArtinGaloisNs3002 * ρ = Lt ^ e := by
    rw [hρ, h_step_hyp_7586, map_mul, map_pow, ← h_mvpoly_poly_le_hyp_6, h_step_hyp_29468 y]
    exact matrix_linear_eq_lem_5502 _ _ _ e h_step_hyp_20040 h_mem_hyp_932
  have h_mem_hyp_1004 : ρ ∈ O' := by
    by_cases hψ : ArtinGaloisNs3002⁻¹ ∈ O
    · have h : ρ = φ ArtinGaloisNs3002⁻¹ * Lt ^ e := by
        rw [map_inv₀, ← h_step_hyp_8886, ← mul_assoc, inv_mul_cancel₀ h_ne_zero_hyp_350, one_mul]
      rw [h]
      exact O'.mul_mem _ _ ((h_eq_hyp_4800 _).2 hψ)
        (O'.pow_mem (PolynomialRingsNs858.ArtinGaloisNs12.artin_galois_mem_lem_1300 O' R h_step_hyp_18912 h_step_hyp_56406) e)
    have h_mem_hyp_2176 : ArtinGaloisNs3002 ∈ O := by simpa using (O.mem_or_inv_mem ArtinGaloisNs3002⁻¹).resolve_left hψ
    have h_mem_hyp_4030 : φ ArtinGaloisNs3002 ∈ R := h_step_hyp_21846 ArtinGaloisNs3002 _ le_rfl h_step_hyp_54428 ((h_eq_hyp_4800 _).2 h_mem_hyp_2176)
    by_cases hint : IsIntegral R ρ
    · exact PolynomialRingsNs858.ArtinGaloisNs12.artin_galois_mem_lem_1300 O' R h_step_hyp_18912 hint
    exfalso
    have h_step_hyp_2784 : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      artin_galois_prop_lem_1364 h_step_hyp_44922 R fun c => by
        show φ (P.x (T c)) ∈ R ∨ (φ (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (φ (P.x (T c))) with h | h
        · exact Or.inl (h_step_hyp_21846 _ (G g) hg2 (hτ c) h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (h_step_hyp_21846 _ (G (G g)) le_rfl (hτi c) h)
    obtain ⟨O₁, h_step_hyp_10438, h_step_hyp_63000, h_step_hyp_5844, h_step_hyp_23638⟩ := pole P.K (AlgebraicClosure P.K) (Fin P.n) P.n (P.x ∘ T) R E
      (φ ArtinGaloisNs3002) ρ hT.1 (inf_place_fin_place_eq_zero_lem P) inferInstance h_step_hyp_2784 h_step_hyp_45850 (fun j => (hRE j).1) h_mem_hyp_4030 h_ne_zero_hyp_350
      (fun j => h_step_hyp_15358 j ArtinGaloisNs3002 _ le_rfl h_step_hyp_54428) (by rw [h_step_hyp_8886]; exact h_step_hyp_56406.pow e) hint
    have hcont : SchemesCurvesSchemeNs (O₁.comap φ) t := by
      refine ⟨fun q => ?_, fun j => ?_⟩
      · rw [ValuationSubring.mem_comap, map_ratCast]
        exact h_step_hyp_63000 _ (by simpa using R.algebraMap_mem q)
      · rw [ValuationSubring.mem_comap]
        exact h_step_hyp_63000 _ (h_step_hyp_21846 _ g (hg1.trans hg2) (ht j) ((h_eq_hyp_4800 _).2 (hO.2 j)))
    obtain ⟨u', i', hu'⟩ := log_height_le_lem_26 _ h_step_hyp_10438 hcont
    set a' := b i' * P.matrixDetDef_90 u' ^ e with ha'
    have h_lt_hyp_2124 : a' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu'
      exact absurd hu' (by simp)
    have h_mem_hyp_4286 : φ a'⁻¹ ∈ O₁ := by
      rw [Valuation.one_le_val_iff _ h_lt_hyp_2124, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.mem_comap] at hu'
      exact hu'
    have h_eq_hyp_4880 : φ (b i' / b i) ∈ O₁ := by
      refine h_step_hyp_63000 _ (h_step_hyp_21846 _ _ le_rfl (hquot i i') ((h_eq_hyp_4800 _).2 ?_))
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi i') zero_le
    have h_step_hyp_27026 : MatrixLinearNs2526.matrixDetDef_90 E (fun l => φ (u' l)) ∈ O₁ := by
      unfold MatrixLinearNs2526.matrixDetDef_90
      exact det_card_mem_of_submodule_matrix_lem O₁ _ fun k j => h_step_hyp_23638 j (u' k)
    have h1 : φ (P.matrixDetDef_90 u') = MatrixLinearNs2526.matrixDetDef_90 E (fun l => φ (u' l)) * h_eq_hyp_5862 := by
      rw [← h_step_hyp_29468]
      exact (matrix_linear_eq_lem_12220 D hD u').symm
    have h_eq_hyp_3234 : φ (b i') ≠ 0 := (map_ne_zero φ).2 (left_ne_zero_of_mul h_lt_hyp_2124)
    have h_step_hyp_7808 : MatrixLinearNs2526.matrixDetDef_90 E (fun l => φ (u' l)) ^ e ≠ 0 := by
      have h2 : φ (P.matrixDetDef_90 u' ^ e) ≠ 0 := (map_ne_zero φ).2 (right_ne_zero_of_mul h_lt_hyp_2124)
      rw [map_pow, h1, mul_pow] at h2
      exact left_ne_zero_of_mul h2
    have key : ρ = φ (b i' / b i) * MatrixLinearNs2526.matrixDetDef_90 E (fun l => φ (u' l)) ^ e * φ a'⁻¹ := by
      rw [hρ, map_inv₀ φ a', ha', map_mul, map_pow, h1, map_div₀]
      exact matrix_linear_eq_lem_2312 _ _ _ _ e h_eq_hyp_3234 h_step_hyp_7808
    exact h_step_hyp_5844 (key ▸ O₁.mul_mem _ _ (O₁.mul_mem _ _ h_eq_hyp_4880 (O₁.pow_mem h_step_hyp_27026 e)) h_mem_hyp_4286)
  have h_ne_zero_hyp_826 : P.matrixDetDef_90 u ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.map_zero, le_zero_iff, Valuation.zero_iff] at core_arithmetic_eq_lem_15176
    exact h_mem_hyp_932 core_arithmetic_eq_lem_15176
  have log_height_finrank_log_le_lem_8 : ∀ l, AlgOfSize (G' g) (P.x ∘ T) (u l) := by
    intro l
    set convexMeasureDef_132 := G (G (G g))
    have h4 : convexMeasureDef_132 * convexMeasureDef_132 + convexMeasureDef_132 ≤ G^[4] g := by
      have h := hG.abelian_heights_le_lem_614 (x := convexMeasureDef_132) (y := convexMeasureDef_132) (i := 3) (b := g) (Nat.le_add_left _ _)
        (Nat.le_add_left _ _)
      exact le_trans (by nlinarith) h
    have h_le_hyp_3706 : G g ≤ convexMeasureDef_132 * convexMeasureDef_132 + convexMeasureDef_132 := le_trans (hG.core_arithmetic_le_lem_262 2 (G g)) (Nat.le_add_left _ _)
    have hcard : Fintype.card (Fin P.n) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by have := hT.2.1; omega) (Nat.le_self_pow two_ne_zero _)
    have hq := (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot (convexMeasureDef_132 * convexMeasureDef_132 + convexMeasureDef_132) (Fin P.n) (P.x ∘ T)
      (u l) hcard (fun c => artin_galois_prop_lem_3028 h_le_hyp_3706 (hτ c))
      ⟨p l, 1, hp l, mvpoly_poly_eq_lem_34, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
    exact artin_galois_prop_lem_3028 ((hG.mono h4).trans (hS.le (i := 5) (b := g) (b' := g) (by norm_num) le_rfl)) hq
  refine ⟨u, i, ⟨log_height_finrank_log_le_lem_8, h_ne_zero_hyp_826⟩, ?_⟩
  have coeff_ne_zero_of_val_lem : b i * P.matrixDetDef_90 u ^ e ≠ 0 := mul_ne_zero matrix_linear_eq_lem_7622 (pow_ne_zero _ h_ne_zero_hyp_826)
  have h_mem_hyp_3296 : h_eq_hyp_5862 / φ (P.matrixDetDef_90 u) ∈ O' := by
    rw [← O'.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ core_arithmetic_eq_lem_15176 zero_le
  rw [Valuation.one_le_val_iff _ coeff_ne_zero_of_val_lem, O.valuation_le_one_iff, ← h_eq_hyp_4800, map_inv₀, map_mul, map_pow,
    matrix_linear_eq_lem_9654 _ _ h_eq_hyp_5862 e h_mem_hyp_932]
  exact O'.mul_mem _ _ h_mem_hyp_1004 (O'.pow_mem h_mem_hyp_3296 e)

end Arithmetic2.PolynomialRingsNs1842
