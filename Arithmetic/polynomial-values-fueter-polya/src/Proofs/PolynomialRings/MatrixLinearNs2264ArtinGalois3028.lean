module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.ArtinGalois.ArtinGaloisFieldNsFieldMatrixLinear1460

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.CoreArithmeticNs144 Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686.ArtinGaloisFieldNs Matrix

section ConvexMeasureNs2232
variable {τ K : Type} [Field K]

private theorem artin_galois_prop_lem_3028 (y : τ → K) {a a' : ℕ} {x : K} (h : AlgOfSize a y x)
    (ha : a ≤ a') : AlgOfSize a' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans ha, hs.trans (Nat.pow_le_pow_right (by norm_num) ha)⟩, he⟩

private theorem matrix_linear_le_lem_1434 (y : τ → K) : AlgOfSize 1 y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨by simp, ?_⟩, by simp⟩
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  norm_num

end ConvexMeasureNs2232

variable {G : ℕ → ℕ}

private theorem polynomial_rings_prop_lem_1272 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) (E : ArtinGaloisNs758) {a : ℕ} (ha : G 1 ≤ a) :
    AlgOfSize a E.y 0 ∧ AlgOfSize a E.y 1 := by
  have h0 := matrix_linear_le_lem_1434 E.y
  have h1 := (hL.1 E 1 0 0 h0 h0).2.2.2.2.2 1 (by norm_num)
  rw [Int.cast_one] at h1
  exact ⟨artin_galois_prop_lem_3028 E.y h0 ((hG.core_arithmetic_le_lem_36 1).trans_le ha).le, artin_galois_prop_lem_3028 E.y h1 ha⟩

private theorem det_eq_of_matrix_lem_104 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) (E : ArtinGaloisNs758) {n a : ℕ}
    (M : Matrix (Fin n) (Fin n) E.K) (hn : n ≤ a) (matrix_linear_le_lem_662 : AlgOfSize a E.y 0 ∧ AlgOfSize a E.y 1)
    (hM : ∀ i j, AlgOfSize a E.y (M i j)) (i j : Fin n) :
    AlgOfSize (G (G (G a))) E.y (M⁻¹ i j) := by
  have hn' : Fintype.card (Fin n) ≤ a := by simpa using hn
  have hadj : AlgOfSize (G a) E.y (M.adjugate i j) := by
    rw [adjugate_apply]
    refine (hL.2.1 E a (Fin n)).2 _ hn' fun k l => ?_
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      exacts [matrix_linear_le_lem_662.2, matrix_linear_le_lem_662.1]
    · exact hM k l
  have diff_det_eq_of_matrix_lem_6 : AlgOfSize (G a) E.y M.det := (hL.2.1 E a (Fin n)).2 M hn' hM
  have hinv := (hL.1 E (G a) _ _ diff_det_eq_of_matrix_lem_6 diff_det_eq_of_matrix_lem_6).2.2.2.1
  have h_eq_hyp_3164 := artin_galois_prop_lem_3028 E.y hadj (hG.core_arithmetic_le_lem_36 (G a)).le
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (hL.1 E (G (G a)) _ _ hinv h_eq_hyp_3164).2.1

private theorem card_le_lem_1144 (X : ComplexAnalyticNs64) {g : ℕ} (hS : X.PolynomialRingsNs10 g) :
    Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by
  have := hS.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
  omega

private theorem polynomial_rings_prop_lem_1376 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) (X : ComplexAnalyticNs64) {g : ℕ}
    (hS : X.PolynomialRingsNs10 g) (a : Fin X.s) {x : X.K} (hx : AlgOfSize g X.y x) :
    AlgOfSize (G (G g)) X.y (X.D a x) := by
  let E : ArtinGaloisNs758 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hS.indep⟩
  have hcard := card_le_lem_1144 X hS
  have h_card_le_hyp_198 : Fintype.card E.τ ≤ G g := hcard.trans (hG.core_arithmetic_le_lem_36 g).le
  refine (hL.2.2.2.2.2.2.2.1 E (G g) (X.D a) x ⟨h_card_le_hyp_198, h_card_le_hyp_198, fun l => ?_⟩
    (artin_galois_prop_lem_3028 X.y hx (hG.core_arithmetic_le_lem_36 g).le))
  have hg : 1 ≤ g := le_trans (Fintype.card_pos_iff.mpr ⟨l⟩) hcard
  have matrix_linear_le_lem_662 := polynomial_rings_prop_lem_1272 hL hG E (hG.1 hg)
  change AlgOfSize (G g) X.y (X.D a (X.y l))
  rcases l with k | i
  · have hk : X.y (.inl k) ∈ X.κ := by
      rw [hS.base]
      exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩
    rw [X.vertical a _ hk]
    exact matrix_linear_le_lem_662.1
  · change AlgOfSize (G g) X.y (X.D a (X.T i))
    rw [X.dual]
    split_ifs
    exacts [matrix_linear_le_lem_662.2, matrix_linear_le_lem_662.1]

private theorem lin_indep_prop_lem_42 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (D : ι → Derivation ℚ K K) (u w : ι → K) (hw : ∀ l, w l ≠ 0)
    (h : ∀ k l, D k (u l) = if k = l then w l else 0) : LinearIndependent K D := by
  refine Fintype.linearIndependent_iff.mpr fun c hc l => ?_
  have h1 := congrArg (fun d : Derivation ℚ K K => d (u l)) hc
  simp only [sum_eq_lem_1534, h, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Derivation.zero_apply] at h1
  exact (mul_eq_zero.mp h1).resolve_right (hw l)

private theorem matrix_det_ne_zero_of_lin_indep_lem_8 {K : Type} [Field K] {m n : ℕ} (N : Matrix (Fin n) (Fin m) K)
    (P : Matrix (Fin m) (Fin n) K) (h : N * P = 1) :
    ∃ R : Fin n → Fin m, (P.submatrix R id).det ≠ 0 := by
  have artin_galois_le_lem_3434 : N * P = fun i => ∑ j, N i j • P j := by
    ext i l
    simp [mul_apply, Finset.sum_apply]
  have key :
      (N * P).det = ∑ f : Fin n → Fin m, (∏ i, N i (f i)) * (P.submatrix f id).det := by
    rw [artin_galois_le_lem_3434]
    change (detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).toMultilinearMap
      (fun i => ∑ j, N i j • P j) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  have h1 : ∑ f : Fin n → Fin m, (∏ i, N i (f i)) * (P.submatrix f id).det ≠ 0 := by
    rw [← key, h, det_one]
    exact one_ne_zero
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨f, right_ne_zero_of_mul hf⟩

theorem polynomial_rings_eq_lem_3280 : IsMatrixLinearEqPred406 := by
  intro dual h_step_hyp_38376 G G' h_step_hyp_58680 hL X g hS
  have hG := h_step_hyp_58680.1
  let E : ArtinGaloisNs758 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hS.indep⟩
  have hcard := card_le_lem_1144 X hS
  have hsg : X.s ≤ g := le_trans (by simp) hcard
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {x : X.K} (i : ℕ), i ≤ 99 → AlgOfSize (G^[i] g) X.y x →
      AlgOfSize (G' g) X.y x :=
    fun i hi hx => artin_galois_prop_lem_3028 X.y hx (h_step_hyp_58680.le le_rfl hi)
  refine ⟨fun ξ hξ diff_det_eq_of_matrix_lem_6 => ?_, fun b t ht hind => ?_⟩
  · set M : Matrix (Fin X.s) (Fin X.s) X.K := Matrix.of fun a i => X.D a (ξ i) / ξ i with hM
    have hdet' : M.det ≠ 0 := diff_det_eq_of_matrix_lem_6
    let D : Fin X.s → Derivation ℚ X.K X.K := fun c => ∑ a, M⁻¹ c a • X.D a
    have hD : IsArtinGaloisPropPred130 X.κ D ξ := by
      refine ⟨fun c x hx => ?_, fun c j => ?_⟩
      · change (∑ a, M⁻¹ c a • X.D a) x = 0
        rw [sum_eq_lem_1534]
        exact Finset.sum_eq_zero fun a _ => by rw [X.vertical a x hx, mul_zero]
      · change (∑ a, M⁻¹ c a • X.D a) (ξ j) / ξ j = _
        have h2 := congrFun (congrFun (nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet')) c) j
        rw [mul_apply, one_apply] at h2
        rw [sum_eq_lem_1534, Finset.sum_div]
        simp_rw [mul_div_assoc]
        exact h2
    have h_ne_zero_hyp_416 : ∀ j, ξ j ≠ 0 := fun j hj => by
      have h1 := hD.2 j j
      rw [hj, div_zero] at h1
      simp at h1
    have h_ne_zero_hyp_490 : ∀ c j, D c (ξ j) = if c = j then ξ j else 0 := fun c j => by
      have h1 := hD.2 c j
      rw [div_eq_iff (h_ne_zero_hyp_416 j)] at h1
      rw [h1]
      split_ifs <;> simp
    refine ⟨D, hD, hD.1, lin_indep_prop_lem_42 D ξ ξ h_ne_zero_hyp_416 h_ne_zero_hyp_490, fun c i => ?_⟩
    have zmodDef_48 : D c (X.T i) = M⁻¹ c i := by
      change (∑ a, M⁻¹ c a • X.D a) (X.T i) = _
      simp [X.dual]
    rw [zmodDef_48]
    have hg1 : 1 ≤ g := le_trans (Nat.one_le_iff_ne_zero.mpr (Fin.pos c).ne') hsg
    have h_step_hyp_1538 : ∀ a i, AlgOfSize (G (G (G (G g)))) X.y (M a i) := fun a i => by
      have h_eq_hyp_8248 := polynomial_rings_prop_lem_1376 hL hG X hS a (hξ i)
      have h_step_hyp_30254 := artin_galois_prop_lem_3028 X.y (hξ i) (hG.core_arithmetic_le_lem_262 2 g)
      have hinv := (hL.1 E (G (G g)) _ _ h_step_hyp_30254 h_step_hyp_30254).2.2.2.1
      have h_eq_hyp_1258 := artin_galois_prop_lem_3028 X.y h_eq_hyp_8248 (hG.core_arithmetic_le_lem_36 _).le
      have := (hL.1 E (G (G (G g))) _ _ h_eq_hyp_1258 hinv).2.1
      rw [hM, of_apply, div_eq_mul_inv]
      exact this
    have matrix_linear_le_lem_662 := polynomial_rings_prop_lem_1272 hL hG E (a := G (G (G (G g))))
      ((hG.1 hg1).trans (hG.core_arithmetic_le_lem_262 3 (G g)))
    exact mvpoly_poly_ideal_exists_lem_42 7 (by norm_num) (det_eq_of_matrix_lem_104 hL hG E M (hsg.trans (hG.core_arithmetic_le_lem_262 4 g)) matrix_linear_le_lem_662 h_step_hyp_1538 c i)
  · classical
    obtain ⟨B, hsub, hB⟩ :=
      exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) hind.to_subtype_range
    obtain ⟨D', hD'⟩ := dual X.K X.κ B Subtype.val hB
    let F : Fin b → Derivation ℚ X.K X.K := fun k => D' ⟨t k, hsub ⟨k, rfl⟩⟩
    have hF : ∀ k l, F k (t l) = if k = l then 1 else 0 := fun k l => by
      have h := hD'.2 ⟨t k, hsub ⟨k, rfl⟩⟩ ⟨t l, hsub ⟨l, rfl⟩⟩
      by_cases artin_galois_exists_lem_838 : k = l
      · subst artin_galois_exists_lem_838
        simpa using h
      · have coeff_ne_zero_of_val_lem : (⟨t k, hsub ⟨k, rfl⟩⟩ : B) ≠ ⟨t l, hsub ⟨l, rfl⟩⟩ :=
          fun e => artin_galois_exists_lem_838 (hind.injective (congrArg Subtype.val e))
        simpa [artin_galois_exists_lem_838, coeff_ne_zero_of_val_lem] using h
    have matrix_linear_eq_lem_5150 := h_step_hyp_38376 X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩
    let P : Matrix (Fin X.s) (Fin b) X.K := Matrix.of fun j l => X.D j (t l)
    let N : Matrix (Fin b) (Fin X.s) X.K := Matrix.of fun k j => F k (X.T j)
    have h_eq_zero_hyp_4 : N * P = 1 := by
      ext k l
      have h := congrArg (fun d : Derivation ℚ X.K X.K => d (t l)) (matrix_linear_eq_lem_5150 (F k) (hD'.1 _))
      simp only [sum_eq_lem_1534] at h
      rw [mul_apply, one_apply, ← hF, h]
      rfl
    obtain ⟨R, hR⟩ := matrix_det_ne_zero_of_lin_indep_lem_8 N P h_eq_zero_hyp_4
    have h_inj_hyp_206 : Function.Injective R := by
      intro r₁ r₂ h
      by_contra coeff_ne_zero_of_val_lem
      exact hR (det_zero_of_row_eq coeff_ne_zero_of_val_lem (by ext l; simp [h]))
    have hbs : b ≤ X.s := by simpa using Fintype.card_le_of_injective R h_inj_hyp_206
    set Q := P.submatrix R id with hQ
    let D : Fin b → Derivation ℚ X.K X.K := fun k => ∑ r, Q⁻¹ k r • X.D (R r)
    have h_step_hyp_24056 : ∀ k l, D k (t l) = if k = l then 1 else 0 := fun k l => by
      have h2 := congrFun (congrFun (nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hR)) k) l
      rw [mul_apply, one_apply] at h2
      change (∑ r, Q⁻¹ k r • X.D (R r)) (t l) = _
      rw [sum_eq_lem_1534]
      exact h2
    refine ⟨D, ⟨fun k x hx => ?_, h_step_hyp_24056⟩, fun k x hx => ?_,
      lin_indep_prop_lem_42 D t 1 (fun _ => one_ne_zero) (by simpa using h_step_hyp_24056), fun k i => ?_⟩
    · change (∑ r, Q⁻¹ k r • X.D (R r)) x = 0
      rw [sum_eq_lem_1534]
      exact Finset.sum_eq_zero fun r _ => by rw [X.vertical _ x hx, mul_zero]
    · change (∑ r, Q⁻¹ k r • X.D (R r)) x = 0
      rw [sum_eq_lem_1534]
      exact Finset.sum_eq_zero fun r _ => by rw [X.vertical _ x hx, mul_zero]
    · have hg1 : 1 ≤ g := le_trans (Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne') hsg
      by_cases h : ∃ r, R r = i
      · obtain ⟨r₀, rfl⟩ := h
        have zmodDef_48 : D k (X.T (R r₀)) = Q⁻¹ k r₀ := by
          change (∑ r, Q⁻¹ k r • X.D (R r)) (X.T (R r₀)) = _
          simp [X.dual, h_inj_hyp_206.eq_iff]
        rw [zmodDef_48]
        have h_step_hyp_1538 : ∀ r l, AlgOfSize (G (G g)) X.y (Q r l) := fun r l =>
          polynomial_rings_prop_lem_1376 hL hG X hS (R r) (ht l)
        have matrix_linear_le_lem_662 := polynomial_rings_prop_lem_1272 hL hG E (a := G (G g)) ((hG.1 hg1).trans (hG.core_arithmetic_le_lem_36 _).le)
        exact mvpoly_poly_ideal_exists_lem_42 5 (by norm_num)
          (det_eq_of_matrix_lem_104 hL hG E Q ((hbs.trans hsg).trans (hG.core_arithmetic_le_lem_262 2 g)) matrix_linear_le_lem_662 h_step_hyp_1538 k r₀)
      · simp only [not_exists] at h
        have zmodDef_48 : D k (X.T i) = 0 := by
          change (∑ r, Q⁻¹ k r • X.D (R r)) (X.T i) = _
          rw [sum_eq_lem_1534]
          exact Finset.sum_eq_zero fun r _ => by simp [X.dual, h r]
        rw [zmodDef_48]
        exact artin_galois_prop_lem_3028 X.y (matrix_linear_le_lem_1434 X.y)
          (h_step_hyp_58680.le (i := 0) hg1 (by norm_num))

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
