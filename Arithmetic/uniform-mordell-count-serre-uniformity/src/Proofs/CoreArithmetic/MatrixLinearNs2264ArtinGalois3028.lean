module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.ArtinGalois.MatrixLinearNs30SumMem2000

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open Matrix Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.CoreArithmeticNs144 Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686.MatrixLinearNs30

private theorem artin_galois_prop_lem_3028 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hg : g ≤ g') (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

private theorem det_prop_of_matrix_card_lem {G G' : ℕ → ℕ} (hG : Lift G G') (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (X : ComplexAnalyticNs64) (g : ℕ)
    (hX : X.PolynomialRingsNs10 g) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι X.K)
    (hcard : Fintype.card ι ≤ g)
    (hM : ∀ i j, AlgOfSize g X.y (M i j)) : AlgOfSize (G' g) X.y M.det := by
  have hS : Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w := hX
  let E : ArtinGaloisNs758 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }
  have h : AlgOfSize (G g) E.y M.det := (hL.2.1 E g ι).2 M hcard hM
  have hle : G g ≤ G' g := (hG.1.core_arithmetic_le_lem_2330 (i := 1) (j := 99) (by norm_num) le_rfl).trans (hG.2 g)
  exact artin_galois_prop_lem_3028 hle h

theorem core_arithmetic_eq_lem_20932 : IsMatrixLinearEqPred386 := by
  intro matrix_linear_eq_lem_5150 G G' hG hL X b r g t D v hX h_step_hyp_47926 hD hDf core_arithmetic_eq_lem_15176 hvt
  classical
  have hXD : MatrixLinearNs2526.TorusFourierNs6 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have h_le_hyp_1510 : ∀ d : Derivation ℚ X.K X.K, (∀ x ∈ X.κ, d x = 0) →
      ∀ y, d y = ∑ j, d (X.T j) * X.D j y := by
    intro d hd y
    have h := DFunLike.congr_fun (matrix_linear_eq_lem_5150 X.K X.κ X.s X.T X.D X.basis hXD d hd) y
    rw [sum_mem_lem_2000] at h
    simpa using h
  let w : Fin b ⊕ Fin r → Derivation ℚ X.K X.K := Sum.elim D v
  have h_mem_hyp_782 : ∀ c, ∀ x ∈ X.κ, w c x = 0 := by
    rintro (a | m) x hx
    exacts [hD.1 a x hx, core_arithmetic_eq_lem_15176.1 m x hx]
  have hw : ∀ c y, w c y = ∑ j, w c (X.T j) * X.D j y := fun c y => h_le_hyp_1510 (w c) (h_mem_hyp_782 c) y
  let e : Fin b ⊕ Fin r ≃ Fin X.s := finSumFinEquiv.trans (finCongr h_step_hyp_47926)
  let N : Matrix (Fin b ⊕ Fin r) (Fin b ⊕ Fin r) X.K := of fun c c' => w c (X.T (e c'))
  refine ⟨N.det, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨y, hy0, hy⟩ := (Matrix.exists_vecMul_eq_zero_iff).mpr h0
    have hsum : ∀ x, ∑ c, y c * w c x = 0 := by
      intro x
      have h1 : ∀ c, w c x = ∑ c', N c c' * X.D (e c') x := by
        intro c
        rw [hw c x, ← e.sum_comp]
        rfl
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c' _ => ?_
      have h2 : (y ᵥ* N) c' = 0 := by rw [hy]; rfl
      simp only [vecMul, dotProduct] at h2
      calc ∑ c, y c * (N c c' * X.D (e c') x) = (∑ c, y c * N c c') * X.D (e c') x := by
            rw [Finset.sum_mul]; simp only [mul_assoc]
        _ = 0 := by rw [h2, zero_mul]
    have hl : ∀ a, y (Sum.inl a) = 0 := by
      intro a
      have h := hsum (t a)
      simpa [Fintype.sum_sum_type, w, hD.2, hvt] using h
    have hr : ∀ m, y (Sum.inr m) = 0 := by
      refine Fintype.linearIndependent_iff.mp core_arithmetic_eq_lem_15176.2.1 (fun m => y (Sum.inr m)) ?_
      ext x
      have h := hsum x
      rw [sum_mem_lem_2000]
      simpa [Fintype.sum_sum_type, w, hl] using h
    exact hy0 (funext fun c => by cases c with | inl a => exact hl a | inr m => exact hr m)
  · have hS : Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w := hX
    have hs : X.s ≤ g := by have := hS.card_le; omega
    refine det_prop_of_matrix_card_lem hG hL X g hX N (by simp; omega) ?_
    rintro (a | m) c'
    · exact hDf.2.2 a _
    · exact core_arithmetic_eq_lem_15176.2.2 m _
  · intro ξ E hE B hB
    have hcard : Nat.card ↥(Set.range B)ᶜ = r := by
      have h1 := Nat.card_congr (Equiv.Set.sumCompl (Set.range B))
      rw [Nat.card_sum, ← Nat.card_congr (Equiv.ofInjective B hB)] at h1
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 ⊢
      omega
    let polynomialRingsDef_244 : ↥(Set.range B)ᶜ ≃ Fin r :=
      (Fintype.equivFin _).trans (finCongr (by rw [← Nat.card_eq_fintype_card]; exact hcard))
    let σ : Fin b ⊕ Fin r ≃ Fin X.s :=
      (Equiv.sumCongr (Equiv.ofInjective B hB) polynomialRingsDef_244.symm).trans (Equiv.Set.sumCompl (Set.range B))
    have hσ : ∀ a, σ (Sum.inl a) = B a := fun a => by simp [σ]
    let B' : Fin r → Fin X.s := fun m => σ (Sum.inr m)
    refine ⟨B', fun τ hτ => ?_⟩
    let u : Fin b ⊕ Fin r → X.K := Sum.elim τ (ξ ∘ B')
    have h_val_ne_zero_hyp_4 : ∀ m a, v m (τ a) = 0 := fun m a =>
      artin_galois_eq_zero_lem_310 X.κ t (v m) (core_arithmetic_eq_lem_15176.1 m) (hvt m) (hτ a)
    have h1 : abelianHeightsDef_608 D τ * abelianHeightsDef_608 v (ξ ∘ B') = (of fun c i => w c (u i) / u i).det := by
      have h : (of fun c i => w c (u i) / u i) = fromBlocks (of fun a a' => D a (τ a') / τ a')
          (of fun a m => D a (ξ (B' m)) / ξ (B' m)) 0
          (of fun m m' => v m (ξ (B' m')) / ξ (B' m')) := by
        ext (a | m) (a' | m') <;> simp [w, u, h_val_ne_zero_hyp_4]
      rw [h, det_fromBlocks_zero₂₁]
      rfl
    have h2 : (of fun c i => w c (u i) / u i) = N * of fun c i => X.D (e c) (u i) / u i := by
      ext c i
      rw [mul_apply]
      simp only [of_apply, N]
      rw [hw c (u i), Finset.sum_div, ← e.sum_comp]
      exact Finset.sum_congr rfl fun c' _ => by ring
    let Q : Matrix (Fin X.s) (Fin X.s) X.K := of fun j k => X.D j (ξ k) / ξ k
    let P : Matrix (Fin X.s) (Fin X.s) X.K := of fun i k => E i (X.T k)
    have hPQ : P * Q = 1 := by
      ext i l
      rw [mul_apply]
      simp only [P, Q, of_apply]
      have h := hE.2 i l
      rw [h_le_hyp_1510 (E i) (hE.1 i) (ξ l), Finset.sum_div] at h
      rw [one_apply, ← h]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hQP : Q * P = 1 := _root_.mul_eq_one_comm.mp hPQ
    have hDE : ∀ j y, X.D j y = ∑ k, Q j k * E k y := by
      intro j y
      calc X.D j y = ∑ k, (1 : Matrix (Fin X.s) (Fin X.s) X.K) j k * X.D k y := by simp [one_apply]
        _ = ∑ k, (Q * P) j k * X.D k y := by rw [hQP]
        _ = ∑ k, Q j k * E k y := by
          simp only [mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [h_le_hyp_1510 (E k) (hE.1 k) y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [P, of_apply]
          ring
    let schemesCurvesDef_258 : Matrix (Fin b ⊕ Fin r) (Fin b ⊕ Fin r) X.K := of fun c i => E (σ c) (u i) / u i
    have h3 : (of fun c i => X.D (e c) (u i) / u i) = Q.submatrix e σ * schemesCurvesDef_258 := by
      ext c i
      rw [mul_apply]
      simp only [of_apply, submatrix_apply, schemesCurvesDef_258]
      rw [hDE (e c) (u i), Finset.sum_div, ← σ.sum_comp]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [Q, of_apply]
      ring
    have h4 : schemesCurvesDef_258.det = abelianHeightsDef_608 (E ∘ B) τ := by
      have h : schemesCurvesDef_258 = fromBlocks (of fun a a' => E (B a) (τ a') / τ a') 0
          (of fun m a' => E (B' m) (τ a') / τ a') 1 := by
        ext (a | m) (a' | m')
        · simp [schemesCurvesDef_258, u, hσ]
        · simp only [schemesCurvesDef_258, u, of_apply, Sum.elim_inr, Function.comp_apply, B', fromBlocks_apply₁₂,
            Matrix.zero_apply]
          rw [hE.2]
          simp [σ.injective.eq_iff]
        · simp [schemesCurvesDef_258, u, B']
        · simp only [schemesCurvesDef_258, u, of_apply, Sum.elim_inr, Function.comp_apply, B', fromBlocks_apply₂₂]
          rw [hE.2]
          simp [σ.injective.eq_iff, Matrix.one_apply]
      rw [h, det_fromBlocks_zero₁₂, det_one, mul_one]
      rfl
    have hQ : (Q.submatrix e σ).det ^ 2 = abelianHeightsDef_608 X.D ξ ^ 2 := det_eq_of_matrix_lem_8 Q e σ
    rw [h1, h2, det_mul, h3, det_mul, h4]
    linear_combination (N.det ^ 2 * abelianHeightsDef_608 (E ∘ B) τ ^ 2) * hQ

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
