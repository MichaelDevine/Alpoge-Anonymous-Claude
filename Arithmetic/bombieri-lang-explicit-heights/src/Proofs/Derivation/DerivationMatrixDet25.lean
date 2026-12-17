module
public import Proofs.Derivation.DerivationMvpolyMatrix
public import Proofs.General.AuxLeLemmas21
public import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEq12

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open Matrix aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs289 aux_sym_5167.V.aux_sym_6479.AuxNs3730.AuxStruct11

private theorem aux_sym_10705 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hg : g ≤ g') (h : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

private theorem det_of_matrix_card_lem {G G' : ℕ → ℕ} (hG : Lift G G') (hL : AuxNs32.AuxNs263 G) (X : AuxStruct121) (g : ℕ)
    (hX : X.AuxNs32 g) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι X.K)
    (hcard : Fintype.card ι ≤ g)
    (hM : ∀ i j, aux_sym_9536 g X.y (M i j)) : aux_sym_9536 (G' g) X.y M.det := by
  have hS : AuxNs302 g X.toAuxStruct16 X.y X.c X.w := hX
  let E : AuxNs1828 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }
  have h : aux_sym_9536 (G g) E.y M.det := (hL.2.1 E g ι).2 M hcard hM
  have hle : G g ≤ G' g := (hG.1.aux_sym_3857 (i := 1) (j := 99) (by norm_num) le_rfl).trans (hG.2 g)
  exact aux_sym_10705 hle h

theorem aux_lem_27068 : auxDef_3218 := by
  intro aux_sym_4200 G G' hG hL X b r g t D v hX h_step_42392 hD hDf aux_sym_6589 hvt
  classical
  have hXD : AuxNs5957.AuxNs1177 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have h_step_5570 : ∀ d : Derivation ℚ X.K X.K, (∀ x ∈ X.κ, d x = 0) →
      ∀ y, d y = ∑ j, d (X.T j) * X.D j y := by
    intro d hd y
    have h := DFunLike.congr_fun (aux_sym_4200 X.K X.κ X.s X.T X.D X.basis hXD d hd) y
    rw [sum_eq_of_derivation_lem_32] at h
    simpa using h
  let w : Fin b ⊕ Fin r → Derivation ℚ X.K X.K := Sum.elim D v
  have h_step_9594 : ∀ c, ∀ x ∈ X.κ, w c x = 0 := by
    rintro (a | m) x hx
    exacts [hD.1 a x hx, aux_sym_6589.1 m x hx]
  have hw : ∀ c y, w c y = ∑ j, w c (X.T j) * X.D j y := fun c y => h_step_5570 (w c) (h_step_9594 c) y
  let e : Fin b ⊕ Fin r ≃ Fin X.s := finSumFinEquiv.trans (finCongr h_step_42392)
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
      refine Fintype.linearIndependent_iff.mp aux_sym_6589.2.1 (fun m => y (Sum.inr m)) ?_
      ext x
      have h := hsum x
      rw [sum_eq_of_derivation_lem_32]
      simpa [Fintype.sum_sum_type, w, hl] using h
    exact hy0 (funext fun c => by cases c with | inl a => exact hl a | inr m => exact hr m)
  · have hS : AuxNs302 g X.toAuxStruct16 X.y X.c X.w := hX
    have hs : X.s ≤ g := by have := hS.card_le; omega
    refine det_of_matrix_card_lem hG hL X g hX N (by simp; omega) ?_
    rintro (a | m) c'
    · exact hDf.2.2 a _
    · exact aux_sym_6589.2.2 m _
  · intro ξ E hE B hB
    have hcard : Nat.card ↥(Set.range B)ᶜ = r := by
      have h1 := Nat.card_congr (Equiv.Set.sumCompl (Set.range B))
      rw [Nat.card_sum, ← Nat.card_congr (Equiv.ofInjective B hB)] at h1
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 ⊢
      omega
    let aux_sym_2158 : ↥(Set.range B)ᶜ ≃ Fin r :=
      (Fintype.equivFin _).trans (finCongr (by rw [← Nat.card_eq_fintype_card]; exact hcard))
    let σ : Fin b ⊕ Fin r ≃ Fin X.s :=
      (Equiv.sumCongr (Equiv.ofInjective B hB) aux_sym_2158.symm).trans (Equiv.Set.sumCompl (Set.range B))
    have hσ : ∀ a, σ (Sum.inl a) = B a := fun a => by simp [σ]
    let B' : Fin r → Fin X.s := fun m => σ (Sum.inr m)
    refine ⟨B', fun τ hτ => ?_⟩
    let u : Fin b ⊕ Fin r → X.K := Sum.elim τ (ξ ∘ B')
    have h_step_4463 : ∀ m a, v m (τ a) = 0 := fun m a =>
      eq_zero_of_intermediate_field_derivation_lem_5 X.κ t (v m) (aux_sym_6589.1 m) (hvt m) (hτ a)
    have h1 : aux_sym_7846 D τ * aux_sym_7846 v (ξ ∘ B') = (of fun c i => w c (u i) / u i).det := by
      have h : (of fun c i => w c (u i) / u i) = fromBlocks (of fun a a' => D a (τ a') / τ a')
          (of fun a m => D a (ξ (B' m)) / ξ (B' m)) 0
          (of fun m m' => v m (ξ (B' m')) / ξ (B' m')) := by
        ext (a | m) (a' | m') <;> simp [w, u, h_step_4463]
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
      rw [h_step_5570 (E i) (hE.1 i) (ξ l), Finset.sum_div] at h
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
          rw [h_step_5570 (E k) (hE.1 k) y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [P, of_apply]
          ring
    let aux_sym_3363 : Matrix (Fin b ⊕ Fin r) (Fin b ⊕ Fin r) X.K := of fun c i => E (σ c) (u i) / u i
    have h3 : (of fun c i => X.D (e c) (u i) / u i) = Q.submatrix e σ * aux_sym_3363 := by
      ext c i
      rw [mul_apply]
      simp only [of_apply, submatrix_apply, aux_sym_3363]
      rw [hDE (e c) (u i), Finset.sum_div, ← σ.sum_comp]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [Q, of_apply]
      ring
    have h4 : aux_sym_3363.det = aux_sym_7846 (E ∘ B) τ := by
      have h : aux_sym_3363 = fromBlocks (of fun a a' => E (B a) (τ a') / τ a') 0
          (of fun m a' => E (B' m) (τ a') / τ a') 1 := by
        ext (a | m) (a' | m')
        · simp [aux_sym_3363, u, hσ]
        · simp only [aux_sym_3363, u, of_apply, Sum.elim_inr, Function.comp_apply, B', fromBlocks_apply₁₂,
            Matrix.zero_apply]
          rw [hE.2]
          simp [σ.injective.eq_iff]
        · simp [aux_sym_3363, u, B']
        · simp only [aux_sym_3363, u, of_apply, Sum.elim_inr, Function.comp_apply, B', fromBlocks_apply₂₂]
          rw [hE.2]
          simp [σ.injective.eq_iff, Matrix.one_apply]
      rw [h, det_fromBlocks_zero₁₂, det_one, mul_one]
      rfl
    have hQ : (Q.submatrix e σ).det ^ 2 = aux_sym_7846 X.D ξ ^ 2 := det_eq_of_matrix_lem_2 Q e σ
    rw [h1, h2, det_mul, h3, det_mul, h4]
    linear_combination (N.det ^ 2 * aux_sym_7846 (E ∘ B) τ ^ 2) * hQ

end aux_sym_5167.V.AuxNs1934.AuxNs5464
