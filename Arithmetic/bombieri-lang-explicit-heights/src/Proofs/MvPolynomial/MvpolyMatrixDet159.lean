module

public import Proofs.MvPolynomial.MvpolyMatrixDet157

public section

namespace aux_sym_5167.AuxNs3151.AuxNs963

open MvPolynomial

theorem of_mvpoly_lem_221 {K : Type} [Field K] {n : ℕ} {α π : Type} {a N₀ m : ℕ}
    (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K) (hω : ∀ e, (ω e).IsHomogeneous m)
    (hl : ∀ p, (l p).IsHomogeneous 1) (A : Fin a → α) (B : Fin N₀ → π) :
    (mvpolyProdDef_5 ω l A B).IsHomogeneous (N₀ + a * m) := by
  have h := (IsHomogeneous.prod Finset.univ (fun i => ω (A i)) (fun _ => m) fun i _ => hω (A i)).mul
    (IsHomogeneous.prod Finset.univ (fun j => l (B j)) (fun _ => 1) fun j _ => hl (B j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [add_comm]
  exact h

theorem eq_of_mvpoly_matrix_lem_24 {K : Type} [Field K] {n : ℕ} {α π : Type} {a N₀ : ℕ} (G : Matrix (Fin n) (Fin n) K)
    (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K) (A : Fin a → α) (B : Fin N₀ → π) :
    mvpolyProdDef_5 (fun e => subst G (ω e)) (fun p => subst G (l p)) A B = subst G (mvpolyProdDef_5 ω l A B) := by
  simp only [mvpolyProdDef_5, subst, map_mul, map_prod]

theorem aux_le_lem_10707 {V Z Q Q' P R : ℝ} (n e f : ℕ) (hV : 0 ≤ V) (aux_sym_5944 : 0 ≤ Z) (hQ' : 0 ≤ Q')
    (hP : 0 ≤ P) (h_step_50093 : Z ≤ Q * P) (hQ : Q' ^ n = Q ^ e) (hB : Q' * V * Z ^ f ≤ R) :
    V ^ n * Z ^ (n * f + e) ≤ R ^ n * P ^ e := by
  have h_step_17208 : 0 ≤ Q' * V * Z ^ f := by positivity
  calc V ^ n * Z ^ (n * f + e) = V ^ n * (Z ^ f) ^ n * Z ^ e := by rw [pow_add, mul_comm n f, pow_mul]; ring
    _ ≤ V ^ n * (Z ^ f) ^ n * (Q * P) ^ e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_5944 h_step_50093 e) (by positivity)
    _ = (Q' * V * Z ^ f) ^ n * P ^ e := by rw [mul_pow Q P, ← hQ]; ring
    _ ≤ R ^ n * P ^ e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_step_17208 hB n) (by positivity)

theorem aux_eq_lem_7666 (m N₀ : ℕ) : (m + 1) * (2 * N₀ + 1) - N₀ = N₀ + (2 * N₀ + 1) * m + 1 :=
  Nat.sub_eq_of_eq_add (by ring)

theorem aux_lem_20925 : auxDef_10307 := by
  intro h_step_42618 h_step_7956 h_step_5138 h_step_40869 h_step_49374 h_step_34158 h_step_19722 h_step_23787 F _ _ r ι ρ deg hρ s n N₀ D τ hτ
  have hN : N₀ ≤ (s.m + 1) * (2 * N₀ + 1) := by nlinarith
  obtain ⟨Λ, hΛ, hB⟩ := h_step_23787 F r ι ρ s n N₀ (2 * N₀ + 1) D τ hN
  refine ⟨Λ, hΛ, ?_⟩
  intro v z y b b₀ aux_sym_10991 htan hzb hmax aux_sym_7039
  obtain ⟨G, c, h_step_41736, aux_sym_6395⟩ := h_step_42618 F v r n z y b aux_sym_7039 hzb
  obtain ⟨hrank, hconj⟩ := h_step_34158 F n (N₀ + (2 * N₀ + 1) * s.m) D τ hτ
  have h_step_48908 := h_step_7956 F r ι ρ deg hρ n z y G c htan
  have h_step_22265 : ∀ j l, v ((fun j => ∑ k, G j k • y k + c j • z) j l) ≤ 1 := by
    intro j l
    simpa [Finset.sum_apply, smul_eq_mul] using h_step_41736 j l
  obtain ⟨hB₁, hB₂⟩ := hB v z _ b b₀ aux_sym_10991 h_step_48908 hzb hmax h_step_22265
  obtain ⟨hdir, aux_sym_8385⟩ := h_step_5138 F r ι ρ s n z y G c b₀ htan
  have aux_sym_8200 : ∀ k, (mvpolyProdDef_5 (mvpolyAevalSumDef_2 s z y b₀) (aux_sym_4174 z y) (aux_sym_10991 k).1 (aux_sym_10991 k).2).IsHomogeneous
      (N₀ + (2 * N₀ + 1) * s.m) := fun k =>
    of_mvpoly_lem_221 _ _ (h_step_40869 F r ι ρ s n z y b₀) (h_step_49374 F r n z y).1 _ _
  have hΔ : (mvpolyMatrixEvalDef τ fun k => mvpolyProdDef_5 (mvpolyAevalSumDef_2 s z (fun j => ∑ k, G j k • y k + c j • z) b₀)
      (aux_sym_4174 z (fun j => ∑ k, G j k • y k + c j • z)) (aux_sym_10991 k).1 (aux_sym_10991 k).2).det =
      LinearMap.det (auxDef_2944 G.transpose (N₀ + (2 * N₀ + 1) * s.m)) *
        (mvpolyMatrixEvalDef τ fun k => mvpolyProdDef_5 (mvpolyAevalSumDef_2 s z y b₀) (aux_sym_4174 z y) (aux_sym_10991 k).1 (aux_sym_10991 k).2).det := by
    rw [← hconj G.transpose _ aux_sym_8200]
    congr 2
    funext k
    rw [← eq_of_mvpoly_matrix_lem_24]
    congr 1
    · funext e; exact hdir e
    · funext p; exact aux_sym_8385 p
  have aux_sym_5406 : v (LinearMap.det (auxDef_2944 G.transpose (N₀ + (2 * N₀ + 1) * s.m))) ^ n =
      v G.det ^ ((N₀ + (2 * N₀ + 1) * s.m) * D) := by
    rw [← map_pow, h_step_19722 F n _ G.transpose, hrank, Matrix.det_transpose, map_pow]
  have hP : 0 ≤ ⨆ I, v (matrixDetDef_6 z y I) := Real.iSup_nonneg fun I => v.nonneg _
  rw [hΔ, map_mul, aux_eq_lem_7666] at hB₁ hB₂
  have aux_sym_4200 : ∀ R : ℝ, (R * v (z b₀) ^ ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) ^ n =
      R ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) := fun R => by
    rw [mul_pow, ← pow_mul, mul_comm _ n]
  refine ⟨?_, fun hna => ?_⟩
  · rw [← aux_sym_4200]
    exact aux_le_lem_10707 n _ _ (v.nonneg _) (v.nonneg _) (v.nonneg _) hP aux_sym_6395 aux_sym_5406 hB₁
  · rw [← aux_sym_4200]
    exact aux_le_lem_10707 n _ _ (v.nonneg _) (v.nonneg _) (v.nonneg _) hP aux_sym_6395 aux_sym_5406 (hB₂ hna)

end aux_sym_5167.AuxNs3151.AuxNs963
