module

public import Proofs.Galois.GaloisNumberFieldAlgHomDefs
public import Proofs.Galois.GaloisNumberFieldAlgHom15
public import Proofs.Measure.MeasureIntegrableIntegralEq50
public import Proofs.Galois.GaloisNumberFieldAlgHom30

@[expose] public section

namespace aux_sym_10207.AuxNs404

open aux_sym_9833 aux_sym_9833.Field.AuxNs305
open scoped NNReal

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem of_alg_hom_nnreal_lem_25 {w : AuxNs1686 L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : AuxStruct286} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.AuxNs3532 sc (q α) (a α)}
    {R R' D D' ε ε' : ℝ} (aux_sym_5952 : AuxNs1108 w J R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    AuxNs1108 w J R' D' ε' := by
  intro X hX
  obtain ⟨y, hy, hd⟩ := aux_sym_5952 X hX
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hD⟩,
    hd.trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))⟩

noncomputable def expDef_44 (h η : ℝ) (K s h_step_9047 : ℕ) : ℝ :=
  h * Real.exp ((((K : ℤ) - s - h_step_9047 : ℤ) : ℝ) * η)

theorem aux_lem_26694 {K s h_step_9047 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (G : ℤ → ℕ)
    (hG : ∀ k, G k ≠ 0 → 0 ≤ k ∧ k < h_step_9047) (hs : s + h_step_9047 ≤ K) :
    aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (auxDef_8130 K s (aux_decl_442 h_step_9047 G))) h η =
      aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 G) (expDef_44 h η K s h_step_9047) η := by
  have e : aux_decl_442 h_step_9047 G = fun j : ℕ => G ((h_step_9047 : ℤ) - 1 - j) := rfl
  rw [e, aux_lem_12806 K s h_step_9047 G hG hs, expDef_44, ← exp_eq_lem_45 (aux_sym_2427.aux_decl_583 G) hh hη]
  rfl

theorem of_alg_hom_lem_85 (D : AuxNs6532 F) (e : ι → F) (num start : ι → ℕ) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L))
    {K h_step_9047 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_9047) (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_9047)
    (hs : ∀ k, start k + h_step_9047 ≤ K) (k : ι) (a : F) (r : Fin (D.Q (num k)))
    (ν : Fin (D.aux_sym_2312 (num k)) ⊕ Fin (D.aux_sym_7990 (num k))) (τ' : L ≃ₐ[ℚ] L) :
    aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (auxDef_8130 K (start k) (algHomDef_137 L D num aux_sym_5829 h_step_9047 ⟨k, a, r, ν⟩ τ'))) h η =
      aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (algHomDef_45 L (D.g (num k)) (D.g' (num k)) (aux_sym_5829 k) ν τ'))
        (expDef_44 h η K (start k) h_step_9047) η := by
  have hG : ∀ i, algHomDef_45 L (D.g (num k)) (D.g' (num k)) (aux_sym_5829 k) ν τ' i ≠ 0 → 0 ≤ i ∧ i < h_step_9047 := by
    intro i hi
    rcases ν with t | t
    · simp only [algHomDef_45] at hi
      split_ifs at hi with hτ
      · exact hg _ _ _ hi
      · exact absurd rfl hi
    · exact hg' _ _ _ _ hi
  have aux_sym_5952 : algHomDef_137 L D num aux_sym_5829 h_step_9047 ⟨k, a, r, ν⟩ τ' =
      aux_decl_442 h_step_9047 (algHomDef_45 L (D.g (num k)) (D.g' (num k)) (aux_sym_5829 k) ν τ') := by
    rcases ν with t | t
    · simp only [algHomDef_137, algHomDef_45]
      split_ifs <;> rfl
    · rfl
  rw [aux_sym_5952]
  exact aux_lem_26694 hh hη _ hG (hs k)

def auxDef_11458 (D : AuxNs6532 F) (num : ι → ℕ) :
    (Σ b : (Σ k : ι, F × Fin (D.Q (num k))), Fin (D.aux_sym_2312 (num b.1)) ⊕ Fin (D.aux_sym_7990 (num b.1))) ≃ auxDef_5289 D num where
  toFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
  invFun n := ⟨⟨n.1, n.2.1, n.2.2.1⟩, n.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem of_alg_hom_nnreal_lem_24 {w : AuxNs1686 L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : AuxStruct286} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a a' : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (aux_sym_9233 : a = a') {R D ε : ℝ}
    (hP : ∀ J' : ∀ α, w.AuxNs3532 sc (q α) (a' α), AuxNs1108 w J' R D ε) (J : ∀ α, w.AuxNs3532 sc (q α) (a α)) :
    AuxNs1108 w J R D ε := by
  subst aux_sym_9233
  exact hP J

theorem card_sum_of_alg_hom_lem_3 (D : AuxNs6532 F) (e : ι → F) (num start : ι → ℕ) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L))
    {K h_step_9047 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_9047) (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_9047)
    (hs : ∀ k, start k + h_step_9047 ≤ K) (w : AuxNs1686 L) (sc : AuxStruct286) (q : ℕ) [NeZero q] {R ε : ℝ}
    (aux_sym_9604 : ι → ℝ)
    (hcol : ∀ k, ∀ J : ∀ ν : Fin (D.aux_sym_2312 (num k)) ⊕ Fin (D.aux_sym_7990 (num k)), w.AuxNs3532 sc ((fun _ => q) ν)
        fun τ' => aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (algHomDef_45 L (D.g (num k)) (D.g' (num k)) (aux_sym_5829 k) ν τ'))
          (expDef_44 h η K (start k) h_step_9047) η,
      AuxNs1108 w J R (aux_sym_9604 k) ε)
    (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hRT : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * R ≤ sc.T)
    (hN : (Fintype.card (auxDef_5289 D num) : ℝ) ≤ sc.T) (aux_sym_10160 : w.aux_sym_9065 ^ 10 ≤ sc.T)
    (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (J : ∀ n : auxDef_5289 D num, w.AuxNs3532 sc ((fun _ => q) n) fun τ' =>
      aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (auxDef_8130 K (start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ'))) h η) :
    AuxNs1108 w J (2 * w.aux_sym_9065 * Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) * R + 1)
      (∑ k, (Fintype.card F * D.Q (num k) : ℕ) * aux_sym_9604 k + w.aux_sym_9065 * sc.T ^ 3)
      (4 * w.aux_sym_9065 * (ε + 1 / sc.T)) := by
  have hb : ∀ b : (Σ k : ι, F × Fin (D.Q (num k))),
      AuxNs1108 w (fun ν : Fin (D.aux_sym_2312 (num b.1)) ⊕ Fin (D.aux_sym_7990 (num b.1)) => J (auxDef_11458 D num ⟨b, ν⟩)) R (aux_sym_9604 b.1) ε := by
    rintro ⟨k, x, r⟩
    refine of_alg_hom_nnreal_lem_24 L (a' := fun ν τ' => aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583
      (algHomDef_45 L (D.g (num k)) (D.g' (num k)) (aux_sym_5829 k) ν τ')) (expDef_44 h η K (start k) h_step_9047) η) ?_ (hcol k) _
    funext ν τ'
    exact of_alg_hom_lem_85 L D e num start aux_sym_5829 hh hη hg hg' hs k x r ν τ'
  have hN' : (Fintype.card (Σ b : (Σ k : ι, F × Fin (D.Q (num k))),
      Fin (D.aux_sym_2312 (num b.1)) ⊕ Fin (D.aux_sym_7990 (num b.1))) : ℝ) ≤ sc.T := by
    rw [Fintype.card_congr (auxDef_11458 D num)]
    exact hN
  have hS := card_sum_of_alg_hom_lem_2 w (fun b ν => J (auxDef_11458 D num ⟨b, ν⟩)) (fun b => aux_sym_9604 b.1) hR hε hRT hN' aux_sym_10160 hΛ hb
  have hsum : ∑ b : (Σ k : ι, F × Fin (D.Q (num k))), aux_sym_9604 b.1 =
      ∑ k, ((Fintype.card F * D.Q (num k) : ℕ) : ℝ) * aux_sym_9604 k := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hS
  exact GaloisNumberFieldNs61.of_alg_hom_nnreal_lem_16 (auxDef_11458 D num) J hS

end aux_sym_10207.AuxNs404
