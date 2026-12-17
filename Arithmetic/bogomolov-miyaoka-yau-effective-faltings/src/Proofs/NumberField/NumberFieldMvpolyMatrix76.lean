import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56
import Proofs.NumberField.NumberFieldDerivationMvpolyLe4

noncomputable section

namespace aux_sym_5167.AuxNs436

open aux_sym_4157 NumberField Height MvPolynomial Module Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479
open aux_sym_5167.V.aux_sym_6479.aux_sym_340 aux_sym_5167.V.AuxNs1934
open Fintype (card)

namespace AuxNs6499

theorem of_finset_lem_287 {Φ τ : Type} {E : Finset Nat.Primes} {Λ Λ' : ℝ} {f : Φ → ℚ} {m : Φ → τ → ℚ}
    (h : auxDef_7966 E Λ f m) (hΛ : Λ ≤ Λ') : auxDef_7966 E Λ' f m :=
  ⟨fun φ a => (h.1 φ a).trans (Real.exp_le_exp.2 hΛ), h.2⟩

theorem of_finset_lem_274 {Φ τ τ' : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → τ → ℚ}
    (h : auxDef_7966 E Λ f m) (σ : τ' → τ) : auxDef_7966 E Λ f fun φ => m φ ∘ σ := by
  refine ⟨fun φ a => h.1 φ (σ a), fun q => ?_⟩
  obtain ⟨ρ, h0, h1, h2⟩ := h.2 q
  exact ⟨ρ ∘ σ, fun hq => by rw [h0 hq]; rfl, fun a => h1 (σ a), fun φ a => h2 φ (σ a)⟩

theorem aux_sym_505 (E : Finset Nat.Primes) : 0 ≤ aux_sym_127 E :=
  Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)

theorem aux_le_lem_9571 {g s : ℕ} {J : ℝ} (hs : s ≤ g) (aux_sym_5952 : 2 * ((g : ℝ) + 1) * (g + 1) ≤ J) :
    J / (((4 * g + 2 : ℕ) : ℝ) + 1) + s ≤ J / (g + 1) := by
  have hs' : (s : ℝ) ≤ g := by exact_mod_cast hs
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : (0 : ℝ) < ((4 * g + 2 : ℕ) : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < g + 1 := by positivity
  rw [div_add' _ _ _ h1.ne', div_le_div_iff₀ h1 h2]
  push_cast
  have h3 : (s : ℝ) * (4 * g + 3) * (g + 1) ≤ g * (4 * g + 3) * (g + 1) := by
    have : (0 : ℝ) ≤ (4 * g + 3) * (g + 1) := by positivity
    nlinarith
  have h4 : (g : ℝ) * (4 * g + 3) * (g + 1) ≤ 2 * (g + 1) * (g + 1) * (3 * g + 2) := by
    have e : 2 * ((g : ℝ) + 1) * (g + 1) * (3 * g + 2) - g * (4 * g + 3) * (g + 1) =
        (g + 1) * (2 * g ^ 2 + 7 * g + 4) := by ring
    have : (0 : ℝ) ≤ (g + 1) * (2 * g ^ 2 + 7 * g + 4) := by positivity
    linarith
  have h5 : 2 * ((g : ℝ) + 1) * (g + 1) * (3 * g + 2) ≤ J * (3 * g + 2) :=
    mul_le_mul_of_nonneg_right aux_sym_5952 (by positivity)
  nlinarith

theorem aux_sym_10940 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) : 4 * g + 2 ≤ G^[1] g := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := hG.2 g
  simp only [Function.iterate_one]
  nlinarith

theorem aux_le_lem_2121 {G G' : ℕ → ℕ} (hL : Lift G G') {X : AuxStruct121} {g : ℕ} {J : ℝ} (hd : X.aux_decl_607 G' g J) :
    2 * ((g : ℝ) + 1) * (g + 1) ≤ J := by
  have hG := hL.1
  obtain ⟨g', hg', h_step_26619, -⟩ := hd.2.2
  have hk := aux_sym_10940 hG g
  have h1 : 2 * (g + 1) * (g + 1) ≤ G^[1 + 1] g := hG.aux_sym_351 (by omega) (by omega)
  have h2 : G^[1 + 1] g ≤ G' g' := (hG.aux_sym_3857 (by norm_num : 1 + 1 ≤ 99) hg').trans (hL.2 g')
  have h3 : (((2 * (g + 1) * (g + 1) : ℕ)) : ℝ) ≤ J := le_trans (by exact_mod_cast h1.trans h2) h_step_26619.1
  push_cast at h3
  linarith

theorem matrix_sum_lem_2 {m s : ℕ} (t : Fin m → ℚ) (c : Fin m → Fin s → ℚ) (e : Matrix (Fin s) (Fin s) ℚ)
    (r : Fin (m + s) → ℚ) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks (diagonal t) (Matrix.of c * e) 0 e) *ᵥ r =
      Sum.elim (fun k => t k * r (Fin.castAdd s k) + ∑ a, c k a * (e *ᵥ fun b => r (Fin.natAdd m b)) a)
        (e *ᵥ fun b => r (Fin.natAdd m b)) ∘ finSumFinEquiv.symm := by
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, fromBlocks_mulVec]
  congr 1
  have hl : r ∘ finSumFinEquiv ∘ Sum.inl = fun k => r (Fin.castAdd s k) := by
    funext k; simp
  have hr : r ∘ finSumFinEquiv ∘ Sum.inr = fun b => r (Fin.natAdd m b) := by
    funext b; simp
  rw [Function.comp_assoc, Function.comp_assoc, hl, hr]
  congr 1
  · funext k
    simp [← mulVec_mulVec, mulVec, dotProduct, diagonal_apply, ite_mul]
  · simp

theorem matrix_det_ne_zero_lem_24 {m s : ℕ} {t : Fin m → ℚ} (ht : ∀ k, t k ≠ 0) (c : Fin m → Fin s → ℚ)
    {e : Matrix (Fin s) (Fin s) ℚ} (he : e.det ≠ 0) :
    (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (diagonal t) (Matrix.of c * e) 0 e)).det ≠ 0 := by
  rw [det_reindex_self, det_fromBlocks_zero₂₁, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => ht k) he

theorem sum_eq_of_matrix_det_lem_3 {s : ℕ} {e : Matrix (Fin s) (Fin s) ℚ} (he : e.det ≠ 0) (c : Fin s → ℚ) (r : Fin s → ℚ) :
    ∑ a, (c ᵥ* e⁻¹) a * (e *ᵥ r) a = ∑ a, c a * r a := by
  have hu : IsUnit e.det := isUnit_iff_ne_zero.2 he
  change dotProduct (c ᵥ* e⁻¹) (e *ᵥ r) = dotProduct c r
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul e hu, Matrix.vecMul_one]

end AuxNs6499

open AuxNs6499 in
theorem aux_lem_6936 : auxDef_5627 := by
  intro mono level approx G G' hL values lifts free X A E Φ g J hd hf aux_sym_8036
  have hG := hL.1
  have hg₁ : g ≤ 4 * g + 2 := by omega
  have hk := aux_sym_10940 hG g
  have hlift : ∀ n ≤ 99, ∀ b, G^[n] b ≤ G' b := fun n hn b => (hG.aux_sym_3857 hn le_rfl).trans (hL.2 b)
  have hr : X.AuxNs1374 (4 * g + 2) (G (4 * g + 2)) J :=
    aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.AuxStruct121.aux_lem_18281 X mono values hG hg₁ hk
      (fun b _ => hlift _ (by norm_num) b) hd
  have hd₁ : X.aux_decl_607 G (4 * g + 2) J := mono G G' X g _ 1 J hG hg₁ hk (fun b _ => hlift _ (by norm_num) b) hd
  obtain ⟨Φ', h_step_43071, hsub⟩ := level X g Φ hd.1 hf
  have hmem : ∀ f ∈ Φ, f ∈ Φ' := fun f h_step_54281 => hsub f h_step_54281 (aux_sym_8036 f h_step_54281)
  choose t ht hc using lifts X A Φ' _ J hr h_step_43071
  obtain ⟨e, he, hp⟩ := free X E Φ _ J hd₁ (aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_8730 hf hg₁) aux_sym_8036
  have h_step_24673 := aux_sym_505 E
  have happ : ∀ (k : Fin X.m) (w : Option Nat.Primes), ∃ c : Fin X.s → ℚ, ∀ φ : Φ,
      aux_sym_5179 w (t k * X.row A.aux_sym_1508 φ (Fin.castAdd X.s k) + ∑ a, c a * (e *ᵥ X.row X.D φ) a) ≤
        bound (aux_sym_127 E + J / (((4 * g + 2 : ℕ) : ℝ) + 1)) w := by
    intro k w
    obtain ⟨c', hc'⟩ := hc k w
    refine ⟨c' ᵥ* e⁻¹, fun φ => ?_⟩
    rw [sum_eq_of_matrix_det_lem_3 he]
    exact (hc' φ (hmem φ φ.2)).trans
      (aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.AuxStruct121.aux_lem_7618 (le_add_of_nonneg_left h_step_24673) w)
  obtain ⟨c, hcp⟩ := approx Φ (Fin X.m) (Fin X.s) E _ (fun f : Φ => X.z.val f)
    (fun f => e *ᵥ X.row X.D f) (fun f k => t k * X.row A.aux_sym_1508 f (Fin.castAdd X.s k)) hp happ
  have aux_sym_6589 : ∀ f : Φ, (fun b => X.row A.aux_sym_1508 f (Fin.natAdd X.m b)) = X.row X.D f := by
    intro f; funext b; simp [AuxStruct121.row, A.vertical]
  refine ⟨_, matrix_det_ne_zero_lem_24 ht c he, ?_⟩
  have key : (fun f : Φ => reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (diagonal t) (Matrix.of c * e) 0 e) *ᵥ X.row A.aux_sym_1508 f) =
      fun f : Φ => (Sum.elim (fun k => t k * X.row A.aux_sym_1508 f (Fin.castAdd X.s k) +
        ∑ a, c k a * (e *ᵥ X.row X.D f) a) (e *ᵥ X.row X.D f)) ∘ finSumFinEquiv.symm := by
    funext f
    rw [matrix_sum_lem_2, aux_sym_6589]
  have hs : X.s ≤ g := by have := hd.1.card_le; omega
  rw [key]
  refine of_finset_lem_287 (of_finset_lem_274 hcp finSumFinEquiv.symm) ?_
  have := aux_le_lem_9571 hs (aux_le_lem_2121 hL hd)
  simp only [Fintype.card_fin]
  linarith

end aux_sym_5167.AuxNs436
