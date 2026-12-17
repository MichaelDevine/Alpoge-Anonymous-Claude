module
public import Proofs.Derivation.DerivationMatrixDet3
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq25
public import Proofs.Derivation.DerivationMatrixDet28
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_4157 Module Matrix aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.AuxNs370
open aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs57 (matrixDef_69 det_ne_zero_of_derivation_ring_hom_lem eq_of_derivation_ring_hom_lem_14 eq_of_matrix_det_lem_56
  eq_of_derivation_ring_hom_lem_33)
open Fintype (card)

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x :=
  let ⟨H, h0, hb, hz⟩ := hx; ⟨H, h0, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem aux_lem_19447 {τ K : Type} [CommRing K] {y : τ → K} {g : ℕ} (hg : 1 ≤ g) :
    aux_sym_9536 g y (0 : K) := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · simpa [MvPolynomial.support_X, MvPolynomial.coeff_X] using Nat.one_le_two_pow

private theorem aux_sym_7553 {X : AuxStruct121} {g g' : ℕ} (h : g ≤ g') (hX : X.AuxNs32 g) : X.AuxNs32 g' :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans h, fun j => aux_sym_10705 h (hX.size.1 j),
    fun l => aux_sym_10705 h (hX.size.2.1 l), fun i => aux_sym_10705 h (hX.size.2.2 i)⟩

private theorem aux_sym_6680 {X : AuxStruct121} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (aux_sym_5952 : 0 ≤ J) (hX : X.aux_sym_7257 g J) :
    X.aux_sym_7257 g' J :=
  have e : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) aux_sym_5952
  ⟨fun l => (hX.1 l).trans e, fun i => (hX.2 i).trans e⟩

private theorem aux_sym_1765 {X : AuxStruct121} {g g' : ℕ} {Φ : Finset X.K} (h : g ≤ g') (hΦ : X.AuxNs2493 g Φ) :
    X.AuxNs2493 g' Φ :=
  ⟨⟨hΦ.1.1.trans h, fun x hx => aux_sym_10705 h (hΦ.1.2 x hx)⟩, hΦ.2⟩

private theorem aux_sym_6036 {X : AuxStruct121} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K} (h : g ≤ g')
    (aux_sym_6589 : X.AuxNs670 g v) : X.AuxNs670 g' v :=
  ⟨aux_sym_6589.1, aux_sym_6589.2.1, fun a i => aux_sym_10705 h (aux_sym_6589.2.2 a i)⟩

private def auxDef_4941 (X : AuxStruct121) (h : AlgebraicIndependent ℚ X.y) : AuxNs1828 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := h

private theorem aux_sym_5779 {G : ℕ → ℕ} (hL : AuxNs32.AuxNs263 G) {X : AuxStruct121} (hi : AlgebraicIndependent ℚ X.y) {g : ℕ}
    {a b : X.K} (ha : aux_sym_9536 g X.y a) (hb : aux_sym_9536 g X.y b) :
    aux_sym_9536 (G g) X.y (a + b) ∧ aux_sym_9536 (G g) X.y (a * b) ∧ aux_sym_9536 (G g) X.y (-a) ∧
      aux_sym_9536 (G g) X.y a⁻¹ ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → aux_sym_9536 (G g) X.y (m : X.K) :=
  let ⟨h1, h2, h3, h4, _, aux_sym_10106⟩ := hL.1 (auxDef_4941 X hi) g a b ha hb; ⟨h1, h2, h3, h4, aux_sym_10106⟩

private theorem aux_lem_17735 {G : ℕ → ℕ} (hL : AuxNs32.AuxNs263 G) {X : AuxStruct121} (hi : AlgebraicIndependent ℚ X.y) {g : ℕ}
    (hg : 1 ≤ g) : aux_sym_9536 (G g) X.y (0 : X.K) ∧ aux_sym_9536 (G g) X.y (1 : X.K) := by
  have hm := (aux_sym_5779 hL hi (aux_lem_19447 hg) (aux_lem_19447 hg)).2.2.2.2
  exact ⟨by simpa using hm 0 (by simp), by simpa using hm 1 (by simpa using Nat.one_le_two_pow)⟩

private theorem of_derivation_lem_206 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (hD : derivationDef_119 G) {X : AuxStruct121}
    {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hX : X.AuxNs32 g) (aux_sym_6589 : X.AuxNs670 g v) {f : X.K}
    (hf : aux_sym_9536 g X.y f) (a : Fin r) : aux_sym_9536 (G^[3] g) X.y (v a f / f) := by
  have hf₁ : aux_sym_9536 (G g) X.y f := aux_sym_10705 (hG.aux_sym_117 g).le hf
  have hvf : aux_sym_9536 (G (G g)) X.y (v a f) :=
    aux_sym_10705 (hG.aux_sym_117 _).le ((hD X g (Fin r) v hX aux_sym_6589).2.1 a f hf)
  rw [div_eq_mul_inv]
  exact (aux_sym_5779 hL hX.indep hvf (aux_sym_5779 hL hX.indep hf₁ hf₁).2.2.2.1).2.1

private theorem of_matrix_det_lem_41 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {X : AuxStruct121}
    (hi : AlgebraicIndependent ℚ X.y) {g r : ℕ} (hg : 1 ≤ g) (hr : 2 * r ≤ G g)
    (M N : Matrix (Fin r) (Fin r) X.K) (γ : Fin r → X.K) (hM : M.det ≠ 0)
    (hMs : ∀ a k, aux_sym_9536 g X.y (M a k)) (h_step_38299 : ∀ a k, aux_sym_9536 g X.y (N a k))
    (hγ : ∀ k, aux_sym_9536 g X.y (γ k)) (k : Fin r) : aux_sym_9536 (G^[4] g) X.y ((M⁻¹ *ᵥ (N *ᵥ γ)) k) := by
  classical
  set A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) X.K := Matrix.fromBlocks M (-N) 0 1 with h_step_53407
  set b : Fin r ⊕ Fin r → X.K := Sum.elim 0 γ with h_step_48490
  set x : Fin r → X.K := M⁻¹ *ᵥ (N *ᵥ γ) with h_step_5469
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 (by
    rwa [h_step_53407, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one])
  have h_step_43492 : A *ᵥ Sum.elim x γ = b := by
    rw [h_step_53407, Matrix.fromBlocks_mulVec]
    funext p
    rcases p with a | l
    · have hx : M *ᵥ x = N *ᵥ γ := by
        rw [h_step_5469, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), Matrix.one_mulVec]
      have e1 : (Sum.elim x γ ∘ Sum.inl) = x := rfl
      have e2 : (Sum.elim x γ ∘ Sum.inr) = γ := rfl
      simp only [Sum.elim_inl, e1, e2, hx, Matrix.neg_mulVec, add_neg_cancel, h_step_48490, Pi.zero_apply]
    · simp only [Sum.elim_inr, show (Sum.elim x γ ∘ Sum.inr) = γ from rfl, Matrix.zero_mulVec,
        Matrix.one_mulVec, zero_add, h_step_48490]
  have hy : Sum.elim x γ = A.det⁻¹ • Matrix.cramer A b := by
    have : Sum.elim x γ = A⁻¹ *ᵥ b := by
      rw [← h_step_43492, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
    rw [this, Matrix.inv_def, Matrix.smul_mulVec, Matrix.cramer_eq_adjugate_mulVec, Ring.inverse_eq_inv']
  have hxk : x k = A.det⁻¹ * (A.updateCol (Sum.inl k) b).det := by
    simpa [Matrix.cramer_apply] using congrFun hy (Sum.inl k)
  obtain ⟨h0, h1⟩ := aux_lem_17735 hL hi hg
  have up : ∀ {z : X.K}, aux_sym_9536 g X.y z → aux_sym_9536 (G g) X.y z := fun hz => aux_sym_10705 (aux_sym_8606.aux_sym_117 hG g).le hz
  have hAs : ∀ p q, aux_sym_9536 (G g) X.y (A p q) := by
    intro p q
    rcases p with a | l <;> rcases q with c | c
    · exact up (hMs a c)
    · exact (aux_sym_5779 hL hi (h_step_38299 a c) (h_step_38299 a c)).2.2.1
    · exact h0
    · simp only [h_step_53407, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs; exacts [h1, h0]
  have hbs : ∀ p, aux_sym_9536 (G g) X.y (b p) := fun p => by
    rcases p with a | l; exacts [h0, up (hγ l)]
  have hcard : Fintype.card (Fin r ⊕ Fin r) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have aux_sym_6395 : aux_sym_9536 (G (G g)) X.y A.det := (hL.2.1 (auxDef_4941 X hi) (G g) (Fin r ⊕ Fin r)).2 A hcard hAs
  have h_step_43057 : aux_sym_9536 (G (G g)) X.y (A.updateCol (Sum.inl k) b).det := by
    refine (hL.2.1 (auxDef_4941 X hi) (G g) (Fin r ⊕ Fin r)).2 _ hcard fun p q => ?_
    rw [Matrix.updateCol_apply]
    split_ifs; exacts [hbs p, hAs p q]
  have hinv : aux_sym_9536 (G (G (G g))) X.y A.det⁻¹ := (aux_sym_5779 hL hi aux_sym_6395 aux_sym_6395).2.2.2.1
  have h_step_47605 : aux_sym_9536 (G (G (G g))) X.y (A.updateCol (Sum.inl k) b).det := aux_sym_10705 (aux_sym_8606.aux_sym_117 hG _).le h_step_43057
  show aux_sym_9536 (G (G (G (G g)))) X.y (x k)
  rw [hxk]
  exact (aux_sym_5779 hL hi hinv h_step_47605).2.1

private theorem aux_le_lem_9477 (a b : ℚ) : ht (a / b) ≤ ht a + ht b := by
  simp only [ht, Module.finrank_self, Nat.cast_one, div_one]
  rw [div_eq_mul_inv]
  refine (Height.logHeight₁_mul_le a b⁻¹).trans (le_of_eq ?_)
  rw [Height.logHeight₁_inv]

private theorem eq_of_matrix_lem_285 {K : Type} [Field K] (z : aux_sym_5167.V.AuxStruct13 K ℚ) {r : ℕ} (M : Matrix (Fin r) (Fin r) K)
    (x : Fin r → K) (hM : ∀ a k, M a k ∈ z.A) (hx : ∀ k, x k ∈ z.A) (a : Fin r) :
    z.val ((M *ᵥ x) a) = ((M.map z.val) *ᵥ fun k => z.val (x k)) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.sum_lem_4 z _ _ fun k _ => z.A.mul_mem (hM a k) (hx k)]
  exact Finset.sum_congr rfl fun k _ => aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_585 z (hM a k) (hx k)

private theorem aux_le_lem_1612 {G G₁ H G' : ℕ → ℕ} (hA : aux_decl_571 G G₁ H G') :
    aux_sym_8606 G ∧ aux_sym_8606 H ∧ (∀ b, G^[99] b ≤ G₁ b) ∧ (∀ n b, G^[n] b ≤ H^[n] b) ∧ ∀ b, H^[99] b ≤ G' b := by
  obtain ⟨⟨hG, h_step_16868⟩, h_step_11085, hH, h_step_6764⟩ := hA
  have hle : ∀ b, G b ≤ H b := fun b =>
    (hG.aux_sym_3857 (i := 1) (j := 99) (by norm_num) le_rfl).trans ((h_step_16868 b).trans (h_step_11085 b))
  refine ⟨hG, hH, h_step_16868, fun n => ?_, h_step_6764⟩
  induction n with
  | zero => exact fun b => le_rfl
  | succ n ih =>
    intro b
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hle _).trans (hH.1 (ih b))

private theorem aux_le_lem_9630 {H G' : ℕ → ℕ} (hH : aux_sym_8606 H) (h_step_6764 : ∀ b, H^[99] b ≤ G' b) {X : AuxStruct121} {g : ℕ} {J : ℝ}
    (hX : X.aux_decl_607 G' g J) : ((H^[99] g : ℕ) : ℝ) ≤ J ∧ 0 ≤ J ∧ 1 ≤ J := by
  obtain ⟨-, -, g', hg', hs, -⟩ := hX
  have h₁ : H^[99] g ≤ G' g' := (hH.aux_sym_3857 le_rfl hg').trans (h_step_6764 g')
  have h₂ : ((H^[99] g : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast h₁) hs.1
  have h₄ : (1 : ℝ) ≤ J := le_trans (by exact_mod_cast le_trans (by omega) (hH.aux_le_lem_9459 99 g)) h₂
  exact ⟨h₂, by linarith, h₄⟩

private theorem aux_lem_16385 (aux_sym_3526 : auxDef_9063) {G G' : ℕ → ℕ} (values : AuxNs1781 G) (hG : aux_sym_8606 G) {X : AuxStruct121}
    {g k : ℕ} {J : ℝ} (hGG' : ∀ b ≥ g, G^[k + 4] b ≤ G' b) (hX : X.aux_decl_607 G' g J) :
    X.AuxNs1374 (G^[k] g) (G (G^[k] g)) J ∧ X.aux_decl_607 G (G^[k + 1] g) J := by
  have hD : X.aux_decl_607 G (G^[k + 1] g) J :=
    aux_sym_3526 G G' X g (G^[k + 1] g) (k + 1) J hG (hG.aux_sym_582 _ _) le_rfl
      (fun b hb => by simpa [show k + 1 + 3 = k + 4 by omega] using hGG' b hb) hX
  obtain ⟨-, -, aux_sym_8119, hgen⟩ := (values X (G^[k + 1] g) J).1 hD
  have aux_sym_5952 : 0 ≤ J := let ⟨_, _, _, _, hs, _⟩ := hX; le_trans (Nat.cast_nonneg _) hs.1
  have he : G (G^[k] g) = G^[k + 1] g := (Function.iterate_succ_apply' G k g).symm
  exact ⟨⟨aux_sym_7553 (hG.aux_sym_582 k g) hX.1, aux_sym_6680 (hG.aux_sym_582 k g) aux_sym_5952 hX.2.1, he ▸ aux_sym_8119,
    he ▸ hgen⟩, hD⟩

private theorem aux_le_lem_297 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g r n : ℕ} (hr : r ≤ g) (hn : n ≤ g) :
    n ^ r ≤ G^[1] g :=
  (Nat.pow_le_pow_left (by omega) r).trans ((Nat.pow_le_pow_right (by omega) (by omega :
    r ≤ g + 2)).trans (hG.2 g))

private theorem aux_le_lem_8071 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g r n : ℕ} {J : ℝ} (aux_sym_5952 : 1 ≤ J) (hr : r ≤ g)
    (hn : n ≤ g) : 2 * (g * J + r + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J)) ≤ ((G^[12] g : ℕ) : ℝ) * J := by
  have hP : n ^ r * r ≤ G^[9] g :=
    hG.up (hG.aux_sym_351 (aux_le_lem_297 hG hr hn) (hr.trans (hG.aux_sym_582 1 g))) (by norm_num)
  have hP' : n ^ r * r * G^[9] g ≤ G^[10] g := hG.aux_sym_351 hP le_rfl
  have h2 : 2 ≤ G^[1] g := by
    have := hG.aux_le_lem_2123 g
    simp only [Function.iterate_one]; omega
  have h2g : 2 * g ≤ G^[10] g := hG.up (hG.aux_sym_351 h2 (hG.aux_sym_582 1 g)) (by norm_num)
  have hs : 2 * g + n ^ r * r * G^[9] g ≤ G^[11] g := hG.aux_sym_266 h2g hP'
  have hN : 2 * (2 * g + n ^ r * r * G^[9] g) ≤ G^[12] g :=
    hG.aux_sym_351 (hG.up h2 (by norm_num)) hs
  have aux_sym_3331 : ((2 * (2 * g + n ^ r * r * G^[9] g) : ℕ) : ℝ) ≤ ((G^[12] g : ℕ) : ℝ) := by exact_mod_cast hN
  have h_step_35628 : (0 : ℝ) ≤ J := by linarith
  have h_step_23810 : (r : ℝ) ≤ g * J := by
    have : (r : ℝ) ≤ g := by exact_mod_cast hr
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  calc 2 * (g * J + r + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J))
      ≤ 2 * (g * J + g * J + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J)) := by linarith
    _ = ((2 * (2 * g + n ^ r * r * G^[9] g) : ℕ) : ℝ) * J := by push_cast; ring
    _ ≤ ((G^[12] g : ℕ) : ℝ) * J := mul_le_mul_of_nonneg_right aux_sym_3331 h_step_35628

private theorem aux_le_lem_4655 {G H : ℕ → ℕ} (hH : aux_sym_8606 H) (hGH : ∀ n b, G^[n] b ≤ H^[n] b)
    {g g₁ : ℕ} {J : ℝ} (hg₁ : g₁ ≤ H (G^[12] g)) (aux_sym_5952 : ((H^[99] g : ℕ) : ℝ) ≤ J) :
    3 / 2 * ((G (G^[10] g₁) : ℕ) : ℝ) ≤ J / (g + 1) := by
  have ha : G (G^[10] g₁) ≤ H^[24] g := by
    rw [← Function.iterate_succ_apply' G 10 g₁]
    refine (hGH 11 g₁).trans ?_
    have h1 : g₁ ≤ H^[13] g := by
      refine hg₁.trans ?_
      rw [Function.iterate_succ_apply']
      exact hH.1 (hGH 12 g)
    have h2 := (hH.1.iterate 11) h1
    rwa [← Function.iterate_add_apply] at h2
  have hg : g + 1 ≤ H^[24] g := le_trans (by omega) (hH.aux_le_lem_9459 24 g)
  have h2 : 2 ≤ H^[25] g := le_trans (by omega) (hH.aux_le_lem_9459 25 g)
  have hm : (g + 1) * H^[24] g ≤ H^[25] g := hH.aux_sym_351 hg le_rfl
  have aux_sym_3668 : 2 * ((g + 1) * H^[24] g) ≤ H^[99] g := hH.up (hH.aux_sym_351 h2 hm) (by norm_num)
  have h_step_38824 : (2 : ℝ) * ((g + 1) * ((G (G^[10] g₁) : ℕ) : ℝ)) ≤ J := by
    have h3 : ((2 * ((g + 1) * G (G^[10] g₁)) : ℕ) : ℝ) ≤ ((H^[99] g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (g + 1) ha)).trans aux_sym_3668
    push_cast at h3
    linarith
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  rw [le_div_iff₀ hg0]
  have hx : (0 : ℝ) ≤ ((G (G^[10] g₁) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem aux_le_lem_1572 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g r n g₁ : ℕ} (hr : r ≤ g) (hn : n ≤ g)
    (hg₁ : G^[12] g ≤ g₁) : n + n ^ r * (r * r * 2) ≤ G^[8] g₁ := by
  have aux_sym_5406 := aux_le_lem_297 hG hr hn
  have h2 : 2 ≤ G^[1] g := by
    have := hG.aux_le_lem_2123 g
    simp only [Function.iterate_one]; omega
  have h_step_12771 : r * r ≤ G^[1] g := hG.aux_sym_351 (i := 0) (by simpa using hr) (by simpa using hr)
  have h_step_27169 : r * r * 2 ≤ G^[2] g := hG.aux_sym_351 h_step_12771 h2
  have hp : n ^ r * (r * r * 2) ≤ G^[3] g := hG.aux_sym_351 (hG.up aux_sym_5406 (by norm_num)) h_step_27169
  have hs : n + n ^ r * (r * r * 2) ≤ G^[4] g :=
    hG.aux_sym_266 (hG.up (i := 0) (by simpa using hn) (by norm_num)) hp
  exact (hG.up hs (by norm_num : 4 ≤ 12)).trans (hg₁.trans (hG.aux_sym_582 8 g₁))

private theorem aux_le_lem_4636 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : 4 * x + 2 ≤ G x := by
  have h1 : 4 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 x))

private theorem aux_lem_7618 {Λ Λ' : ℝ} (h : Λ ≤ Λ') (w : Option Nat.Primes) : bound Λ w ≤ bound Λ' w := by
  cases w <;> [exact Real.exp_le_exp.2 h; exact le_rfl]

private theorem eq_of_matrix_lem_826 {K : Type} [Field K] (z : aux_sym_5167.V.AuxStruct13 K ℚ) {r : ℕ} (M N : Matrix (Fin r) (Fin r) K)
    (hM : ∀ a k, M a k ∈ z.A) (hN : ∀ a k, N a k ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  ext a k
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.sum_lem_4 z _ _ fun l _ => z.A.mul_mem (hM a l) (hN l k)]
  exact Finset.sum_congr rfl fun l _ => aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_585 z (hM a l) (hN l k)

private theorem aux_lem_10633 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {X : AuxStruct121}
    (hi : AlgebraicIndependent ℚ X.y) {n : ℕ} (hn : 1 ≤ n) {a b : X.K} (ha : aux_sym_9536 n X.y a)
    (hb : aux_sym_9536 n X.y b) : aux_sym_9536 (G^[2] n) X.y (a / b) ∧ aux_sym_9536 (G^[3] n) X.y (1 + a / b) := by
  have hinv : aux_sym_9536 (G n) X.y b⁻¹ := (aux_sym_5779 hL hi hb hb).2.2.2.1
  have ha' : aux_sym_9536 (G n) X.y a := aux_sym_10705 (hG.aux_sym_117 n).le ha
  have aux_sym_2075 : aux_sym_9536 (G (G n)) X.y (a / b) := by
    rw [div_eq_mul_inv]; exact (aux_sym_5779 hL hi ha' hinv).2.1
  exact ⟨aux_sym_2075, (aux_sym_5779 hL hi (aux_sym_10705 (hG.aux_sym_117 _).le (aux_lem_17735 hL hi hn).2) aux_sym_2075).1⟩

theorem aux_lem_20126 : auxDef_12328 := by
  intro aux_sym_3526 aux_sym_8957 aux_sym_4796 h_step_32344 G G₁ H G' hA aux_sym_10516 h_step_28202 values aux_sym_4798 h_step_2223 aux_sym_2690 aux_sym_6938 aux_sym_5421 adjoin
    X E Φ r g v Λ J h_step_47722 hΦ aux_sym_6589 hΛ aux_sym_4336
  obtain ⟨hG, hH, h_step_16868, hGH, h_step_6764⟩ := aux_le_lem_1612 hA
  obtain ⟨h_step_39301, h_step_35628, hJ1⟩ := aux_le_lem_9630 hH h_step_6764 h_step_47722
  have hGG' : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    (hGH k b).trans ((hH.aux_sym_3857 hk le_rfl).trans (h_step_6764 b))
  obtain ⟨h_step_14730, -⟩ := aux_lem_16385 (k := 8) aux_sym_3526 values hG (fun b _ => hGG' 12 (by norm_num) b) h_step_47722
  have hsize : X.AuxNs32 g := h_step_47722.1
  have hi : AlgebraicIndependent ℚ X.y := hsize.indep
  have hrs : r ≤ g := by
    have h1 := (aux_sym_4798 X g (Fin r) v hsize aux_sym_6589.1).1
    have := hsize.card_le; rw [Fintype.card_fin] at h1; omega
  have hgen : ∀ x, aux_sym_9536 (G^[8] g) X.y x → x ∈ X.z.A := fun x hx =>
    h_step_14730.2.2.2 x (aux_sym_10705 (hG.aux_sym_117 _).le hx)
  have h_step_27226 := (values X (G^[8] g) J).2 h_step_14730
  have h_step_1308 : ∀ f : X.K, f ∈ Φ → ∀ a, aux_sym_9536 (G^[3] g) X.y (v a f / f) := fun f hf a =>
    of_derivation_lem_206 hG aux_sym_10516 aux_sym_4798 hsize aux_sym_6589.1 (hΦ.1.2 f hf) a
  have h_step_23169 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → ∀ a k, matrixDef_69 v f a k ∈ X.z.A := fun f hf a k =>
    hgen _ (aux_sym_10705 (hG.aux_sym_3857 (by norm_num) le_rfl) (h_step_1308 _ (hf k) a))
  have h_step_14064 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → aux_sym_7846 v f ≠ 0 →
      ((matrixDef_69 v f).map X.z.val).det ≠ 0 := by
    intro f hf hj
    rw [← aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.det_eq_of_matrix_lem_29 X.z _ (h_step_23169 f hf)]
    have hs : aux_sym_9536 (G (G^[3] g)) X.y (matrixDef_69 v f).det :=
      (aux_sym_10516.2.1 (auxDef_4941 X hi) (G^[3] g) (Fin r)).2 (M := (matrixDef_69 v f : Matrix (Fin r) (Fin r) X.K))
        (by rw [Fintype.card_fin]; exact hrs.trans (hG.aux_sym_582 3 g)) fun a k => h_step_1308 _ (hf k) a
    exact (h_step_27226 _ (aux_sym_10705 (hG.aux_sym_3857 (i := 4) (j := 8) (by norm_num) le_rfl) hs)).1 hj
  obtain ⟨θ, hθ, h_step_54498⟩ := aux_sym_4336
  obtain ⟨f₀, h_step_13944, h_step_13408, hf₀, -⟩ := h_step_54498 none
  have h_step_2105 : ∀ k, f₀ k ∈ Φ := fun k => (h_step_13408 k).1
  have h_step_13984 : ((matrixDef_69 v f₀).map X.z.val).det ≠ 0 := h_step_14064 f₀ h_step_2105 hf₀
  have h_step_6683 : (matrixDef_69 v f₀).det ≠ 0 := hf₀
  obtain ⟨c₀, h_step_47851⟩ : ∃ c₀ : Fin r → ℚ, (matrixDef_69 v f₀).map X.z.val *ᵥ c₀ = θ :=
    ⟨((matrixDef_69 v f₀).map X.z.val)⁻¹ *ᵥ θ, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h_step_13984), one_mulVec]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c₀ i₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hθ (by rw [← h_step_47851, show c₀ = 0 from funext h, mulVec_zero])
  have aux_sym_10077 : ∀ f : Fin r → X.K, ∀ c : Fin r → ℚ, (∀ a, θ a = ∑ k, c k * X.row v (f k) a) →
      (matrixDef_69 v f).map X.z.val *ᵥ c = θ := fun f c h => funext fun a => by
    rw [h a]; simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h_step_13246 : ∀ k, ht (c₀ k) ≤ g * J + r + ((Φ.card ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J) := by
    have h_step_53924 : ∀ f : Fin r → X.K, (∀ i, f i ∈ Φ) → ∀ k l,
        aux_sym_9536 (G^[8] g) X.y (((matrixDef_69 v f₀)⁻¹ * matrixDef_69 v f) k l) := by
      intro f hf k l
      have h4 := hG.aux_sym_582 4 g
      have h1 : 1 ≤ G^[3] g := le_trans (by omega) (hG.aux_le_lem_9459 3 g)
      have hc := aux_lem_17735 aux_sym_10516 hi h1
      have hs := of_matrix_det_lem_41 hG aux_sym_10516 hi (g := G^[4] g) (le_trans (by omega) (hG.aux_le_lem_9459 4 g))
        (le_trans (by omega : 2 * r ≤ 4 * G^[4] g + 2) (aux_le_lem_4636 hG _)) (matrixDef_69 v f₀) (matrixDef_69 v f)
        (Pi.single l 1) h_step_6683
        (fun a i => aux_sym_10705 (hG.aux_sym_117 _).le (h_step_1308 _ (h_step_2105 i) a))
        (fun a i => aux_sym_10705 (hG.aux_sym_117 _).le (h_step_1308 _ (hf i) a))
        (fun i => by
          rcases eq_or_ne i l with rfl | h
          · rw [Pi.single_eq_same]; exact hc.2
          · rw [Pi.single_eq_of_ne h]; exact hc.1) k
      rwa [mulVec_mulVec, mulVec_single_one] at hs
    have h_step_33641 : ∀ f : Fin r → X.K, (∀ i, f i ∈ Φ) →
        ((matrixDef_69 v f₀)⁻¹ * matrixDef_69 v f).map X.z.val =
          ((matrixDef_69 v f₀).map X.z.val)⁻¹ * (matrixDef_69 v f).map X.z.val := by
      intro f hf
      have hA : ∀ a l, ((matrixDef_69 v f₀)⁻¹ * matrixDef_69 v f) a l ∈ X.z.A := fun a l => hgen _ (h_step_53924 f hf a l)
      have hmul : matrixDef_69 v f₀ * ((matrixDef_69 v f₀)⁻¹ * matrixDef_69 v f) = matrixDef_69 v f :=
        mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 h_step_6683)
      have aux_sym_5060 := congrArg (fun M => Matrix.map M X.z.val) hmul
      rw [eq_of_matrix_lem_826 X.z _ _ (h_step_23169 f₀ h_step_2105) hA] at aux_sym_5060
      rw [← aux_sym_5060, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 h_step_13984)]
    intro k
    have h_step_50466 : ∀ w, ∃ (l : Fin r → (Fin r → Φ) × Fin r) (c : Fin r → ℚ),
        (∀ i, aux_sym_5179 w (c i) ≤ bound (g * J) w) ∧
        c₀ k = ∑ i, c i * (fun p : (Fin r → Φ) × Fin r =>
          X.z.val (((matrixDef_69 v f₀)⁻¹ * matrixDef_69 v fun i' => (p.1 i' : X.K)) k p.2)) (l i) := by
      intro w
      obtain ⟨f, c, hfc, hf, h_step_5732⟩ := h_step_54498 w
      let F : Fin r → Φ := fun i => ⟨f i, (hfc i).1⟩
      refine ⟨fun i => (F, i), c, fun i => (hfc i).2.2.trans (aux_lem_7618 (by linarith) w), ?_⟩
      have h_step_37913 : c₀ = ((matrixDef_69 v f₀).map X.z.val)⁻¹ *ᵥ θ := by
        rw [← h_step_47851, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_step_13984), one_mulVec]
      have h_step_53150 : c₀ = (((matrixDef_69 v f₀)⁻¹ * matrixDef_69 v f).map X.z.val) *ᵥ c := by
        rw [h_step_33641 f (fun i => (hfc i).1), ← mulVec_mulVec, aux_sym_10077 f c h_step_5732, h_step_37913]
      rw [h_step_53150]
      simp only [mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h := aux_sym_4796 ((Fin r → Φ) × Fin r) r (fun p : (Fin r → Φ) × Fin r =>
      X.z.val (((matrixDef_69 v f₀)⁻¹ * matrixDef_69 v fun i' => (p.1 i' : X.K)) k p.2)) (c₀ k) (g * J)
      (mul_nonneg (Nat.cast_nonneg _) h_step_35628) h_step_50466
    have hsum : ∑ p : (Fin r → Φ) × Fin r,
        ht (X.z.val (((matrixDef_69 v f₀)⁻¹ * matrixDef_69 v fun i => (p.1 i : X.K)) k p.2)) ≤
          ((Φ.card ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J) := by
      calc _ ≤ ∑ _p : (Fin r → Φ) × Fin r, ((G^[9] g : ℕ) * J : ℝ) := Finset.sum_le_sum fun p _ => by
            have := (h_step_27226 _ (h_step_53924 _ (fun i => (p.1 i).2) k p.2)).2.1
            rwa [← Function.iterate_succ_apply' G 8 g] at this
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp [Fintype.card_prod, Fintype.card_coe]
    linarith [h, hsum]
  let ω : {k : Fin r // k ≠ i₀} → ℚ := fun k => c₀ k / c₀ i₀
  have h_step_4119 : ∀ k, ht (ω k) ≤ ((G^[12] g : ℕ) : ℝ) * J := fun k => by
    linarith [h_step_13246 k, h_step_13246 i₀, aux_le_lem_8071 hG hJ1 hrs hΦ.1.1 (r := r), aux_le_lem_9477 (c₀ k) (c₀ i₀)]
  have h_step_41808 : X.aux_decl_607 H (G^[12] g) J :=
    aux_sym_3526 H G' X g (G^[12] g) 12 J hH (hG.aux_sym_582 12 g) (hGH 12 g)
      (fun b _ => (hH.aux_sym_3857 (by norm_num) le_rfl).trans (h_step_6764 b)) h_step_47722
  have hcard : card {k : Fin r // k ≠ i₀} ≤ G^[12] g :=
    (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact hrs.trans (hG.aux_sym_582 12 g))
  obtain ⟨X', ε, g₁, ⟨a, h_step_20374, h_step_17326⟩, h_step_48862, h_step_15109, h_step_25076⟩ := adjoin X (G^[12] g) J _ ω hcard h_step_4119 h_step_41808
  obtain ⟨h_step_48165, h_step_50282⟩ := aux_lem_16385 (k := 10) aux_sym_3526 values hG
    (fun b _ => (hG.aux_sym_3857 (by norm_num) le_rfl).trans (h_step_16868 b)) h_step_25076
  have hsize' : X'.AuxNs32 g₁ := h_step_25076.1
  have hi' : AlgebraicIndependent ℚ X'.y := hsize'.indep
  have hg₁ : 1 ≤ g₁ := le_trans (by have := hG.aux_le_lem_9459 12 g; omega) h_step_48862
  have h_step_34859 : g + 12 ≤ g₁ := (hG.aux_le_lem_9459 12 g).trans h_step_48862
  have h_step_41060 : ∀ x, aux_sym_9536 (G^[10] g₁) X'.y x → x ∈ X'.z.A := fun x hx =>
    h_step_48165.2.2.2 x (aux_sym_10705 (hG.aux_sym_117 _).le hx)
  have h_step_47985 : ∀ x ∈ X.z.A, X'.z.val (ε.j x) = X.z.val x := fun x hx => (ε.val x hx).2
  let γ : Fin r → X'.K := fun k => if h : k = i₀ then 1 else X'.w (a ⟨k, h⟩)
  have h_step_14573 : ∀ k, aux_sym_9536 (G g₁) X'.y (γ k) := fun k => by
    simp only [γ]; split_ifs
    exacts [(aux_lem_17735 aux_sym_10516 hi' hg₁).2, aux_sym_10705 (hG.aux_sym_117 g₁).le (hsize'.size.2.1 _)]
  have h_step_50626 : ∀ k, X'.z.val (γ k) * c₀ i₀ = c₀ k := fun k => by
    simp only [γ]; split_ifs with h
    · subst h; rw [aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_319, one_mul]
    · rw [h_step_20374]; exact div_mul_cancel₀ _ hi₀
  obtain ⟨r', v', h_step_19848, h_step_939, hsurj, hinv⟩ := aux_sym_8957 X X' ε r g v aux_sym_6589.1
  have hA₀ := det_ne_zero_of_derivation_ring_hom_lem ε.j v f₀ hf₀
  have h_step_1037 : ∀ y : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'),
      ∀ k, u (ε.j (f₀ k)) / ε.j (f₀ k) = y k := by
    intro y
    obtain ⟨u, hu, h_step_54074⟩ := hsurj (y ᵥ* ((matrixDef_69 v f₀).map ε.j)⁻¹)
    refine ⟨u, hu, fun k => ?_⟩
    rw [eq_of_derivation_ring_hom_lem_33 ε.j v u _ h_step_54074, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA₀), vecMul_one]
  have hsep : ∀ u ∈ Submodule.span X'.K (Set.range v'),
      (∀ k, u (ε.j (f₀ k)) / ε.j (f₀ k) = 0 ∧ u (γ k) = 0) → u = 0 := by
    intro u hu h
    obtain ⟨h_step_12634, c, hc⟩ := (h_step_939 u).1 hu
    have hc0 : c = 0 := eq_zero_of_vecMul_eq_zero hA₀ (funext fun k => by
      rw [← eq_of_derivation_ring_hom_lem_33 ε.j v u c hc]
      exact (h k).1)
    refine h_step_17326 u h_step_12634 (fun x => by rw [hc x, hc0]; simp) fun t => ?_
    simpa only [γ, dite_eq_right t.2] using (h t.1).2
  have h_step_43169 : r ≤ G g₁ := hrs.trans ((by omega : g ≤ g₁).trans (hG.aux_sym_117 g₁).le)
  obtain ⟨aux_sym_5652, cn, b, h_step_36076, aux_sym_7077, h_step_45308, h_step_26873, h_step_5866, aux_sym_5181, h_step_45088, h_step_3470, aux_sym_6395⟩ :=
    aux_sym_2690 X' (G g₁) r r' v' (fun k => ε.j (f₀ k)) γ (aux_sym_7553 (hG.aux_sym_117 g₁).le hsize')
      (aux_sym_6036 (by have := hG.aux_sym_117 g₁; omega) h_step_19848) h_step_43169
      (fun i => ⟨aux_sym_10705 ((by omega : g ≤ g₁).trans (hG.aux_sym_117 g₁).le)
        (ε.size g _ (hΦ.1.2 _ (h_step_2105 i))), h_step_14573 i⟩)
      (hinv aux_sym_6589) ⟨i₀, dite_eq_left rfl⟩ h_step_1037 hsep
  let aux_sym_6570 : (Fin r → X.K) → Matrix (Fin r) (Fin r) X'.K := fun f => (matrixDef_69 v f).map ε.j
  let h_step_31654 : (Fin r → X.K) → Fin r → X'.K := fun f => (aux_sym_6570 f)⁻¹ *ᵥ (aux_sym_6570 f₀ *ᵥ γ)
  have h_step_4862 : ∀ f, aux_sym_7846 v f ≠ 0 → aux_sym_6570 f *ᵥ h_step_31654 f = aux_sym_6570 f₀ *ᵥ γ := fun f hf => by
    simp only [h_step_31654]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_derivation_ring_hom_lem ε.j v f hf)), one_mulVec]
  have h_step_12296 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → ∀ a k, aux_sym_9536 (G g₁) X'.y (aux_sym_6570 f a k) :=
    fun f hf a k => aux_sym_10705 ((hG.aux_sym_3857 (by norm_num : 3 ≤ 12) le_rfl).trans
      (h_step_48862.trans (hG.aux_sym_117 g₁).le)) (ε.size _ _ (h_step_1308 _ (hf k) a))
  have h_step_17040 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → aux_sym_7846 v f ≠ 0 →
      ∀ k, aux_sym_9536 (G^[5] g₁) X'.y (h_step_31654 f k) := fun f hf aux_sym_4852 k =>
    of_matrix_det_lem_41 hG aux_sym_10516 hi' (g := G g₁) (le_trans hg₁ (hG.aux_sym_117 g₁).le)
      (le_trans (by omega) (aux_le_lem_4636 hG (G g₁))) (aux_sym_6570 f) (aux_sym_6570 f₀) γ (det_ne_zero_of_derivation_ring_hom_lem ε.j v f aux_sym_4852)
      (h_step_12296 f hf) (h_step_12296 f₀ h_step_2105) h_step_14573 k
  let 𝒢 : Finset (Fin r → Φ) := by
    classical exact Finset.univ.filter fun F => aux_sym_7846 v (fun k => (F k : X.K)) ≠ 0
  let q : (Fin r → Φ) → Fin r × Fin r → X'.K := fun F kl =>
    h_step_31654 (fun k => (F k : X.K)) kl.1 / h_step_31654 (fun k => (F k : X.K)) kl.2
  let S' : Finset X'.K := by
    classical exact Φ.image ε.j ∪ 𝒢.biUnion fun F => Finset.univ.biUnion fun kl => {q F kl, 1 + q F kl}
  have hS' : AuxNs1384 (G^[8] g₁) X'.y S' := by
    classical
    have h_step_20240 : g ≤ G^[8] g₁ := (by omega : g ≤ g₁).trans (hG.aux_sym_582 8 g₁)
    refine ⟨?_, fun x hx => ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      refine le_trans (add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans ?_))
        (aux_le_lem_1572 hG hrs hΦ.1.1 h_step_48862)
      refine (Finset.sum_le_card_nsmul _ _ (r * r * 2) fun F _ => ?_).trans ?_
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 2 fun kl _ => Finset.card_le_two).trans ?_
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans
          (by simp [Fintype.card_coe, Fintype.card_fin]))
    · rcases Finset.mem_union.1 hx with h | h
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
        exact aux_sym_10705 h_step_20240 (ε.size g f (hΦ.1.2 f hf))
      · obtain ⟨F, hF, h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨kl, -, h⟩ := Finset.mem_biUnion.1 h
        have hs := h_step_17040 (fun k => (F k : X.K)) (fun k => (F k).2) (Finset.mem_filter.1 hF).2
        obtain ⟨h1, h2⟩ := aux_lem_10633 hG aux_sym_10516 hi' (n := G^[5] g₁) (hg₁.trans (hG.aux_sym_582 5 g₁))
          (hs kl.1) (hs kl.2)
        rcases Finset.mem_insert.1 h with rfl | h
        · exact aux_sym_10705 (hG.aux_sym_3857 (i := 7) (j := 8) (by norm_num) le_rfl) h1
        · rw [Finset.mem_singleton.1 h]; exact h2
  obtain ⟨Φ', h_step_27889, h_step_40636⟩ := h_step_32344 X' (G^[8] g₁) S' (aux_sym_7553 (hG.aux_sym_582 8 g₁) hsize') hS'
  have h_step_19084 : X'.AuxNs2493 (G^[10] g₁) Φ' := aux_sym_1765 ((aux_le_lem_4636 hG _).trans
    (hG.aux_sym_3857 (i := 9) (j := 10) (by norm_num) le_rfl)) h_step_27889
  have h_step_23682 : ∀ f ∈ Φ, ε.j f ∈ Φ' := fun f hf => h_step_40636 _ (by
    classical
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)) ((map_ne_zero ε.j).2 (hΦ.2.1 f hf))
  have h_step_46079 : X'.AuxNs670 (G^[10] g₁) b := aux_sym_6036
    (hG.aux_sym_3857 (i := 2) (j := 10) (by norm_num) le_rfl) h_step_45308
  have h_step_12597 : ∀ w, ∃ f γ' : Fin r → X'.K, (∀ x, aux_sym_6468 f γ' (b x) = aux_sym_6468 (fun k => ε.j (f₀ k)) γ (b x)) ∧
      (∀ k l, (γ' k / γ' l = 0 ∨ γ' k / γ' l ∈ Φ') ∧ (1 + γ' k / γ' l = 0 ∨ 1 + γ' k / γ' l ∈ Φ')) ∧
      ∀ k, f k ∈ Φ' ∧ X'.aux_sym_9047 E w (f k) ∧ aux_sym_9536 (G^[10] g₁) X'.y (γ' k) ∧
        aux_sym_5179 w (c₀ i₀ * X'.z.val (γ' k)) ≤ bound (-Λ) w := by
    intro w
    obtain ⟨f, aux_sym_4323, hfc, hf, h_step_5732⟩ := h_step_54498 w
    have h_step_54281 : ∀ k, f k ∈ Φ := fun k => (hfc k).1
    let F : Fin r → Φ := fun k => ⟨f k, h_step_54281 k⟩
    have hF : F ∈ 𝒢 := by simpa only [𝒢, Finset.mem_filter, Finset.mem_univ, true_and] using hf
    have h_step_33751 : ∀ k, h_step_31654 f k ∈ X'.z.A := fun k =>
      h_step_41060 _ (aux_sym_10705 (hG.aux_sym_3857 (i := 5) (j := 10) (by norm_num) le_rfl) (h_step_17040 f h_step_54281 hf k))
    have h_step_21451 : ∀ k, γ k ∈ X'.z.A := fun k =>
      h_step_41060 _ (aux_sym_10705 (hG.aux_sym_3857 (i := 1) (j := 10) (by norm_num) le_rfl) (h_step_14573 k))
    have h_step_8121 : ∀ f' : Fin r → X.K, (∀ k, f' k ∈ Φ) → ∀ a k, aux_sym_6570 f' a k ∈ X'.z.A := fun f' hf' a k =>
      (ε.val _ (h_step_23169 f' hf' a k)).1
    have h_step_4089 : ∀ f' : Fin r → X.K, (∀ k, f' k ∈ Φ) →
        (aux_sym_6570 f').map X'.z.val = (matrixDef_69 v f').map X.z.val := fun f' hf' =>
      Matrix.ext fun a k => h_step_47985 _ (h_step_23169 f' hf' a k)
    have hsum : ∀ a, ∑ k, aux_sym_4323 k * (matrixDef_69 v f).map X.z.val a k =
        ∑ k, (matrixDef_69 v f).map X.z.val a k * (c₀ i₀ * X'.z.val (h_step_31654 f k)) := by
      intro a
      have h1 : ∑ k, aux_sym_4323 k * (matrixDef_69 v f).map X.z.val a k = θ a := (h_step_5732 a).symm
      have h4 : X'.z.val ((aux_sym_6570 f *ᵥ h_step_31654 f) a) = X'.z.val ((aux_sym_6570 f₀ *ᵥ γ) a) := by rw [h_step_4862 f hf]
      rw [eq_of_matrix_lem_285 X'.z _ _ (h_step_8121 f h_step_54281) h_step_33751, eq_of_matrix_lem_285 X'.z _ _ (h_step_8121 f₀ h_step_2105) h_step_21451,
        h_step_4089 f₀ h_step_2105, h_step_4089 f h_step_54281] at h4
      rw [h1, ← h_step_47851]
      have h5 : ((matrixDef_69 v f₀).map X.z.val *ᵥ c₀) a =
          c₀ i₀ * ((matrixDef_69 v f₀).map X.z.val *ᵥ fun k => X'.z.val (γ k)) a := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [← h_step_50626 k]; ring
      rw [h5, ← h4]
      simp only [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h_step_36023 : ∀ k, c₀ i₀ * X'.z.val (h_step_31654 f k) = aux_sym_4323 k := fun k =>
      (congrFun (eq_of_matrix_det_lem_56 _ (h_step_14064 f h_step_54281 hf) aux_sym_4323 _ hsum) k).symm
    refine ⟨fun k => ε.j (f k), h_step_31654 f, fun x => ?_, fun k l => ?_, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
    · obtain ⟨-, c, hc⟩ := (h_step_939 (b x)).1 (h_step_26873 ▸ Submodule.subset_span ⟨x, rfl⟩)
      rw [eq_of_derivation_ring_hom_lem_14 ε.j v (b x) c hc f (h_step_31654 f), eq_of_derivation_ring_hom_lem_14 ε.j v (b x) c hc f₀ γ]
      exact congrArg (c ⬝ᵥ ·) (h_step_4862 f hf)
    · classical
      have mem : ∀ y ∈ ({q F (k, l), 1 + q F (k, l)} : Finset X'.K), y = 0 ∨ y ∈ Φ' := fun y hy =>
        or_iff_not_imp_left.2 (h_step_40636 y (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨F, hF, Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hy⟩⟩)))
      exact ⟨mem _ (Finset.mem_insert_self _ _), mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    · exact h_step_23682 _ (h_step_54281 k)
    · intro p hp hE
      rw [h_step_47985 _ (hgen _ (aux_sym_10705 (hG.aux_sym_582 8 g) (hΦ.1.2 _ (h_step_54281 k))))]
      exact (hfc k).2.1 p hp hE
    · exact aux_sym_10705 (hG.aux_sym_3857 (i := 5) (j := 10) (by norm_num) le_rfl) (h_step_17040 f h_step_54281 hf k)
    · rw [h_step_36023 k]
      exact (hfc k).2.2
  have h_step_9445 := aux_sym_5421 X' E Φ' (G^[10] g₁) r aux_sym_5652 cn (fun k => ε.j (f₀ k)) γ b (c₀ i₀) Λ J h_step_48165 h_step_19084 h_step_46079
    (h_step_43169.trans (hG.aux_sym_3857 (i := 1) (j := 10) (by norm_num) le_rfl))
    (fun i => ⟨aux_sym_10705 ((by omega : g ≤ g₁).trans (hG.aux_sym_582 10 g₁))
        (ε.size g _ (hΦ.1.2 _ (h_step_2105 i))),
      aux_sym_10705 (hG.aux_sym_3857 (i := 1) (j := 10) (by norm_num) le_rfl) (h_step_14573 i)⟩)
    hi₀ (by rw [h_step_26873]; exact hinv aux_sym_6589) aux_sym_5181 h_step_45088 h_step_3470 aux_sym_6395 h_step_12597
  let e := Fintype.equivFin ((Fin aux_sym_5652 ⊕ Fin cn) ⊕ Unit)
  have h_step_27437 : Submodule.span X'.K (Set.range fun a => b (e.symm a)) = Submodule.span X'.K (Set.range b) :=
    congrArg _ (e.symm.surjective.range_comp b)
  have h_step_18040 : X'.AuxNs670 (G^[10] g₁) fun a => b (e.symm a) :=
    ⟨fun a => h_step_46079.1 _, h_step_46079.2.1.comp _ e.symm.injective, fun a i => h_step_46079.2.2 _ i⟩
  have h_step_52882 : G^[8] g ≤ G^[10] g₁ :=
    (hG.aux_sym_3857 (by norm_num : 8 ≤ 12) le_rfl).trans (h_step_48862.trans (hG.aux_sym_582 10 g₁))
  have h_step_47766 := aux_sym_6938 X X' ε E Φ Φ' r _ (G^[8] g) (G^[10] g₁) v (fun a => b (e.symm a)) J h_step_52882 h_step_14730 h_step_48165
    (aux_sym_1765 (hG.aux_sym_582 8 g) hΦ) h_step_19084 h_step_23682 (aux_sym_6036 (hG.aux_sym_582 8 g) aux_sym_6589.1) h_step_18040
    (fun u => by rw [h_step_27437, h_step_26873]; exact h_step_939 u)
  have hvol := (h_step_2223 X' E Φ' (G^[10] g₁) _ (fun a => b (e.symm a)) J h_step_48165 h_step_19084 h_step_18040).2.2.2 _ b h_step_46079 h_step_27437.symm
  have hconst := aux_le_lem_4655 hH hGH h_step_15109 h_step_39301
  refine ⟨X', Φ', aux_sym_5652, G^[11] g₁, fun a => b (.inl (.inl a)), h_step_36076,
    (by have := hG.aux_sym_582 11 g₁; omega), h_step_50282, aux_sym_1765 (hG.aux_sym_3857 (by norm_num) le_rfl) h_step_19084,
    ⟨⟨fun a => h_step_46079.1 _, h_step_46079.2.1.comp _ (Sum.inl_injective.comp Sum.inl_injective),
      fun a i => aux_sym_10705 (hG.aux_sym_3857 (by norm_num) le_rfl) (h_step_46079.2.2 _ i)⟩,
      fun a a' => h_step_5866 _ (Submodule.subset_span ⟨a, rfl⟩) _ (Submodule.subset_span ⟨a', rfl⟩)⟩, ?_⟩
  have hn : ((cn : ℝ) + 2) ≤ 2 * r := by exact_mod_cast aux_sym_7077
  have key : 2 * min Λ (r * Λ) ≤ (cn + 2) * Λ := by
    rcases le_total 0 Λ with h | h
    · nlinarith [min_le_left Λ (r * Λ), Nat.cast_nonneg (α := ℝ) cn]
    · nlinarith [min_le_right Λ (r * Λ)]
  unfold AuxStruct121.aux_sym_5624 at h_step_47766 ⊢
  rw [hvol] at h_step_9445
  linarith

end aux_sym_5167.V.AuxNs1934.aux_sym_66
