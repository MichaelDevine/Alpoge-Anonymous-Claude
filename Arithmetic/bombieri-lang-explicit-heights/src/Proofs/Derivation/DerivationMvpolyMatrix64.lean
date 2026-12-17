module
public import Proofs.Derivation.DerivationMatrixDet3
public import Proofs.Matrix.MatrixDetRingHomLe4
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq25
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_4157 Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934
open aux_sym_5167.V.aux_sym_6479.aux_sym_66 (aux_sym_195 AuxNs1230)
open Matrix

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, aux_sym_6714 hb hg, hz⟩

private theorem aux_lem_20275 (X : AuxStruct121) {g e e' : ℕ} {J : ℝ} (h : X.AuxNs1374 g e J) (he : e' ≤ e) :
    X.AuxNs1374 g e' J := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h
  have aux_sym_7719 : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨h1, h2, ⟨aux_sym_7719.trans h3, fun k => le_trans ?_ (h4 k)⟩,
    fun f hf => h5 f (aux_sym_10705 hf he)⟩
  have h0 : 0 ≤ ht (X.z.val (X.c k)) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right aux_sym_7719 h0

private theorem aux_lem_11172 {G G' : ℕ → ℕ} (hGG' : Lift G G') (aux_sym_8186 : AuxNs32.AuxNs263 G) (X : AuxStruct121)
    {g : ℕ} {J : ℝ} (h_step_14730 : X.AuxNs1374 g (G' g) J) (d : Derivation ℚ X.K X.K) {f : X.K}
    (hf : aux_sym_9536 g X.y f) (hd : aux_sym_9536 (G g) X.y (d f)) : d f / f ∈ X.z.A := by
  let B : AuxNs1828 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := h_step_14730.1.indep }
  have hG := hGG'.1
  have hf' : aux_sym_9536 (G g) X.y f := aux_sym_10705 hf (hG.aux_sym_582 1 g)
  have hinv : aux_sym_9536 (G (G g)) X.y f⁻¹ := (aux_sym_8186.1 B (G g) f f hf' hf').2.2.2.1
  have hd' : aux_sym_9536 (G (G g)) X.y (d f) := aux_sym_10705 hd (hG.aux_sym_582 1 (G g))
  have hq : aux_sym_9536 (G (G (G g))) X.y (d f * f⁻¹) := (aux_sym_8186.1 B (G (G g)) _ _ hd' hinv).2.1
  rw [div_eq_mul_inv]
  exact h_step_14730.2.2.2 _ (aux_sym_10705 hq (hGG'.le (i := 3) le_rfl (by norm_num)))

private theorem exp_le_lem_167 {G G' : ℕ → ℕ} (hGG' : Lift G G') {r g : ℕ} (hr : r ≤ g) :
    (r : ℝ) * 3 ^ r ≤ Real.exp (G' g) := by
  have hG := hGG'.1
  have aux_sym_4352 : r ≤ G^[2] g := hr.trans (hG.aux_sym_582 2 g)
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
  have hp : 3 ^ r ≤ G^[3] g := hG.aux_sym_32 h3 aux_sym_4352
  have h_step_19514 : r ≤ G^[3] g := hG.up aux_sym_4352 (by norm_num)
  have hn : r * 3 ^ r ≤ G' g := hGG'.le (hG.aux_sym_351 h_step_19514 hp) (by norm_num)
  have hn' : (r : ℝ) * 3 ^ r ≤ G' g := by exact_mod_cast hn
  linarith [Real.add_one_le_exp (G' g : ℝ)]

theorem aux_lem_9898 : AuxNs6576 := by
  intro aux_sym_7738 short G G' hGG' aux_sym_8186 deriv h_step_2223 X E Φ r g v Λ J h_step_14730 h_step_29544 h_step_31574
  classical
  have aux_sym_2511 := deriv X g (Fin r) v h_step_14730.1 h_step_31574
  have hr : r ≤ g := by
    have h1 := aux_sym_2511.1
    have h2 := h_step_14730.1.card_le
    rw [Fintype.card_fin] at h1
    omega
  have h_step_48165 : X.AuxNs1374 g (G g) J := aux_lem_20275 X h_step_14730 (hGG'.le (i := 1) le_rfl (by norm_num))
  have hvol := fun w => ((h_step_2223 X E Φ g (Fin r) v J h_step_48165 h_step_29544 h_step_31574).1 w).1
  set x : Φ → Fin r → ℚ := fun f => X.row v f with hx
  set R : Option Nat.Primes → Φ → Fin r → ℚ :=
    fun w f => if X.aux_sym_9047 E w f then X.row v f else 0 with hR
  have h_step_8789 : ∀ w, 0 < aux_sym_219 (aux_sym_195 w) (R w) := fun w => hvol w
  have h_step_33415 : ∀ w f, R w f = x f ∨ R w f = 0 := fun w f => by
    by_cases h : X.aux_sym_9047 E w f
    · left; simp only [hR, hx, h, ↓reduceIte]
    · right; simp only [hR, h, ↓reduceIte]
  have key := aux_sym_66.AuxNs6074.exists_of_option_lem aux_sym_7738 short x R h_step_33415 h_step_8789 (Real.exp_pos (-Λ))
    (Finset.prod_pos fun p _ => (x p.1 p.2).den_pos)
    (fun f a => aux_sym_66.CoprimeEventuallyNs.aux_eq_lem_11657 (Finset.dvd_prod_of_mem
      (fun p : Φ × Fin r => (x p.1 p.2).den) (Finset.mem_univ (f, a))))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (fun f a => le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
      (f := fun p : Φ × Fin r => |(x p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (f, a))))
  rcases key with ⟨θ, h_step_54337, hθ, -⟩ | ⟨e, P, he0, he, -⟩
  · left
    refine ⟨θ, h_step_54337, fun w => ?_⟩
    obtain ⟨fr, c, aux_sym_6395, hc, hsum⟩ := hθ w
    have aux_sym_3246 : ∀ k, X.aux_sym_9047 E w (fr k) := fun k => by
      by_contra hk
      exact aux_sym_6395 (Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [hR, hk])
    have aux_sym_10077 : ∀ k a, R w (fr k) a = X.row v (fr k) a := fun k a => by
      simp only [hR, aux_sym_3246 k, ↓reduceIte]
    refine ⟨fun k => (fr k : X.K), c, fun k => ⟨(fr k).2, aux_sym_3246 k, ?_⟩, ?_, fun a => ?_⟩
    · have h1 := hc k
      rcases w with _ | q
      · simpa [bound] using h1
      · simpa [bound] using h1
    · intro h0
      apply aux_sym_6395
      have hmem : ∀ a i, v a (fr i : X.K) / (fr i : X.K) ∈ X.z.A := fun a i =>
        aux_lem_11172 hGG' aux_sym_8186 X h_step_14730 (v a) (h_step_29544.1.2 _ (fr i).2)
          (aux_sym_2511.2.1 a _ (h_step_29544.1.2 _ (fr i).2))
      have e1 := aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.det_eq_of_matrix_lem_29 X.z
        (Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)) fun a i => hmem a i
      have e2 : (Matrix.of fun b a => R w (fr b) a) =
          ((Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)).map X.z.val)ᵀ := by
        ext b a
        rw [Matrix.of_apply, aux_sym_10077]
        rfl
      rw [e2, Matrix.det_transpose, ← e1]
      have h_step_51736 : (Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)).det = 0 := h0
      rw [h_step_51736]
      exact aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_sym_290 X.z
    · rw [hsum a]
      simp only [aux_sym_10077]
  · right
    refine ⟨eᵀ, by rwa [Matrix.det_transpose], fun w f hf aux_sym_8854 a => ?_⟩
    have e1 : (eᵀ *ᵥ X.row v f) a = ∑ b, R w ⟨f, hf⟩ b * e b a := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hR, aux_sym_8854, ↓reduceIte]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [e1]
    refine (he w ⟨f, hf⟩ a).trans ?_
    rcases w with _ | q
    · simp only [Option.elim, bound]
      rw [Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm (Real.exp Λ)]
      exact mul_le_mul_of_nonneg_right (exp_le_lem_167 hGG' hr) (Real.exp_pos _).le
    · simp [bound]

end aux_sym_5167.V.AuxNs1934.aux_sym_66
