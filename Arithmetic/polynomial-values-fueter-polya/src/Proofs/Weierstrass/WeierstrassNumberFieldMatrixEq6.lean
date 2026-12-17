module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix23
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

private lemma det_zmod_eq_lem_7 {p : ℕ} (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private lemma matrix_zmod_ne_zero_lem_3 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, det_zmod_eq_lem_7, one_smul,
    Matrix.one_mulVec, Matrix.mulVec_zero] at this

private lemma eq_of_weierstrass_lem_85 {K : Type} [Field K] {W' : WeierstrassCurve.Affine K}
    {P : W'.Point} (hP : P ≠ 0) : P.xRep 1 = 1 := by
  cases P with
  | zero => exact absurd rfl hP
  | some h => simp [WeierstrassCurve.Affine.Point.xRep_some]

private lemma aux_sym_10584 {K : Type} [Field K] {W' : WeierstrassCurve.Affine K}
    {P Q : W'.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  refine WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (funext fun i => ?_)
  fin_cases i
  · exact h
  · exact (eq_of_weierstrass_lem_85 hP).trans (eq_of_weierstrass_lem_85 hQ).symm

variable {F : Type} [Field F] [NumberField F]

private lemma aux_iff_lem_330 {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ aux_sym_7900 v x ↔ v.valuation F x ≤ 1 := by
  unfold aux_sym_7900
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma ne_zero_of_weierstrass_lem_4 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0)
    {v : HeightOneSpectrum (𝓞 F)} (aux_sym_6589 : 0 < -aux_sym_7900 v (aux_sym_4971 W)) : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0 := by
  constructor
  · intro h
    simp [aux_sym_4971, h, aux_sym_7900] at aux_sym_6589
  · intro h
    have hj : aux_sym_4971 W = ((1728 : ℕ) : F) := by
      have hrel := W.c_relation
      rw [h] at hrel
      rw [aux_sym_4971, div_eq_iff hΔ]
      push_cast
      linear_combination -hrel
    have h0 := (aux_iff_lem_330 (v := v) ((1728 : ℕ) : F)).2
      (by have h1 := v.valuation_le_one (K := F) ((1728 : ℕ) : 𝓞 F); exact_mod_cast h1)
    rw [hj] at aux_sym_6589
    omega

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem zmod_eq_of_weierstrass_ring_hom_lem (h_step_25124 : zmodComplexDef_3)
    (h_step_8352 : matrixZmodFinsetDef) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (P : aux_decl_720 F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0) (aux_sym_6589 : 0 < -aux_sym_7900 v (aux_sym_4971 W)) {Ω : Type} [Field Ω]
    [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((aux_sym_7900 w y : ℝ) : WithTop ℝ))
    (κ : aux_sym_540 p →+* L) (l : ℝ) :
    ∃ Λ : ℝ, ∀ (x : Ω) (g h : SL(2, ℤ)), ν x = ((l : ℝ) : WithTop ℝ) →
      AuxNs1099 P.e ν κ x g Λ → AuxNs1099 P.e ν κ x h Λ →
      ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
        h.1.map ((↑) : ℤ → ZMod p) = ε • g.1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  obtain ⟨d, hd⟩ : ∃ d : (Fin 2 → ZMod p) → (Fin 2 → ZMod p) → L, ∀ a b, d a b =
      (aux_sym_3180 0 p : L) * weierstrassAlgHomZmodDef_6 P.e 0 a -
        (aux_sym_3180 0 p : L) * weierstrassAlgHomZmodDef_6 P.e 0 b := ⟨_, fun _ _ => rfl⟩
  refine ⟨p * l + 1 + ∑ aux_sym_1303 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), |(aux_sym_7900 w (d aux_sym_1303.1 aux_sym_1303.2) : ℝ)|,
    fun x g h hx aux_sym_9945 aux_sym_442 => ?_⟩
  set G := g.1.map ((↑) : ℤ → ZMod p) with hG
  set H := h.1.map ((↑) : ℤ → ZMod p) with hH
  have h_step_38913 : IsUnit G.det := by rw [hG, det_zmod_eq_lem_7]; exact isUnit_one
  have h_step_4260 : ∀ a, G.mulVec (G⁻¹.mulVec (H.mulVec a)) = H.mulVec a := fun a => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h_step_38913, Matrix.one_mulVec]
  have aux_sym_989 : ∀ a, a ≠ 0 → G⁻¹.mulVec (H.mulVec a) ≠ 0 := fun a ha h0 =>
    matrix_zmod_ne_zero_lem_3 h ha (by rw [← h_step_4260 a, h0, Matrix.mulVec_zero])
  have aux_sym_1515 : ∀ a, a ≠ 0 →
      weierstrassAlgHomZmodDef_6 P.e 0 a = weierstrassAlgHomZmodDef_6 P.e 0 (G⁻¹.mulVec (H.mulVec a)) := by
    intro a ha
    have h_step_35348 : H.mulVec a ≠ 0 := matrix_zmod_ne_zero_lem_3 h ha
    obtain ⟨β, h_step_22992, hβ⟩ := h_step_25124 0 p (H.mulVec a) h_step_35348
    obtain ⟨D₁, h_step_41229⟩ := aux_sym_442 0 a (fun n => ⟨β n, h_step_22992 n⟩) ha hβ
    obtain ⟨D₂, h_step_1551⟩ := aux_sym_9945 0 (G⁻¹.mulVec (H.mulVec a)) (fun n => ⟨β n, h_step_22992 n⟩) (aux_sym_989 a ha)
      (by rw [h_step_4260 a]; exact hβ)
    have hle := le_trans (le_min (h_step_41229 (max D₁ D₂) (le_max_left _ _))
      (h_step_1551 (max D₁ D₂) (le_max_right _ _))) (ν.map_sub _ _)
    rw [sub_sub_sub_cancel_right, ← sub_mul, ← map_sub, ← hd] at hle
    by_contra aux_sym_8036
    have aux_sym_6653 : d a (G⁻¹.mulVec (H.mulVec a)) ≠ 0 := by
      intro h0
      apply aux_sym_8036
      have hm : (aux_sym_3180 0 p : L) ≠ 0 :=
        Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (by norm_num) hp0))
      rw [hd] at h0
      exact mul_left_cancel₀ hm (sub_eq_zero.1 h0)
    rw [ν.map_mul, ν.map_pow, hν _ aux_sym_6653, hx, ← WithTop.coe_nsmul, ← WithTop.coe_add,
      WithTop.coe_le_coe, nsmul_eq_mul] at hle
    have hs := Finset.single_le_sum
      (f := fun aux_sym_1303 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => |(aux_sym_7900 w (d aux_sym_1303.1 aux_sym_1303.2) : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, G⁻¹.mulVec (H.mulVec a)))
    have habs := le_abs_self (aux_sym_7900 w (d a (G⁻¹.mulVec (H.mulVec a))) : ℝ)
    simp only at hs
    linarith
  obtain ⟨hc₄, h_step_48336⟩ := ne_zero_of_weierstrass_lem_4 hΔ aux_sym_6589
  have h_step_56076 : ∀ a, a ≠ 0 →
      G⁻¹.mulVec (H.mulVec a) = a ∨ G⁻¹.mulVec (H.mulVec a) = -a := by
    intro a ha
    have heq := aux_sym_1515 a ha
    simp only [weierstrassAlgHomZmodDef_6] at heq
    have h_step_39509 : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).2 hΔ
    have hcc : algebraMap F L W.c₄ * algebraMap F L W.c₆ ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 hc₄) ((map_ne_zero _).2 h_step_48336)
    have hx0 := add_right_cancel (mul_left_cancel₀ hcc ((div_left_inj' h_step_39509).1 heq))
    have aux_sym_8036 : ∀ c, c ≠ 0 → P.e c ≠ 0 := fun c hc h0 =>
      hc (P.aux_sym_8880 (h0.trans (map_zero P.e).symm))
    rcases aux_sym_10584 (aux_sym_8036 a ha) (aux_sym_8036 _ (aux_sym_989 a ha)) hx0 with h1 | h1
    · exact Or.inl (P.aux_sym_8880 h1).symm
    · rw [← map_neg] at h1
      have h2 := P.aux_sym_8880 h1
      exact Or.inr (neg_eq_iff_eq_neg.2 h2).symm
  have aux_sym_2202 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
      H.mulVec a = U.mulVec (G.mulVec a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    rcases h_step_56076 a ha with hb | hb
    · exact ⟨1, by simp, (h_step_4260 a).symm.trans (by rw [hb, Matrix.one_mulVec])⟩
    · exact ⟨-1, by simp, (h_step_4260 a).symm.trans
        (by rw [hb, Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.one_mulVec])⟩
  obtain ⟨U, hU, h_step_5967⟩ := h_step_8352 p _ H G (by omega) (Finset.card_le_two.trans (by norm_num)) aux_sym_2202
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, Or.inl rfl, by rw [h_step_5967, one_mul, one_smul]⟩
  · rw [Finset.mem_singleton.1 hU] at h_step_5967
    exact ⟨-1, Or.inr rfl, by rw [h_step_5967, neg_one_mul, neg_one_smul]⟩

end AuxNs3019
