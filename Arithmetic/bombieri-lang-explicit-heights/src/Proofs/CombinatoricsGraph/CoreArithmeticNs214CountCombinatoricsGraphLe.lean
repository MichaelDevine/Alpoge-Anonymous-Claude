module

public import Proofs.CoreArithmetic.CoreArithmeticNs214Mono
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214MvpolyPolyExists

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : CoreArithmeticNs1976 → TensorLiouvilleNs32 → ℕ → Prop} {D PolynomialRingsNs2078 X : Type} [Fintype D] [Fintype PolynomialRingsNs2078] [Fintype X]

lemma combinatorics_graph_le_lem_1782 : card (MatrixLinearNs380 D PolynomialRingsNs2078) = 2 * (card D * card D) + card PolynomialRingsNs2078 := by simp

lemma combinatorics_graph_le_lem_3106 : card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) + card (ArtinGaloisNs636 D PolynomialRingsNs2078) = 640 * card (D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) ∧
    card (ArtinGaloisNs636 D PolynomialRingsNs2078) ≤ card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) := by
  have kinds : card (combinatoricsGraphDef_78 D PolynomialRingsNs2078) + (card (ArtinGaloisNs636 D PolynomialRingsNs2078) + card (ArtinGaloisNs636 D PolynomialRingsNs2078)) = card (D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) := by
    rw [← Fintype.card_of_bijective (bij_prop_lem_52 (D := D) (PolynomialRingsNs2078 := PolynomialRingsNs2078)), Fintype.card_sum, Fintype.card_sum]
  have sum : card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) = card (combinatoricsGraphDef_78 D PolynomialRingsNs2078) * 640 + card (ArtinGaloisNs636 D PolynomialRingsNs2078) * 1279 := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_const, card_univ, smul_eq_mul]
  omega

private lemma abs_sum_eventually_lem {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  have low := Nat.lt_pow_succ_log_self one_lt_two (4 * (d * d))
  have high := Nat.pow_log_le_self 2 (x := 4 * (d * d)) (by positivity)
  refine ⟨Nat.log 2 (4 * (d * d)) + 1, 2 ^ (Nat.log 2 (4 * (d * d)) + 1) - 2 * (d * d), ?_, ?_, ?_⟩ <;> omega

section Count
variable (h_dvd_hyp_98 : card (MatrixLinearNs380 D PolynomialRingsNs2078) ≤ 8 * (card D * card D)) (h2 : card (MatrixLinearNs380 D PolynomialRingsNs2078) ≤ 2 * card PolynomialRingsNs2078)

include h_dvd_hyp_98 in
lemma combinatorics_graph_le_lem_1522 : 40960 * card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) ≤ (40960 * card D) ^ 5 := by
  have h := (Nat.le_add_right _ _).trans_eq (combinatorics_graph_le_lem_3106 (D := D) (PolynomialRingsNs2078 := PolynomialRingsNs2078)).1
  rw [Fintype.card_prod, Fintype.card_prod] at h
  calc 40960 * card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078)
      ≤ 40960 * (640 * (card D * (8 * (card D * card D) * (8 * (card D * card D))))) := by
        refine Nat.mul_le_mul_left _ (h.trans ?_)
        gcongr
    _ = 40960 ^ 2 * card D ^ 5 := by ring
    _ ≤ 40960 ^ 5 * card D ^ 5 := by gcongr; norm_num
    _ = (40960 * card D) ^ 5 := (mul_pow ..).symm

include h_dvd_hyp_98 h2 in
lemma combinatorics_graph_le_lem_1772 : (card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) := by
  have part : card (D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) ≤ 16 * card (ArtinGaloisNs636 D PolynomialRingsNs2078) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    calc card D * (card (MatrixLinearNs380 D PolynomialRingsNs2078) * card (MatrixLinearNs380 D PolynomialRingsNs2078)) ≤ card D * (8 * (card D * card D) * (2 * card PolynomialRingsNs2078)) := by gcongr
      _ = 16 * card (ArtinGaloisNs636 D PolynomialRingsNs2078) := by simp only [Fintype.card_prod]; ring
  have h_eq_hyp_9226 := (Nat.cast_le (α := ℝ)).2 part
  have sum := congrArg (Nat.cast (R := ℝ)) (combinatorics_graph_le_lem_3106 (D := D) (PolynomialRingsNs2078 := PolynomialRingsNs2078)).1
  push_cast at h_eq_hyp_9226 sum
  linarith

end Count

private lemma combinatorics_graph_eq_lem_3850 {coreArithmeticDef_1150 s : ℕ} {π : D → Equiv.Perm X} (h : IsCoreArithmeticExistsPred16 coreArithmeticDef_1150 s π) :
    IsCoreArithmeticExistsPred16 coreArithmeticDef_1150 s fun k : IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078 => core_arithmetic_eq_lem_9548 π k.1 true * (core_arithmetic_eq_lem_9548 π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, h_step_hyp_38592, comm⟩ := h
  have h_step_hyp_51158 : ∀ l : MatrixLinearNs380 D PolynomialRingsNs2078, submoduleMvpolyPolyDef π l ∈ CoreArithmeticNs782 e := by
    rintro (l | l)
    exacts [comm _, one_mem _]
  have h_step_hyp_56348 : ∀ (q : combinatoricsGraphDef_78 D PolynomialRingsNs2078 ⊕ ArtinGaloisNs636 D PolynomialRingsNs2078) b, core_arithmetic_eq_lem_9548 π q b ∈ CoreArithmeticNs782 e := by
    rintro (k | g) (_ | _)
    exacts [h_step_hyp_51158 _, mul_mem (h_step_hyp_51158 _) (comm _), comm _, comm _]
  exact ⟨Y, _, e, h_step_hyp_38592, fun k => mul_mem (h_step_hyp_56348 _ _) (inv_mem (h_step_hyp_56348 _ _))⟩

private lemma combinatorics_graph_le_lem_1556 {x x' d L c : ℕ} {δ Ψ h_step_hyp_19362 Φ prop_fld_2348 : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ prop_fld_2348) (hΦ : x * d * Ψ ≤ Φ)
    (h : x' * L ^ 2 * h_step_hyp_19362 ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * h_step_hyp_19362 ≤ (1 + δ) * Φ + (d * c : ℕ) * prop_fld_2348 ^ 2 :=
  calc x' * (d * (L * L) : ℕ) * h_step_hyp_19362 = d * (x' * L ^ 2 * h_step_hyp_19362) := by push_cast; ring
    _ ≤ d * ((1 + δ) * x * Ψ + c * x' ^ 2) := by gcongr
    _ = (1 + δ) * (x * d * Ψ) + (d * c : ℕ) * x' ^ 2 := by push_cast;       ring
    _ ≤ (1 + δ) * Φ + (d * c : ℕ) * prop_fld_2348 ^ 2 := by gcongr

private lemma combinatorics_graph_le_lem_2734 {u B : ℕ} {δ Φ prop_fld_2348 : ℝ} (prop_fld_1244 : 0 ≤ δ) (hδ : δ ≤ 1) (h_step_hyp_61424 : 0 ≤ prop_fld_2348) (hX : prop_fld_2348 ≤ B)
    (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * prop_fld_2348 ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 :=
  calc (1 + δ) * Φ + u * prop_fld_2348 ^ 2 ≤ (1 + δ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ ≤ (1 + 1 : ℝ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ = (u + 2 : ℝ) * B ^ 2 := by ring
    _ ≤ (u + 2 : ℝ) ^ 2 * B ^ 2 := by
        gcongr
        exact le_self_pow₀ (by linarith [u.cast_nonneg (α := ℝ)]) two_ne_zero
    _ = ((u + 2) * B : ℕ) ^ 2 := by push_cast; ring

private lemma combinatorics_graph_le_lem_2978 {x A m u c t : ℕ} {δ y Ψ Φ prop_fld_2348 : ℝ} (prop_fld_1244 : 0 ≤ δ) (hδ : 4 * δ ≤ 1) (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ)
    (hx : x ≤ prop_fld_2348) (hy0 : 0 ≤ y) (hy : y ≤ prop_fld_2348) (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * prop_fld_2348 ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * prop_fld_2348 ^ 2 := by
  have hX : 0 ≤ prop_fld_2348 := hy0.trans hy
  have ht' : (u + 2 * (m * c) : ℝ) ≤ t := by exact_mod_cast ht
  have pos : 0 ≤ 1 - 4 * δ := by linarith
  have once : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have val_exists_of_sum_lem_8 : (1 - 4 * δ) * (1 + δ) * (1 + δ) ≤ 1 - δ := by nlinarith [mul_nonneg prop_fld_1244 (mul_nonneg prop_fld_1244 prop_fld_1244)]
  have main : x * m * ((1 + δ) * (Ψ / 640)) ≤ (1 - δ) * Φ + u * prop_fld_2348 ^ 2 :=
    calc x * m * ((1 + δ) * (Ψ / 640)) ≤ x * ((1 - 4 * δ) * 640 * A) * ((1 + δ) * (Ψ / 640)) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (x * A * Ψ) := by ring
      _ ≤ (1 - 4 * δ) * (1 + δ) * ((1 + δ) * Φ + u * prop_fld_2348 ^ 2) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (1 + δ) * Φ + (1 - 4 * δ) * (1 + δ) * (u * prop_fld_2348 ^ 2) := by ring
      _ ≤ (1 - δ) * Φ + 1 * (u * prop_fld_2348 ^ 2) := by gcongr
      _ = (1 - δ) * Φ + u * prop_fld_2348 ^ 2 := by ring
  calc x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y)
      = x * m * ((1 + δ) * (Ψ / 640)) + m * c * (x * x + x * y) := by ring
    _ ≤ (1 - δ) * Φ + u * prop_fld_2348 ^ 2 + m * c * (prop_fld_2348 * prop_fld_2348 + prop_fld_2348 * prop_fld_2348) := by gcongr
    _ = (1 - δ) * Φ + (u + 2 * (m * c)) * prop_fld_2348 ^ 2 := by ring
    _ ≤ (1 - δ) * Φ + t * prop_fld_2348 ^ 2 := by gcongr

private lemma combinatorics_graph_le_lem_434 {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma combinatorics_graph_exists_lem_292 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → MatrixLinearNs1970 𝓕 p j) {a : ℕ} (hL : card (MatrixLinearNs380 D PolynomialRingsNs2078) = 2 ^ a)
    (hL2 : 2 ≤ card (MatrixLinearNs380 D PolynomialRingsNs2078))
    (wittSubspaceDef_534 : (card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078)) (c : ℕ) :
    ∃ t f, CoreArithmeticNs1660 hyp D (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have h_step_hyp_63394 : card (BitHypercube a) = 2 ^ a := by simp
  obtain ⟨c₁, merge⟩ := combinatorics_graph_prop_lem_6 D (BitHypercube a) (MatrixLinearNs380 D PolynomialRingsNs2078) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq (h_step_hyp_63394.trans hL.symm)) c hδ
  obtain ⟨c₂, cross⟩ := star D PolynomialRingsNs2078 c₁ hδ
  obtain ⟨t, h₁, h_eq_hyp_698, hd, h_eq_hyp_8346, h_card_hyp_132⟩ : ∃ t, c₁ ≤ t ∧ c₁ * c₂ + c₂ ≤ t ∧ card D + 1 ≤ t ∧
      card D * c₁ + 2 * (card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) * c₂) ≤ t ∧ 6 + c₂ * (card D * c₁ + 3) ≤ t :=
    ⟨c₁ + (c₁ * c₂ + c₂) + (card D + 1) + (card D * c₁ + 2 * (card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) * c₂)) + (6 + c₂ * (card D * c₁ + 3)),
      by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → BitHypercube a),
    fun 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ ok hy artin_galois_eq_lem_8704 sd hΦ H => ?_⟩
  have hX := H.core_arithmetic_le_lem_6138
  obtain ⟨X, _, _, π, Ψ, h_step_hyp_17376, sym, state, tensorLiouvilleDef_76⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.core_arithmetic_le_lem_1730 (by omega))
  obtain ⟨h_step_hyp_19362, h_step_hyp_6710, h_step_hyp_9084⟩ := merge 𝒜 X X' π π' ε v nR N K B Ψ lift state (sd.core_arithmetic_le_lem_3390 h₁) (tensorLiouvilleDef_76.trans hΦ)
  have det_eq_lem_278 : (card X' : ℝ) * 2 ≤ prop_fld_2348 :=
    le_trans (by exact_mod_cast combinatorics_graph_le_lem_434 (hL2.trans_eq (hL.trans h_step_hyp_63394.symm)) ε) h_step_hyp_17376
  have h_le_hyp_3866 : (card X' : ℝ) ≤ prop_fld_2348 := by linarith
  have hXB : card X' ≤ B := by exact_mod_cast h_le_hyp_3866.trans sd.nodes
  have h_eq_hyp_9802 := combinatorics_graph_le_lem_1556 hδ.le h_le_hyp_3866 tensorLiouvilleDef_76 h_step_hyp_9084
  rw [← Fintype.card_prod, ← Fintype.card_prod] at h_eq_hyp_9802
  have load : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) := le_trans (by nlinarith) (Nat.mul_le_mul_right _ h_eq_hyp_698)
  have state₂ := cross 𝒜 X' π' nR _ _ ((card D * c₁ + 2) * B) h_step_hyp_19362 ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) h_step_hyp_6710 (load.trans_lt sd.load)
    (h_eq_hyp_9802.trans (combinatorics_graph_le_lem_2734 hδ.le (by norm_num) hX sd.nodes hΦ)) sd.sum_prop_of_witt_mvpoly_lem
    (sd.core_arithmetic_le_lem_6522 (Nat.mul_le_mul (by omega) hXB) (by omega))
  have count : N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + t * B :=
    calc N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + 6 * B + c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
      _ = N + (6 + c₂ * (card D * c₁ + 3)) * B := by ring
      _ ≤ N + t * B := by gcongr
  obtain ⟨Y, _, e, h_step_hyp_38592, comm⟩ := combinatorics_graph_eq_lem_3850 (PolynomialRingsNs2078 := PolynomialRingsNs2078) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith, ⟨Y, _, e, h_step_hyp_38592.trans (Nat.le_mul_of_pos_left _ (by omega)), comm⟩,
    (state₂.combinatorics_graph_eq_lem_5482 (.refl _)).mono (by omega) (by gcongr; omega) count load le_rfl, ?_⟩
  have h_step_hyp_7622 : 0 ≤ Φ := le_trans (mul_nonneg (by positivity) state.tensor_liouville_le_lem_6) tensorLiouvilleDef_76
  exact combinatorics_graph_le_lem_2978 hδ.le (by norm_num) h_step_hyp_6710.tensor_liouville_le_lem_6 h_step_hyp_7622 h_le_hyp_3866 (by positivity) (sd.sum_le_lem_976 (by omega)) wittSubspaceDef_534 h_eq_hyp_8346 h_eq_hyp_9802

lemma combinatorics_graph_exists_lem_170 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → MatrixLinearNs1970 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ σ, 0 < card (IsMvpolyPolyExistsPred176 D (Fin σ)) ∧ 40960 * card (IsMvpolyPolyExistsPred176 D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, CoreArithmeticNs1660 hyp D (IsMvpolyPolyExistsPred176 D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, ha, h_dvd_hyp_98, h2⟩ := abs_sum_eventually_lem hD
  have hL : card (MatrixLinearNs380 D (Fin σ)) = 2 ^ a := by rw [combinatorics_graph_le_lem_1782, Fintype.card_fin, ha]
  have h_diff_on_diff_hyp_6 := Nat.mul_pos hD hD
  have hσ : 0 < σ := by omega
  refine ⟨σ, lt_of_lt_of_le ?_ combinatorics_graph_le_lem_3106.2, combinatorics_graph_le_lem_1522 (hL ▸ h_dvd_hyp_98), combinatorics_graph_exists_lem_292 hh hL (by omega)
    (combinatorics_graph_le_lem_1772 (hL ▸ h_dvd_hyp_98) (by rwa [hL, Fintype.card_fin]))⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  positivity

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
