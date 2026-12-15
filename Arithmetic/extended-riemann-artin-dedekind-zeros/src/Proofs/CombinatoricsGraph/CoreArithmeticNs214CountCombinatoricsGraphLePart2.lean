module

public import Proofs.CoreArithmetic.CoreArithmeticNs214MonoPart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214MvpolyPolyExistsPart2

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

lemma combinatorics_graph_le_lem_1782 : card (MatrixLinearNs380 D PolynomialRingsNs2078) = 2 * (card D * card D) + card PolynomialRingsNs2078 := by
  simp [MatrixLinearNs380]

lemma combinatorics_graph_le_lem_3106 : card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) + card (ArtinGaloisNs636 D PolynomialRingsNs2078) = 640 * card (D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) ∧
    card (ArtinGaloisNs636 D PolynomialRingsNs2078) ≤ card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) := by
  have h := Fintype.card_of_bijective (bij_prop_lem_52 (D := D) (PolynomialRingsNs2078 := PolynomialRingsNs2078))
  rw [Fintype.card_sum, Fintype.card_sum] at h
  have e : card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) = card (combinatoricsGraphDef_78 D PolynomialRingsNs2078) * 640 + card (ArtinGaloisNs636 D PolynomialRingsNs2078) * 1279 := by
    rw [Fintype.card_congr ((Equiv.sumSigmaDistrib fun q : combinatoricsGraphDef_78 D PolynomialRingsNs2078 ⊕ ArtinGaloisNs636 D PolynomialRingsNs2078 =>
      Fin (q.elim (fun _ => 640) fun _ => 1279)).trans
      ((Equiv.sigmaEquivProd (combinatoricsGraphDef_78 D PolynomialRingsNs2078) (Fin 640)).sumCongr
        (Equiv.sigmaEquivProd (ArtinGaloisNs636 D PolynomialRingsNs2078) (Fin 1279)))),
      Fintype.card_sum, Fintype.card_prod (combinatoricsGraphDef_78 D PolynomialRingsNs2078), Fintype.card_prod (ArtinGaloisNs636 D PolynomialRingsNs2078), Fintype.card_fin,
      Fintype.card_fin]
  omega

private lemma abs_sum_eventually_lem {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  obtain ⟨q, hq⟩ : ∃ q, q = d * d := ⟨_, rfl⟩
  have polynomial_rings_eq_lem_1442 : 0 < q := hq ▸ Nat.mul_pos hd hd
  have h1 : 4 * q < 2 ^ (Nat.log 2 (4 * q) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 := Nat.pow_log_le_self 2 (by omega : 4 * q ≠ 0)
  rw [pow_succ] at h1
  rw [← hq]
  refine ⟨Nat.log 2 (4 * q) + 1, 2 ^ Nat.log 2 (4 * q) * 2 - 2 * q, ?_⟩
  rw [pow_succ]
  omega

section Count
variable (h_dvd_hyp_98 : card (MatrixLinearNs380 D PolynomialRingsNs2078) ≤ 8 * (card D * card D)) (h2 : card (MatrixLinearNs380 D PolynomialRingsNs2078) ≤ 2 * card PolynomialRingsNs2078)

include h_dvd_hyp_98 in
lemma combinatorics_graph_le_lem_1522 : 40960 * card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) ≤ (40960 * card D) ^ 5 := by
  have h := (combinatorics_graph_le_lem_3106 (D := D) (PolynomialRingsNs2078 := PolynomialRingsNs2078)).1
  have : card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) ≤ 640 * card (D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) := by omega
  simp only [Fintype.card_prod] at this
  nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul h_dvd_hyp_98 h_dvd_hyp_98), Nat.zero_le (card D ^ 5)]

include h_dvd_hyp_98 h2 in
lemma combinatorics_graph_le_lem_1772 :
    (card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) := by
  have h := (combinatorics_graph_le_lem_3106 (D := D) (PolynomialRingsNs2078 := PolynomialRingsNs2078)).1
  have hk : card (D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) ≤ 16 * card (ArtinGaloisNs636 D PolynomialRingsNs2078) := by
    simp only [Fintype.card_prod]
    nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul h_dvd_hyp_98 h2)]
  rify at h hk
  rw [show (1 - 4 * (40960 : ℝ)⁻¹) * 640 = 640 - 1 / 16 by norm_num]
  linarith

end Count

private lemma combinatorics_graph_eq_lem_3850 {coreArithmeticDef_1150 s : ℕ} {π : D → Equiv.Perm X} (h : IsCoreArithmeticExistsPred16 coreArithmeticDef_1150 s π) :
    IsCoreArithmeticExistsPred16 coreArithmeticDef_1150 s fun k : IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078 => core_arithmetic_eq_lem_9548 π k.1 true * (core_arithmetic_eq_lem_9548 π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, hY, hπ⟩ := h
  have core_arithmetic_eq_lem_3266 : ∀ l : MatrixLinearNs380 D PolynomialRingsNs2078, submoduleMvpolyPolyDef π l ∈ CoreArithmeticNs782 e := by
    rintro (l | l)
    exacts [hπ _, one_mem _]
  have hvs : ∀ (q : combinatoricsGraphDef_78 D PolynomialRingsNs2078 ⊕ ArtinGaloisNs636 D PolynomialRingsNs2078) b, core_arithmetic_eq_lem_9548 π q b ∈ CoreArithmeticNs782 e := by
    rintro (k | g) (_ | _)
    exacts [core_arithmetic_eq_lem_3266 _, mul_mem (core_arithmetic_eq_lem_3266 _) (hπ _), hπ _, hπ _]
  exact ⟨Y, _, e, hY, fun k => mul_mem (hvs _ _) (inv_mem (hvs _ _))⟩

private lemma combinatorics_graph_le_lem_1556 {x x' d L c : ℕ} {δ Ψ h_step_hyp_19362 Φ prop_fld_2348 : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ prop_fld_2348)
    (hΦ : x * d * Ψ ≤ Φ) (h : x' * L ^ 2 * h_step_hyp_19362 ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * h_step_hyp_19362 ≤ (1 + δ) * Φ + (d * c : ℕ) * prop_fld_2348 ^ 2 := by
  push_cast
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 := mul_le_mul_of_nonneg_left h hd
  have h2 : (1 + δ) * (x * d * Ψ) ≤ (1 + δ) * Φ := mul_le_mul_of_nonneg_left hΦ (by linarith)
  have h3 : (x' : ℝ) ^ 2 ≤ prop_fld_2348 ^ 2 := pow_le_pow_left₀ x'.cast_nonneg hx 2
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hd c.cast_nonneg)
  linarith

private lemma combinatorics_graph_le_lem_2734 {u B : ℕ} {δ Φ prop_fld_2348 : ℝ} (prop_fld_1244 : 0 ≤ δ) (hδ : δ ≤ 1) (h_step_hyp_61424 : 0 ≤ prop_fld_2348)
    (hX : prop_fld_2348 ≤ B) (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * prop_fld_2348 ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 := by
  push_cast
  have hB : (0 : ℝ) ≤ B := h_step_hyp_61424.trans hX
  have hu : (0 : ℝ) ≤ u := u.cast_nonneg
  have h1 : (1 + δ) * Φ ≤ 2 * B ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 1 + δ),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) (sq_nonneg (B : ℝ))]
  have h2 : (u : ℝ) * prop_fld_2348 ^ 2 ≤ u * B ^ 2 := by gcongr
  nlinarith [mul_nonneg (mul_nonneg hu (by linarith : (0 : ℝ) ≤ u + 3)) (sq_nonneg (B : ℝ)),
    sq_nonneg (B : ℝ)]

private lemma combinatorics_graph_le_lem_2978 {x A m u c t : ℕ} {δ y Ψ Φ prop_fld_2348 : ℝ} (prop_fld_1244 : 0 ≤ δ) (hδ : 4 * δ ≤ 1)
    (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ) (hx : x ≤ prop_fld_2348) (hy0 : 0 ≤ y) (hy : y ≤ prop_fld_2348)
    (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * prop_fld_2348 ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * prop_fld_2348 ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have matrix_eq_lem_588 : (0 : ℝ) ≤ m * c := mul_nonneg m.cast_nonneg c.cast_nonneg
  have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
  have ht' : ((u + 2 * (m * c) : ℕ) : ℝ) ≤ t := by exact_mod_cast ht
  push_cast at ht'
  have e1 : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have e2 : (1 - 4 * δ) * (1 + δ) ^ 2 ≤ 1 - δ := by nlinarith [mul_nonneg prop_fld_1244 (mul_nonneg prop_fld_1244 prop_fld_1244)]
  have s1 := mul_le_mul_of_nonneg_left hm (mul_nonneg hx0 hΨ)
  have s2 := mul_le_mul_of_nonneg_left h (by nlinarith : 0 ≤ (1 + δ) * (1 - 4 * δ))
  have witt_subspace_eq_lem_2272 := mul_le_mul_of_nonneg_right e2 hΦ
  have witt_subspace_eq_lem_3180 := mul_le_mul_of_nonneg_right e1 (mul_nonneg hu0 (sq_nonneg prop_fld_2348))
  have witt_subspace_le_lem_560 := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hx0 hx) matrix_eq_lem_588
  have core_arithmetic_eq_lem_5898 := mul_le_mul_of_nonneg_left (mul_le_mul hx hy hy0 (hx0.trans hx)) matrix_eq_lem_588
  have val_mem_lem_44 := mul_le_mul_of_nonneg_right ht' (sq_nonneg prop_fld_2348)
  have h_eq_hyp_2210 := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 1 + δ)
  linarith

private lemma combinatorics_graph_le_lem_434 {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma combinatorics_graph_exists_lem_292 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → MatrixLinearNs1970 𝓕 p j) {a : ℕ} (hL : card (MatrixLinearNs380 D PolynomialRingsNs2078) = 2 ^ a)
    (hL2 : 2 ≤ card (MatrixLinearNs380 D PolynomialRingsNs2078))
    (wittSubspaceDef_534 : (card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078)) (c : ℕ) :
    ∃ t f, CoreArithmeticNs1660 hyp D (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have h_lt_hyp_186 : card (BitHypercube a) = card (MatrixLinearNs380 D PolynomialRingsNs2078) := by rw [hL]; simp
  obtain ⟨c₁, h₁⟩ := combinatorics_graph_prop_lem_6 D (BitHypercube a) (MatrixLinearNs380 D PolynomialRingsNs2078) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq h_lt_hyp_186) c hδ
  obtain ⟨c₂, h₂⟩ := star D PolynomialRingsNs2078 c₁ hδ
  obtain ⟨t, ht⟩ : ∃ t, t = c₁ + (c₁ * c₂ + c₂) + (card D + 1) +
    (card D * c₁ + 2 * (card (IsMvpolyPolyExistsPred176 D PolynomialRingsNs2078) * c₂)) + (6 + c₂ * (card D * c₁ + 3)) := ⟨_, rfl⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → BitHypercube a), ?_⟩
  rintro 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ ok hy hk sd hΦ ⟨X, _, _, π, Ψ, h_step_hyp_17376, sym, deriv_norm_integral_le_lem, tensorLiouvilleDef_76⟩
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    CombinatoricsGraphNs1028.unfold (F := Fin (2 * card D + 1) → BitHypercube a) sym (sd.core_arithmetic_le_lem_1730 (c := card D) (by omega))
  have det_eq_lem_278 := combinatorics_graph_le_lem_434 (by rwa [h_lt_hyp_186]) ε
  have h_step_hyp_61424 : (0 : ℝ) ≤ card X := (card X).cast_nonneg
  have hX' : (card X' : ℝ) * 2 ≤ card X := by exact_mod_cast det_eq_lem_278
  have h_le_hyp_13642 : (card X' : ℝ) ≤ prop_fld_2348 := by linarith [(card X').cast_nonneg (α := ℝ)]
  have h_le_hyp_6764 : card X' ≤ B := by exact_mod_cast h_le_hyp_13642.trans sd.nodes
  have h_step_hyp_13734 : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) :=
    calc c₂ * (c₁ * (K + 1) + 1) ≤ (c₁ * c₂ + c₂) * (K + 1) := by nlinarith [Nat.zero_le (c₂ * K)]
      _ ≤ t * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨h_step_hyp_19362, ns', h_step_hyp_19244⟩ :=
    h₁ 𝒜 X X' π π' ε v nR N K B Ψ lift deriv_norm_integral_le_lem (sd.core_arithmetic_le_lem_3390 (by omega)) (tensorLiouvilleDef_76.trans hΦ)
  have hA : card (D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078) = card D * (card (MatrixLinearNs380 D PolynomialRingsNs2078) * card (MatrixLinearNs380 D PolynomialRingsNs2078)) := by
    simp only [Fintype.card_prod]
  have submoduleDef_184 := combinatorics_graph_le_lem_1556 (d := card D) hδ.le h_le_hyp_13642 tensorLiouvilleDef_76 h_step_hyp_19244
  have tb := combinatorics_graph_le_lem_2734 (u := card D * c₁) hδ.le (by norm_num) (by linarith) sd.nodes hΦ
  have s₁ := h₂ 𝒜 X' π' nR (N + 6 * B) (c₁ * (K + 1)) ((card D * c₁ + 2) * B) h_step_hyp_19362 ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) ns' (lt_of_le_of_lt h_step_hyp_13734 sd.load)
    (by rw [hA]; exact submoduleDef_184.trans tb)
    sd.sum_prop_of_witt_mvpoly_lem (sd.core_arithmetic_le_lem_6522 (Nat.mul_le_mul (by omega) h_le_hyp_6764) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := combinatorics_graph_eq_lem_3850 (PolynomialRingsNs2078 := PolynomialRingsNs2078) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith,
    ⟨Y, _, e, hY.trans (Nat.le_mul_of_pos_left _ (by omega)), hc⟩,
    (s₁.combinatorics_graph_eq_lem_5482 (Equiv.refl _)).mono (by omega) ?_ ?_ h_step_hyp_13734 le_rfl, ?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h_le_hyp_6764)) _
  · have h1 : c₂ * ((card D * c₁ + 2) * B + card X') ≤ c₂ * (card D * c₁ + 3) * B :=
      calc _ ≤ c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
        _ = _ := by ring
    have h2 : (6 + c₂ * (card D * c₁ + 3)) * B ≤ t * B := Nat.mul_le_mul_right _ (by omega)
    have h3 : (6 + c₂ * (card D * c₁ + 3)) * B = 6 * B + c₂ * (card D * c₁ + 3) * B := by ring
    omega
  · exact combinatorics_graph_le_lem_2978 (u := card D * c₁) hδ.le (by norm_num) ns'.tensor_liouville_le_lem_6
      (le_trans (mul_nonneg (by positivity) deriv_norm_integral_le_lem.tensor_liouville_le_lem_6) tensorLiouvilleDef_76) h_le_hyp_13642 (by positivity)
      (sd.sum_le_lem_976 (by omega)) wittSubspaceDef_534 (by omega) (by rw [hA]; exact submoduleDef_184)

lemma combinatorics_graph_exists_lem_170 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → MatrixLinearNs1970 𝓕 p j) (D : Type) [Fintype D]
    (hD : 0 < card D) :
    ∃ σ, 0 < card (IsMvpolyPolyExistsPred176 D (Fin σ)) ∧ 40960 * card (IsMvpolyPolyExistsPred176 D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, CoreArithmeticNs1660 hyp D (IsMvpolyPolyExistsPred176 D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, h1, h2, h3⟩ := abs_sum_eventually_lem hD
  have hL : card (MatrixLinearNs380 D (Fin σ)) = 2 ^ a := by rw [combinatorics_graph_le_lem_1782, Fintype.card_fin, h1]
  have h_dvd_hyp_98 : card (MatrixLinearNs380 D (Fin σ)) ≤ 8 * (card D * card D) := hL ▸ h2
  have h2' : card (MatrixLinearNs380 D (Fin σ)) ≤ 2 * card (Fin σ) := by rw [hL, Fintype.card_fin]; exact h3
  have hL2 : 2 ≤ card (MatrixLinearNs380 D (Fin σ)) := by
    have := Nat.mul_pos hD hD
    rw [combinatorics_graph_le_lem_1782]; omega
  have hP : 0 < card (D × MatrixLinearNs380 D (Fin σ) × MatrixLinearNs380 D (Fin σ)) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_pos hD (Nat.mul_pos (by omega) (by omega))
  obtain ⟨h4, h5⟩ := combinatorics_graph_le_lem_3106 (D := D) (PolynomialRingsNs2078 := Fin σ)
  exact ⟨σ, by omega, combinatorics_graph_le_lem_1522 h_dvd_hyp_98, fun c => combinatorics_graph_exists_lem_292 hh hL hL2 (combinatorics_graph_le_lem_1772 h_dvd_hyp_98 h2') c⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
