module
public import Proofs.Matrix.MatrixZmodPrime25
public import Proofs.Matrix.MatrixZmodPrimeEq23
public import Proofs.Norm.ZmodPrimeComplex2

@[expose] public section

namespace AuxNs3019.AuxNs2613

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem norm_le_of_zmod_complex_lem (φ : ZMod p → ℂ) (s t : ZMod p) : ‖zmodPrimeComplexDef_3 φ s t‖ ≤ complexNormSumDef_6 φ ^ 2 := by
  unfold zmodPrimeComplexDef_3
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x, ‖φ (x + s) * (starRingEnd ℂ) (φ x) * zmodComplexDef_9 (-(2 * x + s) * t)‖ =
      ‖φ (x + s)‖ * ‖φ x‖ := by
    intro x
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_eq_of_zmod_lem, mul_one]
  simp only [h1]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  have hs : ∑ x : ZMod p, ‖φ (x + s)‖ ^ 2 = ∑ x, ‖φ x‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => rfl
  rw [hs, complexNormSumDef_6, sq]

theorem norm_le_of_matrix_zmod_lem_3 (hW : matrixZmodPrimeDef_9) (hU : zmodPrimeNormDef_2)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : matrixZmodComplexDef_7 ρ) (hp : auxDef_5059 ≤ p)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (g : SL(2, ZMod p))
    (c c' : ZMod 48) :
    ‖aux_sym_71 (ρ g *ᵥ zmodComplexExpDef (p := p) c τ) (zmodComplexExpDef (p := p) c' τ)‖ ^ 2 ≤
      ((zmodFinsetCardDef τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p *
        (complexNormSumDef_6 (zmodComplexExpDef (p := p) c τ) ^ 2 * complexNormSumDef_6 (zmodComplexExpDef (p := p) c' τ) ^ 2) := by
  classical
  set u := zmodComplexExpDef (p := p) c τ with hu
  set u' := zmodComplexExpDef (p := p) c' τ with hu'
  have aux_sym_8215 : 5 ≤ p := aux_sym_10850 hp
  have hA : ∀ φ : ZMod p → ℂ, (∑ x, ‖φ x‖ ^ 2) = complexNormSumDef_6 φ ^ 2 := fun φ =>
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)).symm
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_step_53399 := hW p ρ aux_sym_8215 hρ g u u'
  have heq : aux_sym_71 (ρ g *ᵥ u) u' = star u' ⬝ᵥ (ρ g *ᵥ u) := by
    unfold aux_sym_71 dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm]
  have h_step_37854 : 0 ≤ complexNormSumDef_6 u ^ 2 := by positivity
  have h_step_43276 : 0 ≤ complexNormSumDef_6 u' ^ 2 := by positivity
  have h_step_41257 : 0 ≤ complexNormSumDef_6 u ^ 2 * complexNormSumDef_6 u' ^ 2 := mul_nonneg h_step_37854 h_step_43276
  have hq : (0 : ℝ) < (p : ℝ) ^ 9 := by positivity
  have h_step_41736 : complexNormSumDef_6 u ^ 2 * complexNormSumDef_6 u' ^ 2 * (1 / (p : ℝ) ^ 9) ≤
      complexNormSumDef_6 u ^ 2 * complexNormSumDef_6 u' ^ 2 * (2 / (p : ℝ) ^ 9) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hq.le) h_step_41257
  have h_step_54553 : (0 : ℝ) ≤ 2 / (p : ℝ) ^ 9 := by positivity
  have h_step_12338 : ∀ v : Fin 2 → ZMod p,
      ‖zmodPrimeComplexDef_3 u (v 1) (v 0)‖ * ‖zmodPrimeComplexDef_3 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
        complexNormSumDef_6 u ^ 2 * complexNormSumDef_6 u' ^ 2 *
          ((if AuxNs3881 p τ.im v ∧ AuxNs3881 p τ.im (g.1 *ᵥ v) then 1 else 0) + 2 / (p : ℝ) ^ 9) := by
    intro v
    have hb1 := (hU p c τ hp hτ).2 hy (v 1) (v 0)
    have hb2 := (hU p c' τ hp hτ).2 hy ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    rw [hA u] at hb1
    rw [hA u'] at hb2
    have aux_sym_3055 := norm_le_of_zmod_complex_lem u (v 1) (v 0)
    have aux_sym_2416 := norm_le_of_zmod_complex_lem u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    have n1 := norm_nonneg (zmodPrimeComplexDef_3 u (v 1) (v 0))
    have aux_sym_6544 := norm_nonneg (zmodPrimeComplexDef_3 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0))
    by_cases h : AuxNs3881 p τ.im v ∧ AuxNs3881 p τ.im (g.1 *ᵥ v)
    · rw [if_pos h]
      calc _ ≤ complexNormSumDef_6 u ^ 2 * complexNormSumDef_6 u' ^ 2 := mul_le_mul aux_sym_3055 aux_sym_2416 aux_sym_6544 h_step_37854
        _ ≤ _ := le_mul_of_one_le_right h_step_41257 (by linarith)
    · rw [if_neg h, zero_add]
      rcases not_and_or.1 h with h1 | h1
      · have h_step_27555 : ‖zmodPrimeComplexDef_3 u (v 1) (v 0)‖ ≤ complexNormSumDef_6 u ^ 2 / (p : ℝ) ^ 9 := hb1.resolve_right h1
        calc _ ≤ complexNormSumDef_6 u ^ 2 / (p : ℝ) ^ 9 * complexNormSumDef_6 u' ^ 2 := mul_le_mul h_step_27555 aux_sym_2416 aux_sym_6544 (by positivity)
          _ = complexNormSumDef_6 u ^ 2 * complexNormSumDef_6 u' ^ 2 * (1 / (p : ℝ) ^ 9) := by ring
          _ ≤ _ := h_step_41736
      · have hb2' : ‖zmodPrimeComplexDef_3 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤ complexNormSumDef_6 u' ^ 2 / (p : ℝ) ^ 9 :=
          hb2.resolve_right h1
        calc _ ≤ complexNormSumDef_6 u ^ 2 * (complexNormSumDef_6 u' ^ 2 / (p : ℝ) ^ 9) := mul_le_mul aux_sym_3055 hb2' aux_sym_6544 h_step_37854
          _ = complexNormSumDef_6 u ^ 2 * complexNormSumDef_6 u' ^ 2 * (1 / (p : ℝ) ^ 9) := by ring
          _ ≤ _ := h_step_41736
  have hsum : ∑ v : Fin 2 → ZMod p,
      ‖zmodPrimeComplexDef_3 u (v 1) (v 0)‖ * ‖zmodPrimeComplexDef_3 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
        complexNormSumDef_6 u ^ 2 * complexNormSumDef_6 u' ^ 2 * ((zmodFinsetCardDef τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) := by
    refine (Finset.sum_le_sum fun v _ => h_step_12338 v).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 2
    · rw [zmodFinsetCardDef, Finset.card_filter]
      push_cast
      rfl
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, heq]
  calc ‖star u' ⬝ᵥ (ρ g *ᵥ u)‖ ^ 2 * p = p * ‖star u' ⬝ᵥ (ρ g *ᵥ u)‖ ^ 2 := by ring
    _ ≤ _ := h_step_53399.trans hsum
    _ = _ := by ring

theorem norm_le_of_matrix_zmod_lem (hU : zmodPrimeNormDef_2) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : matrixZmodComplexDef_7 ρ) (hp : auxDef_5059 ≤ p) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (g : SL(2, ZMod p)) (hg : g 1 0 ≠ 0) (c c' : ZMod 48) :
    ‖aux_sym_71 (ρ g *ᵥ zmodComplexExpDef (p := p) c τ) (zmodComplexExpDef (p := p) c' τ)‖ ≤
      100 * (1 + √(p / τ.im)) / √p * (complexNormSumDef_6 (zmodComplexExpDef (p := p) c τ) * complexNormSumDef_6 (zmodComplexExpDef (p := p) c' τ)) := by
  set K : ℝ := 100 * (1 + √(p / τ.im)) with h_step_23840
  have hK : 0 ≤ K := by positivity
  have h1 := aux_lem_15915 (zmodComplexExpDef (p := p) c τ) K hK ((hU p c τ hp hτ).1)
  have h2 := aux_lem_15915 (zmodComplexExpDef (p := p) c' τ) K hK ((hU p c' τ hp hτ).1)
  have h3 := norm_sum_le_of_matrix_lem hρ g hg (zmodComplexExpDef (p := p) c τ) (zmodComplexExpDef (p := p) c' τ)
  have hp0 : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have aux_sym_7560 : 0 ≤ complexNormSumDef_6 (zmodComplexExpDef (p := p) c' τ) := Real.sqrt_nonneg _
  have hs1 : 0 ≤ ∑ x, ‖zmodComplexExpDef (p := p) c' τ x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 : (∑ x, ‖zmodComplexExpDef (p := p) c τ x‖) * ∑ x, ‖zmodComplexExpDef (p := p) c' τ x‖ ≤
      K * (complexNormSumDef_6 (zmodComplexExpDef (p := p) c τ) * complexNormSumDef_6 (zmodComplexExpDef (p := p) c' τ)) := by
    calc _ ≤ (√K * complexNormSumDef_6 (zmodComplexExpDef (p := p) c τ)) * (√K * complexNormSumDef_6 (zmodComplexExpDef (p := p) c' τ)) :=
          mul_le_mul h1 h2 hs1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (√K * √K) * (complexNormSumDef_6 (zmodComplexExpDef (p := p) c τ) * complexNormSumDef_6 (zmodComplexExpDef (p := p) c' τ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hK]
  rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
  linarith


theorem aux_sym_8718 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : complexExpSumDef_7 n κ) (c : Fin 3 → ZMod 48) :
    auxDef_772 κ c ^ 2 = 0 ∨ auxDef_772 κ c ^ 2 = 1 := by
  unfold auxDef_772
  rw [hκ.1]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem eq_of_zmod_lem_358 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : complexExpSumDef_7 n κ) (c : Fin 3 → ZMod 48) :
    |(auxDef_772 κ c : ℝ)| = (auxDef_772 κ c : ℝ) ^ 2 := by
  rcases aux_sym_8718 hκ c with h | h
  · have h0 : auxDef_772 κ c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    simp [h0]
  · have h1 : (auxDef_772 κ c : ℝ) ^ 2 = 1 := by exact_mod_cast h
    rw [h1]
    have : |(auxDef_772 κ c : ℝ)| ^ 2 = 1 := by rw [sq_abs, h1]
    nlinarith [abs_nonneg (auxDef_772 κ c : ℝ)]

theorem aux_eq_zero_lem_562 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : complexExpSumDef_7 n κ) : auxDef_772 κ 0 = 0 := by
  have h := hκ.1 (fun _ => 0)
  have aux_sym_8036 : ¬ ((6 : ℤ) ∣ ∑ i, (fun _ : Fin 3 => (0 : ℤ)) i ∧
      (fun _ : Fin 3 => (0 : ℤ)) ⬝ᵥ (fun _ => 0) ≡ 2 * n [ZMOD 48]) := by
    rintro ⟨-, h2⟩
    simp only [dotProduct, mul_zero, Finset.sum_const_zero] at h2
    rcases hn with rfl | rfl | rfl | rfl <;> revert h2 <;> decide
  rw [if_neg aux_sym_8036] at h
  have h0 : κ (fun _ => 0) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  unfold auxDef_772
  simpa using h0

theorem aux_ne_zero_lem_749 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : complexExpSumDef_7 n κ) : ∃ c, auxDef_772 κ c ≠ 0 := by
  have key : ∀ v : Fin 3 → ℤ, (6 : ℤ) ∣ ∑ i, v i → v ⬝ᵥ v ≡ 2 * n [ZMOD 48] →
      ∃ c, auxDef_772 κ c ≠ 0 := by
    intro v h1 h2
    refine ⟨fun i => (v i : ZMod 48), ?_⟩
    rw [zmod_eq_lem_134 hκ]
    intro h0
    have h := hκ.1 v
    rw [if_pos ⟨h1, h2⟩, h0] at h
    norm_num at h
  rcases hn with rfl | rfl | rfl | rfl
  · exact key ![1, -1, 0] (by decide) (by decide)
  · exact key ![3, 2, 1] (by decide) (by decide)
  · exact key ![-4, 3, 1] (by decide) (by decide)
  · exact key ![-5, 3, 2] (by decide) (by decide)

theorem norm_prod_le_lem {z : Fin 3 → ℂ} {m x x' : Fin 3 → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i) (h : ∀ i, ‖z i‖ ≤ m i * (x i * x' i)) :
    ‖∏ i, z i‖ ≤ (∏ i, m i) * ((∏ i, x i) * ∏ i, x' i) := by
  rw [norm_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h i

theorem sum_eq_of_matrix_zmod_lem_7 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ ψ : (Fin 3 → ZMod p) → ℂ) :
    aux_sym_71 (matrixZmodComplexDef_8 ρ J φ) ψ = ∑ g ∈ matrixZmodFinsetDef_7 J, aux_sym_71 (aux_sym_9481 ρ g φ) ψ := by
  unfold aux_sym_71 matrixZmodComplexDef_8
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem norm_sum_le_of_matrix_lem_8 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : complexExpSumDef_7 n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) (M : ℝ)
    (hM : ∀ c c' : Fin 3 → ZMod 48, auxDef_772 κ c ≠ 0 → auxDef_772 κ c' ≠ 0 →
      ‖∏ i, aux_sym_71 (ρ g *ᵥ zmodComplexExpDef (c i) τ) (zmodComplexExpDef (c' i) τ)‖ ≤
        M * ((∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) * ∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c' i) τ))) :
    ‖aux_sym_71 (aux_sym_9481 ρ g (aux_sym_5297 κ τ)) (aux_sym_5297 κ τ)‖ ≤
      M * (∑ c, |(auxDef_772 κ c : ℝ)| * ∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) ^ 2 := by
  rw [zmod_complex_of_matrix_lem hκ, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  by_cases h0 : auxDef_772 κ c = 0
  · simp [h0]
  by_cases h_step_51736 : auxDef_772 κ c' = 0
  · simp [h_step_51736]
  calc |(auxDef_772 κ c : ℝ)| * |(auxDef_772 κ c' : ℝ)| *
        ‖∏ i, aux_sym_71 (ρ g *ᵥ zmodComplexExpDef (c i) τ) (zmodComplexExpDef (c' i) τ)‖ ≤
      |(auxDef_772 κ c : ℝ)| * |(auxDef_772 κ c' : ℝ)| *
        (M * ((∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) * ∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c' i) τ))) :=
        mul_le_mul_of_nonneg_left (hM c c' h0 h_step_51736) (by positivity)
    _ = _ := by ring

theorem sum_prod_le_of_matrix_lem (hG : zmodPrimeComplexDef_7) (hp : auxDef_5059 ≤ p) {n : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} (hκ : complexExpSumDef_7 n κ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) :
    (∑ c, (auxDef_772 κ c : ℝ) ^ 2 * (∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) ^ 2) -
        (p : ℝ)⁻¹ * (∑ c, |(auxDef_772 κ c : ℝ)| * ∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) ^ 2 ≤
      complexNormSumDef_6 (aux_sym_5297 (p := p) κ τ) ^ 2 := by
  set aux_sym_9593 : (Fin 3 → ZMod 48) → ℝ := fun c => ∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)
  set T : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℂ := fun c c' =>
    (auxDef_772 κ c : ℂ) * (auxDef_772 κ c' : ℂ) * ∏ i, aux_sym_71 (zmodComplexExpDef (p := p) (c i) τ) (zmodComplexExpDef (c' i) τ)
  have aux_sym_4200 : aux_sym_71 (aux_sym_5297 (p := p) κ τ) (aux_sym_5297 (p := p) κ τ) = ∑ c, ∑ c', T c c' := by
    have h := zmod_complex_of_matrix_lem hκ ρ 1 τ
    rw [eq_of_zmod_complex_lem_11] at h
    rw [h]
    simp only [map_one, one_mulVec, T]
  have hdiag : ∀ c, T c c = (((auxDef_772 κ c : ℝ) ^ 2 * aux_sym_9593 c ^ 2 : ℝ) : ℂ) := by
    intro c
    simp only [T, aux_sym_9593, aux_sym_2604]
    push_cast
    rw [Finset.prod_pow]
    ring
  have hoff : ∀ c c', c' ≠ c → ‖T c c'‖ ≤ (p : ℝ)⁻¹ * (|(auxDef_772 κ c : ℝ)| * aux_sym_9593 c * (|(auxDef_772 κ c' : ℝ)| * aux_sym_9593 c')) := by
    intro c c' aux_sym_8036
    obtain ⟨i0, aux_sym_8999⟩ : ∃ i0, c i0 ≠ c' i0 := by
      by_contra h
      push_neg at h
      exact aux_sym_8036 (funext h).symm
    have hb : ∀ i, ‖aux_sym_71 (zmodComplexExpDef (p := p) (c i) τ) (zmodComplexExpDef (c' i) τ)‖ ≤
        (if i = i0 then (p : ℝ)⁻¹ else 1) *
          (complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ) * complexNormSumDef_6 (zmodComplexExpDef (p := p) (c' i) τ)) := by
      intro i
      split_ifs with hi
      · subst hi
        have := (hG p τ hp hτ hy).2 (c i) (c' i) aux_sym_8999
        unfold aux_sym_71 complexNormSumDef_6
        calc _ ≤ _ := this
          _ = _ := by ring
      · rw [one_mul]; exact norm_le_of_complex_lem_26 _ _
    have aux_sym_8200 := norm_prod_le_lem (fun i => by split_ifs <;> positivity)
      (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
    rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (p : ℝ)⁻¹)] at aux_sym_8200
    simp only [Finset.mem_univ, if_true] at aux_sym_8200
    simp only [T, norm_mul, Complex.norm_intCast, aux_sym_9593]
    calc |(auxDef_772 κ c : ℝ)| * |(auxDef_772 κ c' : ℝ)| *
          ‖∏ i, aux_sym_71 (zmodComplexExpDef (p := p) (c i) τ) (zmodComplexExpDef (c' i) τ)‖ ≤
        |(auxDef_772 κ c : ℝ)| * |(auxDef_772 κ c' : ℝ)| * ((p : ℝ)⁻¹ *
          ((∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) * ∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c' i) τ))) :=
          mul_le_mul_of_nonneg_left aux_sym_8200 (by positivity)
      _ = _ := by ring
  set R : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℂ := fun c c' => if c' = c then 0 else T c c'
  have hsplit : ∑ c, ∑ c', T c c' = ∑ c, T c c + ∑ c, ∑ c', R c c' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : ∀ c', T c c' = (if c' = c then T c c else 0) + R c c' := by
      intro c'
      simp only [R]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl fun c' _ => this c', Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hR : ‖∑ c, ∑ c', R c c'‖ ≤ (p : ℝ)⁻¹ * (∑ c, |(auxDef_772 κ c : ℝ)| * aux_sym_9593 c) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ => ?_
    simp only [R]
    split_ifs with h
    · have : 0 ≤ aux_sym_9593 c := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      have : 0 ≤ aux_sym_9593 c' := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      rw [norm_zero]
      positivity
    · exact hoff c c' h
  have aux_sym_8919 : complexNormSumDef_6 (aux_sym_5297 (p := p) κ τ) ^ 2 = (aux_sym_71 (aux_sym_5297 (p := p) κ τ) (aux_sym_5297 κ τ)).re := by
    rw [aux_sym_2604, Complex.ofReal_re]
  have hd : (∑ c, T c c).re = ∑ c, (auxDef_772 κ c : ℝ) ^ 2 * aux_sym_9593 c ^ 2 := by
    simp only [hdiag]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  rw [aux_sym_8919, aux_sym_4200, hsplit, Complex.add_re, hd]
  have h2 := Complex.abs_re_le_norm (∑ c, ∑ c', R c c')
  have h3 := neg_abs_le (∑ c, ∑ c', R c c').re
  simp only [aux_sym_9593] at hR ⊢
  linarith

end AuxNs3019.AuxNs2613
