import Proofs.Matrix.MatrixDetSubmoduleLe16
import Proofs.Matrix.MatrixSubmoduleLinearMapEq29
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq7
import Proofs.Matrix.MatrixComplexFilterLe2
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_7279
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_10005 AuxNs1675 AuxStruct17 AuxStruct302 AuxNs457 Eqv auxDef_6215)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open aux_sym_9078.aux_sym_6091.G

def AuxStruct26 (γ : aux_sym_5458 (g + r)) (γ₀ : aux_sym_5458 g) : Prop := AuxNs3229 γ ∧ γ₀.1 = aux_sym_8626 γ.1
section
variable (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) {γ δ : aux_sym_5458 (g + r)} {γ₀ δ₀ : aux_sym_5458 g}
include aux_sym_1112
theorem AuxStruct26.aux_decl_456 (h : AuxStruct26 γ γ₀) : ∃ b c, c.IsSymm ∧ aux_sym_345 γ.1 = aux_sym_175 (aux_sym_345 γ₀.1) b c := by
  obtain ⟨γ', h1, b, c, hc, e⟩ := (((aux_sym_1112 g r).1 ℚ).1 _).1 ((aux_sym_1112 g r).2.2.1 γ h.1).1
  have e1 : aux_sym_345 γ₀.1 = γ' := by
    rw [h.2, ← (((aux_sym_1112 g r).1 ℚ).2.2 γ' h1 b c).1, ← e]
    rfl
  exact ⟨b, c, hc, e1 ▸ e⟩
theorem aux_exists_lem_126 (h : AuxNs3229 γ) : ∃ γ₀, AuxStruct26 γ γ₀ :=
  let ⟨_, γ₀, _, _, e, _⟩ := (aux_sym_1112 g r).2.2.1 γ h
  ⟨γ₀, h, e⟩
include aux_sym_1247
theorem AuxStruct26.mul (h : AuxStruct26 γ γ₀) (h' : AuxStruct26 δ δ₀) : AuxStruct26 (γ * δ) (γ₀ * δ₀) := by
  obtain ⟨P, hP⟩ := (aux_sym_1112 g r).2.1
  refine ⟨(hP _).1 (P.mul_mem ((hP _).2 h.1) ((hP _).2 h'.1)), Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_⟩
  obtain ⟨b, c, -, e⟩ := h.aux_decl_456 aux_sym_1112
  obtain ⟨b', c', -, e'⟩ := h'.aux_decl_456 aux_sym_1112
  change aux_sym_345 (γ₀ * δ₀).1 = aux_sym_8626 (aux_sym_345 (γ * δ).1)
  rw [aux_sym_2832.aux_sym_2869, aux_sym_2832.aux_sym_2869, e, e', (((aux_sym_1112 g r).1 ℚ).2.2 _ ((aux_sym_1247 g).2.1 γ₀).1 b c).2.1,
    (((aux_sym_1112 g r).1 ℚ).2.2 _ (mul_mem ((aux_sym_1247 g).2.1 γ₀).1 ((aux_sym_1247 g).2.1 δ₀).1) _ _).1]
theorem AuxStruct26.aux_decl_130 (h : AuxStruct26 γ γ₀) : AuxStruct26 γ⁻¹ γ₀⁻¹ := by
  obtain ⟨P, hP⟩ := (aux_sym_1112 g r).2.1
  obtain ⟨γ', h'⟩ := aux_exists_lem_126 aux_sym_1112 ((hP _).1 (P.inv_mem ((hP _).2 h.1)))
  have e := (h'.mul aux_sym_1247 aux_sym_1112 h).2
  rw [inv_mul_cancel] at e
  have e1 : γ' * γ₀ = 1 := Subtype.ext (e.trans
    (Matrix.submatrix_one _ ((Fin.castAdd_injective g r).sumMap (Fin.castAdd_injective g r))))
  rwa [← eq_inv_of_mul_eq_one_left e1]
theorem AuxStruct26.aux_sym_358 (aux_sym_9946 : auxDef_13014) (h : AuxStruct26 γ γ₀) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    aux_sym_2832.aux_sym_358 (aux_sym_47 γ.1 T) = aux_sym_47 γ₀.1 (aux_sym_2832.aux_sym_358 T) := by
  obtain ⟨b, c, hc, e⟩ := h.aux_decl_456 aux_sym_1112
  obtain ⟨z0, aux_sym_9445, -⟩ := (aux_sym_9946 g r).1 T hT
  have e1 := ((aux_sym_9946 g r).2.1 (aux_sym_2832.aux_sym_358 T) hT.2 (aux_sym_4028 T) _ aux_sym_9445).2.2.2.2 _ ((aux_sym_1247 g).2.1 γ₀).1 b c hc
  rw [z0, ← e, ← (aux_sym_1247 (g + r)).1, ← (aux_sym_1247 g).1] at e1
  rw [e1]
  ext i j
  simp [aux_sym_2832.aux_sym_358, aux_sym_283]
theorem aux_eq_lem_6100 (aux_sym_3185 : auxDef_11251) (h : AuxNs3229 γ) (h' : AuxNs3229 δ) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    aux_sym_47 δ.1 T ∈ aux_sym_10858 g r ∧ aux_sym_47 (γ * δ).1 T = aux_sym_47 γ.1 (aux_sym_47 δ.1 T) := by
  obtain ⟨a, -, b⟩ := (aux_sym_3185 g r T hT).2.2.2 _ ((aux_sym_1112 g r).2.2.1 δ h').1
  rw [(aux_sym_1247 (g + r)).1, (aux_sym_1247 (g + r)).1, (aux_sym_1247 (g + r)).1, aux_sym_2832.aux_sym_2869]
  exact ⟨a, b _ ((aux_sym_1112 g r).2.2.1 γ h).1⟩
theorem aux_lem_13836 (aux_sym_4723 : auxDef_8349) (h : AuxNs3229 γ) {𝔩 h_step_24355 : Lie (g + r)} (c : aux_sym_9078.aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355) {T : aux_sym_3628 (g + r)} (a : aux_sym_2832.aux_sym_7570 𝔩 T) :
    aux_sym_2832.aux_sym_7570 h_step_24355 (aux_sym_47 γ.1 T) := by
  rw [(aux_sym_1247 (g + r)).1]
  exact (((aux_sym_4723 g r _ ((aux_sym_1112 g r).2.2.1 γ h).1).2.2.2 _ _ c).2.2 T a.1).2.1 a
end

theorem exp_le_lem_300 (C n W Y : ℝ) (c k N : ℕ) (hC : 1 ≤ C) (hn : 0 ≤ n) (hW : 0 ≤ W) (hY : 2 ≤ Y)
    (hk : (2 : ℝ) ^ k ≤ Real.exp ((2 * c + 3) * Y)) (hN : (N : ℝ) ≤ Real.exp W) {B : ℝ}
    (hB : B = Real.exp (2 * (W + (C + n + 2 * c + 8) * Y))) :
    2 ≤ B ∧ C ≤ B ∧ Real.exp Y ≤ B ∧ N ≤ B ∧ 3 * 2 ^ k * (n * (n * (N * Real.exp Y) * N)) ≤ B := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have a1 : 0 ≤ c * Y := by positivity
  have a2 : C ≤ C * Y := by nlinarith
  have a3 : n ≤ n * Y := by nlinarith
  subst hB
  refine ⟨(aux_sym_6091.aux_sym_6404.exp_le_lem_239 2).trans (Real.exp_le_exp.2 (by linarith)), (aux_sym_6091.aux_sym_6404.exp_le_lem_239 C).trans (Real.exp_le_exp.2 (by linarith)),
    Real.exp_le_exp.2 (by linarith), hN.trans (Real.exp_le_exp.2 (by linarith)), ?_⟩
  calc _ ≤ Real.exp 3 * Real.exp ((2 * c + 3) * Y) * (Real.exp n * (Real.exp n * (Real.exp W * Real.exp Y) * Real.exp W)) := by
        gcongr <;> exact aux_sym_6091.aux_sym_6404.exp_le_lem_239 _
    _ ≤ _ := by
        simp only [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)

theorem aux_lem_28714 (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (aux_sym_2347 : aux_sym_6091.aux_sym_2883) (ch : aux_sym_6091.aux_sym_8136) (prop : aux_sym_6091.auxDef_12005) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014)
    (aux_sym_3185 : auxDef_11251) (aux_sym_4723 : auxDef_8349) (aux_sym_2479 : auxDef_8500) (aux_sym_4440 : auxDef_9806) (fix : auxDef_10392) (adm : complexDef_560) (c1 : AuxNs335) (c2 : aux_sym_2246) (aux_sym_7330 : complexDef_283) (aux_sym_2815 : auxDef_11606) :
    auxDef_993 := by
  intro g r c₀
  obtain ⟨C, hC, hE⟩ := aux_sym_2347 g
  obtain ⟨_, -, h_step_42058⟩ := aux_sym_2347 (g + r)
  obtain ⟨aux_sym_519, hB⟩ := aux_sym_4440 g r
  obtain ⟨c₁, h₁⟩ := c1 g r
  obtain ⟨c₂, h₂⟩ := c2 g r
  obtain ⟨aux_sym_10311, hA⟩ := aux_sym_7330 g r c₀
  obtain ⟨c, hc⟩ := aux_sym_6091.aux_sym_6404.exp_le_lem_202 (((c₁ + c₂) * (aux_sym_519 + 1) * 2 : ℕ) : ℝ) (C + Fintype.card (aux_sym_6975 (g + r)) + 2 * c₁ + 8)
    (2 * c₁ + 3) (Nat.cast_nonneg _) (by positivity) (by positivity) aux_sym_10311
  refine ⟨c * aux_sym_10311, fun Γ _ ρ π 𝒯 A a lam Y δ D hδ hb => ?_⟩
  have hY := D.two
  obtain ⟨h_step_4428, hnum⟩ := hc Y hY
  obtain ⟨𝔮, P, hP, aux_sym_3246⟩ := hA Γ ρ π 𝒯 A a lam Y (Y ^ c) δ D hδ hb h_step_4428
  obtain ⟨t₀, ht₀⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos _).trans_le hP))
  obtain ⟨hball, hT₀, h_step_44743, N, N', γ, hN, hN', h_step_40194, hSp, hγ, g1, g2, q, v₀, s₀, 𝔥, U, L, hG⟩ := aux_sym_3246 t₀ ht₀
  refine ⟨_, hT₀, N, N', by rwa [pow_mul], by rwa [pow_mul], h_step_40194, h_step_44743 ▸ hSp,
    aux_sym_2815 g r c₀ Γ ρ π 𝒯 A a lam Y D _ hT₀ ?_⟩
  obtain ⟨h_step_6258, hc0, -⟩ := D.base
  obtain ⟨k, hk, hch⟩ := D.ch
  obtain ⟨k', hk'⟩ : ∃ k', k' = (c₁ + 1) * (k + 1) + 1 := ⟨_, rfl⟩
  have h_step_10441 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₁ + 3) * Y) := (aux_sym_6091.aux_sym_6404.exp_le_lem_72 k').trans (Real.exp_le_exp.2 (by
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    rw [hk']; push_cast; nlinarith))
  have hW : 0 ≤ (Y ^ c) ^ aux_sym_10311 := by positivity
  obtain ⟨B, eB⟩ : ∃ B, B = Real.exp (2 * ((Y ^ c) ^ aux_sym_10311 + (C + Fintype.card (aux_sym_6975 (g + r)) + 2 * c₁ + 8) * Y)) := ⟨_, rfl⟩
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := exp_le_lem_300 C _ _ Y c₁ k' N' hC (Nat.cast_nonneg _) hW hY h_step_10441 hN' eB
  obtain ⟨n, n1, aux_sym_6544⟩ : ∃ n : ℕ, n * 2 ^ k' ≤ P.card ∧ (1 / 4) ^ n * (B ^ (aux_sym_519 + 1)) ^ (c₁ + c₂) ≤ 1 := by
    have hU : 0 ≤ (Y ^ c) ^ aux_sym_10311 + (C + Fintype.card (aux_sym_6975 (g + r)) + 2 * c₁ + 8) * Y := by positivity
    generalize (Y ^ c) ^ aux_sym_10311 + (C + Fintype.card (aux_sym_6975 (g + r)) + 2 * c₁ + 8) * Y = V at hU eB hnum
    refine ⟨⌈(((c₁ + c₂) * (aux_sym_519 + 1) * 2 : ℕ) : ℝ) * V⌉₊, ?_, ?_⟩
    · have := (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le h_step_10441 (by positivity) (by positivity)).trans
        (hnum.trans hP)
      exact_mod_cast this
    · have h1 := Nat.le_ceil ((((c₁ + c₂) * (aux_sym_519 + 1) * 2 : ℕ) : ℝ) * V)
      generalize ⌈(((c₁ + c₂) * (aux_sym_519 + 1) * 2 : ℕ) : ℝ) * V⌉₊ = n at h1 ⊢
      have h2 : (B ^ (aux_sym_519 + 1)) ^ (c₁ + c₂) ≤ 4 ^ n := by
        rw [eB, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (le_trans (le_of_eq (by push_cast; ring)) h1)).trans ?_
        rw [← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
  clear eB hnum h_step_10441 hN' hW hP
  have x1 : B ≤ B ^ (aux_sym_519 + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have aux_sym_9368 : C * B ^ aux_sym_519 * 1 ≤ B ^ (aux_sym_519 + 1) := by
    rw [mul_one, pow_succ']; exact mul_le_mul_of_nonneg_right aux_sym_6691 (by positivity)
  have aux_sym_9616 : B ^ aux_sym_519 ≤ B ^ (aux_sym_519 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have aux_sym_10448 : ∀ e ≤ c₁ + c₂, (1 / 4) ^ n * (B ^ (aux_sym_519 + 1)) ^ e ≤ 1 := fun e he =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) (by positivity)).trans aux_sym_6544
  obtain ⟨γ₀, p0⟩ := aux_exists_lem_126 aux_sym_1112 hγ
  obtain ⟨δ₀, p1⟩ := aux_exists_lem_126 aux_sym_1112 hδ
  have pp := p0.mul aux_sym_1247 aux_sym_1112 p1
  have aux_sym_4973 : ∀ t ∈ closedBall a.c (a.R / 18), a.β t ∈ aux_sym_7103 (g + r) := fun t ht =>
    h_step_6258.2.2 (closedBall_subset_ball (by linarith [h_step_6258.1]) ht)
  have aux_sym_6643 := h_step_6258.2.2 (mem_ball_self h_step_6258.1)
  have aux_sym_5952 : aux_sym_5701 (Fintype.card (aux_sym_6975 (g + r)) * (Fintype.card (aux_sym_6975 (g + r)) * (N' * Real.exp Y) * N'))
      (aux_sym_10930 (auxDef_2809 (γ * δ) (a.β a.c))) := by
    rw [((aux_sym_4350 _).2.2.2 δ _ aux_sym_6643).2.2.2 γ, ((aux_sym_725 _).2.2 γ).2 _ ((aux_sym_4350 _).2.2.2 δ _ aux_sym_6643).2.1, hc0]
    exact aux_lem_9406 (aux_lem_9406 (iff_of_matrix_lem_4.2 g1) hb) (iff_of_matrix_lem_4.2 g2)
  have z0 : ∀ t ∈ P, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_47 (γ * δ).1 (aux_decl_967 lam (a.β t₀)))) (aux_sym_47 (γ * δ).1 (aux_decl_967 lam (a.β t))) := fun t ht => by
    obtain ⟨-, a1, a2, -⟩ := aux_sym_3246 t ht
    obtain ⟨a3, aux_sym_6438⟩ := aux_eq_lem_6100 aux_sym_1247 aux_sym_1112 aux_sym_3185 hγ hδ (D.mem a1)
    obtain ⟨aux_sym_6135, aux_sym_1912⟩ := aux_eq_lem_6100 aux_sym_1247 aux_sym_1112 aux_sym_3185 hγ hδ (D.mem hT₀)
    rw [aux_sym_6438, aux_sym_1912]
    exact aux_lem_13836 aux_sym_1247 aux_sym_1112 aux_sym_4723 hγ ((aux_sym_2479 g r _ aux_sym_6135).2.2.2 γ hγ) (by rw [h_step_44743, ← a2]; exact (aux_sym_2479 g r _ a3).1)
  rw [← (aux_eq_lem_6100 aux_sym_1247 aux_sym_1112 aux_sym_3185 hγ hδ (D.mem hT₀)).2] at hG
  generalize γ * δ = κ at pp aux_sym_5952 z0 hG
  generalize γ₀ * δ₀ = aux_sym_6518 at pp
  have pc : ∀ ω, AuxStruct26 (auxDef_6215 κ ρ ω) (auxDef_6215 aux_sym_6518 π ω) := fun ω => (pp.mul aux_sym_1247 aux_sym_1112 (D.aux_sym_5410 ω)).mul aux_sym_1247 aux_sym_1112 (pp.aux_decl_130 aux_sym_1247 aux_sym_1112)
  have aux_sym_10896 : ∀ ω, aux_sym_47 (auxDef_6215 κ ρ ω).1 (aux_sym_47 κ.1 (aux_decl_967 lam (a.β t₀))) = aux_sym_47 κ.1 (aux_sym_47 (ρ ω).1 (aux_decl_967 lam (a.β t₀))) := fun ω => by
    rw [← (aux_eq_lem_6100 aux_sym_1247 aux_sym_1112 aux_sym_3185 (pc ω).1 pp.1 (D.mem hT₀)).2, ← (aux_eq_lem_6100 aux_sym_1247 aux_sym_1112 aux_sym_3185 pp.1 (D.aux_sym_5410 ω).1 (D.mem hT₀)).2,
      aux_sym_6091.aux_eq_lem_2954, inv_mul_cancel_right]
  have aux_sym_5852 : ∀ w ∈ aux_sym_7103 (g + r), Eqv (3 * 2 ^ k') (sym (auxDef_2809 κ (a.β a.c))) (sym w) → aux_sym_6115 (B ^ aux_sym_519) (aux_decl_967 lam w) := by
    intro w hw he
    have h1 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ one_le_two
    exact ⟨(hB lam w hw).1, (hB lam w hw).2.2 B aux_sym_8407 (D.sz.trans aux_sym_5404) (aux_lem_804
      ((((h_step_42058 _ ((aux_sym_4350 _).2.2.2 κ _ aux_sym_6643).2.1).2.2.2 _ hw).2 _ (by linarith) he).2.2.2.2.1 _ aux_sym_5952) aux_sym_7089)⟩
  have up : ∀ T : aux_sym_3628 (g + r), aux_sym_6115 (B ^ aux_sym_519) T → aux_sym_6115 (B ^ (aux_sym_519 + 1)) T := fun T h =>
    ⟨h.1, aux_lem_804 h.2.1 aux_sym_9616, aux_lem_804 h.2.2.1 aux_sym_9616, aux_lem_804 h.2.2.2.1 aux_sym_9616, aux_lem_804 h.2.2.2.2 aux_sym_9616⟩
  have h_step_1387 : ∀ i j, Differentiable ℂ fun w : complexDef_360 (g + r) => aux_decl_967 lam w i j := fun i j => by
    have : Differentiable ℂ fun w : complexDef_360 (g + r) => sym w i j := by
      simp only [sym, Matrix.of_apply]
      split_ifs <;> exact differentiable_apply _
    exact this.add_const _
  have aux_sym_7754 : ∀ ω, AuxNs457 A (c₁ + 1) ω → aux_sym_6115 (B ^ aux_sym_519) (aux_sym_47 (auxDef_6215 κ ρ ω).1 (aux_sym_47 κ.1 (aux_decl_967 lam (a.β t₀)))) ∧
      AuxNs6466 (aux_sym_10014 ⊥ (aux_sym_47 κ.1 (aux_decl_967 lam (a.β t₀)))) (B ^ (aux_sym_519 + 1)) ((1 / 4) ^ n)
        (aux_sym_47 (auxDef_6215 κ ρ ω).1 (aux_sym_47 κ.1 (aux_decl_967 lam (a.β t₀)))) := fun ω hω => by
    have s1 := (ch _ k a h_step_6258).2.2 Γ ρ A _ ω hch hω
    rw [← hk'] at s1
    obtain ⟨s2, aux_sym_7098⟩ := ((ch _ k' a h_step_6258).1 _ s1).2.2 _ _ ((aux_sym_725 _).2.2 κ).1 fun v aux_sym_6589 => ((aux_sym_4350 _).2.2.2 κ v aux_sym_6589).2.1
    have aux_sym_3055 := ((aux_sym_4350 _).2.2.2 (ρ ω) _ (aux_sym_4973 t₀ hball)).2.1
    rw [aux_sym_10896, ← (hB lam _ (aux_sym_4973 t₀ hball)).2.1 _ (D.aux_sym_5410 ω).1, ← (hB lam _ aux_sym_3055).2.1 κ pp.1]
    have aux_sym_9858 := aux_sym_5852 _ ((aux_sym_4350 _).2.2.2 κ _ aux_sym_3055).2.1 (prop _ k' 0 _ _ (fun _ => 0) 0 ∅ s2 (differentiable_const _) aux_sym_7098
      (fun _ _ _ => norm_zero.le) (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₀ hball).2
    exact ⟨aux_sym_9858, up _ aux_sym_9858, fun F M hF hM h0 => (prop _ k' n _ _ (fun w => F (aux_decl_967 lam w)) M P s2 (hF _ h_step_1387) aux_sym_7098
      (fun w hw he => hM _ (up _ (aux_sym_5852 w hw he))) (fun t ht => ⟨(aux_sym_3246 t ht).1, h0 _ (by
        rw [aux_sym_6091.eq_of_complex_lem_318, (hB lam _ (aux_sym_4973 t (aux_sym_3246 t ht).1)).2.1 κ pp.1]; exact z0 t ht)⟩) n1 t₀ hball).1⟩
  have wd : ∀ ω ∈ A, AuxNs457 A (c₁ + 1) ω := fun ω hω => ⟨[ω], by simp, by simpa using hω, by simp⟩
  have v1 := (aux_sym_7754 1 ⟨[], by simp, by simp, rfl⟩).1
  rw [map_one, aux_sym_324] at v1
  have s0 : aux_sym_2832.aux_sym_358 (aux_sym_47 κ.1 (aux_decl_967 lam (a.β t₀))) ∈ aux_sym_5808 g := v1.1.right
  have F := aux_sym_6091.aux_lem_7812 aux_sym_1247 D.pure fun _ => aux_sym_6518
  have hm : ∀ T ∈ 𝒯, (fun _ => aux_sym_2832.aux_sym_358 (aux_sym_47 κ.1 T)) ∈ aux_sym_6091.aux_sym_192 (fun _ => aux_sym_6518) '' ((fun T _ => aux_sym_2832.aux_sym_358 T) '' 𝒯) := fun T hT =>
    ⟨_, ⟨T, hT, rfl⟩, funext fun _ => (pp.aux_sym_358 aux_sym_1247 aux_sym_1112 aux_sym_9946 (D.mem hT)).symm⟩
  have ad := adm g r _ _ 𝔥 U L _ ((hG.2.2.1.map _).smul _) hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
  have pu := h₁ Γ (auxDef_6215 κ ρ) (auxDef_6215 aux_sym_6518 π) _ A _ _ N' 𝔥 _ _ F D.gen (aux_sym_8407.trans x1) (aux_sym_9087.trans x1) (fun ω hω => by
      obtain ⟨a1, -, a2, -⟩ := (aux_sym_7754 ω (wd ω hω)).1
      have a3 : aux_sym_2832.aux_sym_358 _ ∈ aux_sym_5808 g := a1.2
      rw [(pc ω).aux_sym_358 aux_sym_1247 aux_sym_1112 aux_sym_9946 v1.1] at a2 a3
      have aux_sym_6438 := (hE _ s0).1 (auxDef_6215 aux_sym_6518 π ω)
      exact ⟨iff_of_matrix_lem_4.1 (aux_lem_804 (((hE _ s0).2.2.2 _ a3).1 _ 1 _ zero_le_one v1.2.2.1 a2 fun x => by
          rw [one_pow, one_mul]; exact (aux_sym_6438 x).le) aux_sym_9368),
        iff_of_matrix_lem_4.1 (aux_lem_804 (((hE _ a3).2.2.2 _ s0).1 _ 1 (aux_sym_2041 ℝ (auxDef_6215 aux_sym_6518 π ω)⁻¹) zero_le_one a2 v1.2.2.1 fun x => by
          rw [one_pow, one_mul, ← aux_sym_6438, Matrix.mulVec_mulVec, aux_eq_lem_14832, Matrix.one_mulVec]) aux_sym_9368)⟩)
    hG.2.2.2.2.2.2.2.1 (fun T hT => ((ad T hT.1).1 hT).1) (z0 t₀ ht₀) (hm _ hT₀) (up _ v1)
    (fun ω => (pc ω).aux_sym_358 aux_sym_1247 aux_sym_1112 aux_sym_9946 v1.1) (fun ω ⟨L, a1, a2⟩ => (aux_sym_7754 ω ⟨L, a1.trans (Nat.le_succ _), a2⟩).2)
    (by positivity) (aux_sym_10448 _ (Nat.le_add_right _ _))
  intro ω hω
  have a1 := h₂ _ _ N' q v₀ s₀ 𝔥 U L _ _ _ (aux_sym_8407.trans x1) (aux_sym_9087.trans x1) hG (z0 t₀ ht₀) (pc ω).1 (aux_sym_7754 ω (wd ω hω)).2
    (by rw [aux_sym_10896]; exact pu _ (hm _ (D.aux_sym_472 ω _ hT₀))) (fun x hx => by
      rw [← (pc ω).2]
      refine fix g ((fun τ => τ false) '' _) _ x ⟨_, _, hm _ hT₀, rfl⟩ ?_ (F.four false ω) ?_ ?_
      · rintro _ ⟨τ, hτ, rfl⟩
        exact F.mem τ hτ false
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ⟨_, F.aux_sym_472 ω⁻¹ τ hτ, by rw [← map_inv]⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        exact aux_lem_21089 hx (pu τ hτ).2.2) (by positivity) (aux_sym_10448 _ (Nat.le_add_left _ _))
  have a2 := aux_lem_13836 aux_sym_1247 aux_sym_1112 aux_sym_4723 (pp.aux_decl_130 aux_sym_1247 aux_sym_1112).1 (aux_lem_2776 κ ((aux_sym_2479 g r _ (D.mem hT₀)).2.2.2 κ pp.1)) a1
  rwa [aux_sym_10896, ← (aux_eq_lem_6100 aux_sym_1247 aux_sym_1112 aux_sym_3185 (pp.aux_decl_130 aux_sym_1247 aux_sym_1112).1 pp.1 (D.mem (D.aux_sym_472 ω _ hT₀))).2, inv_mul_cancel, aux_sym_324] at a2

end aux_sym_2832.aux_sym_7288.aux_sym_7279
