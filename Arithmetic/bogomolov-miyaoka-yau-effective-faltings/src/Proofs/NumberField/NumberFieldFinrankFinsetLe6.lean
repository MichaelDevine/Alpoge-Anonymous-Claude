import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.Finset.FinsetSumMem

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.AuxNs9
open Module AuxNs6291 NumberField AuxNs5946
open scoped Classical

private theorem aux_le_lem_7953 {V M aux_sym_6930 χ L f d aux_sym_8442 η A' W V₀ aux_sym_1633 aux_sym_998 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (h_step_30459 : 0 ≤ aux_sym_8442) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (h_step_42474 : W ≤ a * (H + 1)) (h_step_35244 : aux_sym_1633 ≤ aux_sym_998)
    (e1 : aux_sym_8442 * ε₁ * a ≤ ε / 3) (e2 : ε₂ ≤ ε / 3) (aux_sym_7858 : ε₂ * (ε₁ + aux_sym_8442) * a ≤ ε / 3) (aux_sym_755 : ε₂ * aux_sym_8442 * d ≤ ε)
    (h : V ≤ M * ((aux_sym_6930 + χ * L) / f + aux_sym_8442 * η) + A' + (V₀ + ε₂ * (H + 1) + aux_sym_1633) + ε₂ * (η + aux_sym_8442 * (W + L + 1))) :
    V ≤ V₀ + M * ((aux_sym_6930 + (χ + ε) * L) / f + ε * H) +
      (M * (aux_sym_8442 * ε₁ * (a + 1)) + A' + ε₂ + aux_sym_998 + ε₂ * (ε₁ + aux_sym_8442) * (a + 1)) := by
  have aux_sym_7333 : 0 ≤ M := by linarith
  have aux_sym_8407 : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have aux_sym_6691 : aux_sym_8442 * η ≤ ε / 3 * H + aux_sym_8442 * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left aux_sym_8407 h_step_30459
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have aux_sym_5404 : M * (aux_sym_8442 * η) ≤ M * (ε / 3 * H + aux_sym_8442 * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left aux_sym_6691 aux_sym_7333
  have aux_sym_9087 : ε₂ * (H + 1) ≤ M * (ε / 3) * H + ε₂ := by
    have := mul_le_mul_of_nonneg_right e2 hH
    have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
    linarith
  have aux_sym_7089 : ε₂ * (η + aux_sym_8442 * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + aux_sym_8442) * (a + 1) := by
    have c1 : aux_sym_8442 * (W + 1) ≤ aux_sym_8442 * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) h_step_30459
    have c2 : ε₂ * (η + aux_sym_8442 * (W + 1)) ≤ ε₂ * ((ε₁ + aux_sym_8442) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have aux_sym_10146 := mul_le_mul_of_nonneg_right aux_sym_7858 hH
    have aux_sym_10046 : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have aux_sym_4226 : ε₂ * aux_sym_8442 * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * aux_sym_8442 ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans aux_sym_755
    have c2 : ε₂ * aux_sym_8442 * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have aux_sym_3940 : (aux_sym_6930 + (χ + ε) * L) / f = (aux_sym_6930 + χ * L) / f + ε * L / f := by ring
  rw [aux_sym_3940]
  nlinarith

private theorem small {α : Type} [AuxNs32 α] {x : α → ℝ} {y : α → AuxNs4607} (hx : AuxNs5212 x) (hy : AuxNs5212 y) :
    ∃ e : α → ℝ, AuxNs5212 (fun a => aux_decl_401 (e a)) ∧ ∀ a, 0 < (y a).val → 0 < e a ∧ e a * x a ≤ (y a).val / 3 :=
  ⟨fun a => (y a).val / (3 * (|x a| + 1)), hy.aux_lem_29364 (by fun_prop) fun a => by linarith [abs_nonneg (x a)],
    fun a h => ⟨by positivity, by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self (x a)]⟩⟩

theorem aux_sym_3951 : auxDef_7202 := by
  intro pl ch ⟨c₁, t₁, aux_sym_1403⟩ ⟨c₂, c₃, t₂, t₃, core⟩ ⟨cN, aux_sym_10311, A, aux_sym_10779, aux_sym_6470, t₄, ar⟩
  obtain ⟨f₁, u₁, v₁⟩ := small (α := ℕ × ℕ × ℕ × ℕ × ℕ × AuxNs4607) (y := fun p => p.2.2.2.2.2)
    (x := fun p => c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * |aux_sym_10311 (p.1, p.2.1)|) (by fun_prop) (by fun_prop)
  have w₁ : AuxNs5212 f₁ := u₁.aux_lem_15245
  obtain ⟨f₂, aux_sym_2424, v₂⟩ := small (α := ℕ × ℕ × ℕ × ℕ × ℕ × AuxNs4607) (y := fun p => p.2.2.2.2.2)
    (x := fun p => (f₁ p + c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1)) * |aux_sym_10311 (p.1, p.2.1)| +
      c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * p.2.2.2.1 + 1) (by fun_prop) (by fun_prop)
  have w₂ : AuxNs5212 f₂ := aux_sym_2424.aux_lem_15245
  have w₃ : AuxNs5212 fun p : ℕ × ℕ × ℕ × ℕ × ℕ × AuxNs4607 => A (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1,
      ∑ s ∈ Finset.range (cN (p.1, p.2.1) + 1), c₁ (p.2.2.2.1, s, aux_decl_401 (f₁ p)), aux_decl_401 (f₂ p)) :=
    t₄.comp (.aux_sym_352 (by fun_prop) (.aux_sym_352 (by fun_prop) (.aux_sym_352 (by fun_prop) (.aux_sym_352 (by fun_prop) (.aux_sym_352
      (FinsetSumNs8.aux_sym_121 (f := fun q : (ℕ × ℕ × ℕ × ℕ × ℕ × AuxNs4607) × ℕ => c₁ (q.1.2.2.2.1, q.2, aux_decl_401 (f₁ q.1)))
        (t₁.comp (.aux_sym_352 (by fun_prop) (.aux_sym_352 (by fun_prop) (u₁.comp (by fun_prop))))) (by fun_prop)) aux_sym_2424)))))
  refine ⟨cN, aux_sym_10311, fun p => p.2.2.2.2.1 * (p.2.2.2.2.1 - 1) / 2 *
      (c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * f₁ p * (|aux_sym_10311 (p.1, p.2.1)| + 1)) +
      c₃ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1, p.2.2.2.2.1) + f₂ p + A (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1,
      ∑ s ∈ Finset.range (cN (p.1, p.2.1) + 1), c₁ (p.2.2.2.1, s, aux_decl_401 (f₁ p)), aux_decl_401 (f₂ p)) +
      f₂ p * (f₁ p + c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1)) * (|aux_sym_10311 (p.1, p.2.1)| + 1), aux_sym_10779, aux_sym_6470,
    .aux_lem_30031 (.aux_lem_30031 (by fun_prop) w₃) (by fun_prop), fun g n hg => ?_⟩
  obtain ⟨n₀, n₁, N₀, A₀, aux_sym_2971, eA, h₀, h₁, hodd, aux_sym_9696⟩ := ar g n hg
  refine ⟨N₀, A₀, aux_sym_2971, eA, fun J d m ε hm hε => ⟨_, rfl, ?_⟩⟩
  obtain ⟨aux_sym_8442, aux_sym_2158, h_step_30459, h_step_20283⟩ := core g d N₀ J hg
  obtain ⟨A', aux_sym_1064, hc⟩ := h_step_20283 m hm
  obtain ⟨p1, e1⟩ := v₁ (g, n, J, d, m, aux_decl_401 ε) hε
  obtain ⟨p2, e2⟩ := v₂ (g, n, J, d, m, aux_decl_401 ε) hε
  dsimp only at e1 e2 ⊢
  rw [← aux_sym_2971, ← eA, ← aux_sym_2158] at e1 e2 ⊢
  rw [← aux_sym_1064]
  generalize f₁ (g, n, J, d, m, aux_decl_401 ε) = ε₁ at p1 e1 e2 ⊢
  generalize f₂ (g, n, J, d, m, aux_decl_401 ε) = ε₂ at p2 e2 ⊢
  obtain ⟨a, aux_sym_10896⟩ : ∃ a, a = ∑ s ∈ Finset.range (N₀ + 1), c₁ (d, s, aux_decl_401 ε₁) := ⟨_, rfl⟩
  rw [← aux_sym_10896]
  choose P aux_sym_5944 hP using fun s => aux_sym_1403 d s ε₁ p1
  clear aux_sym_2971 eA aux_sym_2158 aux_sym_1064 v₁ v₂ w₃ core ar
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, aux_sym_4595, hV, h_step_27897⟩ := aux_sym_9696 F K C hgen
  refine ⟨Y, s, b, V, ⟨aux_sym_4595.branch, ⟨aux_sym_4595.branch.inj, aux_sym_4595.ne, aux_sym_4595.aux_sym_940⟩, aux_sym_4595.rat.1, aux_sym_4595.card⟩, aux_sym_4595.height, hV, ?_⟩
  intro E _ _ _ R N f γ γ' hFE hR hli aux_sym_2720 hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [aux_sym_2720, ((ch K Y).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, h_step_26873, hmo⟩ := hP s F hd b ⟨aux_sym_4595.branch.inj, aux_sym_4595.ne, aux_sym_4595.aux_sym_940⟩
  have ha : ∀ j, aux_sym_5460 (p.2 j) ≤ a := fun j => (aux_sym_5944 s p hp j).trans (aux_sym_10896 ▸ Finset.single_le_sum
    (f := fun s => c₁ (d, s, aux_decl_401 ε₁)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by have := aux_sym_4595.card; omega)))
  have aux_sym_989 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := h_step_26873.1; omega)
    (by positivity) aux_sym_4595 hmo (h_step_27897 J m hm r p.1 a p.2 u ha h_step_26873 ε₂ p2) hR aux_sym_2720 hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have aux_sym_3668 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have x1 : 0 ≤ ε₂ * (aux_sym_8442 * d) := by positivity
  have aux_sym_9368 : 0 ≤ ε₂ * ((ε₁ + aux_sym_8442) * |A₀|) := by positivity
  have fin := aux_le_lem_7953 (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 h_step_30459 hH hε p1 p2 rfl aux_sym_4595.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) le_rfl (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end aux_sym_5167.aux_sym_7037
