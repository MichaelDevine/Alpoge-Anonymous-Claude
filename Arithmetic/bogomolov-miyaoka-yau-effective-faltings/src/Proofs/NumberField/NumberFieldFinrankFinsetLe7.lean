import Proofs.General.AuxLemmas804

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946
open scoped Classical

private theorem aux_lem_358 {V M aux_sym_6930 χ L f d aux_sym_8442 η A' W V₀ aux_sym_1633 aux_sym_998 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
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

private theorem small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : ∃ e > 0, e * x ≤ y :=
  ⟨y / (x + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩

theorem aux_lem_26643 : auxDef_7596 := by
  intro pl aux_sym_1403 ch core ar g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, aux_sym_9696⟩ := ar g n hg
  refine ⟨N₀, A₀, fun d m ε hm hε => ?_⟩
  obtain ⟨aux_sym_8442, h_step_30459, h_step_20283⟩ := core g d N₀ hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := aux_sym_8442 * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + aux_sym_8442) * |A₀| + aux_sym_8442 * d + 1) (y := ε / 3) (by positivity) (by positivity)
  choose P hP using fun s => aux_sym_1403 d s ε₁ p1
  obtain ⟨A', hc⟩ := h_step_20283 m hm
  refine ⟨m * (m - 1) / 2 * (aux_sym_8442 * ε₁ * (|A₀| + 1)) + A' + ε₂ +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + aux_sym_8442) * (|A₀| + 1), ?_⟩
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, aux_sym_4595, hV, h_step_27897⟩ := aux_sym_9696 F K C hgen
  refine ⟨Y, s, b, V, ⟨aux_sym_4595.branch, ⟨aux_sym_4595.branch.inj, aux_sym_4595.ne, aux_sym_4595.aux_sym_940⟩, aux_sym_4595.rat.1, aux_sym_4595.card⟩, aux_sym_4595.height, hV, ?_⟩
  intro E _ _ _ X R N f γ γ' hFE hX hR hli aux_sym_2720 hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [aux_sym_2720, ((ch K X).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, h_step_26873, hmo⟩ := hP s F hd b ⟨aux_sym_4595.branch.inj, aux_sym_4595.ne, aux_sym_4595.aux_sym_940⟩
  have aux_sym_989 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E X Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := h_step_26873.1; omega)
    (by positivity) hX aux_sym_4595 hmo (h_step_27897 m hm r p.1 p.2 u h_step_26873 ε₂ p2) hR aux_sym_2720 hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have aux_sym_3668 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_35244 : A m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := aux_sym_4595.card; omega))
  have x1 : 0 ≤ ε₂ * (aux_sym_8442 * d) := by positivity
  have aux_sym_9368 : 0 ≤ ε₂ * ((ε₁ + aux_sym_8442) * |A₀|) := by positivity
  have fin := aux_lem_358 (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 h_step_30459 hH hε p1 p2 rfl aux_sym_4595.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) h_step_35244 (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end aux_sym_5167.AuxNs6225.AuxNs9
