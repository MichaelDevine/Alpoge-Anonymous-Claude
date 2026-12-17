import Proofs.NumberField.NumberFieldPlaceMvpoly82

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946
open scoped Classical

private theorem aux_lem_358 {V M aux_sym_6930 χ L f d aux_sym_8442 η A' W aux_sym_1633 aux_sym_998 ε ε₁ ε₂ a H hb : ℝ} (hM : 2 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (h_step_30459 : 0 ≤ aux_sym_8442) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (h_step_42474 : W ≤ a * (H + 1)) (h_step_35244 : aux_sym_1633 ≤ aux_sym_998)
    (e1 : aux_sym_8442 * ε₁ * a ≤ ε / 3) (e2 : a ≤ M * (ε / 3)) (aux_sym_7858 : ε₂ * (ε₁ + aux_sym_8442) * a ≤ ε / 3) (aux_sym_755 : ε₂ * aux_sym_8442 * d ≤ ε)
    (h : V ≤ M * ((aux_sym_6930 + χ * L) / f + aux_sym_8442 * η) + A' + (W + aux_sym_1633) + ε₂ * (η + aux_sym_8442 * (W + L + 1))) :
    V ≤ M * ((aux_sym_6930 + (χ + ε) * L) / f + ε * H) +
      (M * (aux_sym_8442 * ε₁ * (a + 1)) + A' + a + aux_sym_998 + ε₂ * (ε₁ + aux_sym_8442) * (a + 1)) := by
  have aux_sym_7333 : 0 ≤ M := by linarith
  have aux_sym_8407 : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have aux_sym_6691 : aux_sym_8442 * η ≤ ε / 3 * H + aux_sym_8442 * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left aux_sym_8407 h_step_30459
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have aux_sym_5404 : M * (aux_sym_8442 * η) ≤ M * (ε / 3 * H + aux_sym_8442 * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left aux_sym_6691 aux_sym_7333
  have aux_sym_9087 : W ≤ M * (ε / 3) * H + a := by
    have := mul_le_mul_of_nonneg_right e2 hH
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

theorem aux_lem_8081 : auxDef_6516 := by
  intro pl aux_sym_1403 ch core ar g d n ε hg hε
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, aux_sym_9696⟩ := ar g n hg
  obtain ⟨aux_sym_8442, h_step_30459, h_step_20283⟩ := core g d N₀ hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := aux_sym_8442 * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + aux_sym_8442) * |A₀| + aux_sym_8442 * d) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (|A₀| / (ε / 3))
  choose P hP using fun s => aux_sym_1403 d s ε₁ p1
  refine ⟨m₀ + 2, fun m hm => ?_⟩
  obtain ⟨A', hc⟩ := h_step_20283 m (by omega)
  refine ⟨m ^ 2 / 2 * (aux_sym_8442 * ε₁ * (|A₀| + 1)) + A' + |A₀| +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + aux_sym_8442) * (|A₀| + 1), ?_⟩
  intro F E K _ _ _ _ _ _ _ _ _ C X R N f γ γ' hFE hd hgen hX hR _ hli aux_sym_2720 hinf hfin h_step_51652
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [aux_sym_2720, ((ch K X).1 g m hgen hg (by omega)).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨Y, s, b, e, aux_sym_4595, h_step_27897⟩ := aux_sym_9696 F K C hgen
  obtain ⟨p, hp, r, u, h_step_26873, hmo⟩ := hP s F hd b ⟨aux_sym_4595.branch.inj, aux_sym_4595.ne, aux_sym_4595.aux_sym_940⟩
  have aux_sym_989 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E X Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := h_step_26873.1; omega)
    (by positivity) hX aux_sym_4595 hmo (h_step_27897 m (by omega) r p.1 p.2 u h_step_26873 ε₂ p2) hR aux_sym_2720 ⟨hinf, hfin, h_step_51652⟩
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have aux_sym_3668 : (m₀ + 2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m₀ := by positivity
  have h_step_35244 : A m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := aux_sym_4595.card; omega))
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hY : 0 ≤ (R.sum (fun l k => k * aux_sym_225 l) + (2 * g - 2) * aux_decl_142 F) / finrank ℚ F + aux_sym_8442 * (ε₁ * (ht b + 1)) :=
    add_nonneg (div_nonneg (add_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg _)) (mul_nonneg hχ (pl.plain F).2.2.2.1)) hF.le) (by positivity)
  replace key := key.trans (add_le_add_left (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right
    (show (m : ℝ) * (m - 1) / 2 ≤ m ^ 2 / 2 by nlinarith) hY) _) _) _)
  have x1 : 0 ≤ ε₂ * (aux_sym_8442 * d) := by positivity
  have aux_sym_9368 : 0 ≤ ε₂ * ((ε₁ + aux_sym_8442) * |A₀|) := by positivity
  have fin := aux_lem_358 (M := m ^ 2 / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 h_step_30459 hH hε p1 p2 rfl aux_sym_4595.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) h_step_35244 (by linarith)
    (by rw [div_le_iff₀ (by positivity)] at hm₀
        exact hm₀.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)))
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end aux_sym_5167.AuxNs6225.AuxNs9
