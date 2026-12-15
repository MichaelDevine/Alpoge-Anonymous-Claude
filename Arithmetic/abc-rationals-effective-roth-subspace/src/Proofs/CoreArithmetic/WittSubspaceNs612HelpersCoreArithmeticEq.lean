import Proofs.WittSubspace.WittSubspaceNs612WittSubspaceNs338

section

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612


section Helpers

variable {γ Φ B : Type} {s : ℕ} {F : Type} [Field F]

private theorem core_arithmetic_eq_lem_22862 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (w : AbsoluteValue F ℝ) {v : Φ → F}
    (core_arithmetic_eq_lem_15176 : ∀ g, v g * v (𝓜.inv g) = 1) (g : Φ) : w (v (𝓜.inv g)) = (w (v g))⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← map_mul, core_arithmetic_eq_lem_15176 g, map_one])

private theorem core_arithmetic_lt_lem_874 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (w : AbsoluteValue F ℝ) {v : Φ → F}
    (core_arithmetic_eq_lem_15176 : ∀ g, v g * v (𝓜.inv g) = 1) (g : Φ) : 0 < w (v g) :=
  w.pos_iff.2 (left_ne_zero_of_mul_eq_one (core_arithmetic_eq_lem_15176 g))

private theorem core_arithmetic_le_lem_1738 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (w : AbsoluteValue F ℝ) {v : Φ →
    F} {f : Φ}
    (core_arithmetic_eq_lem_15176 : ∀ g, v g * v (𝓜.inv g) = 1) (hf : ∀ g, w (v g) ≤ w (v f)) : 1 ≤ w (v f) := by
  have h := hf (𝓜.inv f)
  rw [core_arithmetic_eq_lem_22862 𝓜 w core_arithmetic_eq_lem_15176] at h
  by_contra! hlt
  exact h.not_gt (hlt.trans (one_lt_inv₀ (core_arithmetic_lt_lem_874 𝓜 w core_arithmetic_eq_lem_15176 f) |>.2 hlt))

namespace WittSubspaceNs338

private theorem log_eq_lem_74 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (κ : WittSubspaceNs338 Φ B s) (l D : ℕ)
    (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (core_arithmetic_eq_lem_15176 : ∀ g, v g * v (𝓜.inv g) = 1) :
    Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u)) = l * Real.log (w (v (𝓜.absDef_232 κ.frame))) +
      D * Real.log (w (v κ.top)) + κ.N * -Real.log (w (u κ.side : F)) := by
  have ha := core_arithmetic_lt_lem_874 𝓜 w core_arithmetic_eq_lem_15176 (𝓜.absDef_232 κ.frame)
  have hb := core_arithmetic_lt_lem_874 𝓜 w core_arithmetic_eq_lem_15176 κ.top
  have hc : 0 < w (u κ.side : F) := w.pos_iff.2 (Units.ne_zero _)
  simp only [wittSubspaceDef_534, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_mul,
    map_pow, map_inv₀]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv]

private theorem core_arithmetic_le_lem_5794 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (κ : WittSubspaceNs338 Φ B s)
    (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (core_arithmetic_eq_lem_15176 : ∀ g, v g * v (𝓜.inv g) = 1)
    (hf : ∀ g, w (v g) ≤ w (v κ.top)) (hu : w (u κ.side : F) ≤ 1)
    (h₁ : ∀ i, w (v (𝓜.fr κ.frame i)) * w (u κ.side : F) ^ (-κ.e i) ≤ 1)
    (h₂ : ∀ i, w (u κ.side : F) ^ (κ.e i + κ.ε) ≤ w (v (𝓜.fr κ.frame i))) :
    ∀ i, w (κ.tower 𝓜 v u i) ≤ 1 := by
  have hpos := core_arithmetic_lt_lem_874 𝓜 w core_arithmetic_eq_lem_15176
  rintro ((_ | g) | (_ | i) | i) <;>
    simp only [tower, Sum.elim_inl, Sum.elim_inr, Option.elim, one_mul, map_mul,
      Units.val_zpow_eq_zpow_val, map_zpow₀, core_arithmetic_eq_lem_22862 𝓜 w core_arithmetic_eq_lem_15176]
  · exact inv_le_one_of_one_le₀ (core_arithmetic_le_lem_1738 𝓜 w core_arithmetic_eq_lem_15176 hf)
  · rw [← div_eq_mul_inv, div_le_one (hpos _)]
    exact hf g
  · exact hu
  · exact h₁ i
  · rw [inv_mul_eq_div, div_le_one (hpos _)]
    exact h₂ i

end WittSubspaceNs338

end Helpers

theorem WittSubspaceNs338.log_exists_lem_8 (γ Φ B : Type) (s : ℕ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B)
    (l D c W A : ℕ)
    (F : Type) [Field F] (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (β : B) (f : Φ)
    (j : Bool)
    (core_arithmetic_eq_lem_15176 : ∀ g, v g * v (𝓜.inv g) = 1) (hf : ∀ g, w (v g) ≤ w (v f)) (hu : w (u j : F) ≤ 1) :
    (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) →
      ∃ κ : WittSubspaceNs338 Φ B s, κ.MatrixLinearNs106 l c W A ∧ (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧
        Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u)) ≤
          l * Real.log (w (v (𝓜.absDef_232 β))) + D * Real.log (w (v f)) + W * -Real.log (w (u j : F))) ∧
    ((∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : WittSubspaceNs338 Φ B s, κ.MatrixLinearNs106 l c W A ∧
      (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧
      Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u)) = l * Real.log (w (v (𝓜.absDef_232 β))) + D * Real.log (w (v f))) ∧
    (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) →
      (∀ i, ∃ e : ℤ, w (v (𝓜.fr β i)) = w (u j : F) ^ e) →
      ∃ κ : WittSubspaceNs338 Φ B s, κ.MatrixLinearNs106 l c W A ∧
      (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u)) ≤
        l * (Real.log (w (v (𝓜.absDef_232 β))) + -Real.log (w (u j : F))) +
          (D + c + s) * Real.log (w (v f))) := by
  have hpos := core_arithmetic_lt_lem_874 𝓜 w core_arithmetic_eq_lem_15176
  have h_le_hyp_4022 : 0 ≤ Real.log (w (v f)) := Real.log_nonneg (core_arithmetic_le_lem_1738 𝓜 w core_arithmetic_eq_lem_15176 hf)
  have habs : ∀ g, |Real.log (w (v g))| ≤ Real.log (w (v f)) := fun g => by
    refine abs_le.2 ⟨?_, Real.log_le_log (hpos g) (hf g)⟩
    have h := Real.log_le_log (hpos _) (hf (𝓜.inv g))
    rw [core_arithmetic_eq_lem_22862 𝓜 w core_arithmetic_eq_lem_15176, Real.log_inv] at h
    linarith
  have hρ : 0 < w (u j : F) := w.pos_iff.2 (Units.ne_zero _)
  have coreArithmeticDef_1424 : (∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : WittSubspaceNs338 Φ B s, κ.MatrixLinearNs106 l c W A ∧
      (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧
      Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u)) = l * Real.log (w (v (𝓜.absDef_232 β))) + D * Real.log (w (v f)) := by
    intro hξ
    refine ⟨⟨β, f, j, 0, 0, 0⟩, ⟨fun i => by simp, Or.inl ⟨rfl, rfl, rfl⟩⟩,
      WittSubspaceNs338.core_arithmetic_le_lem_5794 𝓜 _ w v u core_arithmetic_eq_lem_15176 hf hu (fun i => by simp [hξ])
        (fun i => by simp [hξ]), ?_⟩
    rw [WittSubspaceNs338.log_eq_lem_74 𝓜 _ l D w v u core_arithmetic_eq_lem_15176]
    simp
  refine ⟨fun h_le_hyp_10326 hA => ?_, coreArithmeticDef_1424, fun h_le_hyp_10326 hA he => ?_⟩
  · have h_le_hyp_11608 : 0 < -Real.log (w (u j : F)) := neg_pos.2 (Real.log_neg hρ h_le_hyp_10326)
    set lam := -Real.log (w (u j : F))
    let e : Fin s → ℤ := fun i => ⌊-Real.log (w (v (𝓜.fr β i))) / lam⌋
    refine ⟨⟨β, f, j, e, 1, W⟩, ⟨fun i => ?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩,
      WittSubspaceNs338.core_arithmetic_le_lem_5794 𝓜 _ w v u core_arithmetic_eq_lem_15176 hf hu (fun i => ?_) (fun i => ?_), ?_⟩
    · have hx := abs_le.1 (habs (𝓜.fr β i))
      have hlo : -(A : ℤ) ≤ e i := by
        refine Int.le_floor.2 ?_
        rw [le_div_iff₀ h_le_hyp_11608]
        push_cast
        linarith
      have hhi : (e i : ℝ) ≤ A := by
        refine (Int.floor_le _).trans ?_
        rw [div_le_iff₀ h_le_hyp_11608]
        linarith
      change (e i).natAbs ≤ A
      have : e i ≤ A := by exact_mod_cast hhi
      omega
    · change w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) ≤ 1
      have h1 := (le_div_iff₀ h_le_hyp_11608).1 (Int.floor_le (-Real.log (w (v (𝓜.fr β i))) / lam))
      have hp : 0 < w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) := mul_pos (hpos _) (zpow_pos hρ _)
      rw [← Real.log_nonpos_iff hp.le, Real.log_mul (hpos _).ne' (zpow_pos hρ _).ne',
        Real.log_zpow]
      push_cast
      linarith
    · change w (u j : F) ^ (e i + 1) ≤ w (v (𝓜.fr β i))
      have h1 := (div_lt_iff₀ h_le_hyp_11608).1
        (Int.lt_floor_add_one (-Real.log (w (v (𝓜.fr β i))) / lam))
      rw [← Real.log_le_log_iff (zpow_pos hρ _) (hpos _), Real.log_zpow]
      push_cast
      linarith
    · exact (WittSubspaceNs338.log_eq_lem_74 𝓜 _ l D w v u core_arithmetic_eq_lem_15176).le
  · have h_le_hyp_11608 : 0 < -Real.log (w (u j : F)) := neg_pos.2 (Real.log_neg hρ h_le_hyp_10326)
    choose e he using he
    by_cases h0 : e = 0
    · obtain ⟨κ, hadm, h_step_hyp_6498, h_eq_hyp_1620⟩ := coreArithmeticDef_1424 fun i => by simp [he, h0]
      refine ⟨κ, hadm, h_step_hyp_6498, h_eq_hyp_1620.trans_le ?_⟩
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) h_le_hyp_11608.le
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (c + s)) h_le_hyp_4022
      push_cast at this ⊢
      linarith
    have coreArithmeticDef_1336 : ∀ i, ((e i).natAbs : ℝ) * -Real.log (w (u j : F)) ≤ Real.log (w (v f)) := fun i => by
      have h := habs (𝓜.fr β i)
      rw [he, Real.log_zpow, abs_mul, abs_of_neg (Real.log_neg hρ h_le_hyp_10326)] at h
      rw [Nat.cast_natAbs]
      simpa using h
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 h0
    have h_log_hyp_310 : -Real.log (w (u j : F)) ≤ Real.log (w (v f)) := by
      have h1 : (1 : ℝ) ≤ (e i₀).natAbs := by exact_mod_cast Int.natAbs_pos.2 hi₀
      exact (le_mul_of_one_le_left h_le_hyp_11608.le h1).trans (coreArithmeticDef_1336 i₀)
    refine ⟨⟨β, f, j, e, 0, min (l + c + ∑ i, (e i).natAbs) W⟩,
      ⟨fun i => ?_, Or.inr (Or.inl ⟨h0, rfl, rfl⟩)⟩,
      WittSubspaceNs338.core_arithmetic_le_lem_5794 𝓜 _ w v u core_arithmetic_eq_lem_15176 hf hu (fun i => ?_) (fun i => ?_), ?_⟩
    · exact_mod_cast le_of_mul_le_mul_right ((coreArithmeticDef_1336 i).trans hA) h_le_hyp_11608
    · change w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) ≤ 1
      rw [he, ← zpow_add₀ hρ.ne', add_neg_cancel, zpow_zero]
    · change w (u j : F) ^ (e i + 0) ≤ w (v (𝓜.fr β i))
      rw [he, add_zero]
    · rw [WittSubspaceNs338.log_eq_lem_74 𝓜 _ l D w v u core_arithmetic_eq_lem_15176]
      change l * Real.log (w (v (𝓜.absDef_232 β))) + D * Real.log (w (v f)) +
          ((min (l + c + ∑ i, (e i).natAbs) W : ℕ) : ℝ) * -Real.log (w (u j : F)) ≤ _
      have hN : ((min (l + c + ∑ i, (e i).natAbs) W : ℕ) : ℝ) ≤
          l + c + ∑ i, ((e i).natAbs : ℝ) := by
        exact_mod_cast min_le_left _ _
      have hsum : (∑ i, ((e i).natAbs : ℝ)) * -Real.log (w (u j : F)) ≤
          s * Real.log (w (v f)) := by
        rw [Finset.sum_mul]
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => coreArithmeticDef_1336 i
      have h1 := mul_le_mul_of_nonneg_right hN h_le_hyp_11608.le
      have h2 := mul_le_mul_of_nonneg_left h_log_hyp_310 (Nat.cast_nonneg (α := ℝ) c)
      push_cast at h1 ⊢
      linarith

end ExplicitBounds.WittSubspaceNs612
