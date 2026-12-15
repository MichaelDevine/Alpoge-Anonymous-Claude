import Proofs.CoreArithmetic.SchemesCurvesNs12CoreArithmeticStruct526

namespace Arithmetic2.SmoothCurve.SchemesCurvesNs12
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter AbelianHeightsStateNs SchemesCurvesNs914

namespace SchemesCurvesNs244
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem schemes_curves_eq_of_scheme_lem_404 (hV : SchemesCurvesNs258) (h : Value2 p f a) (h' : Value2 p f b) : a = b := by
  obtain ⟨ψ, hψ, -⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  obtain ⟨_, rfl⟩ := (hψ f b).1 h'
  rfl

theorem schemes_curves_iff_lem_148 (hV : SchemesCurvesNs258) (h : Value2 p f a) : a ≠ 0 ↔ IsUnitAt (sum_eq_lem_44 p) f := by
  obtain ⟨ψ, hψ, h2⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  exact h2 _

theorem schemes_curves_exists_lem_34 (h : f ∈ localRing (sum_eq_lem_44 p)) : ∃ a, Value2 p f a :=
  let ⟨u, hu⟩ := h
  ⟨_, u, hu, rfl⟩

theorem core_arithmetic_ne_zero_lem_250 (h : Value2 p f a) (h' : Value2 p g b) : Value2 p (f * g) (a * b) := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := h'
  exact ⟨u * v, map_mul _ _ _, map_mul _ _ _⟩

theorem core_arithmetic_eq_lem_20810 (h : Value2 p f a) (n : ℕ) : Value2 p (f ^ n) (a ^ n) := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨u ^ n, map_pow _ _ _, map_pow _ _ _⟩

end SchemesCurvesNs244
open SchemesCurvesNs244

theorem schemes_curves_eq_lem_3970 : IsCoreArithmeticEqPred1960 := by
  intro hK Φ P U a m hm h_le_hyp_9500 hu N
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hm
  obtain ⟨d, hd⟩ := hK.val_fld_4376 _ _ P.δ P.val_fld_5656 a
  refine ⟨d + 1, N, fun E _ _ φ τ κ H hH sumDef_264 _ => ?_⟩
  by_cases hU : sum_eq_lem_44 φ.q ∈ U
  swap
  · exact ⟨∅, by simp, by simp, fun β η η' _ hb _ => absurd hb.1 hU⟩
  obtain ⟨t, ρ, hres⟩ := (hK.val_fld_3222 Φ E φ P.toArtinGaloisNs1844).1 (h_le_hyp_9500 hU)
  obtain ⟨hgen, -⟩ := (hK.val_fld_3222 Φ E φ P.toArtinGaloisNs1844).2 t ρ hres
  have hV := hK.val_fld_1774
  have h_step_hyp_13926 := P.unit _ (h_le_hyp_9500 hU)
  obtain ⟨he, hc⟩ := div_ne_zero_iff.1 h_step_hyp_13926.1
  obtain ⟨ε, hε⟩ := schemes_curves_exists_lem_34 h_step_hyp_13926.2.1
  have hε0 := (schemes_curves_iff_lem_148 hV hε).2 h_step_hyp_13926
  have hδ := (schemes_curves_iff_lem_148 hV (hres.2.2 (P.δ a))).2 (hu _ hU)
  have hκ : κ ≠ 0 := fun h => sumDef_264.1 (by rw [h, zero_smul])
  have zmodDef_48 := core_arithmetic_ne_zero_lem_250 (hres.2.2 (P.δ a)) hε
  refine ⟨{(ρ a, ρ (P.δ a) * ε * κ, 1)}, by simp, fun z hz => ?_,
    fun β η η' hβ hb hη => ⟨_, Finset.mem_singleton_self _, Or.inr ?_⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨?_, mul_ne_zero (mul_ne_zero hδ hε0) hκ, (hd E _ t ρ hgen hδ).2.trans d.le_succ, one_ne_zero, by simpa⟩
    refine (sumDef_264.2 _ _ _ _ ?_ (hres.2.2 a) zmodDef_48).trans (smul_smul _ _ _)
    rw [WittSubspaceWeightsNs, mul_assoc, div_mul_cancel₀ _ hc]
    exact P.slope a
  · obtain ⟨u, hu1, hu2⟩ := hb.2 _ (Set.mem_insert _ _)
    obtain rfl := schemes_curves_eq_of_scheme_lem_404 hV (hres.2.2 a) hu2
    obtain ⟨w, hw1, core_arithmetic_exists_lem_718⟩ := hb.2 _ (Set.mem_insert_of_mem _ rfl)
    have h1 : w * (ρ (P.δ a) * ε) ^ (m + 1) = η' * ρ a ^ m := by
      refine schemes_curves_eq_of_scheme_lem_404 hV (core_arithmetic_ne_zero_lem_250 core_arithmetic_exists_lem_718 (core_arithmetic_eq_lem_20810 zmodDef_48 _)) ?_
      convert core_arithmetic_ne_zero_lem_250 hη (core_arithmetic_eq_lem_20810 hu2 m) using 1
      have := (hu _ hU).1
      rw [Nat.add_sub_cancel, mul_pow, mul_pow, div_pow]
      field_simp
    have h2 : η' * κ ^ (m + 1) * (ρ a / (ρ (P.δ a) * ε * κ)) ^ (m + 1) = w * ρ a := by
      rw [div_pow, mul_pow _ κ, ← mul_div_assoc,
        div_eq_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hδ hε0)) (pow_ne_zero _ hκ))]
      linear_combination (-κ ^ (m + 1) * ρ a) * h1
    dsimp only
    rw [h2]
    refine ⟨hβ.mono _ _ hu1, hβ.mul _ _ _ hw1 _ hu1, hβ.mono _ _ ?_⟩
    by_cases h0 : ρ a = 0
    · rwa [h0, div_zero, ← h0]
    · rwa [mul_div_cancel_right₀ _ h0]

end Arithmetic2.SmoothCurve.SchemesCurvesNs12
