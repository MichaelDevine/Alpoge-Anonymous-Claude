import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace WittSubspaceNs358

lemma core_arithmetic_le_lem_4066 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := fun x : F => w x) (by simp) (by simp) (by simp)
    (fun x y => w.add_le x y)

lemma matrix_linear_eq_lem_12128 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (N s : ℤ)
    (h : w ((N * s : ℤ) : F) = 1) : w (N : F) = 1 ∧ w (s : F) = 1 := by
  have h1 := core_arithmetic_le_lem_4066 w N
  have h2 := core_arithmetic_le_lem_4066 w s
  have h0 : 0 ≤ w (N : F) := apply_nonneg w _
  have h_deriv_hyp_28 : 0 ≤ w (s : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma sum_exists_lem_6 {g : ℕ} {G : ℤ[X]} {N : ℤ} (hG : AbsStruct18 g G N) (κ : Type) [Field κ] (ρ : ℤ →+* κ)
    (h : ρ N ≠ 0) : (G.map ρ).Separable := by
  obtain rfl : ρ = Int.castRingHom κ := RingHom.ext_int _ _
  exact (hG κ (by simpa using h)).2.1

lemma separable_prop_lem_14 (rev : SeparableNatDegStruct) {g : ℕ} {G : ℤ[X]} {N : ℤ} (hG : AbsStruct18 g G N) (κ : Type)
    [Field κ] (ρ : ℤ →+* κ) (h : ρ N ≠ 0) : ((reflect (2 * g + 2) G).map ρ).Separable := by
  obtain rfl : ρ = Int.castRingHom κ := RingHom.ext_int _ _
  rw [← reflect_map]
  exact (rev κ κ g _ (hG κ (by simpa using h))).1

lemma ideal_mem_lem_102 {G : ℤ[X]} {R : ℤ} (h : WittSubspaceNs516 R G) (S : ℤ) : WittSubspaceNs516 (R * S) G := by
  unfold WittSubspaceNs516
  rw [C_mul]
  exact Ideal.mul_mem_right _ _ h

lemma witt_subspace_prop_lem_870 {L : Type} [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L)
    (x y η a b u v : L) (ha : a ∈ O) (hb : b ∈ O) (hu : u ∈ O) (core_arithmetic_eq_lem_15176 : v ∈ O)
    (hu' : u ∈ Subfield.closure {x, y}) (hv' : v ∈ Subfield.closure {x, y})
    (h : η = a * D u + b * D v) : CoreArithmeticNs2582 O D x y η := by
  have key : ∀ w ∈ O, O.valuation (D w) ≤ O.valuation (D w / w) := by
    intro w hw
    by_cases h0 : w = 0
    · subst h0; simp
    · have e : D w = D w / w * w := by field_simp
      calc O.valuation (D w) = O.valuation (D w / w) * O.valuation w := by
            conv_lhs => rw [e]
            exact map_mul _ _ _
        _ ≤ O.valuation (D w / w) :=
            mul_le_of_le_one_right' ((O.valuation_le_one_iff w).mpr hw)
  have hA : O.valuation (a * D u) ≤ O.valuation (D u) := by
    rw [map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff a).mpr ha)
  have hB : O.valuation (b * D v) ≤ O.valuation (D v) := by
    rw [map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff b).mpr hb)
  have hη : O.valuation η ≤ max (O.valuation (D u)) (O.valuation (D v)) := by
    rw [h]
    exact (Valuation.map_add _ _ _).trans (max_le_max hA hB)
  rcases le_total (O.valuation (D u)) (O.valuation (D v)) with huv | huv
  · exact ⟨v, hv', hη.trans ((max_eq_right huv).le.trans (key v core_arithmetic_eq_lem_15176))⟩
  · exact ⟨u, hu', hη.trans ((max_eq_left huv).le.trans (key u hu))⟩

lemma sumDef_378 (res : NatDegStruct22) {g : ℕ} {G : ℤ[X]} {R : ℕ} (IsPolyCoeffNatDegLePred6 : G.natDegree ≤ 2 * g + 2)
    (hK : WittSubspaceNs516 (R : ℤ) G) (hK' : WittSubspaceNs516 (R : ℤ) (reflect (2 * g + 2) G)) (p : ℤ[X])
    (hp : p.natDegree + 1 ≤ g) (L : Type) [Field L] (D : Derivation ℤ L L)
    (O : ValuationSubring L) (x y : L) (hy : y ≠ 0) (hxy : y ^ 2 = aeval x G) :
    CoreArithmeticNs2582 O D x y ((R : L) * aeval x p / y * D x) := by
  obtain ⟨a, ha, b, hb, u, hu, v, core_arithmetic_eq_lem_15176, hu', hv', h⟩ := res ℤ L L D O g G p R x y
    (fun c => by simp) IsPolyCoeffNatDegLePred6 hp hK hK' hy hxy
  refine witt_subspace_prop_lem_870 D O x y _ a b u v ha hb hu core_arithmetic_eq_lem_15176 hu' hv' ?_
  simpa [smul_eq_mul] using h

end WittSubspaceNs358

theorem WittSubspaceNs358 : IsWittSubspaceEqPred1014 := by
  intro rev sum_mem_of_ideal_lem_10 res fin matrix_linear_eq_lem_3946 low e r G N α β B hN hG hF
  have h_ne_zero_hyp_118 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have IsPolyCoeffNatDegLePred6 : G.natDegree ≤ 2 * (e + 1) + 2 := by
    have := (hG ℚ h_ne_zero_hyp_118).2.2.1
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _)] at this
    omega
  obtain ⟨e1, h1⟩ := sum_mem_of_ideal_lem_10 ℤ G N (fun κ _ ρ h => WittSubspaceNs358.sum_exists_lem_6 hG κ ρ h)
  obtain ⟨e2, h2⟩ := sum_mem_of_ideal_lem_10 ℤ (reflect (2 * (e + 1) + 2) G) N
    (fun κ _ ρ h => WittSubspaceNs358.separable_prop_lem_14 rev hG κ ρ h)
  set E := 2 * (e1 + e2) with hE
  set R : ℕ := (N ^ E).natAbs with h_eq_hyp_7114
  have h_step_hyp_47912 : ((R : ℕ) : ℤ) = N ^ E :=
    Int.natAbs_of_nonneg (Even.pow_nonneg ⟨e1 + e2, by omega⟩ N)
  have h_step_hyp_14068 : R ≠ 0 := by rw [h_eq_hyp_7114]; exact Int.natAbs_ne_zero.mpr (pow_ne_zero _ hN)
  have hK : WittSubspaceNs516 (R : ℤ) G := by
    rw [h_step_hyp_47912, ← pow_mul_pow_sub N (show e1 ≤ E by omega)]
    exact WittSubspaceNs358.ideal_mem_lem_102 h1 _
  have hK' : WittSubspaceNs516 (R : ℤ) (reflect (2 * (e + 1) + 2) G) := by
    rw [h_step_hyp_47912, ← pow_mul_pow_sub N (show e2 ≤ E by omega)]
    exact WittSubspaceNs358.ideal_mem_lem_102 h2 _
  have val_fld_656 := hG ℂ (Int.cast_ne_zero.mpr hN)
  obtain ⟨c, ⟨hc1, norm_le_lem_26⟩, hc0⟩ := (((fin (e + 1) _ 1 val_fld_656 (by simp)).and
    (fin (e + 1) _ (X ^ e) val_fld_656 (by simp))).and (Filter.eventually_ge_atTop 1)).exists
  set n : ℤ := N * (small (e + 1) : ℤ) with h_step_hyp_57984
  have hn : n ≠ 0 := mul_ne_zero hN (by simp [small, Nat.factorial_ne_zero])
  refine ⟨r * Real.log R + r * Real.log c + |α| * (r * Real.log |(n : ℝ)|) + B, ?_⟩
  intro F _ _ a b hr hb hab
  classical
  let coreArithmeticDef_584 : InfinitePlace F → F[X] := fun v =>
    if 1 ≤ v a then C (c : F)⁻¹ * X ^ e else C (c : F)⁻¹
  have hcF : (c : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcR : ((c : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hp : ∀ v, (coreArithmeticDef_584 v).natDegree ≤ e ∧ (coreArithmeticDef_584 v).eval a ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v →
      4 * mass_2 ((coreArithmeticDef_584 v).map σ) (G.map (Int.castRingHom ℂ)) ≤ 1 := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : 1 ≤ v a
    · have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at core_arithmetic_eq_lem_15176; linarith
      simp only [coreArithmeticDef_584, core_arithmetic_eq_lem_15176, ↓reduceIte]
      refine ⟨natDegree_C_mul_X_pow_le _ _, by simp [hcF, ha0], fun σ _ => ?_⟩
      simpa [Polynomial.map_mul, map_inv₀] using norm_le_lem_26
    · simp only [coreArithmeticDef_584, core_arithmetic_eq_lem_15176, ↓reduceIte]
      refine ⟨by simp, by simp [hcF], fun σ _ => ?_⟩
      simpa [map_inv₀] using hc1
  obtain ⟨A, hA, h_step_hyp_58940, hle⟩ := low F e R G N a b coreArithmeticDef_584 hN h_step_hyp_14068 hG hb hab hp
    (fun L _ _ D O x y hy hxy =>
      ⟨by simpa using WittSubspaceNs358.sumDef_378 res IsPolyCoeffNatDegLePred6 hK hK' (X ^ e) (by simp) L D O x y hy hxy,
        fun _ => by
          simpa using WittSubspaceNs358.sumDef_378 res IsPolyCoeffNatDegLePred6 hK hK' 1 (by simp) L D O x y hy hxy⟩)
  obtain ⟨S, hS, hS0, hS1⟩ := matrix_linear_eq_lem_3946 F n hn
  have h_step_hyp_39100 : ∀ w ∉ S, GoodReduction (e + 1) A w.1 := by
    intro w hw
    have := WittSubspaceNs358.matrix_linear_eq_lem_12128 w N (small (e + 1)) (hS w hw)
    exact h_step_hyp_58940 w this.1 (by exact_mod_cast this.2)
  have h_eq_hyp_1326 := hle _ (hF F F hr A S hA h_step_hyp_39100 1 one_pos)
  have h_abs_hyp_36 : ∀ v : InfinitePlace F,
      Real.log (v ((coreArithmeticDef_584 v).eval a)) - e * log⁺ (v a) = -Real.log c := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : 1 ≤ v a
    · have hva : v a ≠ 0 := by positivity
      simp only [coreArithmeticDef_584, core_arithmetic_eq_lem_15176, ↓reduceIte, eval_mul, eval_C, eval_pow, eval_X, map_mul, map_inv₀, map_pow,
        InfinitePlace.map_natCast]
      rw [Real.log_mul hcR (pow_ne_zero _ hva), Real.log_inv, Real.log_pow,
        Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact core_arithmetic_eq_lem_15176)]
      ring
    · simp only [coreArithmeticDef_584, core_arithmetic_eq_lem_15176, ↓reduceIte, eval_C, map_inv₀, InfinitePlace.map_natCast, Real.log_inv]
      rw [(Real.posLog_eq_zero_iff _).mpr
        (by rw [abs_of_nonneg (apply_nonneg v a)]; linarith [not_le.mp core_arithmetic_eq_lem_15176])]
      ring
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((coreArithmeticDef_584 v).eval a)) -
      e * log⁺ (v a)) = -(finrank ℚ F * Real.log c) := by
    calc _ = ∑ v : InfinitePlace F, (v.mult : ℝ) * (-Real.log c) :=
          Finset.sum_congr rfl fun v _ => by rw [h_abs_hyp_36 v]
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]; ring
  rw [hsum, Module.finrank_self] at h_eq_hyp_1326
  have hd : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h_eq_hyp_6198 : 0 ≤ Real.log R := Real.log_natCast_nonneg _
  have hlc : 0 ≤ Real.log c := Real.log_natCast_nonneg _
  have hln : 0 ≤ Real.log |(n : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs hn)
  have h_step_hyp_2708 : α * primeSum (S : Set (FinitePlace F)) ≤ |α| * (r * Real.log |(n : ℝ)|) :=
    calc α * primeSum (S : Set (FinitePlace F))
        ≤ |α| * primeSum (S : Set (FinitePlace F)) :=
          mul_le_mul_of_nonneg_right (le_abs_self α) hS0
      _ ≤ |α| * (finrank ℚ F * Real.log |(n : ℝ)|) :=
          mul_le_mul_of_nonneg_left hS1 (abs_nonneg α)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hln) (abs_nonneg α)
  have h1 : (finrank ℚ F : ℝ) * Real.log R ≤ r * Real.log R := mul_le_mul_of_nonneg_right hd h_eq_hyp_6198
  have h2 : (finrank ℚ F : ℝ) * Real.log c ≤ r * Real.log c := mul_le_mul_of_nonneg_right hd hlc
  push_cast at h_eq_hyp_1326
  linarith

end Arithmetic2.MilnorWood.ArtinGaloisNs490
