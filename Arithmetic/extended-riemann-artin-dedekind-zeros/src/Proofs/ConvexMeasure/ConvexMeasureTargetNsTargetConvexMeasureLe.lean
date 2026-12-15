module
public import Proofs.ConvexMeasure.ConvexMeasureNs1506ZmodEqPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs756CardLe78
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureTargetNs

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756

section h_step_hyp_14990

theorem convex_measure_le_lem_3416 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_mono (fun o ho => h o ho)

theorem convex_measure_le_lem_3920 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun o => A o ∨ B o) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  have : {o | A o ∨ B o} = {o | A o} ∪ {o | B o} := by ext; simp
  rw [this]
  exact measureReal_union_le _ _

theorem sum_exists_lem_286 {ι : Type} (s : Finset ι) (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ i ∈ s, A i o) ≤ ∑ i ∈ s, card_abs_prod_le_lem (A i) := by
  unfold card_abs_prod_le_lem
  have : {o | ∃ i ∈ s, A i o} = ⋃ i ∈ s, {o | A i o} := by ext; simp
  rw [this]
  exact measureReal_biUnion_finset_le _ _

end h_step_hyp_14990

section CoreArithmeticNs2822

variable {Pl h_step_hyp_49496 σ : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

theorem zmod_eq_lem_518 {n : ℕ} [NeZero n] (s : ℤ) (h0 : 0 ≤ s) (h1 : s < n) (q : ℕ) :
    ((((s : ZMod n)).val : ℕ) : ZMod q) = ((s : ℤ) : ZMod q) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hk : k < n := by exact_mod_cast h1
  rw [Int.cast_natCast, ZMod.val_natCast_of_lt hk, Int.cast_natCast]

theorem zmod_eq_lem_372 {N : σ → ℕ} [∀ α, NeZero (N α)] (v : ℤ) (z : Box N) (π : Pl)
    (h : IsConvexMeasureLePred126 e v z π = false) (q : ℕ) :
    ((((e.wittSubspaceDef_454 v z (e.up π)).val : ℕ) : ZMod q)) =
      (((((z (e.up π)).val : ℤ) + v * (z (e.lo π)).val : ℤ)) : ZMod q) := by
  rw [CombinatoricsGraphPairNs.zmod_eq_lem_522]
  have hw : 0 ≤ ((z (e.up π)).val : ℤ) + v * ((z (e.lo π)).val : ℤ) ∧
      ((z (e.up π)).val : ℤ) + v * ((z (e.lo π)).val : ℤ) < (N (e.up π) : ℤ) := by
    simp only [IsConvexMeasureLePred126, decide_eq_false_iff_not, not_or, not_lt, not_le] at h
    exact h
  have hcast : z (e.up π) + (((v * ((z (e.lo π)).val : ℤ) : ℤ)) : ZMod (N (e.up π))) =
      (((((z (e.up π)).val : ℤ) + v * (z (e.lo π)).val : ℤ)) : ZMod (N (e.up π))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hcast, zmod_eq_lem_518 _ hw.1 hw.2]

theorem inj_eq_lem_320 : Function.Injective e.up := by
  intro a b h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact this.1

theorem convex_measure_ne_lem_64 (π π' : Pl) : e.up π ≠ e.lo π' := by
  intro h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact absurd this.2 (by decide)

theorem zmod_eq_lem_642 [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (m : ℕ) [NeZero m]
    (s : ZMod m) : CoreArithmeticNs118 (fun E : σ → ZMod m => fun π => E (e.up π) + s * E (e.lo π)) := by
  classical
  let f : (σ → ZMod m) →+ (Pl → ZMod m) :=
    { toFun := fun E π => E (e.up π) + s * E (e.lo π)
      map_zero' := by funext π; simp
      map_add' := by intro E E'; funext π; simp only [Pi.add_apply]; ring }
  have hsurj : Function.Surjective f := by
    intro t
    refine ⟨fun α => if h : ∃ π, e.up π = α then t h.choose else 0, ?_⟩
    funext π
    have hex : ∃ π', e.up π' = e.up π := ⟨π, rfl⟩
    have hch : hex.choose = π := inj_eq_lem_320 e hex.choose_spec
    have hlo : ¬ ∃ π', e.up π' = e.lo π := fun ⟨π', h⟩ => convex_measure_ne_lem_64 e π' π h
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [dif_pos hex, dif_neg hlo, mul_zero, add_zero, hch]
  exact convex_measure_prop_of_surj_lem_8 f hsurj

end CoreArithmeticNs2822


section CombinatoricsGraphNs150

variable {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

open Classical in
theorem card_zmod_ne_of_abs_lem {Q : σ → ℕ} [∀ α, NeZero (Q α)] (B : towerBound → Box Q) (hB : MatrixLinearNs1134 B) (v : ℤ) {h_fin_place_finite_hyp : ℝ}
    (h_lt_hyp_1398 : 0 < h_fin_place_finite_hyp) (val_fld_2332 : IsConvexMeasureLePred28 e Q (|v| * h_fin_place_finite_hyp) 1) {m : ℕ} [NeZero m] (E : σ → towerBound → ZMod m) {τ : ℝ}
    (hE : CombinatoricsGraphNs150 τ E (fun α => core_arithmetic_iff_lem_206 fun o => B o α)) :
    card_abs_prod_le_lem (fun o => (fun π => ((((IsZmodEqPred40 e v B o π)).val : ℕ) : ZMod m)) ≠
             fun π => E (e.up π) o + (v : ZMod m) * E (e.lo π) o) ≤ Fintype.card Pl * (1 / h_fin_place_finite_hyp + 2 * τ) := by
  have hsub : ∀ o, (fun π => ((((IsZmodEqPred40 e v B o π)).val : ℕ) : ZMod m)) ≠
      (fun π => E (e.up π) o + (v : ZMod m) * E (e.lo π) o) →
      ∃ π ∈ Finset.univ, (IsConvexMeasureLePred126 e v (B o) π = true ∨
        (E (e.up π) o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o => B o (e.lo π)) o)) := by
    intro o coeff_ne_zero_of_val_lem
    by_contra core_arithmetic_eq_lem_7230
    push_neg at core_arithmetic_eq_lem_7230
    apply coeff_ne_zero_of_val_lem
    funext π
    obtain ⟨hw, hu, hl⟩ := core_arithmetic_eq_lem_7230 π (Finset.mem_univ _)
    have hw' : IsConvexMeasureLePred126 e v (B o) π = false := by simpa using hw
    show ((((e.wittSubspaceDef_454 v (B o) (e.up π))).val : ℕ) : ZMod m) = _
    rw [zmod_eq_lem_372 e v (B o) π hw' m, hu, hl]
    simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206]
    push_cast
    ring
  have hπ : ∀ π : Pl, card_abs_prod_le_lem (fun o => IsConvexMeasureLePred126 e v (B o) π = true ∨
      (E (e.up π) o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o => B o (e.lo π)) o)) ≤
        1 / h_fin_place_finite_hyp + 2 * τ := by
    intro π
    have h1 := convex_measure_le_of_abs_lem_30 e v hB h_lt_hyp_1398 val_fld_2332 π
    have h2 := hE.2 (e.up π)
    have h3 := hE.2 (e.lo π)
    have h4 := convex_measure_le_lem_3920 (fun o => E (e.up π) o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o => B o (e.up π)) o)
      (fun o => E (e.lo π) o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o => B o (e.lo π)) o)
    have h5 := convex_measure_le_lem_3920 (fun o => IsConvexMeasureLePred126 e v (B o) π = true)
      (fun o => E (e.up π) o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o => B o (e.lo π)) o)
    linarith
  calc _ ≤ _ := convex_measure_le_lem_3416 hsub
    _ ≤ _ := sum_exists_lem_286 _ _
    _ ≤ ∑ h_step_hyp_26946 : Pl, (1 / h_fin_place_finite_hyp + 2 * τ) := Finset.sum_le_sum fun π _ => hπ π
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end CombinatoricsGraphNs150

section Target

theorem zmod_eq_of_prime_lem_56 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (h_step_hyp_8564 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime] (n : ℕ)
    (E₁ E₂ : towerBound → ZMod ((P : ℕ) ^ n)) (h₂ : MatrixLinearNs1134 E₂) (s : ZMod (P : ℕ))
    (hL : MatrixLinearNs1134 fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) :
    (w.core P).convexMeasureDef_4 (zmodDef_164 (w.sys P h_step_hyp_8564) n (IsPrimeZmodLtPred4 n fun _ => 1) 0 E₁ E₂ ((s : OnePoint (ZMod (P : ℕ))))) =
      IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o := by
  have val_fld_5684 : zmodDef_164 (w.sys P h_step_hyp_8564) n (IsPrimeZmodLtPred4 n fun _ => 1) 0 E₁ E₂ ((s : OnePoint (ZMod (P : ℕ)))) =
      primeZmodDef_20 (w.sys P h_step_hyp_8564) n (IsPrimeZmodLtPred4 n 1) (fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) ⊞₂
        primeZmodDef_20 (w.sys P h_step_hyp_8564) n 0 E₂ := rfl
  rw [val_fld_5684, artin_galois_eq_zero_lem_536 (w.sys P h_step_hyp_8564) h₂, convex_measure_eq_lem_2852, convex_measure_eq_lem_1766 (w.sys P h_step_hyp_8564) w.matrix_linear_mem_lem_64 le_rfl hL]
  have h_step_hyp_26672 : (zmodZmodDef (P : ℕ) n ∘ fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) =
      fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o := funext fun o => zmod_le_lem_66 _
  rw [h_step_hyp_26672, (w.core P).convex_measure_iff_lem_276 hL.1]

theorem zmod_eq_of_prime_lem_90 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (h_step_hyp_8564 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime] (n : ℕ)
    {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [DecidableEq Pl] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
    (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun o α => E α o) (s : ZMod (P : ℕ)) {Γ : Type} (R : towerBound → Γ)
    (hR : Loc R) :
    (w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (IsPrimeZmodLtPred4 n fun _ => 1) 0 (E (e.up π))
        (E (e.lo π)) ((s : OnePoint (ZMod (P : ℕ))))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' R) =
      IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) (fun o π => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) R := by
  classical
  have hΛ : MatrixLinearNs1134 (fun o π => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    hE.comp (zmod_eq_lem_642 e _ _)
  have h_step_hyp_25770 : ∀ π, MatrixLinearNs1134 (fun o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    fun π => convex_measure_prop_of_zmod_lem_218 (E := fun π o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) hΛ π
  rw [(w.core P).convex_measure_eq_lem_510, (w.core P).convex_measure_iff_lem_276 hR, AnalyticZeroFree.Core.convex_measure_eq_lem_4208]
  congr 1
  have h_eq_hyp_9734 : (fun π => (w.core P).convexMeasureDef_4 (zmodDef_164 (w.sys P h_step_hyp_8564) n (IsPrimeZmodLtPred4 n fun _ => 1) 0 (E (e.up π))
      (E (e.lo π)) ((s : OnePoint (ZMod (P : ℕ)))))) =
      fun π => IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) (fun o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    funext fun π => zmod_eq_of_prime_lem_56 w P h_step_hyp_8564 n _ _ (convex_measure_prop_of_zmod_lem_218 hE (e.lo π)) s (h_step_hyp_25770 π)
  rw [h_eq_hyp_9734]
  have h1 := AnalyticZeroFree.zmod_exists_lem_20 (w.A.res P) (convex_measure_eq_of_zmod_lem_4 hΛ) (fun π => (h_step_hyp_25770 π).1)
  simpa [AnalyticZeroFree.coreArithmeticDef_1216] using h1

end Target


section h_step_hyp_18866

variable {Pl h_step_hyp_49496 σ : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

theorem zmod_exists_lem_2 {q : σ → ℕ} [∀ α, NeZero (q α)] (t : ∀ π, ZMod (q (e.up π))) : ∃ b : Box q, ∀ π, b (e.up π) = t π := by
  classical
  refine ⟨fun α => if h : ∃ π, e.up π = α then ((t h.choose).val : ZMod (q α)) else 0, fun π => ?_⟩
  have hex : ∃ π', e.up π' = e.up π := ⟨π, rfl⟩
  have key : ∀ π' : Pl, π' = π → ((t π').val : ZMod (q (e.up π))) = t π := by
    rintro π' rfl
    exact ZMod.natCast_zmod_val _
  simp only
  rw [dif_pos hex]
  exact key _ (inj_eq_lem_320 e hex.choose_spec)

theorem zmod_eq_lem_124 {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] :
    CoreArithmeticNs118 (fun p : Box Q × Box N => ((fun π => p.1 (e.up π) : ∀ π, ZMod (Q (e.up π))),
      (fun π => p.2 (e.up π) : ∀ π, ZMod (N (e.up π))))) := by
  classical
  let f : Box Q × Box N →+ (∀ π, ZMod (Q (e.up π))) × (∀ π, ZMod (N (e.up π))) :=
    { toFun := fun p => (fun π => p.1 (e.up π), fun π => p.2 (e.up π))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    rintro ⟨t₁, t₂⟩
    obtain ⟨b₁, h₁⟩ := zmod_exists_lem_2 e t₁
    obtain ⟨b₂, h₂⟩ := zmod_exists_lem_2 e t₂
    refine ⟨(b₁, b₂), ?_⟩
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact Prod.ext (funext h₁) (funext h₂)
  exact convex_measure_prop_of_surj_lem_8 f hsurj

end h_step_hyp_18866

section Num

theorem artin_galois_le_lem_336 {T : ℝ} (hT : 100 ≤ T) {c c₁ : ℕ} (hc : 8 * c₁ + 64 ≤ c) {τ₀ : ℝ} (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ 3 * T * (T ^ c)⁻¹) : τ₀ ≤ 1 / 2 ∧ coreArithmeticDef_620 τ₀ (T ^ 2) ≤ 2 * (T ^ (c₁ + 4))⁻¹ := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : T ^ (4 * c₁ + 18) ≤ T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  have hsplit : T ^ (4 * c₁ + 18) = T * T * T ^ (4 * c₁ + 16) := by ring
  have hA : 0 < T ^ (4 * c₁ + 16) := by positivity
  have hb : 3 * T * (T ^ c)⁻¹ ≤ (T ^ (4 * c₁ + 16))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hA]
    have h3 : 3 * T * T ^ (4 * c₁ + 16) ≤ T * T * T ^ (4 * c₁ + 16) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hA.le
    linarith
  have hA1 : (1 : ℝ) ≤ T ^ (4 * c₁ + 16) := one_le_pow₀ val_fld_5822
  refine ⟨?_, ?_⟩
  · have : (T ^ (4 * c₁ + 16))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by nlinarith) (le_self_pow₀ val_fld_5822 (by omega)))
    linarith
  · have he : (0 : ℝ) < (T ^ (c₁ + 2))⁻¹ := by positivity
    have he1 : (T ^ (c₁ + 2))⁻¹ ≤ 1 / T ^ 2 := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))
    have val_fld_6406 : (100 : ℝ) ≤ T ^ 2 := by nlinarith
    have heq : ((T ^ (c₁ + 2))⁻¹ / T ^ 2) ^ 4 = (T ^ (4 * c₁ + 16))⁻¹ := by
      rw [div_pow, inv_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv, ← mul_inv, ← pow_add]
      congr 2
      ring
    have h := convex_measure_le_lem_2466 val_fld_6406 he he1 h0 (by     rw [heq]; linarith)
    have heq2 : 2 * (T ^ (c₁ + 2))⁻¹ / T ^ 2 = 2 * (T ^ (c₁ + 4))⁻¹ := by
      rw [mul_div_assoc, div_eq_mul_inv, ← mul_inv, ← pow_add]
    rw [heq2] at h
    exact h

end Num


section Final

theorem convex_measure_le_lem_72 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (x x' y : W.M.F) {b : ℝ}
    (h : dist x x' ≤ b) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ b := by
  have h1 := convex_measure_eq_lem_7224 x y x' y
  rw [dist_self, add_zero] at h1
  exact h1.trans h

theorem convex_measure_le_of_log_lem_2 {T Θ q n : ℝ} (hT : 100 ≤ T) {c : ℕ} (hc : 64 ≤ c) (hn : 1 ≤ n) (hq : n * T ^ c ≤ q)
    (hΘ : Real.log q ≤ Θ) : 4 ≤ Θ := by
  have val_fld_2864 : 0 < T := by linarith
  have h_mem_hyp_1064 : 0 < T ^ c := pow_pos val_fld_2864 c
  have hq' : T ^ c ≤ q := le_trans (le_mul_of_one_le_left h_mem_hyp_1064.le hn) hq
  have diff_on_diff_exists_lem_8 : Real.log (T ^ c) ≤ Real.log q := Real.log_le_log h_mem_hyp_1064 hq'
  rw [Real.log_pow] at diff_on_diff_exists_lem_8
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have h_log_eq_hyp_10 := Real.log_two_gt_d9
  have h_le_hyp_13614 : (64 : ℝ) ≤ c := by exact_mod_cast hc
  have h_norm_hyp_30 : (0.69 : ℝ) ≤ Real.log T := by linarith
  have : (64 : ℝ) * 0.69 ≤ (c : ℝ) * Real.log T := mul_le_mul h_le_hyp_13614 h_norm_hyp_30 (by norm_num) (by linarith)
  linarith

theorem polynomial_rings_le_lem_278 {s Θ x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (h : s = 0 ∨ 4 ≤ Θ) : s * (4 * x) ≤ s * Θ * x := by
  rcases h with h | h
  · simp [h]
  · have := mul_le_mul_of_nonneg_left h (mul_nonneg hs hx)
    nlinarith

theorem exp_le_lem_592 {T s x Θ f₁ f₂ : ℝ} {c₁ : ℕ} (hT : 100 ≤ T) (hs0 : 0 ≤ s) (hs : s ≤ T)
    (hA : s * (4 * x) ≤ s * Θ * x) (hf₁ : f₁ ≤ 2 * (T ^ (c₁ + 4))⁻¹) (hf₂ : f₂ ≤ 2 * (T ^ (c₁ + 4))⁻¹) :
    s * (4 * x + 4 / T ^ (c₁ + 2)) + (4 * f₁ + 2 * f₂) ≤ s * Θ * x + (T ^ c₁)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_sqrt_hyp_48 : s * (4 / T ^ (c₁ + 2)) ≤ T * (4 / T ^ (c₁ + 2)) :=
    mul_le_mul_of_nonneg_right hs (by positivity)
  have hu : 0 < (T ^ c₁)⁻¹ := by positivity
  have e2 : T * (4 / T ^ (c₁ + 2)) = 4 * ((T ^ c₁)⁻¹ * T⁻¹) := by
    rw [pow_add]; field_simp
  have matrix_linear_eq_lem_662 : (T ^ (c₁ + 4))⁻¹ = (T ^ c₁)⁻¹ * (T ^ 4)⁻¹ := by rw [pow_add, mul_inv]
  have hTi : T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have h_le_hyp_614 : (T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (le_trans hT (le_self_pow₀ val_fld_5822 (by norm_num)))
  have linear_recurrence_eq_lem_486 : (T ^ c₁)⁻¹ * T⁻¹ ≤ (T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left hTi hu.le
  have linear_recurrence_eq_lem_500 : (T ^ c₁)⁻¹ * (T ^ 4)⁻¹ ≤ (T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left h_le_hyp_614 hu.le
  have matrix_linear_eq_lem_5150 : s * (4 * x + 4 / T ^ (c₁ + 2)) = s * (4 * x) + s * (4 / T ^ (c₁ + 2)) := mul_add _ _ _
  rw [matrix_linear_eq_lem_662] at hf₁ hf₂
  linarith

end Final

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureTargetNs
