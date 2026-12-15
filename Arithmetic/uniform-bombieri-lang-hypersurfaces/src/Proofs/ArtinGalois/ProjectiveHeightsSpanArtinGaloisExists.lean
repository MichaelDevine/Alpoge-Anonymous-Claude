import Proofs.ArtinGalois.ProjectiveHeightsDualMatrixLinear1460
import Proofs.PolynomialRings.ArtinGaloisNs2610ValuationEqCoeff4

noncomputable section

namespace Arithmetic2.ProjectiveHeights

section Span

variable {K : Type} [Field K] (O : ValuationSubring K) {α : Type} (φ : α → K)

theorem artin_galois_exists_lem_224 {x y : K} (h : x / y ∉ O) : y / x ∈ O := by
  simpa [inv_div] using (O.mem_or_inv_mem (x / y)).resolve_left h

theorem artin_galois_exists_lem_372 {m : ℕ} (hm : 0 < m) {a₁ a₂ : K} (h₁ : a₁ ∈ O) (h₂ : a₂ ∈ O) (u₁ tensorLiouvilleDef_56 : α) :
    ∃ a ∈ O, ∃ u, a₁ * φ u₁ ^ m + a₂ * φ tensorLiouvilleDef_56 ^ m = a * φ u ^ m := by
  by_cases h0 : φ u₁ = 0
  · exact ⟨a₂, h₂, tensorLiouvilleDef_56, by simp [h0, zero_pow hm.ne']⟩
  by_cases h : φ tensorLiouvilleDef_56 / φ u₁ ∈ O
  · refine ⟨a₁ + a₂ * (φ tensorLiouvilleDef_56 / φ u₁) ^ m, add_mem h₁ (mul_mem h₂ (pow_mem h m)), u₁, ?_⟩
    rw [div_pow]
    field_simp
  · have h' := artin_galois_exists_lem_224 O h
    have h_deriv_hyp_28 : φ tensorLiouvilleDef_56 ≠ 0 := fun h2 => h (by simp [h2])
    refine ⟨a₁ * (φ u₁ / φ tensorLiouvilleDef_56) ^ m + a₂, add_mem (mul_mem h₁ (pow_mem h' m)) h₂, tensorLiouvilleDef_56, ?_⟩
    rw [div_pow]
    field_simp

theorem prod_exists_lem_46 [Inhabited α] {m : ℕ} (w : Fin m → α) :
    ∃ a ∈ O, ∃ u, ∏ e, φ (w e) = a * φ u ^ m := by
  induction m with
  | zero => exact ⟨1, O.one_mem, default, by simp⟩
  | succ m ih =>
    obtain ⟨a, ha, u, hu⟩ := ih (fun e => w e.succ)
    rw [Fin.prod_univ_succ, hu]
    by_cases h0 : φ (w 0) = 0
    · exact ⟨0, O.zero_mem, u, by simp [h0]⟩
    by_cases h : φ u / φ (w 0) ∈ O
    · refine ⟨a * (φ u / φ (w 0)) ^ m, mul_mem ha (pow_mem h m), w 0, ?_⟩
      rw [div_pow]
      field_simp
      ring
    · have h' := artin_galois_exists_lem_224 O h
      have hu0 : φ u ≠ 0 := fun hu0 => h (by simp [hu0])
      refine ⟨a * (φ (w 0) / φ u), mul_mem ha h', u, ?_⟩
      field_simp
      ring

theorem mvpoly_poly_eq_lem_396 [Inhabited α] {m : ℕ} (hm : 0 < m) {c : K} (ψ : α → K) (hψ : ∀ u, ψ u = c * φ u)
    {x : K}
    (hx : x ∈ Submodule.span O {w | ∃ z : Fin m → α, w = ∏ e, ψ (z e)}) :
    ∃ a ∈ O, ∃ u, x = c ^ m * (a * φ u ^ m) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨a, ha, u, hu⟩ := prod_exists_lem_46 O φ z
    exact ⟨a, ha, u, by simp_rw [hψ]; rw [Finset.prod_mul_distrib, hu]; simp⟩
  | zero => exact ⟨0, O.zero_mem, default, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a₁, h₁, u₁, rfl⟩ := hx
    obtain ⟨a₂, h₂, tensorLiouvilleDef_56, rfl⟩ := hy
    obtain ⟨a, ha, u, hu⟩ := artin_galois_exists_lem_372 O φ hm h₁ h₂ u₁ tensorLiouvilleDef_56
    exact ⟨a, ha, u, by rw [← mul_add, hu]⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, u, rfl⟩ := hx
    refine ⟨r * a, mul_mem r.2 ha, u, ?_⟩
    rw [Algebra.smul_def]
    simp only [ValuationSubring.algebraMap_apply]
    ring

end Span

section Discrete

variable {K : Type} [Field K]

theorem artin_galois_prop_lem_2764 {k : Type} [Field k] [Algebra k K] {e : ℕ}
    {O : ValuationSubring K} {z : Fin e → K} {i₀ : Fin e} (h : ArtinGaloisNs2610.ConvexMeasureNs240 k O z i₀) :
    IsDiscreteValuationRing O := by
  obtain ⟨hz, coeff_ne_zero_of_val_lem, hlt, hgen, -⟩ := h
  have abs_sum_le_lem_246 : O.valuation (z i₀) ≠ 0 := (Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem
  have key : ∀ x : K, x ∈ O → x ≠ 0 → ∃ j : ℕ, O.valuation x = O.valuation (z i₀) ^ j := by
    intro x hx hx0
    obtain ⟨t, ht⟩ := hgen x hx0
    obtain ⟨j, rfl | rfl⟩ := t.eq_nat_or_neg
    · exact ⟨j, by simpa using ht⟩
    · refine ⟨0, ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using ht
      have h1 : O.valuation x * O.valuation (z i₀) ^ j = 1 := by
        rw [ht, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ abs_sum_le_lem_246)]
      have h2 : O.valuation x * O.valuation (z i₀) ^ j < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff x).2 hx))
          ((pow_lt_one_iff hj.ne').2 hlt)
      exact absurd h1 h2.ne
  have hunit : ∀ x : O, IsUnit x ↔ O.valuation (x : K) = 1 := fun x => O.valuation_eq_one_iff x
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨⟨z i₀, hz i₀⟩, ⟨fun hu => hlt.ne ((hunit _).1 hu), fun a b hab => ?_⟩, fun {x} hx => ?_⟩
  · have ha : (a : K) ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by simpa [h0] using congrArg Subtype.val hab)
    have hb : (b : K) ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by simpa [h0] using congrArg Subtype.val hab)
    obtain ⟨i, hi⟩ := key a a.2 ha
    obtain ⟨j, hj⟩ := key b b.2 hb
    have hab' : O.valuation (z i₀) = O.valuation (z i₀) ^ (i + j) := by
      have := congrArg (fun y : O => O.valuation (y : K)) hab
      simpa [hi, hj, pow_add] using this
    rw [hunit, hunit, hi, hj]
    by_contra hc
    push Not at hc
    have matrix_linear_eq_zero_lem_1390 : i ≠ 0 := fun h0 => hc.1 (by simp [h0])
    have hj0 : j ≠ 0 := fun h0 => hc.2 (by simp [h0])
    have h3 : O.valuation (z i₀) ^ (i + j - 1) = 1 := by
      have h4 : O.valuation (z i₀) * O.valuation (z i₀) ^ (i + j - 1) = O.valuation (z i₀) * 1 := by
        rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
        exact hab'.symm
      exact mul_left_cancel₀ abs_sum_le_lem_246 h4
    exact ((pow_lt_one_iff (by omega)).2 hlt).ne h3
  · have hx0 : (x : K) ≠ 0 := fun h0 => hx (Subtype.ext h0)
    obtain ⟨j, hj⟩ := key x x.2 hx0
    have h_step_hyp_364 : z i₀ ^ j ≠ 0 := pow_ne_zero _ coeff_ne_zero_of_val_lem
    have core_arithmetic_eq_lem_15176 : O.valuation ((x : K) / z i₀ ^ j) = 1 := by
      rw [map_div₀, hj, map_pow, div_self (pow_ne_zero _ abs_sum_le_lem_246)]
    have hmem : (x : K) / z i₀ ^ j ∈ O := (O.valuation_le_one_iff _).1 core_arithmetic_eq_lem_15176.le
    have hu : IsUnit (⟨_, hmem⟩ : O) := (hunit _).2 core_arithmetic_eq_lem_15176
    refine ⟨j, hu.unit, Subtype.ext ?_⟩
    simp only [IsUnit.unit_spec]
    push_cast
    field_simp

variable {M : ℕ} (X : HeightTransfer.ConvexMeasureIncNs M)

theorem artin_galois_lt_lem_666 : (⊤ : IntermediateField ℚ X.K).FG := by
  classical
  exact ⟨Finset.univ.image X.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem artin_galois_prop_lem_1344 (hn : 0 < X.n) {O : ValuationSubring X.K}
    (hO : V.SchemeSetting.IsDivisorial ℚ X.n O) : IsDiscreteValuationRing O := by
  obtain ⟨z, i₀, h⟩ := ArtinGaloisNs2610.core_arithmetic_mem_lem_368 ℚ X.K X.n hn ⟨X.x ∘ X.T, X.basis⟩ (artin_galois_lt_lem_666 X) O hO
  exact artin_galois_prop_lem_2764 h

theorem matrix_linear_mem_lem_1818 {L : Type} [Field L] [CharZero L] (O : ValuationSubring L)
    (hO : ∀ q : ℚ, (q : L) ∈ O) {a : L} (ha : IsAlgebraic ℚ a) : a ∈ O := by
  let : Algebra ℚ O := ((algebraMap ℚ L).codRestrict O (fun q => by simpa using hO q)).toAlgebra
  have : IsScalarTower ℚ O L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (ha.isIntegral.tower_top (A := O))
  exact hy ▸ y.2

end Discrete

end Arithmetic2.ProjectiveHeights
