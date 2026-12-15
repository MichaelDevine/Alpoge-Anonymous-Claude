import Proofs.ArtinGalois.CoreArithmeticInjNsIff312

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticInjNs
open MatrixLinearNs2372.ComplexAnalyticNs108
variable {g : ℕ} {F : Type} [Field F]

lemma core_arithmetic_le_lem_1750 (R : Subring F) [IsLocalRing R] (O : ValuationSubring F) (h : R ≤ O.toSubring) :
    ∃ V : ValuationSubring F, R ≤ V.toSubring ∧ V ≤ O ∧ ∀ f ∈ R, f⁻¹ ∈ V → f⁻¹ ∈ R := by
  let i : R →+* O := Subring.inclusion h
  obtain ⟨A, hA, hl⟩ := IsLocalRing.exists_factor_valuationRing ((IsLocalRing.residue O).comp i)
  let V : ValuationSubring F :=
    { (A.toSubring.comap (IsLocalRing.residue O)).map O.subtype with
      mem_or_inv_mem' := fun x => by
        have z : ∀ y : F, O.valuation y < 1 → y ∈ (A.toSubring.comap (IsLocalRing.residue O)).map O.subtype :=
          fun y hy => ⟨⟨y, (O.valuation_le_one_iff y).1 hy.le⟩, by
            have := (IsLocalRing.residue_eq_zero_iff _).2
              ((O.valuation_lt_one_iff ⟨y, (O.valuation_le_one_iff y).1 hy.le⟩).2 hy)
            change IsLocalRing.residue O _ ∈ A
            rw [this]; exact A.zero_mem, rfl⟩
        by_cases h1 : x ∈ O
        · by_cases h2 : x⁻¹ ∈ O
          · by_cases x0 : x = 0
            · exact .inl (z x (by simp [x0]))
            have e : IsLocalRing.residue O ⟨x⁻¹, h2⟩ = (IsLocalRing.residue O ⟨x, h1⟩)⁻¹ :=
              eq_inv_of_mul_eq_one_left (by
                rw [← map_mul, ← map_one (IsLocalRing.residue O)]; congr 1
                exact Subtype.ext (inv_mul_cancel₀ x0))
            exact (A.mem_or_inv_mem (IsLocalRing.residue O ⟨x, h1⟩)).imp (fun m => ⟨⟨x, h1⟩, m, rfl⟩)
              fun m => ⟨⟨x⁻¹, h2⟩, by change IsLocalRing.residue O _ ∈ A; rwa [e], rfl⟩
          · exact .inl (z x (O.mem_nonunits_iff_or.2 (.inr h2)))
        · exact .inr (z _ (O.inv_mem_nonunits_iff.2 (.inr h1))) }
  refine ⟨V, fun x hx => ⟨⟨x, h hx⟩, hA ⟨x, hx⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩; exact y.2
  · rintro f hf ⟨y, hy, e⟩
    by_cases linear_recurrence_eq_lem_96 : f = 0
    · simp [linear_recurrence_eq_lem_96]
    obtain ⟨b, hb⟩ := (hl.1 ⟨f, hf⟩ (IsUnit.of_mul_eq_one ⟨_, hy⟩ (Subtype.ext (by
      change IsLocalRing.residue O ⟨f, h hf⟩ * IsLocalRing.residue O y = 1
      rw [← map_mul, ← map_one (IsLocalRing.residue O)]; congr 1
      refine Subtype.ext ?_
      change f * O.subtype y = 1
      rw [e, mul_inv_cancel₀ linear_recurrence_eq_lem_96])))).exists_right_inv
    have : f * b = 1 := congrArg Subtype.val hb
    rw [← eq_inv_of_mul_eq_one_right this]; exact b.2
lemma val_le_lem_290 {V O : ValuationSubring F} (h : V ≤ O) {x y : F} (e : V.valuation x ≤ V.valuation y) :
    O.valuation x ≤ O.valuation y := by
  obtain ⟨a, ha⟩ := (V.valuation_le_iff x y).1 e
  exact (O.valuation_le_iff x y).2 ⟨⟨a, h a.2⟩, ha⟩
lemma val_eq_lem_172 (O : ValuationSubring F) {x y : F} (hx : x ∈ O) (hy : y ∈ O) (e : x * y = 1) : O.valuation x = 1 := by
  have := congrArg O.valuation e
  rw [map_mul, map_one] at this
  exact le_antisymm ((O.valuation_le_one_iff x).2 hx)
    (this ▸ mul_le_of_le_one_right' ((O.valuation_le_one_iff y).2 hy))

lemma matrix_linear_prop_of_matrix_det_lem_96 {l : ℤ} {ζ : ℤ → F} {u : ArtinGaloisFramesNs g → F} (S : WittSubspaceNs1120 (2 * l) ζ u) (H : PolynomialRingsNs300 (2 * l) u) (hl : Odd l)
    (R : Subring F) [IsLocalRing R] (h2 : (2 : F) ≠ 0) (h2' : (2 : F)⁻¹ ∈ R) {z : F} (z0 : z ≠ 0) {e : ℕ}
    (e0 : 0 < e) (hu : ∀ a, u a ∈ R) (hc : ∀ V : ValuationSubring F, R ≤ V.toSubring → ∀ c, u (l • c) ≠ 0 →
      ∃ n : ℤ, V.valuation (u (l • c)) ^ e = V.valuation z ^ n)
    {ι : Type} [Finite ι] [Nonempty ι] (O : ι → ValuationSubring F) (hO : ∀ i, R ≤ (O i).toSubring)
    (hz : ∀ i, (O i).valuation z < 1) (hR : ∀ (f : F) (k : ℕ), z ^ k * f ∈ R → (∀ i, f ∈ O i) → f ∈ R) (a : ArtinGaloisFramesNs g) :
    ∃ (m : ArtinGaloisFramesNs g) (D k : ℕ), 0 < D ∧ ∃ f ∈ R, f⁻¹ ∈ R ∧ f ≠ 0 ∧ f * z ^ k = u (a + (2 * l) • m) ^ D := by
  have h0 : 2 * l ≠ 0 := by obtain ⟨k, hk⟩ := hl; omega
  have coeffDef_70 : ∀ V : ValuationSubring F, 0 < V.valuation z := fun V => by simpa [zero_lt_iff] using z0
  have key : ∀ V : ValuationSubring F, R ≤ V.toSubring → V.valuation z < 1 → ∃ (m : ArtinGaloisFramesNs g) (D k : ℕ), 0 < D ∧
      (∀ m', V.valuation (u (a + (2 * l) • m')) ≤ V.valuation (u (a + (2 * l) • m))) ∧
      V.valuation (u (a + (2 * l) • m)) ^ D = V.valuation z ^ k := fun V hV h1 => by
    obtain ⟨D, hD, hs⟩ := submodule_abs_le_of_matrix_lem V.valuation S H hl
      (val_eq_lem_172 V (hV (ofNat_mem R 2)) (hV h2') (mul_inv_cancel₀ h2)) (coeffDef_70 V).ne' e (hc V hV)
    obtain ⟨m, hm⟩ := val_exists_lem_144 V.valuation S h0 a
    obtain ⟨-, k, hk⟩ := hs (a + (2 * l) • m) fun m' => by rw [add_assoc, ← smul_add]; exact hm _
    have linear_recurrence_eq_lem_476 : 0 ≤ k := (zpow_le_one_iff_right_of_lt_one₀ (coeffDef_70 V) h1).1
      (hk ▸ pow_le_one' ((V.valuation_le_one_iff _).2 (hV (hu _))) _)
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le linear_recurrence_eq_lem_476
    exact ⟨m, D * e, k, Nat.mul_pos hD.pos e0, hm, by rw [hk, zpow_natCast]⟩
  choose m D k CoreArithmeticNs646 top eq using fun i => key (O i) (hO i) (hz i)
  obtain ⟨j, hj⟩ := Finite.exists_min fun i => (k i : ℚ) / D i
  have abs_mem_lem_412 := pow_ne_zero (k j) z0
  have mem : ∀ m', u (a + (2 * l) • m') ^ D j / z ^ k j ∈ R := fun m' => hR _ (k j)
    (by rw [mul_div_cancel₀ _ abs_mem_lem_412]; exact pow_mem (hu _) _) fun i => by
      have := hj i
      rw [div_le_div_iff₀ (by exact_mod_cast CoreArithmeticNs646 j) (by exact_mod_cast CoreArithmeticNs646 i)] at this
      have le : k j * D i ≤ k i * D j := by exact_mod_cast this
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_pow, div_le_one₀ (pow_pos (coeffDef_70 _) _)]
      refine (pow_le_pow_left₀ zero_le' (top i m') _).trans
        ((pow_le_pow_iff_left₀ zero_le' zero_le' (CoreArithmeticNs646 i).ne').1 ?_)
      rw [pow_right_comm, eq, ← pow_mul, ← pow_mul]
      exact pow_le_pow_right_of_le_one' (hz i).le le
  obtain ⟨V, hV, h_step_hyp_39134, hl⟩ := core_arithmetic_le_lem_1750 R (O j) (hO j)
  obtain ⟨m', D', k', D1, top', eq'⟩ := key V hV (ValuationSubring.nonunits_le_nonunits.2 h_step_hyp_39134 (hz j))
  have e1 : (O j).valuation (u (a + (2 * l) • m')) = (O j).valuation (u (a + (2 * l) • m j)) :=
    le_antisymm (top j m') (val_le_lem_290 h_step_hyp_39134 (top' _))
  have e2 : (O j).valuation (u (a + (2 * l) • m')) ^ D' = (O j).valuation z ^ k' := by
    rw [← map_pow, ← map_pow] at eq' ⊢
    exact le_antisymm (val_le_lem_290 h_step_hyp_39134 eq'.le) (val_le_lem_290 h_step_hyp_39134 eq'.ge)
  have matrix_linear_eq_lem_9940 : k' * D j = k j * D' := (pow_right_strictAnti₀ (coeffDef_70 _) (hz j)).injective (by
    change (O j).valuation z ^ _ = (O j).valuation z ^ _
    rw [pow_mul, pow_mul, ← e2, ← eq, e1, pow_right_comm])
  have matrix_linear_eq_lem_662 : V.valuation (u (a + (2 * l) • m')) ^ D j = V.valuation z ^ k j :=
    (pow_left_inj₀ zero_le' zero_le' D1.ne').1 (by rw [pow_right_comm, eq', ← pow_mul, ← pow_mul, matrix_linear_eq_lem_9940])
  have matrix_linear_eq_lem_8308 : V.valuation (u (a + (2 * l) • m') ^ D j / z ^ k j) = 1 := by
    rw [map_div₀, map_pow, map_pow, matrix_linear_eq_lem_662, div_self (pow_pos (coeffDef_70 V) _).ne']
  refine ⟨m', D j, k j, CoreArithmeticNs646 j, _, mem m', hl _ (mem m') ?_, fun c => ?_, div_mul_cancel₀ _ abs_mem_lem_412⟩
  · rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, matrix_linear_eq_lem_8308, inv_one]
  · rw [c, map_zero] at matrix_linear_eq_lem_8308; exact zero_ne_one matrix_linear_eq_lem_8308

end MatrixLinearNs2372.CoreArithmeticInjNs
