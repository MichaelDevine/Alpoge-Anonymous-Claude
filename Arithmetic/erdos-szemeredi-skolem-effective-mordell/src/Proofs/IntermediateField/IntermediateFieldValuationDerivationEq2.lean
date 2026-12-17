module
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem eq_of_derivation_lem_570 (D : Derivation L' K K) {x z : K} (hx : x ≠ 0)
    (hz : z ≠ 0) : (x * z)⁻¹ * D (x * z) = x⁻¹ * D x + z⁻¹ * D z := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_inv]
  field_simp
  ring

private theorem eq_of_derivation_lem_250 (D : Derivation L' K K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n)⁻¹ * D (x ^ n) = n * (x⁻¹ * D x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, eq_of_derivation_lem_570 D (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private theorem aux_lt_lem_373 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h

private theorem mem_of_prime_lem_64 (O : ValuationSubring K) {l k : ℕ} (hl : l.Prime)
    (h_step_40851 : (l : K)⁻¹ ∉ O) (hk : ¬ l ∣ k) : (k : K)⁻¹ ∈ O := by
  have h_step_17229 : (l : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at h_step_40851
    exact h_step_40851 O.zero_mem
  by_contra h_step_14438
  have aux_sym_6142 : (k : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at h_step_14438
    exact h_step_14438 O.zero_mem
  have h_step_756 := aux_lt_lem_373 O h_step_17229 h_step_40851
  have h_step_10227 := aux_lt_lem_373 O aux_sym_6142 h_step_14438
  have hcop : IsCoprime (k : ℤ) (l : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hk)
  obtain ⟨a, b, hab⟩ := hcop
  have hK : (a : K) * k + (b : K) * l = 1 := by exact_mod_cast congrArg (fun z : ℤ => (z : K)) hab
  have hva : O.valuation (a : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O a)
  have hvb : O.valuation (b : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O b)
  have h1 : O.valuation ((a : K) * k) < 1 := by
    rw [map_mul]
    calc O.valuation (a : K) * O.valuation (k : K) ≤ 1 * O.valuation (k : K) :=
          mul_le_mul' hva le_rfl
      _ < 1 := by rwa [one_mul]
  have h2 : O.valuation ((b : K) * l) < 1 := by
    rw [map_mul]
    calc O.valuation (b : K) * O.valuation (l : K) ≤ 1 * O.valuation (l : K) :=
          mul_le_mul' hvb le_rfl
      _ < 1 := by rwa [one_mul]
  have h3 := Valuation.map_add_lt O.valuation h1 h2
  rw [hK, map_one] at h3
  exact lt_irrefl _ h3


def intermediateFieldAlgHomNormDef : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] (F M : IntermediateField L' K)
    (O : ValuationSubring K) (h_step_35481 : F ≤ M), IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) →
    FiniteDimensional F (IntermediateField.extendScalars h_step_35481) →
    ∀ z : IntermediateField.extendScalars h_step_35481, (z : K) ∈ O ↔ ((Algebra.norm F z : F) : K) ∈ O

def intermediateFieldDerivationAlgHomDef_11 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    intermediateFieldDerivationDef_4 O D F ((l : K) ^ c) →
    ∀ u ∈ M, u ∈ O → u⁻¹ ∈ O → (l : K) ^ c * D u ∈ O

def auxDef_11690 : Prop := algHomComapDef_3 → intermediateFieldAlgHomNormDef

def auxDef_9283 : Prop :=
  intermediateFieldAlgHomNormDef → intermediateFieldDerivationAlgHomDef_11 → intermediateFieldDerivationAlgHomDef_10


private theorem intermediate_field_ne_zero_of_alg_hom_comap_lem (hN : intermediateFieldAlgHomNormDef) (F M : IntermediateField L' K)
    (O : ValuationSubring K) (h_step_35481 : F ≤ M) (h_step_14422 : IsDiscreteValuationRing (O.comap (algebraMap F K)))
    (h_step_26846 : HenselianLocalRing (O.comap (algebraMap F K)))
    (hfin : IntermediateField.relfinrank F M ≠ 0) {y : K} (hy : y ∈ M) (hy0 : y ≠ 0) :
    ∃ a ∈ F, a ≠ 0 ∧ y ^ IntermediateField.relfinrank F M * a⁻¹ ∈ O ∧
      a * (y ^ IntermediateField.relfinrank F M)⁻¹ ∈ O := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le h_step_35481] at hfin ⊢
  have hfd : FiniteDimensional F (IntermediateField.extendScalars h_step_35481) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
  set y' : IntermediateField.extendScalars h_step_35481 := ⟨y, (IntermediateField.mem_extendScalars h_step_35481).2 hy⟩
  have h_step_44101 : y' ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  have : Module.Free F (IntermediateField.extendScalars h_step_35481) := Module.Free.of_divisionRing _ _
  have aux_sym_6804 : Algebra.norm F y' ≠ 0 := (Algebra.norm_ne_zero_iff).2 h_step_44101
  set n := Module.finrank F (IntermediateField.extendScalars h_step_35481)
  set u' : IntermediateField.extendScalars h_step_35481 := y' ^ n * algebraMap F _ (Algebra.norm F y')⁻¹
  have h_step_3933 : Algebra.norm F u' = 1 := by
    rw [map_mul, map_pow, Algebra.norm_algebraMap, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ aux_sym_6804)]
  have hu : (u' : K) = y ^ n * ((Algebra.norm F y' : F) : K)⁻¹ := rfl
  refine ⟨(Algebra.norm F y' : F), (Algebra.norm F y').2, ?_, ?_, ?_⟩
  · exact fun h => aux_sym_6804 (Subtype.val_injective h)
  · rw [← hu, hN L' K F M O h_step_35481 h_step_14422 h_step_26846 hfd, h_step_3933]
    exact O.one_mem
  · have hinv : ((u'⁻¹ : IntermediateField.extendScalars h_step_35481) : K) =
        ((Algebra.norm F y' : F) : K) * (y ^ n)⁻¹ := by
      rw [IntermediateField.coe_inv, hu, mul_inv, inv_inv, mul_comm]
    have h_step_19278 : u' ≠ 0 := mul_ne_zero (pow_ne_zero _ h_step_44101) ((map_ne_zero _).2 (inv_ne_zero aux_sym_6804))
    have h_step_7920 : Algebra.norm F u'⁻¹ = 1 := by
      calc Algebra.norm F u'⁻¹ = Algebra.norm F u'⁻¹ * Algebra.norm F u' := by rw [h_step_3933, mul_one]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ h_step_19278, map_one]
    rw [← hinv, hN L' K F M O h_step_35481 h_step_14422 h_step_26846 hfd, h_step_7920]
    exact O.one_mem


theorem aux_lem_32586 : auxDef_9283 := by
  intro hN hU L' K _ _ _ _ l c hl F M O h_step_35481 h_step_14422 h_step_26846 aux_sym_8921 h_step_52099 h_step_40851 D hDF h_step_39252 hF y hy hy0
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L' K).injective
  have hfin : IntermediateField.relfinrank F M ≠ 0 := fun h => aux_sym_8921 (h ▸ dvd_zero l)
  obtain ⟨a, haF, ha0, hu1, hu2⟩ :=
    intermediate_field_ne_zero_of_alg_hom_comap_lem hN F M O h_step_35481 h_step_14422 h_step_26846 hfin hy hy0
  set n := IntermediateField.relfinrank F M with hn
  set u := y ^ n * a⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero n hy0) (inv_ne_zero ha0)
  have h_step_25400 : u ∈ M := M.mul_mem (pow_mem hy n) (M.inv_mem (h_step_35481 haF))
  have h_step_26506 : u⁻¹ ∈ O := by rwa [hu, mul_inv, inv_inv, mul_comm]
  have h_step_16070 : y ^ n = a * u := by rw [hu]; field_simp
  have hsum : (n : K) * (y⁻¹ * D y) = a⁻¹ * D a + u⁻¹ * D u := by
    rw [← eq_of_derivation_lem_250 D hy0, h_step_16070, eq_of_derivation_lem_570 D ha0 hu0]
  have h_step_15092 : (n : K)⁻¹ ∈ O := mem_of_prime_lem_64 O hl h_step_40851 aux_sym_8921
  have h_step_53006 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hfin
  have key : (l : K) ^ c * (y⁻¹ * D y) =
      (n : K)⁻¹ * ((l : K) ^ c * (a⁻¹ * D a) + u⁻¹ * ((l : K) ^ c * D u)) := by
    rw [mul_left_comm u⁻¹, ← mul_add, ← hsum]
    field_simp
  rw [key]
  exact O.mul_mem _ _ h_step_15092 (O.add_mem _ _ (hF a haF ha0) (O.mul_mem _ _ h_step_26506
    (hU L' K l c hl F M O h_step_35481 h_step_14422 h_step_26846 aux_sym_8921 h_step_52099 h_step_40851 D hDF h_step_39252 hF u h_step_25400 hu1 h_step_26506)))


end aux_sym_5167.aux_sym_6953
