module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred36

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem artin_galois_eq_lem_7820 (D : Derivation L' K K) {x z : K} (hx : x ≠ 0)
    (hz : z ≠ 0) : (x * z)⁻¹ * D (x * z) = x⁻¹ * D x + z⁻¹ * D z := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_inv]
  field_simp
  ring

private theorem artin_galois_eq_lem_3606 (D : Derivation L' K K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n)⁻¹ * D (x ^ n) = n * (x⁻¹ * D x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, artin_galois_eq_lem_7820 D (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private theorem val_lt_lem_86 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h

private theorem artin_galois_mem_of_prime_lem_56 (O : ValuationSubring K) {l k : ℕ} (hl : l.Prime)
    (h_step_hyp_46262 : (l : K)⁻¹ ∉ O) (hk : ¬ l ∣ k) : (k : K)⁻¹ ∈ O := by
  have h_ne_zero_hyp_608 : (l : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at h_step_hyp_46262
    exact h_step_hyp_46262 O.zero_mem
  by_contra h_step_hyp_16402
  have core_arithmetic_exists_lem_758 : (k : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at h_step_hyp_16402
    exact h_step_hyp_16402 O.zero_mem
  have h_step_hyp_914 := val_lt_lem_86 O h_ne_zero_hyp_608 h_step_hyp_46262
  have h_step_hyp_11634 := val_lt_lem_86 O core_arithmetic_exists_lem_758 h_step_hyp_16402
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


def IsArtinGaloisIffPred88 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] (F M : IntermediateField L' K)
    (O : ValuationSubring K) (h_le_hyp_9956 : F ≤ M), IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) →
    FiniteDimensional F (IntermediateField.extendScalars h_le_hyp_9956) →
    ∀ z : IntermediateField.extendScalars h_le_hyp_9956, (z : K) ∈ O ↔ ((Algebra.norm F z : F) : K) ∈ O

def IsFinrankPrimeLePred4 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    IsArtinGaloisPropPred36 O D F ((l : K) ^ c) →
    ∀ u ∈ M, u ∈ O → u⁻¹ ∈ O → (l : K) ^ c * D u ∈ O

def IsArtinGaloisEqPred1842 : Prop := ArtinGaloisStruct186 → IsArtinGaloisIffPred88

def IsFinrankExistsPred116 : Prop :=
  IsArtinGaloisIffPred88 → IsFinrankPrimeLePred4 → IsFinrankPrimeLePred2


private theorem finrank_exists_lem_58 (hN : IsArtinGaloisIffPred88) (F M : IntermediateField L' K)
    (O : ValuationSubring K) (h_le_hyp_9956 : F ≤ M) (h_step_hyp_16378 : IsDiscreteValuationRing (O.comap (algebraMap F K)))
    (h_step_hyp_30418 : HenselianLocalRing (O.comap (algebraMap F K)))
    (hfin : IntermediateField.relfinrank F M ≠ 0) {y : K} (hy : y ∈ M) (hy0 : y ≠ 0) :
    ∃ a ∈ F, a ≠ 0 ∧ y ^ IntermediateField.relfinrank F M * a⁻¹ ∈ O ∧
      a * (y ^ IntermediateField.relfinrank F M)⁻¹ ∈ O := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le h_le_hyp_9956] at hfin ⊢
  have hfd : FiniteDimensional F (IntermediateField.extendScalars h_le_hyp_9956) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
  set y' : IntermediateField.extendScalars h_le_hyp_9956 := ⟨y, (IntermediateField.mem_extendScalars h_le_hyp_9956).2 hy⟩
  have h_ne_zero_hyp_1612 : y' ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  have : Module.Free F (IntermediateField.extendScalars h_le_hyp_9956) := Module.Free.of_divisionRing _ _
  have val_fld_4070 : Algebra.norm F y' ≠ 0 := (Algebra.norm_ne_zero_iff).2 h_ne_zero_hyp_1612
  set n := Module.finrank F (IntermediateField.extendScalars h_le_hyp_9956)
  set u' : IntermediateField.extendScalars h_le_hyp_9956 := y' ^ n * algebraMap F _ (Algebra.norm F y')⁻¹
  have h_le_hyp_1094 : Algebra.norm F u' = 1 := by
    rw [map_mul, map_pow, Algebra.norm_algebraMap, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ val_fld_4070)]
  have hu : (u' : K) = y ^ n * ((Algebra.norm F y' : F) : K)⁻¹ := rfl
  refine ⟨(Algebra.norm F y' : F), (Algebra.norm F y').2, ?_, ?_, ?_⟩
  · exact fun h => val_fld_4070 (Subtype.val_injective h)
  · rw [← hu, hN L' K F M O h_le_hyp_9956 h_step_hyp_16378 h_step_hyp_30418 hfd, h_le_hyp_1094]
    exact O.one_mem
  · have hinv : ((u'⁻¹ : IntermediateField.extendScalars h_le_hyp_9956) : K) =
        ((Algebra.norm F y' : F) : K) * (y ^ n)⁻¹ := by
      rw [IntermediateField.coe_inv, hu, mul_inv, inv_inv, mul_comm]
    have h_ne_zero_hyp_660 : u' ≠ 0 := mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1612) ((map_ne_zero _).2 (inv_ne_zero val_fld_4070))
    have h_step_hyp_8998 : Algebra.norm F u'⁻¹ = 1 := by
      calc Algebra.norm F u'⁻¹ = Algebra.norm F u'⁻¹ * Algebra.norm F u' := by rw [h_le_hyp_1094, mul_one]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ h_ne_zero_hyp_660, map_one]
    rw [← hinv, hN L' K F M O h_le_hyp_9956 h_step_hyp_16378 h_step_hyp_30418 hfd, h_step_hyp_8998]
    exact O.one_mem


theorem artin_galois_eq_lem_10314 : IsFinrankExistsPred116 := by
  intro hN hU L' K _ _ _ _ l c hl F M O h_le_hyp_9956 h_step_hyp_16378 h_step_hyp_30418 IsPolyCoeffNatDegLePred6 h_mem_hyp_4050 h_step_hyp_46262 D hDF h_step_hyp_44440 hF y hy hy0
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L' K).injective
  have hfin : IntermediateField.relfinrank F M ≠ 0 := fun h => IsPolyCoeffNatDegLePred6 (h ▸ dvd_zero l)
  obtain ⟨a, haF, ha0, hu1, hu2⟩ :=
    finrank_exists_lem_58 hN F M O h_le_hyp_9956 h_step_hyp_16378 h_step_hyp_30418 hfin hy hy0
  set n := IntermediateField.relfinrank F M with hn
  set u := y ^ n * a⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero n hy0) (inv_ne_zero ha0)
  have h_mem_hyp_1978 : u ∈ M := M.mul_mem (pow_mem hy n) (M.inv_mem (h_le_hyp_9956 haF))
  have h_mem_hyp_2058 : u⁻¹ ∈ O := by rwa [hu, mul_inv, inv_inv, mul_comm]
  have h_step_hyp_18182 : y ^ n = a * u := by rw [hu]; field_simp
  have hsum : (n : K) * (y⁻¹ * D y) = a⁻¹ * D a + u⁻¹ * D u := by
    rw [← artin_galois_eq_lem_3606 D hy0, h_step_hyp_18182, artin_galois_eq_lem_7820 D ha0 hu0]
  have h_mem_hyp_1226 : (n : K)⁻¹ ∈ O := artin_galois_mem_of_prime_lem_56 O hl h_step_hyp_46262 IsPolyCoeffNatDegLePred6
  have h_ne_zero_hyp_1976 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hfin
  have key : (l : K) ^ c * (y⁻¹ * D y) =
      (n : K)⁻¹ * ((l : K) ^ c * (a⁻¹ * D a) + u⁻¹ * ((l : K) ^ c * D u)) := by
    rw [mul_left_comm u⁻¹, ← mul_add, ← hsum]
    field_simp
  rw [key]
  exact O.mul_mem _ _ h_mem_hyp_1226 (O.add_mem _ _ (hF a haF ha0) (O.mul_mem _ _ h_mem_hyp_2058
    (hU L' K l c hl F M O h_le_hyp_9956 h_step_hyp_16378 h_step_hyp_30418 IsPolyCoeffNatDegLePred6 h_mem_hyp_4050 h_step_hyp_46262 D hDF h_step_hyp_44440 hF u h_mem_hyp_1978 hu1 h_mem_hyp_2058)))


end Arithmetic2.AbelianHeights
