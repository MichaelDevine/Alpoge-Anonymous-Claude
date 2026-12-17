import Proofs.WittVector.WittMvpolySubmoduleDefs

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs243

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem aux_mem_lem_1404 : (1 : AuxNs536 K n ι) ∈ submoduleDef_45 p (fun _ : ι => n) K 1 0 := by
  simpa using aux_mem_lem_1507 (p := p) (zero_mem (submoduleDef_45 p (fun _ : ι => n) K 1 0)) 0

def localizationAlgHomDef_6 (d : AuxNs536 K n ι) (hd : d ≠ 0) (lam : ℝ) : aux_sym_6310.aux_sym_6440 (FractionRing (AuxNs536 K n ι)) where
  F x :=
    { carrier := {y | ∃ B ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (lam * x),
        algebraMap _ (FractionRing (AuxNs536 K n ι)) d ^ x * y = algebraMap _ _ B}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
        exact ⟨B + B', add_mem hB hB', by rw [mul_add, h, h', map_add]⟩
      neg_mem' := by
        rintro a ⟨B, hB, h⟩
        exact ⟨-B, neg_mem hB, by rw [mul_neg, h, map_neg]⟩ }
  one := ⟨1, by simpa using aux_mem_lem_1404 (p := p) (K := K) (n := n) (ι := ι), by simp⟩
  mul := by
    rintro x x' a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have hd' : algebraMap _ (FractionRing (AuxNs536 K n ι)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
    refine ⟨B * B', ?_, ?_⟩
    · have := aux_sym_3570 hB hB'
      rw [show lam * ((x + x' : ℤ) : ℝ) = lam * x + lam * x' by push_cast; ring]
      exact this
    · rw [zpow_add₀ hd', map_mul, ← h, ← h']
      ring

theorem aux_mono_lem_22 (d : AuxNs536 K n ι) (hd : d ≠ 0) {lam : ℝ}
    (hdl : d ∈ submoduleDef_45 p (fun _ : ι => n) K 1 lam) : Monotone (localizationAlgHomDef_6 (p := p) d hd lam).F := by
  intro x x' hxx' y ⟨B, hB, h⟩
  have hd' : algebraMap _ (FractionRing (AuxNs536 K n ι)) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x' = x + k := ⟨(x' - x).toNat, by omega⟩
  refine ⟨d ^ k * B, ?_, ?_⟩
  · have := aux_sym_3570 (aux_mem_lem_1507 hdl k) hB
    rw [show lam * ((x + k : ℤ) : ℝ) = k * lam + lam * x by push_cast; ring]
    exact this
  · rw [zpow_add₀ hd', zpow_natCast, map_mul, map_pow, ← h]
    ring

end Helpers

theorem of_prime_lem_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    wittLocalizationAlgHomDef p K n := by
  intro ι c aux_sym_4569 hn hD0 h_step_38058 E hE j hj
  have : CharP (FractionRing (AuxNs536 K n ι)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (AuxNs536 K n ι))).injective p
  set d : FractionRing (AuxNs536 K n ι) := algebraMap _ _ (aux_sym_4569.coeff 0) with h_step_42880
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD0
  set lam : ℝ := c * p / p ^ n with h_step_54984
  have h_step_36023 : ∀ i < n, aux_sym_4569.coeff i ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (lam * p ^ i) := fun i hi => by
    have := h_step_38058 i hi
    rw [show c * (p : ℝ) ^ (i + 1) / p ^ n = lam * p ^ i by rw [h_step_54984, pow_succ]; ring] at this
    exact this
  have hc0 : aux_sym_4569.coeff 0 ∈ submoduleDef_45 p (fun _ : ι => n) K 1 lam := by simpa using h_step_36023 0 hn
  have hm := aux_mono_lem_22 (p := p) (aux_sym_4569.coeff 0) hD0 hc0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set X : WittVector p (FractionRing (AuxNs536 K (m + 1) ι)) :=
    WittVector.teichmuller p d⁻¹ * WittVector.map (algebraMap _ _) aux_sym_4569 with h_step_33328
  have h_step_18364 : ∀ i, X.coeff i = d⁻¹ ^ p ^ i * algebraMap _ _ (aux_sym_4569.coeff i) := fun i => by
    rw [h_step_33328, aux_sym_6310.witt_coeff_eq_lem_31, WittVector.map_coeff]
  have h_step_54353 : X.coeff 0 = 1 := by rw [h_step_18364, pow_zero, pow_one, ← h_step_42880, inv_mul_cancel₀ hd]
  have hXR : aux_sym_6310.AuxNs5581 (localizationAlgHomDef_6 (p := p) (aux_sym_4569.coeff 0) hD0 lam) 0 m X := by
    intro i hi
    rcases i with _ | k
    · refine ⟨1, by simpa using aux_mem_lem_1404 (p := p) (K := K) (n := m + 1) (ι := ι), ?_⟩
      rw [h_step_54353]; simp
    · refine ⟨aux_sym_4569.coeff 0 ^ (k * p ^ (k + 1)) * aux_sym_4569.coeff (k + 1), ?_, ?_⟩
      · have := aux_sym_3570 (aux_mem_lem_1507 hc0 (k * p ^ (k + 1))) (h_step_36023 (k + 1) (by omega))
        rw [show lam * (((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) : ℤ) =
          ((k * p ^ (k + 1) : ℕ) : ℝ) * lam + lam * (p : ℝ) ^ (k + 1) by push_cast; ring]
        exact this
      · rw [show ((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) =
          ((k * p ^ (k + 1) + p ^ (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, h_step_18364,
          ← h_step_42880, map_mul, map_pow, ← h_step_42880, pow_add]
        rw [show d ^ (k * p ^ (k + 1)) * d ^ p ^ (k + 1) * (d⁻¹ ^ p ^ (k + 1) *
            algebraMap _ _ (aux_sym_4569.coeff (k + 1))) = d ^ (k * p ^ (k + 1)) * (d * d⁻¹) ^ p ^ (k + 1) *
            algebraMap _ _ (aux_sym_4569.coeff (k + 1)) by ring, mul_inv_cancel₀ hd, one_pow, mul_one]
  have hY := (aux_sym_6310.AuxNs5581.pow hm hXR (p ^ m - 1)).toI hm
  have h_step_37732 : E * X = WittVector.teichmuller p d⁻¹ := by
    rw [h_step_33328, mul_comm E, mul_assoc, hE, mul_one]
  have aux_sym_6778 : WittVector.truncate (m + 1) E =
      WittVector.truncate (m + 1) (WittVector.teichmuller p d⁻¹ * X ^ (p ^ m - 1)) := by
    have h1 := aux_sym_6310.witt_eq_of_coeff_lem_2 (m := m) h_step_54353
    have hp : p ^ m - 1 + 1 = p ^ m :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    calc WittVector.truncate (m + 1) E
        = WittVector.truncate (m + 1) E * WittVector.truncate (m + 1) (X ^ p ^ m) := by
          rw [h1, mul_one]
      _ = WittVector.truncate (m + 1) (E * X ^ p ^ m) := by rw [map_mul]
      _ = _ := by
        have h_step_55233 : X ^ p ^ m = X * X ^ (p ^ m - 1) := by rw [← pow_succ', hp]
        rw [h_step_55233, ← mul_assoc, h_step_37732]
  have h_step_4186 : E.coeff j = d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j := by
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) aux_sym_6778
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, aux_sym_6310.witt_coeff_eq_lem_31] at this
    exact this
  obtain ⟨B, hB, h_step_54538⟩ := hY j (by omega)
  refine ⟨B, ?_, ?_⟩
  · refine aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hB a ha).trans ?_
    rw [h_step_54984]
    push_cast
    have hpj : (0 : ℝ) ≤ c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) := by positivity
    have : c * (p : ℝ) / p ^ (m + 1) * (((0 : ℝ) + m) * (p : ℝ) ^ j) =
        m * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) := by rw [pow_succ (p : ℝ) j]; ring
    rw [this, show ((m : ℝ) + 1) * c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) =
      ((m : ℝ) + 1) * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) by ring]
    nlinarith
  · rw [h_step_4186, ← h_step_54538, map_pow, ← h_step_42880,
      show ((0 : ℤ) + (m : ℤ)) * (p : ℤ) ^ j = ((m * p ^ j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast,
      show (m + 1) * p ^ j = m * p ^ j + p ^ j by ring, pow_add]
    rw [show d ^ (m * p ^ j) * d ^ p ^ j * (d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j) =
      d ^ (m * p ^ j) * (d * d⁻¹) ^ p ^ j * (X ^ (p ^ m - 1)).coeff j by ring, mul_inv_cancel₀ hd,
      one_pow, mul_one]

end aux_sym_5167.AuxNs1036.AuxNs793
