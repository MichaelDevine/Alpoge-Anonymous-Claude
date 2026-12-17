import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170.IntermediateFieldValuationNs7

open AuxNs6291 IntermediateField
open scoped NNReal Pointwise Classical

variable {K : Type} [Field K]

theorem aux_lem_37 (w : K → ℝ≥0) (hmul : ∀ x y, w (x * y) = w x * w y) (A B : Finset K) :
    (A * B).sup w = A.sup w * B.sup w := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    rw [hmul]
    exact mul_le_mul' (Finset.le_sup ha) (Finset.le_sup hb)
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp
    obtain ⟨a, ha, aux_sym_10896⟩ := Finset.exists_mem_eq_sup A hA w
    obtain ⟨b, hb, aux_sym_8738⟩ := Finset.exists_mem_eq_sup B hB w
    rw [aux_sym_10896, aux_sym_8738, ← hmul]
    exact Finset.le_sup (Finset.mul_mem_mul ha hb)

theorem aux_eq_lem_15290 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y) (A : Finset K) :
    ∀ n : ℕ, (A ^ n).sup w = A.sup w ^ n
  | 0 => by simp [h1]
  | n + 1 => by rw [pow_succ, aux_lem_37 w hmul, aux_eq_lem_15290 w h1 hmul A n, pow_succ]

omit [Field K] in
theorem eq_of_finset_lem_414 (w : K → ℝ≥0) (A : Finset K) (h : 1 ≤ A.sup w) : AuxNs727.size w A = A.sup w :=
  sup_eq_right.mpr h

theorem aux_le_lem_7992 (w : K → ℝ≥0) (h1 : w 1 = 1) {A : Finset K} (h : (1 : K) ∈ A) : 1 ≤ A.sup w :=
  h1 ▸ Finset.le_sup h

theorem mem_of_finset_lem_10 {S : Finset K} {s : K} (hs : s ∈ S) (h0 : s ≠ 0) : (1 : K) ∈ {s⁻¹} * S := by
  simpa [inv_mul_cancel₀ h0] using Finset.mul_mem_mul (Finset.mem_singleton_self s⁻¹) hs

theorem nnreal_eq_of_valuation_ring_hom_lem {Ω : Type} [Field Ω] (i : K →+* Ω) (b : Valuation Ω ℝ≥0) (A : Finset K)
    (hA : A.Nonempty) : AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b⟩ A = ((A.sup fun a => b (i a) : ℝ≥0) : ℝ) := by
  obtain ⟨y, hy, aux_sym_5223⟩ := Finset.exists_mem_eq_sup A hA fun a => b (i a)
  have : Nonempty A := ⟨⟨y, hy⟩⟩
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    show ((b (i a) : ℝ≥0) : ℝ) ≤ _
    exact_mod_cast Finset.le_sup (f := fun a => b (i a)) a.2
  · rw [aux_sym_5223]
    exact le_ciSup (f := fun a : A => (aux_sym_7835 b) (i a)) (Set.finite_range _).bddAbove ⟨y, hy⟩

theorem alg_hom_eq_of_valuation_nnreal_lem [CharZero K] {β : Valuation K ℝ≥0} (hβ : AuxNs1014 β) (c : ℚ) (hc : c ≠ 0) :
    β (algebraMap ℚ K c) = 1 := by
  have hint : ∀ z : ℤ, z ≠ 0 → β (z : K) = 1 := by
    intro z hz
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · rw [Int.cast_natCast]
      exact hβ k (by exact_mod_cast hz)
    · rw [Int.cast_neg, Valuation.map_neg, Int.cast_natCast]
      exact hβ k (by rintro rfl; simp at hz)
  rw [eq_ratCast, Rat.cast_def, map_div₀, hint _ (Rat.num_ne_zero.mpr hc), hβ _ c.den_nz, div_one]

theorem aux_lem_473 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y) {A : Finset K}
    (hA : (1 : K) ∈ A) (m : ℕ) : AuxNs727.size w (A ^ m) = AuxNs727.size w A ^ m := by
  have a1 := aux_le_lem_7992 w h1 hA
  have hP : 1 ≤ (A ^ m).sup w := by
    rw [aux_eq_lem_15290 w h1 hmul]
    exact one_le_pow₀ a1
  rw [eq_of_finset_lem_414 w _ hP, eq_of_finset_lem_414 w A a1, aux_eq_lem_15290 w h1 hmul]

theorem eq_of_nnreal_finset_lem_7 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A B : Finset K} (hA : (1 : K) ∈ A) (hB : (1 : K) ∈ B) (m : ℕ) :
    AuxNs727.size w (A ^ m * B) = AuxNs727.size w A ^ m * AuxNs727.size w B := by
  have a1 := aux_le_lem_7992 w h1 hA
  have aux_sym_8407 := aux_le_lem_7992 w h1 hB
  have hP : 1 ≤ (A ^ m * B).sup w := by
    rw [aux_lem_37 w hmul, aux_eq_lem_15290 w h1 hmul]
    exact one_le_mul (one_le_pow₀ a1) aux_sym_8407
  rw [eq_of_finset_lem_414 w _ hP, eq_of_finset_lem_414 w A a1, eq_of_finset_lem_414 w B aux_sym_8407, aux_lem_37 w hmul, aux_eq_lem_15290 w h1 hmul]

omit [Field K] in
theorem aux_lt_lem_477 (w : K → ℝ≥0) (A : Finset K) : 0 < (AuxNs727.size w A : ℝ) := by
  have : (1 : ℝ≥0) ≤ AuxNs727.size w A := le_sup_left
  exact_mod_cast zero_lt_one.trans_le this

theorem log_eq_of_nnreal_finset_lem (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A : Finset K} (hA : (1 : K) ∈ A) (m : ℕ) :
    Real.log (AuxNs727.size w (A ^ m)) = m * Real.log (AuxNs727.size w A) := by
  rw [aux_lem_473 w h1 hmul hA m, NNReal.coe_pow, Real.log_pow]

theorem log_of_nnreal_finset_lem_2 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A B : Finset K} (hA : (1 : K) ∈ A) (hB : (1 : K) ∈ B) (m : ℕ) :
    Real.log (AuxNs727.size w (A ^ m * B)) =
      m * Real.log (AuxNs727.size w A) + Real.log (AuxNs727.size w B) := by
  rw [eq_of_nnreal_finset_lem_7 w h1 hmul hA hB m, NNReal.coe_mul, NNReal.coe_pow,
    Real.log_mul (pow_ne_zero _ (aux_lt_lem_477 w A).ne') (aux_lt_lem_477 w B).ne', Real.log_pow]

section Base

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {τ : Ω}

theorem log_of_ring_hom_finset_lem (hM : auxDef_5085) (hB : AuxNs311 L τ) (i : K →+* Ω) {A : Finset K} (hA : (1 : K) ∈ A) :
    AuxNs46 fun b : aux_sym_3292 L τ => Real.log (AuxNs727.size (fun a => b.1 (i a)) A) := by
  have hs := ((hM K L Ω τ hB i).2 A 1 hA one_ne_zero).1
  have e : (fun b : aux_sym_3292 L τ => Real.log (AuxNs727.size (fun a => b.1 (i a)) A)) =
      fun b : aux_sym_3292 L τ => Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ A) := by
    funext b
    rw [nnreal_eq_of_valuation_ring_hom_lem i b.1 A ⟨1, hA⟩, eq_of_finset_lem_414 _ A (aux_le_lem_7992 _ (by simp) hA)]
  rw [e]
  exact hs

theorem aux_eq_lem_7058 (hA : ValuationNormNnrealStruct) (hB : AuxNs311 L τ) (c : ℝ) {φ ψ : aux_sym_3292 L τ → ℝ} (hφ : AuxNs46 φ)
    (hψ : AuxNs46 ψ) : aux_sym_181 (fun b => c * φ b + ψ b) = c * aux_sym_181 φ + aux_sym_181 ψ := by
  have aux_sym_9774 := hA.mean L Ω τ hB
  have hs : AuxNs46 (c • φ) := aux_sym_9774.map₂ (fun x _ => c * x) φ φ (by simp) hφ hφ
  have e : (fun b => c * φ b + ψ b) = c • φ + ψ := rfl
  rw [e, aux_sym_9774.fld_1035.add _ _ hs hψ, aux_sym_9774.fld_1035.smul c φ hφ]

theorem aux_sym_1080 (hA : ValuationNormNnrealStruct) (hB : AuxNs311 L τ) (c : ℝ) {φ : aux_sym_3292 L τ → ℝ} (hφ : AuxNs46 φ) :
    aux_sym_181 (fun b => c * φ b) = c * aux_sym_181 φ :=
  (hA.mean L Ω τ hB).fld_1035.smul c φ hφ

end Base

end aux_sym_5167.AuxNs6225.aux_sym_170.IntermediateFieldValuationNs7

namespace aux_sym_5167.AuxNs6225.aux_sym_170

open AuxNs6291 IntermediateField IntermediateFieldValuationNs7
open scoped NNReal Pointwise Classical

theorem aux_lem_14791 : auxDef_2929 := by
  rintro hA hD - hM K _ _ _ S T H m h_step_21721 ⟨s, hs, hs0⟩ ⟨t, ht, aux_sym_9449⟩ halg h_step_47938
  refine (fun hex => ?_) (hD ℚ K ((({s⁻¹} : Finset K) * S) ^ m * H) ((({t⁻¹} : Finset K) * T) ^ m) H
    ({t⁻¹} * T) 1 one_pos halg ?_)
  · obtain ⟨n, f, hf, hdom⟩ := hex
    refine ⟨f * s ^ (m * n) / t ^ (m * n + 1), n,
      div_ne_zero (mul_ne_zero hf (pow_ne_zero _ hs0)) (pow_ne_zero _ aux_sym_9449), ?_⟩
    intro β hβ x hx
    have key := hdom β (alg_hom_eq_of_valuation_nnreal_lem hβ)
    have aux_sym_3055 : β 1 = 1 := map_one β
    have aux_sym_10673 : ∀ x y, β (x * y) = β x * β y := map_mul β
    have ha : β s ≠ 0 := (Valuation.ne_zero_iff β).mpr hs0
    have aux_sym_5370 : (({s⁻¹} : Finset K) * S).sup β = (β s)⁻¹ * S.sup β := by
      rw [aux_lem_37 _ aux_sym_10673, Finset.sup_singleton, map_inv₀]
    have eT : (({t⁻¹} : Finset K) * T).sup β = (β t)⁻¹ * T.sup β := by
      rw [aux_lem_37 _ aux_sym_10673, Finset.sup_singleton, map_inv₀]
    have hS1 : 1 ≤ (({s⁻¹} : Finset K) * S).sup β := aux_le_lem_7992 _ aux_sym_3055 (mem_of_finset_lem_10 hs hs0)
    have h_step_6656 : 1 ≤ H.sup β := aux_le_lem_7992 _ aux_sym_3055 h_step_21721
    have aux_sym_4918 : β f * (((β t)⁻¹ * T.sup β) ^ m) ^ n * ((β t)⁻¹ * T.sup β) ≤
        (((β s)⁻¹ * S.sup β) ^ m * H.sup β) ^ n := by
      have aux_sym_2418 : AuxNs727.size β ((({s⁻¹} : Finset K) * S) ^ m * H) =
          ((β s)⁻¹ * S.sup β) ^ m * H.sup β := by
        rw [eq_of_finset_lem_414 _ _ (by rw [aux_lem_37 _ aux_sym_10673, aux_eq_lem_15290 _ aux_sym_3055 aux_sym_10673]; exact one_le_mul (one_le_pow₀ hS1) h_step_6656),
          aux_lem_37 _ aux_sym_10673, aux_eq_lem_15290 _ aux_sym_3055 aux_sym_10673, aux_sym_5370]
      have aux_sym_9989 : ((β t)⁻¹ * T.sup β) ^ m ≤ AuxNs727.size β ((({t⁻¹} : Finset K) * T) ^ m) := by
        rw [← eT, ← aux_eq_lem_15290 _ aux_sym_3055 aux_sym_10673]
        exact le_sup_right
      have h_step_53872 : (β t)⁻¹ * T.sup β ≤ AuxNs727.size β (({t⁻¹} : Finset K) * T) := by
        rw [← eT]
        exact le_sup_right
      rw [← aux_sym_2418]
      refine le_trans ?_ key
      gcongr
    obtain ⟨u, hu, y, hy, rfl⟩ := Finset.mem_mul.mp hx
    rw [Finset.mem_singleton.mp hu]
    have aux_sym_8036 : (S ^ (m * n) * H ^ n).Nonempty :=
      (Finset.Nonempty.pow ⟨s, hs⟩).mul (Finset.Nonempty.pow ⟨1, h_step_21721⟩)
    obtain ⟨z, hz, aux_sym_3994⟩ := Finset.exists_mem_eq_sup _ aux_sym_8036 β
    refine ⟨z, hz, ?_⟩
    rw [← aux_sym_3994, aux_lem_37 _ aux_sym_10673, aux_eq_lem_15290 _ aux_sym_3055 aux_sym_10673, aux_eq_lem_15290 _ aux_sym_3055 aux_sym_10673]
    have hy' : β y ≤ T.sup β ^ (m * n + 1) := by
      rw [← aux_eq_lem_15290 _ aux_sym_3055 aux_sym_10673]
      exact Finset.le_sup hy
    rw [map_mul, map_div₀, map_mul, map_pow, map_pow]
    calc β f * β s ^ (m * n) / β t ^ (m * n + 1) * β y
        ≤ β f * β s ^ (m * n) / β t ^ (m * n + 1) * T.sup β ^ (m * n + 1) := by gcongr
      _ = β s ^ (m * n) * (β f * (((β t)⁻¹ * T.sup β) ^ m) ^ n * ((β t)⁻¹ * T.sup β)) := by
          rw [← pow_mul, div_eq_mul_inv, ← inv_pow]
          ring
      _ ≤ β s ^ (m * n) * (((β s)⁻¹ * S.sup β) ^ m * H.sup β) ^ n := by gcongr
      _ = S.sup β ^ (m * n) * H.sup β ^ n := by
          rw [mul_pow, ← pow_mul, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha,
            one_pow, one_mul]
  · intro L Ω _ _ _ τ hB i _
    have aux_sym_3055 : ∀ b : aux_sym_3292 L τ, b.1 (i 1) = 1 := fun b => by simp
    have aux_sym_10673 : ∀ (b : aux_sym_3292 L τ) x y, b.1 (i (x * y)) = b.1 (i x) * b.1 (i y) := fun b x y => by simp
    have hS' := mem_of_finset_lem_10 hs hs0
    have hT' := mem_of_finset_lem_10 ht aux_sym_9449
    have aux_sym_5370 := ((hM K L Ω τ hB i).2 S s hs hs0).2
    have eT := ((hM K L Ω τ hB i).2 T t ht aux_sym_9449).2
    have hcmp := h_step_47938 L Ω τ hB i
    rw [aux_sym_5370, eT] at hcmp
    have aux_sym_2418 : AuxNs727.ht L τ i ((({s⁻¹} : Finset K) * S) ^ m * H) =
        m * AuxNs727.ht L τ i ({s⁻¹} * S) + AuxNs727.ht L τ i H := by
      unfold AuxNs727.ht
      rw [← aux_eq_lem_7058 hA hB _ (log_of_ring_hom_finset_lem hM hB i hS') (log_of_ring_hom_finset_lem hM hB i h_step_21721)]
      congr 1
      funext b
      exact log_of_nnreal_finset_lem_2 _ (aux_sym_3055 b) (aux_sym_10673 b) hS' h_step_21721 m
    have aux_sym_2971 : AuxNs727.ht L τ i ((({t⁻¹} : Finset K) * T) ^ m) = m * AuxNs727.ht L τ i ({t⁻¹} * T) := by
      unfold AuxNs727.ht
      rw [← aux_sym_1080 hA hB _ (log_of_ring_hom_finset_lem hM hB i hT')]
      congr 1
      funext b
      exact log_eq_of_nnreal_finset_lem _ (aux_sym_3055 b) (aux_sym_10673 b) hT' m
    rw [aux_sym_2418, aux_sym_2971]
    nlinarith [mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg (α := ℝ) m)]

end aux_sym_5167.AuxNs6225.aux_sym_170
