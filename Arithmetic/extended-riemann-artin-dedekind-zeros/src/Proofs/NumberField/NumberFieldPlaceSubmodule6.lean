module
public import Proofs.Matrix.MatrixIdealEnnreal2
public import Proofs.NumberField.NumberFieldIdealPrimeNe

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249

variable {L : Type} [Field L] [NumberField L] {P : Nat.Primes}

theorem prime_lem_3 (P : Nat.Primes) : Prime ((P : ℕ) : ℤ) :=
  Nat.prime_iff_prime_int.mp P.2

instance h_step_48116 (P : Nat.Primes) : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (prime_lem_3 P).irreducible

theorem ideal_iff_lem_13 (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime] :
    𝔔.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ↔ ((P : ℕ) : 𝓞 L) ∈ 𝔔 := by
  rw [Ideal.liesOver_span_iff ‹𝔔.IsPrime›.ne_top (prime_lem_3 P)]
  simp

theorem eq_of_ideal_lem_92 (hP : aux_sym_8606 L P) (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime]
    (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.ramificationIdx ℤ = 1 := by
  haveI : Algebra.IsUnramifiedAt ℤ 𝔔 :=
    (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) (prime_lem_3 P)).mp hP 𝔔 inferInstance
      (by simpa using h)
  exact Ideal.ramificationIdx_eq_one 𝔔 ℤ

theorem ideal_prod_eq_lem (hP : aux_sym_8606 L P) :
    Ideal.span {((P : ℕ) : 𝓞 L)} = ∏ 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L), 𝔔 := by
  have aux_sym_8036 : Ideal.span {((P : ℕ) : ℤ)} ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using (prime_lem_3 P).ne_zero
  have aux_sym_5060 := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) aux_sym_8036
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at aux_sym_5060
  rw [aux_sym_5060]
  refine Finset.prod_congr rfl fun 𝔔 h_step_45910 => ?_
  have h_step_49245 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using h_step_45910
  haveI := h_step_49245.1
  haveI := h_step_49245.2
  rw [eq_of_ideal_lem_92 hP 𝔔 ((ideal_iff_lem_13 𝔔).mp h_step_49245.2), pow_one]

theorem of_ideal_lem_101 (𝔔 : Ideal (𝓞 L)) [h_step_45910 : 𝔔.IsPrime] (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.IsMaximal :=
  h_step_45910.isMaximal fun hb => Nat.cast_ne_zero.mpr P.2.ne_zero (Ideal.mem_bot.mp (hb ▸ h))

theorem of_ideal_lem_79 (hP : aux_sym_8606 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_step_56202 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := by
  intro h2
  haveI : 𝔓.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) := (ideal_iff_lem_13 𝔓).mpr h_step_56202
  have aux_sym_8036 : Ideal.span {((P : ℕ) : ℤ)} ≠ ⊥ := by simpa using (prime_lem_3 P).ne_zero
  have he := Ideal.ramificationIdx'_eq_ramificationIdx (p := Ideal.span {((P : ℕ) : ℤ)}) (q := 𝔓) aux_sym_8036
  rw [eq_of_ideal_lem_92 hP 𝔓 h_step_56202] at he
  have aux_sym_5060 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) = Ideal.span {((P : ℕ) : 𝓞 L)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hle : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ 𝔓 := by
    rw [aux_sym_5060, Ideal.span_le, Set.singleton_subset_iff]
    exact h_step_56202
  have h_step_22545 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ 𝔓 ^ 2 := by
    rw [aux_sym_5060, Ideal.span_le, Set.singleton_subset_iff]
    exact h2
  exact (Ideal.ramificationIdx'_ne_one_iff hle).mpr h_step_22545 he

theorem ideal_mem_lem_15 (hP : aux_sym_8606 L P) (N : ℕ) (a : 𝓞 L)
    (ha : ∀ 𝔔 : Ideal (𝓞 L), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → a ∈ 𝔔 ^ N) :
    a ∈ Ideal.span {((P : ℕ) : 𝓞 L) ^ N} := by
  classical
  rw [← Ideal.span_singleton_pow, ideal_prod_eq_lem hP, ← Finset.prod_pow,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp only [Submodule.mem_iInf]
    intro 𝔔 h_step_45910
    have h_step_49245 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using h_step_45910
    haveI := h_step_49245.1
    exact ha 𝔔 h_step_49245.1 ((ideal_iff_lem_13 𝔔).mp h_step_49245.2)
  · intro 𝔔 h_step_45910 h_step_2084 h_step_49245 aux_sym_8036
    have h1 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using h_step_45910
    have h2 : h_step_2084 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using h_step_49245
    haveI := h1.1
    haveI := h2.1
    haveI := of_ideal_lem_101 𝔔 ((ideal_iff_lem_13 𝔔).mp h1.2)
    haveI := of_ideal_lem_101 h_step_2084 ((ideal_iff_lem_13 h_step_2084).mp h2.2)
    exact (Ideal.isCoprime_of_isMaximal aux_sym_8036).pow

theorem ideal_ne_lem_3 (hP : aux_sym_8606 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_step_56202 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ ε : ℕ → 𝓞 L, idealDef_36 P ε ∧ (∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N) ∧
      ∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N := by
  choose ε aux_sym_3785 hε0 using fun N => ideal_ne_of_prime_lem_2 (L := L) P.2 𝔓 h_step_56202 N
  refine ⟨ε, fun N => ⟨?_, ?_⟩, aux_sym_3785, hε0⟩
  · refine ideal_mem_lem_15 hP N _ fun 𝔔 h_step_45910 h_step_19225 => ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | aux_sym_8036
    · rw [show ε N * ε N - ε N = (ε N - 1) * ε N by ring]
      exact Ideal.mul_mem_right _ _ (aux_sym_3785 N)
    · rw [show ε N * ε N - ε N = ε N * (ε N - 1) by ring]
      exact Ideal.mul_mem_right _ _ (hε0 N 𝔔 h_step_45910 h_step_19225 aux_sym_8036)
  · refine ideal_mem_lem_15 hP N _ fun 𝔔 h_step_45910 h_step_19225 => ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | aux_sym_8036
    · rw [show ε (N + 1) - ε N = (ε (N + 1) - 1) - (ε N - 1) by ring]
      exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (aux_sym_3785 (N + 1))) (aux_sym_3785 N)
    · exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (hε0 (N + 1) 𝔔 h_step_45910 h_step_19225 aux_sym_8036))
        (hε0 N 𝔔 h_step_45910 h_step_19225 aux_sym_8036)

theorem aux_lem_16876 (hP : aux_sym_8606 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_step_56202 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ val : 𝓞 L → ℕ, (∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) ∧ val ((P : ℕ) : 𝓞 L) = 1 := by
  classical
  have hex : ∀ a : 𝓞 L, a ≠ 0 → ∃ n, a ∉ 𝔓 ^ (n + 1) := by
    intro a ha
    by_contra aux_sym_3246
    push_neg at aux_sym_3246
    apply ha
    have hmem : a ∈ ⨅ i : ℕ, 𝔓 ^ i := by
      rw [Submodule.mem_iInf]
      intro i
      cases i with
      | zero => simp
      | succ n => exact aux_sym_3246 n
    have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := 𝔓) ‹𝔓.IsPrime›.ne_top
    exact Ideal.mem_bot.mp (hbot ▸ hmem)
  have key : ∀ (a : 𝓞 L) (ha : a ≠ 0) (n : ℕ), a ∈ 𝔓 ^ n ↔ n ≤ Nat.find (hex a ha) := by
    intro a ha n
    constructor
    · intro hn
      by_contra hlt
      push_neg at hlt
      exact Nat.find_spec (hex a ha) (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hlt) hn)
    · intro hn
      cases n with
      | zero => simp
      | succ m => exact not_not.mp (Nat.find_min (hex a ha) (show m < Nat.find (hex a ha) by omega))
  have hP0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr P.2.ne_zero
  refine ⟨fun a => if ha : a ≠ 0 then Nat.find (hex a ha) else 0, fun a ha n => ?_, ?_⟩
  · dsimp only
    rw [dif_pos ha]
    exact key a ha n
  · dsimp only
    rw [dif_pos hP0]
    have h1 := (key _ hP0 1).mp (by simpa using h_step_56202)
    have h2 := mt (key _ hP0 2).mpr (of_ideal_lem_79 hP 𝔓 h_step_56202)
    omega

theorem card_lt_of_ideal_lem (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_step_56202 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    0 < aux_sym_504 L P 𝔓 ∧ Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ aux_sym_504 L P 𝔓 := by
  haveI : 𝔓.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) := (ideal_iff_lem_13 𝔓).mpr h_step_56202
  have hN := Ideal.natAbs_pow_inertiaDeg ((P : ℕ) : ℤ) 𝔓
  rw [Int.natAbs_natCast] at hN
  have hf : aux_sym_504 L P 𝔓 = 𝔓.inertiaDeg ℤ := by
    unfold aux_sym_504
    rw [← hN, Nat.log_pow P.2.one_lt]
  have hcard : Nat.card (𝓞 L ⧸ 𝔓) = Ideal.absNorm 𝔓 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact Ideal.inertiaDeg_pos 𝔓 ℤ
  · rw [hcard, hf, hN]

end aux_sym_9833.Field
