import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville NumberField

section Count
variable {F : Type} [Field F] [NumberField F]

private def abs_le_lem_6 (B : Finset (Pair F)) (P : Nat.Primes) : Finset (𝓞 F →+* WittSubspaceNs46 P) :=
  B.preimage (fun τ : 𝓞 F →+* WittSubspaceNs46 P => (⟨P, τ⟩ : Pair F)) fun _ _ _ _ h => by simpa using h

omit [NumberField F] in
private theorem sum_iff_lem_32 {B : Finset (Pair F)} {P : Nat.Primes} {τ : 𝓞 F →+* WittSubspaceNs46 P} :
    τ ∈ abs_le_lem_6 B P ↔ (⟨P, τ⟩ : Pair F) ∈ B :=
  Finset.mem_preimage

omit [NumberField F] in
private theorem card_eq_of_prime_lem_4 (B : Finset (Pair F)) (P : Nat.Primes) :
    (abs_le_lem_6 B P).card = (B.filter fun x => x.1 = P).card := by
  classical
  refine (Finset.card_preimage _ _ _).trans
    (congrArg Finset.card (Finset.filter_congr fun x _ => ?_))
  constructor
  · rintro ⟨τ, rfl⟩
    rfl
  · obtain ⟨Q, τ⟩ := x
    rintro (rfl : Q = P)
    exact ⟨τ, rfl⟩

omit [NumberField F] in
private theorem log_card_le_of_prime_lem (B : Finset (Pair F)) (w : Nat.Primes → ℝ)
    (hw : ∀ P, ((abs_le_lem_6 B P).card : ℝ) ≤ w P) :
    (B.card : ℝ) * (1 / 2) ≤ ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
  classical
  rw [Finset.card_eq_sum_card_image Sigma.fst B, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [← card_eq_of_prime_lem_4]
  have diff_on_diff_exists_lem_8 := PlacedTensorLiouville.Heights.CoreArithmeticNs3990.log_le_of_prime_lem_18 P.2
  calc ((abs_le_lem_6 B P).card : ℝ) * (1 / 2) ≤ (abs_le_lem_6 B P).card * Real.log (P : ℕ) :=
        mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg _)
    _ ≤ w P * Real.log (P : ℕ) := mul_le_mul_of_nonneg_right (hw P) (by linarith)

private theorem log_le_lem_1218 {m : ℤ} (hm : m ≠ 0) : Arithmetic2.artinGaloisDef m = Real.log (m.natAbs : ℝ) := by
  rw [Arithmetic2.artinGaloisDef, Nat.cast_natAbs, Int.cast_abs, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

private theorem abs_le_lem_2358 {m : ℤ} (hm : m ≠ 0) (G : ℕ) : Arithmetic2.artinGaloisDef (m ^ G) = G * Arithmetic2.artinGaloisDef m := by
  rw [log_le_lem_1218 (pow_ne_zero G hm), log_le_lem_1218 hm, Int.natAbs_pow, Nat.cast_pow,
    Real.log_pow]

private theorem padic_val_eq_lem_28 (P : Nat.Primes) (m : ℤ) (G : ℕ) :
    padicValInt P (m ^ G) = G * padicValInt P m := by
  have := Fact.mk P.2
  simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]

private def IsPadicValLogPrimeNeZeroPred2 : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), Subtype.coe_injective⟩

private theorem padic_val_log_le_of_prime_lem_8 {m : ℤ} (hm : m ≠ 0) (s : Finset Nat.Primes) :
    ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ) ≤ Arithmetic2.artinGaloisDef m := by
  classical
  set h : ℕ → ℝ := fun p => (m.natAbs.factorization p : ℝ) * Real.log p with h_def
  have hnn : ∀ p, 0 ≤ h p := fun p => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [log_le_lem_1218 hm]
  calc ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ)
        = ∑ p ∈ s.map IsPadicValLogPrimeNeZeroPred2, h p := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun P _ => ?_
        change _ = (m.natAbs.factorization (P : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ)
        rw [Nat.factorization_def _ P.2]
        rfl
    _ = ∑ p ∈ (s.map IsPadicValLogPrimeNeZeroPred2).filter (· ∈ m.natAbs.primeFactors), h p := by
        refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        intro h0
        exact hp (by simp [h_def, h0])
    _ ≤ ∑ p ∈ m.natAbs.primeFactors, h p :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2)
          fun p _ _ => hnn p
    _ = Real.log (m.natAbs : ℝ) := by
        rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private theorem padic_val_finrank_eq_lem (a : 𝓞 F) (ha : a ≠ 0) :
    IsPadicValLogPrimeLePred (fun P => (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) (logNorm a) := by
  refine ⟨fun P => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun s => ?_⟩
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  calc ∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F * Real.log (P : ℕ)
        = (∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) * Real.log (P : ℕ)) /
            Module.finrank ℚ F := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    _ ≤ Arithmetic2.artinGaloisDef (Algebra.norm ℤ a) / Module.finrank ℚ F :=
        div_le_div_of_nonneg_right (padic_val_log_le_of_prime_lem_8 hN s) (Nat.cast_nonneg _)
    _ = logNorm a := rfl

end Count

section Window
variable {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n)

private theorem prime_card_le_lem (A : ConvexMeasureReductionNs) : 0 < A.dim := zero_lt_one.trans_le A.finrank_le_lem_336

private theorem card_le_of_prime_lem_18 (B : Finset A.CoreArithmeticInjNs2) (w : Nat.Primes → ℝ) {X : ℝ} (hX : IsPadicValLogPrimeLePred w X)
    (hw : ∀ P, ((abs_le_lem_6 B P).card : ℝ) ≤ A.dim * w P) : (B.card : ℝ) ≤ 2 * X * A.dim := by
  have h := log_card_le_of_prime_lem B (fun P => A.dim * w P) hw
  have hs := hX.2 (B.image Sigma.fst)
  have e : ∑ P ∈ B.image Sigma.fst, A.dim * w P * Real.log (P : ℕ) =
      A.dim * ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  nlinarith [mul_le_mul_of_nonneg_left hs (prime_card_le_lem A).le]

private theorem witt_subspace_prop_lem_466 {m m' : ℝ} {q q' : A.CoreArithmeticInjNs2 → Prop} (h : S.ConvexMeasureNs2124 m q) (hm : m ≤ m')
    (hq : ∀ P ∈ S.W, q P → q' P) : S.ConvexMeasureNs2124 m' q' := by
  obtain ⟨B, hB, h_step_hyp_45578⟩ := h
  exact ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (prime_card_le_lem A).le),
    fun P hP h_le_hyp_15198 => hq P hP (h_step_hyp_45578 P hP h_le_hyp_15198)⟩

private theorem witt_subspace_le_of_prime_lem_6 {f : A.CoreArithmeticInjNs2 → ℝ} {g : Nat.Primes → ℝ} {X ε : ℝ} (hf : A.Below f g)
    (hg : IsPadicValLogPrimeLePred g X) (hε : 0 < ε) : S.ConvexMeasureNs2124 (2 * X / ε) fun P => f P ≤ ε := by
  classical
  refine ⟨S.W.filter fun P => ε < f P, ?_,
    fun P hP h_le_hyp_15198 => not_lt.1 fun h => h_le_hyp_15198 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  have hX : IsPadicValLogPrimeLePred (fun P => g P / ε) (X / ε) := by
    refine ⟨fun P => div_nonneg (hg.1 P) hε.le, fun s => ?_⟩
    calc ∑ P ∈ s, g P / ε * Real.log (P : ℕ) = (∑ P ∈ s, g P * Real.log (P : ℕ)) / ε := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
      _ ≤ X / ε := div_le_div_of_nonneg_right (hg.2 s) hε.le
  have hw : ∀ P, ((abs_le_lem_6 (S.W.filter fun P => ε < f P) P).card : ℝ) ≤ A.dim * (g P / ε) := by
    intro P
    rw [mul_div_assoc', le_div_iff₀ hε]
    calc _ = (abs_le_lem_6 (S.W.filter fun P => ε < f P) P).card • ε := (nsmul_eq_mul _ _).symm
      _ ≤ ∑ τ ∈ abs_le_lem_6 (S.W.filter fun P => ε < f P) P, f ⟨P, τ⟩ :=
          Finset.card_nsmul_le_sum _ _ _ fun τ hτ => (Finset.mem_filter.1 (sum_iff_lem_32.1 hτ)).2.le
      _ ≤ A.dim * g P := hf.2 P _
  exact (card_le_of_prime_lem_18 _ _ hX hw).trans_eq (by ring)

private theorem witt_subspace_le_of_prime_lem_40 (pc : ArtinGaloisNs1008) {g : Nat.Primes → ℝ} {X ε : ℝ} (hg : IsPadicValLogPrimeLePred g X)
    (hε : 0 < ε) :
    S.ConvexMeasureNs2124 (2 * X / ε) fun P => g P.1 ≤ ε := by
  refine witt_subspace_le_of_prime_lem_6 S (f := fun P => g P.1) ⟨fun P => hg.1 P.1, fun P s => ?_⟩ hg hε
  change ∑ h_step_hyp_22570 ∈ s, g P ≤ A.dim * g P
  rw [Finset.sum_const, nsmul_eq_mul]
  have hs : (s.card : ℝ) ≤ A.dim := by
    unfold ConvexMeasureReductionNs.dim
    exact_mod_cast (pc A.F).1 P s
  exact mul_le_mul_of_nonneg_right hs (hg.1 P)

end Window

theorem witt_subspace_eq_lem_1690 : IsCoreArithmeticEqPred2106 := by
  intro pc A n S
  classical
  refine
    { mono := fun h hm hq => witt_subspace_prop_lem_466 S h hm hq
      and := fun {m m' q q'} h h' => ?_
      all := fun {ι} s m r h => ?_
      card_exists_fld := fun {m q} h hm => ?_
      of_forall := fun {q} h => ⟨∅, by simp, fun P hP _ => h P hP⟩
      prop_fld_698 := fun hf hg hε => witt_subspace_le_of_prime_lem_6 S hf hg hε
      of_prime := fun hg hε => witt_subspace_le_of_prime_lem_40 S pc hg hε
      unit := fun u X hu hX => ?_
      ne := fun q => ?_
      depth := fun M X hM hX => ?_ }
  · obtain ⟨B, hB, hq⟩ := h
    obtain ⟨B', hB', hq'⟩ := h'
    refine ⟨B ∪ B', ?_, fun P hP h_le_hyp_15198 => ?_⟩
    · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
        exact_mod_cast Finset.card_union_le B B'
      linarith
    · rw [Finset.mem_union, not_or] at h_le_hyp_15198
      exact ⟨hq P hP h_le_hyp_15198.1, hq' P hP h_le_hyp_15198.2⟩
  · have h' : ∀ i ∈ s, ∃ B : Finset A.CoreArithmeticInjNs2, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
    choose! B hB hr using h'
    refine ⟨s.biUnion B, ?_, fun P hP h_le_hyp_15198 i hi =>
      hr i hi P hP fun hPi => h_le_hyp_15198 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
    calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i ∈ s, m * A.dim := Finset.sum_le_sum hB
      _ = s.card * m * A.dim := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · obtain ⟨B, hB, hq⟩ := h
    have hm' : m * A.dim < S.W.card := by
      have h1 := hm
      unfold CoreArithmeticNs106.card at h1
      rwa [lt_div_iff₀ (prime_card_le_lem A)] at h1
    have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm'
    obtain ⟨P, h_step_hyp_48220, h_le_hyp_15198⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨P, h_step_hyp_48220, hq P h_step_hyp_48220 h_le_hyp_15198⟩
  · refine ⟨S.W.filter fun P => ¬ IsUnit (P.2 u), ?_,
      fun P hP h_le_hyp_15198 => not_not.1 fun h => h_le_hyp_15198 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
    have hw : ∀ P, ((abs_le_lem_6 (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
        A.dim * ((padicValInt P (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F) := by
      intro P
      have hc : ((abs_le_lem_6 (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
          (padicValInt P (Algebra.norm ℤ u) : ℝ) := by
        exact_mod_cast (pc A.F).2.2 P u _ hu fun τ hτ => (Finset.mem_filter.1 (sum_iff_lem_32.1 hτ)).2
      refine hc.trans_eq ?_
      have hd : (Module.finrank ℚ A.F : ℝ) ≠ 0 := (prime_card_le_lem A).ne'
      unfold ConvexMeasureReductionNs.dim
      field_simp
    have hL := padic_val_finrank_eq_lem u hu
    exact card_le_of_prime_lem_18 _ _ ⟨hL.1, fun s => (hL.2 s).trans hX⟩ hw
  · have hc : ((S.W.filter fun P => P.1 = q).card : ℝ) ≤ A.dim := by
      have e := card_eq_of_prime_lem_4 (S.W.filter fun P => P.1 = q) q
      rw [Finset.filter_true_of_mem fun x hx => (Finset.mem_filter.1 hx).2] at e
      rw [← e]
      unfold ConvexMeasureReductionNs.dim
      exact_mod_cast (pc A.F).1 q _
    exact ⟨S.W.filter fun P => P.1 = q, by rwa [one_mul],
      fun P hP h_le_hyp_15198 h => h_le_hyp_15198 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  · have hL := padic_val_finrank_eq_lem M hM
    have hNM : Algebra.norm ℤ M ≠ 0 := Algebra.norm_ne_zero_iff.2 hM
    refine witt_subspace_prop_lem_466 S (witt_subspace_le_of_prime_lem_40 S pc hL one_pos) (by rw [div_one]; linarith)
      fun P hP hg u G hu => ?_
    have := Fact.mk P.1.2
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hM (zero_dvd_iff.1 hu)
    have h_le_hyp_1094 : Algebra.norm ℤ u ≠ 0 := Algebra.norm_ne_zero_iff.2 hu0
    have deriv_coeff_nat_deg_le_lem_6 : logNorm (u ^ G) = G * logNorm u := by
      simp only [logNorm, map_pow, abs_le_lem_2358 h_le_hyp_1094]
      ring
    refine ⟨deriv_coeff_nat_deg_le_lem_6, ?_⟩
    have core_arithmetic_eq_lem_15176 : padicValInt P.1 (Algebra.norm ℤ u) ≤ padicValInt P.1 (Algebra.norm ℤ M) :=
      ((padicValInt_dvd_iff _ _).1
        ((padicValInt_dvd _).trans (map_dvd (Algebra.norm ℤ) hu))).resolve_left hNM
    have hd : (0 : ℝ) < Module.finrank ℚ A.F := prime_card_le_lem A
    have hle : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F ≤ 1 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast core_arithmetic_eq_lem_15176) hd.le).trans hg
    have diff_on_diff_exists_lem_8 : Real.log (P.1 : ℕ) ≤ S.artinGaloisDef_1300 := (S.hP P hP).2
    have h_log_le_hyp_998 : 0 ≤ Real.log (P.1 : ℕ) := Real.log_natCast_nonneg _
    have key : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) ≤ S.artinGaloisDef_1300 :=
      (mul_le_of_le_one_left h_log_le_hyp_998 hle).trans diff_on_diff_exists_lem_8
    rw [padicValFinrankLogDef, deriv_coeff_nat_deg_le_lem_6, map_pow, padic_val_eq_lem_28]
    push_cast
    have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have e : (G : ℝ) * (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) = G * ((padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
          Real.log (P.1 : ℕ)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left key hG]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
