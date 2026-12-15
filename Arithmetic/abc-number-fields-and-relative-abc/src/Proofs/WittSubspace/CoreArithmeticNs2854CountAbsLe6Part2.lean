import Proofs.WittSubspace.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2854WittSubspaceNs18
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

private theorem matrix_exists_lem_86 {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : CoreArithmeticEvalNs φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have core_arithmetic_eq_lem_15176 : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [core_arithmetic_eq_lem_15176]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem sum_eq_of_matrix_lem_236 {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : IsCoreArithmeticPropPred62 φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [sum_eq_lem_32, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα

private theorem witt_subspace_prop_of_matrix_prime_lem_2 {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (WittSubspaceNs46 p)) (N : Matrix 𝒜 𝒜' (WittSubspaceNs46 p)) (h : IsFrame (M * N)) : IsFrame M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold IsFrame at h ⊢
  rw [key] at h
  exact h.of_comp _

private theorem witt_subspace_eq_of_matrix_lem {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have mvpoly_poly_coeff_eq_lem_106 := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at mvpoly_poly_coeff_eq_lem_106
  rw [← mvpoly_poly_coeff_eq_lem_106, h]
  simp

private def zmodMatrixDef (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom

private theorem surj_prop_of_matrix_lem_2 (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (zmodMatrixDef q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, witt_subspace_eq_of_matrix_lem h, Matrix.one_mulVec]

private theorem zmod_eq_of_matrix_lem_18 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    zmodMatrixDef q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [zmodMatrixDef, Matrix.mulVec, dotProduct]

private theorem sum_zmod_eq_of_matrix_lem_2 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : zmodMatrixDef q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [zmodMatrixDef, Matrix.mulVec, dotProduct]

private theorem matrix_eq_lem_1898 {A : ConvexMeasureReductionNs} (P : A.CoreArithmeticInjNs2) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.CoreArithmeticNs16} {w' : σ → 𝒜' → A.CoreArithmeticNs16} (h : IsCoreArithmeticPropPred62 φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → WittSubspaceNs46 P.1) := by
  ext α l'
  simp [Matrix.mul_apply, sum_eq_of_matrix_lem_236 h hL α l', map_sum]

theorem witt_subspace_eq_lem_726 : IsCoreArithmeticEqPred912 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_hyp_54046, -, -, -, -, -, -, zmodZmodDef_144, h_step_hyp_61964, h_step_hyp_46282, -, -, h_step_hyp_22036,
    h_step_hyp_38768, -, h_step_hyp_34918, -, -, -, -⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have h_step_hyp_26672 : ∀ (g : SchemesCurvesNs400) (x : A.M.F), A.primeDef_126 P (g • x) = g • A.primeDef_126 P x :=
    fun g x => ConvexMeasureReductionNs.convex_measure_eq_lem_7158 P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (h_step_hyp_34918 _ Z E p' p hE hp')
    have h2 : dist (A.primeDef_126 P y') (A.primeDef_126 P y) ≤ dist y' y := by
      simpa using (ConvexMeasureReductionNs.convex_measure_le_lem_2554 P).dist_le_mul y' y
    linarith [dist_triangle (A.primeDef_126 P y') (A.primeDef_126 P y) (S.IsConvexMeasureExistsPred2 w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.primeDef_126 P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.primeDef_126 P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [ConvexMeasureReductionNs.convex_measure_eq_lem_6320, hc.IsAbsExistsPred204.smul _ _ _ _ hE.1 hF, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.primeDef_126 P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.primeDef_126 P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.primeDef_126 P (y ⊞₂ y')) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.IsAbsExistsPred204.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := convex_measure_eq_lem_7224 (A.primeDef_126 P y) (A.primeDef_126 P y') u v
    linarith [dist_triangle (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y') (u ⊞₂ v)]
  · intro 𝒜' _ _ Z' φ w' g p' IsConvexMeasureExistsPred82 hoff analyticMatrixDef
    obtain ⟨L, R, h_le_hyp_10214, hL⟩ := matrix_exists_lem_86 analyticMatrixDef.1
    have hW := matrix_eq_lem_1898 P analyticMatrixDef hL
    have hF' : ConvexMeasureNs2250 P w' := by
      refine witt_subspace_prop_of_matrix_prime_lem_2 _ (R.map (Int.cast : ℤ → WittSubspaceNs46 P.1)) ?_
      rw [hW, Matrix.mul_assoc, witt_subspace_eq_of_matrix_lem h_le_hyp_10214, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' h_exp_le_hyp_114 => ?_⟩
    have hq : ∀ ω, zmodMatrixDef _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (matrix_linear_exists_lem_20 φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [zmod_eq_of_matrix_lem_18]
      ext β
      simp [matrix_linear_exists_lem_20, hL]
    have h1 := h_step_hyp_46282 _ Z' E' (p - p') (matrix_linear_exists_lem_20 φ Z') (zmodMatrixDef _ L) h_exp_le_hyp_114 (surj_prop_of_matrix_lem_2 _ h_le_hyp_10214) hq
    have h2 := zmodZmodDef_144 _ _ _ _ _ _ h1 (h_step_hyp_38768 _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := h_step_hyp_61964 _ _ _ _ h2 (fun α => (IsConvexMeasureExistsPred82 α).convex_measure_eq_lem_1760 g) g⁻¹
    have h_step_hyp_33202 : convexMeasureDef_90 g⁻¹ (convexMeasureDef_90 g Z) = Z := by
      rw [← h_step_hyp_54046, inv_mul_cancel]
      rfl
    rw [h_step_hyp_33202] at h3
    have h4 : dist (A.primeDef_126 P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => zmodMatrixDef _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact sum_zmod_eq_of_matrix_lem_2 _ L _ α
    have h_step_hyp_16948 : (fun α => MatrixLinearNs370.convex_measure_eq_lem_1760 g (MatrixLinearNs370.convex_measure_eq_lem_1760 g⁻¹
        (fun ω => zmodMatrixDef ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => zmodMatrixDef _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => zmodMatrixDef ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : MatrixLinearNs370.MatrixLinearNs1134 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [sum_zmod_eq_of_matrix_lem_2] using h1.1
    change dist (A.primeDef_126 P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.IsAbsExistsPred204.pull E' L _ a h_exp_le_hyp_114.1 hU hF, ← hΦ, ← h_step_hyp_16948, ← hc.IsAbsExistsPred204.zmod_eq_lem_226 _ _ a g h3.1 hF,
      h_step_hyp_26672, _root_.dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' IsConvexMeasureExistsPred82 ⟨E₀, h_step_hyp_40588⟩ hoff analyticMatrixDef hs
    obtain ⟨L, R, h_le_hyp_10214, hL⟩ := matrix_exists_lem_86 analyticMatrixDef.1
    have hW := matrix_eq_lem_1898 P analyticMatrixDef hL
    have hF' : ConvexMeasureNs2250 P w' := witt_subspace_prop_of_matrix_prime_lem_2 _ (L.map (Int.cast : ℤ → WittSubspaceNs46 P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' h_exp_le_hyp_114 => ?_⟩
    have hq : ∀ ω, zmodMatrixDef _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (matrix_linear_exists_lem_20 φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [zmod_eq_of_matrix_lem_18]
      ext β
      simp [matrix_linear_exists_lem_20, hL]
    have h1 := h_step_hyp_46282 _ Z E₀ p (matrix_linear_exists_lem_20 φ Z) (zmodMatrixDef _ L) h_step_hyp_40588 (surj_prop_of_matrix_lem_2 _ h_le_hyp_10214) hq
    have h2 := h_step_hyp_61964 _ _ _ _ h1 (fun β => (MatrixLinearNs370.Loc.coreArithmeticDef_34 IsConvexMeasureExistsPred82).comp fun v => φ v β) g
    have h3 := zmodZmodDef_144 _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => zmodMatrixDef _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact sum_zmod_eq_of_matrix_lem_2 _ L _ α
    have hU : MatrixLinearNs370.MatrixLinearNs1134 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [sum_zmod_eq_of_matrix_lem_2] using h1.1
    have h_eq_hyp_6100 : dist (A.primeDef_126 P (g • y))
        (S.ξ P.1 (fun α => MatrixLinearNs370.convex_measure_eq_lem_1760 g fun ω => zmodMatrixDef _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.IsAbsExistsPred204.zmod_eq_lem_226 _ _ a g h1.1 hF', hΦ, hc.IsAbsExistsPred204.pull E₀ L _ a h_step_hyp_40588.1 hU hF', ← hW, h_step_hyp_26672,
        _root_.dist_smul]
      exact hR E₀ h_step_hyp_40588
    have absDef_164 := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 h_exp_le_hyp_114.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg h_exp_le_hyp_114.2
    have diff_on_diff_exists_lem_8 : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.artinGaloisDef_1300 := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(MatrixLinearNs370.H fun ω =>
        MatrixLinearNs370.convex_measure_eq_lem_1760 g (fun ω => zmodMatrixDef _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.artinGaloisDef_1300)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := h_step_hyp_22036 _ Z' _ E' (p + p') p'' h3 h_exp_le_hyp_114 hs α
      have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have h_mem_hyp_2252 := absDef_164.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.primeDef_126 P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add h_eq_hyp_6100 h_mem_hyp_2252
      _ = _ := by
        rw [CoreArithmeticNs106.coreArithmeticDef_620]
        ring

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end
