import Proofs.General.AuxLemmas118
import Proofs.General.CardLe7

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 NumberField

section Count
variable {F : Type} [Field F] [NumberField F]

private def aux_sym_124 (B : Finset (Pair F)) (P : Nat.Primes) : Finset (𝓞 F →+* AuxNs265 P) :=
  B.preimage (fun τ : 𝓞 F →+* AuxNs265 P => (⟨P, τ⟩ : Pair F)) fun _ _ _ _ h => by simpa using h

omit [NumberField F] in
private theorem aux_iff_lem_755 {B : Finset (Pair F)} {P : Nat.Primes} {τ : 𝓞 F →+* AuxNs265 P} :
    τ ∈ aux_sym_124 B P ↔ (⟨P, τ⟩ : Pair F) ∈ B :=
  Finset.mem_preimage

omit [NumberField F] in
private theorem card_lem_101 (B : Finset (Pair F)) (P : Nat.Primes) :
    (aux_sym_124 B P).card = (B.filter fun x => x.1 = P).card := by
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
private theorem log_card_le_of_finset_lem_2 (B : Finset (Pair F)) (w : Nat.Primes → ℝ)
    (hw : ∀ P, ((aux_sym_124 B P).card : ℝ) ≤ w P) :
    (B.card : ℝ) * (1 / 2) ≤ ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
  classical
  rw [Finset.card_eq_sum_card_image Sigma.fst B, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [← card_lem_101]
  have aux_sym_5417 := aux_sym_4249.AuxNs1028.AuxNs6862.log_le_lem_324 P.2
  calc ((aux_sym_124 B P).card : ℝ) * (1 / 2) ≤ (aux_sym_124 B P).card * Real.log (P : ℕ) :=
        mul_le_mul_of_nonneg_left aux_sym_5417 (Nat.cast_nonneg _)
    _ ≤ w P * Real.log (P : ℕ) := mul_le_mul_of_nonneg_right (hw P) (by linarith)

private theorem log_eq_lem_77 {m : ℤ} (hm : m ≠ 0) : aux_sym_5167.aux_sym_17 m = Real.log (m.natAbs : ℝ) := by
  rw [aux_sym_5167.aux_sym_17, Nat.cast_natAbs, Int.cast_abs, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

private theorem aux_eq_lem_15958 {m : ℤ} (hm : m ≠ 0) (G : ℕ) : aux_sym_5167.aux_sym_17 (m ^ G) = G * aux_sym_5167.aux_sym_17 m := by
  rw [log_eq_lem_77 (pow_ne_zero G hm), log_eq_lem_77 hm, Int.natAbs_pow, Nat.cast_pow,
    Real.log_pow]

private theorem aux_eq_lem_13016 (P : Nat.Primes) (m : ℤ) (G : ℕ) :
    padicValInt P (m ^ G) = G * padicValInt P m := by
  have := Fact.mk P.2
  simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]

private def auxDef_11860 : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), Subtype.coe_injective⟩

private theorem log_sum_le_of_finset_lem_38 {m : ℤ} (hm : m ≠ 0) (s : Finset Nat.Primes) :
    ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ) ≤ aux_sym_5167.aux_sym_17 m := by
  classical
  set h : ℕ → ℝ := fun p => (m.natAbs.factorization p : ℝ) * Real.log p with h_def
  have hnn : ∀ p, 0 ≤ h p := fun p => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [log_eq_lem_77 hm]
  calc ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ)
        = ∑ p ∈ s.map auxDef_11860, h p := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun P _ => ?_
        change _ = (m.natAbs.factorization (P : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ)
        rw [Nat.factorization_def _ P.2]
        rfl
    _ = ∑ p ∈ (s.map auxDef_11860).filter (· ∈ m.natAbs.primeFactors), h p := by
        refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        intro h0
        exact hp (by simp [h_def, h0])
    _ ≤ ∑ p ∈ m.natAbs.primeFactors, h p :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2)
          fun p _ _ => hnn p
    _ = Real.log (m.natAbs : ℝ) := by
        rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private theorem finrank_norm_lem (a : 𝓞 F) (ha : a ≠ 0) :
    aux_sym_2669 (fun P => (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) (aux_sym_4393 a) := by
  refine ⟨fun P => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun s => ?_⟩
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  calc ∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F * Real.log (P : ℕ)
        = (∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) * Real.log (P : ℕ)) /
            Module.finrank ℚ F := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    _ ≤ aux_sym_5167.aux_sym_17 (Algebra.norm ℤ a) / Module.finrank ℚ F :=
        div_le_div_of_nonneg_right (log_sum_le_of_finset_lem_38 hN s) (Nat.cast_nonneg _)
    _ = aux_sym_4393 a := rfl

end Count

section Window
variable {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n)

private theorem aux_lt_lem_15 (A : AuxStruct6) : 0 < A.dim := zero_lt_one.trans_le A.aux_sym_10455

private theorem card_le_of_finset_lem_46 (B : Finset A.aux_sym_7730) (w : Nat.Primes → ℝ) {X : ℝ} (hX : aux_sym_2669 w X)
    (hw : ∀ P, ((aux_sym_124 B P).card : ℝ) ≤ A.dim * w P) : (B.card : ℝ) ≤ 2 * X * A.dim := by
  have h := log_card_le_of_finset_lem_2 B (fun P => A.dim * w P) hw
  have hs := hX.2 (B.image Sigma.fst)
  have e : ∑ P ∈ B.image Sigma.fst, A.dim * w P * Real.log (P : ℕ) =
      A.dim * ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  nlinarith [mul_le_mul_of_nonneg_left hs (aux_lt_lem_15 A).le]

private theorem aux_lem_15584 {m m' : ℝ} {q q' : A.aux_sym_7730 → Prop} (h : S.AuxNs6603 m q) (hm : m ≤ m')
    (hq : ∀ P ∈ S.W, q P → q' P) : S.AuxNs6603 m' q' := by
  obtain ⟨B, hB, h_step_40234⟩ := h
  exact ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (aux_lt_lem_15 A).le),
    fun P hP h_step_55255 => hq P hP (h_step_40234 P hP h_step_55255)⟩

private theorem aux_le_lem_3122 {f : A.aux_sym_7730 → ℝ} {g : Nat.Primes → ℝ} {X ε : ℝ} (hf : A.AuxNs1162 f g)
    (hg : aux_sym_2669 g X) (hε : 0 < ε) : S.AuxNs6603 (2 * X / ε) fun P => f P ≤ ε := by
  classical
  refine ⟨S.W.filter fun P => ε < f P, ?_,
    fun P hP h_step_55255 => not_lt.1 fun h => h_step_55255 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  have hX : aux_sym_2669 (fun P => g P / ε) (X / ε) := by
    refine ⟨fun P => div_nonneg (hg.1 P) hε.le, fun s => ?_⟩
    calc ∑ P ∈ s, g P / ε * Real.log (P : ℕ) = (∑ P ∈ s, g P * Real.log (P : ℕ)) / ε := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
      _ ≤ X / ε := div_le_div_of_nonneg_right (hg.2 s) hε.le
  have hw : ∀ P, ((aux_sym_124 (S.W.filter fun P => ε < f P) P).card : ℝ) ≤ A.dim * (g P / ε) := by
    intro P
    rw [mul_div_assoc', le_div_iff₀ hε]
    calc _ = (aux_sym_124 (S.W.filter fun P => ε < f P) P).card • ε := (nsmul_eq_mul _ _).symm
      _ ≤ ∑ τ ∈ aux_sym_124 (S.W.filter fun P => ε < f P) P, f ⟨P, τ⟩ :=
          Finset.card_nsmul_le_sum _ _ _ fun τ hτ => (Finset.mem_filter.1 (aux_iff_lem_755.1 hτ)).2.le
      _ ≤ A.dim * g P := hf.2 P _
  exact (card_le_of_finset_lem_46 _ _ hX hw).trans_eq (by ring)

private theorem aux_le_lem_7625 (pc : AuxNs2340) {g : Nat.Primes → ℝ} {X ε : ℝ} (hg : aux_sym_2669 g X)
    (hε : 0 < ε) :
    S.AuxNs6603 (2 * X / ε) fun P => g P.1 ≤ ε := by
  refine aux_le_lem_3122 S (f := fun P => g P.1) ⟨fun P => hg.1 P.1, fun P s => ?_⟩ hg hε
  change ∑ h_step_19962 ∈ s, g P ≤ A.dim * g P
  rw [Finset.sum_const, nsmul_eq_mul]
  have hs : (s.card : ℝ) ≤ A.dim := by
    unfold AuxStruct6.dim
    exact_mod_cast (pc A.F).1 P s
  exact mul_le_mul_of_nonneg_right hs (hg.1 P)

end Window

theorem aux_lem_15760 : auxDef_10012 := by
  intro pc A n S
  classical
  refine
    { mono := fun h hm hq => aux_lem_15584 S h hm hq
      and := fun {m m' q q'} h h' => ?_
      all := fun {ι} s m r h => ?_
      aux_sym_7923 := fun {m q} h hm => ?_
      of_forall := fun {q} h => ⟨∅, by simp, fun P hP _ => h P hP⟩
      fld_937 := fun hf hg hε => aux_le_lem_3122 S hf hg hε
      of_prime := fun hg hε => aux_le_lem_7625 S pc hg hε
      unit := fun u X hu hX => ?_
      ne := fun q => ?_
      depth := fun M X hM hX => ?_ }
  · obtain ⟨B, hB, hq⟩ := h
    obtain ⟨B', hB', hq'⟩ := h'
    refine ⟨B ∪ B', ?_, fun P hP h_step_55255 => ?_⟩
    · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
        exact_mod_cast Finset.card_union_le B B'
      linarith
    · rw [Finset.mem_union, not_or] at h_step_55255
      exact ⟨hq P hP h_step_55255.1, hq' P hP h_step_55255.2⟩
  · have h' : ∀ i ∈ s, ∃ B : Finset A.aux_sym_7730, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
    choose! B hB hr using h'
    refine ⟨s.biUnion B, ?_, fun P hP h_step_55255 i hi =>
      hr i hi P hP fun hPi => h_step_55255 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
    calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i ∈ s, m * A.dim := Finset.sum_le_sum hB
      _ = s.card * m * A.dim := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · obtain ⟨B, hB, hq⟩ := h
    have hm' : m * A.dim < S.W.card := by
      have h1 := hm
      unfold AuxNs218.card at h1
      rwa [lt_div_iff₀ (aux_lt_lem_15 A)] at h1
    have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm'
    obtain ⟨P, h_step_42658, h_step_55255⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨P, h_step_42658, hq P h_step_42658 h_step_55255⟩
  · refine ⟨S.W.filter fun P => ¬ IsUnit (P.2 u), ?_,
      fun P hP h_step_55255 => not_not.1 fun h => h_step_55255 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
    have hw : ∀ P, ((aux_sym_124 (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
        A.dim * ((padicValInt P (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F) := by
      intro P
      have hc : ((aux_sym_124 (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
          (padicValInt P (Algebra.norm ℤ u) : ℝ) := by
        exact_mod_cast (pc A.F).2.2 P u _ hu fun τ hτ => (Finset.mem_filter.1 (aux_iff_lem_755.1 hτ)).2
      refine hc.trans_eq ?_
      have hd : (Module.finrank ℚ A.F : ℝ) ≠ 0 := (aux_lt_lem_15 A).ne'
      unfold AuxStruct6.dim
      field_simp
    have hL := finrank_norm_lem u hu
    exact card_le_of_finset_lem_46 _ _ ⟨hL.1, fun s => (hL.2 s).trans hX⟩ hw
  · have hc : ((S.W.filter fun P => P.1 = q).card : ℝ) ≤ A.dim := by
      have e := card_lem_101 (S.W.filter fun P => P.1 = q) q
      rw [Finset.filter_true_of_mem fun x hx => (Finset.mem_filter.1 hx).2] at e
      rw [← e]
      unfold AuxStruct6.dim
      exact_mod_cast (pc A.F).1 q _
    exact ⟨S.W.filter fun P => P.1 = q, by rwa [one_mul],
      fun P hP h_step_55255 h => h_step_55255 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  · have hL := finrank_norm_lem M hM
    have hNM : Algebra.norm ℤ M ≠ 0 := Algebra.norm_ne_zero_iff.2 hM
    refine aux_lem_15584 S (aux_le_lem_7625 S pc hL one_pos) (by rw [div_one]; linarith)
      fun P hP hg u G hu => ?_
    have := Fact.mk P.1.2
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hM (zero_dvd_iff.1 hu)
    have h_step_3933 : Algebra.norm ℤ u ≠ 0 := Algebra.norm_ne_zero_iff.2 hu0
    have aux_sym_5406 : aux_sym_4393 (u ^ G) = G * aux_sym_4393 u := by
      simp only [aux_sym_4393, map_pow, aux_eq_lem_15958 h_step_3933]
      ring
    refine ⟨aux_sym_5406, ?_⟩
    have aux_sym_6589 : padicValInt P.1 (Algebra.norm ℤ u) ≤ padicValInt P.1 (Algebra.norm ℤ M) :=
      ((padicValInt_dvd_iff _ _).1
        ((padicValInt_dvd _).trans (map_dvd (Algebra.norm ℤ) hu))).resolve_left hNM
    have hd : (0 : ℝ) < Module.finrank ℚ A.F := aux_lt_lem_15 A
    have hle : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F ≤ 1 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast aux_sym_6589) hd.le).trans hg
    have aux_sym_5417 : Real.log (P.1 : ℕ) ≤ S.aux_sym_8911 := (S.hP P hP).2
    have h_step_46413 : 0 ≤ Real.log (P.1 : ℕ) := Real.log_natCast_nonneg _
    have key : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) ≤ S.aux_sym_8911 :=
      (mul_le_of_le_one_left h_step_46413 hle).trans aux_sym_5417
    rw [numberFieldFinrankNormDef_9, aux_sym_5406, map_pow, aux_eq_lem_13016]
    push_cast
    have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have e : (G : ℝ) * (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) = G * ((padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
          Real.log (P.1 : ℕ)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left key hG]

end aux_sym_5167.aux_sym_10058.AuxNs4887
