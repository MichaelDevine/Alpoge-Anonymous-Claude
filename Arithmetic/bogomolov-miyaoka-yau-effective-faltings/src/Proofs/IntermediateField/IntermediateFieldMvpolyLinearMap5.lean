import Proofs.IntermediateField.IntermediateFieldValuationMvpoly43

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

def aux_sym_2167 (V : ValuationSubring K) (m : aux_sym_10109 K →₀ ℤ) : V.ValueGroup := m.prod fun S k => S.1.sup V.valuation ^ k

theorem aux_ne_zero_lem_681 (V : ValuationSubring K) (S : aux_sym_10109 K) : S.1.sup V.valuation ≠ 0 := by
  obtain ⟨s, hs, h0⟩ := S.2
  intro h
  have := Finset.le_sup (f := V.valuation) hs
  rw [h] at this
  exact h0 (by simpa using this)

theorem aux_lem_9306 (V : ValuationSubring K) (m : aux_sym_10109 K →₀ ℤ) : aux_sym_2167 V m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun S _ => zpow_ne_zero _ (aux_ne_zero_lem_681 V S)

theorem aux_eq_lem_6272 (V : ValuationSubring K) (m m' : aux_sym_10109 K →₀ ℤ) : aux_sym_2167 V (m + m') = aux_sym_2167 V m * aux_sym_2167 V m' :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) fun S _ _ => zpow_add₀ (aux_ne_zero_lem_681 V S) _ _

theorem aux_eq_lem_2205 (V : ValuationSubring K) (n : ℕ) (m : aux_sym_10109 K →₀ ℤ) : aux_sym_2167 V (n • m) = aux_sym_2167 V m ^ n := by
  induction n with
  | zero => simp [aux_sym_2167]
  | succ n ih => rw [succ_nsmul, aux_eq_lem_6272, ih, pow_succ]

theorem aux_eq_lem_90 {V : ValuationSubring K} {a b : V.ValueGroup} {n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b :=
  (pow_left_inj₀ zero_le zero_le hn).mp h

theorem aux_iff_lem_3 {V : ValuationSubring K} {a b : V.ValueGroup} {n : ℕ} (hn : n ≠ 0) : a ^ n ≤ b ^ n ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le hn

theorem aux_lem_27920 {D D' : AuxNs190 K} {V : ValuationSubring K} {u u' : K} (h : AuxStruct27 D V u) (h' : AuxStruct27 D' V u') :
    AuxStruct27 (D + D') V (u * u') := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  obtain ⟨n', m', hn', hm', hu'⟩ := h'
  refine ⟨n * n', n' • m + n • m', Nat.mul_pos hn hn', fun S => by simp [hm, hm']; ring, ?_⟩
  change _ = aux_sym_2167 V _
  change _ = aux_sym_2167 V _ at hu hu'
  rw [aux_eq_lem_6272, aux_eq_lem_2205, aux_eq_lem_2205, ← hu, ← hu', map_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm n' n]

theorem aux_eq_lem_6584 {D : AuxNs190 K} {V : ValuationSubring K} {u u' : K} (h : AuxStruct27 D V u) (h' : AuxStruct27 D V u') :
    V.valuation u = V.valuation u' := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  obtain ⟨n', m', hn', hm', hu'⟩ := h'
  change _ = aux_sym_2167 V _ at hu hu'
  have e : n' • m = n • m' := by
    ext S
    have : ((n' • m) S : ℚ) = (n • m') S := by simp [hm, hm']; ring
    exact_mod_cast this
  apply aux_eq_lem_90 (Nat.mul_pos hn hn').ne'
  rw [pow_mul, hu, mul_comm n n', pow_mul, hu', ← aux_eq_lem_2205, ← aux_eq_lem_2205, e]

theorem aux_lem_29164 {D : AuxNs190 K} {V : ValuationSubring K} {u u' : K} (h : AuxStruct27 D V u)
    (e : V.valuation u' = V.valuation u) : AuxStruct27 D V u' := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  exact ⟨n, m, hn, hm, e ▸ hu⟩

theorem aux_ne_zero_lem_173 {D : AuxNs190 K} {V : ValuationSubring K} {u : K} (h : AuxStruct27 D V u) : u ≠ 0 := by
  obtain ⟨n, m, hn, -, hu⟩ := h
  rintro rfl
  exact aux_lem_9306 V m (by rw [aux_sym_2167, ← hu]; simp [hn.ne'])

variable [IsAlgClosed K]

theorem aux_lem_7490 (D : AuxNs190 K) (V : ValuationSubring K) : ∃ u, AuxStruct27 D V u := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, 1, 0, one_pos, by simp, by simp⟩
  | add D D' h h' => exact ⟨_, aux_lem_27920 h.choose_spec h'.choose_spec⟩
  | single S q =>
    obtain ⟨a, ha⟩ := V.valuation_surjective (aux_sym_2167 V (Finsupp.single S q.num))
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a q.pos
    refine ⟨u, q.den, Finsupp.single S q.num, q.pos, fun T => ?_, by rw [← map_pow, hu, ha]; rfl⟩
    by_cases h : S = T
    · subst h; simp [Rat.den_mul_eq_num]
    · simp [h]

theorem aux_iff_lem_112 {D : AuxNs190 K} {V : ValuationSubring K} {u : K} : AuxStruct27 D V u ↔ V.valuation u = aux_decl_53 D V :=
  ⟨fun h => aux_eq_lem_6584 h (Classical.epsilon_spec (aux_lem_7490 D V)),
    aux_lem_29164 (Classical.epsilon_spec (aux_lem_7490 D V))⟩

theorem aux_ne_zero_lem_979 (D : AuxNs190 K) (V : ValuationSubring K) : ∃ u : K, u ≠ 0 ∧ V.valuation u = aux_decl_53 D V :=
  let ⟨u, h⟩ := aux_lem_7490 D V
  ⟨u, aux_ne_zero_lem_173 h, aux_iff_lem_112.mp h⟩

theorem aux_ne_zero_lem_924 (D : AuxNs190 K) (V : ValuationSubring K) : aux_decl_53 D V ≠ 0 := by
  obtain ⟨u, h0, h⟩ := aux_ne_zero_lem_979 D V
  rw [← h]; simpa using h0

theorem aux_sym_9487 (D : AuxNs190 K) (V : ValuationSubring K) : 0 < aux_decl_53 D V := zero_lt_iff.mpr (aux_ne_zero_lem_924 D V)

theorem aux_lem_32305 (D D' : AuxNs190 K) (V : ValuationSubring K) : aux_decl_53 (D + D') V = aux_decl_53 D V * aux_decl_53 D' V := by
  obtain ⟨u, h⟩ := aux_lem_7490 D V
  obtain ⟨u', h'⟩ := aux_lem_7490 D' V
  rw [← aux_iff_lem_112.mp (aux_lem_27920 h h'), map_mul, aux_iff_lem_112.mp h, aux_iff_lem_112.mp h']

theorem aux_eq_lem_6879 (V : ValuationSubring K) : aux_decl_53 (0 : AuxNs190 K) V = 1 := by
  have := aux_lem_32305 (0 : AuxNs190 K) 0 V
  rw [add_zero] at this
  exact (mul_eq_left₀ (aux_ne_zero_lem_924 _ V)).mp this.symm

theorem aux_eq_lem_3284 (D : AuxNs190 K) (V : ValuationSubring K) : aux_decl_53 (-D) V = (aux_decl_53 D V)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← aux_lem_32305, neg_add_cancel, aux_eq_lem_6879])

theorem aux_eq_lem_4440 (D D' : AuxNs190 K) (V : ValuationSubring K) : aux_decl_53 (D - D') V = aux_decl_53 D V / aux_decl_53 D' V := by
  rw [sub_eq_add_neg, aux_lem_32305, aux_eq_lem_3284, div_eq_mul_inv]

theorem aux_eq_lem_6359 (n : ℕ) (D : AuxNs190 K) (V : ValuationSubring K) : aux_decl_53 ((n : ℚ) • D) V = aux_decl_53 D V ^ n := by
  induction n with
  | zero => simp [aux_eq_lem_6879]
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, aux_lem_32305, ih, pow_succ]

theorem sum_lem_74 {ι : Type} (s : Finset ι) (D : ι → AuxNs190 K) (V : ValuationSubring K) :
    aux_decl_53 (∑ i ∈ s, D i) V = ∏ i ∈ s, aux_decl_53 (D i) V := by
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_lem_6879]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, aux_lem_32305, ih]

theorem aux_lem_21235 {σ : Type} [Fintype σ] (M : σ → AuxNs190 K) (α : σ →₀ ℕ) (V : ValuationSubring K) :
    aux_decl_53 (mono M α) V = ∏ i, aux_decl_53 (M i) V ^ α i := by
  simp only [mono, sum_lem_74, aux_eq_lem_6359]

theorem finsupp_eq_lem_6 (S : aux_sym_10109 K) (V : ValuationSubring K) : aux_decl_53 (Finsupp.single S 1) V = S.1.sup V.valuation := by
  obtain ⟨a, ha⟩ := V.valuation_surjective (S.1.sup V.valuation)
  rw [← ha]
  refine (aux_iff_lem_112.mp ⟨1, Finsupp.single S 1, one_pos, fun T => ?_, by simp [ha]⟩).symm
  by_cases h : S = T
  · subst h; simp
  · simp [h]

omit [IsAlgClosed K] in
theorem aux_lem_29859 {ι : Type} [Fintype ι] {s : ι → K} (h : s ≠ 0) :
    ∃ S : aux_sym_10109 K, S.1 = Finset.univ.image s ∧ aux_sym_205 s = Finsupp.single S 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have : ∃ a ∈ Finset.univ.image s, a ≠ 0 := ⟨s i, by simp, hi⟩
  exact ⟨⟨_, this⟩, rfl, dif_pos this⟩

theorem finset_eq_lem_95 {ι : Type} [Fintype ι] {s : ι → K} (h : s ≠ 0) (V : ValuationSubring K) :
    aux_decl_53 (aux_sym_205 s) V = Finset.univ.sup fun i => V.valuation (s i) := by
  obtain ⟨S, h1, h2⟩ := aux_lem_29859 h
  rw [h2, finsupp_eq_lem_6, h1, Finset.sup_image]; rfl

theorem aux_iff_lem_1130 {D : AuxNs190 K} : aux_sym_7037 L Ω D ↔ ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → V.valuation s ≤ aux_decl_53 D V := by
  refine exists_congr fun s => and_congr_right fun _ => forall₂_congr fun V _ => ⟨fun h => ?_, fun h u hu => ?_⟩
  · obtain ⟨u, hu⟩ := aux_lem_7490 D V
    have := (V.valuation_le_one_iff _).mpr (h u hu)
    rwa [map_div₀, aux_iff_lem_112.mp hu, div_le_one₀ (aux_sym_9487 D V)] at this
  · rwa [← V.valuation_le_one_iff, map_div₀, aux_iff_lem_112.mp hu, div_le_one₀ (aux_sym_9487 D V)]

theorem aux_lem_29835 : aux_sym_7037 L Ω (0 : AuxNs190 K) := aux_iff_lem_1130.mpr ⟨1, one_ne_zero, fun V _ => by simp [aux_eq_lem_6879]⟩

theorem aux_lem_10632 {D D' : AuxNs190 K} (h : aux_sym_7037 L Ω D) (h' : aux_sym_7037 L Ω D') : aux_sym_7037 L Ω (D + D') := by
  obtain ⟨s, h0, hs⟩ := aux_iff_lem_1130.mp h
  obtain ⟨s', h_step_51736, hs'⟩ := aux_iff_lem_1130.mp h'
  exact aux_iff_lem_1130.mpr ⟨s * s', mul_ne_zero h0 h_step_51736, fun V hV => by
    rw [map_mul, aux_lem_32305]; exact mul_le_mul' (hs V hV) (hs' V hV)⟩

theorem aux_lem_22417 {q : ℚ} (hq : 0 ≤ q) {D : AuxNs190 K} (h : aux_sym_7037 L Ω D) : aux_sym_7037 L Ω (q • D) := by
  obtain ⟨s, h0, hs⟩ := aux_iff_lem_1130.mp h
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ q.num.toNat) q.pos
  refine aux_iff_lem_1130.mpr ⟨u, ?_, fun V hV => ?_⟩
  · rintro rfl
    exact pow_ne_zero _ h0 (by rw [← hu]; simp [q.den_nz])
  · have e : (q.den : ℚ) • q • D = (q.num.toNat : ℚ) • D := by
      rw [smul_smul, Rat.den_mul_eq_num]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)).symm
    rw [← aux_iff_lem_3 q.den_nz, ← map_pow, hu, ← aux_eq_lem_6359, e, aux_eq_lem_6359, map_pow]
    exact pow_le_pow_left' (hs V hV) _

omit [IsAlgClosed K] in
theorem aux_sym_7859.aux_sym_378 {D D' : AuxNs190 K} (h : aux_sym_7859 L Ω D D') : aux_sym_9993 L Ω D D' := ⟨1, one_ne_zero, fun V hV => by simp [h V hV]⟩

omit [IsAlgClosed K] in
theorem aux_sym_9993.rfl {D : AuxNs190 K} : aux_sym_9993 L Ω D D := aux_sym_7859.aux_sym_378 fun _ _ => Eq.refl _

omit [IsAlgClosed K] in
theorem aux_sym_9993.symm {D D' : AuxNs190 K} (h : aux_sym_9993 L Ω D D') : aux_sym_9993 L Ω D' D := by
  obtain ⟨s, h0, hs⟩ := h
  refine ⟨s⁻¹, inv_ne_zero h0, fun V hV => ?_⟩
  rw [hs V hV, map_inv₀, inv_mul_cancel_left₀ (by simpa using h0)]

omit [IsAlgClosed K] in
theorem aux_sym_9993.trans {D D' D'' : AuxNs190 K} (h : aux_sym_9993 L Ω D D') (h' : aux_sym_9993 L Ω D' D'') : aux_sym_9993 L Ω D D'' := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', h_step_51736, hs'⟩ := h'
  exact ⟨s * s', mul_ne_zero h0 h_step_51736, fun V hV => by rw [hs V hV, hs' V hV, map_mul, mul_assoc]⟩

theorem aux_sym_9993.add {D D' E E' : AuxNs190 K} (h : aux_sym_9993 L Ω D D') (h' : aux_sym_9993 L Ω E E') : aux_sym_9993 L Ω (D + E) (D' + E') := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', h_step_51736, hs'⟩ := h'
  exact ⟨s * s', mul_ne_zero h0 h_step_51736, fun V hV => by
    rw [aux_lem_32305, aux_lem_32305, hs V hV, hs' V hV, map_mul, mul_mul_mul_comm]⟩

theorem aux_sym_9993.aux_sym_191 {D D' : AuxNs190 K} (h : aux_sym_9993 L Ω D D') : aux_sym_9993 L Ω (-D) (-D') := by
  have := h.symm.add (aux_sym_9993.rfl (D := -D - D'))
  convert this using 1 <;> abel

theorem aux_sym_9993.aux_sym_60 {D D' E E' : AuxNs190 K} (h : aux_sym_9993 L Ω D D') (h' : aux_sym_9993 L Ω E E') : aux_sym_9993 L Ω (D - E) (D' - E') := by
  simpa only [sub_eq_add_neg] using h.add h'.aux_sym_191

theorem aux_sym_9993.aux_sym_39 {ι : Type} (s : Finset ι) {D D' : ι → AuxNs190 K} (h : ∀ i ∈ s, aux_sym_9993 L Ω (D i) (D' i)) :
    aux_sym_9993 L Ω (∑ i ∈ s, D i) (∑ i ∈ s, D' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_9993.rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem aux_sym_9993.aux_sym_2994 {D D' : AuxNs190 K} (h : aux_sym_9993 L Ω D D') (h' : aux_sym_7037 L Ω D') : aux_sym_7037 L Ω D := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', h_step_51736, hs'⟩ := aux_iff_lem_1130.mp h'
  exact aux_iff_lem_1130.mpr ⟨s * s', mul_ne_zero h0 h_step_51736, fun V hV => by
    rw [hs V hV, map_mul]; exact mul_le_mul' le_rfl (hs' V hV)⟩

theorem aux_sym_9993.aux_lem_22955 {D D' : AuxNs190 K} (h : aux_sym_9993 L Ω D D') : aux_sym_7037 L Ω (D - D') :=
  (h.aux_sym_60 aux_sym_9993.rfl).aux_sym_2994 (by simpa using aux_lem_29835)

variable {t : Ω} {x : K} {B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ}

theorem aux_sym_9993.right (hB : AlgHomFinsuppStruct L t x B) {D D' : AuxNs190 K} (h : aux_sym_9993 L Ω D D') (E : AuxNs190 K) : B E D = B E D' := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E E' a b => simp [a, b]
  | single S q =>
    have h1 := hB.aux_sym_3640 S _ h.aux_lem_22955
    have h2 := hB.aux_sym_3640 S _ h.symm.aux_lem_22955
    rw [map_sub] at h1 h2
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1; linarith

theorem aux_sym_9993.both (hB : AlgHomFinsuppStruct L t x B) {D D' E E' : AuxNs190 K} (h : aux_sym_9993 L Ω D D') (h' : aux_sym_9993 L Ω E E') :
    B D E = B D' E' := by
  rw [h'.right hB, hB.symm, h.right hB, hB.symm]

end aux_sym_5167.AuxNs6225.AuxNs4727
