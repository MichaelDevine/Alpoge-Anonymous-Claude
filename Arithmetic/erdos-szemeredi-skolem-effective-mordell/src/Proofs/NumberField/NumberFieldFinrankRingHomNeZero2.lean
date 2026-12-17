module
public import Proofs.NumberField.NumberFieldEventuallyFilter

public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

theorem number_field_finrank_ne_zero_lem_4 (C : ℕ → ℕ → ℕ) (hCF : intermediateFieldNumberFieldFinrankDef_56) (h_step_42701 : numberFieldFinrankDef_34)
    (hRS : numberFieldSumDef_19) (hC : auxDef_13448 C) {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsSimpleRecurrenceInternal k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (L : ℕ),
      (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧ Module.finrank ℚ K ≤ k.factorial ∧ 0 < L ∧
      L ≤ auxDef_661 (Module.finrank ℚ K) ∧
      Real.log |(discr K : ℝ)| ≤ ((C k (Module.finrank ℚ K) * (1 + k * H) : ℕ) : ℝ) ∧
      ∀ r < L, ∃ (n : ℕ) (α e : Fin n → K), n ≤ k ∧ auxDef_11405 α ∧
        (∀ s, e s ≠ 0) ∧ (∀ s, numberFieldDef_78 (α s) ≤ auxDef_9933 k H (Module.finrank ℚ K)) ∧
        (∀ s, numberFieldDef_78 (e s) ≤ auxDef_9933 k H (Module.finrank ℚ K)) ∧
        ∀ m, ((u (L * m + r) : ℤ) : ℂ) = complexSumDef_30 (fun s => σ (e s)) (fun s => σ (α s)) m := by
  obtain ⟨K, h_step_43354, iN, σ, τ, β, γ, aux_sym_8921, hτ, hinj, aux_sym_8036, hadj, h_step_51269, aux_sym_4336, h_step_48130, hcf⟩ :=
    hCF k H a u hu
  obtain ⟨L, h_step_14704, h_step_47151, h_step_44441⟩ := h_step_42701 K
  refine ⟨K, h_step_43354, iN, σ, τ, L, hτ, aux_sym_8921, h_step_14704, h_step_47151, ?_, ?_⟩
  · refine (hC k (Module.finrank ℚ K) K rfl β hadj).trans ?_
    push_cast
    have h0 : (0 : ℝ) ≤ C k (Module.finrank ℚ K) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by linarith) h0
  · intro r hr
    obtain ⟨n, α, e, hnk, hnd, he, h_step_3691, h_step_47748, aux_sym_8526⟩ :=
      hRS K k L H (auxDef_5308 k H) β γ hinj aux_sym_8036 h_step_14704 h_step_44441 h_step_51269 h_step_48130 r hr
    refine ⟨n, α, e, hnk, hnd, he, fun s => ?_, fun s => ?_, fun m => ?_⟩
    · have hk : 1 ≤ k := by have := s.isLt; omega
      have hN : L * H ≤ auxDef_9933 k H (Module.finrank ℚ K) := by
        unfold auxDef_9933
        calc L * H ≤ auxDef_661 (Module.finrank ℚ K) * H := Nat.mul_le_mul_right _ h_step_47151
          _ ≤ auxDef_5308        k H + auxDef_661 (Module.finrank ℚ K) * H + 1 := by omega
          _ ≤ k * (auxDef_5308   k H + auxDef_661 (Module.finrank ℚ K) * H + 1) :=
            Nat.le_mul_of_pos_left _ hk
      refine (h_step_3691 s).trans ?_
      exact_mod_cast hN
    · have hN : k * (auxDef_5308 k H + L * H + 1) ≤ auxDef_9933 k H (Module.finrank ℚ K) := by
        unfold auxDef_9933
        exact Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_right H h_step_47151; omega)
      refine (h_step_47748 s).trans ?_
      exact_mod_cast hN
    · calc ((u (L * m + r) : ℤ) : ℂ) = σ ((u (L * m + r) : ℤ) : K) := (map_intCast σ _).symm
        _ = σ (∑ j, γ j * β j ^ (L * m + r)) := by rw [hcf]
        _ = σ (∑ s, e s * α s ^ m) := by rw [aux_sym_8526 m]
        _ = complexSumDef_30 (fun s => σ (e s)) (fun s => σ (α s)) m := by
          simp [complexSumDef_30, map_sum, map_mul, map_pow]

theorem injective_of_ring_hom_complex_lem_2 {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ)
    {α : Fin n → K} (hα : auxDef_11405 α) : Function.Injective fun s => σ (α s) := by
  intro i j hij
  have h : α i = α j := σ.injective hij
  by_contra aux_sym_8036
  exact hα.2 i j aux_sym_8036 1 one_pos (by rw [h, div_self (hα.1 j), one_pow])

theorem norm_le_of_ring_hom_complex_lem_11 {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (hn : 0 < n) :
    ∃ R : ℝ, (∃ s, ‖σ (α s)‖ = R) ∧ ∀ s, ‖σ (α s)‖ ≤ R := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s => ‖σ (α s)‖)
  exact ⟨_, ⟨s, hs.symm⟩, fun t => Finset.le_sup' (fun s => ‖σ (α s)‖) (Finset.mem_univ t)⟩

theorem aux_lem_30568 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : intermediateFieldNumberFieldFinrankDef_56) (h_step_42701 : numberFieldFinrankDef_34) (hRS : numberFieldSumDef_19) (h_step_3064 : complexDef_621)
    (hCS : numberFieldFinrankRingHomDef_43 A) (h_step_42370 : complexDef_586) (hC : auxDef_13448 C) :
    PositivityThresholdWithInternal (finsetDef_329 A C) := by
  intro k H a u hu aux_sym_398 m₀ hm₀
  obtain ⟨K, h_step_43354, iN, σ, τ, L, hτ, aux_sym_8921, h_step_14704, h_step_47151, hD, h_step_22216⟩ :=
    number_field_finrank_ne_zero_lem_4 C hCF h_step_42701 hRS hC hu
  obtain ⟨h_step_20541, h_step_872⟩ := Filter.eventually_atTop.1 aux_sym_398
  have hr : m₀ % L < L := Nat.mod_lt _ h_step_14704
  obtain ⟨n, α, e, hnk, hnd, he, h_step_3691, h_step_47748, aux_sym_8526⟩ := h_step_22216 (m₀ % L) hr
  have h_step_45942 : L * (m₀ / L) + m₀ % L = m₀ := Nat.div_add_mod m₀ L
  have hW : ∀ m, (complexSumDef_30 (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0 := by
    intro m; rw [← aux_sym_8526 m]; simp
  have h_step_41967 : ∀ m, (complexSumDef_30 (fun s => σ (e s)) (fun s => σ (α s)) m).re = u (L * m + m₀ % L) := by
    intro m; rw [← aux_sym_8526 m]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h := h_step_41967 (m₀ / L)
    simp only [complexSumDef_30, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at h
    rw [← h_step_45942]
    exact_mod_cast h.le
  obtain ⟨R, hR1, h_step_2433⟩ := norm_le_of_ring_hom_complex_lem_11 σ α hn
  have h_step_8789 : 0 < R := by
    obtain ⟨s, hs⟩ := hR1
    rw [← hs, norm_pos_iff]
    exact (map_ne_zero σ).2 (hnd.1 s)
  have hV : ∀ m, (complexNormFinsetDef_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 :=
    fun m => h_step_3064 n _ _ (injective_of_ring_hom_complex_lem_2 σ hnd) hW R m
  have h_step_56076 := fun m hm =>
    hCS K σ τ hτ n (auxDef_9933 k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H))
      α e hnd he h_step_3691 h_step_47748 hD hW R hR1 h_step_2433 m hm
  have hq : finsetDef_235 A n (Module.finrank ℚ K) (auxDef_9933 k H (Module.finrank ℚ K))
      (C k (Module.finrank ℚ K) * (1 + k * H)) ≤ m₀ / L := by
    have h1 := Finset.le_sup (f := fun n => finsetDef_235 A n (Module.finrank ℚ K)
      (auxDef_9933 k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))
    have h2 := Finset.le_sup (f := fun d => auxDef_661 d * ((Finset.range (k + 1)).sup
      (fun n => finsetDef_235 A n d (auxDef_9933 k H d) (C k d * (1 + k * H))) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le aux_sym_8921))
    refine Nat.le_of_succ_le ((Nat.le_div_iff_mul_le h_step_14704).2 ?_)
    rw [mul_comm]
    exact (Nat.mul_le_mul h_step_47151 (Nat.succ_le_succ h1)).trans (h2.trans hm₀)
  by_contra hneg
  rw [not_le] at hneg
  have h_step_28645 : (complexSumDef_30 (fun s => σ (e s)) (fun s => σ (α s)) (m₀ / L)).re < 0 := by
    rw [h_step_41967, h_step_45942]; exact_mod_cast hneg
  have h_step_29327 : (complexNormFinsetDef_7 (fun s => σ (e s)) (fun s => σ (α s)) R (m₀ / L)).re < 0 := by
    rcases (h_step_56076 _ hq).2 with h | h
    · exact absurd h.1 (not_lt.2 h_step_28645.le)
    · exact h.2
  obtain ⟨m', hm', h_step_29715⟩ := h_step_42370 n _ _ R h_step_8789 hV _ h_step_29327 (max (m₀ / L) h_step_20541)
  have h_step_42790 : (complexSumDef_30 (fun s => σ (e s)) (fun s => σ (α s)) m').re < 0 := by
    rcases (h_step_56076 m' (hq.trans ((le_max_left _ _).trans hm'))).2 with h | h
    · exact absurd h.2 (not_lt.2 h_step_29715.le)
    · exact h.1
  rw [h_step_41967] at h_step_42790
  have h_step_34892 : h_step_20541 ≤ L * m' + m₀ % L := by
    have := (le_max_right _ _).trans hm'
    have := Nat.le_mul_of_pos_left m' h_step_14704
    omega
  have := h_step_872 _ h_step_34892
  have h' : (0 : ℝ) ≤ u (L * m' + m₀ % L) := by exact_mod_cast this
  linarith

theorem aux_lem_31093 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : intermediateFieldNumberFieldFinrankDef_56) (h_step_42701 : numberFieldFinrankDef_34) (hRS : numberFieldSumDef_19) (h_step_3064 : complexDef_621)
    (hCS : numberFieldFinrankRingHomDef_43 A) (h_step_41414 : numberFieldFinrankRingHomDef_33) (hC : auxDef_13448 C) :
    PositivityFiniteWithInternal (finsetDef_59 A C) := by
  intro k H a u hu h_step_35198 m₀
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨K, h_step_43354, iN, σ, τ, L, hτ, aux_sym_8921, h_step_14704, h_step_47151, hD, h_step_22216⟩ :=
    number_field_finrank_ne_zero_lem_4 C hCF h_step_42701 hRS hC hu
  have hr : m₀ % L < L := Nat.mod_lt _ h_step_14704
  obtain ⟨n, α, e, hnk, hnd, he, h_step_3691, h_step_47748, aux_sym_8526⟩ := h_step_22216 (m₀ % L) hr
  have h_step_45942 : L * (m₀ / L) + m₀ % L = m₀ := Nat.div_add_mod m₀ L
  have hW : ∀ m, (complexSumDef_30 (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0 := by
    intro m; rw [← aux_sym_8526 m]; simp
  have h_step_41967 : ∀ m, (complexSumDef_30 (fun s => σ (e s)) (fun s => σ (α s)) m).re = u (L * m + m₀ % L) := by
    intro m; rw [← aux_sym_8526 m]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h := h_step_41967 (m₀ / L)
    simp only [complexSumDef_30, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at h
    rw [h_step_45942] at h
    have h' : (u m₀ : ℝ) < 0 := by exact_mod_cast hneg
    linarith
  obtain ⟨R, hR1, h_step_2433⟩ := norm_le_of_ring_hom_complex_lem_11 σ α hn
  have hV : ∀ m, (complexNormFinsetDef_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 :=
    fun m => h_step_3064 n _ _ (injective_of_ring_hom_complex_lem_2 σ hnd) hW R m
  have h_step_56076 := fun m hm =>
    hCS K σ τ hτ n (auxDef_9933 k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H))
      α e hnd he h_step_3691 h_step_47748 hD hW R hR1 h_step_2433 m hm
  set T := finsetDef_235 A n (Module.finrank ℚ K) (auxDef_9933 k H (Module.finrank ℚ K))
      (C k (Module.finrank ℚ K) * (1 + k * H))
  set aux_sym_7815 := auxDef_10772 n (Module.finrank ℚ K) (auxDef_9933 k H (Module.finrank ℚ K))
  have hbound : L * (T + aux_sym_7815 + 1) ≤ finsetDef_59 A C k H := by
    have h1 := Finset.le_sup (f := fun n => finsetDef_235 A n (Module.finrank ℚ K)
      (auxDef_9933 k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H)) +
        auxDef_10772 n (Module.finrank ℚ K) (auxDef_9933 k H (Module.finrank ℚ K)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))
    have h2 := Finset.le_sup (f := fun d => auxDef_661 d * ((Finset.range (k + 1)).sup
      (fun n => finsetDef_235 A n d (auxDef_9933 k H d) (C k d * (1 + k * H)) +
        auxDef_10772 n d (auxDef_9933 k H d)) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le aux_sym_8921))
    exact (Nat.mul_le_mul h_step_47151 (Nat.succ_le_succ h1)).trans h2
  have h_step_34892 : finsetDef_59 A C k H < m₀ :=
    not_le.1 fun hle => not_le.2 hneg (h_step_35198 m₀ hle)
  have hq : T ≤ m₀ / L := by
    refine Nat.le_of_succ_le ((Nat.le_div_iff_mul_le h_step_14704).2 ?_)
    rw [mul_comm]
    exact (Nat.mul_le_mul_left L (by omega : T + 1 ≤ T + aux_sym_7815 + 1)).trans (hbound.trans h_step_34892.le)
  have h_step_28645 : (complexSumDef_30 (fun s => σ (e s)) (fun s => σ (α s)) (m₀ / L)).re < 0 := by
    rw [h_step_41967, h_step_45942]; exact_mod_cast hneg
  have h_step_29327 : (complexNormFinsetDef_7 (fun s => σ (e s)) (fun s => σ (α s)) R (m₀ / L)).re < 0 := by
    rcases (h_step_56076 _ hq).2 with h | h
    · exact absurd h.1 (not_lt.2 h_step_28645.le)
    · exact h.2
  obtain ⟨m', h_step_18440, h_step_17640, h_step_29715⟩ :=
    h_step_41414 K σ τ hτ n (auxDef_9933 k H (Module.finrank ℚ K)) α e R hnd.1 h_step_3691 h_step_47748 hV ⟨_, h_step_29327⟩ T
  have h_step_42790 : (complexSumDef_30 (fun s => σ (e s)) (fun s => σ (α s)) m').re < 0 := by
    rcases (h_step_56076 m' h_step_18440).2 with h | h
    · exact absurd h.2 (not_lt.2 h_step_29715.le)
    · exact h.1
  rw [h_step_41967] at h_step_42790
  have h_step_41736 : L * m' + m₀ % L ≤ finsetDef_59 A C k H := by
    have aux_sym_10106 : L * m' + m₀ % L < L * (T + aux_sym_7815 + 1) := by
      have h7 : L * (m' + 1) ≤ L * (T + aux_sym_7815 + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at h7
      omega
    omega
  have := h_step_35198 _ h_step_41736
  have h' : (0 : ℝ) ≤ u (L * m' + m₀ % L) := by exact_mod_cast this
  linarith

theorem aux_lem_31386 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : intermediateFieldNumberFieldFinrankDef_56) (h_step_42701 : numberFieldFinrankDef_34) (hRS : numberFieldSumDef_19) (h_step_3064 : complexDef_621)
    (h_step_11737 : numberFieldFinrankRingHomDef_36) (h_step_52281 : numberFieldFinrankRingHomDef_34) (h_step_20790 : numberFieldSumDef_7) (h_step_51698 : auxDef_12442)
    (hTR : complexNormDef_2) (h_step_11688 : auxDef_7253) (h_step_41414 : numberFieldFinrankRingHomDef_33) :
    AuxNs4169 A C := by
  intro hA hC
  have hCS := h_step_51698 A h_step_11737 h_step_3064 h_step_52281 h_step_20790 hA
  exact ⟨aux_lem_30568 A C hCF h_step_42701 hRS h_step_3064 hCS (h_step_11688 hTR) hC,
    aux_lem_31093 A C hCF h_step_42701 hRS h_step_3064 hCS h_step_41414 hC⟩

theorem aux_lem_15455 (h_step_35948 : auxDef_539) (h_step_42701 : numberFieldFinrankDef_34)
    (h_step_42313 : auxDef_7659) (h_step_22934 : numberFieldFinrankDef_32) (h_step_15694 : numberFieldPlaceFinrankDef_63) (h_step_52281 : numberFieldFinrankRingHomDef_34)
    (h_step_13802 : submoduleComplexDef_24) (hKW : complexNormDef_4) (h_step_12576 : auxDef_2914) (h_step_5293 : complexSumDef_72)
    (h_step_49886 : numberFieldPolyMatrixDef_7) (h_step_14446 : polyMatrixComplexDef) (h_step_44809 : numberFieldPolyMatrixDef_4) (h_step_18731 : numberFieldPolyFinrankDef_42) :
    numberFieldFinrankRingHomDef_33 :=
  h_step_35948 h_step_42701 (h_step_42313 h_step_22934 h_step_15694 h_step_52281) h_step_13802 hKW (h_step_12576 h_step_5293 h_step_49886 h_step_14446 h_step_44809 h_step_18731 h_step_52281) h_step_52281

theorem aux_lem_23113 (hCF : intermediateFieldNumberFieldFinrankDef_56) (h_step_42701 : numberFieldFinrankDef_34)
    (hRS : numberFieldSumDef_19) (h_step_3064 : complexDef_621) (h_step_11737 : numberFieldFinrankRingHomDef_36) (h_step_52281 : numberFieldFinrankRingHomDef_34)
    (h_step_20790 : numberFieldSumDef_7) (h_step_51698 : auxDef_12442) (hTR : complexNormDef_2) (h_step_11688 : auxDef_7253)
    (h_step_41414 : numberFieldFinrankRingHomDef_33) (h_step_27643 : computableDef_5) : computableDef_29 := by
  rintro ⟨A, h_step_30459, hA⟩ C h_step_10688 hC
  obtain ⟨h1, h2⟩ := aux_lem_31386 (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d))
    hCF h_step_42701 hRS h_step_3064 h_step_11737 h_step_52281 h_step_20790 h_step_51698 hTR h_step_11688 h_step_41414 hA hC
  obtain ⟨c1, c2⟩ := h_step_27643 A C h_step_30459 h_step_10688
  exact ⟨_, _, c1, c2, h1, h2⟩

end aux_sym_5167.AuxNs191.AuxNs380
