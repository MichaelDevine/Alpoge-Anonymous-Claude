module
public import Proofs.IntermediateField.IntermediateFieldValuationPoly15
public import Proofs.IntermediateField.IntermediateFieldPolyExpEq2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [aux_sym_6047 k L] {z t : L}

theorem exp_le_lem_204 (hz : auxDef_12956 k z) {P : aux_sym_360 k L} {f : L} (hf : P.1 f ≤ 1) :
    P.1 (aux_sym_1376 k z f) ≤ WithZero.exp (aux_sym_10661 k z P) := by
  rw [aux_eq_lem_9095 hz (aux_lem_28459 P) f, map_mul, exp_eq_lem_26 hz P]
  exact mul_le_of_le_one_right' (aux_le_lem_2068 P hf)

private theorem aux_sym_4632 (hz : auxDef_12956 k z) (ht : Transcendental k t) {h : L}
    (hh : h ∈ aux_sym_2217 (aux_sym_10661 k z)) {P : aux_sym_360 k L} (hP : P.1 t ≤ 1) :
    ∃ a ∈ valuationSubalgebraDef k t, P.1 a = 1 ∧ ∃ c ∈ valuationSubalgebraDef k t, ∃ b ∈ valuationSubalgebraDef k t,
      a * h = c * aux_sym_1376 k z b := by
  classical
  rcases eq_or_ne h 0 with rfl | h0
  · exact ⟨1, one_mem _, map_one _, 0, zero_mem _, 0, zero_mem _, by simp⟩
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  obtain ⟨m₀, hm₀⟩ := finset_ne_zero_lem_5 ht hP
  obtain ⟨b, hbL, -, hb1, -⟩ := hm₀ m₀ le_rfl ∅
  have h_step_11398 : b ∈ valuationSubalgebraDef k t := ((aux_iff_lem_1857 t0 m₀).1 hbL).1
  obtain ⟨h_step_41666, -⟩ := aux_ne_zero_lem_682 hz hb1
  have hdb := (aux_ne_zero_lem_682 hz hb1).2
  obtain ⟨w, h_step_16362⟩ : ∃ w, w * aux_sym_1376 k z b = h := ⟨_, div_mul_cancel₀ h h_step_41666⟩
  have aux_sym_6643 : w ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← h_step_16362, zero_mul])
  have hwP : 0 ≤ P.aux_sym_61 w := by
    have h1 := (aux_iff_lem_1910 h0).1 hh P
    rw [← h_step_16362, P.aux_lem_136 aux_sym_6643 h_step_41666, hdb] at h1
    omega
  have hH : 0 < ((aux_sym_3308 k t)⁻).degree := aux_lt_lem_1131 ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * (aux_sym_2928 k L : ℤ) + ((aux_sym_3308 k w)⁻).degree ≤ m :=
    ⟨2 * aux_sym_2928 k L + ((aux_sym_3308 k w)⁻).degree.toNat, by
      have := Int.self_le_toNat ((aux_sym_3308 k w)⁻).degree
      push_cast
      linarith⟩
  have aux_sym_8921 : 2 * (aux_sym_2928 k L : ℤ) ≤ (m • (aux_sym_3308 k t)⁻ - (aux_sym_3308 k w)⁻).degree := by
    rw [map_sub, map_nsmul, nsmul_eq_mul]
    have h1 : (m : ℤ) * 1 ≤ m * ((aux_sym_3308 k t)⁻).degree :=
      mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg m)
    linarith
  obtain ⟨a, h_step_4123, a0, h_step_42067⟩ := ne_zero_of_finset_lem_8 aux_sym_8921 {P}
  have h_step_9540 := h_step_42067 P (Finset.mem_singleton_self P)
  have h_step_11403 : (aux_sym_3308 k w)⁻ P = 0 := by rw [aux_eq_lem_16421, max_eq_right (by omega)]
  rw [Finsupp.sub_apply, Finsupp.smul_apply, aux_iff_lem_815.2 hP, h_step_11403, smul_zero,
    sub_zero, neg_zero] at h_step_9540
  have h_step_18556 : a ∈ aux_sym_2217 (m • (aux_sym_3308 k t)⁻) := aux_le_lem_9854 (sub_le_self _ (negPart_nonneg _)) h_step_4123
  have h_step_14555 : a * w ∈ aux_sym_2217 (m • (aux_sym_3308 k t)⁻) := by
    refine (aux_iff_lem_1910 (mul_ne_zero a0 aux_sym_6643)).2 fun Q => ?_
    have h1 := (aux_iff_lem_1910 a0).1 h_step_4123 Q
    rw [Finsupp.sub_apply, aux_eq_lem_16421] at h1
    rw [Q.aux_lem_136 a0 aux_sym_6643]
    have h2 := le_max_left (-Q.aux_sym_61 w) 0
    omega
  refine ⟨a, ((aux_iff_lem_1857 t0 m).1 h_step_18556).1, by rw [P.aux_eq_lem_12141 a0, h_step_9540, neg_zero,
    WithZero.exp_zero], a * w, ((aux_iff_lem_1857 t0 m).1 h_step_14555).1, b, h_step_11398, ?_⟩
  rw [mul_assoc, h_step_16362]
theorem sum_eq_lem_381 (hz : auxDef_12956 k z) (ht : Transcendental k t) {h : L}
    (hh : h ∈ aux_sym_2217 (aux_sym_10661 k z)) : ∃ (n : ℕ) (a b : Fin n → L), (∀ i, a i ∈ valuationSubalgebraDef k t) ∧
      (∀ i, b i ∈ valuationSubalgebraDef k t) ∧ h = ∑ i, a i * aux_sym_1376 k z (b i) := by
  classical
  let A := valuationSubalgebraDef k t
  let N : Submodule A L := Submodule.span A (aux_sym_1376 k z '' (A : Set L))
  let I : Ideal A := N.comap (LinearMap.toSpanSingleton A L h)
  have key (P : aux_sym_360 k L) (hP : P.1 t ≤ 1) : ∃ a ∈ I, P.1 (a : L) = 1 := by
    obtain ⟨a, ha, aux_sym_4153, c, hc, b, hb, e⟩ := aux_sym_4632 hz ht hh hP
    refine ⟨⟨a, ha⟩, ?_, aux_sym_4153⟩
    change (⟨a, ha⟩ : A) • h ∈ N
    have e' : (⟨a, ha⟩ : A) • h = (⟨c, hc⟩ : A) • aux_sym_1376 k z b := e
    rw [e']
    exact N.smul_mem _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  have htA : t ∈ A := fun _ hP => hP
  have hI : I = ⊤ := by
    by_contra aux_sym_8036
    obtain ⟨P₀, hP₀⟩ := aux_lem_5192 ht (0 : k)
    obtain ⟨a₀, ha₀, h_step_30512⟩ := key P₀ (by simpa using hP₀.le)
    have hbot : I ≠ ⊥ := fun e => by
      rw [e, Submodule.mem_bot] at ha₀
      rw [ha₀] at h_step_30512
      simp at h_step_30512
    obtain ⟨P, h_step_13420, h_step_50880⟩ := le_of_ideal_subalgebra_lem A I hbot aux_sym_8036
    obtain ⟨a, ha, aux_sym_4153⟩ := key P (h_step_13420 t htA)
    exact (h_step_50880 a ha).ne aux_sym_4153
  have h1 : h ∈ N := by
    have h2 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using h2
  obtain ⟨n, f, g, e⟩ := Submodule.mem_span_set'.1 h1
  choose b hb hbg using fun i => (g i).2
  refine ⟨n, fun i => f i, b, fun i => (f i).2, hb, ?_⟩
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbg i]
  rfl

end aux_sym_5167.aux_sym_3096
