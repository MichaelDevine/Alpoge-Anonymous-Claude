import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix31
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_8460
open Matrix NumberField Finset
open Module (finrank)
open L (aux_sym_10576 aux_sym_2332 aux_eq_lem_13520 complex_eq_lem_106 aux_eq_lem_14178)
open E (AuxStruct297)
open aux_sym_10278 (aux_sym_9701)
section
variable {n m : ℕ} {L : MatrixSumStruct n} {L₁ : MatrixSumStruct m} {ι κ μ : Type} {F : AuxStruct297}
end
section
variable {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q c₁ C C' q₁ : ℕ} {s : AuxNs2662 i c q} {τ : aux_sym_5232 s} (κ : AuxNs6178 τ c₁ C C' q₁)
end
theorem aux_lem_29817 [aux_sym_4729.T.Sc] (aux_sym_1194 : auxDef_3310) (aux_sym_4345 : aux_sym_6671.aux_sym_6929.T.traceRingHomComplexDef) (aux_sym_8474 : auxDef_7544) (aux_sym_2638 : numberFieldFinrankRingHomDef_21) (aux_sym_8633 : aux_sym_4436) : aux_sym_6671.aux_sym_6929.T.aux_sym_8085 := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := aux_sym_4345 c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨k, hk⟩ := h₀ C C' hC
  clear h₀
  refine ⟨(k + 11) * (c * c₁), fun D D' i q s τ q₁ κ hf q₂ H a a' ta h_step_11456 hH hN j hj y hy => ?_⟩
  replace hk := hk D D' i q s τ q₁ κ q₂ a a' ta h_step_11456
  have aux_sym_638 := s.aux_sym_638.2.1
  have jp := of_complex_lem_236 κ.b s.aux_sym_5284.1.fa.2.2.1
  have := congrArg (· *ᵥ y) (aux_sym_10485 aux_sym_8633 τ (aux_lem_18471 (aux_lem_18471 κ.b.rat.2.1 (of_matrix_lem_214 (a * a'⁻¹).1)) κ.b.rat.1) (fun j hj => ?_) j hj)
  · simpa only [← mulVec_mulVec, sum_eq_lem_207 s.R' hy, zero_mulVec] using this
  have ar := fun σ => aux_decl_198 κ aux_sym_8474 (a * a'⁻¹) (mul_mem ta.1 (inv_mem h_step_11456.1)).1.1.1 σ j
  by_contra ne
  have x0 : aux_sym_6817 κ j (a * a'⁻¹) ≠ 0 := fun z => ne (aux_eq_lem_4159 fun y => by
    have e : κ.b.J * s.R'.π j * κ.b.J' * aux_sym_9701 (a * a'⁻¹).1 * (κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J') = 0 := (ar (.refl ℂ)).2 z
    have := congrArg (fun X => (s.R'.π j * κ.b.J' * X * κ.b.J) *ᵥ (1 - ∑ j, s.R'.π j) *ᵥ y) e
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ κ.b.J' κ.b.J, jp.a, aux_eq_lem_6404 s.R' j jp.e, Matrix.mul_assoc _ s.ε κ.b.J', jp.c,
      Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this ⊢
    rwa [← mulVec_mulVec, ← mulVec_mulVec, sum_eq_lem_207 s.R' (aux_mem_lem_1712 s.R' jp.e (sum_mem_lem_39 s.R' y)), mulVec_mulVec, Matrix.mul_assoc, jp.b,
      mulVec_mulVec] at this)
  have q0 := κ.b.aux_sym_10091.2.1
  have p0 := ta.2.1
  have := s.aux_sym_638.1.pt.2.2.1
  have := aux_sym_638.pt.2.2.1
  have := s.fl.1.1
  have : NumberField ↥(s.L ⊔ s.L') := {}
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have h_step_20989 : ∀ j, matrixComplexDef_135 (s.L ⊔ s.L' ⊔ i.F) (s.R'.π j) := fun j p r =>
    le_sup_left (a := s.L ⊔ s.L') (le_sup_right (a := s.L) ((aux_sym_638.pr j).2.2.1 p r))
  have h_step_20234 : matrixComplexDef_135 (s.L ⊔ s.L' ⊔ i.F) κ.b.J := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 p r)
  have h_step_42823 : matrixComplexDef_135 (s.L ⊔ s.L' ⊔ i.F) κ.b.J' := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 p r)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ↥(s.L ⊔ s.L' ⊔ i.F), ξ.1 = aux_sym_6817 κ j (a * a'⁻¹) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := ⟨⟨_, sum_mem fun p _ =>
    aux_lem_18471 (aux_lem_18471 (aux_lem_18471 (aux_lem_18471 (aux_lem_18471 (aux_lem_18471 (aux_lem_18471 (h_step_20989 j) h_step_42823) (of_matrix_lem_214 _)) h_step_20234) (sum_of_complex_lem_34 h_step_20989)) h_step_42823) (of_matrix_lem_214 _)) h_step_20234 p p⟩ *
      q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4), by push_cast; rfl⟩
  have h_step_5853 : ∀ σ : ℂ ≃+* ℂ, σ ξ = σ (aux_sym_6817 κ j (a * a'⁻¹)) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := fun σ => by simp [hξ]
  have aux_sym_6754 : 1 ≤ q₁ + q₂ + H := by omega
  have := aux_sym_2638 _ ξ τ.N ((q₁ + q₂ + H : ℕ) ^ (k + 11)) (fun z => by
      have := congrArg Subtype.val z
      rw [hξ] at this
      simp [x0, q0.ne', p0.ne'] at this)
    (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN)) (fun φ => ?_) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, ?_⟩
  · rw [← pow_mul] at this
    norm_cast at this
    exact hN.not_ge (this.trans (Nat.pow_le_pow_right aux_sym_6754 (Nat.mul_le_mul_left _
      ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul s.aux_sym_638.2.2 κ.num.2.2.1)))))
  · obtain ⟨σ, e⟩ := aux_decl_416 _ φ
    have := (ar σ).1.trans hH
    simp only [← e, h_step_5853, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((q₁ + q₂ + H : ℕ) : ℝ) * (q₁ + q₂ + H : ℕ) ^ k * ((q₁ + q₂ + H : ℕ) ^ 6 * (q₁ + q₂ + H : ℕ) ^ 4) := by
          gcongr
          exacts [this.trans (Nat.cast_le.2 (by omega)), by omega, by omega, by omega]
      _ = _ := by ring
  obtain ⟨l, rfl⟩ : ∃ l' : aux_sym_7730, l'.1 = l := ⟨⟨l, Fact.out⟩, rfl⟩
  show ∏ φ : _ →+* ℂ, (τ.v l).ν (φ ξ) ≤ _
  have n1 : ∀ N : ℕ, (τ.v l).ν N ≤ 1 := fun N => (aux_sym_1194 2).2.1 _ _ (isIntegral_natCast N)
  rw [Rat.cast_natCast, aux_sym_2023]
  split_ifs with hl
  · obtain ⟨S, hS, cS⟩ := s.fl.2.2.2.2.2.1 l (τ.v l)
    obtain ⟨-, -, -, aux_sym_6612, -, rc, -⟩ := τ.pl l hl
    have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (aux_decl_269 l)
    have c1 : 0 < c := Module.finrank_pos.trans_le s.aux_sym_638.2.2
    refine aux_sym_4293 _ _ s.aux_sym_638.2.2 hf S hS _ (τ.v l).ν.nonneg ξ A1 (ρ := max (τ.r l) (l.1 ^ τ.a l)⁻¹) (by positivity) ?_ fun σ => ?_
    · obtain e | e := max_choice (τ.r l) (l.1 ^ τ.a l)⁻¹ <;> rw [e]
      exacts [by rwa [← one_div, le_div_iff₀ (by positivity)],
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ A1) (by positivity)]
    have u : (τ.v l).ν (σ ξ) ≤ (τ.v l).ν (σ (aux_sym_6817 κ j (a * a'⁻¹)) * q₁ ^ k) := by
      rw [h_step_5853, map_mul]; exact mul_le_of_le_one_right ((τ.v l).ν.nonneg _) (by exact_mod_cast n1 (q₁ ^ 6 * q₂ ^ 4))
    obtain ⟨u₁, aux_sym_2424⟩ := hk j hj l hl σ
    exact ⟨u.trans (u₁.trans_eq (pow_mul' _ _ _)), fun nb => (aux_sym_2424 fun ⟨ρ, p, e⟩ => nb ((cS ρ p).imp fun _ w =>
      ⟨w.1, fun z m => (e z m).trans (w.2 z m)⟩)).imp u.trans fun w e => u.trans (w e)⟩
  · refine prod_le_one₀ (fun _ _ => (τ.v l).ν.nonneg _) fun φ _ => ?_
    obtain ⟨σ, e⟩ := aux_decl_416 _ φ
    have aux_sym_6886 : ∀ N : ℕ, 0 < N → 0 < (τ.v l).ν N := fun N p => (τ.v l).ν.pos (Nat.cast_ne_zero.2 p.ne')
    have u₁ := aux_sym_6886 _ q0
    have aux_sym_2424 := aux_sym_6886 _ p0
    have h_step_50153 := fun j => of_matrix_complex_lem_83 σ aux_sym_1194 (τ.v l).toVal (aux_sym_638.pr j).2.1 κ.num.1 q0
    have aux_sym_6023 := of_matrix_complex_lem_83 σ aux_sym_1194 (τ.v l).toVal κ.b.rat.2.2.1 dvd_rfl q0
    have h_step_44089 := of_matrix_complex_lem_83 σ aux_sym_1194 (τ.v l).toVal κ.b.rat.2.2.2.1 dvd_rfl q0
    have aux_sym_3389 := sum_lem_36 ((one_le_inv₀ u₁).2 (n1 _)) h_step_50153
    have G : ∀ a a', κ.aux_sym_1065 q₂ a → κ.aux_sym_1065 q₂ a' → aux_sym_8736 (τ.v l).toVal (((τ.v l).ν q₂)⁻¹ * ((τ.v l).ν q₂)⁻¹) (aux_sym_9701 (a * a'⁻¹).1) :=
      fun a a' p p' => by
        rw [← aux_eq_lem_2129 (τ.v l), map_mul, map_inv, aux_lem_13091]
        exact of_matrix_lem_305 _ (((p.2.2 l).1 hl).1.mul ((p'.2.2 l).1 hl).2 (by positivity) (by positivity))
    have := aux_lem_8010 ((((((((h_step_50153 j).mul h_step_44089 (by positivity) (by positivity)).mul (G a a' ta h_step_11456) (by positivity) (by positivity)).mul aux_sym_6023
      (by positivity) (by positivity)).mul aux_sym_3389 (by positivity) (by positivity)).mul h_step_44089 (by positivity) (by positivity)).mul
      (G a' a h_step_11456 ta) (by positivity) (by positivity)).mul aux_sym_6023 (by positivity) (by positivity)) (by positivity)
    rw [← e, h_step_5853, mul_right_comm, map_mul, map_mul, aux_sym_6817, trace_of_matrix_lem, show (a * a'⁻¹)⁻¹ = a' * a⁻¹ by group]
    simp only [of_matrix_lem_197, eq_of_matrix_lem_109, aux_sym_6299, matrix_eq_lem_144, aux_sym_5776, map_mul, map_pow]
    refine mul_le_one₀ ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)) (by positivity)
      (pow_le_one₀ u₁.le (n1 _))
end aux_sym_6671.aux_sym_6929.aux_sym_8460
