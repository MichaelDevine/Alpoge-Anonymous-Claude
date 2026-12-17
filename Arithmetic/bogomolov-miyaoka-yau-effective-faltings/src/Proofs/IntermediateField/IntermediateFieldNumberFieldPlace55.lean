module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe24
public import Proofs.NumberField.NumberFieldPlaceFinrankExists2

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain aux_sym_4157
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

private theorem of_number_field_place_lem_4 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : AuxStruct253 E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v x, 0 ≤ N v x) :
    AuxStruct253 E Λ N Q' f lam where
  linearIndependent := h.linearIndependent
  span_eq := h.span_eq
  mem := h.mem
  index := by
    obtain ⟨N₀, h0, hle, hs⟩ := h.index
    exact ⟨N₀, h0, hle.trans hQ, hs⟩
  norm_le := h.norm_le
  aux_sym_9849 v c a := (h.aux_sym_9849 v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _))

theorem AuxNs6782.matrix_norm_le_of_number_field_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {Φ : Type} [Finite Φ] {J : ℝ} {S : AuxNs6782 F K Φ} {E : Submodule F K}
    {k m n D B : ℕ} {u : Fin m → K} (hΦ : Nat.card Φ ≤ b) (hm : m ≤ b) (hn : n ≤ b) (hB : B ≤ b)
    (hd : finrank ℚ F ≤ b) (h_step_25156 : n * D ≤ B) (hdisc : Real.log (discr F).natAbs ≤ max 1 J)
    (hE : S.SubmoduleStruct E k n D) (hu : LinearIndependent F u) (h_step_26873 : Submodule.span F (Set.range u) = E)
    (aux_sym_6778 : ∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → (auxDef_6454 F J).aux_decl_80.size
      ((S.frame c).polyTraceDef (∏ a, (S.frame c).triv k (u a) ^ γ a)) ≤ b) :
    ∃ (f : Fin m → K) (lam : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) F),
      AuxStruct253 E (S.aux_decl_422 E k) (S.norm B k)
        ((aux_sym_1727^[2] G b : ℕ) * ((discr F).natAbs : ℝ) ^ aux_sym_1727^[2] G b) f lam ∧
      (∀ a, f a = ∑ c, P a c • u c) ∧ (∀ a c, (auxDef_6454 F J).size (P a c) ≤ aux_sym_1727^[2] G b) ∧
      ∀ a, 0 < lam a ∧ |Real.log (lam a)| ≤ (aux_sym_1727^[2] G b : ℕ) * max 1 J := by
  set L := max 1 J with h_step_47527
  have hL : (1 : ℝ) ≤ L := le_max_left _ _
  have hH := hG.aux_sym_1727
  set c := aux_sym_1727 G b with h_step_47321
  set q := aux_sym_1727^[2] G b with h_step_4024
  have aux_sym_514 : 2 ≤ c := by have := hH.aux_le_lem_2123 b; omega
  have h_step_22870 : G^[1 + 40] b ≤ c := hG.aux_le_lem_498 (by norm_num) le_rfl
  have h_step_9736 : 11 * c ≤ q := by
    have h1 : c ≤ (aux_sym_1727 G)^[2] b := hH.up (i := 1) le_rfl (by omega)
    have h2 : 11 ≤ (aux_sym_1727 G)^[2] b := hH.aux_le_lem_107 (i := 0) (by norm_num)
    exact hG.aux_le_lem_2422 (k := 1) (n := 3) (by norm_num) (hH.aux_sym_351 h2 h1)
  obtain ⟨M, hM, h_step_12413⟩ := AuxNs6782.norm_log_le_of_number_field_lem_2 hG (i := 1) (hG.aux_sym_224 1 hΦ) (hG.aux_sym_224 1 hm)
    (hG.aux_sym_224 1 hn) (hG.aux_sym_224 1 hB) (hG.aux_sym_224 1 hd) h_step_25156 hE hu h_step_26873
    fun c γ hγ j => (auxDef_6454 F J).aux_le_lem_10105 hG (i := 0) (aux_sym_6778 c γ hγ) j
  obtain ⟨f, lam, hf⟩ := h_step_12413.aux_lem_14362 hG hd hm (fun v s t => AuxNs6782.norm_le_lem_8 s t)
    (fun v a s => AuxNs6782.aux_eq_lem_118 a s)
  obtain ⟨P, -, hP, -, h_step_35345, -⟩ := h_step_12413.aux_lem_1217 hf
  have hD1 : (1 : ℝ) ≤ ((discr F).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero F)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have aux_sym_10160 : (c : ℝ) ≤ c * L := le_mul_of_one_le_right hc0.le hL
  have h_step_6634 : Real.log ((c : ℝ) * ((discr F).natAbs : ℝ) ^ c) ≤ 2 * (c * L) := by
    rw [Real.log_mul hc0.ne' (pow_ne_zero _ (by positivity)), Real.log_pow]
    have h1 := Real.log_le_self hc0.le
    have h2 := mul_le_mul_of_nonneg_left hdisc hc0.le
    linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast h_step_12413.pos
  have h_step_14570 : Real.log M ≤ c * L :=
    hM.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_22870) (zero_le_one.trans hL))
  have h_step_2446 := Real.log_nonneg hM1
  have h_step_960 : 11 * (c * L) ≤ q * L := by
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_9736 : ((11 * c : ℕ) : ℝ) ≤ q) (zero_le_one.trans hL)
    push_cast at this
    linarith
  have h_step_38287 : c ≤ q := by omega
  refine ⟨f, lam, P, of_number_field_place_lem_4 hf ?_ fun v x => AuxNs6782.norm_le_lem_4 x, hP,
    fun a i => aux_iff_lem_399.mpr ((h_step_35345 a i).trans (by linarith)), fun a => ?_⟩
  · exact mul_le_mul (by exact_mod_cast h_step_38287) (pow_le_pow_right₀ hD1 h_step_38287) (by positivity) (by positivity)
  have hlo := h_step_12413.aux_le_lem_3057 hf a
  have hhi := h_step_12413.aux_le_lem_67 hf a
  have aux_sym_7333 : (0 : ℝ) < M := by exact_mod_cast h_step_12413.pos
  have hpos : 0 < lam a := lt_of_lt_of_le (by positivity) hlo
  refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have := Real.log_le_log (by positivity) hlo
    rw [Real.log_inv, Real.log_pow] at this
    push_cast at this
    linarith
  · have := Real.log_le_log hpos hhi
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith

end aux_sym_5167.aux_sym_3096
