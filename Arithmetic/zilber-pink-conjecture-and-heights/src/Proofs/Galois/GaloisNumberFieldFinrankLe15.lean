module
public import Proofs.Measure.MeasureGaloisNumberField335
public import Proofs.Measure.MeasureGaloisNumberField363
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Galois.GaloisNumberFieldPolyLe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

private theorem aux_le_lem_3085 {x : L} {r : ℝ} (h : ∀ φ : L →+* ℂ, ‖φ x‖ ≤ r) :
    NumberField.house x ≤ r :=
  (NumberField.canonicalEmbedding.norm_le_iff x r).2 h

private theorem aux_le_lem_10593 {N a : ℝ} {d : ℕ} (hd : 0 < d) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (h : N ≤ a ^ d) : N ^ ((1 : ℝ) / d) ≤ a := by
  calc N ^ ((1 : ℝ) / d) ≤ (a ^ d) ^ ((1 : ℝ) / d) := Real.rpow_le_rpow hN h (by positivity)
    _ = a := by rw [one_div, Real.pow_rpow_inv_natCast ha hd.ne']

private theorem aux_ne_lem_80 (p : aux_sym_360 L) : p.1.aux_decl_50 ≠ ⊥ := by
  intro h
  have hm : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.aux_decl_50 := ring_hom_mem_lem_6 p.1.ι
  rw [h, Ideal.mem_bot] at hm
  exact (Nat.cast_ne_zero.2 p.1.P.2.ne_zero) hm

namespace aux_sym_7425
variable (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753)

theorem aux_lem_27319 : Disjoint D.Ps D.P₂ := by
  rw [Finset.disjoint_left]
  intro p hp hp2
  exact (D.fld_2683 p hp).2.2.2.2 ((iff_of_finset_lem_12 D.Qs p).1 hp2)

theorem log_sum_eq_lem_11 : ∑ p ∈ D.P₂, w.logCardDef_9 p = Real.log D.N₀ := by
  classical
  have h := finrank_log_mem_of_finset_lem (L := L) D.Qs (fun _ => (1 : ℝ))
  rw [Finset.filter_true_of_mem fun Q hQ => (D.fld_1685 Q hQ).1] at h
  simp only [mul_one] at h
  have hw : ∀ p : aux_sym_360 L, w.logCardDef_9 p = Real.log (p.1.P : ℕ) / Module.finrank ℚ L := by
    intro p
    simp only [Ext.logCardDef_9]
    rw [w.finrank_card_eq_lem]
  simp only [hw]
  rw [show D.P₂ = finsetDef_126 D.Qs from rfl, h, aux_sym_7425.N₀, Nat.cast_prod,
    Real.log_prod (fun Q _ => by exact_mod_cast Q.2.ne_zero)]

open Classical in
theorem aux_lem_15662 (hc : 20 * c₁ + 1 ≤ c) :
    ∃ π : aux_sym_360 L → 𝓞 L, ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.aux_sym_7517 p ≠ ⊥ ∧ D.aux_sym_7517 p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c₁ * ((Ideal.absNorm (D.aux_sym_7517 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
  have aux_sym_9572 : (1 : ℝ) ≤ D.sc.T := by linarith [D.sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) ≤ D.sc.T := by linarith
  have hT' : D.sc'.T = D.sc.T ^ 20 := D.inner'.2.2.2.2.1
  have h_step_44386 : D.sc.T ≤ D.sc.T ^ 20 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_39800 : D.sc'.T ^ c₁ = D.sc.T ^ (20 * c₁) := by rw [hT', ← pow_mul]
  have hd : 0 < Fintype.card w.D := w.card_lem_2
  have hdr : Fintype.card w.D = Module.finrank ℤ (𝓞 L) := by
    rw [w.finrank_card_eq_lem, NumberField.RingOfIntegers.rank]
  have hm0 : 0 < w.m0 := w.fld_2853.fld_2322
  have aux_sym_10160 : (100 : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.hundred
  have h_step_38419 : 0 < D.N₀ := Finset.prod_pos fun Q _ => Q.2.pos
  have hN₀ : (1 : ℝ) ≤ D.N₀ := by exact_mod_cast h_step_38419
  have hu : ∀ α, D.sc.T ^ c ≤ (D.u α : ℝ) := by
    intro α
    have hq : (1 : ℝ) ≤ (D.q₀ : ℝ) ^ ((((D.aux_sym_8806 α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast D.q₀.2.one_lt.le) (by positivity)
    exact le_trans (le_mul_of_one_le_right (pow_nonneg aux_sym_4786 _) hq) (D.fld_2973 α)
  have aux_sym_5406 : D.sc.T ^ (20 * c₁) * D.sc.T ≤ D.sc.T ^ c := by
    rw [← pow_succ]; exact pow_le_pow_right₀ aux_sym_9572 hc
  have h_step_23672 : D.sc.T ^ (20 * c₁) ≤ D.sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_54887 : ∀ α, (D.Ω α : ℝ) = w.m0 * (D.N₀ * D.u α) := by
    intro α; simp only [aux_sym_7425.Ω, aux_sym_7425.M]; push_cast; ring
  have h_step_49701 : Ideal.span {((w.m0 : ℕ) : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hm0.ne'
  have h_step_54498 := fun p : aux_sym_360 L => w.fld_2853.short p.1.aux_decl_50 (aux_ne_lem_80 p)
  choose πs h_step_6277 𝔪 h_step_14183 h_step_25395 hφ using h_step_54498
  refine ⟨fun p => if p ∈ D.Ps then πs p else ((p.1.P : ℕ) : 𝓞 L), ?_⟩
  intro p hp
  by_cases hPs : p ∈ D.Ps
  · have hn : D.aux_sym_7517 p = p.1.aux_decl_50 * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      rw [aux_sym_7425.aux_sym_7517, if_pos hPs]; rfl
    obtain ⟨-, h_step_48520, h_step_44540, -, -⟩ := D.fld_2683 p hPs
    obtain ⟨h_step_208, -, hf⟩ := AuxNs6869.finrank_ideal_le_lem_7 p
    simp only [if_pos hPs]
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have h_step_39703 : ((p.1.P : ℕ) : ℝ) ≤ D.sc.T := le_trans (le_self_pow₀ hP1 hd.ne') h_step_44540
    have h_step_14040 : w.aux_sym_9065 ≤ D.sc.T ^ 20 := le_trans (by linarith) h_step_44386
    have h_step_55367 : (Ideal.absNorm p.1.aux_decl_50 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := by
      rw [h_step_208]; push_cast
      exact pow_le_pow_right₀ hP1 (by rw [w.finrank_card_eq_lem]; exact hf)
    have h_step_36774 : (1 : ℝ) ≤ (Ideal.absNorm p.1.aux_decl_50 : ℝ) := by
      rw [h_step_208]; push_cast; exact one_le_pow₀ hP1
    have aux_sym_5102 : (Ideal.absNorm p.1.aux_decl_50 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ ((p.1.P : ℕ) : ℝ) :=
      aux_le_lem_10593 hd (by positivity) (by linarith) h_step_55367
    have h_step_52970 : (1 : ℝ) ≤ (Ideal.absNorm p.1.aux_decl_50 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) :=
      Real.one_le_rpow h_step_36774 (by positivity)
    have h_step_6146 : w.aux_sym_9065 * ((p.1.P : ℕ) : ℝ) ≤ D.sc.T ^ 20 := by
      calc w.aux_sym_9065 * ((p.1.P : ℕ) : ℝ) ≤ D.sc.T * D.sc.T := mul_le_mul (by linarith) h_step_39703 (by linarith) aux_sym_4786
        _ = D.sc.T ^ 2 := by ring
        _ ≤ D.sc.T ^ 20 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    refine ⟨RingHom.mem_ker.1 (h_step_6277 p), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have h2 : p.1.aux_decl_50 * 𝔪 p = ⊥ := by
        rw [← h_step_14183 p, h0]; exact Ideal.span_singleton_eq_bot.2 rfl
      rcases Ideal.mul_eq_bot.1 h2 with h | h
      · exact aux_ne_lem_80 p h
      · have h3 := h_step_25395 p
        rw [h] at h3
        exact h_step_49701 (le_bot_iff.1 h3)
    · rw [hT']
      refine aux_le_lem_3085 fun φ => ?_
      calc ‖φ (πs p : L)‖
          ≤ w.aux_sym_9065 * (Ideal.absNorm p.1.aux_decl_50 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) := (hφ p φ).1
        _ ≤ w.aux_sym_9065 * ((p.1.P : ℕ) : ℝ) := mul_le_mul_of_nonneg_left aux_sym_5102 (by linarith)
        _ ≤ D.sc.T ^ 20 := h_step_6146
    · rw [hT']
      refine aux_le_lem_3085 fun φ => ?_
      have h1 : 1 ≤ w.aux_sym_9065 * ‖φ (πs p : L)‖ := le_trans h_step_52970 (hφ p φ).2
      have hpos : 0 < ‖φ (πs p : L)‖ := by
        rcases (norm_nonneg (φ (πs p : L))).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at h1; linarith
      rw [map_inv₀, norm_inv, ← one_div, div_le_iff₀ hpos]
      calc (1 : ℝ) ≤ w.aux_sym_9065 * ‖φ (πs p : L)‖ := h1
        _ ≤ D.sc.T ^ 20 * ‖φ (πs p : L)‖ := mul_le_mul_of_nonneg_right h_step_14040 (norm_nonneg _)
    · rw [hn, Ne, Ideal.mul_eq_bot, not_or]; exact ⟨aux_ne_lem_80 p, h_step_49701⟩
    · rw [hn, h_step_14183 p]; exact Ideal.mul_mono_right (h_step_25395 p)
    · intro α
      have hN : (Ideal.absNorm (D.aux_sym_7517 p) : ℝ) ≤ (((p.1.P : ℕ) : ℝ) * w.m0) ^ Fintype.card w.D := by
        rw [hn, map_mul, Ideal.absNorm_span_natCast, ← hdr]; push_cast
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right h_step_55367 (by positivity)
      have hr := aux_le_lem_10593 hd (by positivity) (by positivity) hN
      rw [h_step_39800, h_step_54887 α]
      calc D.sc.T ^ (20 * c₁) * (Ideal.absNorm (D.aux_sym_7517 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
          ≤ D.sc.T ^ (20 * c₁) * (((p.1.P : ℕ) : ℝ) * w.m0) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = (D.sc.T ^ (20 * c₁) * ((p.1.P : ℕ) : ℝ)) * w.m0 := by ring
        _ ≤ (D.sc.T ^ (20 * c₁) * D.sc.T) * w.m0 := by gcongr
        _ ≤ D.u α * w.m0 := by gcongr; exact le_trans aux_sym_5406 (hu α)
        _ ≤ (D.N₀ * D.u α) * w.m0 := by gcongr; exact le_mul_of_one_le_left (by positivity) hN₀
        _ = w.m0 * (D.N₀ * D.u α) := by ring
  · have hP2 : p ∈ D.P₂ := (Finset.mem_union.1 hp).resolve_left hPs
    have hQ : p.1.P ∈ D.Qs := (iff_of_finset_lem_12 D.Qs p).1 hP2
    obtain ⟨-, -, h_step_49029, -⟩ := D.fld_1685 _ hQ
    have hn : D.aux_sym_7517 p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
      rw [aux_sym_7425.aux_sym_7517, if_neg hPs]
    simp only [if_neg hPs]
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have hcast : ((((p.1.P : ℕ) : 𝓞 L)) : L) = ((p.1.P : ℕ) : L) := by simp
    have hmN : w.m0 * D.N₀ ≠ 0 := Nat.mul_ne_zero hm0.ne' h_step_38419.ne'
    refine ⟨RingHom.mem_ker.1 (ring_hom_mem_lem_6 p.1.ι), Nat.cast_ne_zero.2 p.1.P.2.ne_zero, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hT']
      refine aux_le_lem_3085 fun φ => ?_
      rw [hcast, map_natCast, Complex.norm_natCast]
      exact le_trans h_step_49029 h_step_44386
    · rw [hT']
      refine aux_le_lem_3085 fun φ => ?_
      rw [hcast, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
      exact le_trans (inv_le_one_of_one_le₀ hP1) (le_trans aux_sym_9572 h_step_44386)
    · rw [hn, Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hmN
    · rw [hn, Ideal.span_singleton_le_span_singleton]
      exact Nat.cast_dvd_cast (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun Q : Nat.Primes => (Q : ℕ)) hQ) _)
    · intro α
      have hN : (Ideal.absNorm (D.aux_sym_7517 p) : ℝ) ≤ ((w.m0 * D.N₀ : ℕ) : ℝ) ^ Fintype.card w.D := by
        rw [hn, Ideal.absNorm_span_natCast, ← hdr, Nat.cast_pow]
      have hr := aux_le_lem_10593 hd (by positivity) (by positivity) hN
      rw [h_step_39800, h_step_54887 α]
      calc D.sc.T ^ (20 * c₁) * (Ideal.absNorm (D.aux_sym_7517 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
          ≤ D.sc.T ^ (20 * c₁) * ((w.m0 * D.N₀ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = D.sc.T ^ (20 * c₁) * ((w.m0 : ℝ) * D.N₀) := by push_cast; ring
        _ ≤ D.u α * ((w.m0 : ℝ) * D.N₀) := by gcongr; exact le_trans h_step_23672 (hu α)
        _ = w.m0 * (D.N₀ * D.u α) := by ring

end aux_sym_7425
end aux_sym_9833.Field.AuxNs305
