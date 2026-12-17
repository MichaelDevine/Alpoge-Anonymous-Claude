module
public import Proofs.Galois.GaloisNumberFieldMatrix28
public import Proofs.Matrix.MatrixDetIdealDefs
public import Proofs.Matrix.MatrixIdealEnnreal
public import Proofs.Galois.GaloisNumberFieldMatrix39
public import Proofs.Galois.GaloisNumberFieldMatrix29
public import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field.GaloisNumberFieldNs16
open aux_sym_4249

section Norm
variable {L : Type} [Field L] [NumberField L]

theorem ideal_ne_zero_lem_13 {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) (val : 𝓞 L → ℕ)
    (aux_sym_1515 : ∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : 𝓞 L) = 1)
    (ε : ℕ → 𝓞 L) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → ε N ∈ h_step_53303 ^ N) :
    ∃ a : 𝓞 L, a ≠ 0 ∧ val a = 1 ∧ a ∈ 𝔓 ∧ a ∉ 𝔓 ^ 2 ∧
      ∀ h_step_53303 : Ideal (𝓞 L), h_step_53303.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → a ∉ h_step_53303 := by
  have hp0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 P.2.ne_zero
  have hp1 : ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    have := (aux_sym_1515 _ hp0 1).2 (by rw [hP])
    rwa [pow_one] at this
  have hp2 : ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := fun h2 => by
    have := (aux_sym_1515 _ hp0 2).1 h2
    rw [hP] at this
    omega
  have hdiff : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) ∈ 𝔓 ^ 2 := by
    have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) = (((P : ℕ) : 𝓞 L) - 1) * (ε 2 - 1) := by ring
    rw [e]
    exact Ideal.mul_mem_left _ _ (aux_sym_3785 2)
  have aux_sym_2090 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∉ 𝔓 ^ 2 := fun h2 => by
    have := (𝔓 ^ 2).sub_mem h2 hdiff
    rw [sub_sub_cancel] at this
    exact hp2 this
  have aux_sym_4153 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∈ 𝔓 := by
    have h1 := 𝔓.add_mem (Ideal.pow_le_self two_ne_zero hdiff) hp1
    rwa [sub_add_cancel] at h1
  have ha0 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ≠ 0 := fun h0 => aux_sym_2090 (by rw [h0]; exact Submodule.zero_mem _)
  refine ⟨_, ha0, ?_, aux_sym_4153, aux_sym_2090, ?_⟩
  · have h1 := (aux_sym_1515 _ ha0 1).1 (by rwa [pow_one])
    have h2 : ¬ 2 ≤ val (((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2)) := fun h => aux_sym_2090 ((aux_sym_1515 _ ha0 2).2 h)
    omega
  · intro h_step_53303 h_step_5767 hp' _hne hmem
    have he : ε 2 ∈ h_step_53303 := Ideal.pow_le_self two_ne_zero (hε0 2 h_step_53303 h_step_5767 hp' _hne)
    have h1 : (1 : 𝓞 L) ∈ h_step_53303 := by
      have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) * ε 2 + ε 2 = 1 := by ring
      rw [← e]
      exact h_step_53303.add_mem (h_step_53303.sub_mem hmem (h_step_53303.mul_mem_left _ he)) he
    exact h_step_5767.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem norm_eq_of_ideal_card_lem {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) {f : ℕ}
    (hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ f) (a : 𝓞 L) (ha0 : a ≠ 0) (aux_sym_4153 : a ∈ 𝔓) (aux_sym_2090 : a ∉ 𝔓 ^ 2)
    (h_step_25512 : ∀ h_step_53303 : Ideal (𝓞 L), h_step_53303.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → a ∉ h_step_53303) :
    padicValInt P (Algebra.norm ℤ a) = f := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨I, hI⟩ : 𝔓 ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 aux_sym_4153)
  have haI : a ∈ 𝔓 * I := hI ▸ Ideal.mem_span_singleton_self a
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hI
    exact ha0 hI
  have hcop : I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} = ⊤ := by
    by_contra aux_sym_8036
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
    have hIm : I ≤ m := le_sup_left.trans hle
    have h_step_1237 : ((P : ℕ) : 𝓞 L) ∈ m := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have h_step_29674 : 𝔓 * I ≤ I := Ideal.mul_le_right
    have ham : a ∈ m := hIm (h_step_29674 haI)
    by_cases h_step_29350 : m = 𝔓
    · rw [h_step_29350] at hIm
      exact aux_sym_2090 (by rw [pow_two]; exact Ideal.mul_mono_right hIm haI)
    · exact h_step_25512 m hm.isPrime h_step_1237 h_step_29350 ham
  have h_step_11975 : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 hI0
  haveI : Finite (𝓞 L ⧸ I) := (Ideal.absNorm_ne_zero_iff I).1 h_step_11975
  have hnd : ¬ (P : ℕ) ∣ Ideal.absNorm I := by
    intro hd
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 L ⧸ I) (P : ℕ) hd
    have h1 : (1 : 𝓞 L) ∈ I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} := hcop ▸ Submodule.mem_top
    obtain ⟨i, hi, z, hz, h_step_42376⟩ := Submodule.mem_sup.1 h1
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hu : Ideal.Quotient.mk I y * ((P : ℕ) : 𝓞 L ⧸ I) = 1 := by
      have e : Ideal.Quotient.mk I (i + y * ((P : ℕ) : 𝓞 L)) = 1 := by rw [h_step_42376, map_one]
      rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hi, zero_add, map_mul, map_natCast] at e
    have hPx : ((P : ℕ) : 𝓞 L ⧸ I) * x = 0 := by
      rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
    have hx0 : x = 0 := by
      calc x = (Ideal.Quotient.mk I y * ((P : ℕ) : 𝓞 L ⧸ I)) * x := by rw [hu, one_mul]
        _ = 0 := by rw [mul_assoc, hPx, mul_zero]
    rw [hx0, addOrderOf_zero] at hx
    exact P.2.one_lt.ne hx
  have hnorm : (Algebra.norm ℤ a).natAbs = (P : ℕ) ^ f * Ideal.absNorm I := by
    rw [← Ideal.absNorm_span_singleton, hI, map_mul, Ideal.absNorm_apply 𝔓, Submodule.cardQuot_apply, hcard]
  rw [padicValInt, hnorm, padicValNat.mul (pow_ne_zero _ P.2.ne_zero) h_step_11975, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd, add_zero]

end Norm

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : aux_sym_360 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (aux_sym_10660 : AuxNs521 (h.A.pl p.1.P).T h.ω p.1.P p.1.aux_decl_50 u f)

include aux_sym_10660 in
theorem ennreal_of_ideal_card_lem (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.rel (h.A.aux_sym_2528 p.1.P (h.e κ S) ⊓ u κ) ((h.A.pl p.1.P).T.aux_sym_9569 1 (u κ)) =
      ENNReal.ofReal ((f : ℝ) * aux_sym_3844.aux_sym_6360 S) := by
  classical
  haveI : p.1.aux_decl_50.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.AuxNs4 p.1.P := h.aux_lem_16573 p.1.P
  have hε' : idealDef_36 (p.1.P : ℕ) (fun N => 1 - ε N) := fun N => by
    obtain ⟨h1, h2⟩ := hε N
    beta_reduce
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]
      exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact neg_mem h2
  obtain ⟨a, ha0, hva, aux_sym_4153, aux_sym_2090, h_step_25512⟩ :=
    ideal_ne_zero_lem_13 (P := p.1.P) p.1.aux_decl_50 aux_sym_10660.val aux_sym_10660.aux_sym_1310 aux_sym_10660.fld_2623 ε aux_sym_3785 hε0
  have hnorm := norm_eq_of_ideal_card_lem (P := p.1.P) p.1.aux_decl_50 hcard a ha0 aux_sym_4153 aux_sym_2090 h_step_25512
  have h_step_4123 : (a : L) ≠ 0 := fun h0 => ha0 (by exact_mod_cast h0)
  have h_step_13495 := h.matrix_norm_lem p.1.P S a ha0
  rw [hnorm] at h_step_13495
  unfold aux_sym_279.matrixEnnrealNnrealDef_2 at h_step_13495
  rw [← h.eq_of_matrix_lem_608, Ext.matrix_eq_lem_77, h.aux_eq_lem_256 S h_step_4123] at h_step_13495
  have h_step_44554 := (h.A.fld_288 p.1.P (h.e κ S)).1
  have hBs := h.aux_lem_20121 p.1.P S
  have aux_sym_10764 := aux_lem_30762 (h.A.pl p.1.P).T h.ω hT hε hu (κ := κ)
  have h_step_46294 := aux_lem_30762 (h.A.pl p.1.P).T h.ω hT hε' hu' (κ := κ)
  have hcompl := aux_eq_lem_4007 (h.A.pl p.1.P).T h.ω hT hε hu hu' (κ := κ)
  generalize h.A.aux_sym_2528 p.1.P (h.e κ S) = B at h_step_13495 h_step_44554 hBs ⊢
  have h_step_54257 : (h.A.pl p.1.P).T.rel B (matrixDef_268 (h.A.pl p.1.P).T h.ω a B) =
      (f : ℝ≥0∞) * ENNReal.ofReal (aux_sym_3844.aux_sym_6360 S) := h_step_13495
  have h_step_44814 : B ⊓ u κ ∈ (h.A.pl p.1.P).T.C (κ × h.D) := Sublattice.inf_mem h_step_44554.1 aux_sym_10764.1.1
  have h_step_29445 : B ⊓ u' κ ∈ (h.A.pl p.1.P).T.C (κ × h.D) := Sublattice.inf_mem h_step_44554.1 h_step_46294.1.1
  have h_step_13849 : (h.A.pl p.1.P).T.AuxNs94 (B ⊓ u κ) := h_step_44554.aux_decl_208 aux_sym_10764.1
  have hX : matrixDef_268 (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) = (h.A.pl p.1.P).T.aux_sym_9569 1 (B ⊓ u κ) := by
    have e := eq_of_ideal_lem_45 (h.A.pl p.1.P).T h.ω hT hε p.1.aux_decl_50 aux_sym_10660.val aux_sym_10660.aux_sym_1310 aux_sym_10660.fld_2623 aux_sym_3785 hε0 hu
      (B ⊓ u κ) h_step_44814 (aux_lem_28661 hBs aux_sym_10764.2) 0
      (by rw [neg_zero, aux_sym_223.aux_eq_lem_845 aux_sym_10764.1.1]; exact inf_le_right) a ha0
    rw [e, hva, Nat.cast_one]
  have hY : matrixDef_268 (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) = B ⊓ u' κ :=
    eq_of_ideal_lem_55 (h.A.pl p.1.P).T h.ω hT hε p.1.aux_decl_50 aux_sym_3785 hε0 hu' (B ⊓ u' κ) h_step_29445
      (aux_lem_28661 hBs h_step_46294.2) 0 (by rw [neg_zero, aux_sym_223.aux_eq_lem_845 h_step_46294.1.1]; exact inf_le_right) a h_step_25512
  have hsplit := aux_lem_1285 (h.A.pl p.1.P).T h.ω hT hε hu hu' B h_step_44554.1 hBs h_step_44554.2.1
  have aux_sym_5060 : matrixDef_268 (h.A.pl p.1.P).T h.ω a B = (h.A.pl p.1.P).T.aux_sym_9569 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) := by
    have e : matrixDef_268 (h.A.pl p.1.P).T h.ω a ((B ⊓ u κ) ⊔ (B ⊓ u' κ)) =
        matrixDef_268 (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) ⊔ matrixDef_268 (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) :=
      AuxStruct26.Sub.of_matrix_lem_4 _ _ _
    rw [← hsplit, hX, hY] at e
    exact e
  rw [aux_sym_5060] at h_step_54257
  have h_step_24073 : (h.A.pl p.1.P).T.aux_sym_9569 1 (B ⊓ u κ) ≤ B ⊓ u κ :=
    (h.A.pl p.1.P).T.aux_sym_2354 1 zero_le_one _ h_step_44814
  have h_step_53582 : (h.A.pl p.1.P).T.aux_sym_9569 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ∈ (h.A.pl p.1.P).T.C (κ × h.D) :=
    Sublattice.sup_mem ((h.A.pl p.1.P).T.aux_sym_7336 1 _ h_step_44814) h_step_29445
  have h_step_44618 : auxDef_13445 (h.A.pl p.1.P).T h.ω ((h.A.pl p.1.P).T.aux_sym_9569 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) := by
    rw [← aux_sym_5060]
    exact of_matrix_lem_53 _ hBs
  have h_step_11432 : (h.A.pl p.1.P).T.aux_sym_9569 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ≤ (h.A.pl p.1.P).T.o.pow (κ × h.D) :=
    (sup_le (h_step_24073.trans inf_le_left) inf_le_left).trans h_step_44554.2.1
  have hrel := aux_eq_lem_1034 (h.A.pl p.1.P).T h.ω hT hε hu hu' B _ h_step_44554.1 hBs h_step_44554.2.1 h_step_53582 h_step_44618 h_step_11432
  have hm1 : ((h.A.pl p.1.P).T.aux_sym_9569 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u κ = (h.A.pl p.1.P).T.aux_sym_9569 1 (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ (h_step_24073.trans inf_le_right)]
    have e : B ⊓ u' κ ⊓ u κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    rw [e, sup_bot_eq]
  have aux_sym_3668 : ((h.A.pl p.1.P).T.aux_sym_9569 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u' κ = B ⊓ u' κ := by
    rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right]
    have e : (h.A.pl p.1.P).T.aux_sym_9569 1 (B ⊓ u κ) ⊓ u' κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans (h_step_24073.trans inf_le_right)) inf_le_right
    rw [e, sup_bot_eq]
  rw [hm1, aux_sym_3668, AuxNs2399.aux_eq_zero_lem_1373, add_zero] at hrel
  have hcong : (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.aux_sym_9569 1 (u κ)) =
      (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.aux_sym_9569 1 (B ⊓ u κ)) := by
    apply AuxNs2399.aux_eq_lem_146
    rw [inf_eq_right.2 h_step_24073]
    apply le_antisymm
    · rw [← h_step_13849.2.2 1 zero_le_one]
      exact inf_le_inf_left _ ((aux_sym_223.aux_sym_4375 1 aux_sym_10764.1.1 aux_sym_223.aux_mem_lem_2553).2 aux_sym_10764.1.2.1)
    · exact le_inf h_step_24073 ((aux_sym_223.aux_sym_4375 1 h_step_44814 aux_sym_10764.1.1).2 inf_le_right)
  rw [hcong, ← hrel, h_step_54257, ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast]

end aux_sym_9833.Field.GaloisNumberFieldNs16
