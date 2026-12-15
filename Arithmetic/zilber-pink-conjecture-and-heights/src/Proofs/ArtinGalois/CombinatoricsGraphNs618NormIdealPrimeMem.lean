module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618StableArtinGalois2694
public import Proofs.WittSubspace.FieldArtinGaloisStable
public import Proofs.WittSubspace.FieldMatrixDvdIdeal
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs50
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PadicMatrixEq
public import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNormNs
open PlacedTensorLiouville

section Norm
variable {L : Type} [Field L] [NumberField L]

theorem ideal_prime_mem_lem_26 {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) (val : 𝓞 L → ℕ)
    (zmodDef_48 : ∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : 𝓞 L) = 1)
    (ε : ℕ → 𝓞 L) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → ε N ∈ h_ideal_hyp_140 ^ N) :
    ∃ a : 𝓞 L, a ≠ 0 ∧ val a = 1 ∧ a ∈ 𝔓 ∧ a ∉ 𝔓 ^ 2 ∧
      ∀ h_ideal_hyp_140 : Ideal (𝓞 L), h_ideal_hyp_140.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → a ∉ h_ideal_hyp_140 := by
  have hp0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 P.2.ne_zero
  have hp1 : ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    have := (zmodDef_48 _ hp0 1).2 (by rw [hP])
    rwa [pow_one] at this
  have hp2 : ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := fun h2 => by
    have := (zmodDef_48 _ hp0 2).1 h2
    rw [hP] at this
    omega
  have hdiff : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) ∈ 𝔓 ^ 2 := by
    have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) = (((P : ℕ) : 𝓞 L) - 1) * (ε 2 - 1) := by ring
    rw [e]
    exact Ideal.mul_mem_left _ _ (prop_fld_734 2)
  have matrix_linear_eq_lem_2406 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∉ 𝔓 ^ 2 := fun h2 => by
    have := (𝔓 ^ 2).sub_mem h2 hdiff
    rw [sub_sub_cancel] at this
    exact hp2 this
  have polynomial_rings_lt_lem_106 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∈ 𝔓 := by
    have h1 := 𝔓.add_mem (Ideal.pow_le_self two_ne_zero hdiff) hp1
    rwa [sub_add_cancel] at h1
  have ha0 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ≠ 0 := fun h0 => matrix_linear_eq_lem_2406 (by rw [h0]; exact Submodule.zero_mem _)
  refine ⟨_, ha0, ?_, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406, ?_⟩
  · have h1 := (zmodDef_48 _ ha0 1).1 (by rwa [pow_one])
    have h2 : ¬ 2 ≤ val (((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2)) := fun h => matrix_linear_eq_lem_2406 ((zmodDef_48 _ ha0 2).2 h)
    omega
  · intro h_ideal_hyp_140 h_step_hyp_6608 hp' _hne hmem
    have he : ε 2 ∈ h_ideal_hyp_140 := Ideal.pow_le_self two_ne_zero (hε0 2 h_ideal_hyp_140 h_step_hyp_6608 hp' _hne)
    have h1 : (1 : 𝓞 L) ∈ h_ideal_hyp_140 := by
      have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) * ε 2 + ε 2 = 1 := by ring
      rw [← e]
      exact h_ideal_hyp_140.add_mem (h_ideal_hyp_140.sub_mem hmem (h_ideal_hyp_140.mul_mem_left _ he)) he
    exact h_step_hyp_6608.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem padic_val_eq_of_ideal_prime_lem {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) {f : ℕ}
    (hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ f) (a : 𝓞 L) (ha0 : a ≠ 0) (polynomial_rings_lt_lem_106 : a ∈ 𝔓) (matrix_linear_eq_lem_2406 : a ∉ 𝔓 ^ 2)
    (h_step_hyp_28866 : ∀ h_ideal_hyp_140 : Ideal (𝓞 L), h_ideal_hyp_140.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → a ∉ h_ideal_hyp_140) :
    padicValInt P (Algebra.norm ℤ a) = f := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨I, hI⟩ : 𝔓 ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 polynomial_rings_lt_lem_106)
  have haI : a ∈ 𝔓 * I := hI ▸ Ideal.mem_span_singleton_self a
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hI
    exact ha0 hI
  have hcop : I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
    have hIm : I ≤ m := le_sup_left.trans hle
    have h_step_hyp_1450 : ((P : ℕ) : 𝓞 L) ∈ m := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have h_ideal_le_hyp_12 : 𝔓 * I ≤ I := Ideal.mul_le_right
    have ham : a ∈ m := hIm (h_ideal_le_hyp_12 haI)
    by_cases h_step_hyp_33316 : m = 𝔓
    · rw [h_step_hyp_33316] at hIm
      exact matrix_linear_eq_lem_2406 (by rw [pow_two]; exact Ideal.mul_mono_right hIm haI)
    · exact h_step_hyp_28866 m hm.isPrime h_step_hyp_1450 h_step_hyp_33316 ham
  have h_nonempty_hyp_8 : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 hI0
  haveI : Finite (𝓞 L ⧸ I) := (Ideal.absNorm_ne_zero_iff I).1 h_nonempty_hyp_8
  have hnd : ¬ (P : ℕ) ∣ Ideal.absNorm I := by
    intro hd
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 L ⧸ I) (P : ℕ) hd
    have h1 : (1 : 𝓞 L) ∈ I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} := hcop ▸ Submodule.mem_top
    obtain ⟨i, hi, z, hz, h_step_hyp_47904⟩ := Submodule.mem_sup.1 h1
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hu : Ideal.Quotient.mk I y * ((P : ℕ) : 𝓞 L ⧸ I) = 1 := by
      have e : Ideal.Quotient.mk I (i + y * ((P : ℕ) : 𝓞 L)) = 1 := by rw [h_step_hyp_47904, map_one]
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
  rw [padicValInt, hnorm, padicValNat.mul (pow_ne_zero _ P.2.ne_zero) h_nonempty_hyp_8, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd, add_zero]

end Norm

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : CoreArithmeticNs226 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (val_fld_6550 : ArtinGaloisStableNs (h.A.pl p.1.P).T h.ω p.1.P p.1.prime_eventually_lem u f)

include val_fld_6550 in
theorem artin_galois_prop_of_ideal_prime_lem_22 (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.rel (h.A.IsPolynomialRingsExistsPred102 p.1.P (h.e κ S) ⊓ u κ) ((h.A.pl p.1.P).T.tensorPower 1 (u κ)) =
      ENNReal.ofReal ((f : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S) := by
  classical
  haveI : p.1.prime_eventually_lem.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.MatrixLinearNs p.1.P := h.matrix_eq_of_prime_lem_10 p.1.P
  have hε' : IsIdealMemPred8 (p.1.P : ℕ) (fun N => 1 - ε N) := fun N => by
    obtain ⟨h1, h2⟩ := hε N
    beta_reduce
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]
      exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact neg_mem h2
  obtain ⟨a, ha0, hva, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406, h_step_hyp_28866⟩ :=
    ideal_prime_mem_lem_26 (P := p.1.P) p.1.prime_eventually_lem val_fld_6550.val val_fld_6550.matrix_linear_prop_lem_254 val_fld_6550.val_fld_5942 ε prop_fld_734 hε0
  have hnorm := padic_val_eq_of_ideal_prime_lem (P := p.1.P) p.1.prime_eventually_lem hcard a ha0 polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 h_step_hyp_28866
  have h_lt_hyp_154 : (a : L) ≠ 0 := fun h0 => ha0 (by exact_mod_cast h0)
  have h_eq_hyp_2368 := h.padic_val_matrix_eq_of_prime_lem p.1.P S a ha0
  rw [hnorm] at h_eq_hyp_2368
  unfold MatrixLinearNs110.matrixMatrixPrimeDef at h_eq_hyp_2368
  rw [← h.artin_galois_eq_of_matrix_lem_72, Ext.matrix_eq_lem_678, h.matrix_linear_eq_lem_216 S h_lt_hyp_154] at h_eq_hyp_2368
  have h_eq_hyp_7758 := (h.A.prop_fld_224 p.1.P (h.e κ S)).1
  have hBs := h.artin_galois_prop_of_prime_lem_58 p.1.P S
  have mvpoly_poly_ideal_exists_lem_42 := witt_subspace_prop_of_prime_lem_80 (h.A.pl p.1.P).T h.ω hT hε hu (κ := κ)
  have h_eq_hyp_8056 := witt_subspace_prop_of_prime_lem_80 (h.A.pl p.1.P).T h.ω hT hε' hu' (κ := κ)
  have hcompl := witt_subspace_eq_of_prime_lem_26 (h.A.pl p.1.P).T h.ω hT hε hu hu' (κ := κ)
  generalize h.A.IsPolynomialRingsExistsPred102 p.1.P (h.e κ S) = B at h_eq_hyp_2368 h_eq_hyp_7758 hBs ⊢
  have h_eq_hyp_9506 : (h.A.pl p.1.P).T.rel B (matrixDef_708 (h.A.pl p.1.P).T h.ω a B) =
      (f : ℝ≥0∞) * ENNReal.ofReal (ConvexMeasureNs826.matrixLinearDef_900 S) := h_eq_hyp_2368
  have h_mem_hyp_3454 : B ⊓ u κ ∈ (h.A.pl p.1.P).T.C (κ × h.D) := Sublattice.inf_mem h_eq_hyp_7758.1 mvpoly_poly_ideal_exists_lem_42.1.1
  have h_mem_hyp_2250 : B ⊓ u' κ ∈ (h.A.pl p.1.P).T.C (κ × h.D) := Sublattice.inf_mem h_eq_hyp_7758.1 h_eq_hyp_8056.1.1
  have h_eq_hyp_2434 : (h.A.pl p.1.P).T.ConvexMeasureNs26 (B ⊓ u κ) := h_eq_hyp_7758.convex_measure_prop_lem_8 mvpoly_poly_ideal_exists_lem_42.1
  have hX : matrixDef_708 (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) = (h.A.pl p.1.P).T.tensorPower 1 (B ⊓ u κ) := by
    have e := witt_subspace_prop_of_ideal_prime_lem (h.A.pl p.1.P).T h.ω hT hε p.1.prime_eventually_lem val_fld_6550.val val_fld_6550.matrix_linear_prop_lem_254 val_fld_6550.val_fld_5942 prop_fld_734 hε0 hu
      (B ⊓ u κ) h_mem_hyp_3454 (artin_galois_prop_lem_2694 hBs mvpoly_poly_ideal_exists_lem_42.2) 0
      (by rw [neg_zero, Closed2.convex_measure_mem_lem_46 mvpoly_poly_ideal_exists_lem_42.1.1]; exact inf_le_right) a ha0
    rw [e, hva, Nat.cast_one]
  have hY : matrixDef_708 (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) = B ⊓ u' κ :=
    witt_subspace_prop_of_ideal_prime_lem_6 (h.A.pl p.1.P).T h.ω hT hε p.1.prime_eventually_lem prop_fld_734 hε0 hu' (B ⊓ u' κ) h_mem_hyp_2250
      (artin_galois_prop_lem_2694 hBs h_eq_hyp_8056.2) 0 (by rw [neg_zero, Closed2.convex_measure_mem_lem_46 h_eq_hyp_8056.1.1]; exact inf_le_right) a h_step_hyp_28866
  have hsplit := witt_subspace_eq_lem_110 (h.A.pl p.1.P).T h.ω hT hε hu hu' B h_eq_hyp_7758.1 hBs h_eq_hyp_7758.2.1
  have mvpoly_poly_coeff_eq_lem_106 : matrixDef_708 (h.A.pl p.1.P).T h.ω a B = (h.A.pl p.1.P).T.tensorPower 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) := by
    have e : matrixDef_708 (h.A.pl p.1.P).T h.ω a ((B ⊓ u κ) ⊔ (B ⊓ u' κ)) =
        matrixDef_708 (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) ⊔ matrixDef_708 (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) :=
      CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _
    rw [← hsplit, hX, hY] at e
    exact e
  rw [mvpoly_poly_coeff_eq_lem_106] at h_eq_hyp_9506
  have h_le_hyp_6710 : (h.A.pl p.1.P).T.tensorPower 1 (B ⊓ u κ) ≤ B ⊓ u κ :=
    (h.A.pl p.1.P).T.polynomial_rings_le_lem_388 1 zero_le_one _ h_mem_hyp_3454
  have h_mem_hyp_4160 : (h.A.pl p.1.P).T.tensorPower 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ∈ (h.A.pl p.1.P).T.C (κ × h.D) :=
    Sublattice.sup_mem ((h.A.pl p.1.P).T.submodule_lt_lem_10 1 _ h_mem_hyp_3454) h_mem_hyp_2250
  have h_step_hyp_50418 : IsMatrixLePred38 (h.A.pl p.1.P).T h.ω ((h.A.pl p.1.P).T.tensorPower 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) := by
    rw [← mvpoly_poly_coeff_eq_lem_106]
    exact artin_galois_prop_of_matrix_lem_4 _ hBs
  have h_le_hyp_3102 : (h.A.pl p.1.P).T.tensorPower 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ≤ (h.A.pl p.1.P).T.o.pow (κ × h.D) :=
    (sup_le (h_le_hyp_6710.trans inf_le_left) inf_le_left).trans h_eq_hyp_7758.2.1
  have hrel := witt_subspace_eq_of_prime_lem_8 (h.A.pl p.1.P).T h.ω hT hε hu hu' B _ h_eq_hyp_7758.1 hBs h_eq_hyp_7758.2.1 h_mem_hyp_4160 h_step_hyp_50418 h_le_hyp_3102
  have hm1 : ((h.A.pl p.1.P).T.tensorPower 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u κ = (h.A.pl p.1.P).T.tensorPower 1 (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ (h_le_hyp_6710.trans inf_le_right)]
    have e : B ⊓ u' κ ⊓ u κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    rw [e, sup_bot_eq]
  have matrix_linear_eq_zero_lem_508 : ((h.A.pl p.1.P).T.tensorPower 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u' κ = B ⊓ u' κ := by
    rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right]
    have e : (h.A.pl p.1.P).T.tensorPower 1 (B ⊓ u κ) ⊓ u' κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans (h_le_hyp_6710.trans inf_le_right)) inf_le_right
    rw [e, sup_bot_eq]
  rw [hm1, matrix_linear_eq_zero_lem_508, MatrixLinearNs938.matrix_linear_eq_zero_lem_1078, add_zero] at hrel
  have hcong : (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.tensorPower 1 (u κ)) =
      (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.tensorPower 1 (B ⊓ u κ)) := by
    apply MatrixLinearNs938.matrix_linear_le_lem_34
    rw [inf_eq_right.2 h_le_hyp_6710]
    apply le_antisymm
    · rw [← h_eq_hyp_2434.2.2 1 zero_le_one]
      exact inf_le_inf_left _ ((Closed2.submodule_abs_le_lem_32 1 mvpoly_poly_ideal_exists_lem_42.1.1 Closed2.convex_measure_le_lem_3976).2 mvpoly_poly_ideal_exists_lem_42.1.2.1)
    · exact le_inf h_le_hyp_6710 ((Closed2.submodule_abs_le_lem_32 1 h_mem_hyp_3454 mvpoly_poly_ideal_exists_lem_42.1.1).2 inf_le_right)
  rw [hcong, ← hrel, h_eq_hyp_9506, ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast]

end AnalyticZeroFree.Field.ArtinGaloisNormNs
