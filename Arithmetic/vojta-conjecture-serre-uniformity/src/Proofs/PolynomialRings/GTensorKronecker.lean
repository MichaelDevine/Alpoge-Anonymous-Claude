module
public import Proofs.AbelianHeights.AbelianHeightsNs304FieldMatrixLinearNs2774
public import Proofs.CoreArithmetic.CoreArithmeticNs1176NatDegEq
public import Proofs.CombinatoricsGraph.ModularFormPolyCoeffLe

@[expose] public section

open UpperHalfPlane Polynomial ModularForm CoreArithmeticNs1176 Corollaries
open scoped MatrixGroups

namespace AbelianHeightsNs304.G
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {l : ℕ}

def tensorKronecker (l : ℕ) (x y z : R) (w : ℕ → R) : R[X] :=
  (C (x ^ (l * l - 1)) * X - C z) * ∏ b ∈ Finset.range l, (X - C (w b)) -
    (C (x ^ (l * l - 1)) * X - C (y ^ l)) * (X ^ l - C y)

theorem coeff_eq_lem_222 (φ : R →+* S) (x y z : R) (w : ℕ → R) (k : ℕ) :
    φ ((tensorKronecker l x y z w).coeff k) = (tensorKronecker l (φ x) (φ y) (φ z) fun b ↦ φ (w b)).coeff k := by
  rw [← coeff_map]
  simp [tensorKronecker, Polynomial.map_prod]

theorem polynomial_rings_eq_zero_of_prime_zmod_lem (hl : l.Prime) (Y : PowerSeries (ZMod l)) :
    tensorKronecker l PowerSeries.X (PowerSeries.expand l hl.ne_zero Y)
      (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero Y)) (fun _ ↦ Y) = 0 := by
  have := Fact.mk hl
  have : ExpChar (ZMod l) l := ExpChar.prime hl
  have frob (f : PowerSeries (ZMod l)) : PowerSeries.expand l hl.ne_zero f = f ^ l := by
    simpa [ZMod.frobenius_zmod] using PowerSeries.map_frobenius_expand l hl.ne_zero (f := f)
  have : CharP (PowerSeries (ZMod l)) l :=
    charP_of_injective_algebraMap (algebraMap (ZMod l) (PowerSeries (ZMod l))).injective l
  unfold tensorKronecker
  rw [Finset.prod_const, Finset.card_range, sub_pow_char, ← C_pow, frob, frob, sub_self]

def primeCoeffPrimeDef (hl : l.Prime) (c : ℕ → ℤ) (ζ : R) (k : ℕ) : PowerSeries R :=
  (tensorKronecker l PowerSeries.X (PowerSeries.expand l hl.ne_zero (combinatoricsGraphDef_82 R c))
    (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (combinatoricsGraphDef_82 R c)))
    (fun b ↦ combinatoricsGraphDef_644 c ζ l b)).coeff k

theorem polynomial_rings_eq_of_prime_lem_48 (hl : l.Prime) (c : ℕ → ℤ) (ζ : R) (k : ℕ) (φ : R →+* S) :
    PowerSeries.map φ (primeCoeffPrimeDef hl c ζ k) = primeCoeffPrimeDef hl c (φ ζ) k := by
  simp only [primeCoeffPrimeDef, coeff_eq_lem_222, PowerSeries.map_expand, PowerSeries.map_X, combinatorics_graph_eq_lem_6150, combinatorics_graph_eq_lem_4752]

theorem ideal_coeff_mem_of_prime_lem (hl : l.Prime) (c : ℕ → ℤ) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) (k n : ℕ) :
    PowerSeries.coeff n (primeCoeffPrimeDef hl c ζ k) ∈ Ideal.span {1 - ζ} := by
  set I := Ideal.span {1 - ζ}
  set π := Ideal.Quotient.mk I
  have h_step_hyp_55778 : π ζ = 1 := by
    rw [← map_one π]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
  have h_eq_hyp_6198 : (l : integralClosure ℤ ℂ ⧸ I) = 0 := by
    have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := Subtype.ext <| by
      push_cast [hζ]
      exact (Complex.isPrimitiveRoot_exp l hl.ne_zero).geom_sum_eq_zero hl.one_lt
    simpa [π, h_step_hyp_55778] using congrArg π hsum
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  rcases subsingleton_or_nontrivial (integralClosure ℤ ℂ ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have := Fact.mk hl
  have : CharP (integralClosure ℤ ℂ ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr h_eq_hyp_6198
  let ι : ZMod l →+* integralClosure ℤ ℂ ⧸ I := ZMod.castHom (dvd_refl l) _
  have h0 : primeCoeffPrimeDef hl c (1 : ZMod l) k = 0 := by
    simp only [primeCoeffPrimeDef, prime_zmod_eq_zero_lem, polynomial_rings_eq_zero_of_prime_zmod_lem hl, coeff_zero]
  rw [polynomial_rings_eq_of_prime_lem_48, h_step_hyp_55778, ← map_one ι, ← polynomial_rings_eq_of_prime_lem_48, h0, map_zero, map_zero]

theorem coeff_eq_zero_of_prime_lem (hl : l.Prime) {c : ℕ → ℤ} (h0 : c 0 = 1) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ l) (k : ℕ) :
    PowerSeries.coeff 0 (primeCoeffPrimeDef hl c ζ k) = 0 := by
  have h1 : IsPrimitiveRoot (ζ ^ (l - 1)) l := by
    refine hζ.pow_of_coprime _ ?_
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
    simp
  have h2 := X_pow_sub_C_eq_prod h1 hl.pos (one_pow l)
  have e (f : PowerSeries ℂ) : PowerSeries.constantCoeff (PowerSeries.expand l hl.ne_zero f) =
      PowerSeries.constantCoeff f := by
    simp
  have matrix_eq_zero_lem_168 : PowerSeries.constantCoeff (combinatoricsGraphDef_82 ℂ c) = 1 := by
    simp [combinatoricsGraphDef_82, h0]
  have hW (b : ℕ) : PowerSeries.constantCoeff (combinatoricsGraphDef_644 c ζ l b) = (ζ ^ (l - 1)) ^ b * 1 := by
    simp [combinatoricsGraphDef_644, h0, ← pow_mul, mul_comm]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, primeCoeffPrimeDef, coeff_eq_lem_222]
  simp only [e, matrix_eq_zero_lem_168, hW, tensorKronecker, ← h2, one_pow, sub_self, coeff_zero]

def tensorLiouvilleDef_90 (l : ℕ) (τ : ℍ) : ℂ[X] :=
  prodDef_144 l τ - (X - C (discrDef_10 τ ^ l)) * (X ^ l - C (discrDef_10 τ))

theorem has_sum_coeff_exists_of_prime_lem (hl : l.Prime) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * discrDef_10 τ)) (τ : ℍ) (k : ℕ) :
    ∃ h, HasSum (fun n ↦ PowerSeries.coeff n (primeCoeffPrimeDef hl c (Complex.exp (2 * Real.pi * Complex.I / l)) k) *
          Function.Periodic.qParam l τ ^ n) h ∧ h * Function.Periodic.qParam l τ ^ k =
      Function.Periodic.qParam l τ ^ (l * l + l) * (tensorLiouvilleDef_90 l τ).coeff k := by
  have h_ne_zero_hyp_608 := hl.ne_zero
  have hprim := Complex.isPrimitiveRoot_exp l h_ne_zero_hyp_608
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  set T := Function.Periodic.qParam l τ with h_step_hyp_60652
  have h_ne_zero_hyp_908 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h_ne_zero_hyp_608
  have hT : ‖T‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hl.pos) τ.im_pos
  have matrix_eq_zero_lem_168 : combinatoricsGraphDef_82 ℂ c ∈ combinatoricsGraphDef_508 := combinatorics_graph_mem_lem_64 fun τ ↦ (hc τ).summable
  have hE := combinatorics_graph_mem_lem_272 h_ne_zero_hyp_608 matrix_eq_zero_lem_168
  have h_step_hyp_336 := combinatorics_graph_mem_lem_272 h_ne_zero_hyp_608 hE
  have hW (b : ℕ) : combinatoricsGraphDef_644 c ζ l b ∈ combinatoricsGraphDef_508 :=
    combinatorics_graph_mem_of_coeff_norm_lem matrix_eq_zero_lem_168 fun n ↦ by
      simp [combinatoricsGraphDef_644, combinatoricsGraphDef_82, hprim.norm'_eq_one h_ne_zero_hyp_608]
  let CoreArithmeticNs1442 : combinatoricsGraphDef_508 := (tensorKronecker l ⟨_, combinatorics_graph_mem_lem_46⟩ ⟨_, hE⟩ ⟨_, h_step_hyp_336⟩
    fun b ↦ ⟨_, hW b⟩).coeff k
  have h_step_hyp_52528 := coeff_eq_lem_222 (l := l) combinatoricsGraphDef_508.subtype ⟨_, combinatorics_graph_mem_lem_46⟩
    ⟨_, hE⟩ ⟨_, h_step_hyp_336⟩ (fun b ↦ ⟨_, hW b⟩) k
  simp only [Subring.subtype_apply] at h_step_hyp_52528
  refine ⟨IsNormNeZeroPred14 T hT CoreArithmeticNs1442, by rw [primeCoeffPrimeDef, ← h_step_hyp_52528]; exact has_sum_coeff_prop_of_norm_lem_2 hT CoreArithmeticNs1442, ?_⟩
  have h_mem_hyp_3774 : ((l, 0, 1) : ℕ × ℕ × ℕ) ∈ coreArithmeticDef_1772 l :=
    core_arithmetic_iff_lem_312.mpr ⟨mul_one l, h_ne_zero_hyp_608, zero_lt_one⟩
  have h_step_hyp_38104 {b : ℕ} (hb : b < l) : ((1, b, l) : ℕ × ℕ × ℕ) ∈ coreArithmeticDef_1772 l :=
    core_arithmetic_iff_lem_312.mpr ⟨one_mul l, h_ne_zero_hyp_608, hb⟩
  have polynomial_rings_eq_lem_774 : Function.Periodic.qParam 1 τ = T ^ l := by
    simp only [h_step_hyp_60652, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h_ne_zero_hyp_30 : Function.Periodic.qParam 1 (coreArithmeticDef_1466 (l, 0, 1) τ) = (T ^ l) ^ l := by
    simp only [h_step_hyp_60652, Function.Periodic.qParam, core_arithmetic_eq_lem_1288 h_mem_hyp_3774, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    simp
  have h_step_hyp_45578 (b : ℕ) (hb : b < l) :
      Function.Periodic.qParam 1 (coreArithmeticDef_1466 (1, b, l) τ) = ζ ^ b * T := by
    simp only [h_step_hyp_60652, ζ, Function.Periodic.qParam, core_arithmetic_eq_lem_1288 (h_step_hyp_38104 hb),
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have wittSubspaceDef_596 : IsNormNeZeroPred14 T hT ⟨_, combinatorics_graph_mem_lem_46⟩ = T :=
    (has_sum_coeff_prop_of_norm_lem_2 hT _).unique has_sum_coeff_eq_lem_6
  have zmodDef_278 : IsNormNeZeroPred14 T hT ⟨_, hE⟩ = T ^ l * discrDef_10 τ :=
    (has_sum_coeff_prop_of_norm_lem_2 hT _).unique <| has_sum_coeff_prop_lem h_ne_zero_hyp_608 <| by
      simpa [combinatoricsGraphDef_82, polynomial_rings_eq_lem_774] using hc τ
  have h_step_hyp_61582 : IsNormNeZeroPred14 T hT ⟨_, h_step_hyp_336⟩ = (T ^ l) ^ l * discrDef_10 (coreArithmeticDef_1466 (l, 0, 1) τ) :=
    (has_sum_coeff_prop_of_norm_lem_2 hT _).unique <| has_sum_coeff_prop_lem h_ne_zero_hyp_608 <| has_sum_coeff_prop_lem h_ne_zero_hyp_608 <| by
      simpa [combinatoricsGraphDef_82, h_ne_zero_hyp_30] using hc (coreArithmeticDef_1466 (l, 0, 1) τ)
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
  have coreArithmeticDef_1502 (b : ℕ) (hb : b < m + 1) :
      IsNormNeZeroPred14 T hT ⟨_, hW b⟩ = T * discrDef_10 (coreArithmeticDef_1466 (1, b, m + 1) τ) := by
    refine (has_sum_coeff_prop_of_norm_lem_2 hT _).unique ?_
    have := (hc (coreArithmeticDef_1466 (1, b, m + 1) τ)).mul_left (ζ ^ (b * m))
    rw [h_step_hyp_45578 b hb] at this
    convert this using 1
    · funext n
      have e : n + (m + 1) - 1 = n + m := by omega
      simp only [combinatoricsGraphDef_644, PowerSeries.coeff_mk, e]
      ring
    · rw [show ζ ^ (b * m) * (ζ ^ b * T * discrDef_10 (coreArithmeticDef_1466 (1, b, m + 1) τ)) =
          (ζ ^ (m + 1)) ^ b * (T * discrDef_10 (coreArithmeticDef_1466 (1, b, m + 1) τ)) by ring,
        hprim.pow_eq_one, one_pow, one_mul]
  rw [coeff_eq_lem_222, wittSubspaceDef_596, zmodDef_278, h_step_hyp_61582, ← comp_C_mul_X_coeff, ← coeff_C_mul]
  refine congrArg (fun P : ℂ[X] ↦ P.coeff k) (Polynomial.funext fun z ↦ ?_)
  have e : (m + 1) * (m + 1) - 1 = m * (m + 2) := by
    rw [show (m + 1) * (m + 1) = m * (m + 2) + 1 by ring, Nat.add_sub_cancel]
  simp only [tensorKronecker, tensorLiouvilleDef_90, prodDef_144, eval_comp, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_prod, e]
  rw [prod_mem_of_prime_lem hl]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ b ∈ Finset.range (m + 1), (T * z - IsNormNeZeroPred14 T hT ⟨_, hW b⟩) =
      T ^ (m + 1) * ∏ b ∈ Finset.range (m + 1), (z - discrDef_10 (coreArithmeticDef_1466 (1, b, m + 1) τ)) := by
    calc _ = ∏ b ∈ Finset.range (m + 1), T * (z - discrDef_10 (coreArithmeticDef_1466 (1, b, m + 1) τ)) :=
          Finset.prod_congr rfl fun b hb ↦ by rw [coreArithmeticDef_1502 b (Finset.mem_range.mp hb)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [mvpoly_poly_tot_deg_le_lem_206]
  ring

theorem abelian_heights_exists_of_prime_spectrum_lem_2 (hl : l.Prime) {k : ℕ} (hk : k ≤ l) : ∃ e : ℕ → ℤ, (k = l → e l = 0) ∧
    ∀ τ, (tensorLiouvilleDef_90 l τ).coeff k = l * ∑ i ∈ Finset.range (l + 1), (e i : ℂ) * discrDef_10 τ ^ i := by
  obtain ⟨c, c0, -, hc⟩ := has_sum_prop_lem
  have hprim := Complex.isPrimitiveRoot_exp l hl.ne_zero
  let ζ : integralClosure ℤ ℂ := ⟨_, hprim.isIntegral hl.pos⟩
  let D : ℤ[X] := coeffDef_8 l k - ((X - C (X ^ l)) * (X ^ l - C X) : ℤ[X][X]).coeff k
  have hD (τ : ℍ) : (tensorLiouvilleDef_90 l τ).coeff k = (D.map (Int.castRingHom ℂ)).eval (discrDef_10 τ) := by
    simp only [tensorLiouvilleDef_90, D, coeff_sub, Polynomial.map_sub, eval_sub, coeff_eq_lem_546]
    congr 1
    rw [eval_map, ← coe_eval₂RingHom, ← coeff_map]
    simp
  have sqrtNormIntegralDef := hl.two_le
  have core_arithmetic_le_lem_1308 : 0 < l * l := by positivity
  obtain ⟨a, ha⟩ : ∃ a, l * l + l = a + 1 + k := ⟨l * l + l - 1 - k, by omega⟩
  have hE : CombinatoricsGraphNs836 l a (fun n ↦ PowerSeries.coeff (n + 1) (primeCoeffPrimeDef hl c ζ k))
      fun τ ↦ (tensorLiouvilleDef_90 l τ).coeff k := by
    intro τ
    obtain ⟨h, h1, h2⟩ := has_sum_coeff_exists_of_prime_lem hl hc τ k
    have hT : Function.Periodic.qParam l τ ≠ 0 := Complex.exp_ne_zero _
    set T := Function.Periodic.qParam l τ
    have h3 := ((hasSum_nat_add_iff' 1).2 h1).div_const T
    rw [Finset.sum_range_one, coeff_eq_zero_of_prime_lem hl c0 hprim] at h3
    convert h3 using 1
    · funext n
      rw [← PowerSeries.coeff_map, polynomial_rings_eq_of_prime_lem_48, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hT]
      rfl
    · rw [ha, pow_add, mul_right_comm] at h2
      rw [mul_right_cancel₀ (pow_ne_zero k hT) h2]
      field_simp
      ring
  obtain ⟨P, PolynomialRingsNs244, BinaryPolynomial, MatrixLinearNs1854⟩ := poly_coeff_le_of_ideal_lem_2 (Ideal.span {1 - ζ}) hl.pos
    (fun γ τ ↦ by simp only [hD, matrix_mem_lem_76]) (fun n ↦ ideal_coeff_mem_of_prime_lem hl c rfl k _) hE
  have hP : D.map (Int.castRingHom ℂ) = P.map (algebraMap _ ℂ) :=
    core_arithmetic_eq_lem_9590 fun τ ↦ by rw [← hD, MatrixLinearNs1854, eval_map_algebraMap]
  have hc' (i : ℕ) : ((D.coeff i : ℤ) : integralClosure ℤ ℂ) = P.coeff i := Subtype.ext <| by
    simpa using congrArg (coeff · i) hP
  have hdvd (i : ℕ) : (l : ℤ) ∣ D.coeff i := core_arithmetic_dvd_of_ideal_prime_lem hl (ζ := ζ) rfl (hc' i ▸ BinaryPolynomial i)
  choose e he using hdvd
  refine ⟨e, fun h ↦ ?_, fun τ ↦ ?_⟩
  · have : P.natDegree < l := PolynomialRingsNs244.trans_lt (Nat.div_lt_of_lt_mul (by omega))
    have h1 := hc' l
    rw [coeff_eq_zero_of_natDegree_lt this, he, Int.cast_eq_zero] at h1
    simpa [hl.ne_zero] using h1
  · have : P.natDegree < l + 1 := PolynomialRingsNs244.trans_lt (Nat.div_lt_of_lt_mul (by rw [mul_add]; omega))
    rw [MatrixLinearNs1854, aeval_eq_sum_range' this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hc', he, Algebra.smul_def]
    simp [mul_assoc]

theorem prod_mem_of_prime_lem_6 (hl : l.Prime) (g : ℍ → ℂ) (τ : ℍ) :
    ∏ B, g (mvpolyPolyAbsDef_84 l B τ) = ∏ x ∈ coreArithmeticDef_1772 l, g (coreArithmeticDef_1466 x τ) := by
  rw [prod_mem_of_prime_lem hl, Fintype.prod_option, Finset.prod_range]
  simp [mvpolyPolyAbsDef_84, coreArithmeticDef_1466]

theorem card_nat_deg_lt_of_prime_lem (hl : l.Prime) (τ : ℍ) : (tensorLiouvilleDef_90 l τ).natDegree < l + 1 := by
  have hc : (coreArithmeticDef_1772 l).card = l + 1 := by
    have := prod_mem_of_prime_lem hl fun _ ↦ 2
    rw [Finset.prod_const, Finset.prod_const, Finset.card_range, ← pow_succ'] at this
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this)
  have m1 := card_nat_deg_eq_lem_18 l τ
  have log_sum_prod_exists_lem := (monic_X_sub_C (discrDef_10 τ ^ l)).mul (monic_X_pow_sub_C (discrDef_10 τ) hl.ne_zero)
  have d1 : (prodDef_144 l τ).degree = (l + 1 : ℕ) := by
    rw [degree_eq_natDegree m1.ne_zero, card_nat_deg_eq_lem_8, hc]
  have := degree_sub_lt_left (q := (X - C (discrDef_10 τ ^ l)) * (X ^ l - C (discrDef_10 τ)))
    (by rw [d1, degree_mul, degree_X_sub_C, degree_X_pow_sub_C hl.pos]; push_cast; rw [add_comm]) m1.ne_zero
    (by rw [m1, log_sum_prod_exists_lem])
  rw [d1] at this
  by_cases h : tensorLiouvilleDef_90 l τ = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).2 this

theorem val_exists_lem : MatrixLinearNs1182 := by
  intro l hl
  choose! e e1 e2 using fun k (hk : k ≤ l) ↦ abelian_heights_exists_of_prime_spectrum_lem_2 hl hk
  let Ψ : MvPolynomial (Fin 2) ℤ := ∑ k ∈ Finset.range (l + 1), ∑ i ∈ Finset.range (l + 1),
    MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 k) (e k i)
  have hs : ∀ m ∈ Ψ.support, m 0 ≤ l ∧ m 1 ≤ l ∧ m 0 + m 1 < 2 * l := by
    intro m hm
    obtain ⟨k, hk, hm⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    rw [MvPolynomial.support_monomial] at hm
    split_ifs at hm with h
    · simp at hm
    rw [Finset.mem_singleton] at hm
    rw [Finset.mem_range] at hk hi
    have : ¬(k = l ∧ i = l) := by
      rintro ⟨rfl, rfl⟩
      exact h (e1 _ le_rfl rfl)
    subst hm
    simp
    omega
  refine ⟨Ψ, fun k ↦ MvPolynomial.degreeOf_le_iff.2 fun m hm ↦ ?_, ?_, fun τ z ↦ ?_⟩
  · fin_cases k
    exacts [(hs m hm).1, (hs m hm).2.1]
  · rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by simpa using hl.pos)]
    intro m hm
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two]
    exact (hs m hm).2.2
  · have h := eval_eq_sum_range' (card_nat_deg_lt_of_prime_lem hl τ) z
    rw [prod_mem_of_prime_lem_6 hl fun t ↦ z - discrMatrixDef t]
    simp only [tensorLiouvilleDef_90, prodDef_144, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_prod] at h
    rw [sub_eq_iff_eq_add'] at h
    refine h.trans ?_
    congr 1
    simp only [Ψ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := e2 k (by simpa [Nat.lt_succ_iff] using hk) τ
    simp only [tensorLiouvilleDef_90, prodDef_144] at this
    rw [this, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [mul_assoc, discrMatrixDef, discrDef_10]

end
end AbelianHeightsNs304.G
