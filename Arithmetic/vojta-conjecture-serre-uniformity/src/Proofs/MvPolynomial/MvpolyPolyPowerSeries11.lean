module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField19
public import Proofs.Polynomial.PolyIdealAlgHomEq
public import Proofs.Polynomial.PolyIdealAlgHomLe

@[expose] public section

open UpperHalfPlane Polynomial ModularForm aux_sym_3002 AuxNs3019
open scoped MatrixGroups

namespace AuxNs3512.G
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {l : ℕ}

def aux_sym_6806 (l : ℕ) (x y z : R) (w : ℕ → R) : R[X] :=
  (C (x ^ (l * l - 1)) * X - C z) * ∏ b ∈ Finset.range l, (X - C (w b)) -
    (C (x ^ (l * l - 1)) * X - C (y ^ l)) * (X ^ l - C y)

theorem coeff_eq_of_ring_hom_lem (φ : R →+* S) (x y z : R) (w : ℕ → R) (k : ℕ) :
    φ ((aux_sym_6806 l x y z w).coeff k) = (aux_sym_6806 l (φ x) (φ y) (φ z) fun b ↦ φ (w b)).coeff k := by
  rw [← coeff_map]
  simp [aux_sym_6806, Polynomial.map_prod]

theorem power_series_eq_zero_of_zmod_prime_lem (hl : l.Prime) (Y : PowerSeries (ZMod l)) :
    aux_sym_6806 l PowerSeries.X (PowerSeries.expand l hl.ne_zero Y)
      (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero Y)) (fun _ ↦ Y) = 0 := by
  have := Fact.mk hl
  have : ExpChar (ZMod l) l := ExpChar.prime hl
  have frob (f : PowerSeries (ZMod l)) : PowerSeries.expand l hl.ne_zero f = f ^ l := by
    simpa [ZMod.frobenius_zmod] using PowerSeries.map_frobenius_expand l hl.ne_zero (f := f)
  have : CharP (PowerSeries (ZMod l)) l :=
    charP_of_injective_algebraMap (algebraMap (ZMod l) (PowerSeries (ZMod l))).injective l
  unfold aux_sym_6806
  rw [Finset.prod_const, Finset.card_range, sub_pow_char, ← C_pow, frob, frob, sub_self]

def aux_sym_6841 (hl : l.Prime) (c : ℕ → ℤ) (ζ : R) (k : ℕ) : PowerSeries R :=
  (aux_sym_6806 l PowerSeries.X (PowerSeries.expand l hl.ne_zero (aux_sym_965 R c))
    (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (aux_sym_965 R c)))
    (fun b ↦ aux_sym_10173 c ζ l b)).coeff k

theorem power_series_eq_of_ring_hom_prime_lem (hl : l.Prime) (c : ℕ → ℤ) (ζ : R) (k : ℕ) (φ : R →+* S) :
    PowerSeries.map φ (aux_sym_6841 hl c ζ k) = aux_sym_6841 hl c (φ ζ) k := by
  simp only [aux_sym_6841, coeff_eq_of_ring_hom_lem, PowerSeries.map_expand, PowerSeries.map_X, power_series_eq_of_ring_hom_lem_5, power_series_eq_of_ring_hom_lem_4]

theorem aux_sym_5423 (hl : l.Prime) (c : ℕ → ℤ) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) (k n : ℕ) :
    PowerSeries.coeff n (aux_sym_6841 hl c ζ k) ∈ Ideal.span {1 - ζ} := by
  set I := Ideal.span {1 - ζ}
  set π := Ideal.Quotient.mk I
  have h_step_49401 : π ζ = 1 := by
    rw [← map_one π]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
  have h_step_35672 : (l : integralClosure ℤ ℂ ⧸ I) = 0 := by
    have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := Subtype.ext <| by
      push_cast [hζ]
      exact (Complex.isPrimitiveRoot_exp l hl.ne_zero).geom_sum_eq_zero hl.one_lt
    simpa [π, h_step_49401] using congrArg π hsum
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  rcases subsingleton_or_nontrivial (integralClosure ℤ ℂ ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have := Fact.mk hl
  have : CharP (integralClosure ℤ ℂ ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr h_step_35672
  let ι : ZMod l →+* integralClosure ℤ ℂ ⧸ I := ZMod.castHom (dvd_refl l) _
  have h0 : aux_sym_6841 hl c (1 : ZMod l) k = 0 := by
    simp only [aux_sym_6841, aux_eq_lem_838, power_series_eq_zero_of_zmod_prime_lem hl, coeff_zero]
  rw [power_series_eq_of_ring_hom_prime_lem, h_step_49401, ← map_one ι, ← power_series_eq_of_ring_hom_prime_lem, h0, map_zero, map_zero]

theorem power_series_coeff_eq_zero_of_prime_lem (hl : l.Prime) {c : ℕ → ℤ} (h0 : c 0 = 1) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ l) (k : ℕ) :
    PowerSeries.coeff 0 (aux_sym_6841 hl c ζ k) = 0 := by
  have h1 : IsPrimitiveRoot (ζ ^ (l - 1)) l := by
    refine hζ.pow_of_coprime _ ?_
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
    simp
  have h2 := X_pow_sub_C_eq_prod h1 hl.pos (one_pow l)
  have e (f : PowerSeries ℂ) : PowerSeries.constantCoeff (PowerSeries.expand l hl.ne_zero f) =
      PowerSeries.constantCoeff f := by
    simp
  have aux_sym_5952 : PowerSeries.constantCoeff (aux_sym_965 ℂ c) = 1 := by
    simp [aux_sym_965, h0]
  have hW (b : ℕ) : PowerSeries.constantCoeff (aux_sym_10173 c ζ l b) = (ζ ^ (l - 1)) ^ b * 1 := by
    simp [aux_sym_10173, h0, ← pow_mul, mul_comm]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, aux_sym_6841, coeff_eq_of_ring_hom_lem]
  simp only [e, aux_sym_5952, hW, aux_sym_6806, ← h2, one_pow, sub_self, coeff_zero]

def aux_sym_4047 (l : ℕ) (τ : ℍ) : ℂ[X] :=
  aux_sym_9751 l τ - (X - C (aux_sym_7873 τ ^ l)) * (X ^ l - C (aux_sym_7873 τ))

theorem power_series_complex_exists_of_prime_lem (hl : l.Prime) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * aux_sym_7873 τ)) (τ : ℍ) (k : ℕ) :
    ∃ h, HasSum (fun n ↦ PowerSeries.coeff n (aux_sym_6841 hl c (Complex.exp (2 * Real.pi * Complex.I / l)) k) *
          Function.Periodic.qParam l τ ^ n) h ∧ h * Function.Periodic.qParam l τ ^ k =
      Function.Periodic.qParam l τ ^ (l * l + l) * (aux_sym_4047 l τ).coeff k := by
  have h_step_17229 := hl.ne_zero
  have hprim := Complex.isPrimitiveRoot_exp l h_step_17229
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  set T := Function.Periodic.qParam l τ with h_step_53689
  have h_step_25284 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h_step_17229
  have hT : ‖T‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hl.pos) τ.im_pos
  have aux_sym_5952 : aux_sym_965 ℂ c ∈ powerSeriesSubringComplexDef_4 := power_series_mem_of_complex_lem fun τ ↦ (hc τ).summable
  have hE := power_series_mem_of_complex_lem_2 h_step_17229 aux_sym_5952
  have h_step_266 := power_series_mem_of_complex_lem_2 h_step_17229 hE
  have hW (b : ℕ) : aux_sym_10173 c ζ l b ∈ powerSeriesSubringComplexDef_4 :=
    mem_of_power_series_complex_lem_3 aux_sym_5952 fun n ↦ by
      simp [aux_sym_10173, aux_sym_965, hprim.norm'_eq_one h_step_17229]
  let aux_sym_3673 : powerSeriesSubringComplexDef_4 := (aux_sym_6806 l ⟨_, power_series_complex_mem_lem⟩ ⟨_, hE⟩ ⟨_, h_step_266⟩
    fun b ↦ ⟨_, hW b⟩).coeff k
  have h_step_46499 := coeff_eq_of_ring_hom_lem (l := l) powerSeriesSubringComplexDef_4.subtype ⟨_, power_series_complex_mem_lem⟩
    ⟨_, hE⟩ ⟨_, h_step_266⟩ (fun b ↦ ⟨_, hW b⟩) k
  simp only [Subring.subtype_apply] at h_step_46499
  refine ⟨complexNormDef_25 T hT aux_sym_3673, by rw [aux_sym_6841, ← h_step_46499]; exact power_series_complex_of_norm_lem_3 hT aux_sym_3673, ?_⟩
  have h_step_48323 : ((l, 0, 1) : ℕ × ℕ × ℕ) ∈ aux_sym_6642 l :=
    aux_iff_lem_551.mpr ⟨mul_one l, h_step_17229, zero_lt_one⟩
  have h_step_33645 {b : ℕ} (hb : b < l) : ((1, b, l) : ℕ × ℕ × ℕ) ∈ aux_sym_6642 l :=
    aux_iff_lem_551.mpr ⟨one_mul l, h_step_17229, hb⟩
  have aux_sym_1386 : Function.Periodic.qParam 1 τ = T ^ l := by
    simp only [h_step_53689, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h_step_960 : Function.Periodic.qParam 1 (aux_sym_5569 (l, 0, 1) τ) = (T ^ l) ^ l := by
    simp only [h_step_53689, Function.Periodic.qParam, complex_eq_lem_47 h_step_48323, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    simp
  have h_step_40234 (b : ℕ) (hb : b < l) :
      Function.Periodic.qParam 1 (aux_sym_5569 (1, b, l) τ) = ζ ^ b * T := by
    simp only [h_step_53689, ζ, Function.Periodic.qParam, complex_eq_lem_47 (h_step_33645 hb),
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have aux_sym_6265 : complexNormDef_25 T hT ⟨_, power_series_complex_mem_lem⟩ = T :=
    (power_series_complex_of_norm_lem_3 hT _).unique complex_coeff_lem_2
  have aux_sym_7866 : complexNormDef_25 T hT ⟨_, hE⟩ = T ^ l * aux_sym_7873 τ :=
    (power_series_complex_of_norm_lem_3 hT _).unique <| power_series_coeff_of_complex_lem_2 h_step_17229 <| by
      simpa [aux_sym_965, aux_sym_1386] using hc τ
  have h_step_54489 : complexNormDef_25 T hT ⟨_, h_step_266⟩ = (T ^ l) ^ l * aux_sym_7873 (aux_sym_5569 (l, 0, 1) τ) :=
    (power_series_complex_of_norm_lem_3 hT _).unique <| power_series_coeff_of_complex_lem_2 h_step_17229 <| power_series_coeff_of_complex_lem_2 h_step_17229 <| by
      simpa [aux_sym_965, h_step_960] using hc (aux_sym_5569 (l, 0, 1) τ)
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
  have aux_sym_5654 (b : ℕ) (hb : b < m + 1) :
      complexNormDef_25 T hT ⟨_, hW b⟩ = T * aux_sym_7873 (aux_sym_5569 (1, b, m + 1) τ) := by
    refine (power_series_complex_of_norm_lem_3 hT _).unique ?_
    have := (hc (aux_sym_5569 (1, b, m + 1) τ)).mul_left (ζ ^ (b * m))
    rw [h_step_40234 b hb] at this
    convert this using 1
    · funext n
      have e : n + (m + 1) - 1 = n + m := by omega
      simp only [aux_sym_10173, PowerSeries.coeff_mk, e]
      ring
    · rw [show ζ ^ (b * m) * (ζ ^ b * T * aux_sym_7873 (aux_sym_5569 (1, b, m + 1) τ)) =
          (ζ ^ (m + 1)) ^ b * (T * aux_sym_7873 (aux_sym_5569 (1, b, m + 1) τ)) by ring,
        hprim.pow_eq_one, one_pow, one_mul]
  rw [coeff_eq_of_ring_hom_lem, aux_sym_6265, aux_sym_7866, h_step_54489, ← comp_C_mul_X_coeff, ← coeff_C_mul]
  refine congrArg (fun P : ℂ[X] ↦ P.coeff k) (Polynomial.funext fun z ↦ ?_)
  have e : (m + 1) * (m + 1) - 1 = m * (m + 2) := by
    rw [show (m + 1) * (m + 1) = m * (m + 2) + 1 by ring, Nat.add_sub_cancel]
  simp only [aux_sym_6806, aux_sym_4047, aux_sym_9751, eval_comp, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_prod, e]
  rw [finset_prod_eq_of_prime_lem hl]
  have aux_sym_8200 : ∏ b ∈ Finset.range (m + 1), (T * z - complexNormDef_25 T hT ⟨_, hW b⟩) =
      T ^ (m + 1) * ∏ b ∈ Finset.range (m + 1), (z - aux_sym_7873 (aux_sym_5569 (1, b, m + 1) τ)) := by
    calc _ = ∏ b ∈ Finset.range (m + 1), T * (z - aux_sym_7873 (aux_sym_5569 (1, b, m + 1) τ)) :=
          Finset.prod_congr rfl fun b hb ↦ by rw [aux_sym_5654 b (Finset.mem_range.mp hb)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [aux_sym_8200]
  ring

theorem aux_lem_25460 (hl : l.Prime) {k : ℕ} (hk : k ≤ l) : ∃ e : ℕ → ℤ, (k = l → e l = 0) ∧
    ∀ τ, (aux_sym_4047 l τ).coeff k = l * ∑ i ∈ Finset.range (l + 1), (e i : ℂ) * aux_sym_7873 τ ^ i := by
  obtain ⟨c, c0, -, hc⟩ := complex_eq_lem_59
  have hprim := Complex.isPrimitiveRoot_exp l hl.ne_zero
  let ζ : integralClosure ℤ ℂ := ⟨_, hprim.isIntegral hl.pos⟩
  let D : ℤ[X] := polyDef_26 l k - ((X - C (X ^ l)) * (X ^ l - C X) : ℤ[X][X]).coeff k
  have hD (τ : ℍ) : (aux_sym_4047 l τ).coeff k = (D.map (Int.castRingHom ℂ)).eval (aux_sym_7873 τ) := by
    simp only [aux_sym_4047, D, coeff_sub, Polynomial.map_sub, eval_sub, complex_coeff_lem]
    congr 1
    rw [eval_map, ← coe_eval₂RingHom, ← coeff_map]
    simp
  have aux_sym_1247 := hl.two_le
  have aux_sym_2187 : 0 < l * l := by positivity
  obtain ⟨a, ha⟩ : ∃ a, l * l + l = a + 1 + k := ⟨l * l + l - 1 - k, by omega⟩
  have hE : AuxNs5314 l a (fun n ↦ PowerSeries.coeff (n + 1) (aux_sym_6841 hl c ζ k))
      fun τ ↦ (aux_sym_4047 l τ).coeff k := by
    intro τ
    obtain ⟨h, h1, h2⟩ := power_series_complex_exists_of_prime_lem hl hc τ k
    have hT : Function.Periodic.qParam l τ ≠ 0 := Complex.exp_ne_zero _
    set T := Function.Periodic.qParam l τ
    have h3 := ((hasSum_nat_add_iff' 1).2 h1).div_const T
    rw [Finset.sum_range_one, power_series_coeff_eq_zero_of_prime_lem hl c0 hprim] at h3
    convert h3 using 1
    · funext n
      rw [← PowerSeries.coeff_map, power_series_eq_of_ring_hom_prime_lem, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hT]
      rfl
    · rw [ha, pow_add, mul_right_comm] at h2
      rw [mul_right_cancel₀ (pow_ne_zero k hT) h2]
      field_simp
      ring
  obtain ⟨P, aux_sym_918, aux_sym_3199, aux_sym_7320⟩ := poly_coeff_le_of_ideal_lem (Ideal.span {1 - ζ}) hl.pos
    (fun γ τ ↦ by simp only [hD, aux_sym_3420]) (fun n ↦ aux_sym_5423 hl c rfl k _) hE
  have hP : D.map (Int.castRingHom ℂ) = P.map (algebraMap _ ℂ) :=
    eq_of_poly_complex_lem_7 fun τ ↦ by rw [← hD, aux_sym_7320, eval_map_algebraMap]
  have hc' (i : ℕ) : ((D.coeff i : ℤ) : integralClosure ℤ ℂ) = P.coeff i := Subtype.ext <| by
    simpa using congrArg (coeff · i) hP
  have hdvd (i : ℕ) : (l : ℤ) ∣ D.coeff i := of_ideal_prime_lem_5 hl (ζ := ζ) rfl (hc' i ▸ aux_sym_3199 i)
  choose e he using hdvd
  refine ⟨e, fun h ↦ ?_, fun τ ↦ ?_⟩
  · have : P.natDegree < l := aux_sym_918.trans_lt (Nat.div_lt_of_lt_mul (by omega))
    have h1 := hc' l
    rw [coeff_eq_zero_of_natDegree_lt this, he, Int.cast_eq_zero] at h1
    simpa [hl.ne_zero] using h1
  · have : P.natDegree < l + 1 := aux_sym_918.trans_lt (Nat.div_lt_of_lt_mul (by rw [mul_add]; omega))
    rw [aux_sym_7320, aeval_eq_sum_range' this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hc', he, Algebra.smul_def]
    simp [mul_assoc]

theorem prod_eq_of_prime_complex_lem (hl : l.Prime) (g : ℍ → ℂ) (τ : ℍ) :
    ∏ B, g (aux_sym_10341 l B τ) = ∏ x ∈ aux_sym_6642 l, g (aux_sym_5569 x τ) := by
  rw [finset_prod_eq_of_prime_lem hl, Fintype.prod_option, Finset.prod_range]
  simp [aux_sym_10341, aux_sym_5569]

theorem poly_lt_of_prime_lem (hl : l.Prime) (τ : ℍ) : (aux_sym_4047 l τ).natDegree < l + 1 := by
  have hc : (aux_sym_6642 l).card = l + 1 := by
    have := finset_prod_eq_of_prime_lem hl fun _ ↦ 2
    rw [Finset.prod_const, Finset.prod_const, Finset.card_range, ← pow_succ'] at this
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this)
  have m1 := poly_lem_125 l τ
  have aux_sym_1112 := (monic_X_sub_C (aux_sym_7873 τ ^ l)).mul (monic_X_pow_sub_C (aux_sym_7873 τ) hl.ne_zero)
  have d1 : (aux_sym_9751 l τ).degree = (l + 1 : ℕ) := by
    rw [degree_eq_natDegree m1.ne_zero, poly_card_eq_lem_4, hc]
  have := degree_sub_lt_left (q := (X - C (aux_sym_7873 τ ^ l)) * (X ^ l - C (aux_sym_7873 τ)))
    (by rw [d1, degree_mul, degree_X_sub_C, degree_X_pow_sub_C hl.pos]; push_cast; rw [add_comm]) m1.ne_zero
    (by rw [m1, aux_sym_1112])
  rw [d1] at this
  by_cases h : aux_sym_4047 l τ = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).2 this

theorem aux_decl_26 : AuxNs3026 := by
  intro l hl
  choose! e e1 e2 using fun k (hk : k ≤ l) ↦ aux_lem_25460 hl hk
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
  · have h := eval_eq_sum_range' (poly_lt_of_prime_lem hl τ) z
    rw [prod_eq_of_prime_complex_lem hl fun t ↦ z - aux_sym_10519 t]
    simp only [aux_sym_4047, aux_sym_9751, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_prod] at h
    rw [sub_eq_iff_eq_add'] at h
    refine h.trans ?_
    congr 1
    simp only [Ψ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := e2 k (by simpa [Nat.lt_succ_iff] using hk) τ
    simp only [aux_sym_4047, aux_sym_9751] at this
    rw [this, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [mul_assoc, aux_sym_10519, aux_sym_7873]

end
end AuxNs3512.G
