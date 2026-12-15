import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace ArtinGaloisNs836
open Polynomial IntermediateField

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def absDef_28 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : RatFunc k ≃ₐ[k] L :=
  (RatFunc.algEquivOfTranscendental t ht).trans ((equivOfEq htop).trans topEquiv)

theorem artin_galois_eq_lem_3946 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    absDef_28 t ht htop RatFunc.X = t := by
  simp [absDef_28, RatFunc.algEquivOfTranscendental_X]

theorem artin_galois_eq_lem_8372 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (q : k[X]) :
    absDef_28 t ht htop (algebraMap k[X] (RatFunc k) q) = aeval t q := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap]
  have h := (Polynomial.aeval_algHom_apply (absDef_28 t ht htop).toAlgHom RatFunc.X q).symm
  simpa [artin_galois_eq_lem_3946] using h

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {t : L} (ht : Transcendental k t) {q : k[X]} (hq : q ≠ 0) :
    aeval t q ≠ 0 := fun h => ht ⟨q, hq, h⟩

def artinGaloisDef_80 (t : L) : TrivSqZeroExt L L := TrivSqZeroExt.inl t + TrivSqZeroExt.inr t

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_92 (t : L) (q : k[X]) : (aeval (artinGaloisDef_80 t) q).fst = aeval t q := by
  have h := Polynomial.aeval_algHom_apply (TrivSqZeroExt.fstHom k L L) (artinGaloisDef_80 t) q
  simpa [artinGaloisDef_80] using h.symm

theorem artin_galois_prop_lem_676 {t : L} (ht : Transcendental k t) (y : nonZeroDivisors k[X]) :
    IsUnit (aeval (artinGaloisDef_80 t) (y : k[X])) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, combinatorics_graph_eq_of_mvpoly_poly_lem_92, isUnit_iff_ne_zero]
  exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 ht (nonZeroDivisors.coe_ne_zero y)

def IsSuppAbsLePred (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : L →ₐ[k] TrivSqZeroExt L L :=
  (IsLocalization.liftAlgHom (M := nonZeroDivisors k[X]) (S := RatFunc k)
    (artin_galois_prop_lem_676 ht)).comp (absDef_28 t ht htop).symm.toAlgHom

theorem artin_galois_eq_lem_1118 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (x : L) :
    (IsSuppAbsLePred t ht htop x).fst = x := by
  have h : (TrivSqZeroExt.fstHom k L L).comp (IsLocalization.liftAlgHom
      (M := nonZeroDivisors k[X]) (S := RatFunc k) (artin_galois_prop_lem_676 ht)) =
      (absDef_28 t ht htop).toAlgHom := by
    apply IsLocalization.algHom_ext (nonZeroDivisors k[X])
    apply Polynomial.algHom_ext
    change (IsLocalization.lift (artin_galois_prop_lem_676 ht) (algebraMap k[X] (RatFunc k) X)).fst =
      absDef_28 t ht htop (algebraMap k[X] (RatFunc k) X)
    rw [IsLocalization.lift_eq, artin_galois_eq_lem_8372]
    exact combinatorics_graph_eq_of_mvpoly_poly_lem_92 (k := k) t X
  have h2 := congrArg (fun φ : RatFunc k →ₐ[k] L => φ ((absDef_28 t ht htop).symm x)) h
  simpa [IsSuppAbsLePred] using h2

theorem artin_galois_eq_lem_5294 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    IsSuppAbsLePred t ht htop t = artinGaloisDef_80 t := by
  have h : (absDef_28 t ht htop).symm t = algebraMap k[X] (RatFunc k) X := by
    rw [AlgEquiv.symm_apply_eq, artin_galois_eq_lem_8372, aeval_X]
  change IsLocalization.lift (artin_galois_prop_lem_676 ht) ((absDef_28 t ht htop).symm t) = _
  rw [h, IsLocalization.lift_eq]
  exact aeval_X _

def deriv_sum_eq_of_coeff_lem (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : Derivation k L L :=
  Derivation.mk' (((TrivSqZeroExt.sndHom L L).restrictScalars k).comp
    (IsSuppAbsLePred t ht htop).toLinearMap) (by
      intro a b
      simp [TrivSqZeroExt.snd_mul, artin_galois_eq_lem_1118, mul_comm])

theorem poly_ne_zero_lem_64 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : deriv_sum_eq_of_coeff_lem t ht htop t = t := by
  simp [deriv_sum_eq_of_coeff_lem, artin_galois_eq_lem_5294, artinGaloisDef_80]

end ArtinGaloisNs836

namespace ArtinGaloisNs836
open Polynomial IntermediateField Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem artin_galois_eq_lem_4092 {γ : Γ} (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) (ho : IsPolynomialRingsIffPred48 γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, not_false_eq_true, dif_neg, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simpa using hl
  · simpa using ho

theorem polynomial_rings_eq_lem_1168 {u : Valuation L Γ} (hu : Place k u) {c : k} (hc : c ≠ 0) :
    u (algebraMap k L c) = 1 :=
  artin_galois_eq_lem_4092 (by simpa using hc) (hu.1 _) (hu.2 c)

theorem artin_galois_le_lem_2074 {u : Valuation L Γ} (hu : Place k u) (c : k) :
    u (algebraMap k L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (polynomial_rings_eq_lem_1168 hu hc).le

theorem val_le_of_mvpoly_poly_lem_26 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : u z ≤ 1) (q : k[X]) : u (aeval z q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  apply u.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hk _) (pow_le_one' hz i)

theorem artin_galois_le_of_nat_deg_lem_2 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : 1 ≤ u z) {q : k[X]} {m : ℕ} (hq : q.natDegree ≤ m) :
    u (aeval z q) ≤ u z ^ m := by
  rw [aeval_eq_sum_range]
  apply u.map_sum_le
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Algebra.smul_def, map_mul, map_pow]
  calc u (algebraMap k L (q.coeff i)) * u z ^ i ≤ 1 * u z ^ m :=
        mul_le_mul' (hk _) (pow_le_pow_right₀ hz (by omega))
    _ = u z ^ m := one_mul _

theorem nat_deg_eq_lem_74 {u : Valuation L Γ} (hu : Place k u) {z : L} (hz : 1 < u z)
    {q : k[X]} (hq : q ≠ 0) : u (aeval z q) = u z ^ q.natDegree := by
  have hk := artin_galois_le_lem_2074 (k := k) hu
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have htop : u (aeval z (C q.leadingCoeff * X ^ q.natDegree)) = u z ^ q.natDegree := by
    rw [map_mul, aeval_C, aeval_X_pow, map_mul, map_pow, polynomial_rings_eq_lem_1168 hu hlc, one_mul]
  rcases Nat.eq_zero_or_pos q.natDegree with h | h
  · rw [← htop, ← eraseLead_add_C_mul_X_pow q]
    rw [eraseLead_natDegree_lt_or_eraseLead_eq_zero q |>.resolve_left (by omega)]
    simp [h]
  · conv_lhs => rw [← eraseLead_add_C_mul_X_pow q]
    rw [map_add, u.map_add_eq_of_lt_right, htop]
    rw [htop]
    calc u (aeval z q.eraseLead) ≤ u z ^ (q.natDegree - 1) :=
          artin_galois_le_of_nat_deg_lem_2 hk hz.le (eraseLead_natDegree_le q)
      _ < u z ^ q.natDegree := pow_lt_pow_right₀ hz (by omega)

theorem artin_galois_eq_of_coprime_lem_18 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : u z ≤ 1) {a b : k[X]} (hab : IsCoprime a b)
    (hle : u (aeval z a) ≤ u (aeval z b)) : u (aeval z b) = 1 := by
  obtain ⟨r, s, h⟩ := hab
  have h1 : aeval z r * aeval z a + aeval z s * aeval z b = 1 := by
    simpa using congrArg (aeval z) h
  refine le_antisymm (val_le_of_mvpoly_poly_lem_26 hk hz b) ?_
  by_contra hlt
  push_neg at hlt
  have : u (1 : L) < 1 := by
    rw [← h1]
    refine lt_of_le_of_lt (u.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (val_le_of_mvpoly_poly_lem_26 hk hz r))
        (lt_of_le_of_lt hle hlt)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (val_le_of_mvpoly_poly_lem_26 hk hz s)) hlt
  simp at this

end ArtinGaloisNs836

namespace ArtinGaloisNs836
open Polynomial IntermediateField Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem rep {z : L} (hz : Transcendental k z) (htop : k⟮z⟯ = ⊤) (g : L) :
    ∃ a b : k[X], IsCoprime a b ∧ b ≠ 0 ∧ g = aeval z a / aeval z b := by
  have hg : g ∈ k⟮z⟯ := by rw [htop]; trivial
  set r := (RatFunc.algEquivOfTranscendental z hz).symm ⟨g, hg⟩
  refine ⟨r.num, r.denom, RatFunc.isCoprime_num_denom _, RatFunc.denom_ne_zero _, ?_⟩
  rw [← RatFunc.algEquivOfTranscendental_apply z hz, AlgEquiv.apply_symm_apply]

theorem deriv_eq_zero_lem_74 {p : k[X]} (h : p ∣ derivative p) : derivative p = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have h1 := natDegree_le_of_dvd h coeff_ne_zero_of_val_lem
  have h2 : p.natDegree ≠ 0 := by
    intro h0
    exact coeff_ne_zero_of_val_lem (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
  exact absurd (natDegree_derivative_lt h2) (not_lt.mpr h1)

theorem artin_galois_le_lem_1064 (D : Derivation k L L) {u : Valuation L Γ}
    (hk : ∀ c : k, u (algebraMap k L c) ≤ 1) {z : L} (hzt : Transcendental k z)
    (h_mem_hyp_3886 : k⟮z⟯ = ⊤) (hz : u z ≤ 1) (g : L) (hg : u g ≤ 1) : u (D g) ≤ u (D z) := by
  obtain ⟨a, b, hab, hb, rfl⟩ := rep hzt h_mem_hyp_3886 g
  have polynomial_rings_eq_lem_496 : aeval z b ≠ 0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hzt hb
  have hle : u (aeval z a) ≤ u (aeval z b) := by
    have e : aeval z a = (aeval z a / aeval z b) * aeval z b := by field_simp
    rw [e, map_mul]
    exact mul_le_of_le_one_left' hg
  have hb1 := artin_galois_eq_of_coprime_lem_18 hk hz hab hle
  have polynomial_rings_lt_lem_106 : u (aeval z a) ≤ 1 := hb1 ▸ hle
  rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval]
  simp only [smul_eq_mul]
  rw [map_mul, map_pow, map_inv₀, hb1, inv_one, one_pow, one_mul]
  refine le_trans (u.map_sub _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, hb1, one_mul]
    exact mul_le_of_le_one_left' (val_le_of_mvpoly_poly_lem_26 hk hz _)
  · rw [map_mul, map_mul]
    calc u (aeval z a) * (u (aeval z (derivative b)) * u (D z)) ≤ 1 * (1 * u (D z)) :=
          mul_le_mul' polynomial_rings_lt_lem_106 (mul_le_mul' (val_le_of_mvpoly_poly_lem_26 hk hz _) le_rfl)
      _ = u (D z) := by rw [one_mul, one_mul]

def artinGaloisDef_72 : ℤ →+ ℝ ×ₗ ℤ where
  toFun n := toLex (0, n)
  map_zero' := rfl
  map_add' a b := by
    apply ofLex.injective
    ext <;> simp

def logPrimeSumDef : WithZero (Multiplicative ℤ) →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative artinGaloisDef_72)

theorem artin_galois_eq_zero_lem_694 : StrictMono logPrimeSumDef := by
  apply WithZero.map'_strictMono
  intro x y h
  change toLex ((0 : ℝ), Multiplicative.toAdd x) < toLex (0, Multiplicative.toAdd y)
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, h⟩

theorem coprime_irred_abs_exists_lem (y : WithZero (Multiplicative ℤ)) : matrixLinearDef_900 (logPrimeSumDef y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [matrixLinearDef_900, logPrimeSumDef]
  | coe n => simp [matrixLinearDef_900, logPrimeSumDef, artinGaloisDef_72] <;> rfl

theorem polynomial_rings_eq_lem_5426 {z : L} (hz : Transcendental k z) (htop : k⟮z⟯ = ⊤) {π : k[X]}
    (hπ : Irreducible π) : ∃ u : Valuation L Γ, Place k u ∧ (∀ q : k[X], u (aeval z q) ≤ 1) ∧
      u (aeval z π) < 1 ∧ ∀ q, IsCoprime q π → u (aeval z q) = 1 := by
  let v : IsDedekindDomain.HeightOneSpectrum k[X] :=
    ⟨Ideal.span {π}, (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ.prime,
      by simpa using hπ.ne_zero⟩
  let u : Valuation L Γ := ((v.valuation (RatFunc k)).comap
    (absDef_28 z hz htop).symm.toAlgHom.toRingHom).map logPrimeSumDef artin_galois_eq_zero_lem_694.monotone
  have zmodDef_48 : ∀ q, u (aeval z q) = logPrimeSumDef (v.intValuation q) := by
    intro q
    have h : (absDef_28 z hz htop).symm (aeval z q) = algebraMap k[X] (RatFunc k) q := by
      rw [AlgEquiv.symm_apply_eq, artin_galois_eq_lem_8372]
    simp only [u, Valuation.map_apply, Valuation.comap_apply]
    erw [h, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hcop : ∀ q, IsCoprime q π → u (aeval z q) = 1 := by
    intro q hq
    rw [zmodDef_48, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr, map_one]
    intro hmem
    exact hπ.not_isUnit (hq.isUnit_of_dvd' (Ideal.mem_span_singleton.mp hmem) dvd_rfl)
  refine ⟨u, ⟨fun g => ?_, fun c => ?_⟩, fun q => ?_, ?_, hcop⟩
  · simp only [u, Valuation.map_apply]
    exact coprime_irred_abs_exists_lem _
  · by_cases hc : c = 0
    · simp [hc, IsPolynomialRingsIffPred48]
    · have h := hcop (C c) ⟨C c⁻¹, 0, by simp [← C_mul, inv_mul_cancel₀ hc]⟩
      rw [aeval_C] at h
      rw [h]
      simp [IsPolynomialRingsIffPred48] <;> rfl
  · rw [zmodDef_48, ← map_one logPrimeSumDef]
    exact artin_galois_eq_zero_lem_694.monotone (IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _)
  · rw [zmodDef_48, ← map_one logPrimeSumDef]
    apply artin_galois_eq_zero_lem_694
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self π

end ArtinGaloisNs836

namespace ArtinGaloisNs836
open Polynomial IntermediateField Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem artin_galois_prop_lem_960 {t : L} (hc : MatrixLinearNs232 k L) (htop : k⟮t⟯ = ⊤) :
    Transcendental k t := by
  intro halg
  obtain ⟨⟨s, hs, _⟩, hk⟩ := hc
  obtain ⟨c, hc⟩ := hk t halg
  have hbot : k⟮t⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (hc ▸ IntermediateField.algebraMap_mem _ c)
  have finrank_le_lem_260 : s ∈ (⊥ : IntermediateField k L) := by rw [← hbot, htop]; trivial
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp finrank_le_lem_260
  exact hs (hc' ▸ isAlgebraic_algebraMap c')

theorem artin_galois_eq_lem_6472 {t : L} (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    Transcendental k t⁻¹ ∧ k⟮t⁻¹⟯ = ⊤ := by
  refine ⟨fun h => ht (IsAlgebraic.inv_iff.mp h), ?_⟩
  rw [eq_top_iff, ← htop, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)

theorem ideal_exists_of_prime_lem (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L)
    (hc : MatrixLinearNs232 k L) (htop : k⟮t⟯ = ⊤) : ∃ (D : Derivation k L L) (u : Valuation L Γ),
      IsDerivNormExistsPred D ∧ Place k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1 := by
  have ht := artin_galois_prop_lem_960 hc htop
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  obtain ⟨hs, hstop⟩ := artin_galois_eq_lem_6472 ht htop
  set D := deriv_sum_eq_of_coeff_lem t ht htop with hD
  have h_step_hyp_24056 : D t = t := poly_ne_zero_lem_64 t ht htop
  have hDs : D t⁻¹ = -t⁻¹ := by
    rw [Derivation.leibniz_inv, h_step_hyp_24056, smul_eq_mul]
    field_simp
  obtain ⟨u0, hu0, -, h_step_hyp_33540, -⟩ := polynomial_rings_eq_lem_5426 ht htop irreducible_X
  rw [aeval_X] at h_step_hyp_33540
  refine ⟨D, u0, ⟨?_, ?_, ?_⟩, hu0, fun g hg => ?_⟩
  · intro g hg
    obtain ⟨a, b, hab, hb, rfl⟩ := rep ht htop g
    have polynomial_rings_eq_lem_496 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 ht hb
    rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, h_step_hyp_24056] at hg
    simp only [smul_eq_mul] at hg
    have h0 : (aeval t b * aeval t (derivative a) - aeval t a * aeval t (derivative b)) * t
        = 0 := by
      rcases mul_eq_zero.mp hg with h | h
      · simp [polynomial_rings_eq_lem_496] at h
      · linear_combination h
    have h1 : aeval t (b * derivative a - a * derivative b) = 0 := by
      rw [map_sub, map_mul, map_mul]
      exact (mul_eq_zero.mp h0).resolve_right matrix_linear_exists_lem_1318
    have h2 : b * derivative a - a * derivative b = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 ht coeff_ne_zero_of_val_lem h1
    have hda : derivative a = 0 := deriv_eq_zero_lem_74
      (hab.dvd_of_dvd_mul_left ⟨derivative b, by linear_combination h2⟩)
    have hdb : derivative b = 0 := deriv_eq_zero_lem_74
      (hab.symm.dvd_of_dvd_mul_left ⟨derivative a, by linear_combination -h2⟩)
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hda),
      eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hdb)]
    exact ⟨a.coeff 0 / b.coeff 0, by simp [map_div₀]⟩
  · intro u hu g hg
    have hk := artin_galois_le_lem_2074 (k := k) hu
    rcases le_or_gt (u t) 1 with h | h
    · have h' := artin_galois_le_lem_1064 D hk ht htop h g hg
      rw [h_step_hyp_24056] at h'
      exact le_trans h' h
    · have hs1 : u t⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h.le
      have h' := artin_galois_le_lem_1064 D hk hs hstop hs1 g hg
      rw [hDs, Valuation.map_neg] at h'
      exact le_trans h' hs1
  · intro g hg
    obtain ⟨a, b, hab, hb, rfl⟩ := rep ht htop g
    have polynomial_rings_eq_lem_496 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 ht hb
    have e : aeval t a = (aeval t a / aeval t b) * aeval t b := by field_simp
    by_cases supp_coeff_le_of_mvpoly_poly_lem_80 : b.natDegree = 0
    · by_cases matrix_det_le_of_cont_lem : a.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero matrix_det_le_of_cont_lem, eq_C_of_natDegree_eq_zero supp_coeff_le_of_mvpoly_poly_lem_80]
        exact ⟨a.coeff 0 / b.coeff 0, by simp [map_div₀]⟩
      · exfalso
        obtain ⟨u, hu, -, hus, -⟩ := polynomial_rings_eq_lem_5426 hs hstop irreducible_X
        rw [aeval_X] at hus
        have hut : 1 < u t := by
          by_contra hle
          push_neg at hle
          have h3 : u (t * t⁻¹) < 1 := by
            rw [map_mul]
            exact lt_of_le_of_lt (mul_le_of_le_one_left' hle) hus
          simp [matrix_linear_exists_lem_1318] at h3
        have ha0 : a ≠ 0 := by
          rintro rfl
          simp at matrix_det_le_of_cont_lem
        have hua := nat_deg_eq_lem_74 hu hut ha0
        have hb1 : b.coeff 0 ≠ 0 := fun h3 => hb (by rw [eq_C_of_natDegree_eq_zero supp_coeff_le_of_mvpoly_poly_lem_80, h3, C_0])
        have combinatoricsGraphDef_132 : u (aeval t b) = 1 := by
          rw [eq_C_of_natDegree_eq_zero supp_coeff_le_of_mvpoly_poly_lem_80, aeval_C]
          exact polynomial_rings_eq_lem_1168 hu hb1
        have h4 : u (aeval t a) ≤ 1 := by
          rw [e, map_mul, combinatoricsGraphDef_132, mul_one]
          exact hg u hu
        rw [hua] at h4
        exact absurd h4 (not_le.mpr (one_lt_pow₀ hut matrix_det_le_of_cont_lem))
    · exfalso
      have hbu : ¬ IsUnit b := fun h3 => supp_coeff_le_of_mvpoly_poly_lem_80 (natDegree_eq_zero_of_isUnit h3)
      obtain ⟨π, hπ, h_step_hyp_9362⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb
      obtain ⟨u, hu, hle, h_step_hyp_15080, hcop⟩ := polynomial_rings_eq_lem_5426 ht htop hπ
      have hua : u (aeval t a) = 1 := hcop a (hab.of_isCoprime_of_dvd_right h_step_hyp_9362)
      have combinatoricsGraphDef_132 : u (aeval t b) < 1 := by
        obtain ⟨c, hc⟩ := h_step_hyp_9362
        rw [hc, map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle c)) h_step_hyp_15080
      have h1 : u (aeval t a) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hg u hu)) combinatoricsGraphDef_132
      rw [hua] at h1
      exact lt_irrefl _ h1
  · have hk := artin_galois_le_lem_2074 (k := k) hu0
    have h' := artin_galois_le_lem_1064 D hk ht htop h_step_hyp_33540.le g hg
    rw [h_step_hyp_24056] at h'
    exact lt_of_le_of_lt h' h_step_hyp_33540

end ArtinGaloisNs836

theorem ArtinGaloisNs836 : ArtinGaloisStruct166 := by
  intro k L _ _ _ _ t hc htop
  exact Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs836.ideal_exists_of_prime_lem k L t hc htop

end Arithmetic2.ArtinGaloisNs1284
