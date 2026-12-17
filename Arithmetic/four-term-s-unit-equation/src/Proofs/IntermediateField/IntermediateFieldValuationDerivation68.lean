import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

namespace AuxNs2003
open Polynomial IntermediateField

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def aux_decl_377 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : RatFunc k ≃ₐ[k] L :=
  (RatFunc.algEquivOfTranscendental t ht).trans ((equivOfEq htop).trans topEquiv)

theorem aux_eq_lem_6331 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    aux_decl_377 t ht htop RatFunc.X = t := by
  simp [aux_decl_377, RatFunc.algEquivOfTranscendental_X]

theorem poly_alg_hom_eq_lem_50 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (q : k[X]) :
    aux_decl_377 t ht htop (algebraMap k[X] (RatFunc k) q) = aeval t q := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap]
  have h := (Polynomial.aeval_algHom_apply (aux_decl_377 t ht htop).toAlgHom RatFunc.X q).symm
  simpa [aux_eq_lem_6331] using h

theorem aeval_ne_zero_lem_27 {t : L} (ht : Transcendental k t) {q : k[X]} (hq : q ≠ 0) :
    aeval t q ≠ 0 := fun h => ht ⟨q, hq, h⟩

def auxDef_340 (t : L) : TrivSqZeroExt L L := TrivSqZeroExt.inl t + TrivSqZeroExt.inr t

theorem aeval_eq_lem_163 (t : L) (q : k[X]) : (aeval (auxDef_340 t) q).fst = aeval t q := by
  have h := Polynomial.aeval_algHom_apply (TrivSqZeroExt.fstHom k L L) (auxDef_340 t) q
  simpa [auxDef_340] using h.symm

theorem poly_aeval_lem_6 {t : L} (ht : Transcendental k t) (y : nonZeroDivisors k[X]) :
    IsUnit (aeval (auxDef_340 t) (y : k[X])) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, aeval_eq_lem_163, isUnit_iff_ne_zero]
  exact aeval_ne_zero_lem_27 ht (nonZeroDivisors.coe_ne_zero y)

def aux_sym_18 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : L →ₐ[k] TrivSqZeroExt L L :=
  (IsLocalization.liftAlgHom (M := nonZeroDivisors k[X]) (S := RatFunc k)
    (poly_aeval_lem_6 ht)).comp (aux_decl_377 t ht htop).symm.toAlgHom

theorem aux_eq_lem_1902 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (x : L) :
    (aux_sym_18 t ht htop x).fst = x := by
  have h : (TrivSqZeroExt.fstHom k L L).comp (IsLocalization.liftAlgHom
      (M := nonZeroDivisors k[X]) (S := RatFunc k) (poly_aeval_lem_6 ht)) =
      (aux_decl_377 t ht htop).toAlgHom := by
    apply IsLocalization.algHom_ext (nonZeroDivisors k[X])
    apply Polynomial.algHom_ext
    change (IsLocalization.lift (poly_aeval_lem_6 ht) (algebraMap k[X] (RatFunc k) X)).fst =
      aux_decl_377 t ht htop (algebraMap k[X] (RatFunc k) X)
    rw [IsLocalization.lift_eq, poly_alg_hom_eq_lem_50]
    exact aeval_eq_lem_163 (k := k) t X
  have h2 := congrArg (fun φ : RatFunc k →ₐ[k] L => φ ((aux_decl_377 t ht htop).symm x)) h
  simpa [aux_sym_18] using h2

theorem aux_eq_lem_8449 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    aux_sym_18 t ht htop t = auxDef_340 t := by
  have h : (aux_decl_377 t ht htop).symm t = algebraMap k[X] (RatFunc k) X := by
    rw [AlgEquiv.symm_apply_eq, poly_alg_hom_eq_lem_50, aeval_X]
  change IsLocalization.lift (poly_aeval_lem_6 ht) ((aux_decl_377 t ht htop).symm t) = _
  rw [h, IsLocalization.lift_eq]
  exact aeval_X _

def aux_sym_1508 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : Derivation k L L :=
  Derivation.mk' (((TrivSqZeroExt.sndHom L L).restrictScalars k).comp
    (aux_sym_18 t ht htop).toLinearMap) (by
      intro a b
      simp [TrivSqZeroExt.snd_mul, aux_eq_lem_1902, mul_comm])

theorem aux_eq_lem_16194 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : aux_sym_1508 t ht htop t = t := by
  simp [aux_sym_1508, aux_eq_lem_8449, auxDef_340]

end AuxNs2003

namespace AuxNs2003
open Polynomial IntermediateField aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem aux_eq_lem_6578 {γ : Γ} (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) (ho : aux_sym_9748 γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, not_false_eq_true, dif_neg, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simpa using hl
  · simpa using ho

theorem eq_of_valuation_lem_60 {u : Valuation L Γ} (hu : aux_sym_9762 k u) {c : k} (hc : c ≠ 0) :
    u (algebraMap k L c) = 1 :=
  aux_eq_lem_6578 (by simpa using hc) (hu.1 _) (hu.2 c)

theorem alg_hom_le_of_valuation_lem_7 {u : Valuation L Γ} (hu : aux_sym_9762 k u) (c : k) :
    u (algebraMap k L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (eq_of_valuation_lem_60 hu hc).le

theorem aeval_le_lem_7 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : u z ≤ 1) (q : k[X]) : u (aeval z q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  apply u.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hk _) (pow_le_one' hz i)

theorem aeval_le_of_valuation_poly_lem_2 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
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

theorem poly_aeval_eq_of_valuation_lem_6 {u : Valuation L Γ} (hu : aux_sym_9762 k u) {z : L} (hz : 1 < u z)
    {q : k[X]} (hq : q ≠ 0) : u (aeval z q) = u z ^ q.natDegree := by
  have hk := alg_hom_le_of_valuation_lem_7 (k := k) hu
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have htop : u (aeval z (C q.leadingCoeff * X ^ q.natDegree)) = u z ^ q.natDegree := by
    rw [map_mul, aeval_C, aeval_X_pow, map_mul, map_pow, eq_of_valuation_lem_60 hu hlc, one_mul]
  rcases Nat.eq_zero_or_pos q.natDegree with h | h
  · rw [← htop, ← eraseLead_add_C_mul_X_pow q]
    rw [eraseLead_natDegree_lt_or_eraseLead_eq_zero q |>.resolve_left (by omega)]
    simp [h]
  · conv_lhs => rw [← eraseLead_add_C_mul_X_pow q]
    rw [map_add, u.map_add_eq_of_lt_right, htop]
    rw [htop]
    calc u (aeval z q.eraseLead) ≤ u z ^ (q.natDegree - 1) :=
          aeval_le_of_valuation_poly_lem_2 hk hz.le (eraseLead_natDegree_le q)
      _ < u z ^ q.natDegree := pow_lt_pow_right₀ hz (by omega)

theorem aeval_eq_of_valuation_poly_lem_2 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : u z ≤ 1) {a b : k[X]} (hab : IsCoprime a b)
    (hle : u (aeval z a) ≤ u (aeval z b)) : u (aeval z b) = 1 := by
  obtain ⟨r, s, h⟩ := hab
  have h1 : aeval z r * aeval z a + aeval z s * aeval z b = 1 := by
    simpa using congrArg (aeval z) h
  refine le_antisymm (aeval_le_lem_7 hk hz b) ?_
  by_contra hlt
  push_neg at hlt
  have : u (1 : L) < 1 := by
    rw [← h1]
    refine lt_of_le_of_lt (u.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (aeval_le_lem_7 hk hz r))
        (lt_of_le_of_lt hle hlt)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (aeval_le_lem_7 hk hz s)) hlt
  simp at this

end AuxNs2003

namespace AuxNs2003
open Polynomial IntermediateField aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem rep {z : L} (hz : Transcendental k z) (htop : k⟮z⟯ = ⊤) (g : L) :
    ∃ a b : k[X], IsCoprime a b ∧ b ≠ 0 ∧ g = aeval z a / aeval z b := by
  have hg : g ∈ k⟮z⟯ := by rw [htop]; trivial
  set r := (RatFunc.algEquivOfTranscendental z hz).symm ⟨g, hg⟩
  refine ⟨r.num, r.denom, RatFunc.isCoprime_num_denom _, RatFunc.denom_ne_zero _, ?_⟩
  rw [← RatFunc.algEquivOfTranscendental_apply z hz, AlgEquiv.apply_symm_apply]

theorem eq_zero_of_poly_lem_26 {p : k[X]} (h : p ∣ derivative p) : derivative p = 0 := by
  by_contra aux_sym_8036
  have h1 := natDegree_le_of_dvd h aux_sym_8036
  have h2 : p.natDegree ≠ 0 := by
    intro h0
    exact aux_sym_8036 (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
  exact absurd (natDegree_derivative_lt h2) (not_lt.mpr h1)

theorem le_of_valuation_derivation_lem_113 (D : Derivation k L L) {u : Valuation L Γ}
    (hk : ∀ c : k, u (algebraMap k L c) ≤ 1) {z : L} (hzt : Transcendental k z)
    (h_step_49952 : k⟮z⟯ = ⊤) (hz : u z ≤ 1) (g : L) (hg : u g ≤ 1) : u (D g) ≤ u (D z) := by
  obtain ⟨a, b, hab, hb, rfl⟩ := rep hzt h_step_49952 g
  have aux_sym_989 : aeval z b ≠ 0 := aeval_ne_zero_lem_27 hzt hb
  have hle : u (aeval z a) ≤ u (aeval z b) := by
    have e : aeval z a = (aeval z a / aeval z b) * aeval z b := by field_simp
    rw [e, map_mul]
    exact mul_le_of_le_one_left' hg
  have hb1 := aeval_eq_of_valuation_poly_lem_2 hk hz hab hle
  have aux_sym_4153 : u (aeval z a) ≤ 1 := hb1 ▸ hle
  rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval]
  simp only [smul_eq_mul]
  rw [map_mul, map_pow, map_inv₀, hb1, inv_one, one_pow, one_mul]
  refine le_trans (u.map_sub _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, hb1, one_mul]
    exact mul_le_of_le_one_left' (aeval_le_lem_7 hk hz _)
  · rw [map_mul, map_mul]
    calc u (aeval z a) * (u (aeval z (derivative b)) * u (D z)) ≤ 1 * (1 * u (D z)) :=
          mul_le_mul' aux_sym_4153 (mul_le_mul' (aeval_le_lem_7 hk hz _) le_rfl)
      _ = u (D z) := by rw [one_mul, one_mul]

def aux_sym_406 : ℤ →+ ℝ ×ₗ ℤ where
  toFun n := toLex (0, n)
  map_zero' := rfl
  map_add' a b := by
    apply ofLex.injective
    ext <;> simp

def aux_decl_345 : WithZero (Multiplicative ℤ) →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative aux_sym_406)

theorem aux_lem_23697 : StrictMono aux_decl_345 := by
  apply WithZero.map'_strictMono
  intro x y h
  change toLex ((0 : ℝ), Multiplicative.toAdd x) < toLex (0, Multiplicative.toAdd y)
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, h⟩

theorem aux_eq_zero_lem_406 (y : WithZero (Multiplicative ℤ)) : aux_sym_6360 (aux_decl_345 y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [aux_sym_6360, aux_decl_345]
  | coe n => simp [aux_sym_6360, aux_decl_345, aux_sym_406] <;> rfl

theorem aux_lem_24376 {z : L} (hz : Transcendental k z) (htop : k⟮z⟯ = ⊤) {π : k[X]}
    (hπ : Irreducible π) : ∃ u : Valuation L Γ, aux_sym_9762 k u ∧ (∀ q : k[X], u (aeval z q) ≤ 1) ∧
      u (aeval z π) < 1 ∧ ∀ q, IsCoprime q π → u (aeval z q) = 1 := by
  let v : IsDedekindDomain.HeightOneSpectrum k[X] :=
    ⟨Ideal.span {π}, (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ.prime,
      by simpa using hπ.ne_zero⟩
  let u : Valuation L Γ := ((v.valuation (RatFunc k)).comap
    (aux_decl_377 z hz htop).symm.toAlgHom.toRingHom).map aux_decl_345 aux_lem_23697.monotone
  have aux_sym_1515 : ∀ q, u (aeval z q) = aux_decl_345 (v.intValuation q) := by
    intro q
    have h : (aux_decl_377 z hz htop).symm (aeval z q) = algebraMap k[X] (RatFunc k) q := by
      rw [AlgEquiv.symm_apply_eq, poly_alg_hom_eq_lem_50]
    simp only [u, Valuation.map_apply, Valuation.comap_apply]
    erw [h, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hcop : ∀ q, IsCoprime q π → u (aeval z q) = 1 := by
    intro q hq
    rw [aux_sym_1515, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr, map_one]
    intro hmem
    exact hπ.not_isUnit (hq.isUnit_of_dvd' (Ideal.mem_span_singleton.mp hmem) dvd_rfl)
  refine ⟨u, ⟨fun g => ?_, fun c => ?_⟩, fun q => ?_, ?_, hcop⟩
  · simp only [u, Valuation.map_apply]
    exact aux_eq_zero_lem_406 _
  · by_cases hc : c = 0
    · simp [hc, aux_sym_9748]
    · have h := hcop (C c) ⟨C c⁻¹, 0, by simp [← C_mul, inv_mul_cancel₀ hc]⟩
      rw [aeval_C] at h
      rw [h]
      simp [aux_sym_9748] <;> rfl
  · rw [aux_sym_1515, ← map_one aux_decl_345]
    exact aux_lem_23697.monotone (IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _)
  · rw [aux_sym_1515, ← map_one aux_decl_345]
    apply aux_lem_23697
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self π

end AuxNs2003

namespace AuxNs2003
open Polynomial IntermediateField aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem aux_lem_9578 {t : L} (hc : AuxNs699 k L) (htop : k⟮t⟯ = ⊤) :
    Transcendental k t := by
  intro halg
  obtain ⟨⟨s, hs, _⟩, hk⟩ := hc
  obtain ⟨c, hc⟩ := hk t halg
  have hbot : k⟮t⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (hc ▸ IntermediateField.algebraMap_mem _ c)
  have aux_sym_8090 : s ∈ (⊥ : IntermediateField k L) := by rw [← hbot, htop]; trivial
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp aux_sym_8090
  exact hs (hc' ▸ isAlgebraic_algebraMap c')

theorem aux_eq_lem_10301 {t : L} (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    Transcendental k t⁻¹ ∧ k⟮t⁻¹⟯ = ⊤ := by
  refine ⟨fun h => ht (IsAlgebraic.inv_iff.mp h), ?_⟩
  rw [eq_top_iff, ← htop, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)

theorem aux_decl_21 (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L)
    (hc : AuxNs699 k L) (htop : k⟮t⟯ = ⊤) : ∃ (D : Derivation k L L) (u : Valuation L Γ),
      aux_decl_37 D ∧ aux_sym_9762 k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1 := by
  have ht := aux_lem_9578 hc htop
  have aux_sym_9449 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  obtain ⟨hs, hstop⟩ := aux_eq_lem_10301 ht htop
  set D := aux_sym_1508 t ht htop with hD
  have h_step_21322 : D t = t := aux_eq_lem_16194 t ht htop
  have hDs : D t⁻¹ = -t⁻¹ := by
    rw [Derivation.leibniz_inv, h_step_21322, smul_eq_mul]
    field_simp
  obtain ⟨u0, hu0, -, h_step_29529, -⟩ := aux_lem_24376 ht htop irreducible_X
  rw [aeval_X] at h_step_29529
  refine ⟨D, u0, ⟨?_, ?_, ?_⟩, hu0, fun g hg => ?_⟩
  · intro g hg
    obtain ⟨a, b, hab, hb, rfl⟩ := rep ht htop g
    have aux_sym_989 := aeval_ne_zero_lem_27 ht hb
    rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, h_step_21322] at hg
    simp only [smul_eq_mul] at hg
    have h0 : (aeval t b * aeval t (derivative a) - aeval t a * aeval t (derivative b)) * t
        = 0 := by
      rcases mul_eq_zero.mp hg with h | h
      · simp [aux_sym_989] at h
      · linear_combination h
    have h1 : aeval t (b * derivative a - a * derivative b) = 0 := by
      rw [map_sub, map_mul, map_mul]
      exact (mul_eq_zero.mp h0).resolve_right aux_sym_9449
    have h2 : b * derivative a - a * derivative b = 0 := by
      by_contra aux_sym_8036
      exact aeval_ne_zero_lem_27 ht aux_sym_8036 h1
    have hda : derivative a = 0 := eq_zero_of_poly_lem_26
      (hab.dvd_of_dvd_mul_left ⟨derivative b, by linear_combination h2⟩)
    have hdb : derivative b = 0 := eq_zero_of_poly_lem_26
      (hab.symm.dvd_of_dvd_mul_left ⟨derivative a, by linear_combination -h2⟩)
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hda),
      eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hdb)]
    exact ⟨a.coeff 0 / b.coeff 0, by simp [map_div₀]⟩
  · intro u hu g hg
    have hk := alg_hom_le_of_valuation_lem_7 (k := k) hu
    rcases le_or_gt (u t) 1 with h | h
    · have h' := le_of_valuation_derivation_lem_113 D hk ht htop h g hg
      rw [h_step_21322] at h'
      exact le_trans h' h
    · have hs1 : u t⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h.le
      have h' := le_of_valuation_derivation_lem_113 D hk hs hstop hs1 g hg
      rw [hDs, Valuation.map_neg] at h'
      exact le_trans h' hs1
  · intro g hg
    obtain ⟨a, b, hab, hb, rfl⟩ := rep ht htop g
    have aux_sym_989 := aeval_ne_zero_lem_27 ht hb
    have e : aeval t a = (aeval t a / aeval t b) * aeval t b := by field_simp
    by_cases aux_sym_7917 : b.natDegree = 0
    · by_cases aux_sym_5150 : a.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero aux_sym_5150, eq_C_of_natDegree_eq_zero aux_sym_7917]
        exact ⟨a.coeff 0 / b.coeff 0, by simp [map_div₀]⟩
      · exfalso
        obtain ⟨u, hu, -, hus, -⟩ := aux_lem_24376 hs hstop irreducible_X
        rw [aeval_X] at hus
        have hut : 1 < u t := by
          by_contra hle
          push_neg at hle
          have h3 : u (t * t⁻¹) < 1 := by
            rw [map_mul]
            exact lt_of_le_of_lt (mul_le_of_le_one_left' hle) hus
          simp [aux_sym_9449] at h3
        have ha0 : a ≠ 0 := by
          rintro rfl
          simp at aux_sym_5150
        have hua := poly_aeval_eq_of_valuation_lem_6 hu hut ha0
        have hb1 : b.coeff 0 ≠ 0 := fun h3 => hb (by rw [eq_C_of_natDegree_eq_zero aux_sym_7917, h3, C_0])
        have aux_sym_1520 : u (aeval t b) = 1 := by
          rw [eq_C_of_natDegree_eq_zero aux_sym_7917, aeval_C]
          exact eq_of_valuation_lem_60 hu hb1
        have h4 : u (aeval t a) ≤ 1 := by
          rw [e, map_mul, aux_sym_1520, mul_one]
          exact hg u hu
        rw [hua] at h4
        exact absurd h4 (not_le.mpr (one_lt_pow₀ hut aux_sym_5150))
    · exfalso
      have hbu : ¬ IsUnit b := fun h3 => aux_sym_7917 (natDegree_eq_zero_of_isUnit h3)
      obtain ⟨π, hπ, h_step_8219⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb
      obtain ⟨u, hu, hle, h_step_13317, hcop⟩ := aux_lem_24376 ht htop hπ
      have hua : u (aeval t a) = 1 := hcop a (hab.of_isCoprime_of_dvd_right h_step_8219)
      have aux_sym_1520 : u (aeval t b) < 1 := by
        obtain ⟨c, hc⟩ := h_step_8219
        rw [hc, map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle c)) h_step_13317
      have h1 : u (aeval t a) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hg u hu)) aux_sym_1520
      rw [hua] at h1
      exact lt_irrefl _ h1
  · have hk := alg_hom_le_of_valuation_lem_7 (k := k) hu0
    have h' := le_of_valuation_derivation_lem_113 D hk ht htop h_step_29529.le g hg
    rw [h_step_21322] at h'
    exact lt_of_le_of_lt h' h_step_29529

end AuxNs2003

theorem AuxNs2003 : valuationDerivationDef_3 := by
  intro k L _ _ _ _ t hc htop
  exact aux_sym_5167.aux_sym_4461.AuxNs2003.aux_decl_21 k L t hc htop

end aux_sym_5167.aux_sym_4461
