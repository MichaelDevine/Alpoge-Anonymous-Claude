import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.NumberField.NumberFieldMvpolyFinrank32
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField
import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq
import Proofs.Weierstrass.WeierstrassNumberFieldValuation
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq14
import Proofs.Weierstrass.WeierstrassNumberFieldPlaceLe2
import Proofs.General.AuxLemmas186
import Proofs.Weierstrass.WeierstrassMod2
import Proofs.Weierstrass.WeierstrassPolyAlgHomNeZero
import Proofs.Weierstrass.WeierstrassPolySubfieldEq
import Proofs.Weierstrass.WeierstrassPolyFinsetEq
import Proofs.General.AuxLemmas92

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.F.AuxNs2877

open NumberField IsDedekindDomain

noncomputable section

section h_step_15361

variable {E : Type} [Field E] [NumberField E]

open Classical in
def aux_decl_684 (w : HeightOneSpectrum (𝓞 E)) : AddValuation E (WithTop ℤ) :=
  AddValuation.of
    (fun x => if x = 0 then ⊤ else (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ))
    (by simp) (by simp)
    (by
      intro x y
      by_cases hxy : x + y = 0
      · simp [hxy]
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, hxy, if_false]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      have h_step_17313 : w.valuation E (x + y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hxy
      have hle := (w.valuation E).map_add x y
      rw [← WithTop.coe_min, WithTop.coe_le_coe]
      rcases le_total (w.valuation E x) (w.valuation E y) with h | h
      · rw [max_eq_right h] at hle
        have := (WithZero.log_le_log h_step_17313 hvy).mpr hle
        have := min_le_right (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega
      · rw [max_eq_left h] at hle
        have := (WithZero.log_le_log h_step_17313 hvx).mpr hle
        have := min_le_left (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega)
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      simp only [hx, hy, mul_eq_zero, or_self, if_false, map_mul, WithZero.log_mul hvx hvy]
      rw [← WithTop.coe_add]
      congr 1
      ring)

theorem log_eq_lem_99 (w : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) :
    aux_decl_684 w x = (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ) := by
  simp [aux_decl_684, AddValuation.of_apply, hx]

variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem aux_lem_5192 (v : HeightOneSpectrum (𝓞 F)) :
    ∃ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨Q, hQ, hlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  have aux_sym_8036 : Q ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [hlo.over, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨⟨Q, hQ.isPrime, aux_sym_8036⟩, hlo⟩

theorem alg_hom_log_lem_2 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] {x : F} (hx : x ≠ 0) :
    aux_decl_684 w (algebraMap F E x) =
      ((((v.asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℤ) * (-(WithZero.log (v.valuation F x))) : ℤ) :
        WithTop ℤ) := by
  rw [log_eq_lem_99 w ((map_ne_zero _).mpr hx), ← HeightOneSpectrum.valuation_liesOver E v w,
    WithZero.log_pow]
  congr 1
  simp

theorem aux_lt_lem_345 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] : 0 < v.asIdeal.ramificationIdx' w.asIdeal :=
  Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot)

end h_step_15361

end

end aux_sym_8266.F.AuxNs2877

namespace aux_sym_8266.F.AuxNs2877

open aux_sym_8266 aux_sym_8266.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem ideal_log_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : Core.numberFieldDef_19 v x =
      (Ideal.absNorm v.asIdeal : ℝ) ^ ((WithZero.log (v.valuation F x) : ℤ) : ℝ) := by
  have aux_sym_6589 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv F v) x = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589]
  have : (WithZero.unzero aux_sym_6589).toAdd = WithZero.log (v.valuation F x) := by
    revert aux_sym_6589
    generalize v.valuation F x = y
    intro hy
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    rfl
  rw [this, Real.rpow_intCast]
  push_cast
  rfl

theorem ideal_log_ne_zero_of_number_field_lem_2 (aux_sym_6041 : aux_sym_8266.C.aux_sym_11020) (h_step_4210 : aux_sym_8266.C.subfieldCoeffDef_2) (h_step_24718 : aux_sym_8266.C.auxDef_7211) (h_step_47255 : V.numberFieldLogDef_16) (h_step_1918 : aux_sym_8266.F.ringHomDef_29)
    {F L h_step_41886 : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [DecidableEq L] [Field h_step_41886] [CharZero h_step_41886] [DecidableEq h_step_41886] (φ : L →+* h_step_41886) (ψ : F →+* h_step_41886)
    (hψ : ∀ x, φ (algebraMap F L x) = ψ x)
    (aux_sym_2133 : F) (h0 : aux_sym_2133 ≠ 0) (h1 : aux_sym_2133 ≠ 1) (lL : L) (h_step_40477 : algebraMap F L aux_sym_2133 = lL)
    (N : ℕ) (hN : 0 < N)
    (aux_sym_2321 : (aux_sym_7379 lL).toAffine.Point) (h_step_43054 : addOrderOf aux_sym_2321 = N)
    (m : (aux_sym_7379 lL).toAffine.Point →+ (aux_sym_7379 (φ lL)).toAffine.Point)
    (hm : Function.Injective m)
    (hms : ∀ (x y : L) (h : (aux_sym_7379 lL).toAffine.Nonsingular x y),
        ∃ h' : (aux_sym_7379 (φ lL)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h')
    (h_step_30864 : ∀ n, n ∣ N → ∀ i, ∃ c : F, ψ c =
      (aux_sym_10647 (φ lL) (AddSubgroup.zmultiples ((N / n) • m aux_sym_2321))).coeff i)
    (v : HeightOneSpectrum (𝓞 F)) (aux_sym_3543 : v.valuation F (2 * (N : F)) = 1)
    (h_step_756 : v.valuation F aux_sym_2133 < 1) :
    ∃ α, α ∣ N ∧ ∃ γ : F, γ ≠ 0 ∧
      ψ γ = V.aux_sym_9676 (φ lL) (AddSubgroup.zmultiples ((N / α) • m aux_sym_2321)) ∧
      Core.numberFieldDef_19 v γ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
      aux_decl_372 γ ≤ 2 * aux_decl_372 aux_sym_2133 + 20 * Real.log (2 * N) := by
  have h_step_53468 : Function.Injective (algebraMap F L) := (algebraMap F L).injective
  have h_step_17229 : lL ≠ 0 := by rw [← h_step_40477]; exact (_root_.map_ne_zero _).mpr h0
  have aux_sym_2961 : lL ≠ 1 := fun h => h1 (h_step_53468 (by rw [h_step_40477, h, map_one]))
  set aux_sym_5538 := AddSubgroup.zmultiples aux_sym_2321 with aux_sym_7773
  have h_step_15102 : Nat.card aux_sym_5538 = N := by rw [aux_sym_7773, Nat.card_zmultiples, h_step_43054]
  have : Finite aux_sym_5538 := Nat.finite_of_card_ne_zero (by omega)
  have h_step_40267 : aux_sym_61 lL aux_sym_5538 = N := h_step_15102
  have h_step_42045 : aux_sym_5538.map m = AddSubgroup.zmultiples (m aux_sym_2321) := by
    rw [aux_sym_7773, AddMonoidHom.map_zmultiples]
  have h_step_12423 : addOrderOf (m aux_sym_2321) = N := by rw [addOrderOf_injective m hm aux_sym_2321, h_step_43054]
  set K0 : Subfield L := (algebraMap F L).fieldRange with hK0
  have h_step_15556 : ∀ c : L, (∃ f : F, ψ f = φ c) → c ∈ K0 := by
    rintro c ⟨f, hf⟩
    refine ⟨f, φ.injective ?_⟩
    rw [hψ, hf]
  have h_step_31339 : ∀ i, (aux_sym_10647 lL aux_sym_5538).coeff i ∈ K0 := by
    intro i
    apply h_step_15556
    obtain ⟨c, hc⟩ := h_step_30864 N dvd_rfl i
    refine ⟨c, ?_⟩
    rw [hc, Nat.div_self hN, one_smul, ← h_step_42045, (h_step_1918 L h_step_41886 φ lL m hms aux_sym_5538).2.2.1,
      Polynomial.coeff_map]
  obtain ⟨w, hw⟩ := aux_lem_5192 (E := L) v
  set e := v.asIdeal.ramificationIdx' w.asIdeal with he
  have h_step_1284 : 0 < e := aux_lt_lem_345 v w
  have h_step_580 : v.valuation F aux_sym_2133 ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have h_step_23113 : WithZero.log (v.valuation F aux_sym_2133) < 0 := by
    have := (WithZero.log_lt_log h_step_580 one_ne_zero).mpr h_step_756
    simpa using this
  set o : ℕ := (-(WithZero.log (v.valuation F aux_sym_2133))).toNat with ho
  have h_step_32016 : ((o : ℕ) : ℤ) = -(WithZero.log (v.valuation F aux_sym_2133)) := by
    rw [ho, Int.toNat_of_nonneg (by omega)]
  have h_step_48843 : 0 < o := by omega
  have hwl : aux_decl_684 w lL = ((((e * o : ℕ)) : ℤ) : WithTop ℤ) := by
    rw [← h_step_40477, alg_hom_log_lem_2 v w h0]
    congr 1
    push_cast
    rw [h_step_32016]
  have h_step_16116 : aux_decl_684 w (2 * (aux_sym_61 lL aux_sym_5538 : L)) = 0 := by
    have h2 : (2 * (aux_sym_61 lL aux_sym_5538 : L)) = algebraMap F L (2 * (N : F)) := by
      rw [h_step_40267, map_mul, map_natCast, map_ofNat]
    have h_step_21213 : (2 * (N : F)) ≠ 0 := by
      have : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      exact mul_ne_zero two_ne_zero this
    rw [h2, alg_hom_log_lem_2 v w h_step_21213, aux_sym_3543]
    simp
  have aux_sym_2075 : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, aux_decl_684 w x = (((e : ℤ) * k : ℤ) : WithTop ℤ) := by
    rintro x ⟨f, rfl⟩ hx
    have hf : f ≠ 0 := fun h => hx (by rw [h, map_zero])
    exact ⟨_, alg_hom_log_lem_2 v w hf⟩
  obtain ⟨C0, h_step_33773, he0, hineq⟩ := aux_sym_6041 L (aux_decl_684 w) lL h_step_17229 aux_sym_2961 aux_sym_5538 K0 e (e * o) h_step_16116 hwl
    (Nat.mul_pos h_step_1284 h_step_48843) ⟨aux_sym_2133, h_step_40477⟩ h_step_31339 aux_sym_2075
  have h_step_43534 : C0 ≤ aux_sym_5538 := fun T hT => ((h_step_33773 T).mp hT).1
  have : Finite C0 := Finite.of_injective _ (AddSubgroup.inclusion_injective h_step_43534)
  set α := Nat.card C0 with hα
  have h_step_46541 : 0 < α := Nat.card_pos
  have h_step_55383 : α ∣ N := h_step_15102 ▸ AddSubgroup.card_dvd_of_le h_step_43534
  have h_step_41110 : N ≤ 4 * o * α ^ 2 := by
    rw [h_step_40267] at hineq
    have : N * e ≤ (4 * o * α ^ 2) * e := by
      calc N * e ≤ 4 * (e * o) * α ^ 2 := hineq
        _ = (4 * o * α ^ 2) * e := by ring
    exact Nat.le_of_mul_le_mul_right this h_step_1284
  have h_step_31337 : C0.map m = AddSubgroup.zmultiples ((N / α) • m aux_sym_2321) := by
    have hle : C0.map m ≤ AddSubgroup.zmultiples (m aux_sym_2321) := h_step_42045 ▸ AddSubgroup.map_mono h_step_43534
    have := card_eq_lem_181 (m aux_sym_2321) N h_step_12423 hN (C0.map m) hle
    rwa [AddSubgroup.card_map_of_injective hm] at this
  have h_step_54817 := h_step_1918 L h_step_41886 φ lL m hms C0
  have h_step_9616 : ∀ i, (aux_sym_10647 lL C0).coeff i ∈ K0 := by
    intro i
    apply h_step_15556
    obtain ⟨c, hc⟩ := h_step_30864 α h_step_55383 i
    refine ⟨c, ?_⟩
    rw [hc, ← h_step_31337, h_step_54817.2.2.1, Polynomial.coeff_map]
  obtain ⟨γ, hγ⟩ := h_step_4210 L lL h_step_17229 aux_sym_2961 C0 he0 K0 ⟨aux_sym_2133, h_step_40477⟩ h_step_9616
  have h_step_12067 := h_step_24718 L (aux_decl_684 w) lL h_step_17229 aux_sym_2961 C0 (by
    intro T hT
    rcases ((h_step_33773 T).mp hT.1).2 with h | h
    · exact absurd h hT.2
    · exact h)
  rw [hwl] at h_step_12067
  have h_step_29846 : γ ≠ 0 := by
    intro h
    rw [← hγ, h, map_zero, AddValuation.map_zero] at h_step_12067
    exact WithTop.top_ne_coe (by rw [h_step_12067]; rfl)
  rw [← hγ, alg_hom_log_lem_2 v w h_step_29846] at h_step_12067
  have h_step_44350 : aux_sym_61 lL C0 = α := rfl
  rw [h_step_44350, ← WithTop.coe_nsmul, WithTop.coe_inj] at h_step_12067
  have aux_sym_1515 : -(WithZero.log (v.valuation F γ)) = (α * o : ℕ) := by
    have h3 : (e : ℤ) * (-(WithZero.log (v.valuation F γ))) = (e : ℤ) * ((α * o : ℕ) : ℤ) := by
      rw [h_step_12067]; push_cast; ring
    exact mul_left_cancel₀ (by exact_mod_cast h_step_1284.ne') h3
  refine ⟨α, h_step_55383, γ, h_step_29846, ?_, ?_, ?_⟩
  · rw [← hψ, hγ, ← h_step_54817.2.2.2, h_step_31337]
  · rw [ideal_log_of_number_field_lem_2 v h_step_29846]
    have h_step_34140 : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
      have : Ideal.absNorm v.asIdeal ≠ 0 :=
        Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    apply Real.rpow_le_rpow_of_exponent_le h_step_34140
    have aux_sym_5417 : ((WithZero.log (v.valuation F γ) : ℤ) : ℝ) = -((α * o : ℕ) : ℝ) := by
      have : WithZero.log (v.valuation F γ) = -((α * o : ℕ) : ℤ) := by omega
      rw [this]; push_cast; ring
    rw [aux_sym_5417, neg_le_neg_iff]
    have hsq : Real.sqrt N ≤ 2 * ((α * o : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (N : ℝ) ≤ 4 * o * α ^ 2 := by exact_mod_cast h_step_41110
      have h_step_6791 : (1 : ℝ) ≤ o := by exact_mod_cast h_step_48843
      push_cast
      nlinarith
    linarith
  · have hh := h_step_47255 L lL h_step_17229 aux_sym_2961 C0 he0
    have hlh : aux_decl_372 lL = aux_decl_372 aux_sym_2133 := by rw [← h_step_40477]; exact aux_sym_8266.G.ring_hom_eq_lem_32 F L _ aux_sym_2133
    rw [← hγ, aux_sym_8266.G.ring_hom_eq_lem_32 F L (algebraMap F L), hlh] at hh
    refine le_trans hh ?_
    have hα1 : (1 : ℝ) ≤ α := by exact_mod_cast h_step_46541
    have h_step_4866 : (α : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN h_step_55383
    have : Real.log (2 * (aux_sym_61 lL C0 : ℝ)) ≤ Real.log (2 * N) := by
      rw [h_step_44350]; exact Real.log_le_log (by positivity) (by linarith)
    linarith

end

end aux_sym_8266.F.AuxNs2877

namespace aux_sym_8266.F.AuxNs2877

open aux_sym_8266 aux_sym_8266.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem ne_zero_of_weierstrass_lem_5 {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 0 := by
  have h_step_41701 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  exact div_ne_zero h_step_41701 (aux_ne_zero_lem_496 fr)

theorem ne_of_weierstrass_lem_2 {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 1 := by
  intro h
  have h1 := aux_ne_zero_lem_496 fr
  have h2 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem eq_of_number_field_lem_43 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.numberFieldDef_19 v x = 1) : v.valuation F x = 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  apply hs.injective
  rw [map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x = 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem lt_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.numberFieldDef_19 v x < 1) : v.valuation F x < 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  rw [← hs.lt_iff_lt, map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x < 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem ideal_log_ne_zero_of_weierstrass_lem (h_step_34942 : aux_sym_8266.F.weierstrassGaloisNumberFieldDef) (h_step_21520 : aux_sym_8266.C.auxDef_13623) (h_step_33740 : aux_sym_8266.C.weierstrassNumberFieldDef_10) (h_step_49020 : weierstrassNumberFieldCoeffDef)
    (aux_sym_6041 : aux_sym_8266.C.aux_sym_11020) (h_step_4210 : aux_sym_8266.C.subfieldCoeffDef_2) (h_step_24718 : aux_sym_8266.C.auxDef_7211) (h_step_47255 : V.numberFieldLogDef_16) (h_step_1918 : aux_sym_8266.F.ringHomDef_29)
    (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (T : aux_sym_3628 W) (hS : AuxNs1802 W N T) (fr : Frame W) (fr' : Frame W)
    (h_step_28823 : fr' ∈ ({fr, fr.auxDef_1484, fr.auxDef_4195} : Set (Frame W)))
    (v : HeightOneSpectrum (𝓞 (aux_sym_7328 W))) (h_step_16116 : Core.numberFieldDef_19 v (2 * (N : aux_sym_7328 W)) = 1)
    (aux_sym_6910 : Core.numberFieldDef_19 v fr'.aux_sym_5451 < 1) :
    ∃ α : ℕ, α ∣ N ∧ ∃ hγ : V.aux_sym_9676 fr'.lam (fr'.aux_sym_10149 N T α) ∈ aux_sym_7328 W,
      V.aux_sym_9676 fr'.lam (fr'.aux_sym_10149 N T α) ≠ 0 ∧
      Core.numberFieldDef_19 v (⟨V.aux_sym_9676 fr'.lam (fr'.aux_sym_10149 N T α), hγ⟩ : aux_sym_7328 W) ≤
          (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
        aux_decl_372 (V.aux_sym_9676 fr'.lam (fr'.aux_sym_10149 N T α)) ≤ 2 * aux_decl_372 fr'.lam + 20 * Real.log (2 * N) := by
  obtain ⟨hNF, _, hsub, hfr⟩ := h_step_34942 K W N T hS fr
  obtain ⟨hl, aux_sym_2321, h_step_296, hx, hy⟩ := hfr fr' h_step_28823
  let _ : NumberField (aux_sym_10258 fr T) := hNF
  let ι : aux_sym_7328 W →+* aux_sym_10258 fr T :=
    (algebraMap (aux_sym_7328 W) (AlgebraicClosure K)).codRestrict (aux_sym_10258 fr T) (fun x => hsub x x.2)
  let _ : Algebra (aux_sym_7328 W) (aux_sym_10258 fr T) := ι.toAlgebra
  let φ : aux_sym_10258 fr T →+* AlgebraicClosure K := algebraMap (aux_sym_10258 fr T) (AlgebraicClosure K)
  let ψ : aux_sym_7328 W →+* AlgebraicClosure K := algebraMap (aux_sym_7328 W) (AlgebraicClosure K)
  have hψ : ∀ x, φ (algebraMap (aux_sym_7328 W) (aux_sym_10258 fr T) x) = ψ x := fun x => by
    rw [RingHom.algebraMap_toAlgebra]; exact IntermediateField.algebraMap_apply (aux_sym_10258 fr T) (ι x)
  have hN : 0 < N := hS.1
  have aux_sym_1264 : ∀ P Q : aux_sym_3628 W, fr'.aux_sym_283 (P + Q) = fr'.aux_sym_283 P + fr'.aux_sym_283 Q := (h_step_33740 K W fr').2.1
  let h_step_8031 : aux_sym_3628 W →+ (aux_sym_7379 fr'.lam).toAffine.Point := AddMonoidHom.mk' fr'.aux_sym_283 aux_sym_1264
  have h_step_4382 : Function.Injective fr'.aux_sym_283 := (h_step_33740 K W fr').2.2.1
  have h_step_46626 : addOrderOf (fr'.aux_sym_283 T) = N := by
    have := addOrderOf_injective h_step_8031 h_step_4382 T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := h_step_21520 (aux_sym_10258 fr T) (AlgebraicClosure K) φ ⟨fr'.lam, hl⟩
  have h_step_25893 : m aux_sym_2321 = fr'.aux_sym_283 T := by
    have h_step_12423 : addOrderOf (m aux_sym_2321) = N := by rw [addOrderOf_injective m hm aux_sym_2321, h_step_296]
    revert hx hy h_step_12423
    rcases aux_sym_2321 with _ | ⟨x, y, hxy⟩
    · intro _ _ h_step_12423
      change addOrderOf (m 0) = N at h_step_12423
      change m 0 = fr'.aux_sym_283 T
      rw [map_zero] at h_step_12423 ⊢
      have hN1 : N = 1 := by rw [← h_step_12423, addOrderOf_zero]
      rw [hN1] at h_step_46626
      exact (AddMonoid.addOrderOf_eq_one_iff.mp h_step_46626).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy h_step_46626
      rcases fr'.aux_sym_283 T with _ | ⟨x', y', hxy'⟩
      · intro h_step_46626 _ _
        exfalso
        change addOrderOf (0 : (aux_sym_7379 fr'.lam).toAffine.Point) = N at h_step_46626
        rw [addOrderOf_zero] at h_step_46626
        rw [← h_step_46626] at h_step_296
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp h_step_296)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  have h_step_9951 : ∀ n, fr'.aux_sym_10149 N T n = AddSubgroup.zmultiples ((N / n) • m aux_sym_2321) := by
    intro n
    rw [h_step_25893]
    show AddSubgroup.zmultiples (fr'.aux_sym_283 ((N / n) • T)) = _
    rw [show fr'.aux_sym_283 ((N / n) • T) = h_step_8031 ((N / n) • T) from rfl, map_nsmul]
    rfl
  have h_step_30864 : ∀ n, n ∣ N → ∀ i, ∃ c : aux_sym_7328 W, ψ c =
      (aux_sym_10647 (φ ⟨fr'.lam, hl⟩) (AddSubgroup.zmultiples ((N / n) • m aux_sym_2321))).coeff i := by
    intro n hn i
    have := h_step_49020 K W N T hS fr' n hn i
    rw [h_step_9951 n] at this
    exact ⟨⟨_, this⟩, rfl⟩
  have h_step_40477 : algebraMap (aux_sym_7328 W) (aux_sym_10258 fr T) fr'.aux_sym_5451 = ⟨fr'.lam, hl⟩ := Subtype.ext rfl
  have h0 : fr'.aux_sym_5451 ≠ 0 := fun h => ne_zero_of_weierstrass_lem_5 fr' (congrArg Subtype.val h)
  have h1 : fr'.aux_sym_5451 ≠ 1 := fun h => ne_of_weierstrass_lem_2 fr' (congrArg Subtype.val h)
  obtain ⟨α, h_step_55383, γ, h_step_29846, h_step_30868, habs, hh⟩ := ideal_log_ne_zero_of_number_field_lem_2 aux_sym_6041 h_step_4210 h_step_24718 h_step_47255 h_step_1918 φ ψ hψ
    fr'.aux_sym_5451 h0 h1 ⟨fr'.lam, hl⟩ h_step_40477 N hN aux_sym_2321 h_step_296 m hm hms h_step_30864 v
    (eq_of_number_field_lem_43 v h_step_16116) (lt_of_number_field_lem_2 v aux_sym_6910)
  have aux_sym_2022 : V.aux_sym_9676 fr'.lam (fr'.aux_sym_10149 N T α) = ψ γ := by rw [h_step_9951 α, h_step_30868]; rfl
  have hmem : V.aux_sym_9676 fr'.lam (fr'.aux_sym_10149 N T α) ∈ aux_sym_7328 W := by rw [aux_sym_2022]; exact γ.2
  refine ⟨α, h_step_55383, hmem, ?_, ?_, ?_⟩
  · rw [aux_sym_2022]; exact (_root_.map_ne_zero ψ).mpr h_step_29846
  · have : (⟨V.aux_sym_9676 fr'.lam (fr'.aux_sym_10149 N T α), hmem⟩ : aux_sym_7328 W) = γ := Subtype.ext aux_sym_2022
    rw [this]; exact habs
  · rw [aux_sym_2022, aux_sym_8266.G.ring_hom_eq_lem_32 (aux_sym_7328 W) (AlgebraicClosure K) ψ, ← aux_eq_lem_4127]
    exact hh

end

end aux_sym_8266.F.AuxNs2877

namespace aux_sym_8266.F

open aux_sym_8266 NumberField IsDedekindDomain

theorem aux_lem_3646 (h_step_34942 : weierstrassGaloisNumberFieldDef) (h_step_1918 : ringHomDef_29) : auxDef_5500 := by
  intro K _ _ W _ N T hS fr fr' h_step_28823 v h2 hl
  obtain ⟨α, h_step_55383, hγ, h_step_29846, habs, hh⟩ := AuxNs2877.ideal_log_ne_zero_of_weierstrass_lem h_step_34942 aux_sym_8266.C.aux_lem_3361 aux_sym_8266.C.aux_lem_33484
    aux_sym_8266.F.aux_lem_29785 aux_sym_8266.C.aux_lem_25090 aux_sym_8266.C.aux_lem_3853 aux_sym_8266.C.aux_lem_22664 aux_sym_8266.V.aux_lem_25191 h_step_1918
    K W N T hS fr fr' h_step_28823 v h2 hl
  exact ⟨α, h_step_55383, h_step_29846, hγ, habs, hh⟩

theorem aux_lem_22050 : auxDef_3733 := by
  intro h_step_5589 _ _ _ _ _ _ _
  refine AuxNs2877.of_weierstrass_number_field_lem_12 (AuxNs2877.finrank_ideal_le_of_weierstrass_lem ?_)
  intro K _ _ W _ N T hS fr v h2 hl
  obtain ⟨α, h_step_55383, h_step_29846, hγ, habs, hh⟩ := h_step_5589 K W N T hS fr fr (Set.mem_insert _ _) v h2 hl
  exact ⟨α, h_step_55383, hγ, h_step_29846, habs, hh⟩

theorem aux_lem_30597 (h_step_34942 : weierstrassGaloisNumberFieldDef) (h_step_1918 : ringHomDef_29) : weierstrassNumberFieldLogDef :=
  AuxNs2877.of_weierstrass_number_field_lem_12 (AuxNs2877.finrank_ideal_le_of_weierstrass_lem (fun K _ _ W _ N T hS fr v h2 hl =>
    AuxNs2877.ideal_log_ne_zero_of_weierstrass_lem h_step_34942 aux_sym_8266.C.aux_lem_3361 aux_sym_8266.C.aux_lem_33484 aux_sym_8266.F.aux_lem_29785
      aux_sym_8266.C.aux_lem_25090 aux_sym_8266.C.aux_lem_3853 aux_sym_8266.C.aux_lem_22664 aux_sym_8266.V.aux_lem_25191 h_step_1918
      K W N T hS fr fr (Set.mem_insert _ _) v h2 hl))

end aux_sym_8266.F
