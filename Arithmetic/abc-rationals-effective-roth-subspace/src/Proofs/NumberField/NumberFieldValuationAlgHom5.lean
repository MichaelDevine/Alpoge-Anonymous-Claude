import Proofs.Galois.GaloisNumberFieldMvpoly12
import Proofs.Galois.GaloisNumberFieldValuationLe3
import Proofs.Galois.GaloisNumberFieldValuation7
import Proofs.Galois.GaloisNumberFieldValuation6

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs276
open NumberField IsDedekindDomain aux_sym_9190.AuxNs4048
  aux_sym_9190.AuxNs2209

namespace AuxNs6895

section Base
variable {L : Type} [Field L] [NumberField L]

def nnrealDef_19 (w : aux_sym_8528.numberFieldDef_206 L) (q : ℕ) : NNReal := ⟨(q : ℝ) ^ (1 /
    (aux_sym_8528.aux_sym_5622 w (q : L) : ℝ)), by positivity⟩

theorem aux_lem_3907 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q) : 1 <
    nnrealDef_19 w q := by
  rw [← NNReal.coe_lt_coe]
  exact Real.one_lt_rpow (by exact_mod_cast hw.1.one_lt)
    (div_pos one_pos (by exact_mod_cast AuxNs2209.AuxNs1358.aux_lem_281 hw))

theorem aux_eq_lem_13303 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q) {y : L} (hy :
    y ≠ 0) :
    w.adicAbv (aux_lem_3907 hw) y = (q : ℝ) ^ (-aux_sym_8528.aux_sym_4704 w q y) := by
  have aux_sym_6589 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show ((WithZeroMulInt.toNNReal (ne_zero_of_lt (aux_lem_3907 hw)) (w.valuation L y) :
      NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589, NNReal.coe_zpow]
  have h1 : (WithZero.unzero aux_sym_6589).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero aux_sym_6589]
    rfl
  rw [h1, show ((nnrealDef_19 w q : NNReal) : ℝ) = (q : ℝ) ^ (1 / (aux_sym_8528.aux_sym_5622 w (q : L) : ℝ))
      from rfl,
    ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1
  simp only [aux_sym_8528.aux_sym_4704, aux_sym_8528.aux_sym_5622]
  push_cast
  ring

end Base

section AuxNs1905
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

def algHomDef_18 (ψ : F →ₐ[ℚ] L) {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q) :
    AbsoluteValue F ℝ :=
  (w.adicAbv (aux_lem_3907 hw)).comp (f := ψ.toRingHom) ψ.toRingHom.injective

theorem eq_of_alg_hom_lem_201 (ψ : F →ₐ[ℚ] L) {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w
    q) {y : F} (hy : y ≠ 0) :
    algHomDef_18 ψ hw y = (q : ℝ) ^ (-aux_sym_8528.aux_sym_4704 w q (ψ y)) :=
  aux_eq_lem_13303 hw ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hy)

theorem of_alg_hom_lem_78 (ψ : F →ₐ[ℚ] L) {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw :
    aux_sym_8528.auxDef_100 w q) :
    IsNonarchimedean (algHomDef_18 ψ hw) :=
  fun x y => by
    have h := HeightOneSpectrum.isNonarchimedean_adicAbv w (aux_lem_3907 hw) (ψ x) (ψ y)
    rw [← map_add] at h
    exact h

theorem eq_of_alg_hom_lem_296 (ψ : F →ₐ[ℚ] L) {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w
    q) (z : ℚ) :
    algHomDef_18 ψ hw z = padicNorm q z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have e0 : (aux_sym_8528.aux_sym_5622 w (q : L) : ℝ) ≠ 0 :=
      by exact_mod_cast (AuxNs2209.AuxNs1358.aux_lem_281 hw).ne'
  rw [eq_of_alg_hom_lem_201 ψ hw (Rat.cast_ne_zero.2 hz), map_ratCast, aux_sym_8528.aux_sym_4704,
      AuxNs2209.GaloisNumberFieldNs130.aux_eq_lem_10528 hw hz,
    padicNorm.eq_zpow_of_nonzero hz]
  push_cast
  rw [mul_div_cancel_right₀ _ e0, ← Real.rpow_intCast]
  push_cast
  rfl

theorem eq_of_alg_hom_lem_181 (ψ : F →ₐ[ℚ] L) {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw :
    aux_sym_8528.auxDef_100 w q) {y : F} (hy : y ≠ 0) :
    -Real.logb q (algHomDef_18 ψ hw y) = aux_sym_8528.aux_sym_4704 w q (ψ y) := by
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  rw [eq_of_alg_hom_lem_201 ψ hw hy, Real.logb_rpow (by linarith) hq.ne', neg_neg]

end AuxNs1905

theorem aux_le_lem_3263 (a b : ℝ) (h : ¬ (0 < a ∧ 0 < b)) : max a 0 + max b 0 - max (-a) 0 ≤
    max a b := by
  have la := le_max_left a b
  have lb := le_max_right a b
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.2 ha)]
    rcases not_and_or.1 h with h' | h' <;> linarith

section AuxNs1162
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

theorem eq_of_alg_hom_lem_119 {ψ : F →ₐ[ℚ] L} {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100
    w q) {P : aux_sym_8528.numberFieldDef_206 F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F} (hy : y ≠ 0) :
    aux_sym_8528.aux_sym_4704 w q (ψ y) = (aux_sym_8528.aux_sym_5622 P y : ℝ) / (aux_sym_8528.aux_sym_5622 P
        (q : F) : ℝ) := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer F
  have h_step_13236 : P.valuation F π ≠ 0 := by
    rw [hπ]
    exact WithZero.exp_ne_zero
  have aux_sym_5293 : π ≠ 0 := (Valuation.ne_zero_iff _).1 h_step_13236
  have h_step_27534 : ψ π ≠ 0 := (map_ne_zero_iff ψ ψ.toRingHom.injective).2 aux_sym_5293
  have key : ∀ z : F, z ≠ 0 → aux_sym_8528.aux_sym_5622 w (ψ z) = aux_sym_8528.aux_sym_5622 P z *
      aux_sym_8528.aux_sym_5622 w (ψ π) := by
    intro z hz
    have h_step_27208 : P.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
    have hu : z / π ^ aux_sym_8528.aux_sym_5622 P z ≠ 0 := div_ne_zero hz (zpow_ne_zero _ aux_sym_5293)
    have aux_sym_5417 : WithZero.log (P.valuation F (z / π ^ aux_sym_8528.aux_sym_5622 P z)) = 0 := by
      rw [map_div₀, map_zpow₀, WithZero.log_div h_step_27208 (zpow_ne_zero _ h_step_13236), WithZero.log_zpow, hπ,
        WithZero.log_exp]
      simp [aux_sym_8528.aux_sym_5622]
    have h_step_32599 : P.valuation F (z / π ^ aux_sym_8528.aux_sym_5622 P z) = 1 := by
      rw [← WithZero.exp_log ((Valuation.ne_zero_iff (P.valuation F)).2 hu), aux_sym_5417,
          WithZero.exp_zero]
    have hwu := (AuxNs2209.AuxNs1358.iff_of_alg_hom_lem_4 hP hu).1 h_step_32599
    have hwz : w.valuation L (ψ z) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hz)
    have h_step_43558 : w.valuation L (ψ π) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_27534
    have h0 := congrArg WithZero.log hwu
    rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, WithZero.log_div hwz (zpow_ne_zero _ h_step_43558),
      WithZero.log_zpow, WithZero.log_one, smul_eq_mul] at h0
    rw [show aux_sym_8528.aux_sym_5622 w (ψ z) = -WithZero.log (w.valuation L (ψ z)) from rfl,
      show aux_sym_8528.aux_sym_5622 w (ψ π) = -WithZero.log (w.valuation L (ψ π)) from rfl]
    linear_combination -h0
  have h_step_19531 : P.valuation F π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have he : 0 < aux_sym_8528.aux_sym_5622 w (ψ π) := AuxNs2209.GaloisNumberFieldNs111.aux_lt_lem_1129 w h_step_27534 ((hP
      π).1 h_step_19531)
  have hq : aux_sym_8528.aux_sym_5622 w (q : L) = aux_sym_8528.aux_sym_5622 P (q : F) * aux_sym_8528.aux_sym_5622 w
      (ψ π) := by
    rw [← key _ (Nat.cast_ne_zero.2 hw.1.ne_zero), map_natCast]
  rw [aux_sym_8528.aux_sym_4704, key y hy, hq]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')

theorem lt_of_alg_hom_lem_20 {ψ : F →ₐ[ℚ] L} {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100
    w q) {P : aux_sym_8528.numberFieldDef_206 F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) : 0 < aux_sym_8528.aux_sym_5622 P (q :
        F) := by
  have h : w.valuation L (ψ (q : F)) < 1 := by
    rw [map_natCast]
    exact (AuxNs2209.AuxNs1358.aux_iff_lem_177 w q).2 hw.2
  exact AuxNs2209.GaloisNumberFieldNs111.aux_lt_lem_1129 P (Nat.cast_ne_zero.2 hw.1.ne_zero) ((hP _).2 h)

theorem aux_le_lem_10125 (ψ : F →ₐ[ℚ] L) {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100
    w q) {y : F} (hy0 : y ≠ 0)
    (hy1 : y ≠ 1) :
    aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 w q) (ψ y) ≤ max (aux_sym_8528.aux_sym_4704 w q
        (ψ y)) (aux_sym_8528.aux_sym_4704 w q (ψ (1 - y))) := by
  unfold aux_sym_8528.auxDef_2750
  rw [show (1 : L) - ψ y = ψ (1 - y) by simp]
  apply aux_le_lem_3263
  rintro ⟨ha, hb⟩
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have h1 : algHomDef_18 ψ hw y < 1 := by
    rw [eq_of_alg_hom_lem_201 ψ hw hy0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h2 : algHomDef_18 ψ hw (1 - y) < 1 := by
    rw [eq_of_alg_hom_lem_201 ψ hw (sub_ne_zero.2 hy1.symm)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h := of_alg_hom_lem_78 ψ hw y (1 - y)
  rw [add_sub_cancel, map_one] at h
  exact absurd h (not_le.2 (max_lt h1 h2))

end AuxNs1162

end AuxNs6895

open AuxNs6895 in
theorem aux_lem_6057 : AuxNs6895 := by
  intro hB F L _ _ _ _ ψ w q d x₀ u γ hd hw hx0 hx1 h_step_38998 hs 𝒮 hsym
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have aux_sym_2439 : (0 : ℝ) < q := by linarith
  have aux_sym_6653 : 0 < d := hd ▸ Module.finrank_pos
  have aux_sym_8683 := eq_of_alg_hom_lem_296 ψ hw
  set A := algHomDef_18 ψ hw with hA
  have h_step_50122 : ∀ f ∈ 𝒮, A (auxDef_7086 (aux_sym_8528.aux_sym_10132 d x₀) u f : F) ≤ 1 := fun f hf => by
    rw [aux_sym_8683]
    exact_mod_cast hsym f hf
  obtain ⟨h1, h2⟩ := hB F A d x₀ u γ hd hx0 hx1 h_step_38998 (Or.inl (of_alg_hom_lem_78 ψ hw)) h_step_50122
  have h_step_7377 : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  have la : -Real.logb q (A x₀) = aux_sym_8528.aux_sym_4704 w q (ψ x₀) := eq_of_alg_hom_lem_181 ψ hw hx0
  have lb : -Real.logb q (A (1 - x₀)) = aux_sym_8528.aux_sym_4704 w q (ψ (1 - x₀)) :=
      eq_of_alg_hom_lem_181 ψ hw h_step_7377
  have lc : -Real.logb q (A (AuxNs4048.AuxNs336 x₀ u)) = aux_sym_8528.aux_sym_4704 w q (ψ (AuxNs4048.AuxNs336 x₀
      u)) := eq_of_alg_hom_lem_181 ψ hw hs
  have pa : 0 < A x₀ := A.pos hx0
  have pb : 0 < A (1 - x₀) := A.pos h_step_7377
  have pc : 0 < A (AuxNs4048.AuxNs336 x₀ u) := A.pos hs
  have hcusp := aux_le_lem_10125 ψ hw hx0 hx1
  have aux_sym_2099 : Real.logb q (min (A x₀) (A (1 - x₀))) ≤
      -max (aux_sym_8528.aux_sym_4704 w q (ψ x₀)) (aux_sym_8528.aux_sym_4704 w q (ψ (1 - x₀))) := by
    have e1 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_left (A x₀) (A (1 - x₀)))
    have e2 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_right (A x₀) (A (1 - x₀)))
    rcases le_total (aux_sym_8528.aux_sym_4704 w q (ψ x₀)) (aux_sym_8528.aux_sym_4704 w q (ψ (1 -
        x₀))) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  refine ⟨?_, fun h_step_49406 => ?_, fun h_step_49406 ρ hρ hcong aux_sym_1515 P hP => ?_⟩
  · have hfac : A (d.factorial : F) = (q : ℝ) ^ (-(padicValNat q d.factorial : ℝ)) := by
      have e : ((d.factorial : ℚ) : F) = (d.factorial : F) := Rat.cast_natCast _
      rw [← e, aux_sym_8683, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast d.factorial_ne_zero),
          padicValRat.of_nat, Rat.cast_zpow, Rat.cast_natCast, ← Real.rpow_intCast]
      simp
    have hmax : max 1 (A (d.factorial : F))⁻¹ = (q : ℝ) ^ (padicValNat q d.factorial : ℝ) := by
      rw [hfac, ← Real.rpow_neg aux_sym_2439.le, neg_neg]
      exact max_eq_right (Real.one_le_rpow hq.le (Nat.cast_nonneg _))
    rw [hmax] at h1
    have hK : 0 < 4 * (d : ℝ) * 4 ^ d := by positivity
    have aux_sym_5417 := Real.logb_le_logb_of_le hq pc h1
    rw [Real.logb_mul (by positivity) (lt_min pa pb).ne', Real.logb_pow,
        Real.logb_mul hK.ne' (by positivity),
      Real.logb_rpow aux_sym_2439 hq.ne'] at aux_sym_5417
    nlinarith
  · obtain ⟨hle, -⟩ := h2 q hw.1 h_step_49406 aux_sym_8683
    have := Real.logb_le_logb_of_le hq pc hle
    linarith
  · have hA1 : A x₀ = 1 := by
      rw [hA, eq_of_alg_hom_lem_201 ψ hw hx0]
      simp [aux_sym_8528.aux_sym_4704, aux_sym_8528.aux_sym_5622, aux_sym_1515]
    have hlt := (h2 q hw.1 h_step_49406 aux_sym_8683).2 ρ hρ hcong hA1
    have hpos : 0 < aux_sym_8528.aux_sym_4704 w q (ψ (AuxNs4048.AuxNs336 x₀ u)) := by
      rw [hA, eq_of_alg_hom_lem_201 ψ hw hs] at hlt
      by_contra hc
      push Not at hc
      exact absurd hlt (not_lt.2 (Real.one_le_rpow hq.le (by linarith)))
    have h_step_8840 : (0 : ℝ) < aux_sym_8528.aux_sym_5622 P (q : F) := by exact_mod_cast lt_of_alg_hom_lem_20 hw hP
    rw [eq_of_alg_hom_lem_119 hw hP hs] at hpos ⊢
    have hPs : 0 < aux_sym_8528.aux_sym_5622 P (AuxNs4048.AuxNs336 x₀ u) :=
        by exact_mod_cast (div_pos_iff_of_pos_right h_step_8840).1 hpos
    have h_step_9762 : (1 : ℝ) ≤ aux_sym_8528.aux_sym_5622 P (AuxNs4048.AuxNs336 x₀ u) :=
        by exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
    exact div_le_div_of_nonneg_right h_step_9762 h_step_8840.le

end aux_sym_4781.aux_sym_9190.AuxNs276
