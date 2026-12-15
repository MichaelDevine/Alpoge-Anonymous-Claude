module

public import Proofs.CoreArithmetic.CurvesSumMem1400

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace CoreArithmeticNs3020

open Polynomial ArtinGaloisDualNs CoreArithmeticNs2262 MatrixLinearDerivNs CoreArithmeticNs2480 CoreArithmeticNs696

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (Y : ArtinGaloisDefsNs P) (p : 𝓑.WittSubspaceNs16 ⊕ ι)

abbrev artinGaloisDef_1084 : Subalgebra P.L Y.E := localRing Y (idealDef_268 Y p) (matrix_linear_iff_lem_162 Y p).isPrime

theorem core_arithmetic_ne_zero_lem_160 {s : MvpolyPolyStruct298 Y} (hs : s ∉ idealDef_268 Y p) :
    PowerSeries.constantCoeff (deriv_sum_eq_of_mvpoly_poly_lem_4 Y p s) ≠ 0 := by
  rw [core_arithmetic_eq_lem_24408]
  exact fun h => hs ((inj_iff_lem_22 Y).2 h)

def mvpolyPolyDerivDef (f : artinGaloisDef_1084 Y p) : MvpolyPolyStruct298 Y := Classical.choose f.2

theorem core_arithmetic_mem_lem_1038 (f : artinGaloisDef_1084 Y p) : mvpolyPolyDerivDef Y p f ∉ idealDef_268 Y p := (Classical.choose_spec f.2).1

theorem core_arithmetic_mem_lem_910 (f : artinGaloisDef_1084 Y p) : (mvpolyPolyDerivDef Y p f : Y.E) * f ∈ MvpolyPolyStruct298 Y := (Classical.choose_spec f.2).2

def core_arithmetic_eq_lem_24118 (f : artinGaloisDef_1084 Y p) : PowerSeries P.L :=
  deriv_sum_eq_of_mvpoly_poly_lem_4 Y p ⟨_, core_arithmetic_mem_lem_910 Y p f⟩ * (deriv_sum_eq_of_mvpoly_poly_lem_4 Y p (mvpolyPolyDerivDef Y p f))⁻¹

theorem core_arithmetic_eq_lem_7102 (f : artinGaloisDef_1084 Y p) {s : MvpolyPolyStruct298 Y}
    (polynomial_rings_eq_of_mvpoly_poly_lem_1140 : (s : Y.E) * f ∈ MvpolyPolyStruct298 Y) : core_arithmetic_eq_lem_24118 Y p f * deriv_sum_eq_of_mvpoly_poly_lem_4 Y p s = deriv_sum_eq_of_mvpoly_poly_lem_4 Y p ⟨_, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := by
  set d := mvpolyPolyDerivDef Y p f
  have hd := core_arithmetic_ne_zero_lem_160 Y p (core_arithmetic_mem_lem_1038 Y p f)
  have e : (⟨_, core_arithmetic_mem_lem_910 Y p f⟩ : MvpolyPolyStruct298 Y) * s = ⟨_, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ * d := Subtype.ext (by push_cast; ring)
  have e' := congrArg (deriv_sum_eq_of_mvpoly_poly_lem_4 Y p) e
  rw [map_mul, map_mul] at e'
  calc core_arithmetic_eq_lem_24118 Y p f * deriv_sum_eq_of_mvpoly_poly_lem_4 Y p s
      = deriv_sum_eq_of_mvpoly_poly_lem_4 Y p ⟨_, core_arithmetic_mem_lem_910 Y p f⟩ * deriv_sum_eq_of_mvpoly_poly_lem_4 Y p s * (deriv_sum_eq_of_mvpoly_poly_lem_4 Y p d)⁻¹ := by rw [core_arithmetic_eq_lem_24118]; ring
    _ = deriv_sum_eq_of_mvpoly_poly_lem_4 Y p ⟨_, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ * (deriv_sum_eq_of_mvpoly_poly_lem_4 Y p d * (deriv_sum_eq_of_mvpoly_poly_lem_4 Y p d)⁻¹) := by rw [e']; ring
    _ = deriv_sum_eq_of_mvpoly_poly_lem_4 Y p ⟨_, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := by rw [PowerSeries.mul_inv_cancel _ hd, mul_one]

theorem core_arithmetic_eq_lem_15752 (f : artinGaloisDef_1084 Y p) {s : MvpolyPolyStruct298 Y} (hs : s ∉ idealDef_268 Y p)
    (polynomial_rings_eq_of_mvpoly_poly_lem_1140 : (s : Y.E) * f ∈ MvpolyPolyStruct298 Y) (z : PowerSeries P.L) (hz : z * deriv_sum_eq_of_mvpoly_poly_lem_4 Y p s = deriv_sum_eq_of_mvpoly_poly_lem_4 Y p ⟨_, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩) :
    core_arithmetic_eq_lem_24118 Y p f = z := by
  have hs' := core_arithmetic_ne_zero_lem_160 Y p hs
  calc core_arithmetic_eq_lem_24118 Y p f = core_arithmetic_eq_lem_24118 Y p f * deriv_sum_eq_of_mvpoly_poly_lem_4 Y p s * (deriv_sum_eq_of_mvpoly_poly_lem_4 Y p s)⁻¹ := by
        rw [mul_assoc, PowerSeries.mul_inv_cancel _ hs', mul_one]
    _ = z := by rw [core_arithmetic_eq_lem_7102 Y p f polynomial_rings_eq_of_mvpoly_poly_lem_1140, ← hz, mul_assoc, PowerSeries.mul_inv_cancel _ hs', mul_one]

theorem core_arithmetic_eq_lem_184 : (1 : MvpolyPolyStruct298 Y) ∉ idealDef_268 Y p := by
  rw [inj_iff_lem_22, map_one]; exact one_ne_zero

theorem core_arithmetic_mem_lem_532 (c : P.L) : core_arithmetic_eq_lem_24118 Y p (algebraMap P.L (artinGaloisDef_1084 Y p) c) = algebraMap P.L _ c := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_1140 : ((1 : MvpolyPolyStruct298 Y) : Y.E) * (algebraMap P.L (artinGaloisDef_1084 Y p) c : Y.E) ∈ MvpolyPolyStruct298 Y := by
    rw [OneMemClass.coe_one, one_mul]; exact (MvpolyPolyStruct298 Y).algebraMap_mem c
  refine core_arithmetic_eq_lem_15752 Y p _ (core_arithmetic_eq_lem_184 Y p) polynomial_rings_eq_of_mvpoly_poly_lem_1140 _ ?_
  rw [map_one, mul_one, ← AlgHom.commutes (deriv_sum_eq_of_mvpoly_poly_lem_4 Y p) c]
  congr 1
  refine Subtype.ext ?_
  change _ = ((1 : MvpolyPolyStruct298 Y) : Y.E) * ((algebraMap P.L (artinGaloisDef_1084 Y p) c : artinGaloisDef_1084 Y p) : Y.E)
  rw [OneMemClass.coe_one, one_mul]
  rfl

theorem prime_eq_lem_72 (f g : artinGaloisDef_1084 Y p) : mvpolyPolyDerivDef Y p f * mvpolyPolyDerivDef Y p g ∉ idealDef_268 Y p :=
  (matrix_linear_iff_lem_162 Y p).isPrime.mul_notMem (core_arithmetic_mem_lem_1038 Y p f) (core_arithmetic_mem_lem_1038 Y p g)

def coreArithmeticDef_2192 : artinGaloisDef_1084 Y p →ₐ[P.L] PowerSeries P.L where
  toFun := core_arithmetic_eq_lem_24118 Y p
  map_one' := by simpa using core_arithmetic_mem_lem_532 Y p 1
  map_mul' f g := by
    have hm : ((mvpolyPolyDerivDef Y p f * mvpolyPolyDerivDef Y p g : MvpolyPolyStruct298 Y) : Y.E) * ((f * g : artinGaloisDef_1084 Y p) : Y.E) =
        ((mvpolyPolyDerivDef Y p f : Y.E) * f) * ((mvpolyPolyDerivDef Y p g : Y.E) * g) := by push_cast; ring
    refine core_arithmetic_eq_lem_15752 Y p (f * g) (prime_eq_lem_72 Y p f g) (hm ▸ mul_mem (core_arithmetic_mem_lem_910 Y p f)
      (core_arithmetic_mem_lem_910 Y p g)) _ ?_
    rw [map_mul, show core_arithmetic_eq_lem_24118 Y p f * core_arithmetic_eq_lem_24118 Y p g * (deriv_sum_eq_of_mvpoly_poly_lem_4 Y p (mvpolyPolyDerivDef Y p f) * deriv_sum_eq_of_mvpoly_poly_lem_4 Y p (mvpolyPolyDerivDef Y p g)) =
      (core_arithmetic_eq_lem_24118 Y p f * deriv_sum_eq_of_mvpoly_poly_lem_4 Y p (mvpolyPolyDerivDef Y p f)) * (core_arithmetic_eq_lem_24118 Y p g * deriv_sum_eq_of_mvpoly_poly_lem_4 Y p (mvpolyPolyDerivDef Y p g)) by ring,
      core_arithmetic_eq_lem_7102 Y p f (core_arithmetic_mem_lem_910 Y p f),
      core_arithmetic_eq_lem_7102 Y p g (core_arithmetic_mem_lem_910 Y p g), ← map_mul]
    congr 1
    exact Subtype.ext (by simp only [MulMemClass.coe_mul]; exact hm.symm)
  map_zero' := by simpa using core_arithmetic_mem_lem_532 Y p 0
  map_add' f g := by
    have hm : ((mvpolyPolyDerivDef Y p f * mvpolyPolyDerivDef Y p g : MvpolyPolyStruct298 Y) : Y.E) * ((f + g : artinGaloisDef_1084 Y p) : Y.E) =
        (mvpolyPolyDerivDef Y p g : Y.E) * ((mvpolyPolyDerivDef Y p f : Y.E) * f) + (mvpolyPolyDerivDef Y p f : Y.E) * ((mvpolyPolyDerivDef Y p g : Y.E) * g) := by
      push_cast; ring
    have hmem : (mvpolyPolyDerivDef Y p g : Y.E) * ((mvpolyPolyDerivDef Y p f : Y.E) * f) + (mvpolyPolyDerivDef Y p f : Y.E) * ((mvpolyPolyDerivDef Y p g : Y.E) * g)
        ∈ MvpolyPolyStruct298 Y :=
      add_mem (mul_mem (mvpolyPolyDerivDef Y p g).2 (core_arithmetic_mem_lem_910 Y p f)) (mul_mem (mvpolyPolyDerivDef Y p f).2 (core_arithmetic_mem_lem_910 Y p g))
    refine core_arithmetic_eq_lem_15752 Y p (f + g) (prime_eq_lem_72 Y p f g) (hm ▸ hmem) _ ?_
    rw [map_mul, add_mul, show core_arithmetic_eq_lem_24118 Y p f * (deriv_sum_eq_of_mvpoly_poly_lem_4 Y p (mvpolyPolyDerivDef Y p f) * deriv_sum_eq_of_mvpoly_poly_lem_4 Y p (mvpolyPolyDerivDef Y p g)) =
      (core_arithmetic_eq_lem_24118 Y p f * deriv_sum_eq_of_mvpoly_poly_lem_4 Y p (mvpolyPolyDerivDef Y p f)) * deriv_sum_eq_of_mvpoly_poly_lem_4 Y p (mvpolyPolyDerivDef Y p g) by ring,
      show core_arithmetic_eq_lem_24118 Y p g * (deriv_sum_eq_of_mvpoly_poly_lem_4 Y p (mvpolyPolyDerivDef Y p f) * deriv_sum_eq_of_mvpoly_poly_lem_4 Y p (mvpolyPolyDerivDef Y p g)) =
      (core_arithmetic_eq_lem_24118 Y p g * deriv_sum_eq_of_mvpoly_poly_lem_4 Y p (mvpolyPolyDerivDef Y p g)) * deriv_sum_eq_of_mvpoly_poly_lem_4 Y p (mvpolyPolyDerivDef Y p f) by ring,
      core_arithmetic_eq_lem_7102 Y p f (core_arithmetic_mem_lem_910 Y p f),
      core_arithmetic_eq_lem_7102 Y p g (core_arithmetic_mem_lem_910 Y p g), ← map_mul, ← map_mul, ← map_add]
    congr 1
    exact Subtype.ext (by simp only [MulMemClass.coe_mul, AddMemClass.coe_add]; ring)
  commutes' c := core_arithmetic_mem_lem_532 Y p c

theorem core_arithmetic_eq_lem_7890 {f : Y.E} (hf : f ∈ MvpolyPolyStruct298 Y) :
    core_arithmetic_eq_lem_24118 Y p ⟨f, ideal_prime_mem_lem_18 Y _ hf⟩ = deriv_sum_eq_of_mvpoly_poly_lem_4 Y p ⟨f, hf⟩ := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_1140 : ((1 : MvpolyPolyStruct298 Y) : Y.E) * f ∈ MvpolyPolyStruct298 Y := by rw [OneMemClass.coe_one, one_mul]; exact hf
  refine core_arithmetic_eq_lem_15752 Y p _ (core_arithmetic_eq_lem_184 Y p) polynomial_rings_eq_of_mvpoly_poly_lem_1140 _ ?_
  rw [map_one, mul_one]
  congr 1
  exact Subtype.ext (by change f = ((1 : MvpolyPolyStruct298 Y) : Y.E) * f; rw [OneMemClass.coe_one, one_mul])

theorem core_arithmetic_eq_lem_23384 : core_arithmetic_eq_lem_24118 Y p ⟨_, ideal_prime_mem_lem_18 Y _ (combinatorics_graph_mem_of_prime_lem_14 Y p)⟩ = PowerSeries.X := by
  rw [core_arithmetic_eq_lem_7890 Y p (combinatorics_graph_mem_of_prime_lem_14 Y p)]
  have e : (⟨Y.polynomial_rings_exists_lem_18 p, combinatorics_graph_mem_of_prime_lem_14 Y p⟩ : MvpolyPolyStruct298 Y) = ⟨_, artin_galois_mem_of_mvpoly_poly_lem_90 Y (X - C (P.x p 𝓑.t))⟩ :=
    Subtype.ext (matrix_linear_ne_zero_lem_534 Y p)
  rw [e, CoreArithmeticNs2262.deriv_sum_eq_of_mvpoly_poly_lem_4, core_arithmetic_eq_lem_22678, CoreArithmeticNs1392.core_arithmetic_eq_lem_4870 𝓑.D (P.x p) 𝓑.prop_fld_716]
  simp

theorem coeff_eq_lem_972 (l : Fin (𝓑.m + 1)) (n : ℕ) :
    PowerSeries.coeff n (core_arithmetic_eq_lem_24118 Y p ⟨_, ideal_prime_mem_lem_18 Y _ (artin_galois_mem_lem_270 Y l)⟩) =
      ((n.factorial : ℚ)⁻¹) • P.x p (𝓑.D^[n] (𝓑.ω l)) := by
  rw [core_arithmetic_eq_lem_7890 Y p (artin_galois_mem_lem_270 Y l), CoreArithmeticNs2262.deriv_sum_eq_of_mvpoly_poly_lem_4, core_arithmetic_eq_lem_4468, CoreArithmeticNs1392.core_arithmetic_eq_lem_13328, CoreArithmeticNs1392.coeff_eq_lem_720]

theorem core_arithmetic_eq_zero_lem_812 : (⟨_, matrix_linear_mem_lem_1324 Y p⟩ : MvpolyPolyStruct298 Y) ∉ idealDef_268 Y p := by
  rw [inj_iff_lem_22, matrix_linear_exists_lem_1178]; exact one_ne_zero

theorem core_arithmetic_mem_lem_1128 (f : artinGaloisDef_1084 Y p) (h : PowerSeries.constantCoeff (core_arithmetic_eq_lem_24118 Y p f) = 0) :
    (f : Y.E) / Y.polynomial_rings_exists_lem_18 p ∈ artinGaloisDef_1084 Y p := by
  have hn : value_2 Y p ⟨_, core_arithmetic_mem_lem_910 Y p f⟩ = 0 := by
    have := congrArg PowerSeries.constantCoeff (core_arithmetic_eq_lem_7102 Y p f (core_arithmetic_mem_lem_910 Y p f))
    rw [map_mul, h, zero_mul, core_arithmetic_eq_lem_24408] at this
    exact this.symm
  obtain ⟨c, hc, hce⟩ := matrix_linear_exists_lem_582 Y p ⟨_, core_arithmetic_mem_lem_910 Y p f⟩
  rw [hn, map_zero, zero_mul, sub_zero] at hce
  have h_eq_hyp_4798 : (mvpolyPolyDerivDef Y p f : Y.E) * f * coreArithmeticDef_996 Y p = Y.polynomial_rings_exists_lem_18 p * c := hce
  have hs : mvpolyPolyDerivDef Y p f * ⟨coreArithmeticDef_996 Y p, matrix_linear_mem_lem_1324 Y p⟩ ∉ idealDef_268 Y p :=
    (matrix_linear_iff_lem_162 Y p).isPrime.mul_notMem (core_arithmetic_mem_lem_1038 Y p f) (core_arithmetic_eq_zero_lem_812 Y p)
  have hm : (mvpolyPolyDerivDef Y p f : Y.E) * coreArithmeticDef_996 Y p * (f / Y.polynomial_rings_exists_lem_18 p) ∈ MvpolyPolyStruct298 Y := by
    rw [show (mvpolyPolyDerivDef Y p f : Y.E) * coreArithmeticDef_996 Y p * (f / Y.polynomial_rings_exists_lem_18 p) =
      (mvpolyPolyDerivDef Y p f : Y.E) * f * coreArithmeticDef_996 Y p / Y.polynomial_rings_exists_lem_18 p by ring, h_eq_hyp_4798, mul_div_cancel_left₀ _ (matrix_linear_ne_zero_lem_230 Y p)]
    exact hc
  exact ⟨_, hs, hm⟩

theorem core_arithmetic_mem_lem_98 : Y.kernel p - (Y.polynomial_rings_exists_lem_18 p)⁻¹ ∈ artinGaloisDef_1084 Y p := by
  obtain ⟨c, hc, hce⟩ := matrix_linear_exists_lem_582 Y p ⟨_, matrix_linear_mem_lem_1324 Y p⟩
  rw [matrix_linear_exists_lem_1178, map_one, one_mul] at hce
  refine ⟨⟨_, matrix_linear_mem_lem_1324 Y p⟩, core_arithmetic_eq_zero_lem_812 Y p, ?_⟩
  change coreArithmeticDef_996 Y p * (Y.kernel p - (Y.polynomial_rings_exists_lem_18 p)⁻¹) ∈ MvpolyPolyStruct298 Y
  rw [polynomial_rings_eq_lem_6998, show coreArithmeticDef_996 Y p * (coreArithmeticDef_996 Y p / Y.polynomial_rings_exists_lem_18 p - (Y.polynomial_rings_exists_lem_18 p)⁻¹) =
    (coreArithmeticDef_996 Y p * coreArithmeticDef_996 Y p - coreArithmeticDef_996 Y p) / Y.polynomial_rings_exists_lem_18 p by ring, hce, mul_div_cancel_left₀ _ (matrix_linear_ne_zero_lem_230 Y p)]
  exact hc

theorem prime_mem_of_ideal_lem_8 {𝔪 : Ideal (MvpolyPolyStruct298 Y)} (h_step_hyp_60104 : 𝔪.IsMaximal) (coeff_ne_zero_of_val_lem : 𝔪 ≠ idealDef_268 Y p) :
    Y.kernel p ∈ localRing Y 𝔪 h_step_hyp_60104.isPrime := by
  obtain ⟨b, hb, artin_galois_exists_lem_376⟩ := SetLike.not_le_iff_exists.1 fun hle =>
    coeff_ne_zero_of_val_lem ((matrix_linear_iff_lem_162 Y p).eq_of_le h_step_hyp_60104.ne_top hle).symm
  obtain ⟨c, hc, hce⟩ := matrix_linear_exists_lem_582 Y p b
  rw [(inj_iff_lem_22 Y).1 hb, map_zero, zero_mul, sub_zero] at hce
  refine ⟨b, artin_galois_exists_lem_376, ?_⟩
  rw [polynomial_rings_eq_lem_6998, mul_div_assoc', hce, mul_div_cancel_left₀ _ (matrix_linear_ne_zero_lem_230 Y p)]
  exact hc

theorem core_arithmetic_mem_lem_480 {p' : 𝓑.WittSubspaceNs16 ⊕ ι} (h : p ≠ p') : (Y.polynomial_rings_exists_lem_18 p')⁻¹ ∈ artinGaloisDef_1084 Y p := by
  refine ⟨⟨_, combinatorics_graph_mem_of_prime_lem_14 Y p'⟩, ?_, ?_⟩
  · rw [inj_iff_lem_22, matrix_linear_eq_lem_9774]
    exact sub_ne_zero.2 (lin_indep_ne_lem h)
  · change Y.polynomial_rings_exists_lem_18 p' * (Y.polynomial_rings_exists_lem_18 p')⁻¹ ∈ MvpolyPolyStruct298 Y
    rw [mul_inv_cancel₀ (matrix_linear_ne_zero_lem_230 Y p')]
    exact one_mem _

theorem core_arithmetic_mem_lem_1028 {f : Y.E} (hf : f ∈ MvpolyPolyStruct298 Y) : f ∈ artinGaloisDef_1084 Y p :=
  ideal_prime_mem_lem_18 Y _ hf

def card_le_lem_860 : WittSubspaceNs360 Y where
  Λ := Option {𝔪 : Ideal (MvpolyPolyStruct298 Y) // 𝔪.IsMaximal}
  O v := v.elim (coreArithmeticDef_860 Y) fun 𝔪 => localRing Y 𝔪.1 𝔪.2.isPrime
  pt := ⟨fun p => some ⟨idealDef_268 Y p, matrix_linear_iff_lem_162 Y p⟩, fun p q h =>
    inj_mem_lem_16 Y (congrArg Subtype.val (Option.some_injective _ h))⟩
  inf := none
  matrix_linear_ne_zero_lem_574 _ := Option.some_ne_none _
  const f hf := by
    have hB := matrix_linear_mem_of_ideal_prime_lem_6 Y fun 𝔪 h_step_hyp_60104 => hf (some ⟨𝔪, h_step_hyp_60104⟩)
    exact core_arithmetic_exists_lem_134 Y 0 hB (by simpa using hf none)
  schemes_curves_eq_lem_248 j v f hf := by
    cases v with
    | none => exact core_arithmetic_mem_lem_618 Y j hf
    | some 𝔪 => exact matrix_linear_mem_of_ideal_prime_lem_4 Y j 𝔪.2.isPrime hf
  prop_fld_1478 p v core_arithmetic_eq_lem_15176 hinf := by
    cases v with
    | none => exact absurd rfl hinf
    | some 𝔪 => exact prime_mem_of_ideal_lem_8 Y p 𝔪.2 fun h => core_arithmetic_eq_lem_15176 (by congr 1; exact Subtype.ext h)
  prop_fld_2198 p := core_arithmetic_mem_lem_98 Y p
  prop_fld_1440 r := core_arithmetic_iff_lem_202 Y r
  inf_split r h hh hsum :=
    core_arithmetic_exists_lem_134 Y r (matrix_linear_mem_of_ideal_prime_lem_6 Y fun 𝔪 h_step_hyp_60104 => hh (some ⟨𝔪, h_step_hyp_60104⟩) (Option.some_ne_none _)) hsum
  sumDef_340 p := coreArithmeticDef_2192 Y p
  prop_fld_988 p := matrix_linear_ne_zero_lem_230 Y p
  combinatorics_graph_mem_of_prime_lem_14 p := core_arithmetic_mem_lem_1028 Y p (combinatorics_graph_mem_of_prime_lem_14 Y p)
  inv_mem _ _ h := core_arithmetic_mem_lem_480 Y _ h
  coeff_mem_lem_122 p l := core_arithmetic_mem_lem_1028 Y p (artin_galois_mem_lem_270 Y l)
  prop_fld_228 p := core_arithmetic_eq_lem_23384 Y p
  coeff_eq_fld p l n := coeff_eq_lem_972 Y p l n
  div_mem p f hf := core_arithmetic_mem_lem_1128 Y p f hf

end CoreArithmeticNs3020

theorem core_arithmetic_eq_lem_17464 : CoreArithmeticNs3020 := fun _ _ _ _ _ _ _ _ _ _ Y => ⟨CoreArithmeticNs3020.card_le_lem_860 Y⟩

end Corollaries.Curves
