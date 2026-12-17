module
public import Proofs.Measure.MeasureIntegrableIntegralEq45
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Ideal.IdealRingHom2
public import Proofs.Measure.MeasureIntegralPolyEq5
public import Proofs.Measure.MeasureIntegrableIntegral78
public import Proofs.Measure.MeasureIntegralPolyNeZero2
public import Proofs.Measure.MeasureIntegrableIntegralEq64
public import Proofs.Measure.MeasurableMeasureIntegrable89

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

theorem aux_lem_9182 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {z : M.F} {n : ℕ}
    (hlo : z.step (-(n : ℝ)) = ⊤) (hhi : z.step (n : ℝ) = ⊥) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    AuxNs2652 (auxDef_5823 z θ) n := by
  obtain ⟨h0, h1⟩ := hθ
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [aux_eq_lem_2038, aux_eq_lem_2038, Int.ceil_intCast]
  · rw [aux_eq_lem_2038]
    have hc : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) = -(n : ℝ) := by
      rw [show (-(n : ℝ)) = (((-(n : ℤ)) : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) - θ ≤ -(n : ℝ) := by rw [hc]; linarith
    have := z.anti hle
    rw [hlo] at this
    exact top_unique this
  · rw [aux_eq_lem_2038]
    have hc : ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) = (n : ℝ) + 1 := by
      rw [show ((n : ℝ) + 1) = (((n + 1 : ℤ)) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : (n : ℝ) ≤ ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) - θ := by rw [hc]; linarith
    have := z.anti hle
    rw [hhi] at this
    exact bot_unique this

theorem measure_of_matrix_det_lem {K : Type} [Field K] {M : aux_sym_3844.{0} K} (𝔟 : AuxNs4727 M)
    {G : Matrix (Fin 2) (Fin 2) K} (hG : G.det ≠ 0) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.aux_sym_281 G (auxDef_5823 z θ)) MeasureTheory.volume 0 1 := by
  obtain ⟨v, a, aux_sym_6589⟩ : ∃ v : OnePoint K, ∃ a : K, G 0 = a • aux_sym_439 v 0 := by
    by_cases h0 : G 0 0 = 0
    · refine ⟨OnePoint.infty, G 0 1, ?_⟩
      ext j
      fin_cases j <;> simp [aux_sym_439, h0]
    · refine ⟨((-(G 0 1 / G 0 0) : K) : OnePoint K), G 0 0, ?_⟩
      ext j
      fin_cases j <;> simp [aux_sym_439]
      field_simp
  have h_step_37899 : (aux_sym_439 v).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  have e : (fun θ => 𝔟.aux_sym_281 G (auxDef_5823 z θ)) = fun θ => 𝔟.aux_sym_281 (aux_sym_439 v) (AuxNs3080.auxDef_5823 θ z) := by
    funext θ
    exact AuxNs4727.aux_lem_22116 h_step_37899 𝔟 hG aux_sym_6589 _
  rw [e]
  exact AuxNs3080.measure_lem_23 𝔟 v z

theorem det_ne_zero_of_matrix_lem_11 {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem aux_eq_lem_14035 (z : M.F) (θ : ℝ) : Z.auxDef_6224 (auxDef_5823 z θ) = auxDef_5823 (Z.auxDef_6224 z) θ := by
  apply aux_sym_6440.ext
  funext a
  rw [aux_sym_4084, aux_eq_lem_2038, aux_eq_lem_2038, aux_sym_4084]

theorem le_of_matrix_det_lem_22 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (aux_sym_7243 P)} (hgx : g.map ι = aux_sym_439 x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * n ≤ q) :
    𝔟.aux_sym_281 (toF g) z ≤ (Z.auxDef_10034 𝔟).aux_sym_281 (aux_sym_439 x) (Z.auxDef_6224 z) + Z.aux_sym_61 𝔟 x q := by
  have h_step_23571 := det_ne_zero_of_matrix_lem_11 (𝔽 := 𝔽) hg
  have hdx : (aux_sym_439 x).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  have hi1 := measure_of_matrix_det_lem 𝔟 h_step_23571 z
  have aux_sym_3241 := measure_of_matrix_det_lem (Z.auxDef_10034 𝔟) hdx (Z.auxDef_6224 z)
  have aux_sym_2202 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 𝔟.aux_sym_281 (toF g) (auxDef_5823 z θ) ≤
      (Z.auxDef_10034 𝔟).aux_sym_281 (aux_sym_439 x) (auxDef_5823 (Z.auxDef_6224 z) θ) + Z.aux_sym_61 𝔟 x q := by
    intro θ hθ
    have hz := aux_lem_9182 hlo hhi hθ
    have hz' := Z.aux_lem_19919 hz
    rw [Z.aux_eq_lem_14035] at hz'
    have hs := Z.le_of_matrix_det_lem_36 h hg hgx hz hq
    rw [Z.aux_eq_lem_14035] at hs
    rw [AuxNs4727.aux_eq_lem_10030 h_step_23571 𝔟 hz, AuxNs4727.aux_eq_lem_10030 hdx (Z.auxDef_10034 𝔟) hz']
    exact hs
  have hmono := intervalIntegral.integral_mono_on zero_le_one hi1 (aux_sym_3241.add intervalIntegrable_const) aux_sym_2202
  rw [intervalIntegral.integral_add aux_sym_3241 intervalIntegrable_const, intervalIntegral.integral_const] at hmono
  rw [AuxNs4727.integral_eq_lem_69 h_step_23571 𝔟 z, AuxNs4727.integral_eq_lem_69 hdx (Z.auxDef_10034 𝔟) (Z.auxDef_6224 z)]
  simpa using hmono

theorem le_of_matrix_det_lem_13 (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (aux_sym_7243 P)} (hgx : g.map ι = aux_sym_439 x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.aux_sym_281 (toF g) z ≤ (Z.auxDef_5548 c).aux_sym_281 (aux_sym_439 x) (Z.auxDef_6224 z) + Z.aux_sym_83 c x q := by
  have h_step_23571 := det_ne_zero_of_matrix_lem_11 (𝔽 := 𝔽) hg
  have hdx : (aux_sym_439 x).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  have hq' : 2 * n ≤ q := by omega
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).aux_sym_281 (toF g) z - if a < 0 then z.aux_sym_181 else 0 :=
    AuxNs784.integrable_lem_91 c (fun 𝔟 => 𝔟.aux_sym_281 (toF g) z)
      (by rw [AuxNs4727.aux_eq_lem_1293 h_step_23571, AuxNs6445.aux_eq_zero_lem_1174])
      (by rw [AuxNs4727.aux_eq_lem_1293 h_step_23571, aux_sym_6440.aux_eq_lem_4633])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.auxDef_5548 c).step a).aux_sym_281 (aux_sym_439 x) (Z.auxDef_6224 z) - if a < 0 then (Z.auxDef_6224 z).aux_sym_181 else 0 :=
    AuxNs784.integrable_lem_91 (Z.auxDef_5548 c) (fun 𝔟 => 𝔟.aux_sym_281 (aux_sym_439 x) (Z.auxDef_6224 z))
      (by rw [AuxNs4727.aux_eq_lem_1293 hdx, AuxNs6445.aux_eq_zero_lem_1174])
      (by rw [AuxNs4727.aux_eq_lem_1293 hdx, aux_sym_6440.aux_eq_lem_4633])
  have hO := Z.measure_integrable_lem_4 c x q
  have hm : (Z.auxDef_6224 z).aux_sym_181 = z.aux_sym_181 := (Z.aux_eq_lem_3563 z).1
  have aux_sym_2202 : ∀ a, ((c.step a).aux_sym_281 (toF g) z - if a < 0 then z.aux_sym_181 else 0) ≤
      (((Z.auxDef_5548 c).step a).aux_sym_281 (aux_sym_439 x) (Z.auxDef_6224 z) - if a < 0 then (Z.auxDef_6224 z).aux_sym_181 else 0) +
        Z.aux_sym_61 (c.step a) x q := by
    intro a
    have hs := Z.le_of_matrix_det_lem_22 (c.deg a) hg hgx hlo hhi hq'
    have hst : (Z.auxDef_5548 c).step a = Z.auxDef_10034 (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.aux_sym_281 (toF g) z = ∫ a, ((c.step a).aux_sym_281 (toF g) z - if a < 0 then z.aux_sym_181 else 0) := rfl
    _ ≤ ∫ a, ((((Z.auxDef_5548 c).step a).aux_sym_281 (aux_sym_439 x) (Z.auxDef_6224 z) -
          if a < 0 then (Z.auxDef_6224 z).aux_sym_181 else 0) + Z.aux_sym_61 (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) aux_sym_2202
    _ = (Z.auxDef_5548 c).aux_sym_281 (aux_sym_439 x) (Z.auxDef_6224 z) + Z.aux_sym_83 c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end aux_sym_5890

end aux_sym_9833.Field
