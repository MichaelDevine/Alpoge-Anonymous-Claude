import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace CoreArithmeticDigitsNs

open Polynomial

section Digits

variable {k R : Type} [Field k] [CommRing R] (ι : k →+* R) (ϖ : R)
  (hd : ∀ x : R, ∃ c : k, ϖ ∣ x - ι c)

def IsCombinatoricsGraphIffPred (x : R) : k := (hd x).choose

theorem core_arithmetic_dvd_lem_144 (x : R) : ϖ ∣ x - ι (IsCombinatoricsGraphIffPred ι ϖ hd x) := (hd x).choose_spec

def matrix_linear_eq_lem_192 (x : R) : R := (core_arithmetic_dvd_lem_144 ι ϖ hd x).choose

theorem witt_subspace_prop_of_witt_poly_lem_4 (x : R) : x - ι (IsCombinatoricsGraphIffPred ι ϖ hd x) = ϖ * matrix_linear_eq_lem_192 ι ϖ hd x :=
  (core_arithmetic_dvd_lem_144 ι ϖ hd x).choose_spec

def mvpoly_poly_tot_deg_exists_lem (n : ℕ) (x : R) : k := IsCombinatoricsGraphIffPred ι ϖ hd ((matrix_linear_eq_lem_192 ι ϖ hd)^[n] x)

theorem core_arithmetic_eq_lem_11144 (hϖ : ¬IsUnit ϖ) {x : R} {a : k} (h : ϖ ∣ x - ι a) :
    IsCombinatoricsGraphIffPred ι ϖ hd x = a := by
  by_contra coeff_ne_zero_of_val_lem
  have h2 : ϖ ∣ ι (a - IsCombinatoricsGraphIffPred ι ϖ hd x) := by
    have := dvd_sub (core_arithmetic_dvd_lem_144 ι ϖ hd x) h
    rw [map_sub]
    convert this using 1
    ring
  exact hϖ (isUnit_of_dvd_unit h2 ((sub_ne_zero.2 (Ne.symm coeff_ne_zero_of_val_lem)).isUnit.map ι))

def core_arithmetic_eq_lem_24118 (x : R) : PowerSeries k := PowerSeries.mk fun n => mvpoly_poly_tot_deg_exists_lem ι ϖ hd n x

theorem coeff_eq_lem_408 (x : R) (i : ℕ) :
    PowerSeries.coeff i (core_arithmetic_eq_lem_24118 ι ϖ hd x) = mvpoly_poly_tot_deg_exists_lem ι ϖ hd i x :=
  PowerSeries.coeff_mk _ _

theorem sum_exists_lem_8 (n : ℕ) (x : R) :
    x = (PowerSeries.trunc n (core_arithmetic_eq_lem_24118 ι ϖ hd x)).eval₂ ι ϖ + ϖ ^ n * (matrix_linear_eq_lem_192 ι ϖ hd)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PowerSeries.trunc_succ, eval₂_add, eval₂_monomial, Function.iterate_succ_apply',
      coeff_eq_lem_408]
    have := witt_subspace_prop_of_witt_poly_lem_4 ι ϖ hd ((matrix_linear_eq_lem_192 ι ϖ hd)^[n] x)
    unfold mvpoly_poly_tot_deg_exists_lem
    linear_combination ih + ϖ ^ n * this

variable [IsDomain R]

theorem coeff_lt_lem_38 (hϖ : ¬IsUnit ϖ) (h_ne_zero_hyp_1776 : ϖ ≠ 0) : ∀ (n : ℕ) (x : R) (p : k[X]) (y : R),
    x = p.eval₂ ι ϖ + ϖ ^ n * y → ∀ i < n, mvpoly_poly_tot_deg_exists_lem ι ϖ hd i x = p.coeff i := by
  intro n
  induction n with
  | zero => intro x p y _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro x p y hx i hi
    have hp : p.eval₂ ι ϖ = ϖ * p.divX.eval₂ ι ϖ + ι (p.coeff 0) := by
      conv_lhs => rw [← X_mul_divX_add p]
      simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
    have h1 : x - ι (p.coeff 0) = ϖ * (p.divX.eval₂ ι ϖ + ϖ ^ n * y) := by
      rw [hx, hp]; ring
    have core_arithmetic_exists_lem_828 : IsCombinatoricsGraphIffPred ι ϖ hd x = p.coeff 0 := core_arithmetic_eq_lem_11144 ι ϖ hd hϖ ⟨_, h1⟩
    have hs : matrix_linear_eq_lem_192 ι ϖ hd x = p.divX.eval₂ ι ϖ + ϖ ^ n * y := by
      apply mul_left_cancel₀ h_ne_zero_hyp_1776
      rw [← witt_subspace_prop_of_witt_poly_lem_4, core_arithmetic_exists_lem_828, h1]
    rcases i with _ | i
    · exact core_arithmetic_exists_lem_828
    · have := ih (matrix_linear_eq_lem_192 ι ϖ hd x) p.divX y hs i (Nat.lt_of_succ_lt_succ hi)
      rw [coeff_divX] at this
      unfold mvpoly_poly_tot_deg_exists_lem
      rw [Function.iterate_succ_apply]
      exact this

variable (hϖ : ¬IsUnit ϖ) (h_ne_zero_hyp_1776 : ϖ ≠ 0)
include hϖ h_ne_zero_hyp_1776

theorem poly_coeff_eq_lem_34 (c : k) : core_arithmetic_eq_lem_24118 ι ϖ hd (ι c) = PowerSeries.C c := by
  ext i
  rw [coeff_eq_lem_408,
    coeff_lt_lem_38 ι ϖ hd hϖ h_ne_zero_hyp_1776 (i + 1) (ι c) (Polynomial.C c) 0 (by simp) i (Nat.lt_succ_self i),
    Polynomial.coeff_C, PowerSeries.coeff_C]

theorem poly_coeff_abs_lt_lem : core_arithmetic_eq_lem_24118 ι ϖ hd ϖ = PowerSeries.X := by
  ext i
  rw [coeff_eq_lem_408, coeff_lt_lem_38 ι ϖ hd hϖ h_ne_zero_hyp_1776 (i + 1) ϖ Polynomial.X 0 (by simp) i (Nat.lt_succ_self i),
    Polynomial.coeff_X, PowerSeries.coeff_X]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem core_arithmetic_eq_lem_15810 (x y : R) :
    core_arithmetic_eq_lem_24118 ι ϖ hd (x + y) = core_arithmetic_eq_lem_24118 ι ϖ hd x + core_arithmetic_eq_lem_24118 ι ϖ hd y := by
  ext i
  have hx := sum_exists_lem_8 ι ϖ hd (i + 1) x
  have hy := sum_exists_lem_8 ι ϖ hd (i + 1) y
  have := coeff_lt_lem_38 ι ϖ hd hϖ h_ne_zero_hyp_1776 (i + 1) (x + y)
    (PowerSeries.trunc (i + 1) (core_arithmetic_eq_lem_24118 ι ϖ hd x) + PowerSeries.trunc (i + 1) (core_arithmetic_eq_lem_24118 ι ϖ hd y))
    ((matrix_linear_eq_lem_192 ι ϖ hd)^[i + 1] x + (matrix_linear_eq_lem_192 ι ϖ hd)^[i + 1] y)
    (by rw [eval₂_add]; linear_combination hx + hy) i (Nat.lt_succ_self i)
  rw [map_add]
  simp only [coeff_eq_lem_408] at this ⊢
  rw [this, Polynomial.coeff_add]
  simp only [PowerSeries.coeff_trunc, Nat.lt_succ_self, ↓reduceIte, coeff_eq_lem_408]

theorem core_arithmetic_eq_lem_5984 (x y : R) :
    core_arithmetic_eq_lem_24118 ι ϖ hd (x * y) = core_arithmetic_eq_lem_24118 ι ϖ hd x * core_arithmetic_eq_lem_24118 ι ϖ hd y := by
  ext i
  have hx := sum_exists_lem_8 ι ϖ hd (i + 1) x
  have hy := sum_exists_lem_8 ι ϖ hd (i + 1) y
  set a := PowerSeries.trunc (i + 1) (core_arithmetic_eq_lem_24118 ι ϖ hd x)
  set b := PowerSeries.trunc (i + 1) (core_arithmetic_eq_lem_24118 ι ϖ hd y)
  set s := (matrix_linear_eq_lem_192 ι ϖ hd)^[i + 1] x
  set t := (matrix_linear_eq_lem_192 ι ϖ hd)^[i + 1] y
  have := coeff_lt_lem_38 ι ϖ hd hϖ h_ne_zero_hyp_1776 (i + 1) (x * y) (a * b)
    (a.eval₂ ι ϖ * t + s * b.eval₂ ι ϖ + ϖ ^ (i + 1) * s * t)
    (by rw [eval₂_mul]; linear_combination y * hx + (a.eval₂ ι ϖ + ϖ ^ (i + 1) * s) * hy)
    i (Nat.lt_succ_self i)
  rw [coeff_eq_lem_408, this, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ (Nat.lt_succ_self i),
    ← Polynomial.coe_mul, Polynomial.coeff_coe]

def J : R →+* PowerSeries k where
  toFun := core_arithmetic_eq_lem_24118 ι ϖ hd
  map_one' := by simpa using poly_coeff_eq_lem_34 ι ϖ hd hϖ h_ne_zero_hyp_1776 1
  map_mul' := core_arithmetic_eq_lem_5984 ι ϖ hd hϖ h_ne_zero_hyp_1776
  map_zero' := by simpa using poly_coeff_eq_lem_34 ι ϖ hd hϖ h_ne_zero_hyp_1776 0
  map_add' := core_arithmetic_eq_lem_15810 ι ϖ hd hϖ h_ne_zero_hyp_1776

end Digits

end CoreArithmeticDigitsNs

namespace CoreArithmeticDigitsNs

open scoped LaurentSeries

section WittSubspaceNs1140

variable {k : Type} [Field k]

theorem artin_galois_le_lem_3392 (g : PowerSeries k) : 0 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
  by_cases hg : g = 0
  · simp [hg]
  · have coeff_ne_zero_of_val_lem : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
    by_contra hlt
    have hlt := not_le.1 hlt
    exact (mt HahnSeries.coeff_order_eq_zero.1 coeff_ne_zero_of_val_lem) (by simp [PowerSeries.coeff_coe, hlt])

theorem witt_subspace_le_of_fin_place_lem_34 (g : PowerSeries k) (hg : g ≠ 0) (h0 : PowerSeries.coeff 0 g = 0) :
    1 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
  have coeff_ne_zero_of_val_lem : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  rw [HahnSeries.le_order_iff_forall coeff_ne_zero_of_val_lem]
  intro j hj
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · have : j = 0 := by omega
    subst this
    simpa using h0

theorem core_arithmetic_eq_zero_lem_924 (x : k⸨X⸩) (hx : x ≠ 0) : x.order + x⁻¹.order = 0 := by
  rw [← HahnSeries.order_mul hx (inv_ne_zero hx), mul_inv_cancel₀ hx, HahnSeries.order_one]

def valPrimeDef (k : Type) [Field k] : ValuationSubring k⸨X⸩ where
  carrier := {x | 0 ≤ x.order}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h : a = 0
    · simp [h]
    by_cases h' : b = 0
    · simp [h']
    rw [HahnSeries.order_mul h h']
    omega
  one_mem' := by simp [HahnSeries.order_one]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h : a + b = 0
    · simp [h]
    exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [HahnSeries.order_neg] using ha
  mem_or_inv_mem' x := by
    simp only [Set.mem_ofPred_eq]
    by_cases h : x = 0
    · simp [h]
    have := core_arithmetic_eq_zero_lem_924 x h
    omega

theorem ideal_prime_norm_iff_lem (x : k⸨X⸩) : x ∈ valPrimeDef k ↔ 0 ≤ x.order := Iff.rfl

end WittSubspaceNs1140

theorem artin_galois_mem_lem_1252 {K : Type} [Field K] {P : ValuationSubring K} {a : P}
    (h : IsUnit a) : (a : K)⁻¹ ∈ P := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have h1 : (a : K) * b = 1 := by exact_mod_cast congrArg Subtype.val hb
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact b.2

end CoreArithmeticDigitsNs

namespace CoreArithmeticDigitsNs

open scoped LaurentSeries

theorem core_arithmetic_eq_lem_13650 {k : Type} [Field k] (c : k) : algebraMap k k⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

theorem submodule_le_lem_210 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (c : k) :
    0 ≤ (j.toRingHom (algebraMap k K c)).order := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rw [core_arithmetic_eq_lem_13650, HahnSeries.order_C]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem core_arithmetic_iff_lem_456 (j : K →ₐ[k] k⸨X⸩) :
    ∃ P ∈ card_le_lem_860 k K, ∀ f, 0 ≤ (j f).order ↔ f ∈ P := by
  refine ⟨(valPrimeDef k).comap j.toRingHom, ⟨fun c => ?_, fun y hy => ?_⟩, fun f => Iff.rfl⟩
  · exact submodule_le_lem_210 j c
  · set c := (j y).coeff 0
    set z := y - algebraMap k K c
    have hz : z ∈ (valPrimeDef k).comap j.toRingHom := sub_mem hy (by
      exact submodule_le_lem_210 j c)
    refine ⟨c, ?_⟩
    change ((valPrimeDef k).comap j.toRingHom).valuation z < 1
    by_cases h_step_hyp_21172 : z = 0
    · rw [h_step_hyp_21172, map_zero]; exact zero_lt_one
    have h := ((valPrimeDef k).comap j.toRingHom).valuation_lt_one_iff ⟨z, hz⟩
    simp only at h
    refine h.1 ?_
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hinv := artin_galois_mem_lem_1252 hu
    simp only [ValuationSubring.mem_comap, ideal_prime_norm_iff_lem] at hinv hz
    have h_step_hyp_16642 : (j.toRingHom z) ≠ 0 := by simpa using h_step_hyp_21172
    have hc0 : (j.toRingHom z).coeff 0 = 0 := by
      simp [z, c, HahnSeries.coeff_sub, core_arithmetic_eq_lem_13650, HahnSeries.C_apply]
    have h1 : 1 ≤ (j.toRingHom z).order := by
      rw [HahnSeries.le_order_iff_forall h_step_hyp_16642]
      intro i hi
      rcases lt_or_eq_of_le (show i ≤ 0 by omega) with h2 | h2
      · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le h2 hz)
      · rw [h2]; exact hc0
    have := core_arithmetic_eq_zero_lem_924 _ h_step_hyp_16642
    rw [map_inv₀] at hinv
    omega

end CoreArithmeticDigitsNs

namespace CoreArithmeticDigitsNs

open scoped LaurentSeries

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem core_arithmetic_iff_lem_676 (P : ValuationSubring K) (hP : P ∈ card_le_lem_860 k K)
    [IsDiscreteValuationRing P] :
    ∃ j : K →ₐ[k] k⸨X⸩, (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ P := by
  obtain ⟨hk, hres⟩ := hP
  let ι : k →+* P := (algebraMap k K).codRestrict P hk
  obtain ⟨ϖ, hirr⟩ := IsDiscreteValuationRing.exists_irreducible P
  have hϖ : ¬IsUnit ϖ := hirr.not_isUnit
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := hirr.ne_zero
  have hmax : ∀ x : P, x ∈ IsLocalRing.maximalIdeal P ↔ ϖ ∣ x := fun x => by
    rw [hirr.maximalIdeal_eq, Ideal.mem_span_singleton]
  have hd : ∀ x : P, ∃ c : k, ϖ ∣ x - ι c := by
    intro x
    obtain ⟨c, hc⟩ := hres x x.2
    refine ⟨c, (hmax _).1 ((P.valuation_lt_one_iff _).2 ?_)⟩
    simpa [ι] using hc
  let MatrixLinearNs476 := J ι ϖ hd hϖ h_ne_zero_hyp_1776
  have h_step_hyp_16354 : MatrixLinearNs476 ϖ = PowerSeries.X := poly_coeff_abs_lt_lem ι ϖ hd hϖ h_ne_zero_hyp_1776
  have h_mem_hyp_1720 : ∀ c, MatrixLinearNs476 (ι c) = PowerSeries.C c := poly_coeff_eq_lem_34 ι ϖ hd hϖ h_ne_zero_hyp_1776
  have h0 : ∀ x, PowerSeries.coeff 0 (MatrixLinearNs476 x) = IsCombinatoricsGraphIffPred ι ϖ hd x := fun x => by
    show PowerSeries.coeff 0 (core_arithmetic_eq_lem_24118 ι ϖ hd x) = _
    rw [coeff_eq_lem_408]
    rfl
  have hinj : Function.Injective MatrixLinearNs476 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible coeff_ne_zero_of_val_lem hirr
    rw [map_mul, map_pow, h_step_hyp_16354] at hx
    have hc := PowerSeries.coeff_mul_X_pow (MatrixLinearNs476 u) n 0
    rw [zero_add, hx, map_zero, h0] at hc
    have h_step_hyp_42908 := core_arithmetic_dvd_lem_144 ι ϖ hd u
    rw [← hc, map_zero, sub_zero] at h_step_hyp_42908
    exact hϖ (isUnit_of_dvd_unit h_step_hyp_42908 u.isUnit)
  let g : P →+* k⸨X⸩ := (HahnSeries.ofPowerSeries ℤ k).comp MatrixLinearNs476
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hinj
  let IsCardProdExistsPred12 : K →+* k⸨X⸩ := IsFractionRing.lift hg
  have h_le_hyp_10940 : ∀ x : P, IsCardProdExistsPred12 (x : K) = g x := fun x => IsFractionRing.lift_algebraMap hg x
  let j : K →ₐ[k] k⸨X⸩ :=
    { IsCardProdExistsPred12 with
      commutes' := fun c => by
        change IsCardProdExistsPred12 ((ι c : P) : K) = _
        rw [h_le_hyp_10940, RingHom.comp_apply, h_mem_hyp_1720, HahnSeries.ofPowerSeries_C, core_arithmetic_eq_lem_13650] }
  have hj : ∀ f, j f = IsCardProdExistsPred12 f := fun _ => rfl
  refine ⟨j, ⟨(ϖ : K), ?_⟩, fun f => ⟨fun hf' => ?_, fun hf => ?_⟩⟩
  · rw [hj, h_le_hyp_10940, RingHom.comp_apply, h_step_hyp_16354, HahnSeries.ofPowerSeries_X,
      HahnSeries.order_single one_ne_zero]
  · by_contra hf
    have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hf (h ▸ P.zero_mem)
    have hfi : f⁻¹ ∈ P := (P.mem_or_inv_mem f).resolve_left hf
    let y : P := ⟨f⁻¹, hfi⟩
    have hy0 : y ≠ 0 := fun h => inv_ne_zero core_arithmetic_eq_zero_lem_46 (congrArg Subtype.val h)
    have h_step_hyp_306 : ¬IsUnit y := fun hu => hf (by simpa [y] using artin_galois_mem_lem_1252 hu)
    have hdy : IsCombinatoricsGraphIffPred ι ϖ hd y = 0 := core_arithmetic_eq_lem_11144 ι ϖ hd hϖ (by
      rw [map_zero, sub_zero]
      exact (hmax y).1 ((IsLocalRing.mem_maximalIdeal _).2 h_step_hyp_306))
    have h1 : 1 ≤ (j f⁻¹).order := by
      change 1 ≤ (IsCardProdExistsPred12 ((y : P) : K)).order
      rw [h_le_hyp_10940, RingHom.comp_apply]
      exact witt_subspace_le_of_fin_place_lem_34 _ (fun h => hy0 (hinj (by rw [h, map_zero]))) (by rw [h0, hdy])
    have := core_arithmetic_eq_zero_lem_924 (j f) ((map_ne_zero j).2 core_arithmetic_eq_zero_lem_46)
    rw [← map_inv₀] at this
    omega
  · change 0 ≤ (IsCardProdExistsPred12 ((⟨f, hf⟩ : P) : K)).order
    rw [h_le_hyp_10940, RingHom.comp_apply]
    exact artin_galois_le_lem_3392 _

end CoreArithmeticDigitsNs

theorem CoreArithmeticDigitsNs : ArtinGaloisStruct568 := by
  intro k K _ _ _
  exact ⟨fun P hP _ => CoreArithmeticDigitsNs.core_arithmetic_iff_lem_676 P hP,
    fun j => CoreArithmeticDigitsNs.core_arithmetic_iff_lem_456 j⟩

end Arithmetic2.SmoothCurve
