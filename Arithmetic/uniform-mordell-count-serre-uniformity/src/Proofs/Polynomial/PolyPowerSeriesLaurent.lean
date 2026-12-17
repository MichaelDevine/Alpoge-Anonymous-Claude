import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs1846

open Polynomial

section Digits

variable {k R : Type} [Field k] [CommRing R] (ι : k →+* R) (ϖ : R)
  (hd : ∀ x : R, ∃ c : k, ϖ ∣ x - ι c)

def aux_sym_102 (x : R) : k := (hd x).choose

theorem aux_lem_27683 (x : R) : ϖ ∣ x - ι (aux_sym_102 ι ϖ hd x) := (hd x).choose_spec

def aux_sym_302 (x : R) : R := (aux_lem_27683 ι ϖ hd x).choose

theorem aux_lem_9464 (x : R) : x - ι (aux_sym_102 ι ϖ hd x) = ϖ * aux_sym_302 ι ϖ hd x :=
  (aux_lem_27683 ι ϖ hd x).choose_spec

def aux_decl_4 (n : ℕ) (x : R) : k := aux_sym_102 ι ϖ hd ((aux_sym_302 ι ϖ hd)^[n] x)

theorem aux_eq_lem_7161 (hϖ : ¬IsUnit ϖ) {x : R} {a : k} (h : ϖ ∣ x - ι a) :
    aux_sym_102 ι ϖ hd x = a := by
  by_contra aux_sym_8036
  have h2 : ϖ ∣ ι (a - aux_sym_102 ι ϖ hd x) := by
    have := dvd_sub (aux_lem_27683 ι ϖ hd x) h
    rw [map_sub]
    convert this using 1
    ring
  exact hϖ (isUnit_of_dvd_unit h2 ((sub_ne_zero.2 (Ne.symm aux_sym_8036)).isUnit.map ι))

def aux_sym_10313 (x : R) : PowerSeries k := PowerSeries.mk fun n => aux_decl_4 ι ϖ hd n x

theorem power_series_coeff_eq_lem_4 (x : R) (i : ℕ) :
    PowerSeries.coeff i (aux_sym_10313 ι ϖ hd x) = aux_decl_4 ι ϖ hd i x :=
  PowerSeries.coeff_mk _ _

theorem aux_decl_412 (n : ℕ) (x : R) :
    x = (PowerSeries.trunc n (aux_sym_10313 ι ϖ hd x)).eval₂ ι ϖ + ϖ ^ n * (aux_sym_302 ι ϖ hd)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PowerSeries.trunc_succ, eval₂_add, eval₂_monomial, Function.iterate_succ_apply',
      power_series_coeff_eq_lem_4]
    have := aux_lem_9464 ι ϖ hd ((aux_sym_302 ι ϖ hd)^[n] x)
    unfold aux_decl_4
    linear_combination ih + ϖ ^ n * this

variable [IsDomain R]

theorem poly_coeff_lt_lem_2 (hϖ : ¬IsUnit ϖ) (h_step_47700 : ϖ ≠ 0) : ∀ (n : ℕ) (x : R) (p : k[X]) (y : R),
    x = p.eval₂ ι ϖ + ϖ ^ n * y → ∀ i < n, aux_decl_4 ι ϖ hd i x = p.coeff i := by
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
    have aux_sym_6653 : aux_sym_102 ι ϖ hd x = p.coeff 0 := aux_eq_lem_7161 ι ϖ hd hϖ ⟨_, h1⟩
    have hs : aux_sym_302 ι ϖ hd x = p.divX.eval₂ ι ϖ + ϖ ^ n * y := by
      apply mul_left_cancel₀ h_step_47700
      rw [← aux_lem_9464, aux_sym_6653, h1]
    rcases i with _ | i
    · exact aux_sym_6653
    · have := ih (aux_sym_302 ι ϖ hd x) p.divX y hs i (Nat.lt_of_succ_lt_succ hi)
      rw [coeff_divX] at this
      unfold aux_decl_4
      rw [Function.iterate_succ_apply]
      exact this

variable (hϖ : ¬IsUnit ϖ) (h_step_47700 : ϖ ≠ 0)
include hϖ h_step_47700

theorem power_series_eq_lem_21 (c : k) : aux_sym_10313 ι ϖ hd (ι c) = PowerSeries.C c := by
  ext i
  rw [power_series_coeff_eq_lem_4,
    poly_coeff_lt_lem_2 ι ϖ hd hϖ h_step_47700 (i + 1) (ι c) (Polynomial.C c) 0 (by simp) i (Nat.lt_succ_self i),
    Polynomial.coeff_C, PowerSeries.coeff_C]

theorem power_series_eq_lem_7 : aux_sym_10313 ι ϖ hd ϖ = PowerSeries.X := by
  ext i
  rw [power_series_coeff_eq_lem_4, poly_coeff_lt_lem_2 ι ϖ hd hϖ h_step_47700 (i + 1) ϖ Polynomial.X 0 (by simp) i (Nat.lt_succ_self i),
    Polynomial.coeff_X, PowerSeries.coeff_X]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem aux_eq_lem_10194 (x y : R) :
    aux_sym_10313 ι ϖ hd (x + y) = aux_sym_10313 ι ϖ hd x + aux_sym_10313 ι ϖ hd y := by
  ext i
  have hx := aux_decl_412 ι ϖ hd (i + 1) x
  have hy := aux_decl_412 ι ϖ hd (i + 1) y
  have := poly_coeff_lt_lem_2 ι ϖ hd hϖ h_step_47700 (i + 1) (x + y)
    (PowerSeries.trunc (i + 1) (aux_sym_10313 ι ϖ hd x) + PowerSeries.trunc (i + 1) (aux_sym_10313 ι ϖ hd y))
    ((aux_sym_302 ι ϖ hd)^[i + 1] x + (aux_sym_302 ι ϖ hd)^[i + 1] y)
    (by rw [eval₂_add]; linear_combination hx + hy) i (Nat.lt_succ_self i)
  rw [map_add]
  simp only [power_series_coeff_eq_lem_4] at this ⊢
  rw [this, Polynomial.coeff_add]
  simp only [PowerSeries.coeff_trunc, Nat.lt_succ_self, ↓reduceIte, power_series_coeff_eq_lem_4]

theorem aux_eq_lem_3944 (x y : R) :
    aux_sym_10313 ι ϖ hd (x * y) = aux_sym_10313 ι ϖ hd x * aux_sym_10313 ι ϖ hd y := by
  ext i
  have hx := aux_decl_412 ι ϖ hd (i + 1) x
  have hy := aux_decl_412 ι ϖ hd (i + 1) y
  set a := PowerSeries.trunc (i + 1) (aux_sym_10313 ι ϖ hd x)
  set b := PowerSeries.trunc (i + 1) (aux_sym_10313 ι ϖ hd y)
  set s := (aux_sym_302 ι ϖ hd)^[i + 1] x
  set t := (aux_sym_302 ι ϖ hd)^[i + 1] y
  have := poly_coeff_lt_lem_2 ι ϖ hd hϖ h_step_47700 (i + 1) (x * y) (a * b)
    (a.eval₂ ι ϖ * t + s * b.eval₂ ι ϖ + ϖ ^ (i + 1) * s * t)
    (by rw [eval₂_mul]; linear_combination y * hx + (a.eval₂ ι ϖ + ϖ ^ (i + 1) * s) * hy)
    i (Nat.lt_succ_self i)
  rw [power_series_coeff_eq_lem_4, this, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ (Nat.lt_succ_self i),
    ← Polynomial.coe_mul, Polynomial.coeff_coe]

def J : R →+* PowerSeries k where
  toFun := aux_sym_10313 ι ϖ hd
  map_one' := by simpa using power_series_eq_lem_21 ι ϖ hd hϖ h_step_47700 1
  map_mul' := aux_eq_lem_3944 ι ϖ hd hϖ h_step_47700
  map_zero' := by simpa using power_series_eq_lem_21 ι ϖ hd hϖ h_step_47700 0
  map_add' := aux_eq_lem_10194 ι ϖ hd hϖ h_step_47700

end Digits

end AuxNs1846

namespace AuxNs1846

open scoped LaurentSeries

section AuxNs6470

variable {k : Type} [Field k]

theorem aux_le_lem_9660 (g : PowerSeries k) : 0 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
  by_cases hg : g = 0
  · simp [hg]
  · have aux_sym_8036 : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
    by_contra hlt
    have hlt := not_le.1 hlt
    exact (mt HahnSeries.coeff_order_eq_zero.1 aux_sym_8036) (by simp [PowerSeries.coeff_coe, hlt])

theorem aux_lem_7793 (g : PowerSeries k) (hg : g ≠ 0) (h0 : PowerSeries.coeff 0 g = 0) :
    1 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
  have aux_sym_8036 : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  rw [HahnSeries.le_order_iff_forall aux_sym_8036]
  intro j hj
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · have : j = 0 := by omega
    subst this
    simpa using h0

theorem eq_zero_of_laurent_lem_2 (x : k⸨X⸩) (hx : x ≠ 0) : x.order + x⁻¹.order = 0 := by
  rw [← HahnSeries.order_mul hx (inv_ne_zero hx), mul_inv_cancel₀ hx, HahnSeries.order_one]

def aux_decl_438 (k : Type) [Field k] : ValuationSubring k⸨X⸩ where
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
    have := eq_zero_of_laurent_lem_2 x h
    omega

theorem aux_lem_19938 (x : k⸨X⸩) : x ∈ aux_decl_438 k ↔ 0 ≤ x.order := Iff.rfl

end AuxNs6470

theorem aux_mem_lem_2486 {K : Type} [Field K] {P : ValuationSubring K} {a : P}
    (h : IsUnit a) : (a : K)⁻¹ ∈ P := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have h1 : (a : K) * b = 1 := by exact_mod_cast congrArg Subtype.val hb
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact b.2

end AuxNs1846

namespace AuxNs1846

open scoped LaurentSeries

theorem laurent_alg_hom_eq_lem_18 {k : Type} [Field k] (c : k) : algebraMap k k⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

theorem alg_hom_lem_167 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (c : k) :
    0 ≤ (j.toRingHom (algebraMap k K c)).order := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rw [laurent_alg_hom_eq_lem_18, HahnSeries.order_C]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem iff_of_laurent_alg_hom_lem_6 (j : K →ₐ[k] k⸨X⸩) :
    ∃ P ∈ aux_sym_7738 k K, ∀ f, 0 ≤ (j f).order ↔ f ∈ P := by
  refine ⟨(aux_decl_438 k).comap j.toRingHom, ⟨fun c => ?_, fun y hy => ?_⟩, fun f => Iff.rfl⟩
  · exact alg_hom_lem_167 j c
  · set c := (j y).coeff 0
    set z := y - algebraMap k K c
    have hz : z ∈ (aux_decl_438 k).comap j.toRingHom := sub_mem hy (by
      exact alg_hom_lem_167 j c)
    refine ⟨c, ?_⟩
    change ((aux_decl_438 k).comap j.toRingHom).valuation z < 1
    by_cases h_step_18726 : z = 0
    · rw [h_step_18726, map_zero]; exact zero_lt_one
    have h := ((aux_decl_438 k).comap j.toRingHom).valuation_lt_one_iff ⟨z, hz⟩
    simp only at h
    refine h.1 ?_
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hinv := aux_mem_lem_2486 hu
    simp only [ValuationSubring.mem_comap, aux_lem_19938] at hinv hz
    have h_step_14654 : (j.toRingHom z) ≠ 0 := by simpa using h_step_18726
    have hc0 : (j.toRingHom z).coeff 0 = 0 := by
      simp [z, c, HahnSeries.coeff_sub, laurent_alg_hom_eq_lem_18, HahnSeries.C_apply]
    have h1 : 1 ≤ (j.toRingHom z).order := by
      rw [HahnSeries.le_order_iff_forall h_step_14654]
      intro i hi
      rcases lt_or_eq_of_le (show i ≤ 0 by omega) with h2 | h2
      · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le h2 hz)
      · rw [h2]; exact hc0
    have := eq_zero_of_laurent_lem_2 _ h_step_14654
    rw [map_inv₀] at hinv
    omega

end AuxNs1846

namespace AuxNs1846

open scoped LaurentSeries

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem laurent_alg_hom_iff_lem (P : ValuationSubring K) (hP : P ∈ aux_sym_7738 k K)
    [IsDiscreteValuationRing P] :
    ∃ j : K →ₐ[k] k⸨X⸩, (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ P := by
  obtain ⟨hk, hres⟩ := hP
  let ι : k →+* P := (algebraMap k K).codRestrict P hk
  obtain ⟨ϖ, hirr⟩ := IsDiscreteValuationRing.exists_irreducible P
  have hϖ : ¬IsUnit ϖ := hirr.not_isUnit
  have h_step_47700 : ϖ ≠ 0 := hirr.ne_zero
  have hmax : ∀ x : P, x ∈ IsLocalRing.maximalIdeal P ↔ ϖ ∣ x := fun x => by
    rw [hirr.maximalIdeal_eq, Ideal.mem_span_singleton]
  have hd : ∀ x : P, ∃ c : k, ϖ ∣ x - ι c := by
    intro x
    obtain ⟨c, hc⟩ := hres x x.2
    refine ⟨c, (hmax _).1 ((P.valuation_lt_one_iff _).2 ?_)⟩
    simpa [ι] using hc
  let aux_sym_1634 := J ι ϖ hd hϖ h_step_47700
  have h_step_14405 : aux_sym_1634 ϖ = PowerSeries.X := power_series_eq_lem_7 ι ϖ hd hϖ h_step_47700
  have h_step_21458 : ∀ c, aux_sym_1634 (ι c) = PowerSeries.C c := power_series_eq_lem_21 ι ϖ hd hϖ h_step_47700
  have h0 : ∀ x, PowerSeries.coeff 0 (aux_sym_1634 x) = aux_sym_102 ι ϖ hd x := fun x => by
    show PowerSeries.coeff 0 (aux_sym_10313 ι ϖ hd x) = _
    rw [power_series_coeff_eq_lem_4]
    rfl
  have hinj : Function.Injective aux_sym_1634 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra aux_sym_8036
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible aux_sym_8036 hirr
    rw [map_mul, map_pow, h_step_14405] at hx
    have hc := PowerSeries.coeff_mul_X_pow (aux_sym_1634 u) n 0
    rw [zero_add, hx, map_zero, h0] at hc
    have h_step_37899 := aux_lem_27683 ι ϖ hd u
    rw [← hc, map_zero, sub_zero] at h_step_37899
    exact hϖ (isUnit_of_dvd_unit h_step_37899 u.isUnit)
  let g : P →+* k⸨X⸩ := (HahnSeries.ofPowerSeries ℤ k).comp aux_sym_1634
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hinj
  let aux_sym_10170 : K →+* k⸨X⸩ := IsFractionRing.lift hg
  have h_step_39101 : ∀ x : P, aux_sym_10170 (x : K) = g x := fun x => IsFractionRing.lift_algebraMap hg x
  let j : K →ₐ[k] k⸨X⸩ :=
    { aux_sym_10170 with
      commutes' := fun c => by
        change aux_sym_10170 ((ι c : P) : K) = _
        rw [h_step_39101, RingHom.comp_apply, h_step_21458, HahnSeries.ofPowerSeries_C, laurent_alg_hom_eq_lem_18] }
  have hj : ∀ f, j f = aux_sym_10170 f := fun _ => rfl
  refine ⟨j, ⟨(ϖ : K), ?_⟩, fun f => ⟨fun hf' => ?_, fun hf => ?_⟩⟩
  · rw [hj, h_step_39101, RingHom.comp_apply, h_step_14405, HahnSeries.ofPowerSeries_X,
      HahnSeries.order_single one_ne_zero]
  · by_contra hf
    have aux_sym_706 : f ≠ 0 := fun h => hf (h ▸ P.zero_mem)
    have hfi : f⁻¹ ∈ P := (P.mem_or_inv_mem f).resolve_left hf
    let y : P := ⟨f⁻¹, hfi⟩
    have hy0 : y ≠ 0 := fun h => inv_ne_zero aux_sym_706 (congrArg Subtype.val h)
    have h_step_241 : ¬IsUnit y := fun hu => hf (by simpa [y] using aux_mem_lem_2486 hu)
    have hdy : aux_sym_102 ι ϖ hd y = 0 := aux_eq_lem_7161 ι ϖ hd hϖ (by
      rw [map_zero, sub_zero]
      exact (hmax y).1 ((IsLocalRing.mem_maximalIdeal _).2 h_step_241))
    have h1 : 1 ≤ (j f⁻¹).order := by
      change 1 ≤ (aux_sym_10170 ((y : P) : K)).order
      rw [h_step_39101, RingHom.comp_apply]
      exact aux_lem_7793 _ (fun h => hy0 (hinj (by rw [h, map_zero]))) (by rw [h0, hdy])
    have := eq_zero_of_laurent_lem_2 (j f) ((map_ne_zero j).2 aux_sym_706)
    rw [← map_inv₀] at this
    omega
  · change 0 ≤ (aux_sym_10170 ((⟨f, hf⟩ : P) : K)).order
    rw [h_step_39101, RingHom.comp_apply]
    exact aux_le_lem_9660 _

end AuxNs1846

theorem AuxNs1846 : laurentAlgHomDef_13 := by
  intro k K _ _ _
  exact ⟨fun P hP _ => AuxNs1846.laurent_alg_hom_iff_lem P hP,
    fun j => AuxNs1846.iff_of_laurent_alg_hom_lem_6 j⟩

end aux_sym_5167.AuxNs2369
