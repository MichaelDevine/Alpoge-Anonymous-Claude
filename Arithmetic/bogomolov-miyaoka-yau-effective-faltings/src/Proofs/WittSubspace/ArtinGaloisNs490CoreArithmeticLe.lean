import Proofs.WittSubspace.ArtinGaloisNs490FinrankEq

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace WittSubspaceNs1000

lemma core_arithmetic_le_lem_4066 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun x y => w.add_le x y)

lemma witt_subspace_eq_of_fin_place_lem_76 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (m n : ℤ)
    (h : w ((m * n : ℤ) : F) = 1) : w (m : F) = 1 ∧ w (n : F) = 1 := by
  have hm := core_arithmetic_le_lem_4066 w m
  have hn := core_arithmetic_le_lem_4066 w n
  have h0 : 0 ≤ w (m : F) := apply_nonneg w _
  have h1 : 0 ≤ w (n : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma artin_galois_eq_lem_2092 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (mvpolyPolyAbsDef t).map f = mvpolyPolyAbsDef (f t) := by
  simp [mvpolyPolyAbsDef, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

lemma val_le_of_inf_place_lem (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

lemma card_eq_of_zmod_lem_24 {L : Type} [Field L] [Algebra ℚ L] (O : ValuationSubring L) (t : ℕ) (ht : 13 ≤ t)
    (a : ℚ) (ha : a = (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)))
    (core_arithmetic_eq_lem_15176 : O.valuation (algebraMap ℚ L a) < 1) : O.valuation ((t : ℤ) : L) = 1 := by
  have polynomial_rings_le_lem_1402 : ((t : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (13 : ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  have key : a * (4 * ((t : ℚ) ^ 2 - 1)) = 3 * (t : ℚ) ^ 2 + 6 * t - 1 := by
    rw [ha]; field_simp
  have h_step_hyp_6042 : algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1)) = (t : L) * (3 * t + 6) - 1 := by
    have := congrArg (algebraMap ℚ L) key
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one] at this
    rw [this]; ring
  have hmem : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  have h_norm_le_hyp_118 : O.valuation (t : L) ≤ 1 := (O.valuation_le_one_iff _).2 (by exact_mod_cast hmem t)
  rw [Int.cast_natCast]
  by_contra coeff_ne_zero_of_val_lem
  have h_lt_hyp_1672 : O.valuation (t : L) < 1 := lt_of_le_of_ne h_norm_le_hyp_118 coeff_ne_zero_of_val_lem
  have hs : O.valuation (3 * (t : L) + 6) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : (3 * (t : L) + 6) = ((3 * (t : ℤ) + 6 : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have hq : O.valuation (4 * ((t : L) ^ 2 - 1)) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : 4 * ((t : L) ^ 2 - 1) = ((4 * ((t : ℤ) ^ 2 - 1) : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have h1 : O.valuation ((t : L) * (3 * t + 6)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h_lt_hyp_1672
  have h2 : O.valuation ((t : L) * (3 * t + 6) - 1) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have h3 : O.valuation (algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1))) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) core_arithmetic_eq_lem_15176
  rw [h_step_hyp_6042, h2] at h3
  exact lt_irrefl _ h3

lemma log_le_lem_82 {t : ℝ} (ht : 13 ≤ t) : 0 < (t + 1) * (3 * t - 1) * (t - 3) ∧
    Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log 6 + 3 * Real.log t := by
  have h0 : 0 < (t + 1) * (3 * t - 1) * (t - 3) := by
    apply mul_pos (mul_pos _ _) _ <;> linarith
  refine ⟨h0, ?_⟩
  have e1 : (t + 1) * (3 * t - 1) ≤ 6 * t ^ 2 := by nlinarith
  have e2 : (t + 1) * (3 * t - 1) * (t - 3) ≤ 6 * t ^ 3 := by
    have := mul_le_mul e1 (by linarith : t - 3 ≤ t) (by linarith) (by positivity)
    linarith [show 6 * t ^ 2 * t = 6 * t ^ 3 by ring]
  calc Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log (6 * t ^ 3) := Real.log_le_log h0 e2
    _ = Real.log 6 + 3 * Real.log t := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

lemma abelian_heights_le_of_abs_lem {a ap K C0 B L mvpolyPolyIdealDef_138 : ℝ} (hap : ap = max a 0) (h_le_hyp_8444 : 0 ≤ mvpolyPolyIdealDef_138)
    (hps : mvpolyPolyIdealDef_138 ≤ K + 3 * L) (h_eq_hyp_6070 : C0 + ap * K + B < 3 * (1 - ap) * L)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : 3 * L - C0 ≤ a * mvpolyPolyIdealDef_138 + B) : False := by
  have h_le_hyp_2822 : 0 ≤ ap := hap ▸ le_max_right _ _
  have matrix_linear_eq_lem_9940 : a * mvpolyPolyIdealDef_138 ≤ ap * (K + 3 * L) :=
    calc a * mvpolyPolyIdealDef_138 ≤ ap * mvpolyPolyIdealDef_138 := mul_le_mul_of_nonneg_right (hap ▸ le_max_left _ _) h_le_hyp_8444
      _ ≤ ap * (K + 3 * L) := mul_le_mul_of_nonneg_left hps h_le_hyp_2822
  nlinarith


lemma deriv_eq_lem_502 (q : ℚ) : algebraMap ℚ ℚ⸨X⸩ q = HahnSeries.single 0 q := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coe_C, HahnSeries.C_apply]

lemma deriv_eq_lem_630 (q : ℚ) :
    LaurentSeries.derivative ℚ (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, deriv_eq_lem_502]
  simp only [HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_single, HahnSeries.coeff_one]
  rcases lt_trichotomy n 0 with h | h | h
  · have h2 : n + 1 ≠ 1 := by omega
    by_cases h0 : n + 1 = 0
    · simp [h0, h.ne]
    · simp [h0, h2, h.ne]
  · subst h; simp
  · have h1 : n + 1 ≠ 0 := by omega
    have h2 : n + 1 ≠ 1 := by omega
    simp [h1, h2, h.ne']

lemma witt_subspace_ne_zero_of_coeff_lem {z : ℚ⸨X⸩} (h0 : z.coeff 0 ≠ 0) (hn : ∀ n < 0, z.coeff n = 0) :
    z ≠ 0 ∧ z.order = 0 := by
  have hz : z ≠ 0 := fun h => h0 (by rw [h]; rfl)
  refine ⟨hz, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_⟩
  by_contra hlt
  exact hz (HahnSeries.coeff_order_eq_zero.1 (hn _ (lt_of_not_ge hlt)))

lemma coeff_ne_zero_lem_46 {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ ℚ⸨X⸩ q ≠ 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q).order = 0 ∧ (algebraMap ℚ ℚ⸨X⸩ q).coeff 0 = q := by
  have hc : ∀ n, (algebraMap ℚ ℚ⸨X⸩ q).coeff n = if n = 0 then q else 0 := by
    intro n; rw [deriv_eq_lem_502, HahnSeries.coeff_single]; convert rfl
  have h := witt_subspace_ne_zero_of_coeff_lem (z := algebraMap ℚ ℚ⸨X⸩ q) (by rw [hc]; simpa using hq)
    (fun n hn => by rw [hc]; simp [hn.ne])
  exact ⟨h.1, h.2, by rw [hc]; simp⟩

lemma coeff_ne_zero_lem_44 {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1 ≠ 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).order = 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).coeff 0 = q := by
  have hc : ∀ n, (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).coeff n =
      (if n = 0 then q else 0) + if n = 1 then 1 else 0 := by
    intro n
    rw [deriv_eq_lem_502, HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    convert rfl
  have h := witt_subspace_ne_zero_of_coeff_lem (z := algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1)
    (by rw [hc]; simpa using hq)
    (fun n hn => by rw [hc]; simp [hn.ne, show n ≠ 1 by omega])
  exact ⟨h.1, h.2, by rw [hc]; simp⟩

lemma coeff_ne_zero_lem_20 {u v : ℚ⸨X⸩} (hu : u ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0) (hu0 : u.order = 0)
    (abs_sum_le_lem_246 : v.order = 0) :
    u * v ≠ 0 ∧ (u * v).order = 0 ∧ (u * v).coeff 0 = u.coeff 0 * v.coeff 0 := by
  have h : u.leadingCoeff * v.leadingCoeff ≠ 0 :=
    mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hu) (HahnSeries.leadingCoeff_ne_zero.2 core_arithmetic_eq_lem_15176)
  have hc := HahnSeries.coeff_mul_order_add_order u v
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hu0, abs_sum_le_lem_246, add_zero] at hc
  exact ⟨mul_ne_zero hu core_arithmetic_eq_lem_15176, by rw [HahnSeries.order_mul_of_ne_zero h, hu0, abs_sum_le_lem_246, add_zero], hc⟩

lemma coeff_ne_zero_lem_22 {u v : ℚ⸨X⸩} (hu : u ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0) (hu0 : u.order = 0)
    (abs_sum_le_lem_246 : v.order = 0) :
    u / v ≠ 0 ∧ (u / v).order = 0 ∧ (u / v).coeff 0 = u.coeff 0 / v.coeff 0 := by
  have hw : u / v ≠ 0 := div_ne_zero hu core_arithmetic_eq_lem_15176
  have e : u / v * v = u := div_mul_cancel₀ u core_arithmetic_eq_lem_15176
  have ho : (u / v).order = 0 := by
    have h : (u / v).leadingCoeff * v.leadingCoeff ≠ 0 :=
      mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hw) (HahnSeries.leadingCoeff_ne_zero.2 core_arithmetic_eq_lem_15176)
    have := HahnSeries.order_mul_of_ne_zero h
    rw [e, hu0, abs_sum_le_lem_246, add_zero] at this
    exact this.symm
  have hc := (coeff_ne_zero_lem_20 hw core_arithmetic_eq_lem_15176 ho abs_sum_le_lem_246).2.2
  rw [e] at hc
  have hv1 : v.coeff 0 ≠ 0 := fun h => core_arithmetic_eq_lem_15176 (HahnSeries.coeff_order_eq_zero.1 (by rw [abs_sum_le_lem_246]; exact h))
  refine ⟨hw, ho, ?_⟩
  rw [hc, mul_div_cancel_right₀ _ hv1]

lemma witt_subspace_eq_of_separable_lem {G : ℚ[X]} (h : G.Separable) (r : ℚ) : WittSubspaceNs516 r G := by
  obtain ⟨u, v, huv⟩ := h
  unfold WittSubspaceNs516
  rw [Ideal.mem_span_pair]
  exact ⟨C r * u, C r * v, by rw [mul_assoc, mul_assoc, ← mul_add, huv, mul_one]⟩

lemma witt_subspace_prop_of_nat_deg_lem_4 (e : CoreArithmeticStruct334) (loc : IsWittCardExistsPred) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ}
    (j : K →ₐ[ℚ] ℚ⸨X⸩) (hg : IsFinrankEventuallyPred ℚ K g) (hs : ∃ s, (j s).order = 1) (G p : ℚ[X]) (x y : K)
    (a : ℚ) (h_step_hyp_34420 : j x = algebraMap ℚ _ a + HahnSeries.single 1 1) (hy : y ≠ 0)
    (hyx : y ^ 2 = aeval x G) (hG : ArtinGaloisNs20 2 G) (hp : p.natDegree ≤ 1) :
    IsPluriform 1 (regularOff j) (j (aeval x p / y)) := by
  apply loc ℚ K g j hg hs
  intro O hO
  obtain ⟨CoreArithmeticNs646, hD0⟩ := e.leibniz ℚ
  let _ : Algebra K ℚ⸨X⸩ := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ K ℚ⸨X⸩ := ⟨fun r k m => by
    change j (r • k) * m = r • (j k * m)
    rw [Genus.polynomial_rings_eq_lem_646, Algebra.smul_def, map_mul, j.commutes, mul_assoc]⟩
  have hj : ∀ z, algebraMap K ℚ⸨X⸩ z = j z := fun z => rfl
  let D : Derivation ℚ K ℚ⸨X⸩ := CoreArithmeticNs646.compAlgebraMap K
  have hD : ∀ f, D f = LaurentSeries.derivative ℚ (j f) := fun f => hD0 (j f)
  have hsep := (e.reverse ℚ ℚ 2 G hG).1
  obtain ⟨a1, polynomial_rings_lt_lem_106, mvpoly_poly_eq_lem_1986, hb1, u, hu, v, core_arithmetic_eq_lem_15176, -, -, h⟩ := e.val_fld_4248 ℚ K ℚ⸨X⸩ D O 2 G p 1 x y hO
    (by rw [hG.2.2.1]) (by omega) (witt_subspace_eq_of_separable_lem hG.2.1 1) (witt_subspace_eq_of_separable_lem hsep 1) hy hyx
  have h' : j (aeval x p / y) = j a1 * LaurentSeries.derivative ℚ (j u) +
      j mvpoly_poly_eq_lem_1986 * LaurentSeries.derivative ℚ (j v) := by
    rw [hD, hD, hD, h_step_hyp_34420, deriv_eq_lem_630, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def] at h
    simpa [hj] using h
  rw [h']
  exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨a1, polynomial_rings_lt_lem_106, u, hu, rfl⟩)
    (AddSubgroup.subset_closure ⟨mvpoly_poly_eq_lem_1986, hb1, v, core_arithmetic_eq_lem_15176, rfl⟩)

def wittSubspaceDef_342 {L : Type} [Field L] (d : L →+ L) (hd : ∀ a b, d (a * b) = a * d b + b * d a) :
    Derivation ℤ L L where
  toFun := d
  map_add' := d.map_add
  map_smul' n a := map_zsmul d n a
  map_one_eq_zero' := by
    have h := hd 1 1
    simp only [one_mul, mul_one] at h
    show d 1 = 0
    linear_combination -h
  leibniz' a b := by simp [hd, smul_eq_mul]

lemma witt_subspace_exists_of_val_lem {R : ℕ} (h_step_hyp_46352 : ∀ (t : ℤ) (L : Type) [Field L] (D : Derivation ℤ L L)
      (O : ValuationSubring L) (x y : L), t % 12 = 1 → y ≠ 0 → y ^ 2 = aeval x (mvpolyPolyAbsDef t) →
        CoreArithmeticNs2582 O D x y (R * x / y * D x) ∧ (O.valuation t = 1 → CoreArithmeticNs2582 O D x y (R / y * D x)))
    {L : Type} [Field L] (d : L →+ L) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (O : ValuationSubring L)
    (t : ℤ) (x y : L) (ht : t % 12 = 1) (hy : y ≠ 0) (hyx : y ^ 2 = aeval x (mvpolyPolyAbsDef t)) :
    (∃ u ∈ Subfield.closure {x, y}, O.valuation (R * x / y * d x) ≤ O.valuation (d u / u)) ∧
      (O.valuation t = 1 → ∃ u ∈ Subfield.closure {x, y},
        O.valuation (R / y * d x) ≤ O.valuation (d u / u)) :=
  h_step_hyp_46352 t L (wittSubspaceDef_342 d hd) O x y ht hy hyx

lemma witt_subspace_eq_lem_2984 {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] (j : K →ₐ[ℚ] L) (x : K)
    (P : ℤ[X]) : j (aeval x P) = aeval (j x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def]
  refine (Polynomial.hom_eval₂ P (algebraMap ℤ K) j.toRingHom x).trans ?_
  congr 1
  exact RingHom.ext_int _ _

lemma witt_subspace_le_lem_240 (e : CoreArithmeticStruct334) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (j : K →ₐ[ℚ] ℚ⸨X⸩)
    (hg : IsFinrankEventuallyPred ℚ K g) (hs : ∃ s, (j s).order = 1) (x y : K) :
    Subfield.closure {j x, j y} ≤ Subfield.closure (regularOff j : Set ℚ⸨X⸩) := by
  have key : ∀ f : K, j f ∈ Subfield.closure (regularOff j : Set ℚ⸨X⸩) := by
    intro f
    obtain ⟨c, hc0, hc, hcf⟩ := (e.card_le_of_prime_lem_16 ℚ K g j hg hs).2.2 f
    have h1 : j c ∈ regularOff j := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    have h2 : j (c * f) ∈ regularOff j := Algebra.subset_adjoin ⟨c * f, hcf, rfl⟩
    have e1 : j f = j (c * f) / j c := by
      rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero j).2 hc0)]
    rw [e1]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  rw [Subfield.closure_le]
  rintro z (rfl | rfl)
  · exact key x
  · exact key y

lemma witt_subspace_eq_lem_48 (e : CoreArithmeticStruct334) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (j : K →ₐ[ℚ] ℚ⸨X⸩)
    (hg : IsFinrankEventuallyPred ℚ K g) (hs : ∃ s, (j s).order = 1) (x y : K) (η : ℚ⸨X⸩)
    (v : AbsoluteValue ℚ ℝ)
    (h : ∀ O : ValuationSubring ℚ⸨X⸩, (∀ a, algebraMap ℚ ℚ⸨X⸩ a ∈ O ↔ v a ≤ 1) →
      ∃ u ∈ Subfield.closure {j x, j y},
        O.valuation η ≤ O.valuation (LaurentSeries.derivative ℚ u / u)) :
    IsIntegralForm 1 (regularOff j) η v := by
  intro O hO
  obtain ⟨u, hu, hle⟩ := h O hO
  exact ⟨u, witt_subspace_le_lem_240 e j hg hs x y hu, by rwa [pow_one]⟩

lemma prime_spectrum_ideal_val_iff_lem {O : ValuationSubring ℚ⸨X⸩} {v : AbsoluteValue ℚ ℝ}
    (hO : ∀ q, algebraMap ℚ ℚ⸨X⸩ q ∈ O ↔ v q ≤ 1) {q : ℚ} (hq : q ≠ 0) (h : v q < 1) :
    O.valuation (algebraMap ℚ ℚ⸨X⸩ q) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : O.valuation (algebraMap ℚ ℚ⸨X⸩ q⁻¹) ≤ 1 := by
    rw [map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hc
  have h2 := (hO q⁻¹).1 ((O.valuation_le_one_iff _).1 h1)
  rw [map_inv₀] at h2
  have core_arithmetic_eq_lem_15176 : 0 < v q := v.pos hq
  have := (inv_le_one₀ core_arithmetic_eq_lem_15176).1 h2
  linarith

end WittSubspaceNs1000

theorem witt_subspace_eq_lem_2876 : IsWittSubspaceEqPred1092 := by
  intro e loc h_step_hyp_19522 law two cof n hn a ha b B hF
  obtain ⟨R, h_step_hyp_14068, h_step_hyp_46352⟩ := e.val_fld_212
  obtain ⟨c, t₀, hc0, h_sum_hyp_258⟩ := e.val_fld_1572
  obtain ⟨CoreArithmeticNs646, hD0⟩ := e.leibniz ℚ
  have hg2 : 2 ≤ 2 * n + 1 - n.gcd 4 := by
    have := Nat.gcd_le_left 4 hn
    omega
  set g := 2 * n + 1 - n.gcd 4 with hg
  set ap := max a 0 with hap
  have h_lt_hyp_1824 : ap < 1 := max_lt ha one_pos
  have h_le_hyp_2822 : 0 ≤ ap := le_max_right _ _
  set K0 : ℝ := Real.log (small g) + Real.log 6 + Real.log n with hK0
  set C0 : ℝ := 5 + Real.log R + Real.log c + Real.log 8 + Real.log n with val_fld_5594
  have h_log_lt_hyp_46 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hden : 0 < 3 * (1 - ap) * Real.log 13 := by
    have : 0 < 1 - ap := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((C0 + ap * K0 + B) / (3 * (1 - ap) * Real.log 13))
  obtain ⟨s, hsj⟩ : ∃ s : ℕ, s = j₁ + t₀ + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 13 ^ s := ⟨_, rfl⟩
  have h_step_hyp_17044 : s < t := by rw [ht]; exact Nat.lt_pow_self (by norm_num)
  have h_le_hyp_1462 : 13 ≤ t := by rw [ht]; exact Nat.le_self_pow (by omega) 13
  have matrix_linear_exists_lem_1318 : t₀ ≤ t := by omega
  have h_log_hyp_156 : Real.log t = s * Real.log 13 := by rw [ht]; push_cast; rw [Real.log_pow]
  have h_eq_hyp_6070 : C0 + ap * K0 + B < 3 * (1 - ap) * Real.log t := by
    rw [div_lt_iff₀ hden] at hj₁
    rw [h_log_hyp_156]
    have : (j₁ : ℝ) ≤ s := by rw [hsj]; push_cast; linarith
    nlinarith
  have absDef_164 : ((t : ℕ) : ℤ) % 12 = 1 := by
    have h := Int.ModEq.pow s (show (13 : ℤ) ≡ 1 [ZMOD 12] by decide)
    rw [one_pow] at h
    rw [ht]; push_cast; exact h
  set a' : ℚ := (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)) with ha'
  obtain ⟨-, habs, h_step_hyp_3934, h_le_hyp_3772⟩ := e.val_fld_6594 t a' h_le_hyp_1462 rfl
  have h_step_hyp_22374 : (13 : ℚ) ≤ t := by exact_mod_cast h_le_hyp_1462
  have h_lt_hyp_2124 : a' ≠ 0 := by
    rw [ha']
    exact div_ne_zero (ne_of_gt (by nlinarith)) (ne_of_gt (by nlinarith))
  have h_le_hyp_5260 : a' - 1 ≠ 0 := fun h => by rw [h, abs_zero] at h_step_hyp_3934; norm_num at h_step_hyp_3934
  obtain ⟨K, _, _, x, y, j, matrix_det_ne_zero_of_lin_indep_lem_4, hyx, ⟨h_step_hyp_34420, hyo, hyc, h_ne_zero_hyp_1932⟩, IsPolyCoeffNatDegLePred6, hgen, h_step_hyp_26672⟩ :=
    cof n t a' hn h_le_hyp_1462 rfl
  have hs1 : ∃ s, (j s).order = 1 := ⟨x - algebraMap ℚ K a', by
    rw [map_sub, h_step_hyp_34420, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyc
    exact h_ne_zero_hyp_1932 hyc.symm
  have h_ne_zero_hyp_1592 : j y ≠ 0 := (map_ne_zero j).2 hy0
  set G : ℚ[X] := (mvpolyPolyAbsDef (t : ℤ)).map (Int.castRingHom ℚ) with hG
  have h_le_hyp_1668 : G = mvpolyPolyAbsDef (t : ℚ) := by rw [hG, WittSubspaceNs1000.artin_galois_eq_lem_2092]; simp
  have h_step_hyp_55074 : ArtinGaloisNs20 2 G := by
    rw [h_le_hyp_1668]
    refine (e.val_fld_2098 ℚ (t : ℚ) (by norm_num)).1 ?_
    have h1 : (0 : ℚ) < t := by linarith
    have h2 : (0 : ℚ) < t + 1 := by linarith
    have h3 : (0 : ℚ) < 3 * t - 1 := by linarith
    have h4 : (0 : ℚ) < t - 3 := by linarith
    exact (mul_pos (mul_pos (mul_pos h1 h2) h3) h4).ne'
  have h_step_hyp_14130 : y ^ 2 = aeval x G := by
    rw [hyx, hG, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  obtain ⟨hA, h_step_hyp_58940⟩ := e.core_arithmetic_le_lem_5394 ℚ K g j (by omega) hgen hs1
  have h_le_hyp_12508 : (13 : ℤ) ≤ t := by exact_mod_cast h_le_hyp_1462
  set M : ℤ := ((t : ℤ) + 1) * (3 * t - 1) * (t - 3) with hM
  have prop_fld_1538 : 0 < M := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have h_le_hyp_5208 : 0 < small g := Nat.factorial_pos _
  have h_ne_zero_hyp_352 : (n : ℤ) * ((small g : ℤ) * M) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn.ne') (mul_ne_zero (by exact_mod_cast h_le_hyp_5208.ne') prop_fld_1538.ne')
  obtain ⟨S, hS, hS0, h_le_hyp_13786⟩ := e.IsPrimeSpectrumAbsExistsPred ℚ _ h_ne_zero_hyp_352
  have hS' : ∀ w ∉ S, GoodReduction g (regularOff j) w.1 := by
    intro w hw
    obtain ⟨hwn, h_prod_mem_hyp_4⟩ := WittSubspaceNs1000.witt_subspace_eq_of_fin_place_lem_76 w n _ (hS w hw)
    obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, h_mem_hyp_3364⟩ := WittSubspaceNs1000.witt_subspace_eq_of_fin_place_lem_76 w (small g) M h_prod_mem_hyp_4
    have log_height_le_lem_26 : 78 ∣ small g := by
      unfold small
      refine Nat.dvd_factorial (by norm_num) ?_
      calc 78 ≤ 10 ^ 4 := by norm_num
        _ ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    obtain ⟨q, hq⟩ : (78 : ℤ) ∣ (small g : ℤ) := by exact_mod_cast log_height_le_lem_26
    have h_step_hyp_30618 := polynomial_rings_eq_of_mvpoly_poly_lem_560
    rw [hq] at polynomial_rings_eq_of_mvpoly_poly_lem_560
    have h_eq_hyp_7878 := (WittSubspaceNs1000.witt_subspace_eq_of_fin_place_lem_76 w 78 q polynomial_rings_eq_of_mvpoly_poly_lem_560).1
    have h_eq_hyp_7014 := WittSubspaceNs1000.witt_subspace_eq_of_fin_place_lem_76 w 6 13 (by norm_num at h_eq_hyp_7878 ⊢; exact h_eq_hyp_7878)
    have core_arithmetic_eq_lem_1284 : w (((t : ℕ) : ℤ) : ℚ) = 1 := by
      have h13 := h_eq_hyp_7014.2
      rw [ht]; push_cast; rw [map_pow]; norm_num at h13; rw [h13, one_pow]
    have h_le_hyp_9434 : w (6 * (n : ℚ) * ((t : ℚ) * ((t : ℚ) + 1) * (3 * (t : ℚ) - 1) * ((t : ℚ) - 3)))
        = 1 := by
      have core_arithmetic_eq_lem_18972 : (6 * (n : ℚ) * ((t : ℚ) * ((t : ℚ) + 1) * (3 * (t : ℚ) - 1) * ((t : ℚ) - 3))) =
          ((6 : ℤ) : ℚ) * ((n : ℤ) : ℚ) * ((((t : ℕ) : ℤ) : ℚ) * ((M : ℤ) : ℚ)) := by
        rw [hM]; push_cast; ring
      rw [core_arithmetic_eq_lem_18972, map_mul, map_mul, map_mul, h_eq_hyp_7014.1, hwn, core_arithmetic_eq_lem_1284, h_mem_hyp_3364]; norm_num
    rw [Int.cast_natCast] at h_step_hyp_30618
    exact h_step_hyp_58940 w h_step_hyp_30618 (h_step_hyp_26672 w h_le_hyp_9434)
  have h_eq_hyp_862 := @hF ℚ ℚ _ _ _ _ (Algebra.id ℚ) (by simp) (regularOff j) S hA hS' 1 one_pos
  set sc : ℚ := (t : ℚ) / (c * n) with mvpoly_poly_supp_mem_lem_114
  have h_le_hyp_10988 : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have h_eq_hyp_1548 : (0 : ℚ) < n := by exact_mod_cast hn
  have h_ne_zero_hyp_1824 : sc ≠ 0 := (div_pos (by linarith) (mul_pos h_le_hyp_10988 h_eq_hyp_1548)).ne'
  set p0 : ℚ[X] := C sc * (X - 1) with hp0
  set θ := j (aeval x (C (R : ℚ)) / y) with hθ
  set θ' := j (aeval x (C (R : ℚ) * X) / y) with h_step_hyp_27092
  set val_fld_3528 := j (aeval x p0 / y) with h_lt_hyp_1032
  have h_step_hyp_12154 : θ = algebraMap ℚ ℚ⸨X⸩ R / j y := by
    rw [hθ, map_div₀, aeval_C, AlgHom.commutes]
  have h_step_hyp_24660 : θ' = algebraMap ℚ ℚ⸨X⸩ R * j x / j y := by
    rw [h_step_hyp_27092, map_div₀, map_mul, aeval_C, aeval_X, map_mul, AlgHom.commutes]
  have h_step_hyp_21944 : val_fld_3528 = algebraMap ℚ ℚ⸨X⸩ sc *
      (algebraMap ℚ ℚ⸨X⸩ (a' - 1) + HahnSeries.single 1 1) / j y := by
    rw [h_lt_hyp_1032, hp0, map_div₀, map_mul, aeval_C, map_sub, aeval_X, map_one, map_mul,
      AlgHom.commutes, map_sub, map_one, h_step_hyp_34420, (algebraMap ℚ ℚ⸨X⸩).map_sub a' 1,
      (algebraMap ℚ ℚ⸨X⸩).map_one]
    ring
  obtain ⟨hR1, h_le_hyp_668, h_le_hyp_13582⟩ := WittSubspaceNs1000.coeff_ne_zero_lem_46 (q := (R : ℚ)) (by exact_mod_cast h_step_hyp_14068)
  obtain ⟨hx1, hx2, hx3⟩ := WittSubspaceNs1000.coeff_ne_zero_lem_44 h_lt_hyp_2124
  obtain ⟨matrix_linear_eq_lem_13028, hz2, hz3⟩ := WittSubspaceNs1000.coeff_ne_zero_lem_44 h_le_hyp_5260
  obtain ⟨h_ne_zero_hyp_1010, h_step_hyp_5602, h_le_hyp_8206⟩ := WittSubspaceNs1000.coeff_ne_zero_lem_46 h_ne_zero_hyp_1824
  have h_coeff_hyp_84 : θ.coeff 0 = R / matrix_det_ne_zero_of_lin_indep_lem_4 := by
    rw [h_step_hyp_12154, (WittSubspaceNs1000.coeff_ne_zero_lem_22 hR1 h_ne_zero_hyp_1592 h_le_hyp_668 hyo).2.2, h_le_hyp_13582, hyc]
  have h_coeff_hyp_58 : θ'.coeff 0 = R * a' / matrix_det_ne_zero_of_lin_indep_lem_4 := by
    obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := WittSubspaceNs1000.coeff_ne_zero_lem_20 hR1 hx1 h_le_hyp_668 hx2
    rw [h_step_hyp_24660, h_step_hyp_34420, (WittSubspaceNs1000.coeff_ne_zero_lem_22 m1 h_ne_zero_hyp_1592 log_sum_prod_exists_lem hyo).2.2, abelian_heights_eq_lem_2914, h_le_hyp_13582, hx3, hyc]
  have core_arithmetic_eq_lem_22240 : val_fld_3528.coeff 0 = sc * (a' - 1) / matrix_det_ne_zero_of_lin_indep_lem_4 := by
    obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := WittSubspaceNs1000.coeff_ne_zero_lem_20 h_ne_zero_hyp_1010 matrix_linear_eq_lem_13028 h_step_hyp_5602 hz2
    rw [h_step_hyp_21944, (WittSubspaceNs1000.coeff_ne_zero_lem_22 m1 h_ne_zero_hyp_1592 log_sum_prod_exists_lem hyo).2.2, abelian_heights_eq_lem_2914, h_le_hyp_8206, hz3, hyc]
  have h_coeff_ne_zero_hyp_22 : val_fld_3528.coeff 0 ≠ 0 := by
    rw [core_arithmetic_eq_lem_22240]; exact div_ne_zero (mul_ne_zero h_ne_zero_hyp_1824 h_le_hyp_5260) h_ne_zero_hyp_1932
  have matrix_linear_eq_lem_8968 : ∀ p : ℚ[X], p.natDegree ≤ 1 → IsPluriform 1 (regularOff j) (j (aeval x p / y)) :=
    fun p hp => WittSubspaceNs1000.witt_subspace_prop_of_nat_deg_lem_4 e loc j hgen hs1 G p x y a' h_step_hyp_34420 hy0 h_step_hyp_14130 h_step_hyp_55074 hp
  have h_step_hyp_30332 : ∀ σ : ℚ →+* ℂ, HasUnitMass 1 (regularOff j) val_fld_3528 σ := by
    intro σ
    refine h_step_hyp_19522 ℚ K g G p0 x y a' matrix_det_ne_zero_of_lin_indep_lem_4 j σ hgen ⟨h_step_hyp_34420, hyo, hyc, h_ne_zero_hyp_1932⟩ h_step_hyp_14130 ?_
    have hps : p0.map σ = C ((n : ℂ)⁻¹) * (C ((t : ℂ) / c) * (X - 1)) := by
      rw [hp0, mvpoly_poly_supp_mem_lem_114, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, map_div₀, map_mul, map_natCast, map_natCast, map_natCast,
        ← mul_assoc, ← C_mul]
      congr 2
      ring
    have h_le_hyp_6126 : G.map σ = mvpolyPolyAbsDef (t : ℂ) := by
      rw [h_le_hyp_1668, WittSubspaceNs1000.artin_galois_eq_lem_2092, map_natCast]
    rw [IsPolyCoeffNatDegLePred6, hps, h_le_hyp_6126, law.1 _ _ _ (inv_ne_zero (by exact_mod_cast hn.ne'))]
    have h1 : ‖(n : ℂ)⁻¹‖ₑ = (n : ℝ≥0∞)⁻¹ := by
      rw [enorm_inv (by exact_mod_cast hn.ne'), enorm_eq_nnnorm, Complex.nnnorm_natCast,
        ENNReal.coe_natCast]
    have h2 : (n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)
    calc _ = 4 * mass_2 (C ((t : ℂ) / c) * (X - 1)) (mvpolyPolyAbsDef (t : ℂ)) *
          ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) ^ 2 := by rw [h1]; push_cast; ring
      _ ≤ 1 := by rw [h2, one_pow, mul_one]; exact h_sum_hyp_258 t matrix_linear_exists_lem_1318
  let mvpoly_poly_det_exists_lem_2 : ℚ⸨X⸩ →+ ℚ⸨X⸩ := (LaurentSeries.derivative ℚ).toAddMonoidHom
  have h_diff_on_diff_hyp_6 : ∀ u v : ℚ⸨X⸩, mvpoly_poly_det_exists_lem_2 (u * v) = u * mvpoly_poly_det_exists_lem_2 v + v * mvpoly_poly_det_exists_lem_2 u := by
    intro u v
    have := CoreArithmeticNs646.leibniz u v
    rw [hD0, hD0, hD0, smul_eq_mul, smul_eq_mul] at this
    exact this
  have h_step_hyp_50828 : mvpoly_poly_det_exists_lem_2 (j x) = 1 := by rw [h_step_hyp_34420]; exact WittSubspaceNs1000.deriv_eq_lem_630 a'
  have hint : ∀ v : FinitePlace ℚ, (v a' < 1 → IsIntegralForm 1 (regularOff j) θ v.1) ∧
      IsIntegralForm 1 (regularOff j) θ' v.1 := by
    intro v
    refine ⟨fun core_arithmetic_eq_lem_15176 => WittSubspaceNs1000.witt_subspace_eq_lem_48 e j hgen hs1 x y θ v.1 fun O hO => ?_,
      WittSubspaceNs1000.witt_subspace_eq_lem_48 e j hgen hs1 x y θ' v.1 fun O hO => ?_⟩
    · have hl := (WittSubspaceNs1000.witt_subspace_exists_of_val_lem h_step_hyp_46352 mvpoly_poly_det_exists_lem_2 h_diff_on_diff_hyp_6 O (t : ℤ) (j x) (j y) absDef_164 h_ne_zero_hyp_1592
        (by rw [← map_pow, hyx, WittSubspaceNs1000.witt_subspace_eq_lem_2984])).2
        (WittSubspaceNs1000.card_eq_of_zmod_lem_24 O t h_le_hyp_1462 a' rfl (WittSubspaceNs1000.prime_spectrum_ideal_val_iff_lem hO h_lt_hyp_2124 core_arithmetic_eq_lem_15176))
      rw [h_step_hyp_50828, mul_one] at hl
      rw [h_step_hyp_12154, map_natCast]
      exact hl
    · have hl := (WittSubspaceNs1000.witt_subspace_exists_of_val_lem h_step_hyp_46352 mvpoly_poly_det_exists_lem_2 h_diff_on_diff_hyp_6 O (t : ℤ) (j x) (j y) absDef_164 h_ne_zero_hyp_1592
        (by rw [← map_pow, hyx, WittSubspaceNs1000.witt_subspace_eq_lem_2984])).1
      rw [h_step_hyp_50828, mul_one] at hl
      rw [h_step_hyp_24660, map_natCast]
      exact hl
  have hb := two ℚ (regularOff j) (fun _ => val_fld_3528) θ θ' matrix_det_ne_zero_of_lin_indep_lem_4 a' R _ h_ne_zero_hyp_1932 h_step_hyp_14068
    (fun v => ⟨matrix_linear_eq_lem_8968 p0 (by rw [hp0]; compute_degree!), h_coeff_ne_zero_hyp_22, fun σ _ => h_step_hyp_30332 σ⟩)
    (matrix_linear_eq_lem_8968 _ (by compute_degree!)) (matrix_linear_eq_lem_8968 _ (by compute_degree!)) h_coeff_hyp_84 h_coeff_hyp_58 hint h_eq_hyp_862
  have h_step_hyp_23556 : val_fld_3528.coeff 0 * matrix_det_ne_zero_of_lin_indep_lem_4 = sc * (a' - 1) := by rw [core_arithmetic_eq_lem_22240, div_mul_cancel₀ _ h_ne_zero_hyp_1932]
  simp only [h_step_hyp_23556, Nat.cast_one, one_mul, Module.finrank_self, Rat.numberField_discr,
    Int.cast_one, abs_one, Real.log_one, mul_zero, add_zero, Fintype.sum_unique,
    WittSubspaceNs1000.val_le_of_inf_place_lem, Rat.infinitePlace_apply] at hb
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h_norm_le_hyp_128 : (13 : ℝ) ≤ t := by exact_mod_cast h_le_hyp_1462
  have h_le_hyp_7280 : (0 : ℝ) < t := by linarith only [h_norm_le_hyp_128]
  have h_step_hyp_50674 : log⁺ ((|a'| : ℚ) : ℝ) = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [Rat.cast_abs, abs_abs]; exact_mod_cast habs)
  have hlg : Real.log t - (Real.log 8 + Real.log c + Real.log n) ≤
      Real.log ((|sc * (a' - 1)| : ℚ) : ℝ) := by
    have h_dvd_hyp_98 : ((1 / 8 : ℚ) : ℝ) ≤ ((|a' - 1| : ℚ) : ℝ) := Rat.cast_le.2 h_step_hyp_3934
    have hx : (t : ℝ) / (8 * c * n) ≤ ((|sc * (a' - 1)| : ℚ) : ℝ) := by
      rw [show (|sc * (a' - 1)| : ℚ) = sc * |a' - 1| by
        rw [abs_mul, abs_of_pos (by rw [mvpoly_poly_supp_mem_lem_114]; positivity : (0 : ℚ) < sc)]]
      push_cast at h_dvd_hyp_98 ⊢
      rw [mvpoly_poly_supp_mem_lem_114]
      push_cast
      calc (t : ℝ) / (8 * c * n) = t / (c * n) * (1 / 8) := by field_simp
        _ ≤ t / (c * n) * |(a' : ℝ) - 1| := by gcongr
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_div h_le_hyp_7280.ne' (by positivity), Real.log_mul (by positivity) hnR.ne',
      Real.log_mul (by norm_num) hc.ne'] at this
  have h_lt_hyp_96 : (0 : ℝ) < small g := by exact_mod_cast h_le_hyp_5208
  obtain ⟨h_step_hyp_33564, h_le_hyp_8162⟩ := WittSubspaceNs1000.log_le_lem_82 h_norm_le_hyp_128
  have hnn : (((n : ℤ) * ((small g : ℤ) * M) : ℤ) : ℝ) =
      (n : ℝ) * ((small g : ℝ) * (((t : ℝ) + 1) * (3 * t - 1) * (t - 3))) := by
    rw [hM]; push_cast; ring
  have hps : primeSum (S : Set (FinitePlace ℚ)) ≤ K0 + 3 * Real.log t := by
    have h := h_le_hyp_13786
    rw [Module.finrank_self, Nat.cast_one, one_mul, hnn,
      abs_of_pos (mul_pos hnR (mul_pos h_lt_hyp_96 h_step_hyp_33564)), Real.log_mul hnR.ne' (mul_pos h_lt_hyp_96 h_step_hyp_33564).ne',
      Real.log_mul h_lt_hyp_96.ne' h_step_hyp_33564.ne'] at h
    rw [hK0]; linarith only [h, h_le_hyp_8162]
  rw [h_step_hyp_50674, sub_zero] at hb
  exact WittSubspaceNs1000.abelian_heights_le_of_abs_lem hap hS0 hps h_eq_hyp_6070
    (by linarith only [hb, h_le_hyp_3772, hlg, val_fld_5594])

end Arithmetic2.MilnorWood.ArtinGaloisNs490
