import Proofs.Measure.MeasurableMeasureIntegral46

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs5686

lemma aux_le_lem_6229 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun x y => w.add_le x y)

lemma eq_of_number_field_place_lem_13 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (m n : ℤ)
    (h : w ((m * n : ℤ) : F) = 1) : w (m : F) = 1 ∧ w (n : F) = 1 := by
  have hm := aux_le_lem_6229 w m
  have hn := aux_le_lem_6229 w n
  have h0 : 0 ≤ w (m : F) := apply_nonneg w _
  have h1 : 0 ≤ w (n : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma aux_eq_lem_3452 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (aux_sym_104 t).map f = aux_sym_104 (f t) := by
  simp [aux_sym_104, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

lemma aux_eq_lem_176 (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

lemma aux_sym_7982 {L : Type} [Field L] [Algebra ℚ L] (O : ValuationSubring L) (t : ℕ) (ht : 13 ≤ t)
    (a : ℚ) (ha : a = (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)))
    (aux_sym_6589 : O.valuation (algebraMap ℚ L a) < 1) : O.valuation ((t : ℤ) : L) = 1 := by
  have aux_sym_8012 : ((t : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (13 : ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  have key : a * (4 * ((t : ℚ) ^ 2 - 1)) = 3 * (t : ℚ) ^ 2 + 6 * t - 1 := by
    rw [ha]; field_simp
  have h_step_5277 : algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1)) = (t : L) * (3 * t + 6) - 1 := by
    have := congrArg (algebraMap ℚ L) key
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one] at this
    rw [this]; ring
  have hmem : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  have h_step_37723 : O.valuation (t : L) ≤ 1 := (O.valuation_le_one_iff _).2 (by exact_mod_cast hmem t)
  rw [Int.cast_natCast]
  by_contra aux_sym_8036
  have h_step_40283 : O.valuation (t : L) < 1 := lt_of_le_of_ne h_step_37723 aux_sym_8036
  have hs : O.valuation (3 * (t : L) + 6) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : (3 * (t : L) + 6) = ((3 * (t : ℤ) + 6 : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have hq : O.valuation (4 * ((t : L) ^ 2 - 1)) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : 4 * ((t : L) ^ 2 - 1) = ((4 * ((t : ℤ) ^ 2 - 1) : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have h1 : O.valuation ((t : L) * (3 * t + 6)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h_step_40283
  have h2 : O.valuation ((t : L) * (3 * t + 6) - 1) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have h3 : O.valuation (algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1))) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) aux_sym_6589
  rw [h_step_5277, h2] at h3
  exact lt_irrefl _ h3

lemma log_le_lem_32 {t : ℝ} (ht : 13 ≤ t) : 0 < (t + 1) * (3 * t - 1) * (t - 3) ∧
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

lemma aux_lem_358 {a ap K C0 B L aux_sym_6886 : ℝ} (hap : ap = max a 0) (h_step_30267 : 0 ≤ aux_sym_6886)
    (hps : aux_sym_6886 ≤ K + 3 * L) (h_step_34892 : C0 + ap * K + B < 3 * (1 - ap) * L)
    (aux_sym_8976 : 3 * L - C0 ≤ a * aux_sym_6886 + B) : False := by
  have h_step_10395 : 0 ≤ ap := hap ▸ le_max_right _ _
  have aux_sym_7858 : a * aux_sym_6886 ≤ ap * (K + 3 * L) :=
    calc a * aux_sym_6886 ≤ ap * aux_sym_6886 := mul_le_mul_of_nonneg_right (hap ▸ le_max_left _ _) h_step_30267
      _ ≤ ap * (K + 3 * L) := mul_le_mul_of_nonneg_left hps h_step_10395
  nlinarith


lemma aux_sym_6176 (q : ℚ) : algebraMap ℚ ℚ⸨X⸩ q = HahnSeries.single 0 q := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coe_C, HahnSeries.C_apply]

lemma laurent_alg_hom_eq_lem_26 (q : ℚ) :
    LaurentSeries.derivative ℚ (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, aux_sym_6176]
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

lemma ne_zero_of_laurent_coeff_lem {z : ℚ⸨X⸩} (h0 : z.coeff 0 ≠ 0) (hn : ∀ n < 0, z.coeff n = 0) :
    z ≠ 0 ∧ z.order = 0 := by
  have hz : z ≠ 0 := fun h => h0 (by rw [h]; rfl)
  refine ⟨hz, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_⟩
  by_contra hlt
  exact hz (HahnSeries.coeff_order_eq_zero.1 (hn _ (lt_of_not_ge hlt)))

lemma laurent_alg_hom_ne_zero_lem_2 {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ ℚ⸨X⸩ q ≠ 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q).order = 0 ∧ (algebraMap ℚ ℚ⸨X⸩ q).coeff 0 = q := by
  have hc : ∀ n, (algebraMap ℚ ℚ⸨X⸩ q).coeff n = if n = 0 then q else 0 := by
    intro n; rw [aux_sym_6176, HahnSeries.coeff_single]; convert rfl
  have h := ne_zero_of_laurent_coeff_lem (z := algebraMap ℚ ℚ⸨X⸩ q) (by rw [hc]; simpa using hq)
    (fun n hn => by rw [hc]; simp [hn.ne])
  exact ⟨h.1, h.2, by rw [hc]; simp⟩

lemma laurent_alg_hom_ne_zero_lem {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1 ≠ 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).order = 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).coeff 0 = q := by
  have hc : ∀ n, (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).coeff n =
      (if n = 0 then q else 0) + if n = 1 then 1 else 0 := by
    intro n
    rw [aux_sym_6176, HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    convert rfl
  have h := ne_zero_of_laurent_coeff_lem (z := algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1)
    (by rw [hc]; simpa using hq)
    (fun n hn => by rw [hc]; simp [hn.ne, show n ≠ 1 by omega])
  exact ⟨h.1, h.2, by rw [hc]; simp⟩

lemma coeff_ne_zero_of_laurent_lem_2 {u v : ℚ⸨X⸩} (hu : u ≠ 0) (aux_sym_6589 : v ≠ 0) (hu0 : u.order = 0)
    (aux_sym_10642 : v.order = 0) :
    u * v ≠ 0 ∧ (u * v).order = 0 ∧ (u * v).coeff 0 = u.coeff 0 * v.coeff 0 := by
  have h : u.leadingCoeff * v.leadingCoeff ≠ 0 :=
    mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hu) (HahnSeries.leadingCoeff_ne_zero.2 aux_sym_6589)
  have hc := HahnSeries.coeff_mul_order_add_order u v
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hu0, aux_sym_10642, add_zero] at hc
  exact ⟨mul_ne_zero hu aux_sym_6589, by rw [HahnSeries.order_mul_of_ne_zero h, hu0, aux_sym_10642, add_zero], hc⟩

lemma coeff_ne_zero_of_laurent_lem_3 {u v : ℚ⸨X⸩} (hu : u ≠ 0) (aux_sym_6589 : v ≠ 0) (hu0 : u.order = 0)
    (aux_sym_10642 : v.order = 0) :
    u / v ≠ 0 ∧ (u / v).order = 0 ∧ (u / v).coeff 0 = u.coeff 0 / v.coeff 0 := by
  have hw : u / v ≠ 0 := div_ne_zero hu aux_sym_6589
  have e : u / v * v = u := div_mul_cancel₀ u aux_sym_6589
  have ho : (u / v).order = 0 := by
    have h : (u / v).leadingCoeff * v.leadingCoeff ≠ 0 :=
      mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hw) (HahnSeries.leadingCoeff_ne_zero.2 aux_sym_6589)
    have := HahnSeries.order_mul_of_ne_zero h
    rw [e, hu0, aux_sym_10642, add_zero] at this
    exact this.symm
  have hc := (coeff_ne_zero_of_laurent_lem_2 hw aux_sym_6589 ho aux_sym_10642).2.2
  rw [e] at hc
  have hv1 : v.coeff 0 ≠ 0 := fun h => aux_sym_6589 (HahnSeries.coeff_order_eq_zero.1 (by rw [aux_sym_10642]; exact h))
  refine ⟨hw, ho, ?_⟩
  rw [hc, mul_div_cancel_right₀ _ hv1]

lemma of_poly_lem_293 {G : ℚ[X]} (h : G.Separable) (r : ℚ) : AuxNs3129 r G := by
  obtain ⟨u, v, huv⟩ := h
  unfold AuxNs3129
  rw [Ideal.mem_span_pair]
  exact ⟨C r * u, C r * v, by rw [mul_assoc, mul_assoc, ← mul_add, huv, mul_one]⟩

lemma aeval_of_poly_laurent_lem (e : AuxStruct230) (loc : auxDef_12423) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ}
    (j : K →ₐ[ℚ] ℚ⸨X⸩) (hg : auxDef_11259 ℚ K g) (hs : ∃ s, (j s).order = 1) (G p : ℚ[X]) (x y : K)
    (a : ℚ) (h_step_30343 : j x = algebraMap ℚ _ a + HahnSeries.single 1 1) (hy : y ≠ 0)
    (hyx : y ^ 2 = aeval x G) (hG : AuxNs168 2 G) (hp : p.natDegree ≤ 1) :
    IsPluriform2 1 (regularOff_2 j) (j (aeval x p / y)) := by
  apply loc ℚ K g j hg hs
  intro O hO
  obtain ⟨aux_sym_1531, hD0⟩ := e.leibniz ℚ
  let _ : Algebra K ℚ⸨X⸩ := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ K ℚ⸨X⸩ := ⟨fun r k m => by
    change j (r • k) * m = r • (j k * m)
    rw [AuxNs3968.laurent_alg_hom_eq_lem_5, Algebra.smul_def, map_mul, j.commutes, mul_assoc]⟩
  have hj : ∀ z, algebraMap K ℚ⸨X⸩ z = j z := fun z => rfl
  let D : Derivation ℚ K ℚ⸨X⸩ := aux_sym_1531.compAlgebraMap K
  have hD : ∀ f, D f = LaurentSeries.derivative ℚ (j f) := fun f => hD0 (j f)
  have hsep := (e.reverse ℚ ℚ 2 G hG).1
  obtain ⟨a1, aux_sym_4153, aux_sym_8407, hb1, u, hu, v, aux_sym_6589, -, -, h⟩ := e.fld_1871 ℚ K ℚ⸨X⸩ D O 2 G p 1 x y hO
    (by rw [hG.2.2.1]) (by omega) (of_poly_lem_293 hG.2.1 1) (of_poly_lem_293 hsep 1) hy hyx
  have h' : j (aeval x p / y) = j a1 * LaurentSeries.derivative ℚ (j u) +
      j aux_sym_8407 * LaurentSeries.derivative ℚ (j v) := by
    rw [hD, hD, hD, h_step_30343, laurent_alg_hom_eq_lem_26, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def] at h
    simpa [hj] using h
  rw [h']
  exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨a1, aux_sym_4153, u, hu, rfl⟩)
    (AddSubgroup.subset_closure ⟨aux_sym_8407, hb1, v, aux_sym_6589, rfl⟩)

def derivationDef_40 {L : Type} [Field L] (d : L →+ L) (hd : ∀ a b, d (a * b) = a * d b + b * d a) :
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

lemma subfield_le_of_derivation_aeval_lem {R : ℕ} (h_step_40940 : ∀ (t : ℤ) (L : Type) [Field L] (D : Derivation ℤ L L)
      (O : ValuationSubring L) (x y : L), t % 12 = 1 → y ≠ 0 → y ^ 2 = aeval x (aux_sym_104 t) →
        AuxNs4408 O D x y (R * x / y * D x) ∧ (O.valuation t = 1 → AuxNs4408 O D x y (R / y * D x)))
    {L : Type} [Field L] (d : L →+ L) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (O : ValuationSubring L)
    (t : ℤ) (x y : L) (ht : t % 12 = 1) (hy : y ≠ 0) (hyx : y ^ 2 = aeval x (aux_sym_104 t)) :
    (∃ u ∈ Subfield.closure {x, y}, O.valuation (R * x / y * d x) ≤ O.valuation (d u / u)) ∧
      (O.valuation t = 1 → ∃ u ∈ Subfield.closure {x, y},
        O.valuation (R / y * d x) ≤ O.valuation (d u / u)) :=
  h_step_40940 t L (derivationDef_40 d hd) O x y ht hy hyx

lemma aeval_eq_of_poly_alg_hom_lem_18 {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] (j : K →ₐ[ℚ] L) (x : K)
    (P : ℤ[X]) : j (aeval x P) = aeval (j x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def]
  refine (Polynomial.hom_eval₂ P (algebraMap ℤ K) j.toRingHom x).trans ?_
  congr 1
  exact RingHom.ext_int _ _

lemma of_alg_hom_lem_50 (e : AuxStruct230) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (j : K →ₐ[ℚ] ℚ⸨X⸩)
    (hg : auxDef_11259 ℚ K g) (hs : ∃ s, (j s).order = 1) (x y : K) :
    Subfield.closure {j x, j y} ≤ Subfield.closure (regularOff_2 j : Set ℚ⸨X⸩) := by
  have key : ∀ f : K, j f ∈ Subfield.closure (regularOff_2 j : Set ℚ⸨X⸩) := by
    intro f
    obtain ⟨c, hc0, hc, hcf⟩ := (e.aux_sym_7455 ℚ K g j hg hs).2.2 f
    have h1 : j c ∈ regularOff_2 j := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    have h2 : j (c * f) ∈ regularOff_2 j := Algebra.subset_adjoin ⟨c * f, hcf, rfl⟩
    have e1 : j f = j (c * f) / j c := by
      rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero j).2 hc0)]
    rw [e1]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  rw [Subfield.closure_le]
  rintro z (rfl | rfl)
  · exact key x
  · exact key y

lemma aux_decl_440 (e : AuxStruct230) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (j : K →ₐ[ℚ] ℚ⸨X⸩)
    (hg : auxDef_11259 ℚ K g) (hs : ∃ s, (j s).order = 1) (x y : K) (η : ℚ⸨X⸩)
    (v : AbsoluteValue ℚ ℝ)
    (h : ∀ O : ValuationSubring ℚ⸨X⸩, (∀ a, algebraMap ℚ ℚ⸨X⸩ a ∈ O ↔ v a ≤ 1) →
      ∃ u ∈ Subfield.closure {j x, j y},
        O.valuation η ≤ O.valuation (LaurentSeries.derivative ℚ u / u)) :
    auxDef_13581 1 (regularOff_2 j) η v := by
  intro O hO
  obtain ⟨u, hu, hle⟩ := h O hO
  exact ⟨u, of_alg_hom_lem_50 e j hg hs x y hu, by rwa [pow_one]⟩

lemma aux_lem_219 {O : ValuationSubring ℚ⸨X⸩} {v : AbsoluteValue ℚ ℝ}
    (hO : ∀ q, algebraMap ℚ ℚ⸨X⸩ q ∈ O ↔ v q ≤ 1) {q : ℚ} (hq : q ≠ 0) (h : v q < 1) :
    O.valuation (algebraMap ℚ ℚ⸨X⸩ q) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : O.valuation (algebraMap ℚ ℚ⸨X⸩ q⁻¹) ≤ 1 := by
    rw [map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hc
  have h2 := (hO q⁻¹).1 ((O.valuation_le_one_iff _).1 h1)
  rw [map_inv₀] at h2
  have aux_sym_6589 : 0 < v q := v.pos hq
  have := (inv_le_one₀ aux_sym_6589).1 h2
  linarith

end AuxNs5686

theorem aux_lem_26966 : auxDef_9729 := by
  intro e loc h_step_17280 law two cof n hn a ha b B hF
  obtain ⟨R, h_step_12408, h_step_40940⟩ := e.fld_91
  obtain ⟨c, t₀, hc0, h_step_42243⟩ := e.fld_709
  obtain ⟨aux_sym_1531, hD0⟩ := e.leibniz ℚ
  have hg2 : 2 ≤ 2 * n + 1 - n.gcd 4 := by
    have := Nat.gcd_le_left 4 hn
    omega
  set g := 2 * n + 1 - n.gcd 4 with hg
  set ap := max a 0 with hap
  have h_step_44055 : ap < 1 := max_lt ha one_pos
  have h_step_10395 : 0 ≤ ap := le_max_right _ _
  set K0 : ℝ := Real.log (small g) + Real.log 6 + Real.log n with hK0
  set C0 : ℝ := 5 + Real.log R + Real.log c + Real.log 8 + Real.log n with aux_sym_9176
  have h_step_39353 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hden : 0 < 3 * (1 - ap) * Real.log 13 := by
    have : 0 < 1 - ap := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((C0 + ap * K0 + B) / (3 * (1 - ap) * Real.log 13))
  obtain ⟨s, hsj⟩ : ∃ s : ℕ, s = j₁ + t₀ + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 13 ^ s := ⟨_, rfl⟩
  have h_step_15035 : s < t := by rw [ht]; exact Nat.lt_pow_self (by norm_num)
  have h_step_5425 : 13 ≤ t := by rw [ht]; exact Nat.le_self_pow (by omega) 13
  have aux_sym_9449 : t₀ ≤ t := by omega
  have h_step_15171 : Real.log t = s * Real.log 13 := by rw [ht]; push_cast; rw [Real.log_pow]
  have h_step_34892 : C0 + ap * K0 + B < 3 * (1 - ap) * Real.log t := by
    rw [div_lt_iff₀ hden] at hj₁
    rw [h_step_15171]
    have : (j₁ : ℝ) ≤ s := by rw [hsj]; push_cast; linarith
    nlinarith
  have aux_sym_3024 : ((t : ℕ) : ℤ) % 12 = 1 := by
    have h := Int.ModEq.pow s (show (13 : ℤ) ≡ 1 [ZMOD 12] by decide)
    rw [one_pow] at h
    rw [ht]; push_cast; exact h
  set a' : ℚ := (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)) with ha'
  obtain ⟨-, habs, h_step_3460, h_step_13691⟩ := e.fld_2929 t a' h_step_5425 rfl
  have h_step_19783 : (13 : ℚ) ≤ t := by exact_mod_cast h_step_5425
  have h_step_51665 : a' ≠ 0 := by
    rw [ha']
    exact div_ne_zero (ne_of_gt (by nlinarith)) (ne_of_gt (by nlinarith))
  have h_step_18857 : a' - 1 ≠ 0 := fun h => by rw [h, abs_zero] at h_step_3460; norm_num at h_step_3460
  obtain ⟨K, _, _, x, y, j, aux_sym_1749, hyx, ⟨h_step_30343, hyo, hyc, h_step_51704⟩, aux_sym_8921, hgen, h_step_23599⟩ :=
    cof n t a' hn h_step_5425 rfl
  have hs1 : ∃ s, (j s).order = 1 := ⟨x - algebraMap ℚ K a', by
    rw [map_sub, h_step_30343, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyc
    exact h_step_51704 hyc.symm
  have h_step_43571 : j y ≠ 0 := (map_ne_zero j).2 hy0
  set G : ℚ[X] := (aux_sym_104 (t : ℤ)).map (Int.castRingHom ℚ) with hG
  have h_step_6257 : G = aux_sym_104 (t : ℚ) := by rw [hG, AuxNs5686.aux_eq_lem_3452]; simp
  have h_step_48755 : AuxNs168 2 G := by
    rw [h_step_6257]
    refine (e.fld_930 ℚ (t : ℚ) (by norm_num)).1 ?_
    have h1 : (0 : ℚ) < t := by linarith
    have h2 : (0 : ℚ) < t + 1 := by linarith
    have h3 : (0 : ℚ) < 3 * t - 1 := by linarith
    have h4 : (0 : ℚ) < t - 3 := by linarith
    exact (mul_pos (mul_pos (mul_pos h1 h2) h3) h4).ne'
  have h_step_12455 : y ^ 2 = aeval x G := by
    rw [hyx, hG, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  obtain ⟨hA, h_step_52168⟩ := e.aux_sym_8699 ℚ K g j (by omega) hgen hs1
  have h_step_44910 : (13 : ℤ) ≤ t := by exact_mod_cast h_step_5425
  set M : ℤ := ((t : ℤ) + 1) * (3 * t - 1) * (t - 3) with hM
  have aux_sym_7333 : 0 < M := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have h_step_18671 : 0 < small g := Nat.factorial_pos _
  have h_step_10526 : (n : ℤ) * ((small g : ℤ) * M) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn.ne') (mul_ne_zero (by exact_mod_cast h_step_18671.ne') aux_sym_7333.ne')
  obtain ⟨S, hS, hS0, h_step_49971⟩ := e.aux_sym_4270 ℚ _ h_step_10526
  have hS' : ∀ w ∉ S, AuxNs919 g (regularOff_2 j) w.1 := by
    intro w hw
    obtain ⟨hwn, h_step_12352⟩ := AuxNs5686.eq_of_number_field_place_lem_13 w n _ (hS w hw)
    obtain ⟨aux_sym_4595, h_step_43837⟩ := AuxNs5686.eq_of_number_field_place_lem_13 w (small g) M h_step_12352
    have aux_sym_2075 : 78 ∣ small g := by
      unfold small
      refine Nat.dvd_factorial (by norm_num) ?_
      calc 78 ≤ 10 ^ 4 := by norm_num
        _ ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    obtain ⟨q, hq⟩ : (78 : ℤ) ∣ (small g : ℤ) := by exact_mod_cast aux_sym_2075
    have h_step_27032 := aux_sym_4595
    rw [hq] at aux_sym_4595
    have h_step_45376 := (AuxNs5686.eq_of_number_field_place_lem_13 w 78 q aux_sym_4595).1
    have h_step_40197 := AuxNs5686.eq_of_number_field_place_lem_13 w 6 13 (by norm_num at h_step_45376 ⊢; exact h_step_45376)
    have aux_sym_799 : w (((t : ℕ) : ℤ) : ℚ) = 1 := by
      have h13 := h_step_40197.2
      rw [ht]; push_cast; rw [map_pow]; norm_num at h13; rw [h13, one_pow]
    have h_step_33581 : w (6 * (n : ℚ) * ((t : ℚ) * ((t : ℚ) + 1) * (3 * (t : ℚ) - 1) * ((t : ℚ) - 3)))
        = 1 := by
      have aux_sym_8197 : (6 * (n : ℚ) * ((t : ℚ) * ((t : ℚ) + 1) * (3 * (t : ℚ) - 1) * ((t : ℚ) - 3))) =
          ((6 : ℤ) : ℚ) * ((n : ℤ) : ℚ) * ((((t : ℕ) : ℤ) : ℚ) * ((M : ℤ) : ℚ)) := by
        rw [hM]; push_cast; ring
      rw [aux_sym_8197, map_mul, map_mul, map_mul, h_step_40197.1, hwn, aux_sym_799, h_step_43837]; norm_num
    rw [Int.cast_natCast] at h_step_27032
    exact h_step_52168 w h_step_27032 (h_step_23599 w h_step_33581)
  have h_step_5138 := @hF ℚ ℚ _ _ _ _ (Algebra.id ℚ) (by simp) (regularOff_2 j) S hA hS' 1 one_pos
  set sc : ℚ := (t : ℚ) / (c * n) with aux_sym_9897
  have h_step_39290 : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have h_step_8984 : (0 : ℚ) < n := by exact_mod_cast hn
  have h_step_48665 : sc ≠ 0 := (div_pos (by linarith) (mul_pos h_step_39290 h_step_8984)).ne'
  set p0 : ℚ[X] := C sc * (X - 1) with hp0
  set θ := j (aeval x (C (R : ℚ)) / y) with hθ
  set θ' := j (aeval x (C (R : ℚ) * X) / y) with h_step_23956
  set aux_sym_5940 := j (aeval x p0 / y) with h_step_25833
  have h_step_10715 : θ = algebraMap ℚ ℚ⸨X⸩ R / j y := by
    rw [hθ, map_div₀, aeval_C, AlgHom.commutes]
  have h_step_21824 : θ' = algebraMap ℚ ℚ⸨X⸩ R * j x / j y := by
    rw [h_step_23956, map_div₀, map_mul, aeval_C, aeval_X, map_mul, AlgHom.commutes]
  have h_step_19403 : aux_sym_5940 = algebraMap ℚ ℚ⸨X⸩ sc *
      (algebraMap ℚ ℚ⸨X⸩ (a' - 1) + HahnSeries.single 1 1) / j y := by
    rw [h_step_25833, hp0, map_div₀, map_mul, aeval_C, map_sub, aeval_X, map_one, map_mul,
      AlgHom.commutes, map_sub, map_one, h_step_30343, (algebraMap ℚ ℚ⸨X⸩).map_sub a' 1,
      (algebraMap ℚ ℚ⸨X⸩).map_one]
    ring
  obtain ⟨hR1, h_step_2433, h_step_49090⟩ := AuxNs5686.laurent_alg_hom_ne_zero_lem_2 (q := (R : ℚ)) (by exact_mod_cast h_step_12408)
  obtain ⟨hx1, hx2, hx3⟩ := AuxNs5686.laurent_alg_hom_ne_zero_lem h_step_51665
  obtain ⟨aux_sym_10234, hz2, hz3⟩ := AuxNs5686.laurent_alg_hom_ne_zero_lem h_step_18857
  obtain ⟨h_step_28023, h_step_4906, h_step_29490⟩ := AuxNs5686.laurent_alg_hom_ne_zero_lem_2 h_step_48665
  have h_step_53260 : θ.coeff 0 = R / aux_sym_1749 := by
    rw [h_step_10715, (AuxNs5686.coeff_ne_zero_of_laurent_lem_3 hR1 h_step_43571 h_step_2433 hyo).2.2, h_step_49090, hyc]
  have h_step_36754 : θ'.coeff 0 = R * a' / aux_sym_1749 := by
    obtain ⟨m1, aux_sym_1112, aux_sym_9946⟩ := AuxNs5686.coeff_ne_zero_of_laurent_lem_2 hR1 hx1 h_step_2433 hx2
    rw [h_step_21824, h_step_30343, (AuxNs5686.coeff_ne_zero_of_laurent_lem_3 m1 h_step_43571 aux_sym_1112 hyo).2.2, aux_sym_9946, h_step_49090, hx3, hyc]
  have aux_sym_9547 : aux_sym_5940.coeff 0 = sc * (a' - 1) / aux_sym_1749 := by
    obtain ⟨m1, aux_sym_1112, aux_sym_9946⟩ := AuxNs5686.coeff_ne_zero_of_laurent_lem_2 h_step_28023 aux_sym_10234 h_step_4906 hz2
    rw [h_step_19403, (AuxNs5686.coeff_ne_zero_of_laurent_lem_3 m1 h_step_43571 aux_sym_1112 hyo).2.2, aux_sym_9946, h_step_29490, hz3, hyc]
  have h_step_30733 : aux_sym_5940.coeff 0 ≠ 0 := by
    rw [aux_sym_9547]; exact div_ne_zero (mul_ne_zero h_step_48665 h_step_18857) h_step_51704
  have aux_sym_7039 : ∀ p : ℚ[X], p.natDegree ≤ 1 → IsPluriform2 1 (regularOff_2 j) (j (aeval x p / y)) :=
    fun p hp => AuxNs5686.aeval_of_poly_laurent_lem e loc j hgen hs1 G p x y a' h_step_30343 hy0 h_step_12455 h_step_48755 hp
  have h_step_26769 : ∀ σ : ℚ →+* ℂ, HasUnitMass2 1 (regularOff_2 j) aux_sym_5940 σ := by
    intro σ
    refine h_step_17280 ℚ K g G p0 x y a' aux_sym_1749 j σ hgen ⟨h_step_30343, hyo, hyc, h_step_51704⟩ h_step_12455 ?_
    have hps : p0.map σ = C ((n : ℂ)⁻¹) * (C ((t : ℂ) / c) * (X - 1)) := by
      rw [hp0, aux_sym_9897, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, map_div₀, map_mul, map_natCast, map_natCast, map_natCast,
        ← mul_assoc, ← C_mul]
      congr 2
      ring
    have h_step_22058 : G.map σ = aux_sym_104 (t : ℂ) := by
      rw [h_step_6257, AuxNs5686.aux_eq_lem_3452, map_natCast]
    rw [aux_sym_8921, hps, h_step_22058, law.1 _ _ _ (inv_ne_zero (by exact_mod_cast hn.ne'))]
    have h1 : ‖(n : ℂ)⁻¹‖ₑ = (n : ℝ≥0∞)⁻¹ := by
      rw [enorm_inv (by exact_mod_cast hn.ne'), enorm_eq_nnnorm, Complex.nnnorm_natCast,
        ENNReal.coe_natCast]
    have h2 : (n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)
    calc _ = 4 * aux_sym_127 (C ((t : ℂ) / c) * (X - 1)) (aux_sym_104 (t : ℂ)) *
          ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) ^ 2 := by rw [h1]; push_cast; ring
      _ ≤ 1 := by rw [h2, one_pow, mul_one]; exact h_step_42243 t aux_sym_9449
  let aux_sym_4684 : ℚ⸨X⸩ →+ ℚ⸨X⸩ := (LaurentSeries.derivative ℚ).toAddMonoidHom
  have h_step_12493 : ∀ u v : ℚ⸨X⸩, aux_sym_4684 (u * v) = u * aux_sym_4684 v + v * aux_sym_4684 u := by
    intro u v
    have := aux_sym_1531.leibniz u v
    rw [hD0, hD0, hD0, smul_eq_mul, smul_eq_mul] at this
    exact this
  have h_step_45007 : aux_sym_4684 (j x) = 1 := by rw [h_step_30343]; exact AuxNs5686.laurent_alg_hom_eq_lem_26 a'
  have hint : ∀ v : FinitePlace ℚ, (v a' < 1 → auxDef_13581 1 (regularOff_2 j) θ v.1) ∧
      auxDef_13581 1 (regularOff_2 j) θ' v.1 := by
    intro v
    refine ⟨fun aux_sym_6589 => AuxNs5686.aux_decl_440 e j hgen hs1 x y θ v.1 fun O hO => ?_,
      AuxNs5686.aux_decl_440 e j hgen hs1 x y θ' v.1 fun O hO => ?_⟩
    · have hl := (AuxNs5686.subfield_le_of_derivation_aeval_lem h_step_40940 aux_sym_4684 h_step_12493 O (t : ℤ) (j x) (j y) aux_sym_3024 h_step_43571
        (by rw [← map_pow, hyx, AuxNs5686.aeval_eq_of_poly_alg_hom_lem_18])).2
        (AuxNs5686.aux_sym_7982 O t h_step_5425 a' rfl (AuxNs5686.aux_lem_219 hO h_step_51665 aux_sym_6589))
      rw [h_step_45007, mul_one] at hl
      rw [h_step_10715, map_natCast]
      exact hl
    · have hl := (AuxNs5686.subfield_le_of_derivation_aeval_lem h_step_40940 aux_sym_4684 h_step_12493 O (t : ℤ) (j x) (j y) aux_sym_3024 h_step_43571
        (by rw [← map_pow, hyx, AuxNs5686.aeval_eq_of_poly_alg_hom_lem_18])).1
      rw [h_step_45007, mul_one] at hl
      rw [h_step_21824, map_natCast]
      exact hl
  have hb := two ℚ (regularOff_2 j) (fun _ => aux_sym_5940) θ θ' aux_sym_1749 a' R _ h_step_51704 h_step_12408
    (fun v => ⟨aux_sym_7039 p0 (by rw [hp0]; compute_degree!), h_step_30733, fun σ _ => h_step_26769 σ⟩)
    (aux_sym_7039 _ (by compute_degree!)) (aux_sym_7039 _ (by compute_degree!)) h_step_53260 h_step_36754 hint h_step_5138
  have h_step_20871 : aux_sym_5940.coeff 0 * aux_sym_1749 = sc * (a' - 1) := by rw [aux_sym_9547, div_mul_cancel₀ _ h_step_51704]
  simp only [h_step_20871, Nat.cast_one, one_mul, Module.finrank_self, Rat.numberField_discr,
    Int.cast_one, abs_one, Real.log_one, mul_zero, add_zero, Fintype.sum_unique,
    AuxNs5686.aux_eq_lem_176, Rat.infinitePlace_apply] at hb
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h_step_41314 : (13 : ℝ) ≤ t := by exact_mod_cast h_step_5425
  have h_step_26088 : (0 : ℝ) < t := by linarith only [h_step_41314]
  have h_step_44872 : log⁺ ((|a'| : ℚ) : ℝ) = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [Rat.cast_abs, abs_abs]; exact_mod_cast habs)
  have hlg : Real.log t - (Real.log 8 + Real.log c + Real.log n) ≤
      Real.log ((|sc * (a' - 1)| : ℚ) : ℝ) := by
    have h_step_21241 : ((1 / 8 : ℚ) : ℝ) ≤ ((|a' - 1| : ℚ) : ℝ) := Rat.cast_le.2 h_step_3460
    have hx : (t : ℝ) / (8 * c * n) ≤ ((|sc * (a' - 1)| : ℚ) : ℝ) := by
      rw [show (|sc * (a' - 1)| : ℚ) = sc * |a' - 1| by
        rw [abs_mul, abs_of_pos (by rw [aux_sym_9897]; positivity : (0 : ℚ) < sc)]]
      push_cast at h_step_21241 ⊢
      rw [aux_sym_9897]
      push_cast
      calc (t : ℝ) / (8 * c * n) = t / (c * n) * (1 / 8) := by field_simp
        _ ≤ t / (c * n) * |(a' : ℝ) - 1| := by gcongr
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_div h_step_26088.ne' (by positivity), Real.log_mul (by positivity) hnR.ne',
      Real.log_mul (by norm_num) hc.ne'] at this
  have h_step_2664 : (0 : ℝ) < small g := by exact_mod_cast h_step_18671
  obtain ⟨h_step_29550, h_step_29288⟩ := AuxNs5686.log_le_lem_32 h_step_41314
  have hnn : (((n : ℤ) * ((small g : ℤ) * M) : ℤ) : ℝ) =
      (n : ℝ) * ((small g : ℝ) * (((t : ℝ) + 1) * (3 * t - 1) * (t - 3))) := by
    rw [hM]; push_cast; ring
  have hps : primeSum_2 (S : Set (FinitePlace ℚ)) ≤ K0 + 3 * Real.log t := by
    have h := h_step_49971
    rw [Module.finrank_self, Nat.cast_one, one_mul, hnn,
      abs_of_pos (mul_pos hnR (mul_pos h_step_2664 h_step_29550)), Real.log_mul hnR.ne' (mul_pos h_step_2664 h_step_29550).ne',
      Real.log_mul h_step_2664.ne' h_step_29550.ne'] at h
    rw [hK0]; linarith only [h, h_step_29288]
  rw [h_step_44872, sub_zero] at hb
  exact AuxNs5686.aux_lem_358 hap hS0 hps h_step_34892
    (by linarith only [hb, h_step_13691, hlg, aux_sym_9176])

end aux_sym_5167.aux_sym_7962.AuxNs1254
