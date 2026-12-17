import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs2193

lemma aux_le_lem_6229 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := fun x : F => w x) (by simp) (by simp) (by simp)
    (fun x y => w.add_le x y)

lemma aux_eq_lem_14335 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (N s : ℤ)
    (h : w ((N * s : ℤ) : F) = 1) : w (N : F) = 1 ∧ w (s : F) = 1 := by
  have h1 := aux_le_lem_6229 w N
  have h2 := aux_le_lem_6229 w s
  have h0 : 0 ≤ w (N : F) := apply_nonneg w _
  have h_step_51736 : 0 ≤ w (s : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma aux_decl_321 {g : ℕ} {G : ℤ[X]} {N : ℤ} (hG : aux_decl_507 g G N) (κ : Type) [Field κ] (ρ : ℤ →+* κ)
    (h : ρ N ≠ 0) : (G.map ρ).Separable := by
  obtain rfl : ρ = Int.castRingHom κ := RingHom.ext_int _ _
  exact (hG κ (by simpa using h)).2.1

lemma of_poly_ring_hom_lem_21 (rev : polyDef) {g : ℕ} {G : ℤ[X]} {N : ℤ} (hG : aux_decl_507 g G N) (κ : Type)
    [Field κ] (ρ : ℤ →+* κ) (h : ρ N ≠ 0) : ((reflect (2 * g + 2) G).map ρ).Separable := by
  obtain rfl : ρ = Int.castRingHom κ := RingHom.ext_int _ _
  rw [← reflect_map]
  exact (rev κ κ g _ (hG κ (by simpa using h))).1

lemma of_poly_lem_143 {G : ℤ[X]} {R : ℤ} (h : AuxNs3129 R G) (S : ℤ) : AuxNs3129 (R * S) G := by
  unfold AuxNs3129
  rw [C_mul]
  exact Ideal.mul_mem_right _ _ h

lemma of_derivation_subfield_lem_2 {L : Type} [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L)
    (x y η a b u v : L) (ha : a ∈ O) (hb : b ∈ O) (hu : u ∈ O) (aux_sym_6589 : v ∈ O)
    (hu' : u ∈ Subfield.closure {x, y}) (hv' : v ∈ Subfield.closure {x, y})
    (h : η = a * D u + b * D v) : AuxNs4408 O D x y η := by
  have key : ∀ w ∈ O, O.valuation (D w) ≤ O.valuation (D w / w) := by
    intro w hw
    by_cases h0 : w = 0
    · subst h0; simp
    · have e : D w = D w / w * w := by field_simp
      calc O.valuation (D w) = O.valuation (D w / w) * O.valuation w := by
            conv_lhs => rw [e]
            exact map_mul _ _ _
        _ ≤ O.valuation (D w / w) :=
            mul_le_of_le_one_right' ((O.valuation_le_one_iff w).mpr hw)
  have hA : O.valuation (a * D u) ≤ O.valuation (D u) := by
    rw [map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff a).mpr ha)
  have hB : O.valuation (b * D v) ≤ O.valuation (D v) := by
    rw [map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff b).mpr hb)
  have hη : O.valuation η ≤ max (O.valuation (D u)) (O.valuation (D v)) := by
    rw [h]
    exact (Valuation.map_add _ _ _).trans (max_le_max hA hB)
  rcases le_total (O.valuation (D u)) (O.valuation (D v)) with huv | huv
  · exact ⟨v, hv', hη.trans ((max_eq_right huv).le.trans (key v aux_sym_6589))⟩
  · exact ⟨u, hu', hη.trans ((max_eq_left huv).le.trans (key u hu))⟩

lemma aux_sym_6468 (res : derivationPolyAlgHomDef_3) {g : ℕ} {G : ℤ[X]} {R : ℕ} (aux_sym_8921 : G.natDegree ≤ 2 * g + 2)
    (hK : AuxNs3129 (R : ℤ) G) (hK' : AuxNs3129 (R : ℤ) (reflect (2 * g + 2) G)) (p : ℤ[X])
    (hp : p.natDegree + 1 ≤ g) (L : Type) [Field L] (D : Derivation ℤ L L)
    (O : ValuationSubring L) (x y : L) (hy : y ≠ 0) (hxy : y ^ 2 = aeval x G) :
    AuxNs4408 O D x y ((R : L) * aeval x p / y * D x) := by
  obtain ⟨a, ha, b, hb, u, hu, v, aux_sym_6589, hu', hv', h⟩ := res ℤ L L D O g G p R x y
    (fun c => by simp) aux_sym_8921 hp hK hK' hy hxy
  refine of_derivation_subfield_lem_2 D O x y _ a b u v ha hb hu aux_sym_6589 hu' hv' ?_
  simpa [smul_eq_mul] using h

end AuxNs2193

theorem AuxNs2193 : auxDef_8936 := by
  intro rev aux_sym_6549 res fin aux_sym_3273 low e r G N α β B hN hG hF
  have h_step_3798 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have aux_sym_8921 : G.natDegree ≤ 2 * (e + 1) + 2 := by
    have := (hG ℚ h_step_3798).2.2.1
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _)] at this
    omega
  obtain ⟨e1, h1⟩ := aux_sym_6549 ℤ G N (fun κ _ ρ h => AuxNs2193.aux_decl_321 hG κ ρ h)
  obtain ⟨e2, h2⟩ := aux_sym_6549 ℤ (reflect (2 * (e + 1) + 2) G) N
    (fun κ _ ρ h => AuxNs2193.of_poly_ring_hom_lem_21 rev hG κ ρ h)
  set E := 2 * (e1 + e2) with hE
  set R : ℕ := (N ^ E).natAbs with h_step_40938
  have h_step_42381 : ((R : ℕ) : ℤ) = N ^ E :=
    Int.natAbs_of_nonneg (Even.pow_nonneg ⟨e1 + e2, by omega⟩ N)
  have h_step_12408 : R ≠ 0 := by rw [h_step_40938]; exact Int.natAbs_ne_zero.mpr (pow_ne_zero _ hN)
  have hK : AuxNs3129 (R : ℤ) G := by
    rw [h_step_42381, ← pow_mul_pow_sub N (show e1 ≤ E by omega)]
    exact AuxNs2193.of_poly_lem_143 h1 _
  have hK' : AuxNs3129 (R : ℤ) (reflect (2 * (e + 1) + 2) G) := by
    rw [h_step_42381, ← pow_mul_pow_sub N (show e2 ≤ E by omega)]
    exact AuxNs2193.of_poly_lem_143 h2 _
  have aux_sym_1388 := hG ℂ (Int.cast_ne_zero.mpr hN)
  obtain ⟨c, ⟨hc1, aux_sym_514⟩, hc0⟩ := (((fin (e + 1) _ 1 aux_sym_1388 (by simp)).and
    (fin (e + 1) _ (X ^ e) aux_sym_1388 (by simp))).and (Filter.eventually_ge_atTop 1)).exists
  set n : ℤ := N * (small (e + 1) : ℤ) with h_step_51294
  have hn : n ≠ 0 := mul_ne_zero hN (by simp [small, Nat.factorial_ne_zero])
  refine ⟨r * Real.log R + r * Real.log c + |α| * (r * Real.log |(n : ℝ)|) + B, ?_⟩
  intro F _ _ a b hr hb hab
  classical
  let aux_sym_2167 : InfinitePlace F → F[X] := fun v =>
    if 1 ≤ v a then C (c : F)⁻¹ * X ^ e else C (c : F)⁻¹
  have hcF : (c : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcR : ((c : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hp : ∀ v, (aux_sym_2167 v).natDegree ≤ e ∧ (aux_sym_2167 v).eval a ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v →
      4 * aux_sym_127 ((aux_sym_2167 v).map σ) (G.map (Int.castRingHom ℂ)) ≤ 1 := by
    intro v
    by_cases aux_sym_6589 : 1 ≤ v a
    · have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at aux_sym_6589; linarith
      simp only [aux_sym_2167, aux_sym_6589, ↓reduceIte]
      refine ⟨natDegree_C_mul_X_pow_le _ _, by simp [hcF, ha0], fun σ _ => ?_⟩
      simpa [Polynomial.map_mul, map_inv₀] using aux_sym_514
    · simp only [aux_sym_2167, aux_sym_6589, ↓reduceIte]
      refine ⟨by simp, by simp [hcF], fun σ _ => ?_⟩
      simpa [map_inv₀] using hc1
  obtain ⟨A, hA, h_step_52168, hle⟩ := low F e R G N a b aux_sym_2167 hN h_step_12408 hG hb hab hp
    (fun L _ _ D O x y hy hxy =>
      ⟨by simpa using AuxNs2193.aux_sym_6468 res aux_sym_8921 hK hK' (X ^ e) (by simp) L D O x y hy hxy,
        fun _ => by
          simpa using AuxNs2193.aux_sym_6468 res aux_sym_8921 hK hK' 1 (by simp) L D O x y hy hxy⟩)
  obtain ⟨S, hS, hS0, hS1⟩ := aux_sym_3273 F n hn
  have h_step_34552 : ∀ w ∉ S, AuxNs919 (e + 1) A w.1 := by
    intro w hw
    have := AuxNs2193.aux_eq_lem_14335 w N (small (e + 1)) (hS w hw)
    exact h_step_52168 w this.1 (by exact_mod_cast this.2)
  have h_step_7688 := hle _ (hF F F hr A S hA h_step_34552 1 one_pos)
  have h_step_12338 : ∀ v : InfinitePlace F,
      Real.log (v ((aux_sym_2167 v).eval a)) - e * log⁺ (v a) = -Real.log c := by
    intro v
    by_cases aux_sym_6589 : 1 ≤ v a
    · have hva : v a ≠ 0 := by positivity
      simp only [aux_sym_2167, aux_sym_6589, ↓reduceIte, eval_mul, eval_C, eval_pow, eval_X, map_mul, map_inv₀, map_pow,
        InfinitePlace.map_natCast]
      rw [Real.log_mul hcR (pow_ne_zero _ hva), Real.log_inv, Real.log_pow,
        Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact aux_sym_6589)]
      ring
    · simp only [aux_sym_2167, aux_sym_6589, ↓reduceIte, eval_C, map_inv₀, InfinitePlace.map_natCast, Real.log_inv]
      rw [(Real.posLog_eq_zero_iff _).mpr
        (by rw [abs_of_nonneg (apply_nonneg v a)]; linarith [not_le.mp aux_sym_6589])]
      ring
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((aux_sym_2167 v).eval a)) -
      e * log⁺ (v a)) = -(finrank ℚ F * Real.log c) := by
    calc _ = ∑ v : InfinitePlace F, (v.mult : ℝ) * (-Real.log c) :=
          Finset.sum_congr rfl fun v _ => by rw [h_step_12338 v]
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]; ring
  rw [hsum, Module.finrank_self] at h_step_7688
  have hd : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h_step_35672 : 0 ≤ Real.log R := Real.log_natCast_nonneg _
  have hlc : 0 ≤ Real.log c := Real.log_natCast_nonneg _
  have hln : 0 ≤ Real.log |(n : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs hn)
  have h_step_2338 : α * primeSum_2 (S : Set (FinitePlace F)) ≤ |α| * (r * Real.log |(n : ℝ)|) :=
    calc α * primeSum_2 (S : Set (FinitePlace F))
        ≤ |α| * primeSum_2 (S : Set (FinitePlace F)) :=
          mul_le_mul_of_nonneg_right (le_abs_self α) hS0
      _ ≤ |α| * (finrank ℚ F * Real.log |(n : ℝ)|) :=
          mul_le_mul_of_nonneg_left hS1 (abs_nonneg α)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hln) (abs_nonneg α)
  have h1 : (finrank ℚ F : ℝ) * Real.log R ≤ r * Real.log R := mul_le_mul_of_nonneg_right hd h_step_35672
  have h2 : (finrank ℚ F : ℝ) * Real.log c ≤ r * Real.log c := mul_le_mul_of_nonneg_right hd hlc
  push_cast at h_step_7688
  linarith

end aux_sym_5167.aux_sym_7962.AuxNs1254
