module

public import Proofs.PolynomialRings.SchemeSettingMvpolyPolySupp
public import Proofs.ArtinGalois.PolynomialRingsNs210ExtendInj8
public import Proofs.PolynomialRings.PolynomialRingsNs210PolynomialRingsEq

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting

open PolynomialRingsNs210

open MvPolynomial Encodable Arithmetic2.V.EffectiveForm

def mvpolyPolyCoeffDef_34 {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ)
    (v : (j : Fin J) → Fin (f j) → K × K) (d : ℕ) : K :=
  if hj : d / (2 * G) < J then
    if hk : d % (2 * G) / 2 < f ⟨d / (2 * G), hj⟩ then
      if d % 2 = 0 then (v ⟨_, hj⟩ ⟨_, hk⟩).1 else (v ⟨_, hj⟩ ⟨_, hk⟩).2
    else 1
  else 1

lemma polynomial_rings_eq_zero_lem_16 {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ)
    (v : (j : Fin J) → Fin (f j) → K × K) (d j : ℕ) (hj : j < J) (k : ℕ) (hk : k < f ⟨j, hj⟩)
    (h1 : d / (2 * G) = j) (h2 : d % (2 * G) / 2 = k) :
    mvpolyPolyCoeffDef_34 G J f v d = if d % 2 = 0 then (v ⟨j, hj⟩ ⟨k, hk⟩).1 else (v ⟨j, hj⟩ ⟨k, hk⟩).2 := by
  subst h1 h2
  simp only [mvpolyPolyCoeffDef_34, hj, hk, dite_true]

lemma polynomial_rings_eq_lem_5320 {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ) (hf : ∀ j, f j ≤ G)
    (v : (j : Fin J) → Fin (f j) → K × K) (j : Fin J) (k : Fin (f j)) :
    mvpolyPolyCoeffDef_34 G J f v (2 * G * j + 2 * k) = (v j k).1 ∧
      mvpolyPolyCoeffDef_34 G J f v (2 * G * j + 2 * k + 1) = (v j k).2 := by
  have hk : (k : ℕ) < G := lt_of_lt_of_le k.2 (hf j)
  have hG : 0 < 2 * G := by omega
  have hd : ∀ e < 2, (2 * G * j + (2 * k + e)) / (2 * G) = j ∧
      (2 * G * j + (2 * k + e)) % (2 * G) / 2 = k ∧ (2 * G * j + (2 * k + e)) % 2 = e := by
    intro e he
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hG, Nat.div_eq_of_lt (by omega), zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.add_comm, mul_assoc, Nat.add_mul_mod_self_left]
      omega
  obtain ⟨matrix_linear_le_lem_662, h_ne_hyp_266, h_ne_zero_hyp_410⟩ := hd 0 (by norm_num)
  obtain ⟨h_step_hyp_13094, h12, h13⟩ := hd 1 (by norm_num)
  rw [Nat.add_zero] at matrix_linear_le_lem_662 h_ne_hyp_266 h_ne_zero_hyp_410
  rw [← Nat.add_assoc] at h_step_hyp_13094 h12 h13
  constructor
  · rw [polynomial_rings_eq_zero_lem_16 G J f v _ j j.2 k k.2 matrix_linear_le_lem_662 h_ne_hyp_266]
    simp [h_ne_zero_hyp_410]
  · rw [polynomial_rings_eq_zero_lem_16 G J f v _ j j.2 k k.2 h_step_hyp_13094 h12]
    simp [h13]

lemma tensor_liouville_le_lem_154 {G J j m : ℕ} (hj : j < J) (hm : m ≤ G) : 2 * G * j + 2 * m ≤ 2 * G * J := by
  have h := Nat.mul_le_mul_left (2 * G) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at h
  omega

lemma polynomial_rings_mem_lem_76 {α β : Type} (p : β → α → Bool) (Q : β → Prop) (l : List α)
    (h : ∀ x ∈ l, ∃ y, p y x = true ∧ Q y) :
    ∃ artinGaloisDef_1116 : List β, artinGaloisDef_1116.length = l.length ∧ (artinGaloisDef_1116.zip l).all (fun q => p q.1 q.2) = true ∧
      ∀ y ∈ artinGaloisDef_1116, Q y := by
  induction l with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨y, hy, hQ⟩ := h x List.mem_cons_self
    obtain ⟨artinGaloisDef_1116, hlen, core_arithmetic_eq_lem_7230, hQs⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    refine ⟨y :: artinGaloisDef_1116, by simp [hlen], by simp [hy, core_arithmetic_eq_lem_7230], ?_⟩
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hQ
    · exact hQs z hz

lemma polynomial_rings_prop_lem_86 (hL : IsMvpolyPolyDerivIffPred) {K : Type} [Field K] [CharZero K] (a B : ℕ)
    (ζ : ℕ → K) (MatrixLinearNs748 : List (List ℕ)) (h_step_hyp_15194 : a ≤ B)
    (hpos : ∀ (i : ℕ) (hi : i < MatrixLinearNs748.length), ∀ m ∈ MatrixLinearNs748[i], a ≤ m ∧ m < B ∧ ζ m ≠ 0)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ (i : ℕ) (hi : i < MatrixLinearNs748.length), ∀ m ∈ MatrixLinearNs748[i], (ζ m)⁻¹ ∈ O) :
    ∀ ch ∈ MatrixLinearNs748.sections, ∃ c : SearchProcedure × SearchProcedure,
      (c.1.polynomialRingsDef_24 a && c.2.IsAbsLtPred28 a ch && c.2.all fun m => m.2.any (a ≤ ·)) = true ∧
        mvpolyPolyDef_154 (c.1.core_arithmetic_prop_lem_12 c.2) ∈ supported ℤ (Set.Iio B) ∧
          aeval ζ (mvpolyPolyDef_154 (c.1.core_arithmetic_prop_lem_12 c.2)) = 0 := by
  intro ch hch
  have hF := List.mem_sections.1 hch
  have hlen : ch.length = MatrixLinearNs748.length := hF.length_eq
  have hmem : ∀ (i : ℕ) (hi : i < ch.length), ch[i] ∈ MatrixLinearNs748[i] := fun i hi => by
    simpa using hF.get hi (by omega)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ i ∈ ch, a ≤ i ∧ i < B := by
    intro i hi
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hi
    obtain ⟨h1, h2, -⟩ := hpos i' (by omega) _ (hmem i' hi')
    exact ⟨h1, h2⟩
  have hcov' : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ j : Fin ch.length, (ζ ch[j])⁻¹ ∈ O := by
    intro O hO
    obtain ⟨i, hi, h⟩ := hcov O hO
    exact ⟨⟨i, by omega⟩, h _ (hmem i (by omega))⟩
  have hxz : ∀ j : Fin ch.length, (ζ ch[j])⁻¹ * ζ ch[j] = 1 := fun j =>
    inv_mul_cancel₀ (hpos j (by omega) _ (hmem j j.2)).2.2
  obtain ⟨e, P, he, h_val_hyp_196, h_step_hyp_1450, hsupp, zmodDef_48⟩ :=
    supp_le_lem_48 hL a B ζ ch supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_15194 (fun j => (ζ ch[j])⁻¹) hxz hcov'
  exact ⟨(e, P), by simp [he, h_val_hyp_196, h_step_hyp_1450], hsupp, zmodDef_48⟩

theorem polynomial_rings_exists_lem_360 : IsPolynomialRingsEqPred834 := by
  intro hL K _ _ a n ξ W hWs h_prod_ne_zero_hyp_6 det_exists_lem_30 h_eq_hyp_7502 J A hA
  classical
  have schemes_curves_eq_lem_3492 : ∀ j, ∃ C' : SchemesCurvesNs632 (fun i : Fin a => ξ i) n, ArtinGaloisExtendNs (A j) C' ∧
      ∀ t : Fin (a + n + 1), ∃ i j k, C'.x j * ξ t = C'.x i - C'.x k :=
    fun j => artin_galois_exists_lem_526 (A j) (fun t : Fin (a + n + 1) => ξ t)
  choose C h_step_hyp_2138 h_step_hyp_59966 using schemes_curves_eq_lem_3492
  set G := Finset.univ.sup fun j => n + (C j).s with h_step_hyp_17858
  have hG : ∀ j, n + (C j).s ≤ G := fun j =>
    Finset.le_sup (f := fun j => n + (C j).s) (Finset.mem_univ j)
  set L := 2 * G * J with h_log_abs_hyp_20
  set v : (j : Fin J) → Fin (n + (C j).s) → K × K := fun j k =>
    ((C j).x (finSumFinEquiv.symm k), ((C j).x (finSumFinEquiv.symm k))⁻¹) with core_arithmetic_eq_lem_15176
  set κ : ℕ → K := mvpolyPolyCoeffDef_34 G J (fun j => n + (C j).s) v with hκ
  set ζ : ℕ → K := fun t => if t ≤ a + n then ξ t else κ (t - (a + n + 1)) with hζ
  have h_le_hyp_5818 : ∀ t ≤ a + n, ζ t = ξ t := fun t ht => by simp [hζ, ht]
  have h_step_hyp_38334 : ∀ d, ζ (a + n + 1 + d) = κ d := fun d => by
    have h : ¬ a + n + 1 + d ≤ a + n := by omega
    simp only [hζ, h, ite_false]
    congr 1
    omega
  have h_step_hyp_48690 : ∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ζ f = aeval ξ f := fun f hf =>
    polynomial_rings_eq_of_mvpoly_poly_lem_106 ζ ξ (fun t ht => h_le_hyp_5818 t (by simp only [Set.mem_Iio] at ht; omega))
      f hf
  have h_mem_hyp_2808 : ∀ f ∈ supported ℤ (Set.Iio (a + n)), aeval ζ f = aeval ξ f := fun f hf =>
    h_step_hyp_48690 f (supported_mono (Set.Iio_subset_Iio (Nat.le_succ _)) hf)
  have h_eq_hyp_5580 : ∀ (j : Fin J) (k : Fin (n + (C j).s)),
      ζ (a + n + 1 + 2 * G * j + 2 * k) = (C j).x (finSumFinEquiv.symm k) ∧
        ζ (a + n + 1 + 2 * G * j + 2 * k + 1) = ((C j).x (finSumFinEquiv.symm k))⁻¹ := by
    intro j k
    obtain ⟨h1, h2⟩ := polynomial_rings_eq_lem_5320 G J (fun j => n + (C j).s) hG v j k
    have e1 : a + n + 1 + 2 * G * j + 2 * k = a + n + 1 + (2 * G * j + 2 * k) := by ring
    have e2 : a + n + 1 + 2 * G * j + 2 * k + 1 = a + n + 1 + (2 * G * j + 2 * k + 1) := by ring
    rw [e2, e1, h_step_hyp_38334, h_step_hyp_38334]
    exact ⟨h1, h2⟩
  obtain ⟨coreArithmeticDef_1054, h_step_hyp_42952, h_step_hyp_56948⟩ := artin_galois_eq_of_mvpoly_poly_lem_318 hL W (a + n + 1) [] fun i hi =>
    Or.inl (by simpa using mem_supported.1 hWs hi)
  choose D p hD hp h_ne_zero_hyp_490 h_step_hyp_15138 using h_eq_hyp_7502
  set fr : List (SearchProcedure × SearchProcedure) :=
    List.ofFn fun d : Fin L => (mvpolyPolyMvpolyDef_130 hL (D (κ d)), mvpolyPolyMvpolyDef_130 hL (p (κ d))) with hfr
  have h_step_hyp_58998 : fr.length = L := List.length_ofFn
  have h_step_hyp_60754 : ∀ d : Fin fr.length, fr[d] = (mvpolyPolyMvpolyDef_130 hL (D (κ d)), mvpolyPolyMvpolyDef_130 hL (p (κ d))) :=
    fun d => by simp [hfr]
  have h_step_hyp_62316 : ∀ d : Fin fr.length, mvpolyPolyDef_154 fr[d].1 = D (κ d) := fun d => by
    rw [h_step_hyp_60754, polynomial_rings_eq_of_mvpoly_poly_lem_384]
  have h_step_hyp_17024 : ∀ d : Fin fr.length, mvpolyPolyDef_154 fr[d].2 = p (κ d) := fun d => by
    rw [h_step_hyp_60754, polynomial_rings_eq_of_mvpoly_poly_lem_384]
  have hD' : ∀ d : Fin fr.length, mvpolyPolyDef_154 fr[d].1 ∈ supported ℤ (Set.Iio (a + n)) := fun d => by
    rw [h_step_hyp_62316]; exact hD _
  have hp' : ∀ d : Fin fr.length, mvpolyPolyDef_154 fr[d].2 ∈ supported ℤ (Set.Iio (a + n + 1)) :=
    fun d => by rw [h_step_hyp_17024]; exact hp _
  have h_step_hyp_21540 : ∀ d : Fin fr.length, aeval ζ (mvpolyPolyDef_154 fr[d].1) ≠ 0 := fun d => by
    rw [h_step_hyp_62316, h_mem_hyp_2808 _ (hD _)]; exact h_ne_zero_hyp_490 _
  have h_step_hyp_37762 : ∀ d : Fin fr.length,
      aeval ζ (mvpolyPolyDef_154 fr[d].1) * ζ (a + n + 1 + d) = aeval ζ (mvpolyPolyDef_154 fr[d].2) := fun d => by
    rw [h_step_hyp_62316, h_step_hyp_17024, h_mem_hyp_2808 _ (hD _), h_step_hyp_48690 _ (hp _), h_step_hyp_38334]
    exact h_step_hyp_15138 _
  have h_le_hyp_708 : aeval ζ (mvpolyPolyDef_154 coreArithmeticDef_1054) = 0 := by rw [h_step_hyp_42952, h_step_hyp_48690 _ hWs]; exact h_prod_ne_zero_hyp_6
  have h_step_hyp_48420 : ∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ζ f = 0 → mvpolyPolyDef_154 coreArithmeticDef_1054 ∣ f :=
    fun f hf h0 => by rw [h_step_hyp_42952]; exact det_exists_lem_30 f hf (by rw [← h_step_hyp_48690 f hf]; exact h0)
  have hy : ∀ i : Fin a, ζ i = (fun i : Fin a => ξ i) i := fun i => h_le_hyp_5818 i (by omega)
  have h_step_hyp_260 : ∀ j : Fin J, ∃ CC : PolynomialRingsNs1598, CC.complex_analytic_eq_lem_98 = (List.finRange (n + (C j).s)).map
        (fun k : Fin (n + (C j).s) => a + n + 1 + 2 * G * j + 2 * (k : ℕ)) ∧
      CC.combinatoricsGraphDef a (a + n) = true ∧ ∀ q ∈ CC.polynomialRingsDef_1160,
        mvpolyPolyDef_154 q ∈ supported ℤ (Set.Iio (a + n + 1 + 2 * G * j + 2 * (n + (C j).s))) ∧
          aeval ζ (mvpolyPolyDef_154 q) = 0 := by
    intro j
    refine polynomial_rings_eq_lem_5118 hL a n (a + n + 1 + 2 * G * j) ζ _ hy (C j) (by omega) ?_ ?_ ?_
    · intro i
      rw [polynomial_rings_eq_lem_6880]
      have := (h_eq_hyp_5580 j (finSumFinEquiv i)).1
      rwa [Equiv.symm_apply_apply] at this
    · intro i
      rw [polynomial_rings_eq_lem_6880]
      have := (h_eq_hyp_5580 j (finSumFinEquiv i)).2
      rwa [Equiv.symm_apply_apply] at this
    · intro t
      rw [h_le_hyp_5818 t (by omega)]
      exact h_step_hyp_59966 j t
  choose CC h_step_hyp_39200 h_step_hyp_2210 h_step_hyp_1234 using h_step_hyp_260
  set MatrixLinearNs748 : List (List ℕ) := (List.ofFn CC).map fun C => C.complex_analytic_eq_lem_98.map (· + 1) with h_ne_zero_hyp_538
  have h_step_hyp_39850 : MatrixLinearNs748.length = J := by simp [h_ne_zero_hyp_538]
  have h_step_hyp_7162 : ∀ (i : ℕ) (hi : i < MatrixLinearNs748.length), ∀ m ∈ MatrixLinearNs748[i],
      ∃ k : Fin (n + (C ⟨i, h_step_hyp_39850 ▸ hi⟩).s), m = a + n + 1 + 2 * G * i + 2 * k + 1 := by
    intro i hi m hm
    simp only [h_ne_zero_hyp_538, List.getElem_map, List.getElem_ofFn, h_step_hyp_39200, List.map_map, List.mem_map,
      List.mem_finRange, true_and, Function.comp_apply] at hm
    obtain ⟨k, rfl⟩ := hm
    exact ⟨k, rfl⟩
  have h_step_hyp_37540 : ∀ (i : ℕ) (hi : i < MatrixLinearNs748.length), ∀ m ∈ MatrixLinearNs748[i],
      a ≤ m ∧ m < a + n + 1 + fr.length ∧ ζ m ≠ 0 := by
    intro i hi m hm
    obtain ⟨k, rfl⟩ := h_step_hyp_7162 i hi m hm
    have h1 := tensor_liouville_le_lem_154 (G := G) (h_step_hyp_39850 ▸ hi) (hG ⟨i, h_step_hyp_39850 ▸ hi⟩)
    have h2 := k.2
    have h3 := (h_eq_hyp_5580 ⟨i, h_step_hyp_39850 ▸ hi⟩ k).2
    refine ⟨by omega, by rw [h_step_hyp_58998]; omega, ?_⟩
    rw [h3]
    exact inv_ne_zero ((C _).ne _)
  have h_step_hyp_19192 : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ (i : ℕ) (hi : i < MatrixLinearNs748.length), ∀ m ∈ MatrixLinearNs748[i], (ζ m)⁻¹ ∈ O := by
    intro O hO
    have h_eq_hyp_4800 : ∀ c ∈ gen (fun i : Fin a => ξ i), c ∈ O := by
      have : (fun i : Fin a => ζ i) = fun i : Fin a => ξ i := funext hy
      rwa [this] at hO
    obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := hA O h_eq_hyp_4800
    have hC := (h_step_hyp_2138 ideal_zmod_eventually_lem).2 O h_eq_hyp_4800 hj0
    refine ⟨ideal_zmod_eventually_lem, by omega, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := h_step_hyp_7162 ideal_zmod_eventually_lem (by omega) m hm
    rw [(h_eq_hyp_5580 ⟨ideal_zmod_eventually_lem, by omega⟩ k).2, inv_inv]
    exact hC _
  have h_step_hyp_49644 := polynomial_rings_prop_lem_86 hL a (a + n + 1 + fr.length) ζ MatrixLinearNs748 (by omega) h_step_hyp_37540 h_step_hyp_19192
  obtain ⟨core_arithmetic_eq_lem_16508, h_step_hyp_20310, h_step_hyp_51038, h_step_hyp_28342⟩ := polynomial_rings_mem_lem_76
    (fun (c : SearchProcedure × SearchProcedure) (ch : List ℕ) =>
      c.1.polynomialRingsDef_24 a && c.2.IsAbsLtPred28 a ch && c.2.all fun m => m.2.any (a ≤ ·))
    (fun c => mvpolyPolyDef_154 (c.1.core_arithmetic_prop_lem_12 c.2) ∈ supported ℤ (Set.Iio (a + n + 1 + fr.length)) ∧
      aeval ζ (mvpolyPolyDef_154 (c.1.core_arithmetic_prop_lem_12 c.2)) = 0) MatrixLinearNs748.sections h_step_hyp_49644
  have h_mem_hyp_2960 : ∀ q ∈ PolynomialRingsNs1712.polynomialRingsDef_1160 (coreArithmeticDef_1054, fr, List.ofFn CC, core_arithmetic_eq_lem_16508, []),
      mvpolyPolyDef_154 q ∈ supported ℤ (Set.Iio (a + n + 1 + fr.length)) ∧ aeval ζ (mvpolyPolyDef_154 q) = 0 := by
    intro q hq
    simp only [PolynomialRingsNs1712.polynomialRingsDef_1160, List.mem_append, List.mem_flatMap, List.mem_ofFn,
      List.mem_map] at hq
    rcases hq with ⟨h_step_hyp_40846, ⟨j, rfl⟩, h_ne_zero_hyp_424⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨h1, h2⟩ := h_step_hyp_1234 j q h_ne_zero_hyp_424
      refine ⟨supported_mono (Set.Iio_subset_Iio ?_) h1, h2⟩
      have := tensor_liouville_le_lem_154 (G := G) j.2 (hG j)
      rw [h_step_hyp_58998]
      omega
    · exact h_step_hyp_28342 c hc
  obtain ⟨h_step_hyp_50584, h_step_hyp_50818, h_step_hyp_60856⟩ := polynomial_rings_eq_of_abs_lem_6
    (fun (cert : SearchProcedure × List SearchProcedure) q => cert.1.polynomialRingsDef_24 (a + n) &&
      ((cert.1.mul q).core_arithmetic_prop_lem_12
        (SearchProcedure.sum_eq_lem_42 cert.2 (PolynomialRingsNs1712.equations (coreArithmeticDef_1054, fr, [], [], []) (a + n)))).polynomialRingsDef_22)
    (PolynomialRingsNs1712.polynomialRingsDef_1160 (coreArithmeticDef_1054, fr, List.ofFn CC, core_arithmetic_eq_lem_16508, [])) fun q hq => by
      obtain ⟨h1, h2⟩ := h_mem_hyp_2960 q hq
      obtain ⟨cert, hc1, norm_le_lem_26⟩ := polynomial_rings_prop_of_supp_lem_2 hL (a + n) ζ coreArithmeticDef_1054 fr hD' hp' h_step_hyp_21540 h_le_hyp_708 h_step_hyp_37762 h_step_hyp_48420
        q h1 h2
      exact ⟨cert, by simp [hc1, norm_le_lem_26]⟩
  refine ⟨(coreArithmeticDef_1054, fr, List.ofFn CC, core_arithmetic_eq_lem_16508, h_step_hyp_50584), h_step_hyp_42952, ?_⟩
  simp only [PolynomialRingsNs1712.check, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨h_step_hyp_56948, ?_⟩, ?_⟩, h_step_hyp_20310⟩, h_step_hyp_51038⟩, h_step_hyp_50818⟩, h_step_hyp_60856⟩
  · rw [List.all_eq_true]
    intro d hd
    obtain ⟨d, rfl⟩ := List.mem_ofFn.1 hd
    simp only [Bool.and_eq_true]
    refine ⟨?_, polynomial_rings_eq_of_mvpoly_poly_lem_470 hL _ _ _ fun i hi => Or.inl (by simpa using mem_supported.1 (hp _) hi)⟩
    simp only [SearchProcedure.polynomialRingsDef_24, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨polynomial_rings_eq_of_mvpoly_poly_lem_470 hL _ _ _ fun i hi => Or.inl (by simpa using mem_supported.1 (hD _) hi), ?_⟩
    have : ¬ (mvpolyPolyMvpolyDef_130 hL (D (κ d))).polynomialRingsDef_22 = true := by
      rw [mvpoly_poly_iff_lem_180 hL, polynomial_rings_eq_of_mvpoly_poly_lem_384]
      intro h0
      exact h_ne_zero_hyp_490 _ (by rw [h0, map_zero])
    simpa using this
  · rw [List.all_eq_true]
    intro C' hC'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hC'
    exact h_step_hyp_2210 j


end Arithmetic2.V.SchemeSetting
