import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphNs284

theorem core_arithmetic_eq_lem_5866 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : matrixLinearDef_900 a = matrixLinearDef_900 b)
    (h2 : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe, neg_inj] at h1 h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem artin_galois_ne_zero_lem_252 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    toAdd_mul]
  change -(ofLex (Multiplicative.toAdd x) + ofLex (Multiplicative.toAdd y)).2 = _
  simp only [Prod.snd_add]
  ring

theorem norm_eventually_lem_12 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  have h := artin_galois_ne_zero_lem_252 (a := 1) (b := 1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem polynomial_rings_eq_lem_1778 {a : Γ} (ha : a ≠ 0) : IsPolynomialRingsIffPred48 a⁻¹ = -IsPolynomialRingsIffPred48 a := by
  have h := artin_galois_ne_zero_lem_252 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, norm_eventually_lem_12] at h
  omega

theorem combinatorics_graph_ne_zero_lem_80 {K : Type} [Field K] [IsAlgClosed K] (P : RatFunc K → Prop)
    (hc : ∀ c : K, c ≠ 0 → P (algebraMap K (RatFunc K) c))
    (hX : ∀ c : K, P (RatFunc.X - algebraMap K (RatFunc K) c))
    (hm : ∀ g h, g ≠ 0 → h ≠ 0 → P g → P h → P (g * h)) (hi : ∀ g, g ≠ 0 → P g → P g⁻¹) :
    ∀ g, g ≠ 0 → P g := by
  have hm' : ∀ g h, (g ≠ 0 ∧ P g) → (h ≠ 0 ∧ P h) → (g * h ≠ 0 ∧ P (g * h)) :=
    fun g h hg hh => ⟨mul_ne_zero hg.1 hh.1, hm g h hg.1 hh.1 hg.2 hh.2⟩
  have hp : ∀ p : K[X], p ≠ 0 → (algebraMap K[X] (RatFunc K) p ≠ 0 ∧
      P (algebraMap K[X] (RatFunc K) p)) := by
    intro p hp
    refine ⟨RatFunc.algebraMap_ne_zero hp, ?_⟩
    rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p)
      IsAlgClosed.card_roots_eq_natDegree, map_mul, map_multiset_prod, Multiset.map_map]
    have hl : Polynomial.leadingCoeff p ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    refine (hm' _ _ ?_ ?_).2
    · rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      exact ⟨(_root_.map_ne_zero _).mpr hl, hc _ hl⟩
    · refine Multiset.prod_induction _ _ hm' ?_ ?_
      · simpa using hc 1 one_ne_zero
      · intro a ha
        obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp ha
        have := hX c
        rw [RatFunc.algebraMap_eq_C] at this
        refine ⟨?_, by simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using this⟩
        exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero c)
  intro g hg
  rw [← RatFunc.num_div_denom g, div_eq_mul_inv]
  have hd := hp _ g.denom_ne_zero
  have hn := hp _ (RatFunc.num_ne_zero hg)
  exact hm _ _ hn.1 (inv_ne_zero hd.1) hn.2 (hi _ hd.1 hd.2)

theorem combinatorics_graph_exists_lem_468 {K : Type} [Field K] [IsAlgClosed K] (c0 : K) (g : RatFunc K) :
    ∃ a b, g = a ^ 2 + (RatFunc.X - algebraMap K (RatFunc K) c0) * b ^ 2 := by
  set t := RatFunc.X - algebraMap K (RatFunc K) c0
  by_cases hg : g = 0
  · exact ⟨0, 0, by simp [hg]⟩
  refine combinatorics_graph_ne_zero_lem_80 (fun g => ∃ a b, g = a ^ 2 + t * b ^ 2) ?_ ?_ ?_ ?_ g hg
  · intro c _
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
    exact ⟨algebraMap K _ z, 0, by simp [← map_pow, hz]⟩
  · intro c
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c0 - c) two_pos
    refine ⟨algebraMap K _ z, 1, ?_⟩
    rw [← map_pow, hz, map_sub]
    ring
  · rintro g h - - ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    exact ⟨a * a' - t * b * b', a * b' + a' * b, by ring⟩
  · rintro g hg ⟨a, b, rfl⟩
    refine ⟨a / (a ^ 2 + t * b ^ 2), b / (a ^ 2 + t * b ^ 2), ?_⟩
    field_simp

variable {K : Type} [Field K] [IsAlgClosed K] {D : Derivation K (RatFunc K) (RatFunc K)}

theorem matrix_linear_exists_lem_22 (w : Valuation (RatFunc K) Γ) (c0 : K) (g : RatFunc K) :
    ∃ a b, w (g - a ^ 2 - (RatFunc.X - algebraMap K (RatFunc K) c0) * b ^ 2) ≤ w 2 * w g := by
  obtain ⟨a, b, hab⟩ := combinatorics_graph_exists_lem_468 c0 g
  refine ⟨a, b, ?_⟩
  rw [show g - a ^ 2 - (RatFunc.X - algebraMap K (RatFunc K) c0) * b ^ 2 = 0 by rw [hab]; ring,
    map_zero]
  exact zero_le

omit [IsAlgClosed K] in
theorem combinatorics_graph_eq_lem_2516 (w : Valuation (RatFunc K) Γ) (t : RatFunc K) (e : ℤ) (he : e ≠ 0)
    (ht : IsPolynomialRingsIffPred48 (w t) = e) (hd : ∀ g, g ≠ 0 → e ∣ IsPolynomialRingsIffPred48 (w g)) (A B : RatFunc K) :
    w (A ^ 2 + t * B ^ 2) = max (w A ^ 2) (w t * w B ^ 2) := by
  have complex_analytic_mem_lem_58 : IsPolynomialRingsIffPred48 (w 0) = 0 := by simp [IsPolynomialRingsIffPred48]
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    exact he (ht.symm.trans complex_analytic_mem_lem_58)
  by_cases hA : A = 0
  · simp [hA]
  by_cases hB : B = 0
  · simp [hB]
  have hA' : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr hA
  have hB' : w B ≠ 0 := (Valuation.ne_zero_iff w).mpr hB
  have ht' : w t ≠ 0 := (Valuation.ne_zero_iff w).mpr matrix_linear_exists_lem_1318
  have e1 : w (A ^ 2) = w A ^ 2 := map_pow w A 2
  have e2 : w (t * B ^ 2) = w t * w B ^ 2 := by rw [map_mul, map_pow]
  rw [← e1, ← e2]
  apply Valuation.map_add_of_distinct_val
  intro h
  have h' := congrArg IsPolynomialRingsIffPred48 h
  rw [e1, e2, pow_two, pow_two, artin_galois_ne_zero_lem_252 hA' hA', artin_galois_ne_zero_lem_252 ht' (mul_ne_zero hB' hB'),
    artin_galois_ne_zero_lem_252 hB' hB', ht] at h'
  obtain ⟨k, hk⟩ := hd A hA
  obtain ⟨l, hl⟩ := hd B hB
  rw [hk, hl] at h'
  have h3 : e * (2 * k - 2 * l - 1) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact he h4
  · omega

omit [IsAlgClosed K] in
theorem combinatorics_graph_le_lem_1658 (S : CoreArithmeticNs212 2 K (RatFunc K) D) (hR : S.WittSubspaceNs60) :
    ∃ s : RatFunc K, S.polynomial_rings_lt_lem_158 s ≤ 1 ∧ ∀ c : K, 1 ≤ S.polynomial_rings_lt_lem_158 (s - algebraMap K (RatFunc K) c) := by
  obtain ⟨s, hs, -⟩ := hR
  refine ⟨s, ?_, fun c => ?_⟩
  · have h := hs X
    rw [aeval_X] at h
    rw [h]
    refine Finset.sup_le fun n _ => ?_
    rw [coeff_X]
    split_ifs <;> simp
  · have h := hs (X - C c)
    rw [map_sub, aeval_X, aeval_C] at h
    rw [h]
    have h1 : (1 : ℕ) ∈ (X - C c : K[X]).support := by
      rw [mem_support_iff]
      simp [coeff_X]
    refine le_trans ?_ (Finset.le_sup h1)
    simp [coeff_X]

theorem core_arithmetic_exists_of_closed_abs_lem (S : CoreArithmeticNs212 2 K (RatFunc K) D) (hR : S.WittSubspaceNs60) :
    ∃ a : K, ∀ c : K, S.polynomial_rings_lt_lem_158 (RatFunc.X - algebraMap K (RatFunc K) a) ≤
      S.polynomial_rings_lt_lem_158 (RatFunc.X - algebraMap K (RatFunc K) c) := by
  obtain ⟨s, hs1, mvpoly_poly_supp_mem_lem_114⟩ := combinatorics_graph_le_lem_1658 S hR
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  set w := S.polynomial_rings_lt_lem_158
  have hA : ∀ g : RatFunc K, g ≠ 0 → ∃ c : K, w (g - algebraMap K (RatFunc K) c) < w g := by
    refine combinatorics_graph_ne_zero_lem_80 _ ?_ ?_ ?_ ?_
    · intro c hc
      refine ⟨c, ?_⟩
      rw [sub_self, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr hc))
    · intro b
      obtain ⟨c, hc⟩ := coeff_ne_zero_of_val_lem b
      refine ⟨c - b, ?_⟩
      rw [RingHom.map_sub, sub_sub_sub_cancel_right]
      exact hc
    · rintro g h hg0 infPlaceFinPlaceDiscrDef ⟨c1, h1⟩ ⟨c2, h2⟩
      have hg : w g ≠ 0 := (Valuation.ne_zero_iff w).mpr hg0
      have hh : w h ≠ 0 := (Valuation.ne_zero_iff w).mpr infPlaceFinPlaceDiscrDef
      have e2 : w (algebraMap K (RatFunc K) c2) = w h :=
        Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact h2)
      refine ⟨c1 * c2, ?_⟩
      have hx : g * h - algebraMap K (RatFunc K) (c1 * c2) =
          g * (h - algebraMap K (RatFunc K) c2) +
            algebraMap K (RatFunc K) c2 * (g - algebraMap K (RatFunc K) c1) := by
        rw [map_mul]; ring
      rw [hx, map_mul w g h]
      refine Valuation.map_add_lt w ?_ ?_
      · rw [map_mul]
        exact mul_lt_mul_of_pos_left h2 (zero_lt_iff.mpr hg)
      · rw [map_mul, e2, mul_comm (w g)]
        exact mul_lt_mul_of_pos_left h1 (zero_lt_iff.mpr hh)
    · rintro g hg0 ⟨c, hc⟩
      have hg : w g ≠ 0 := (Valuation.ne_zero_iff w).mpr hg0
      have e : w (algebraMap K (RatFunc K) c) = w g :=
        Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact hc)
      have hc0 : algebraMap K (RatFunc K) c ≠ 0 := by
        intro h0
        rw [h0, map_zero] at e
        exact hg e.symm
      refine ⟨c⁻¹, ?_⟩
      have hx : g⁻¹ - algebraMap K (RatFunc K) c⁻¹ =
          (algebraMap K (RatFunc K) c - g) * (g⁻¹ * (algebraMap K (RatFunc K) c)⁻¹) := by
        rw [map_inv₀]
        field_simp
      calc w (g⁻¹ - algebraMap K (RatFunc K) c⁻¹)
          = w (g - algebraMap K (RatFunc K) c) * ((w g)⁻¹ * (w g)⁻¹) := by
            rw [hx, map_mul, map_mul, map_inv₀, map_inv₀, e, Valuation.map_sub_swap]
        _ < w g * ((w g)⁻¹ * (w g)⁻¹) :=
            mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr (mul_ne_zero (inv_ne_zero hg)
              (inv_ne_zero hg)))
        _ = w g⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hg, one_mul, map_inv₀]
  have hs0 : s ≠ 0 := by
    rintro rfl
    have h := mvpoly_poly_supp_mem_lem_114 0
    simp at h
  obtain ⟨c, hc⟩ := hA s hs0
  exact absurd (lt_of_lt_of_le hc hs1) (not_lt.mpr (mvpoly_poly_supp_mem_lem_114 c))

theorem combinatorics_graph_le_lem_1822 (w : Valuation (RatFunc K) Γ) (hD : D RatFunc.X = 1) (a : K)
    (ha : ∀ c : K, w (RatFunc.X - algebraMap K (RatFunc K) a) ≤
      w (RatFunc.X - algebraMap K (RatFunc K) c))
    (g : RatFunc K) : w (D g * (RatFunc.X - algebraMap K (RatFunc K) a)) ≤ w g := by
  set t := RatFunc.X - algebraMap K (RatFunc K) a
  by_cases hg : g = 0
  · simp [hg]
  refine combinatorics_graph_ne_zero_lem_80 (fun g => w (D g * t) ≤ w g) ?_ ?_ ?_ ?_ g hg
  · intro c _
    rw [D.map_algebraMap, zero_mul, map_zero]
    exact zero_le
  · intro c
    simp only [map_sub, D.map_algebraMap, hD, sub_zero, one_mul]
    exact ha c
  · intro g h _ _ hg hh
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_mul, map_mul w g h]
    refine Valuation.map_add_le w ?_ ?_
    · rw [mul_assoc, map_mul]
      exact mul_le_mul_right hh _
    · rw [mul_assoc, map_mul, mul_comm (w g)]
      exact mul_le_mul_right hg _
  · intro g hg0 hg
    have hx : D g⁻¹ * t = -((g⁻¹) ^ 2 * (D g * t)) := by
      rw [D.leibniz_inv, smul_eq_mul]
      ring
    rw [hx, Valuation.map_neg, map_mul, map_pow, map_inv₀]
    calc (w g)⁻¹ ^ 2 * w (D g * t) ≤ (w g)⁻¹ ^ 2 * w g := mul_le_mul_right hg _
      _ = (w g)⁻¹ := by
        rw [pow_two, mul_assoc, inv_mul_cancel₀ ((Valuation.ne_zero_iff w).mpr hg0), mul_one]

omit [IsAlgClosed K] in
theorem combinatorics_graph_eq_lem_5668 (w : Valuation (RatFunc K) Γ) (h2 : w 2 < 1) (t : RatFunc K)
    (h_step_hyp_24056 : D t = 1) (hb : ∀ g, w (D g * t) ≤ w g) (A B : RatFunc K) :
    w (A ^ 2 + t * B ^ 2) = max (w A ^ 2) (w t * w B ^ 2) := by
  have e1 : w (A ^ 2) = w A ^ 2 := map_pow w A 2
  have e2 : w (t * B ^ 2) = w t * w B ^ 2 := by rw [map_mul, map_pow]
  by_cases coeff_ne_zero_of_val_lem : w A ^ 2 = w t * w B ^ 2
  · refine le_antisymm ?_ ?_
    · rw [← e1, ← e2]
      exact Valuation.map_add w _ _
    set M := max (w A ^ 2) (w t * w B ^ 2) with h_step_hyp_22732
    have hM1 : w A ^ 2 = M := by rw [h_step_hyp_22732, coeff_ne_zero_of_val_lem, max_self]
    have hM2 : w t * w B ^ 2 = M := by rw [h_step_hyp_22732, coeff_ne_zero_of_val_lem, max_self]
    by_cases prop_fld_1538 : M = 0
    · rw [prop_fld_1538]
      exact zero_le
    set e := A ^ 2 + t * B ^ 2 with he
    have h_step_hyp_47186 : D e = 2 * A * D A + B ^ 2 + 2 * t * B * D B := by
      simp only [he, pow_two, map_add, Derivation.leibniz, smul_eq_mul, h_step_hyp_24056]
      ring
    have key : t * B ^ 2 = D e * t - 2 * (A * (D A * t) + t * B * (D B * t)) := by
      rw [h_step_hyp_47186]
      ring
    have h_step_hyp_47216 : w (A * (D A * t) + t * B * (D B * t)) ≤ M := by
      refine Valuation.map_add_le w ?_ ?_
      · rw [map_mul, ← hM1, pow_two]
        exact mul_le_mul_right (hb A) _
      · rw [map_mul, map_mul, ← hM2, pow_two, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (hb B) _) _
    have hlt : w 2 * M < M := mul_lt_of_lt_one_left (zero_lt_iff.mpr prop_fld_1538) h2
    have hle : M ≤ max (w e) (w 2 * M) := by
      calc M = w (t * B ^ 2) := by rw [e2, hM2]
        _ ≤ max (w (D e * t)) (w (2 * (A * (D A * t) + t * B * (D B * t)))) := by
          rw [key]
          exact Valuation.map_sub w _ _
        _ ≤ max (w e) (w 2 * M) := by
          refine max_le_max (hb e) ?_
          rw [map_mul]
          exact mul_le_mul_right h_step_hyp_47216 _
    rcases le_max_iff.mp hle with h | h
    · exact h
    · exact absurd h (not_le.mpr hlt)
  · rw [Valuation.map_add_of_distinct_val w (by rwa [e1, e2]), e1, e2]

theorem combinatorics_graph_exists_lem_182 (S : CoreArithmeticNs212 2 K (RatFunc K) D) (hR : S.WittSubspaceNs60) (d : S.Dir) :
    ∃ t, IsCombinatoricsGraphExistsPred26 (S.w d) t := by
  obtain ⟨s, hs1, mvpoly_poly_supp_mem_lem_114⟩ := combinatorics_graph_le_lem_1658 S hR
  set w := S.w d
  have complex_analytic_mem_lem_58 : IsPolynomialRingsIffPred48 (w 0) = 0 := by simp [IsPolynomialRingsIffPred48]
  obtain ⟨c0, hc0⟩ : ∃ c0 : K, IsPolynomialRingsIffPred48 (w (RatFunc.X - algebraMap K (RatFunc K) c0)) ≠ 0 := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    have hz : ∀ g, g ≠ 0 → IsPolynomialRingsIffPred48 (w g) = 0 := by
      refine combinatorics_graph_ne_zero_lem_80 _ (fun c _ => S.const d c) coeff_ne_zero_of_val_lem ?_ ?_
      · intro g h hg hh e1 e2
        rw [map_mul, artin_galois_ne_zero_lem_252 ((Valuation.ne_zero_iff w).mpr hg) ((Valuation.ne_zero_iff w).mpr hh),
          e1, e2, add_zero]
      · intro g hg e1
        rw [map_inv₀, polynomial_rings_eq_lem_1778 ((Valuation.ne_zero_iff w).mpr hg), e1, neg_zero]
    have hw : ∀ g, w g = S.polynomial_rings_lt_lem_158 g := by
      intro g
      by_cases hg : g = 0
      · simp [hg]
      exact core_arithmetic_eq_lem_5866 ((Valuation.ne_zero_iff w).mpr hg) ((Valuation.ne_zero_iff _).mpr hg)
        (S.size d g) (by rw [hz g hg, S.prop_fld_810 g])
    obtain ⟨c, hc⟩ := S.value d s (by rw [hw]; exact hs1)
    rw [hw] at hc
    exact absurd (mvpoly_poly_supp_mem_lem_114 c) (not_le.mpr hc)
  set e := IsPolynomialRingsIffPred48 (w (RatFunc.X - algebraMap K (RatFunc K) c0)) with he
  have matrixLinearDef_1242 : ∀ c : K, e ∣ IsPolynomialRingsIffPred48 (w (RatFunc.X - algebraMap K (RatFunc K) c)) := by
    intro c
    have hx : RatFunc.X - algebraMap K (RatFunc K) c =
        (RatFunc.X - algebraMap K (RatFunc K) c0) + algebraMap K (RatFunc K) (c0 - c) := by
      rw [map_sub]; ring
    have coeff_ne_zero_of_val_lem : w (RatFunc.X - algebraMap K (RatFunc K) c0) ≠
        w (algebraMap K (RatFunc K) (c0 - c)) := by
      intro h
      apply hc0
      rw [he, h]
      exact S.const d _
    rw [hx, Valuation.map_add_of_distinct_val w coeff_ne_zero_of_val_lem]
    rcases max_choice (w (RatFunc.X - algebraMap K (RatFunc K) c0))
      (w (algebraMap K (RatFunc K) (c0 - c))) with h | h
    · rw [h]
    · rw [h, S.const d]
      exact dvd_zero _
  have hdvd : ∀ g, g ≠ 0 → e ∣ IsPolynomialRingsIffPred48 (w g) := by
    refine combinatorics_graph_ne_zero_lem_80 _ (fun c _ => by rw [S.const d c]; exact dvd_zero _) matrixLinearDef_1242 ?_ ?_
    · intro g h hg hh e1 e2
      rw [map_mul, artin_galois_ne_zero_lem_252 ((Valuation.ne_zero_iff w).mpr hg) ((Valuation.ne_zero_iff w).mpr hh)]
      exact dvd_add e1 e2
    · intro g hg e1
      rw [map_inv₀, polynomial_rings_eq_lem_1778 ((Valuation.ne_zero_iff w).mpr hg)]
      exact (dvd_neg).mpr e1
  refine ⟨RatFunc.X - algebraMap K (RatFunc K) c0, ?_, combinatorics_graph_eq_lem_2516 w _ e hc0 rfl hdvd,
    matrix_linear_exists_lem_22 w c0⟩
  intro h
  apply hc0
  rw [he, h]
  exact complex_analytic_mem_lem_58

end CombinatoricsGraphNs284

theorem CombinatoricsGraphNs284 : WittSubspaceStruct200 := by
  intro K _ _ _ D S hD hR
  refine ⟨?_, fun d => CombinatoricsGraphNs284.combinatorics_graph_exists_lem_182 S hR d⟩
  obtain ⟨a, ha⟩ := CombinatoricsGraphNs284.core_arithmetic_exists_of_closed_abs_lem S hR
  have h_step_hyp_24056 : D (RatFunc.X - algebraMap K (RatFunc K) a) = 1 := by
    rw [map_sub, D.map_algebraMap, hD, sub_zero]
  have hb := CombinatoricsGraphNs284.combinatorics_graph_le_lem_1822 S.polynomial_rings_lt_lem_158 hD a ha
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  refine ⟨RatFunc.X - algebraMap K (RatFunc K) a,
    ⟨?_, CombinatoricsGraphNs284.combinatorics_graph_eq_lem_5668 S.polynomial_rings_lt_lem_158 h2 _ h_step_hyp_24056 hb, CombinatoricsGraphNs284.matrix_linear_exists_lem_22 S.polynomial_rings_lt_lem_158 a⟩, fun g => ?_⟩
  · intro h
    rw [h, map_zero] at h_step_hyp_24056
    exact zero_ne_one h_step_hyp_24056
  · rw [h_step_hyp_24056, map_one, mul_one]
    exact hb g

end Arithmetic2.LevelSeven
