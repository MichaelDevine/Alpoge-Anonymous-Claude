module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyTot

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private theorem tot_deg_le_of_mvpoly_poly_lem_118 {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

private theorem deg_lt_of_mvpoly_poly_lem {σ R S : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {p : MvPolynomial σ R} {y : σ} {d : ℕ} (hd : 0 < d) (hp : p.degreeOf y < d) :
    (map φ p).degreeOf y < d := by
  rw [degreeOf_lt_iff hd] at hp ⊢
  exact fun m hm => hp m (support_map_subset φ p hm)

private theorem tot_deg_le_of_mvpoly_poly_lem_92 {σ R : Type} [CommRing R] (x : σ)
    (p h : MvPolynomial σ R) (hx : x ∉ h.vars) : h.totalDegree ≤ (p * X x - h).totalDegree := by
  classical
  refine Finset.sup_le fun m hm => le_totalDegree ?_
  have hm0 : m x = 0 := mem_support_notMem_vars_zero hm hx
  rw [mem_support_iff, coeff_sub, coeff_mul_X']
  simpa [hm0] using mem_support_iff.mp hm

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_30 {σ K S : Type} [Field K] [Field S] [Algebra K S] (x : σ → S)
    (p : MvPolynomial σ ℤ) : aeval x (map (Int.castRingHom K) p) = aeval x p := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

private theorem tot_deg_le_of_mvpoly_poly_lem_328 {σ R : Type} [CommSemiring R] {p : MvPolynomial σ R}
    {b : ℕ} (k : ℕ) (hp : p.totalDegree ≤ b) : (p ^ k).totalDegree ≤ k * b :=
  (totalDegree_pow p k).trans (Nat.mul_le_mul_left k hp)

private theorem polynomial_rings_le_lem_1468 (k e m s N : ℕ) (h_le_hyp_13218 : k + (e + m + 1) = N) :
    k * s + e * s + m * s + e * (s + 1) ≤ 8 * (s + 2) * N ∧
      k * s + e * s + m * s + e * s + (m + 1) * (s + 1) ≤ 8 * (s + 2) * N := by
  subst h_le_hyp_13218
  constructor <;> nlinarith [Nat.zero_le (s * k), Nat.zero_le (s * e), Nat.zero_le (s * m)]

theorem polynomial_rings_eq_lem_1428 : IsPolynomialRingsEqPred966 := by
  intro h_step_hyp_9506 h_step_hyp_5496 h_iff_hyp_102 ι _ _ V s hprim hsize K _ f hf
  obtain ⟨P⟩ := hprim
  obtain ⟨-, h_mem_hyp_2504, h_tot_deg_le_hyp_74, -⟩ := hsize
  obtain ⟨D, hD⟩ : ∃ D, map (Int.castRingHom K) V.Δ = D := ⟨_, rfl⟩
  simp only [hD, polynomialRingsDef_918, polynomialRingsDef_102]
  set n := f.totalDegree with hn
  set N := (s + 2) ^ 2 * (n + 1) with hN
  by_cases hD0 : D = 0
  · refine ⟨0, fun i => by simp, ?_⟩
    rw [hD0, zero_pow (by positivity), zero_mul]
    simp
  have h_tot_deg_le_hyp_78 : D.totalDegree ≤ s := hD ▸ (tot_deg_le_of_mvpoly_poly_lem_118 _ _).trans h_tot_deg_le_hyp_74
  obtain ⟨α, hα⟩ := P.val_fld_3820
  obtain ⟨β, hβ⟩ := P.val_fld_5818
  set a := map (Int.castRingHom K) P.leading with ha
  set δ := map (Int.castRingHom K) P.denominator with hδ
  set α' := map (Int.castRingHom K) α with hα'
  set β' := map (Int.castRingHom K) β with hβ'
  have h_eq_hyp_8248 : D = a * α' := by rw [← hD, hα, map_mul]
  have h_step_hyp_52604 : D = δ * β' := by rw [← hD, hβ, map_mul]
  have h_tot_deg_le_hyp_24 : a.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨α', h_eq_hyp_8248⟩ hD0).trans h_tot_deg_le_hyp_78
  have h_tot_deg_le_hyp_2 : δ.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨β', h_step_hyp_52604⟩ hD0).trans h_tot_deg_le_hyp_78
  have h_tot_deg_le_hyp_28 : α'.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨a, by rw [h_eq_hyp_8248, mul_comm]⟩ hD0).trans h_tot_deg_le_hyp_78
  have h_tot_deg_le_hyp_68 : β'.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨δ, by rw [h_step_hyp_52604, mul_comm]⟩ hD0).trans h_tot_deg_le_hyp_78
  set X' := V.dependent.erase P.tower with hX'
  set num : ι → MvPolynomial ι K := fun x => map (Int.castRingHom K) (P.mvpolyPolyMvpolyDef_170 x) with hnum
  have h_mem_hyp_1792 : ∀ x ∈ X', ∀ v ∈ (num x).vars, v ∉ V.dependent ∨ v = P.tower := fun x hx v core_arithmetic_eq_lem_15176 =>
    P.prop_fld_1594 x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) v (vars_map _ _ core_arithmetic_eq_lem_15176)
  have h_step_hyp_40592 : ∀ x (hx : x ∈ X'),
      map (Int.castRingHom K) (V.eqn ⟨x, Finset.mem_of_mem_erase hx⟩) = δ * X x - num x := by
    intro x hx
    rw [P.prop_fld_1286 ⟨x, Finset.mem_of_mem_erase hx⟩ (Finset.ne_of_mem_erase hx)]
    simp [hδ, hnum]
  have h_le_hyp_8316 : ∀ v ∈ δ.vars, v ∉ X' := fun v core_arithmetic_eq_lem_15176 h_le_hyp_15368 =>
    P.prop_fld_316 v (vars_map _ _ core_arithmetic_eq_lem_15176) (Finset.mem_of_mem_erase h_le_hyp_15368)
  have h_mem_hyp_3556 : ∀ x ∈ X', ∀ v ∈ (num x).vars, v ∉ X' := by
    intro x hx v core_arithmetic_eq_lem_15176 h_le_hyp_15368
    rcases h_mem_hyp_1792 x hx v core_arithmetic_eq_lem_15176 with h | h
    · exact h (Finset.mem_of_mem_erase h_le_hyp_15368)
    · exact Finset.ne_of_mem_erase h_le_hyp_15368 h
  have h_mem_hyp_3696 : ∀ x ∈ X', (num x).totalDegree ≤ s := by
    intro x hx
    have hxv : x ∉ (num x).vars := fun core_arithmetic_eq_lem_15176 => by
      rcases h_mem_hyp_1792 x hx x core_arithmetic_eq_lem_15176 with h | h
      · exact h (Finset.mem_of_mem_erase hx)
      · exact Finset.ne_of_mem_erase hx h
    calc (num x).totalDegree ≤ (δ * X x - num x).totalDegree :=
          tot_deg_le_of_mvpoly_poly_lem_92 x δ (num x) hxv
      _ = (map (Int.castRingHom K) (V.eqn ⟨x, Finset.mem_of_mem_erase hx⟩)).totalDegree := by
          rw [h_step_hyp_40592 x hx]
      _ ≤ s := (tot_deg_le_of_mvpoly_poly_lem_118 _ _).trans (h_mem_hyp_2504 _).1
  obtain ⟨q₁, e, h_step_hyp_20456, h_tot_deg_hyp, h_step_hyp_42824, h_eq_hyp_5664⟩ :=
    h_step_hyp_9506 ι K X' δ num s h_le_hyp_8316 h_mem_hyp_3556 h_tot_deg_le_hyp_2 h_mem_hyp_3696 (D * f)
  set R₀ := map (Int.castRingHom K) P.remainder with hR₀
  have h_deriv_eq_hyp_16 : map (Int.castRingHom K) (V.eqn ⟨P.tower, P.convex_measure_eventually_lem_12⟩) =
      a * X P.tower ^ P.degree + R₀ := by
    rw [P.deg_eq_fld]
    simp [ha, hR₀]
  have h_supp_le_hyp_2 : (a * X P.tower ^ P.degree + R₀).totalDegree ≤ s :=
    h_deriv_eq_hyp_16 ▸ (tot_deg_le_of_mvpoly_poly_lem_118 _ _).trans (h_mem_hyp_2504 _).1
  have hav : ∀ v ∈ a.vars, v ≠ P.tower := fun v core_arithmetic_eq_lem_15176 hvt =>
    P.prop_fld_84 v (vars_map _ _ core_arithmetic_eq_lem_15176) (hvt ▸ P.convex_measure_eventually_lem_12)
  obtain ⟨Q, r, h_eq_hyp_6570, h_nat_deg_le_hyp_66, h_step_hyp_24324, -, -, h_step_hyp_57840⟩ :=
    h_step_hyp_5496 ι K P.tower a R₀ P.degree s (deg_lt_of_mvpoly_poly_lem _ P.degree_pos P.deg_lt_fld)
      hav h_tot_deg_le_hyp_24 h_supp_le_hyp_2 q₁
  have hr0 : r = 0 := by
    refine h_iff_hyp_102 ι V P K r ?_ h_nat_deg_le_hyp_66 (by rw [hD]; exact hD0) ?_
    · intro v core_arithmetic_eq_lem_15176
      rcases h_step_hyp_57840 v core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
      · by_cases h_eq_hyp_6104 : v ∈ V.dependent
        · by_cases hvt : v = P.tower
          · exact Or.inr hvt
          · exact absurd (Finset.mem_erase.mpr ⟨hvt, h_eq_hyp_6104⟩) (h_step_hyp_20456 v core_arithmetic_eq_lem_15176)
        · exact Or.inl h_eq_hyp_6104
      · rw [← h_deriv_eq_hyp_16] at core_arithmetic_eq_lem_15176
        exact P.prop_fld_638 v (vars_map _ _ core_arithmetic_eq_lem_15176)
    · intro S _ _ x hx
      have h_ne_zero_hyp_1812 : aeval x (a * X P.tower ^ P.degree + R₀) = 0 := by
        rw [← h_deriv_eq_hyp_16, polynomial_rings_eq_of_mvpoly_poly_lem_30]
        exact hx _
      have hsum : aeval x (∑ z ∈ X', e z * (δ * X z - num z)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun z hz => ?_
        rw [map_mul, ← h_step_hyp_40592 z hz, polynomial_rings_eq_of_mvpoly_poly_lem_30, hx, mul_zero]
      have hq : aeval x (D * f) = 0 := by
        by_cases h_coeff_ne_zero_hyp_14 : aeval x V.Δ = 0
        · rw [map_mul, ← hD, polynomial_rings_eq_of_mvpoly_poly_lem_30, h_coeff_ne_zero_hyp_14, zero_mul]
        · rw [map_mul, hf S x hx h_coeff_ne_zero_hyp_14, mul_zero]
      have hq₁ : q₁ = δ ^ (D * f).totalDegree * (D * f) - ∑ z ∈ X', e z * (δ * X z - num z) := by
        rw [← h_eq_hyp_5664]
        ring
      have h_step_hyp_24408 : aeval x q₁ = 0 := by
        rw [hq₁, map_sub, map_mul, hq, hsum, mul_zero, sub_zero]
      have hr : r = a ^ (q₁.totalDegree + 1) * q₁ - Q * (a * X P.tower ^ P.degree + R₀) := by
        rw [h_eq_hyp_6570]
        ring
      rw [hr, map_sub, map_mul, map_mul, h_step_hyp_24408, h_ne_zero_hyp_1812, mul_zero, mul_zero, sub_zero]
  set m := (D * f).totalDegree with hm
  set complexAnalyticDef_42 := q₁.totalDegree + 1 with hee
  have h_step_hyp_34698 : m ≤ s + n := (totalDegree_mul D f).trans (Nat.add_le_add_right h_tot_deg_le_hyp_78 _)
  have h_le_hyp_1744 : complexAnalyticDef_42 ≤ m * (s + 1) + 1 := Nat.add_le_add_right h_tot_deg_hyp 1
  have hbound : complexAnalyticDef_42 + m + 1 ≤ N := by
    have h1 := Nat.mul_le_mul_right (s + 2) h_step_hyp_34698
    rw [hN]
    nlinarith [Nat.zero_le (s * n)]
  set k := N - (complexAnalyticDef_42 + m + 1) with hk
  have h_le_hyp_13218 : k + (complexAnalyticDef_42 + m + 1) = N := Nat.sub_add_cancel hbound
  let c : V.dependent → MvPolynomial ι K := fun i =>
    if (i : ι) = P.tower then D ^ k * α' ^ complexAnalyticDef_42 * β' ^ m * Q
    else D ^ k * α' ^ complexAnalyticDef_42 * β' ^ m * a ^ complexAnalyticDef_42 * e i
  refine ⟨c, ?_, ?_⟩
  · intro i
    have h_eq_hyp_7178 := tot_deg_le_of_mvpoly_poly_lem_328 k h_tot_deg_le_hyp_78
    have h_eq_hyp_7740 := tot_deg_le_of_mvpoly_poly_lem_328 complexAnalyticDef_42 h_tot_deg_le_hyp_28
    have h_step_hyp_7330 := tot_deg_le_of_mvpoly_poly_lem_328 m h_tot_deg_le_hyp_68
    have hae := tot_deg_le_of_mvpoly_poly_lem_328 complexAnalyticDef_42 h_tot_deg_le_hyp_24
    have h3 : (D ^ k * α' ^ complexAnalyticDef_42 * β' ^ m).totalDegree ≤ k * s + complexAnalyticDef_42 * s + m * s :=
      (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add h_eq_hyp_7178 h_eq_hyp_7740)) h_step_hyp_7330)
    have hA := polynomial_rings_le_lem_1468 k complexAnalyticDef_42 m s N h_le_hyp_13218
    have h_dvd_hyp_98 : 8 * (s + 2) ^ 3 * (n + 1) = 8 * (s + 2) * N := by rw [hN]; ring
    rw [h_dvd_hyp_98]
    simp only [c]
    split_ifs
    · have hQ : Q.totalDegree ≤ complexAnalyticDef_42 * (s + 1) := h_step_hyp_24324
      calc (D ^ k * α' ^ complexAnalyticDef_42 * β' ^ m * Q).totalDegree ≤ k * s + complexAnalyticDef_42 * s + m * s + complexAnalyticDef_42 * (s + 1) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add h3 hQ)
        _ ≤ 8 * (s + 2) * N := hA.1
    · calc (D ^ k * α' ^ complexAnalyticDef_42 * β' ^ m * a ^ complexAnalyticDef_42 * e i).totalDegree
            ≤ k * s + complexAnalyticDef_42 * s + m * s + complexAnalyticDef_42 * s + (m + 1) * (s + 1) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add
              ((totalDegree_mul _ _).trans (Nat.add_le_add h3 hae)) (h_step_hyp_42824 _))
        _ ≤ 8 * (s + 2) * N := hA.2
  · let F : ι → MvPolynomial ι K := fun z =>
      if hz : z ∈ V.dependent then c ⟨z, hz⟩ * map (Int.castRingHom K) (V.eqn ⟨z, hz⟩) else 0
    have hF : ∑ i, c i * map (Int.castRingHom K) (V.eqn i) = ∑ z ∈ V.dependent, F z := by
      rw [← Finset.sum_coe_sort V.dependent F]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F, i.2, ↓reduceDIte]
    have h_has_deriv_hyp_4 : F P.tower = D ^ k * α' ^ complexAnalyticDef_42 * β' ^ m * Q * (a * X P.tower ^ P.degree + R₀) := by
      simp only [F, P.convex_measure_eventually_lem_12, ↓reduceDIte, c, ↓reduceIte, h_deriv_eq_hyp_16]
    have h_ne_zero_hyp_1302 : ∀ z ∈ X', F z = D ^ k * α' ^ complexAnalyticDef_42 * β' ^ m * a ^ complexAnalyticDef_42 * (e z * (δ * X z - num z)) := by
      intro z hz
      simp only [F, Finset.mem_of_mem_erase hz, ↓reduceDIte, c, Finset.ne_of_mem_erase hz,
        ↓reduceIte, h_step_hyp_40592 z hz]
      ring
    rw [hF, ← Finset.add_sum_erase _ _ P.convex_measure_eventually_lem_12, h_has_deriv_hyp_4, Finset.sum_congr rfl h_ne_zero_hyp_1302,
      ← Finset.mul_sum, ← h_eq_hyp_5664]
    have h_step_hyp_47186 : D ^ complexAnalyticDef_42 = a ^ complexAnalyticDef_42 * α' ^ complexAnalyticDef_42 := by rw [h_eq_hyp_8248, mul_pow]
    have h_eq_hyp_8532 : D ^ m = δ ^ m * β' ^ m := by rw [h_step_hyp_52604, mul_pow]
    have h_step_hyp_47490 : a ^ complexAnalyticDef_42 * q₁ = Q * (a * X P.tower ^ P.degree + R₀) := by
      rw [hee, h_eq_hyp_6570, hr0, add_zero]
    rw [← h_le_hyp_13218, pow_add, pow_add, pow_add, pow_one, h_step_hyp_47186, h_eq_hyp_8532]
    linear_combination (D ^ k * α' ^ complexAnalyticDef_42 * β' ^ m) * h_step_hyp_47490

end Arithmetic2.AbelianHeights
