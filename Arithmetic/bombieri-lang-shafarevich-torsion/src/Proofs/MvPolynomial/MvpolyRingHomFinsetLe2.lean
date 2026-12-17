module
public import Proofs.MvPolynomial.MvpolyFinsetAeval

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private theorem mvpoly_le_of_ring_hom_lem_2 {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

private theorem lt_of_mvpoly_ring_hom_lem {σ R S : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {p : MvPolynomial σ R} {y : σ} {d : ℕ} (hd : 0 < d) (hp : p.degreeOf y < d) :
    (map φ p).degreeOf y < d := by
  rw [degreeOf_lt_iff hd] at hp ⊢
  exact fun m hm => hp m (support_map_subset φ p hm)

private theorem mvpoly_le_lem_97 {σ R : Type} [CommRing R] (x : σ)
    (p h : MvPolynomial σ R) (hx : x ∉ h.vars) : h.totalDegree ≤ (p * X x - h).totalDegree := by
  classical
  refine Finset.sup_le fun m hm => le_totalDegree ?_
  have hm0 : m x = 0 := mem_support_notMem_vars_zero hm hx
  rw [mem_support_iff, coeff_sub, coeff_mul_X']
  simpa [hm0] using mem_support_iff.mp hm

private theorem aeval_eq_of_mvpoly_lem_9 {σ K S : Type} [Field K] [Field S] [Algebra K S] (x : σ → S)
    (p : MvPolynomial σ ℤ) : aeval x (map (Int.castRingHom K) p) = aeval x p := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

private theorem mvpoly_le_lem_322 {σ R : Type} [CommSemiring R] {p : MvPolynomial σ R}
    {b : ℕ} (k : ℕ) (hp : p.totalDegree ≤ b) : (p ^ k).totalDegree ≤ k * b :=
  (totalDegree_pow p k).trans (Nat.mul_le_mul_left k hp)

private theorem aux_le_lem_8182 (k e m s N : ℕ) (h_step_47642 : k + (e + m + 1) = N) :
    k * s + e * s + m * s + e * (s + 1) ≤ 8 * (s + 2) * N ∧
      k * s + e * s + m * s + e * s + (m + 1) * (s + 1) ≤ 8 * (s + 2) * N := by
  subst h_step_47642
  constructor <;> nlinarith [Nat.zero_le (s * k), Nat.zero_le (s * e), Nat.zero_le (s * m)]

theorem aux_lem_6678 : auxDef_8309 := by
  intro h_step_8352 h_step_4825 h_step_49199 ι _ _ V s hprim hsize K _ f hf
  obtain ⟨P⟩ := hprim
  obtain ⟨-, h_step_32307, h_step_43949, -⟩ := hsize
  obtain ⟨D, hD⟩ : ∃ D, map (Int.castRingHom K) V.Δ = D := ⟨_, rfl⟩
  simp only [hD, auxDef_10239, auxDef_969]
  set n := f.totalDegree with hn
  set N := (s + 2) ^ 2 * (n + 1) with hN
  by_cases hD0 : D = 0
  · refine ⟨0, fun i => by simp, ?_⟩
    rw [hD0, zero_pow (by positivity), zero_mul]
    simp
  have h_step_44953 : D.totalDegree ≤ s := hD ▸ (mvpoly_le_of_ring_hom_lem_2 _ _).trans h_step_43949
  obtain ⟨α, hα⟩ := P.fld_1688
  obtain ⟨β, hβ⟩ := P.fld_2572
  set a := map (Int.castRingHom K) P.leading with ha
  set δ := map (Int.castRingHom K) P.denominator with hδ
  set α' := map (Int.castRingHom K) α with hα'
  set β' := map (Int.castRingHom K) β with hβ'
  have h_step_47264 : D = a * α' := by rw [← hD, hα, map_mul]
  have h_step_46571 : D = δ * β' := by rw [← hD, hβ, map_mul]
  have h_step_13811 : a.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨α', h_step_47264⟩ hD0).trans h_step_44953
  have h_step_349 : δ.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨β', h_step_46571⟩ hD0).trans h_step_44953
  have h_step_16373 : α'.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨a, by rw [h_step_47264, mul_comm]⟩ hD0).trans h_step_44953
  have h_step_43210 : β'.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨δ, by rw [h_step_46571, mul_comm]⟩ hD0).trans h_step_44953
  set X' := V.dependent.erase P.aux_sym_8097 with hX'
  set num : ι → MvPolynomial ι K := fun x => map (Int.castRingHom K) (P.aux_sym_4433 x) with hnum
  have h_step_22318 : ∀ x ∈ X', ∀ v ∈ (num x).vars, v ∉ V.dependent ∨ v = P.aux_sym_8097 := fun x hx v aux_sym_6589 =>
    P.aux_sym_7639 x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) v (vars_map _ _ aux_sym_6589)
  have h_step_35871 : ∀ x (hx : x ∈ X'),
      map (Int.castRingHom K) (V.eqn ⟨x, Finset.mem_of_mem_erase hx⟩) = δ * X x - num x := by
    intro x hx
    rw [P.fld_1640 ⟨x, Finset.mem_of_mem_erase hx⟩ (Finset.ne_of_mem_erase hx)]
    simp [hδ, hnum]
  have h_step_29792 : ∀ v ∈ δ.vars, v ∉ X' := fun v aux_sym_6589 h_step_55785 =>
    P.fld_414 v (vars_map _ _ aux_sym_6589) (Finset.mem_of_mem_erase h_step_55785)
  have h_step_45932 : ∀ x ∈ X', ∀ v ∈ (num x).vars, v ∉ X' := by
    intro x hx v aux_sym_6589 h_step_55785
    rcases h_step_22318 x hx v aux_sym_6589 with h | h
    · exact h (Finset.mem_of_mem_erase h_step_55785)
    · exact Finset.ne_of_mem_erase h_step_55785 h
  have h_step_47468 : ∀ x ∈ X', (num x).totalDegree ≤ s := by
    intro x hx
    have hxv : x ∉ (num x).vars := fun aux_sym_6589 => by
      rcases h_step_22318 x hx x aux_sym_6589 with h | h
      · exact h (Finset.mem_of_mem_erase hx)
      · exact Finset.ne_of_mem_erase hx h
    calc (num x).totalDegree ≤ (δ * X x - num x).totalDegree :=
          mvpoly_le_lem_97 x δ (num x) hxv
      _ = (map (Int.castRingHom K) (V.eqn ⟨x, Finset.mem_of_mem_erase hx⟩)).totalDegree := by
          rw [h_step_35871 x hx]
      _ ≤ s := (mvpoly_le_of_ring_hom_lem_2 _ _).trans (h_step_32307 _).1
  obtain ⟨q₁, e, h_step_18100, h_step_11277, h_step_37817, h_step_32559⟩ :=
    h_step_8352 ι K X' δ num s h_step_29792 h_step_45932 h_step_349 h_step_47468 (D * f)
  set R₀ := map (Int.castRingHom K) P.remainder with hR₀
  have h_step_25590 : map (Int.castRingHom K) (V.eqn ⟨P.aux_sym_8097, P.aux_sym_714⟩) =
      a * X P.aux_sym_8097 ^ P.degree + R₀ := by
    rw [P.fld_342]
    simp [ha, hR₀]
  have h_step_53182 : (a * X P.aux_sym_8097 ^ P.degree + R₀).totalDegree ≤ s :=
    h_step_25590 ▸ (mvpoly_le_of_ring_hom_lem_2 _ _).trans (h_step_32307 _).1
  have hav : ∀ v ∈ a.vars, v ≠ P.aux_sym_8097 := fun v aux_sym_6589 hvt =>
    P.fld_100 v (vars_map _ _ aux_sym_6589) (hvt ▸ P.aux_sym_714)
  obtain ⟨Q, r, h_step_37700, h_step_30840, h_step_21559, -, -, h_step_51186⟩ :=
    h_step_4825 ι K P.aux_sym_8097 a R₀ P.degree s (lt_of_mvpoly_ring_hom_lem _ P.degree_pos P.fld_2325)
      hav h_step_13811 h_step_53182 q₁
  have hr0 : r = 0 := by
    refine h_step_49199 ι V P K r ?_ h_step_30840 (by rw [hD]; exact hD0) ?_
    · intro v aux_sym_6589
      rcases h_step_51186 v aux_sym_6589 with aux_sym_6589 | aux_sym_6589
      · by_cases h_step_35170 : v ∈ V.dependent
        · by_cases hvt : v = P.aux_sym_8097
          · exact Or.inr hvt
          · exact absurd (Finset.mem_erase.mpr ⟨hvt, h_step_35170⟩) (h_step_18100 v aux_sym_6589)
        · exact Or.inl h_step_35170
      · rw [← h_step_25590] at aux_sym_6589
        exact P.aux_sym_3335 v (vars_map _ _ aux_sym_6589)
    · intro S _ _ x hx
      have h_step_48548 : aeval x (a * X P.aux_sym_8097 ^ P.degree + R₀) = 0 := by
        rw [← h_step_25590, aeval_eq_of_mvpoly_lem_9]
        exact hx _
      have hsum : aeval x (∑ z ∈ X', e z * (δ * X z - num z)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun z hz => ?_
        rw [map_mul, ← h_step_35871 z hz, aeval_eq_of_mvpoly_lem_9, hx, mul_zero]
      have hq : aeval x (D * f) = 0 := by
        by_cases h_step_14152 : aeval x V.Δ = 0
        · rw [map_mul, ← hD, aeval_eq_of_mvpoly_lem_9, h_step_14152, zero_mul]
        · rw [map_mul, hf S x hx h_step_14152, mul_zero]
      have hq₁ : q₁ = δ ^ (D * f).totalDegree * (D * f) - ∑ z ∈ X', e z * (δ * X z - num z) := by
        rw [← h_step_32559]
        ring
      have h_step_21625 : aeval x q₁ = 0 := by
        rw [hq₁, map_sub, map_mul, hq, hsum, mul_zero, sub_zero]
      have hr : r = a ^ (q₁.totalDegree + 1) * q₁ - Q * (a * X P.aux_sym_8097 ^ P.degree + R₀) := by
        rw [h_step_37700]
        ring
      rw [hr, map_sub, map_mul, map_mul, h_step_21625, h_step_48548, mul_zero, mul_zero, sub_zero]
  set m := (D * f).totalDegree with hm
  set aux_sym_2758 := q₁.totalDegree + 1 with hee
  have h_step_30578 : m ≤ s + n := (totalDegree_mul D f).trans (Nat.add_le_add_right h_step_44953 _)
  have h_step_6547 : aux_sym_2758 ≤ m * (s + 1) + 1 := Nat.add_le_add_right h_step_11277 1
  have hbound : aux_sym_2758 + m + 1 ≤ N := by
    have h1 := Nat.mul_le_mul_right (s + 2) h_step_30578
    rw [hN]
    nlinarith [Nat.zero_le (s * n)]
  set k := N - (aux_sym_2758 + m + 1) with hk
  have h_step_47642 : k + (aux_sym_2758 + m + 1) = N := Nat.sub_add_cancel hbound
  let c : V.dependent → MvPolynomial ι K := fun i =>
    if (i : ι) = P.aux_sym_8097 then D ^ k * α' ^ aux_sym_2758 * β' ^ m * Q
    else D ^ k * α' ^ aux_sym_2758 * β' ^ m * a ^ aux_sym_2758 * e i
  refine ⟨c, ?_, ?_⟩
  · intro i
    have h_step_41247 := mvpoly_le_lem_322 k h_step_44953
    have h_step_44479 := mvpoly_le_lem_322 aux_sym_2758 h_step_16373
    have h_step_6429 := mvpoly_le_lem_322 m h_step_43210
    have hae := mvpoly_le_lem_322 aux_sym_2758 h_step_13811
    have h3 : (D ^ k * α' ^ aux_sym_2758 * β' ^ m).totalDegree ≤ k * s + aux_sym_2758 * s + m * s :=
      (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add h_step_41247 h_step_44479)) h_step_6429)
    have hA := aux_le_lem_8182 k aux_sym_2758 m s N h_step_47642
    have h_step_21241 : 8 * (s + 2) ^ 3 * (n + 1) = 8 * (s + 2) * N := by rw [hN]; ring
    rw [h_step_21241]
    simp only [c]
    split_ifs
    · have hQ : Q.totalDegree ≤ aux_sym_2758 * (s + 1) := h_step_21559
      calc (D ^ k * α' ^ aux_sym_2758 * β' ^ m * Q).totalDegree ≤ k * s + aux_sym_2758 * s + m * s + aux_sym_2758 * (s + 1) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add h3 hQ)
        _ ≤ 8 * (s + 2) * N := hA.1
    · calc (D ^ k * α' ^ aux_sym_2758 * β' ^ m * a ^ aux_sym_2758 * e i).totalDegree
            ≤ k * s + aux_sym_2758 * s + m * s + aux_sym_2758 * s + (m + 1) * (s + 1) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add
              ((totalDegree_mul _ _).trans (Nat.add_le_add h3 hae)) (h_step_37817 _))
        _ ≤ 8 * (s + 2) * N := hA.2
  · let F : ι → MvPolynomial ι K := fun z =>
      if hz : z ∈ V.dependent then c ⟨z, hz⟩ * map (Int.castRingHom K) (V.eqn ⟨z, hz⟩) else 0
    have hF : ∑ i, c i * map (Int.castRingHom K) (V.eqn i) = ∑ z ∈ V.dependent, F z := by
      rw [← Finset.sum_coe_sort V.dependent F]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F, i.2, ↓reduceDIte]
    have h_step_14620 : F P.aux_sym_8097 = D ^ k * α' ^ aux_sym_2758 * β' ^ m * Q * (a * X P.aux_sym_8097 ^ P.degree + R₀) := by
      simp only [F, P.aux_sym_714, ↓reduceDIte, c, ↓reduceIte, h_step_25590]
    have h_step_36299 : ∀ z ∈ X', F z = D ^ k * α' ^ aux_sym_2758 * β' ^ m * a ^ aux_sym_2758 * (e z * (δ * X z - num z)) := by
      intro z hz
      simp only [F, Finset.mem_of_mem_erase hz, ↓reduceDIte, c, Finset.ne_of_mem_erase hz,
        ↓reduceIte, h_step_35871 z hz]
      ring
    rw [hF, ← Finset.add_sum_erase _ _ P.aux_sym_714, h_step_14620, Finset.sum_congr rfl h_step_36299,
      ← Finset.mul_sum, ← h_step_32559]
    have h_step_41706 : D ^ aux_sym_2758 = a ^ aux_sym_2758 * α' ^ aux_sym_2758 := by rw [h_step_47264, mul_pow]
    have h_step_48837 : D ^ m = δ ^ m * β' ^ m := by rw [h_step_46571, mul_pow]
    have h_step_41987 : a ^ aux_sym_2758 * q₁ = Q * (a * X P.aux_sym_8097 ^ P.degree + R₀) := by
      rw [hee, h_step_37700, hr0, add_zero]
    rw [← h_step_47642, pow_add, pow_add, pow_add, pow_one, h_step_41706, h_step_48837]
    linear_combination (D ^ k * α' ^ aux_sym_2758 * β' ^ m) * h_step_41987

end aux_sym_5167.aux_sym_6953
