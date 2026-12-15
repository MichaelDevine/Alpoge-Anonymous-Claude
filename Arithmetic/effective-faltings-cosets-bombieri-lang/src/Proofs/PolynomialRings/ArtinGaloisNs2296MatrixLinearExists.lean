module
public import Proofs.ArtinGalois.ArtinGaloisNs2296MvpolyPolyAbs

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open MvPolynomial

private theorem matrix_linear_exists_lem_1398 {σ : Type*} (q : MvPolynomial σ ℚ) :
    ∃ (q₁ : MvPolynomial σ ℤ) (m : ℤ), m ≠ 0 ∧
      q₁.map (Int.castRingHom ℚ) = C (m : ℚ) * q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a.num, a.den, by exact_mod_cast a.den_ne_zero, ?_⟩
    rw [map_C, ← C_mul]
    congr 1
    simp only [eq_intCast, Int.cast_natCast]
    rw [mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨p₁, m, hm, hp₁⟩ := hp
    obtain ⟨q₁, k, hk, hq₁⟩ := hq
    refine ⟨C k * p₁ + C m * q₁, m * k, mul_ne_zero hm hk, ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, hp₁, hq₁, Int.cast_mul, C_mul]
    simp only [eq_intCast]
    ring
  | mul_X p i hp =>
    obtain ⟨p₁, m, hm, hp₁⟩ := hp
    exact ⟨p₁ * X i, m, hm, by rw [map_mul, map_X, hp₁, mul_assoc]⟩

private theorem tot_deg_eq_of_mvpoly_poly_lem_38 {σ : Type*} (p : MvPolynomial σ ℤ) :
    (p.map (Int.castRingHom ℚ)).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ (RingHom.injective_int (Int.castRingHom ℚ))]

private theorem mvpoly_poly_prime_lt_lem_4 {N : ℕ} {p : MvPolynomial (Fin N) ℤ}
    (hp : 0 < p.totalDegree) :
    ∃ π : MvPolynomial (Fin N) ℤ, Prime π ∧ 0 < π.totalDegree ∧ π ∣ p := by
  classical
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨f, hprime, h_eq_hyp_7968⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp0
  by_contra hno
  push Not at hno
  have IsPolyCoeffNatDegLePred6 : ∀ π ∈ f, π.totalDegree = 0 := fun π hπ => by
    by_contra h
    exact hno π (hprime π hπ) (Nat.pos_of_ne_zero h) ((Multiset.dvd_prod hπ).trans h_eq_hyp_7968.dvd)
  have mvpoly_poly_tot_deg_le_lem_206 : f.prod.totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_multiset_prod f).trans (le_of_eq ?_))
    refine Multiset.sum_eq_zero fun d hd => ?_
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp hd
    exact IsPolyCoeffNatDegLePred6 π hπ
  obtain ⟨u, hu⟩ := h_eq_hyp_7968
  have hu0 : (u : MvPolynomial (Fin N) ℤ).totalDegree = 0 :=
    (isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2
  have := totalDegree_mul f.prod (u : MvPolynomial (Fin N) ℤ)
  rw [hu] at this
  omega

private theorem mvpoly_poly_prime_lt_lem {N : ℕ} {A B : MvPolynomial (Fin N) ℤ} (hA : A ≠ 0)
    (h : ¬ IsMvpolyPolyMvpolyDvdPred2 ![A, B]) :
    ∃ π : MvPolynomial (Fin N) ℤ, Prime π ∧ 0 < π.totalDegree ∧ π ∣ A ∧ π ∣ B := by
  unfold IsMvpolyPolyMvpolyDvdPred2 at h
  push Not at h
  obtain ⟨q, hq, h_eq_hyp_3954⟩ := h
  have hinj : Function.Injective (map (σ := Fin N) (Int.castRingHom ℚ)) :=
    map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))
  have h_mem_hyp_18 : q ∣ A.map (Int.castRingHom ℚ) := by simpa using hq 0
  have h_step_hyp_45578 : q ∣ B.map (Int.castRingHom ℚ) := by simpa using hq 1
  have h_measurable_hyp_14 : A.map (Int.castRingHom ℚ) ≠ 0 := fun h0 => hA (hinj (by rw [h0, map_zero]))
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    rintro rfl
    exact h_measurable_hyp_14 (zero_dvd_iff.mp h_mem_hyp_18)
  have h_nat_deg_hyp_38 : 0 < q.totalDegree := by
    by_contra h0
    apply h_eq_hyp_3954
    have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h0)
    rw [isUnit_iff_totalDegree_of_isReduced]
    refine ⟨isUnit_iff_ne_zero.mpr fun hc => polynomial_rings_eq_lem_1442 ?_, Nat.eq_zero_of_not_pos h0⟩
    rw [hC, hc, C_0]
  obtain ⟨q₁, m, hm, hq₁⟩ := matrix_linear_exists_lem_1398 q
  have h_tot_deg_hyp : q₁.totalDegree = q.totalDegree := by
    rw [← tot_deg_eq_of_mvpoly_poly_lem_38, hq₁, totalDegree_mul_of_isDomain (by simpa using hm) polynomial_rings_eq_lem_1442,
      totalDegree_C, zero_add]
  obtain ⟨π, hπ, h_step_hyp_30814, h_step_hyp_15920⟩ := mvpoly_poly_prime_lt_lem_4 (h_tot_deg_hyp ▸ h_nat_deg_hyp_38)
  have key : ∀ P : MvPolynomial (Fin N) ℤ, q ∣ P.map (Int.castRingHom ℚ) → π ∣ P := by
    rintro P ⟨r, hr⟩
    obtain ⟨r₁, k, hk, hr₁⟩ := matrix_linear_exists_lem_1398 r
    have mvpoly_poly_tot_deg_le_lem_206 : q₁ * r₁ = C (m * k) * P := by
      apply hinj
      simp only [map_mul, map_C, hq₁, hr₁, hr]
      simp only [eq_intCast]
      ring
    have hπ' : π ∣ C (m * k) * P := mvpoly_poly_tot_deg_le_lem_206 ▸ dvd_mul_of_dvd_left h_step_hyp_15920 r₁
    rcases hπ.dvd_or_dvd hπ' with hc | hc
    · have := totalDegree_le_of_dvd_of_isDomain hc (by simpa using mul_ne_zero hm hk)
      rw [totalDegree_C] at this
      omega
    · exact hc
  exact ⟨π, hπ, h_step_hyp_30814, key A h_mem_hyp_18, key B h_step_hyp_45578⟩

private theorem mvpoly_poly_eq_lem_2364 {N : ℕ} (d : ℕ) :
    ∀ A B : MvPolynomial (Fin N) ℤ, A ≠ 0 → A.totalDegree ≤ d →
      ∃ g a b : MvPolynomial (Fin N) ℤ, A = g * a ∧ B = g * b ∧ IsMvpolyPolyMvpolyDvdPred2 ![a, b] := by
  induction d with
  | zero =>
    intro A B hA hd
    refine ⟨1, A, B, (one_mul A).symm, (one_mul B).symm, ?_⟩
    by_contra h
    obtain ⟨π, -, h_step_hyp_30814, h_mem_hyp_3446, -⟩ := mvpoly_poly_prime_lt_lem hA h
    have := totalDegree_le_of_dvd_of_isDomain h_mem_hyp_3446 hA
    omega
  | succ d ih =>
    intro A B hA hd
    by_cases h : IsMvpolyPolyMvpolyDvdPred2 ![A, B]
    · exact ⟨1, A, B, (one_mul A).symm, (one_mul B).symm, h⟩
    obtain ⟨π, hπ, h_step_hyp_30814, ⟨A', rfl⟩, ⟨B', rfl⟩⟩ := mvpoly_poly_prime_lt_lem hA h
    have hA' : A' ≠ 0 := right_ne_zero_of_mul hA
    have IsPolyCoeffNatDegLePred6 := totalDegree_mul_of_isDomain hπ.ne_zero hA'
    obtain ⟨g, a, b, rfl, rfl, hab⟩ := ih A' B' hA' (by omega)
    exact ⟨π * g, a, b, by ring, by ring, hab⟩

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_98 {σ : Type*} {e e' H H' : ℕ} {P : MvPolynomial σ ℤ}
    (h : CoreArithmeticNs3446 e H P) (he : e ≤ e') (hH : H ≤ H') : CoreArithmeticNs3446 e' H' P :=
  ⟨h.1.trans he, fun s => (h.2 s).trans (by exact_mod_cast hH)⟩

private theorem polynomial_rings_le_lem_900 (n e H : ℕ) : H ≤ linearRecurrenceDef_226 n e H := by
  unfold linearRecurrenceDef_226
  have h1 : 1 ≤ 2 ^ ((e + 1) ^ n) := Nat.one_le_two_pow
  have h2 : 1 ≤ (e + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos e)
  calc H = 1 * (1 * H) := by ring
    _ ≤ _ := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 le_rfl)

private theorem polynomial_rings_eq_lem_4354 (s n e H : ℕ) :
    absDef_360 (s + 1) n e H = (linearRecurrenceDef_28 e + 1) ^ n *
      linearRecurrenceDef_182 n e (linearRecurrenceDef_226 (n + 1) e H) *
        absDef_360 s n e (linearRecurrenceDef_226 (n + 1) e H) + H := rfl

private theorem polynomial_rings_le_lem_1786 (n e s : ℕ) :
    ∀ H, absDef_360 s n e H ≤ absDef_360 (s + 1) n e H := by
  induction s with
  | zero =>
    intro H
    rw [polynomial_rings_eq_lem_4354]
    exact Nat.le_add_left _ _
  | succ s ih =>
    intro H
    rw [polynomial_rings_eq_lem_4354 s, polynomial_rings_eq_lem_4354 (s + 1)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (ih _)) _

private theorem mvpoly_poly_sum_exists_lem_54 (mvpoly_poly_tot_deg_le_lem_206 : IsMvpolyPolyEqPred18) (h_step_hyp_50754 : IsMvpolyPolyNeZeroPred46)
    (h_step_hyp_18170 : IsMvpolyPolyExistsPred200) (n e : ℕ) :
    ∀ (s : ℕ) (G : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ) (H : ℕ), IsMvpolyPolyMvpolyDvdPred2 G →
      (∀ i, CoreArithmeticNs3446 e H (G i)) →
        ∃ (u : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
          ∑ i, u i * G i = rename Fin.succ R ∧
          CoreArithmeticNs3446 (absDef_578 (s + 1) e) (absDef_360 (s + 1) n e H) R := by
  intro s
  induction s with
  | zero =>
    intro G H hG hsize
    have hu : IsUnit ((G 0).map (Int.castRingHom ℚ)) :=
      hG _ (Fin.forall_fin_succ.mpr ⟨dvd_rfl, fun i => i.elim0⟩)
    have IsPolyCoeffNatDegLePred6 : (G 0).totalDegree = 0 := by
      rw [← tot_deg_eq_of_mvpoly_poly_lem_38]
      exact (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have h_ne_zero_hyp_1506 : G 0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hu
      exact not_isUnit_zero hu
    have hC := totalDegree_eq_zero_iff_eq_C.mp IsPolyCoeffNatDegLePred6
    have hR : C ((G 0).coeff 0) ≠ (0 : MvPolynomial (Fin n) ℤ) := fun h =>
      h_ne_zero_hyp_1506 (hC.trans (by rw [C_eq_zero] at h ⊢; exact h))
    refine ⟨fun _ => 1, C ((G 0).coeff 0), hR, ?_, ?_⟩
    · rw [Fin.sum_univ_one, one_mul, rename_C]
      exact hC
    · refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, fun m => ?_⟩
      have hH : H ≤ absDef_360 (0 + 1) n e H := by
        rw [polynomial_rings_eq_lem_4354]
        exact Nat.le_add_left _ _
      rw [coeff_C]
      split_ifs
      · exact ((hsize 0).2 0).trans (by exact_mod_cast hH)
      · simp
  | succ s ih =>
    intro G H hG hsize
    by_cases h_ne_zero_hyp_1506 : G 0 = 0
    · have htail : IsMvpolyPolyMvpolyDvdPred2 fun i : Fin (s + 1) => G i.succ := by
        intro q hq
        refine hG q (Fin.forall_fin_succ.mpr ⟨?_, hq⟩)
        rw [h_ne_zero_hyp_1506, map_zero]
        exact dvd_zero q
      obtain ⟨u, R, hR, hsum, h_step_hyp_37348⟩ := ih (fun i => G i.succ) H htail fun i => hsize _
      refine ⟨Fin.cons 0 u, R, hR, ?_, combinatorics_graph_prop_of_mvpoly_poly_lem_98 h_step_hyp_37348 ?_ (polynomial_rings_le_lem_1786 n e _ H)⟩
      · rw [Fin.sum_univ_succ]
        simpa [h_ne_zero_hyp_1506] using hsum
      · unfold absDef_578
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    obtain ⟨g, a₀, a₁, h0, h1, hcop⟩ := mvpoly_poly_eq_lem_2364 _ (G 0) (G 1) h_ne_zero_hyp_1506 le_rfl
    have hg0 : g ≠ 0 := left_ne_zero_of_mul (h0 ▸ h_ne_zero_hyp_1506)
    have h_mem_hyp_1008 : CoreArithmeticNs3446 e (linearRecurrenceDef_226 (n + 1) e H) g :=
      h_step_hyp_50754 (n + 1) (G 0) g a₀ e H h0 h_ne_zero_hyp_1506 (hsize 0)
    have h_step_hyp_49664 : CoreArithmeticNs3446 e (linearRecurrenceDef_226 (n + 1) e H) a₀ :=
      h_step_hyp_50754 (n + 1) (G 0) a₀ g e H (by rw [h0, mul_comm]) h_ne_zero_hyp_1506 (hsize 0)
    have h_step_hyp_16224 : CoreArithmeticNs3446 e (linearRecurrenceDef_226 (n + 1) e H) a₁ := by
      by_cases val_fld_2938 : G 1 = 0
      · have ha : a₁ = 0 := (mul_eq_zero.mp (h1.symm.trans val_fld_2938)).resolve_left hg0
        subst ha
        exact ⟨by simp, fun m => by simp⟩
      · exact h_step_hyp_50754 (n + 1) (G 1) a₁ g e H (by rw [h1, mul_comm]) val_fld_2938 (hsize 1)
    obtain ⟨α, β, r, hr, hαβ, h_step_hyp_58900⟩ :=
      h_step_hyp_18170 n a₀ a₁ e (linearRecurrenceDef_226 (n + 1) e H) hcop h_step_hyp_49664 h_step_hyp_16224
    let F : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons g fun i => G i.succ.succ
    have h_step_hyp_31692 : IsMvpolyPolyMvpolyDvdPred2 F := by
      intro q hq
      apply hG q
      have h_step_hyp_23992 : q ∣ g.map (Int.castRingHom ℚ) := by simpa [F] using hq 0
      refine Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_succ.mpr ⟨?_, fun i => ?_⟩⟩
      · rw [h0, map_mul]
        exact h_step_hyp_23992.mul_right _
      · rw [Fin.succ_zero_eq_one, h1, map_mul]
        exact h_step_hyp_23992.mul_right _
      · simpa [F] using hq i.succ
    have h_step_hyp_40790 : ∀ i, CoreArithmeticNs3446 e (linearRecurrenceDef_226 (n + 1) e H) (F i) := by
      refine Fin.forall_fin_succ.mpr ⟨?_, fun i => ?_⟩
      · simpa [F] using h_mem_hyp_1008
      · simpa [F] using combinatorics_graph_prop_of_mvpoly_poly_lem_98 (hsize _) le_rfl (polynomial_rings_le_lem_900 _ _ _)
    obtain ⟨w, R', hR', h_sum_hyp_88, h_step_hyp_41350⟩ := ih F (linearRecurrenceDef_226 (n + 1) e H) h_step_hyp_31692 h_step_hyp_40790
    refine ⟨Fin.cons (w 0 * α) (Fin.cons (w 0 * β) fun i => rename Fin.succ r * w i.succ),
      r * R', mul_ne_zero hr hR', ?_, ?_⟩
    · rw [map_mul, ← h_sum_hyp_88]
      simp only [Fin.sum_univ_succ, F, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one, h0,
        h1]
      rw [mul_add, Finset.mul_sum]
      simp only [mul_assoc]
      rw [← hαβ]
      ring
    · refine combinatorics_graph_prop_of_mvpoly_poly_lem_98 (mvpoly_poly_tot_deg_le_lem_206 n r R' _ _ _ _ h_step_hyp_58900 h_step_hyp_41350) (le_of_eq ?_) ?_
      · unfold absDef_578
        ring
      · rw [polynomial_rings_eq_lem_4354 (s + 1)]
        exact Nat.le_add_right _ _

theorem mvpoly_poly_abs_eq_lem_24 : IsArtinGaloisEqPred848 := by
  intro mvpoly_poly_tot_deg_le_lem_206 h_step_hyp_50754 h_step_hyp_18170 n s G e H hG hsize
  cases s with
  | zero =>
    exfalso
    have hu : IsUnit (X 0 : MvPolynomial (Fin (n + 1)) ℚ) := hG _ fun i => i.elim0
    have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [totalDegree_X] at this
    exact one_ne_zero this
  | succ s => exact mvpoly_poly_sum_exists_lem_54 mvpoly_poly_tot_deg_le_lem_206 h_step_hyp_50754 h_step_hyp_18170 n e s G H hG hsize

end Corollaries.ArtinGaloisNs2296
