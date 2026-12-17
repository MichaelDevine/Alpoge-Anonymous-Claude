module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly121

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open MvPolynomial

private theorem aux_lem_30147 {σ : Type*} (q : MvPolynomial σ ℚ) :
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

private theorem mvpoly_eq_lem_181 {σ : Type*} (p : MvPolynomial σ ℤ) :
    (p.map (Int.castRingHom ℚ)).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ (RingHom.injective_int (Int.castRingHom ℚ))]

private theorem mvpoly_prime_lt_lem_2 {N : ℕ} {p : MvPolynomial (Fin N) ℤ}
    (hp : 0 < p.totalDegree) :
    ∃ π : MvPolynomial (Fin N) ℤ, Prime π ∧ 0 < π.totalDegree ∧ π ∣ p := by
  classical
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨f, hprime, h_step_45794⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp0
  by_contra hno
  push Not at hno
  have aux_sym_8921 : ∀ π ∈ f, π.totalDegree = 0 := fun π hπ => by
    by_contra h
    exact hno π (hprime π hπ) (Nat.pos_of_ne_zero h) ((Multiset.dvd_prod hπ).trans h_step_45794.dvd)
  have aux_sym_8200 : f.prod.totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_multiset_prod f).trans (le_of_eq ?_))
    refine Multiset.sum_eq_zero fun d hd => ?_
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp hd
    exact aux_sym_8921 π hπ
  obtain ⟨u, hu⟩ := h_step_45794
  have hu0 : (u : MvPolynomial (Fin N) ℤ).totalDegree = 0 :=
    (isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2
  have := totalDegree_mul f.prod (u : MvPolynomial (Fin N) ℤ)
  rw [hu] at this
  omega

private theorem mvpoly_prime_lt_lem {N : ℕ} {A B : MvPolynomial (Fin N) ℤ} (hA : A ≠ 0)
    (h : ¬ mvpolyDef_160 ![A, B]) :
    ∃ π : MvPolynomial (Fin N) ℤ, Prime π ∧ 0 < π.totalDegree ∧ π ∣ A ∧ π ∣ B := by
  unfold mvpolyDef_160 at h
  push Not at h
  obtain ⟨q, hq, h_step_22354⟩ := h
  have hinj : Function.Injective (map (σ := Fin N) (Int.castRingHom ℚ)) :=
    map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))
  have h_step_290 : q ∣ A.map (Int.castRingHom ℚ) := by simpa using hq 0
  have h_step_40234 : q ∣ B.map (Int.castRingHom ℚ) := by simpa using hq 1
  have h_step_5902 : A.map (Int.castRingHom ℚ) ≠ 0 := fun h0 => hA (hinj (by rw [h0, map_zero]))
  have aux_sym_2439 : q ≠ 0 := by
    rintro rfl
    exact h_step_5902 (zero_dvd_iff.mp h_step_290)
  have h_step_32603 : 0 < q.totalDegree := by
    by_contra h0
    apply h_step_22354
    have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h0)
    rw [isUnit_iff_totalDegree_of_isReduced]
    refine ⟨isUnit_iff_ne_zero.mpr fun hc => aux_sym_2439 ?_, Nat.eq_zero_of_not_pos h0⟩
    rw [hC, hc, C_0]
  obtain ⟨q₁, m, hm, hq₁⟩ := aux_lem_30147 q
  have h_step_11277 : q₁.totalDegree = q.totalDegree := by
    rw [← mvpoly_eq_lem_181, hq₁, totalDegree_mul_of_isDomain (by simpa using hm) aux_sym_2439,
      totalDegree_C, zero_add]
  obtain ⟨π, hπ, h_step_27199, h_step_14037⟩ := mvpoly_prime_lt_lem_2 (h_step_11277 ▸ h_step_32603)
  have key : ∀ P : MvPolynomial (Fin N) ℤ, q ∣ P.map (Int.castRingHom ℚ) → π ∣ P := by
    rintro P ⟨r, hr⟩
    obtain ⟨r₁, k, hk, hr₁⟩ := aux_lem_30147 r
    have aux_sym_8200 : q₁ * r₁ = C (m * k) * P := by
      apply hinj
      simp only [map_mul, map_C, hq₁, hr₁, hr]
      simp only [eq_intCast]
      ring
    have hπ' : π ∣ C (m * k) * P := aux_sym_8200 ▸ dvd_mul_of_dvd_left h_step_14037 r₁
    rcases hπ.dvd_or_dvd hπ' with hc | hc
    · have := totalDegree_le_of_dvd_of_isDomain hc (by simpa using mul_ne_zero hm hk)
      rw [totalDegree_C] at this
      omega
    · exact hc
  exact ⟨π, hπ, h_step_27199, key A h_step_290, key B h_step_40234⟩

private theorem mvpoly_ne_zero_lem_33 {N : ℕ} (d : ℕ) :
    ∀ A B : MvPolynomial (Fin N) ℤ, A ≠ 0 → A.totalDegree ≤ d →
      ∃ g a b : MvPolynomial (Fin N) ℤ, A = g * a ∧ B = g * b ∧ mvpolyDef_160 ![a, b] := by
  induction d with
  | zero =>
    intro A B hA hd
    refine ⟨1, A, B, (one_mul A).symm, (one_mul B).symm, ?_⟩
    by_contra h
    obtain ⟨π, -, h_step_27199, h_step_44733, -⟩ := mvpoly_prime_lt_lem hA h
    have := totalDegree_le_of_dvd_of_isDomain h_step_44733 hA
    omega
  | succ d ih =>
    intro A B hA hd
    by_cases h : mvpolyDef_160 ![A, B]
    · exact ⟨1, A, B, (one_mul A).symm, (one_mul B).symm, h⟩
    obtain ⟨π, hπ, h_step_27199, ⟨A', rfl⟩, ⟨B', rfl⟩⟩ := mvpoly_prime_lt_lem hA h
    have hA' : A' ≠ 0 := right_ne_zero_of_mul hA
    have aux_sym_8921 := totalDegree_mul_of_isDomain hπ.ne_zero hA'
    obtain ⟨g, a, b, rfl, rfl, hab⟩ := ih A' B' hA' (by omega)
    exact ⟨π * g, a, b, by ring, by ring, hab⟩

private theorem of_mvpoly_lem_235 {σ : Type*} {e e' H H' : ℕ} {P : MvPolynomial σ ℤ}
    (h : AuxNs5898 e H P) (he : e ≤ e') (hH : H ≤ H') : AuxNs5898 e' H' P :=
  ⟨h.1.trans he, fun s => (h.2 s).trans (by exact_mod_cast hH)⟩

private theorem aux_le_lem_4894 (n e H : ℕ) : H ≤ auxDef_13239 n e H := by
  unfold auxDef_13239
  have h1 : 1 ≤ 2 ^ ((e + 1) ^ n) := Nat.one_le_two_pow
  have h2 : 1 ≤ (e + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos e)
  calc H = 1 * (1 * H) := by ring
    _ ≤ _ := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 le_rfl)

private theorem aux_eq_lem_9815 (s n e H : ℕ) :
    auxDef_8718 (s + 1) n e H = (auxDef_2175 e + 1) ^ n *
      auxDef_10940 n e (auxDef_13239 (n + 1) e H) *
        auxDef_8718 s n e (auxDef_13239 (n + 1) e H) + H := rfl

private theorem aux_le_lem_9739 (n e s : ℕ) :
    ∀ H, auxDef_8718 s n e H ≤ auxDef_8718 (s + 1) n e H := by
  induction s with
  | zero =>
    intro H
    rw [aux_eq_lem_9815]
    exact Nat.le_add_left _ _
  | succ s ih =>
    intro H
    rw [aux_eq_lem_9815 s, aux_eq_lem_9815 (s + 1)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (ih _)) _

private theorem mvpoly_sum_ne_zero_lem_2 (aux_sym_8200 : mvpolyDef_32) (h_step_44935 : mvpolyDef_294)
    (h_step_16059 : mvpolyDef_227) (n e : ℕ) :
    ∀ (s : ℕ) (G : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ) (H : ℕ), mvpolyDef_160 G →
      (∀ i, AuxNs5898 e H (G i)) →
        ∃ (u : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
          ∑ i, u i * G i = rename Fin.succ R ∧
          AuxNs5898 (auxDef_14080 (s + 1) e) (auxDef_8718 (s + 1) n e H) R := by
  intro s
  induction s with
  | zero =>
    intro G H hG hsize
    have hu : IsUnit ((G 0).map (Int.castRingHom ℚ)) :=
      hG _ (Fin.forall_fin_succ.mpr ⟨dvd_rfl, fun i => i.elim0⟩)
    have aux_sym_8921 : (G 0).totalDegree = 0 := by
      rw [← mvpoly_eq_lem_181]
      exact (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have h_step_41509 : G 0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hu
      exact not_isUnit_zero hu
    have hC := totalDegree_eq_zero_iff_eq_C.mp aux_sym_8921
    have hR : C ((G 0).coeff 0) ≠ (0 : MvPolynomial (Fin n) ℤ) := fun h =>
      h_step_41509 (hC.trans (by rw [C_eq_zero] at h ⊢; exact h))
    refine ⟨fun _ => 1, C ((G 0).coeff 0), hR, ?_, ?_⟩
    · rw [Fin.sum_univ_one, one_mul, rename_C]
      exact hC
    · refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, fun m => ?_⟩
      have hH : H ≤ auxDef_8718 (0 + 1) n e H := by
        rw [aux_eq_lem_9815]
        exact Nat.le_add_left _ _
      rw [coeff_C]
      split_ifs
      · exact ((hsize 0).2 0).trans (by exact_mod_cast hH)
      · simp
  | succ s ih =>
    intro G H hG hsize
    by_cases h_step_41509 : G 0 = 0
    · have htail : mvpolyDef_160 fun i : Fin (s + 1) => G i.succ := by
        intro q hq
        refine hG q (Fin.forall_fin_succ.mpr ⟨?_, hq⟩)
        rw [h_step_41509, map_zero]
        exact dvd_zero q
      obtain ⟨u, R, hR, hsum, h_step_32972⟩ := ih (fun i => G i.succ) H htail fun i => hsize _
      refine ⟨Fin.cons 0 u, R, hR, ?_, of_mvpoly_lem_235 h_step_32972 ?_ (aux_le_lem_9739 n e _ H)⟩
      · rw [Fin.sum_univ_succ]
        simpa [h_step_41509] using hsum
      · unfold auxDef_14080
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    obtain ⟨g, a₀, a₁, h0, h1, hcop⟩ := mvpoly_ne_zero_lem_33 _ (G 0) (G 1) h_step_41509 le_rfl
    have hg0 : g ≠ 0 := left_ne_zero_of_mul (h0 ▸ h_step_41509)
    have h_step_12508 : AuxNs5898 e (auxDef_13239 (n + 1) e H) g :=
      h_step_44935 (n + 1) (G 0) g a₀ e H h0 h_step_41509 (hsize 0)
    have h_step_43970 : AuxNs5898 e (auxDef_13239 (n + 1) e H) a₀ :=
      h_step_44935 (n + 1) (G 0) a₀ g e H (by rw [h0, mul_comm]) h_step_41509 (hsize 0)
    have h_step_14295 : AuxNs5898 e (auxDef_13239 (n + 1) e H) a₁ := by
      by_cases aux_sym_4939 : G 1 = 0
      · have ha : a₁ = 0 := (mul_eq_zero.mp (h1.symm.trans aux_sym_4939)).resolve_left hg0
        subst ha
        exact ⟨by simp, fun m => by simp⟩
      · exact h_step_44935 (n + 1) (G 1) a₁ g e H (by rw [h1, mul_comm]) aux_sym_4939 (hsize 1)
    obtain ⟨α, β, r, hr, hαβ, h_step_52135⟩ :=
      h_step_16059 n a₀ a₁ e (auxDef_13239 (n + 1) e H) hcop h_step_43970 h_step_14295
    let F : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons g fun i => G i.succ.succ
    have h_step_27945 : mvpolyDef_160 F := by
      intro q hq
      apply hG q
      have h_step_21268 : q ∣ g.map (Int.castRingHom ℚ) := by simpa [F] using hq 0
      refine Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_succ.mpr ⟨?_, fun i => ?_⟩⟩
      · rw [h0, map_mul]
        exact h_step_21268.mul_right _
      · rw [Fin.succ_zero_eq_one, h1, map_mul]
        exact h_step_21268.mul_right _
      · simpa [F] using hq i.succ
    have h_step_36034 : ∀ i, AuxNs5898 e (auxDef_13239 (n + 1) e H) (F i) := by
      refine Fin.forall_fin_succ.mpr ⟨?_, fun i => ?_⟩
      · simpa [F] using h_step_12508
      · simpa [F] using of_mvpoly_lem_235 (hsize _) le_rfl (aux_le_lem_4894 _ _ _)
    obtain ⟨w, R', hR', h_step_17794, h_step_36494⟩ := ih F (auxDef_13239 (n + 1) e H) h_step_27945 h_step_36034
    refine ⟨Fin.cons (w 0 * α) (Fin.cons (w 0 * β) fun i => rename Fin.succ r * w i.succ),
      r * R', mul_ne_zero hr hR', ?_, ?_⟩
    · rw [map_mul, ← h_step_17794]
      simp only [Fin.sum_univ_succ, F, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one, h0,
        h1]
      rw [mul_add, Finset.mul_sum]
      simp only [mul_assoc]
      rw [← hαβ]
      ring
    · refine of_mvpoly_lem_235 (aux_sym_8200 n r R' _ _ _ _ h_step_52135 h_step_36494) (le_of_eq ?_) ?_
      · unfold auxDef_14080
        ring
      · rw [aux_eq_lem_9815 (s + 1)]
        exact Nat.le_add_right _ _

theorem aux_lem_9985 : auxDef_5241 := by
  intro aux_sym_8200 h_step_44935 h_step_16059 n s G e H hG hsize
  cases s with
  | zero =>
    exfalso
    have hu : IsUnit (X 0 : MvPolynomial (Fin (n + 1)) ℚ) := hG _ fun i => i.elim0
    have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [totalDegree_X] at this
    exact one_ne_zero this
  | succ s => exact mvpoly_sum_ne_zero_lem_2 aux_sym_8200 h_step_44935 h_step_16059 n e s G H hG hsize

end AuxNs3019.AuxNs5030
