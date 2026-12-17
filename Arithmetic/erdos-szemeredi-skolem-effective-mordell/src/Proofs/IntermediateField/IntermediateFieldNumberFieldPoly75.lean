module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe41

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_4157 Finset
open AuxNs6523
namespace AuxNs6523

section auxDef_1642
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem aux_lem_21971 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : aux_sym_96 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, aux_sym_8526⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_14542.trans hg,
    fun i j => (h_step_17840 i j).trans hH, fun j => (h_step_4549 j).trans hH, aux_sym_8526⟩

theorem alg_hom_lem_25 (t y : K) (c : F) : aux_sym_96 F t y 0 (ht c) (algebraMap F K c) := by
  refine ⟨C (C c), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_,
    by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_C]
      split_ifs
      · exact le_rfl
      · simp [aux_sym_6339]
    · simp [aux_sym_6339]
  · rw [coeff_one]
    split_ifs <;> simp [aux_sym_6339]

theorem aux_lem_31758 (t y : K) : aux_sym_96 F t y 1 0 t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  · rw [coeff_one]
    split_ifs <;> simp

theorem le_of_number_field_poly_lem_3 {F : Type} [Field F] [NumberField F] (n : ℕ) {p : F[X]}
    {aux_sym_5258 : ℝ} (h : ∀ j, ht (p.coeff j) ≤ aux_sym_5258) : aux_decl_1023 n p ≤ (n + 1) * aux_sym_5258 := by
  refine (coeff_sum_le_of_poly_lem n p).trans ?_
  calc ∑ i : Fin (n + 1), ht (p.coeff i) ≤ ∑ _i : Fin (n + 1), aux_sym_5258 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (n + 1) * aux_sym_5258 := by simp

theorem log_le_lem_484 {a b L : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    Real.log ((a * b : ℕ)) ≤ 2 * Real.log (L : ℕ) := by
  rcases Nat.eq_zero_or_pos (a * b) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    have := Real.log_natCast_nonneg L
    linarith
  · have h2 : a * b ≤ L ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul ha hb
    have h3 : Real.log ((L : ℝ) ^ 2) = 2 * Real.log (L : ℝ) := by
      rw [Real.log_pow]; norm_num
    rw [← h3]
    apply Real.log_le_log (by exact_mod_cast h)
    exact_mod_cast h2

theorem aux_le_lem_10543 {c g H Hc aux_sym_5128 : ℝ} (hc : 0 ≤ c) (hg : 1 ≤ g) (hH : 0 ≤ H)
    (h_step_3871 : 0 ≤ Hc) (hL : 0 ≤ aux_sym_5128) :
    2 * Hc + (c * ((g + 1) * H) + c * (2 * aux_sym_5128)) + 2 * aux_sym_5128 ≤
        (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * aux_sym_5128) ∧
      c * ((g + 1) * Hc + c * ((g + 1) * H) + (g + 1) * H + (c + 2) * (2 * aux_sym_5128)) + c * (2 * aux_sym_5128) ≤
        (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * aux_sym_5128) := by
  have hcg : 0 ≤ c * g := mul_nonneg hc (by linarith)
  have h_step_24178 : 0 ≤ (g + 1) * H := mul_nonneg (by linarith) hH
  constructor
  · have e : (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * aux_sym_5128) -
        (2 * Hc + (c * ((g + 1) * H) + c * (2 * aux_sym_5128)) + 2 * aux_sym_5128) =
        Hc * (c * g + c + (g - 1)) + (g + 1) * H * (c ^ 2 + c + 1) + 2 * (c + 1) ^ 2 * aux_sym_5128 := by
      ring
    have t1 : 0 ≤ Hc * (c * g + c + (g - 1)) := mul_nonneg h_step_3871 (by linarith)
    have t2 : 0 ≤ (g + 1) * H * (c ^ 2 + c + 1) :=
      mul_nonneg h_step_24178 (add_nonneg (add_nonneg (sq_nonneg c) hc) zero_le_one)
    have aux_sym_9222 : 0 ≤ 2 * (c + 1) ^ 2 * aux_sym_5128 := mul_nonneg (by positivity) hL
    linarith
  · have e : (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * aux_sym_5128) -
        (c * ((g + 1) * Hc + c * ((g + 1) * H) + (g + 1) * H + (c + 2) * (2 * aux_sym_5128)) + c * (2 * aux_sym_5128)) =
        (g + 1) * Hc + (c + 1) * ((g + 1) * H) + 4 * aux_sym_5128 := by
      ring
    have t1 : 0 ≤ (g + 1) * Hc := mul_nonneg (by linarith) h_step_3871
    have t2 : 0 ≤ (c + 1) * ((g + 1) * H) := mul_nonneg (by linarith) h_step_24178
    linarith

theorem log_card_of_poly_lem {ι : Type} [Fintype ι] {t y : K}
    (aux_sym_6778 : Transcendental F t) {g : ℕ} (hg : 1 ≤ g) {H Hc : ℝ} (hH : 0 ≤ H) (h_step_3871 : 0 ≤ Hc)
    (f : ι → K) (hf : ∀ l, aux_sym_96 F t y g H (f l)) (P : ι → F[X]) (hP : ∀ l, (P l).natDegree ≤ g)
    (h_step_35345 : ∀ l j, ht ((P l).coeff j) ≤ Hc) (E : F[X]) (h_step_4308 : E ≠ 0) (hE : E.natDegree ≤ 1)
    (h_step_29080 : ∀ j, ht (E.coeff j) ≤ Hc) :
    aux_sym_96 F t y ((Fintype.card ι + 2) * g + 1)
      ((Fintype.card ι + 1) * ((g + 1) * (Hc + (Fintype.card ι + 1) * H) +
        2 * (Fintype.card ι + 2) * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ))))
      ((∑ l, aeval t (P l) * f l) / aeval t E) := by
  classical
  choose A B hB hA h_step_14542 h_step_17840 h_step_4549 aux_sym_8526 using hf
  obtain ⟨Q, hQ⟩ : ∃ Q : ι → F[X], Q = fun l => ∏ l', if l' = l then (1 : F[X]) else B l' :=
    ⟨_, rfl⟩
  have h_step_31211 : aeval t E ≠ 0 := fun h => aux_sym_6778 ⟨E, h_step_4308, h⟩
  have hcard : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  have h_step_16276 : ∀ l, Q l * B l = ∏ l', B l' := by
    intro l
    have h1 : B l = ∏ l', if l' = l then B l' else 1 := by simp
    rw [hQ, h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l' _ => ?_
    split_ifs with h <;> simp [h]
  have h_step_17269 : ∀ l, (Q l).natDegree ≤ Fintype.card ι * g := by
    intro l
    rw [hQ]
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun l' _ => by
      split_ifs <;> simp [h_step_14542]).trans (by simp))
  have h_step_37443 : (∏ l', B l').natDegree ≤ Fintype.card ι * g :=
    (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun l' _ => h_step_14542 l').trans
      (by simp))
  have h_step_36023 : ∀ i, (∑ l, C (P l * Q l) * A l).coeff i = ∑ l, P l * Q l * (A l).coeff i := by
    intro i
    rw [finsetSum_coeff]
    simp only [coeff_C_mul]
  have h_step_54356 : ∀ i l, (P l * Q l * (A l).coeff i).natDegree ≤ g + Fintype.card ι * g + g :=
    fun i l => natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
      (add_le_add (hP l) (h_step_17269 l))) ((hA l).2 i))
  have hpQ : ∀ l, aux_decl_1023 (Fintype.card ι * g) (Q l) ≤ Fintype.card ι * ((g + 1) * H) +
      Fintype.card ι * Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) := by
    intro l
    have h := log_card_le_of_poly_lem Finset.univ (fun l' => if l' = l then (1 : F[X]) else B l') g
      (fun l' _ => by split_ifs <;> simp [h_step_14542])
    rw [hcard] at h
    have h2 : ∑ l' ∈ Finset.univ, aux_decl_1023 g (if l' = l then (1 : F[X]) else B l') ≤
        ∑ _l' ∈ (Finset.univ : Finset ι), (g + 1) * H := by
      refine Finset.sum_le_sum fun l' _ => ?_
      split_ifs
      · exact le_of_number_field_poly_lem_3 g fun j => by rw [coeff_one]; split_ifs <;> simp [hH]
      · exact le_of_number_field_poly_lem_3 g (h_step_4549 l')
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h2
    rw [hQ]
    beta_reduce at h ⊢
    linarith
  refine ⟨∑ l, C (P l * Q l) * A l, E * ∏ l, B l,
    mul_ne_zero h_step_4308 (Finset.prod_ne_zero_iff.mpr fun l _ => hB l), ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun l _ =>
      (natDegree_C_mul_le _ _).trans ((hA l).1.trans (by nlinarith))
  · rw [h_step_36023 i]
    exact natDegree_sum_le_of_forall_le _ _ fun l _ => (h_step_54356 i l).trans (by nlinarith)
  · exact natDegree_mul_le.trans (by nlinarith)
  · rw [h_step_36023 i]
    have h_step_4324 : (∑ l, P l * Q l * (A l).coeff i).natDegree ≤ g + Fintype.card ι * g + g :=
      natDegree_sum_le_of_forall_le _ _ fun l _ => h_step_54356 i l
    have h1 := coeff_le_of_poly_lem_36 h_step_4324 j
    have h2 := log_card_le_of_poly_lem_2 Finset.univ (fun l => P l * Q l * (A l).coeff i)
      (g + Fintype.card ι * g + g)
    rw [hcard] at h2
    have h_step_48459 := Real.log_natCast_nonneg ((Fintype.card ι + 2) * g + 2)
    have aux_sym_966 : Real.log (((g + Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_le_lem_484 (by nlinarith) (by nlinarith)
    have h_step_35810 : Real.log (((g + 2) * (Fintype.card ι * g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_le_lem_484 (by nlinarith) (by nlinarith)
    have h_step_4615 : Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_le_lem_484 (by nlinarith) (by nlinarith)
    have aux_sym_9989 : Real.log (((g + Fintype.card ι * g + g + 2) * (g + Fintype.card ι * g + g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_le_lem_484 (by nlinarith) (by nlinarith)
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h_step_12338 : ∀ l, aux_decl_1023 (g + Fintype.card ι * g + g) (P l * Q l * (A l).coeff i) ≤
        (g + 1) * Hc + Fintype.card ι * ((g + 1) * H) + (g + 1) * H +
          (Fintype.card ι + 2) * (2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ))) := by
      intro l
      have m1 := log_le_of_poly_lem (natDegree_mul_le.trans (add_le_add (hP l) (h_step_17269 l)))
        ((hA l).2 i)
      have aux_sym_1112 := log_le_of_poly_lem (hP l) (h_step_17269 l)
      have q := hpQ l
      have p1 := le_of_number_field_poly_lem_3 g (h_step_35345 l)
      have a1 := le_of_number_field_poly_lem_3 g (fun j => h_step_17840 l i j)
      have h_step_50111 := mul_le_mul_of_nonneg_left h_step_4615 hc0
      linarith
    have hs : ∑ l ∈ Finset.univ, aux_decl_1023 (g + Fintype.card ι * g + g) (P l * Q l * (A l).coeff i) ≤
        ∑ _l ∈ (Finset.univ : Finset ι), ((g + 1) * Hc + Fintype.card ι * ((g + 1) * H) +
          (g + 1) * H + (Fintype.card ι + 2) * (2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)))) :=
      Finset.sum_le_sum fun l _ => h_step_12338 l
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hs
    have h_step_51296 := mul_le_mul_of_nonneg_left aux_sym_9989 hc0
    have hb := (aux_le_lem_10543 (c := (Fintype.card ι : ℝ)) (g := (g : ℝ)) hc0
      (by exact_mod_cast hg) hH h_step_3871 h_step_48459).2
    linarith
  · have hN : (E * ∏ l', B l').natDegree ≤ 1 + Fintype.card ι * g :=
      natDegree_mul_le.trans (add_le_add hE h_step_37443)
    have h1 := coeff_le_of_poly_lem_36 hN j
    have h2 := log_le_of_poly_lem hE h_step_37443
    have h3 := log_card_le_of_poly_lem Finset.univ B g (fun l _ => h_step_14542 l)
    rw [hcard] at h3
    have h4 : ∑ l ∈ Finset.univ, aux_decl_1023 g (B l) ≤ ∑ _l ∈ (Finset.univ : Finset ι), (g + 1) * H :=
      Finset.sum_le_sum fun l _ => le_of_number_field_poly_lem_3 g (h_step_4549 l)
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h4
    have h5 := le_of_number_field_poly_lem_3 1 h_step_29080
    norm_num at h5
    have h_step_48459 := Real.log_natCast_nonneg ((Fintype.card ι + 2) * g + 2)
    have l1 : Real.log (((1 + 2) * (Fintype.card ι * g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_le_lem_484 (by nlinarith) (by nlinarith)
    have aux_sym_1247 : Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_le_lem_484 (by nlinarith) (by nlinarith)
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have aux_sym_2187 := mul_le_mul_of_nonneg_left aux_sym_1247 hc0
    have hb := (aux_le_lem_10543 (c := (Fintype.card ι : ℝ)) (g := (g : ℝ)) hc0
      (by exact_mod_cast hg) hH h_step_3871 h_step_48459).1
    linarith
  · have key : ∀ l, aeval t (P l * Q l) * (aeval t (B l) * f l) =
        aeval t (∏ l', B l') * (aeval t (P l) * f l) := by
      intro l
      rw [← h_step_16276 l]
      simp only [map_mul]
      ring
    rw [eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C]
    simp only [← aux_sym_8526]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [key]
    rw [← Finset.mul_sum, map_mul]
    field_simp

theorem coeff_le_of_poly_lem_2 {F : Type} [Field F] [NumberField F] {p : F[X]} {H : ℝ}
    (hH : 0 ≤ H) (hp : ∀ j, ht (p.coeff j) ≤ H) (j : ℕ) : ht ((X * p).coeff j) ≤ H := by
  cases j with
  | zero => simpa [coeff_X_mul_zero] using hH
  | succ n => rw [coeff_X_mul]; exact hp n

theorem log_coeff_le_of_number_field_lem {F : Type} [Field F] [NumberField F] {E p : F[X]}
    {H aux_sym_9913 : ℝ} (hH : 0 ≤ H) (hE : E.natDegree ≤ 1) (h_step_29080 : ∀ j, ht (E.coeff j) ≤ aux_sym_9913)
    (hp : ∀ j, ht (p.coeff j) ≤ H) (j : ℕ) :
    ht ((E * p).coeff j) ≤ 2 * (H + aux_sym_9913) + Real.log 2 := by
  have h_step_42209 := Polynomial.eq_X_add_C_of_natDegree_le_one hE
  have h2 : (C (E.coeff 1) * X + C (E.coeff 0)) * p = C (E.coeff 1) * (X * p) + C (E.coeff 0) * p := by
    ring
  rw [h_step_42209, h2, coeff_add, coeff_C_mul, coeff_C_mul]
  have h3 := aux_le_lem_992 (E.coeff 1 * (X * p).coeff j) (E.coeff 0 * p.coeff j)
  have h4 := aux_sym_8418 (E.coeff 1) ((X * p).coeff j)
  have h5 := aux_sym_8418 (E.coeff 0) (p.coeff j)
  have aux_sym_10106 := coeff_le_of_poly_lem_2 hH hp j
  linarith [h_step_29080 0, h_step_29080 1, hp j]

theorem alg_hom_log_of_poly_lem {t y f₀ : K} (aux_sym_6778 : Transcendental F t) {g : ℕ} {H aux_sym_9913 : ℝ}
    (hH : 0 ≤ H) (h_step_29811 : 0 ≤ aux_sym_9913) (hf : aux_sym_96 F t y g H f₀) (c : F) (E : F[X]) (h_step_4308 : E ≠ 0)
    (hE : E.natDegree ≤ 1) (h_step_29080 : ∀ j, ht (E.coeff j) ≤ aux_sym_9913) :
    aux_sym_96 F t y (g + 1) (2 * (H + aux_sym_9913) + ht c + Real.log 2) (algebraMap F K c * f₀ / aeval t E) := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, aux_sym_8526⟩ := hf
  have h_step_31211 : aeval t E ≠ 0 := fun h => aux_sym_6778 ⟨E, h_step_4308, h⟩
  have aux_sym_7560 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc := aux_sym_6339 c
  refine ⟨C (C c) * A, E * B, mul_ne_zero h_step_4308 hB, ⟨?_, fun i => ?_⟩, ?_, fun i j => ?_,
    fun j => ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (Nat.le_succ g))
  · rw [coeff_C_mul]
    exact (natDegree_C_mul_le _ _).trans ((hA.2 i).trans (Nat.le_succ _))
  · exact natDegree_mul_le.trans (by omega)
  · rw [coeff_C_mul, coeff_C_mul]
    have := aux_sym_8418 c ((A.coeff i).coeff j)
    linarith [h_step_17840 i j]
  · have := log_coeff_le_of_number_field_lem hH hE h_step_29080 h_step_4549 j
    linarith
  · rw [eval₂_mul, eval₂_C, ← aux_sym_8526, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    field_simp

end auxDef_1642

end AuxNs6523
end AuxNs3019.AuxNs6255
