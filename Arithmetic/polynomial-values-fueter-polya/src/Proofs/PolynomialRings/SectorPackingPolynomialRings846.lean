module
public import Proofs.PolynomialRings.SectorPacking

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.SectorPacking
open MvPolynomial Filter Topology Arithmetic2.Deduction.BinaryValues
open scoped Polynomial

private abbrev polynomialRingsDef_846 : Subring ℚ := (Int.castRingHom ℚ).range

private theorem polynomial_rings_eq_of_poly_lem_16 {f : BinaryPolynomial} {p q : ℚ[X]} (h : aeval ![p, q] f = Polynomial.X) (r : ℚ) :
    ev f (p.eval r, q.eval r) = r := by
  have h2 := congrArg (Polynomial.eval r) h
  rw [aeval_def, polynomial_eval_eval₂, Polynomial.eval_X] at h2
  have e1 : (Polynomial.evalRingHom r).comp (algebraMap ℚ ℚ[X]) = RingHom.id ℚ :=
    RingHom.ext_rat _ _
  have e2 : (fun s => Polynomial.eval r (![p, q] s)) = ![p.eval r, q.eval r] := by
    funext i
    fin_cases i <;> rfl
  rw [e1, e2] at h2
  exact h2

private def IsCoeffNatDegProdLtPred (p : ℚ[X]) : ℕ := ∏ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).den

private theorem coeff_lt_lem_56 (p : ℚ[X]) : 0 < IsCoeffNatDegProdLtPred p :=
  Finset.prod_pos fun i _ => (p.coeff i).den_pos

private theorem poly_coeff_nat_deg_lt_lem (p : ℚ[X]) (i : ℕ) : (p.coeff i).den ∣ IsCoeffNatDegProdLtPred p := by
  by_cases hi : i < p.natDegree + 1
  · exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private theorem polynomial_rings_mem_of_coeff_lem_8 (p : ℚ[X]) (D : ℕ) (hD : ∀ i, (p.coeff i).den ∣ D) (n : ℕ) :
    p.eval ((n : ℚ) + D) - p.eval (n : ℚ) ∈ polynomialRingsDef_846 := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Subring.sum_mem _ fun i _ => ?_
  obtain ⟨m, hm⟩ : (D : ℤ) ∣ ((n : ℤ) + D) ^ i - (n : ℤ) ^ i := by
    simpa using sub_dvd_pow_sub_pow ((n : ℤ) + D) (n : ℤ) i
  obtain ⟨e, he⟩ := hD i
  have hm' : ((n : ℚ) + D) ^ i - (n : ℚ) ^ i = (D : ℚ) * m := by exact_mod_cast hm
  refine ⟨(p.coeff i).num * e * m, ?_⟩
  rw [← mul_sub, hm', he]
  simp only [eq_intCast, Int.cast_mul, Nat.cast_mul]
  rw [← Rat.mul_den_eq_num]
  push_cast
  ring

private theorem polynomial_rings_iff_of_coeff_lem_2 (p : ℚ[X]) (D : ℕ) (hD : ∀ i, (p.coeff i).den ∣ D) (n : ℕ) :
    p.eval (n : ℚ) ∈ polynomialRingsDef_846 ↔ p.eval ((n : ℚ) + D) ∈ polynomialRingsDef_846 := by
  have h := polynomial_rings_mem_of_coeff_lem_8 p D hD n
  rw [← sub_add_cancel (p.eval ((n : ℚ) + D)) (p.eval (n : ℚ)), add_mem_cancel_left h]

private theorem polynomial_rings_lt_lem_72 (p : ℝ[X]) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n : ℝ)) ∨ ∀ᶠ n : ℕ in atTop, p.eval (n : ℝ) < 0 := by
  by_cases IsPolyCoeffNatDegLePred6 : 0 < p.degree
  · rcases le_or_gt 0 p.leadingCoeff with hc | hc
    · left
      exact ((Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p IsPolyCoeffNatDegLePred6 hc).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 0)
    · right
      exact ((Polynomial.tendsto_atBot_of_leadingCoeff_nonpos p IsPolyCoeffNatDegLePred6 hc.le).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_lt_atBot 0)
  · rw [Polynomial.eq_C_of_degree_le_zero (not_lt.mp IsPolyCoeffNatDegLePred6)]
    simp only [Polynomial.eval_C]
    rcases le_or_gt 0 (p.coeff 0) with hc | hc
    · exact Or.inl (Eventually.of_forall fun _ => hc)
    · exact Or.inr (Eventually.of_forall fun _ => hc)

private theorem polynomial_rings_iff_lem_38 (p : ℝ[X]) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, (0 ≤ p.eval (n : ℝ) ↔ 0 ≤ p.eval ((n : ℝ) + D)) := by
  have hs : ∀ {P : ℕ → Prop}, (∀ᶠ n in atTop, P n) → ∀ᶠ n in atTop, P (n + D) :=
    fun h => (tendsto_add_atTop_nat D).eventually h
  rcases polynomial_rings_lt_lem_72 p with h | h
  · filter_upwards [h, hs h] with n h1 h2
    push_cast at h2
    exact iff_of_true h1 h2
  · filter_upwards [h, hs h] with n h1 h2
    push_cast at h2
    exact iff_of_false (not_le.mpr h1) (not_le.mpr h2)

private theorem matrix_linear_eq_of_mvpoly_poly_lem_208 (p : ℚ[X]) (x : ℚ) :
    (p.map (Rat.castHom ℝ)).eval (x : ℝ) = ((p.eval x : ℚ) : ℝ) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_hom (Rat.castHom ℝ) x

private theorem poly_iff_lem_24 (α : ℝ) (l : ℚ[X] × ℚ[X]) (x : ℚ) :
    (l.1.eval x, l.2.eval x) ∈ IsAbsLePred38 α ↔
      0 ≤ (l.2.map (Rat.castHom ℝ)).eval (x : ℝ) ∧
        0 ≤ (Polynomial.C α * l.1.map (Rat.castHom ℝ) - l.2.map (Rat.castHom ℝ)).eval (x : ℝ) := by
  simp only [IsAbsLePred38, Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, matrix_linear_eq_of_mvpoly_poly_lem_208, sub_nonneg, Rat.cast_nonneg]

private def IsPolyIffPred6 (f : BinaryPolynomial) (α : ℝ) (L : Finset (ℚ[X] × ℚ[X])) (n : ℕ) : Prop :=
  ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsAbsLePred38 α ∧ val f z = n ∧
    (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

private theorem polynomial_rings_iff_of_poly_lem_2 {f : BinaryPolynomial} {α : ℝ} {L : Finset (ℚ[X] × ℚ[X])}
    (hL : ∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) (x : ℚ) (n : ℕ) (hx : x = n) :
    IsPolyIffPred6 f α L n ↔ ∃ l ∈ L, l.1.eval x ∈ polynomialRingsDef_846 ∧ l.2.eval x ∈ polynomialRingsDef_846 ∧
      (l.1.eval x, l.2.eval x) ∈ IsAbsLePred38 α := by
  subst hx
  constructor
  · rintro ⟨l, hl, z, h_step_hyp_3496, -, hz⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hz
    exact ⟨l, hl, ⟨z.1, by simp [h1]⟩, ⟨z.2, by simp [h2]⟩, hz ▸ h_step_hyp_3496⟩
  · rintro ⟨l, hl, ⟨a, ha⟩, ⟨b, hb⟩, hS⟩
    simp only [eq_intCast] at ha hb
    refine ⟨l, hl, (a, b), by simpa [ha, hb] using hS, ?_, by simp [ha, hb]⟩
    have := polynomial_rings_eq_of_poly_lem_16 (hL l hl) (n : ℚ)
    rw [← ha, ← hb] at this
    exact this

private theorem polynomial_rings_iff_of_poly_lem_4 {f : BinaryPolynomial} {α : ℝ} {L : Finset (ℚ[X] × ℚ[X])}
    (hL : ∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) :
    ∃ D n₁ : ℕ, 0 < D ∧ ∀ n, n₁ ≤ n → ∀ k : ℕ, (IsPolyIffPred6 f α L n ↔ IsPolyIffPred6 f α L (n + k * D)) := by
  let D := ∏ l ∈ L, (IsCoeffNatDegProdLtPred l.1 * IsCoeffNatDegProdLtPred l.2)
  have hD : 0 < D := Finset.prod_pos fun l _ => Nat.mul_pos (coeff_lt_lem_56 _) (coeff_lt_lem_56 _)
  have h_mem_hyp_2576 : ∀ l ∈ L, ∀ i, (l.1.coeff i).den ∣ D := fun l hl i =>
    (poly_coeff_nat_deg_lt_lem l.1 i).trans ((Dvd.intro _ rfl).trans (Finset.dvd_prod_of_mem _ hl))
  have h_prod_mem_hyp_12 : ∀ l ∈ L, ∀ i, (l.2.coeff i).den ∣ D := fun l hl i =>
    (poly_coeff_nat_deg_lt_lem l.2 i).trans ((Dvd.intro_left _ rfl).trans (Finset.dvd_prod_of_mem _ hl))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ n : ℕ in atTop, ∀ l ∈ L, ((l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ IsAbsLePred38 α ↔
      (l.1.eval ((n : ℚ) + D), l.2.eval ((n : ℚ) + D)) ∈ IsAbsLePred38 α) := by
    rw [eventually_all_finset]
    intro l _
    filter_upwards [polynomial_rings_iff_lem_38 (l.2.map (Rat.castHom ℝ)) D,
      polynomial_rings_iff_lem_38 (Polynomial.C α * l.1.map (Rat.castHom ℝ) - l.2.map (Rat.castHom ℝ)) D]
      with n h1 h2
    rw [poly_iff_lem_24, poly_iff_lem_24]
    push_cast
    rw [h1, h2]
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp matrix_linear_eq_of_mvpoly_poly_lem_12
  refine ⟨D, n₁, hD, fun n hn k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih]
    have hnk : n₁ ≤ n + k * D := le_trans hn (Nat.le_add_right _ _)
    rw [polynomial_rings_iff_of_poly_lem_2 hL _ _ rfl, polynomial_rings_iff_of_poly_lem_2 hL (((n + k * D : ℕ) : ℚ) + D) (n + (k + 1) * D)
      (by push_cast; ring)]
    refine exists_congr fun l => and_congr_right fun hl => ?_
    rw [polynomial_rings_iff_of_coeff_lem_2 l.1 D (h_mem_hyp_2576 l hl), polynomial_rings_iff_of_coeff_lem_2 l.2 D (h_prod_mem_hyp_12 l hl), hn₁ _ hnk l hl]

open Classical in
private theorem polynomial_rings_prop_of_card_abs_lem_2 {f H : BinaryPolynomial} {α δ C C' : ℝ} {L : Finset (ℚ[X] × ℚ[X])}
    (hSp : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsAbsLePred38 α ∧
      val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N ^ (1 - δ))
    (h_step_hyp_40454 : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ, (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ,
      val H z = 0 ∧ val f z = r ∧ ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) →
      (T.card : ℝ) ≤ C' * N ^ (1 / 2 : ℝ))
    (core_arithmetic_eq_lem_7230 : ∀ n : ℕ, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsAbsLePred38 α ∧ val f z = n)
    (N : ℕ) (hN : 1 ≤ N) :
    (((Finset.range (N + 1)).filter fun n => ¬ IsPolyIffPred6 f α L n).card : ℝ) ≤
      C * (N : ℝ) ^ (1 - δ) + C' * (N : ℝ) ^ (1 / 2 : ℝ) := by
  choose z h_step_hyp_3496 hzf using core_arithmetic_eq_lem_7230
  set M := (Finset.range (N + 1)).filter fun n => ¬ IsPolyIffPred6 f α L n with hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hle : ∀ n ∈ M, |((val f (z n) : ℚ) : ℝ)| ≤ N := fun n hn => by
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    rw [hzf n, Rat.cast_natCast, Nat.abs_cast]
    exact_mod_cast Nat.lt_succ_iff.mp h
  have hA : ((M.filter fun n => ¬ val H (z n) = 0).card : ℝ) ≤ C * (N : ℝ) ^ (1 - δ) := by
    have hinj : Set.InjOn z (M.filter fun n => ¬ val H (z n) = 0) := fun a _ b _ hab => by
      have h := (hzf a).symm.trans ((congrArg (val f) hab).trans (hzf b))
      exact_mod_cast h
    rw [← Finset.card_image_of_injOn hinj]
    refine hSp N hN' _ fun w hw => ?_
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h_le_hyp_11278, hH⟩ := Finset.mem_filter.mp hn
    exact ⟨h_step_hyp_3496 n, hH, hle n h_le_hyp_11278⟩
  have hB : ((M.filter fun n => val H (z n) = 0).card : ℝ) ≤ C' * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have e := Finset.card_image_of_injective (M.filter fun n => val H (z n) = 0)
      (Nat.cast_injective (R := ℚ))
    rw [← e]
    refine h_step_hyp_40454 N hN' _ fun r hr => ?_
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨h_le_hyp_11278, hH⟩ := Finset.mem_filter.mp hn
    refine ⟨?_, z n, hH, hzf n, fun l hl heq =>
      (Finset.mem_filter.mp h_le_hyp_11278).2 ⟨l, hl, z n, h_step_hyp_3496 n, hzf n, heq⟩⟩
    simpa [hzf n] using hle n h_le_hyp_11278
  have e := Finset.card_filter_add_card_filter_not (s := M) (fun n => val H (z n) = 0)
  rw [← e]
  push_cast
  linarith

private theorem polynomial_rings_le_lem_716 (C C' δ P : ℝ) (hδ : 0 < δ) (hP : 0 < P) : ∃ x₀ : ℝ, ∀ N : ℝ, x₀ ≤ N →
    1 ≤ N → C * N ^ (1 - δ) + C' * N ^ (1 / 2 : ℝ) < N / P := by
  have ht : Tendsto (fun x : ℝ => |C| * x ^ (-δ) + |C'| * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hδ).const_mul |C|).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul |C'|)
    simpa using h
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (inv_pos.mpr hP)))
  refine ⟨x₀, fun N hN h1 => ?_⟩
  have h_le_hyp_1950 : 0 < N := by linarith
  have e1 : N ^ (1 - δ) = N * N ^ (-δ) := by
    rw [sub_eq_add_neg, Real.rpow_add h_le_hyp_1950, Real.rpow_one]
  have e2 : N ^ (1 / 2 : ℝ) = N * N ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_one_add' h_le_hyp_1950.le (by norm_num)]
    norm_num
  calc C * N ^ (1 - δ) + C' * N ^ (1 / 2 : ℝ)
      ≤ |C| * N ^ (1 - δ) + |C'| * N ^ (1 / 2 : ℝ) := by
        gcongr <;> exact le_abs_self _
    _ = N * (|C| * N ^ (-δ) + |C'| * N ^ (-(1 / 2 : ℝ))) := by rw [e1, e2]; ring
    _ < N * P⁻¹ := mul_lt_mul_of_pos_left (hx₀ N hN) h_le_hyp_1950
    _ = N / P := (div_eq_mul_inv N P).symm

theorem polynomial_rings_exists_lem_410 : IsPolynomialRingsEqPred1612 := by
  classical
  intro h_step_hyp_40454 f α hP hSp
  have core_arithmetic_eq_lem_7230 : ∀ n : ℕ, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsAbsLePred38 α ∧ val f z = n := fun n => by
    obtain ⟨z, hz, h_mem_hyp_3560⟩ := hP.2.surjOn ⟨n, rfl⟩
    exact ⟨z, hz, h_mem_hyp_3560⟩
  obtain ⟨H, δ, C, hH, hδ, h_step_hyp_9092⟩ := hSp
  obtain ⟨L, C', hL, h_step_hyp_47908⟩ := h_step_hyp_40454 f H hH
  obtain ⟨D, n₁, hD, hper⟩ := polynomial_rings_iff_of_poly_lem_4 (α := α) hL
  refine ⟨L, ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨m, hm, h_step_hyp_49642⟩ : ∃ m, n₁ + 1 ≤ m ∧ ¬ IsPolyIffPred6 f α L m := by
    by_contra h
    exact coeff_ne_zero_of_val_lem ⟨n₁ + 1, fun n hn => by_contra fun h' => h ⟨n, hn, h'⟩⟩
  obtain ⟨x₀, hx₀⟩ := polynomial_rings_le_lem_716 C C' δ ((m : ℝ) + D) hδ (by positivity)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈x₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨N, h_le_hyp_9864⟩ : ∃ N : ℕ, N = m + k * D := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by omega
  have hbound := polynomial_rings_prop_of_card_abs_lem_2 h_step_hyp_9092 h_step_hyp_47908 core_arithmetic_eq_lem_7230 N hN1
  have hcard : k + 1 ≤ ((Finset.range (N + 1)).filter fun n => ¬ IsPolyIffPred6 f α L n).card := by
    have h := Finset.card_le_card_of_injOn (s := Finset.range (k + 1))
      (t := (Finset.range (N + 1)).filter fun n => ¬ IsPolyIffPred6 f α L n) (fun j => m + j * D)
      (fun j hj => by
        have hj' := Finset.mem_range.mp hj
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ?_, fun h => h_step_hyp_49642 ((hper m (by omega) j).mpr h)⟩
        have : j * D ≤ k * D := Nat.mul_le_mul_right _ (by omega)
        change m + j * D < N + 1
        omega)
      (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hD (by simpa using hab))
    simpa using h
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (N : ℝ) / ((m : ℝ) + D) ≤ k + 1 := by
    rw [div_le_iff₀ (by positivity), h_le_hyp_9864]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) m),
      (Nat.cast_nonneg (α := ℝ) D)]
  have hx : x₀ ≤ N := by
    have h1 : x₀ ≤ k := hk ▸ Nat.le_ceil x₀
    have h2 : k ≤ N := by
      rw [h_le_hyp_9864]
      exact le_add_left (Nat.le_mul_of_pos_right k hD)
    exact h1.trans (by exact_mod_cast h2)
  have h_step_hyp_47216 := hx₀ N hx (by exact_mod_cast hN1)
  have h_card_le_hyp_198 :
      ((k : ℝ) + 1) ≤ (((Finset.range (N + 1)).filter fun n => ¬ IsPolyIffPred6 f α L n).card : ℝ) := by
    exact_mod_cast hcard
  linarith

end Arithmetic2.Deduction.SectorPacking
