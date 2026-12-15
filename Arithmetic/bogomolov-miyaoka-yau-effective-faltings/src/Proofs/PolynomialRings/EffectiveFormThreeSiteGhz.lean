import Proofs.AbelianHeights.AbelianHeightsNs320ComplexAnalyticEq

noncomputable section

namespace Arithmetic2.EffectiveForm

open Module DynamicalSetting Parshin AbelianHeightsNs320
open scoped Classical

namespace PolynomialRingsNs2230

variable {κ k : Type} [Fintype κ] [Field k] (p : MvPolynomial (Option κ) ℤ) (a : κ → k)

def threeSiteGhzOrWittVar : Polynomial k :=
  ∑ m ∈ p.support, Polynomial.monomial (m none) ((p.coeff m : k) * ∏ j, a j ^ m (some j))

theorem mvpoly_poly_eq_lem_934 {k' : Type} [Field k'] (σ : k →+* k') (t : k') :
    (threeSiteGhzOrWittVar p a).eval₂ σ t = MvPolynomial.aeval (fun o : Option κ => o.elim t (σ ∘ a)) p := by
  rw [threeSiteGhzOrWittVar, Polynomial.eval₂_finsetSum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.eval₂_monomial, Fintype.prod_option]
  simp [mul_comm, mul_assoc]

theorem convex_measure_le_lem_1108 {m : Option κ →₀ ℕ} (hm : m ∈ p.support) : m none + ∑ j, m (some j) ≤ p.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_option] at this

theorem poly_nat_deg_tot_deg_le_lem : (threeSiteGhzOrWittVar p a).natDegree ≤ p.totalDegree :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hm => (Polynomial.natDegree_monomial_le _).trans
    ((Nat.le_add_right _ _).trans (convex_measure_le_lem_1108 p hm))

theorem sum_le_lem_30 {ι : Type} {v : AbsoluteValue k ℝ} (sum_le_lem_288 : IsNonarchimedean v) (s : Finset ι) (f : ι → k) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (fun c => v c ≤ B) (fun c d hc hd => (sum_le_lem_288 c d).trans (max_le hc hd)) (by simpa using hB) h

theorem combinatorics_graph_le_of_fin_place_lem_2 (v : AbsoluteValue k ℝ) (c : ℤ) : v c ≤ c.natAbs ∧ (IsNonarchimedean v → v c ≤ 1) := by
  have : v c = v (c.natAbs : k) := by
    obtain ⟨n, rfl | rfl⟩ := c.eq_nat_or_neg <;> simp
  rw [this]
  exact ⟨v.apply_nat_le_self _, fun sum_le_lem_288 => sum_le_lem_288.apply_natCast_le_one (by simp) (by simp)⟩

theorem coeff_abs_le_of_finrank_lem (v : AbsoluteValue k ℝ) (i : ℕ) : v ((threeSiteGhzOrWittVar p a).coeff i) ≤
    (∑ m ∈ p.support, (p.coeff m).natAbs : ℕ) * max 1 (⨆ j, v (a j)) ^ p.totalDegree ∧
    (IsNonarchimedean v → v ((threeSiteGhzOrWittVar p a).coeff i) ≤ max 1 (⨆ j, v (a j)) ^ p.totalDegree) := by
  have h : ∀ m ∈ p.support, v ((Polynomial.monomial (m none) ((p.coeff m : k) * ∏ j, a j ^ m (some j))).coeff i) ≤
      v (p.coeff m) * max 1 (⨆ j, v (a j)) ^ p.totalDegree := fun m hm => by
    rw [Polynomial.coeff_monomial]
    split_ifs
    · rw [map_mul, map_prod]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ (le_max_left _ _)
        ((Nat.le_add_left _ _).trans (convex_measure_le_lem_1108 p hm)))) (v.nonneg _)
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => ?_
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (le_max_of_le_right (le_ciSup (Finite.bddAbove_range fun j => v (a j)) j)) _
    · rw [map_zero]; positivity
  rw [threeSiteGhzOrWittVar, Polynomial.finsetSum_coeff]
  refine ⟨(v.sum_le _ _).trans ?_, fun sum_le_lem_288 => sum_le_lem_30 sum_le_lem_288 _ _ (by positivity) fun m hm => (h m hm).trans ?_⟩
  · rw [Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => (h m hm).trans (mul_le_mul_of_nonneg_right (combinatorics_graph_le_of_fin_place_lem_2 v _).1 (by positivity))
  · exact mul_le_of_le_one_left (by positivity) ((combinatorics_graph_le_of_fin_place_lem_2 v _).2 sum_le_lem_288)

theorem norm_sum_le_lem_58 (v : AbsoluteValue k ℝ) {q : Polynomial k} {y : k} (hy : q.eval y = 0) {B : ℝ}
    (h : ∀ i, v (q.coeff i) ≤ B) : v q.leadingCoeff * max 1 (v y) ≤ (q.natDegree + 1) * B ∧
      (IsNonarchimedean v → v q.leadingCoeff * max 1 (v y) ≤ B) := by
  have hB : 0 ≤ B := (v.nonneg _).trans (h 0)
  have hd : 0 ≤ q.natDegree * B := by positivity
  rcases le_or_gt (v y) 1 with h1 | h1
  · rw [max_eq_left h1, mul_one]
    have : v q.leadingCoeff ≤ B := h _
    exact ⟨by linarith, fun _ => this⟩
  have p1 : 0 < v y := one_pos.trans h1
  have sumDef_200 := v.pos_iff.1 p1
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at hy
  have e : q.leadingCoeff * y = -∑ i ∈ Finset.range q.natDegree, q.coeff i * y ^ i * (y / y ^ q.natDegree) := by
    rw [← Finset.sum_mul, eq_neg_of_add_eq_zero_left hy, Polynomial.leadingCoeff]
    field_simp
  have t : ∀ i ∈ Finset.range q.natDegree, v (q.coeff i * y ^ i * (y / y ^ q.natDegree)) ≤ B := fun i hi => by
    rw [mul_assoc, ← mul_div_assoc, ← pow_succ, map_mul, map_div₀, map_pow, map_pow]
    exact (mul_le_of_le_one_right (v.nonneg _) ((div_le_one (by positivity)).2
      (pow_le_pow_right₀ h1.le (Finset.mem_range.1 hi)))).trans (h i)
  rw [max_eq_right h1.le, ← map_mul, e, v.map_neg]
  refine ⟨(v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B t).trans ?_), fun sum_le_lem_288 => sum_le_lem_30 sum_le_lem_288 _ _ hB t⟩
  rw [Finset.card_range, nsmul_eq_mul]
  linarith

theorem norm_iff_lem {y : k} (h0 : threeSiteGhzOrWittVar p a ≠ 0) (hy : (threeSiteGhzOrWittVar p a).eval y = 0) (v : AbsoluteValue k ℝ) :
    Real.log (v (threeSiteGhzOrWittVar p a).leadingCoeff) + Real.log (max 1 (v y)) ≤
      p.totalDegree * Real.log (max 1 (⨆ j, v (a j))) + (linear_recurrence_exists_of_abs_lem p + 1) ^ 2 ∧ (IsNonarchimedean v →
    Real.log (v (threeSiteGhzOrWittVar p a).leadingCoeff) + Real.log (max 1 (v y)) ≤
      p.totalDegree * Real.log (max 1 (⨆ j, v (a j)))) := by
  have p1 := v.pos (Polynomial.leadingCoeff_ne_zero.2 h0)
  rw [← Real.log_mul p1.ne' (by positivity), ← Real.log_pow]
  refine ⟨?_, fun sum_le_lem_288 => Real.log_le_log (by positivity) ((norm_sum_le_lem_58 v hy fun i => (coeff_abs_le_of_finrank_lem p a v i).2 sum_le_lem_288).2 sum_le_lem_288)⟩
  have h1 := (norm_sum_le_lem_58 v hy fun i => (coeff_abs_le_of_finrank_lem p a v i).1).1
  have h2 : (((threeSiteGhzOrWittVar p a).natDegree : ℝ) + 1) * (∑ m ∈ p.support, (p.coeff m).natAbs : ℕ) ≤ (linear_recurrence_exists_of_abs_lem p + 1) ^ 2 := by
    have := poly_nat_deg_tot_deg_le_lem p a
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (by unfold linear_recurrence_exists_of_abs_lem; omega) (by unfold linear_recurrence_exists_of_abs_lem; omega)
  rw [← mul_assoc] at h1
  have h3 := Real.log_le_log (by positivity) (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
  rw [Real.log_mul (x := _ ^ 2) (by positivity) (by positivity)] at h3
  have := Real.log_le_self (x := ((linear_recurrence_exists_of_abs_lem p : ℝ) + 1) ^ 2) (by positivity)
  linarith

end PolynomialRingsNs2230

open PolynomialRingsNs2230 in
theorem mvpoly_poly_exists_lem_202 : AbelianHeightsNs174 := by
  intro hP mvpoly_poly_ideal_mem_lem_34 κ _ p σ a y t hy ht'
  have := Fintype.ofFinite κ
  have hD : p.totalDegree ≤ linear_recurrence_exists_of_abs_lem p := Nat.le_add_right _ _
  refine ⟨?_, fun F _ _ _ hF => ?_⟩
  · have h0 : threeSiteGhzOrWittVar p a ≠ 0 := fun h => ht' (by rw [← mvpoly_poly_eq_lem_934, h, Polynomial.eval₂_zero])
    have hy' : (threeSiteGhzOrWittVar p a).eval y = 0 := (mvpoly_poly_eq_lem_934 p a (RingHom.id _) y).trans hy
    obtain ⟨E, _, _, _, T, hE⟩ := coeff_eq_zero_of_mvpoly_poly_lem_50 hP (Option (Option κ))
      fun o => o.elim (threeSiteGhzOrWittVar p a).leadingCoeff fun o => o.elim y a
    have hA := (hP.sum E T (Fin 1) ![y] fun i => by simpa using hE (some none)).2
    have hH := (hP.sum E T κ a fun i => hE (some (some i))).2
    have := log_card_sum_le_lem_2 mvpoly_poly_ideal_mem_lem_34 T (p := 1) (q := 0) (n := p.totalDegree) (e := (linear_recurrence_exists_of_abs_lem p + 1) ^ 2) (hE none) hA.symm hH.symm hH.symm
      fun v => by simpa using norm_iff_lem p a h0 hy' v
    have h1 : 0 ≤ ht a := sum_le_lem_770 _
    have h2 : (p.totalDegree : ℝ) ≤ (linear_recurrence_exists_of_abs_lem p + 1) ^ 2 := by
      exact_mod_cast hD.trans (by nlinarith)
    have := mul_le_mul_of_nonneg_right h2 h1
    linarith
  · choose a' ha using hF
    obtain rfl : a = algebraMap F ArtinGaloisStruct462 ∘ a' := funext fun j => (ha j).symm
    refine ⟨threeSiteGhzOrWittVar p a', fun h => ht' ?_, (poly_nat_deg_tot_deg_le_lem p a').trans hD, (mvpoly_poly_eq_lem_934 p a' _ y).trans hy⟩
    have := mvpoly_poly_eq_lem_934 p a' (σ.comp (algebraMap F ArtinGaloisStruct462)) t
    rw [h, Polynomial.eval₂_zero] at this
    exact this.symm

end Arithmetic2.EffectiveForm
