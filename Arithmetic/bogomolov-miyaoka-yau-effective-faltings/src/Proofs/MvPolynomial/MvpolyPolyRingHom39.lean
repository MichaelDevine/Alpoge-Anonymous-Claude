import Proofs.NumberField.NumberFieldFinrankRingHom10

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open Module AuxNs5946 AuxNs6225 NumberFieldFinrankNs8
open scoped Classical

namespace MvpolyPolyNs88

variable {κ k : Type} [Fintype κ] [Field k] (p : MvPolynomial (Option κ) ℤ) (a : κ → k)

def aux_sym_3790 : Polynomial k :=
  ∑ m ∈ p.support, Polynomial.monomial (m none) ((p.coeff m : k) * ∏ j, a j ^ m (some j))

theorem mvpoly_option_eq_of_ring_hom_lem {k' : Type} [Field k'] (σ : k →+* k') (t : k') :
    (aux_sym_3790 p a).eval₂ σ t = MvPolynomial.aeval (fun o : Option κ => o.elim t (σ ∘ a)) p := by
  rw [aux_sym_3790, Polynomial.eval₂_finsetSum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.eval₂_monomial, Fintype.prod_option]
  simp [mul_comm, mul_assoc]

theorem aux_sym_2988 {m : Option κ →₀ ℕ} (hm : m ∈ p.support) : m none + ∑ j, m (some j) ≤ p.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_option] at this

theorem mvpoly_poly_le_lem_44 : (aux_sym_3790 p a).natDegree ≤ p.totalDegree :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hm => (Polynomial.natDegree_monomial_le _).trans
    ((Nat.le_add_right _ _).trans (aux_sym_2988 p hm))

theorem sum_le_of_finset_lem_3 {ι : Type} {v : AbsoluteValue k ℝ} (aux_sym_2268 : IsNonarchimedean v) (s : Finset ι) (f : ι → k) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (fun c => v c ≤ B) (fun c d hc hd => (aux_sym_2268 c d).trans (max_le hc hd)) (by simpa using hB) h

theorem aux_sym_3266 (v : AbsoluteValue k ℝ) (c : ℤ) : v c ≤ c.natAbs ∧ (IsNonarchimedean v → v c ≤ 1) := by
  have : v c = v (c.natAbs : k) := by
    obtain ⟨n, rfl | rfl⟩ := c.eq_nat_or_neg <;> simp
  rw [this]
  exact ⟨v.apply_nat_le_self _, fun aux_sym_2268 => aux_sym_2268.apply_natCast_le_one (by simp) (by simp)⟩

theorem aux_le_lem_10105 (v : AbsoluteValue k ℝ) (i : ℕ) : v ((aux_sym_3790 p a).coeff i) ≤
    (∑ m ∈ p.support, (p.coeff m).natAbs : ℕ) * max 1 (⨆ j, v (a j)) ^ p.totalDegree ∧
    (IsNonarchimedean v → v ((aux_sym_3790 p a).coeff i) ≤ max 1 (⨆ j, v (a j)) ^ p.totalDegree) := by
  have h : ∀ m ∈ p.support, v ((Polynomial.monomial (m none) ((p.coeff m : k) * ∏ j, a j ^ m (some j))).coeff i) ≤
      v (p.coeff m) * max 1 (⨆ j, v (a j)) ^ p.totalDegree := fun m hm => by
    rw [Polynomial.coeff_monomial]
    split_ifs
    · rw [map_mul, map_prod]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ (le_max_left _ _)
        ((Nat.le_add_left _ _).trans (aux_sym_2988 p hm)))) (v.nonneg _)
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => ?_
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (le_max_of_le_right (le_ciSup (Finite.bddAbove_range fun j => v (a j)) j)) _
    · rw [map_zero]; positivity
  rw [aux_sym_3790, Polynomial.finsetSum_coeff]
  refine ⟨(v.sum_le _ _).trans ?_, fun aux_sym_2268 => sum_le_of_finset_lem_3 aux_sym_2268 _ _ (by positivity) fun m hm => (h m hm).trans ?_⟩
  · rw [Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => (h m hm).trans (mul_le_mul_of_nonneg_right (aux_sym_3266 v _).1 (by positivity))
  · exact mul_le_of_le_one_left (by positivity) ((aux_sym_3266 v _).2 aux_sym_2268)

theorem aux_lem_11135 (v : AbsoluteValue k ℝ) {q : Polynomial k} {y : k} (hy : q.eval y = 0) {B : ℝ}
    (h : ∀ i, v (q.coeff i) ≤ B) : v q.leadingCoeff * max 1 (v y) ≤ (q.natDegree + 1) * B ∧
      (IsNonarchimedean v → v q.leadingCoeff * max 1 (v y) ≤ B) := by
  have hB : 0 ≤ B := (v.nonneg _).trans (h 0)
  have hd : 0 ≤ q.natDegree * B := by positivity
  rcases le_or_gt (v y) 1 with h1 | h1
  · rw [max_eq_left h1, mul_one]
    have : v q.leadingCoeff ≤ B := h _
    exact ⟨by linarith, fun _ => this⟩
  have p1 : 0 < v y := one_pos.trans h1
  have aux_sym_3129 := v.pos_iff.1 p1
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at hy
  have e : q.leadingCoeff * y = -∑ i ∈ Finset.range q.natDegree, q.coeff i * y ^ i * (y / y ^ q.natDegree) := by
    rw [← Finset.sum_mul, eq_neg_of_add_eq_zero_left hy, Polynomial.leadingCoeff]
    field_simp
  have t : ∀ i ∈ Finset.range q.natDegree, v (q.coeff i * y ^ i * (y / y ^ q.natDegree)) ≤ B := fun i hi => by
    rw [mul_assoc, ← mul_div_assoc, ← pow_succ, map_mul, map_div₀, map_pow, map_pow]
    exact (mul_le_of_le_one_right (v.nonneg _) ((div_le_one (by positivity)).2
      (pow_le_pow_right₀ h1.le (Finset.mem_range.1 hi)))).trans (h i)
  rw [max_eq_right h1.le, ← map_mul, e, v.map_neg]
  refine ⟨(v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B t).trans ?_), fun aux_sym_2268 => sum_le_of_finset_lem_3 aux_sym_2268 _ _ hB t⟩
  rw [Finset.card_range, nsmul_eq_mul]
  linarith

theorem aux_sym_195 {y : k} (h0 : aux_sym_3790 p a ≠ 0) (hy : (aux_sym_3790 p a).eval y = 0) (v : AbsoluteValue k ℝ) :
    Real.log (v (aux_sym_3790 p a).leadingCoeff) + Real.log (max 1 (v y)) ≤
      p.totalDegree * Real.log (max 1 (⨆ j, v (a j))) + (aux_sym_5460 p + 1) ^ 2 ∧ (IsNonarchimedean v →
    Real.log (v (aux_sym_3790 p a).leadingCoeff) + Real.log (max 1 (v y)) ≤
      p.totalDegree * Real.log (max 1 (⨆ j, v (a j)))) := by
  have p1 := v.pos (Polynomial.leadingCoeff_ne_zero.2 h0)
  rw [← Real.log_mul p1.ne' (by positivity), ← Real.log_pow]
  refine ⟨?_, fun aux_sym_2268 => Real.log_le_log (by positivity) ((aux_lem_11135 v hy fun i => (aux_le_lem_10105 p a v i).2 aux_sym_2268).2 aux_sym_2268)⟩
  have h1 := (aux_lem_11135 v hy fun i => (aux_le_lem_10105 p a v i).1).1
  have h2 : (((aux_sym_3790 p a).natDegree : ℝ) + 1) * (∑ m ∈ p.support, (p.coeff m).natAbs : ℕ) ≤ (aux_sym_5460 p + 1) ^ 2 := by
    have := mvpoly_poly_le_lem_44 p a
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (by unfold aux_sym_5460; omega) (by unfold aux_sym_5460; omega)
  rw [← mul_assoc] at h1
  have h3 := Real.log_le_log (by positivity) (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
  rw [Real.log_mul (x := _ ^ 2) (by positivity) (by positivity)] at h3
  have := Real.log_le_self (x := ((aux_sym_5460 p : ℝ) + 1) ^ 2) (by positivity)
  linarith

end MvpolyPolyNs88

open MvpolyPolyNs88 in
theorem aux_sym_7185 : AuxNs2010 := by
  intro hP aux_sym_6786 κ _ p σ a y t hy ht'
  have := Fintype.ofFinite κ
  have hD : p.totalDegree ≤ aux_sym_5460 p := Nat.le_add_right _ _
  refine ⟨?_, fun F _ _ _ hF => ?_⟩
  · have h0 : aux_sym_3790 p a ≠ 0 := fun h => ht' (by rw [← mvpoly_option_eq_of_ring_hom_lem, h, Polynomial.eval₂_zero])
    have hy' : (aux_sym_3790 p a).eval y = 0 := (mvpoly_option_eq_of_ring_hom_lem p a (RingHom.id _) y).trans hy
    obtain ⟨E, _, _, _, T, hE⟩ := aux_lem_23551 hP (Option (Option κ))
      fun o => o.elim (aux_sym_3790 p a).leadingCoeff fun o => o.elim y a
    have hA := (hP.sum E T (Fin 1) ![y] fun i => by simpa using hE (some none)).2
    have hH := (hP.sum E T κ a fun i => hE (some (some i))).2
    have := aux_lem_504 aux_sym_6786 T (p := 1) (q := 0) (n := p.totalDegree) (e := (aux_sym_5460 p + 1) ^ 2) (hE none) hA.symm hH.symm hH.symm
      fun v => by simpa using aux_sym_195 p a h0 hy' v
    have h1 : 0 ≤ ht a := aux_sym_5700 _
    have h2 : (p.totalDegree : ℝ) ≤ (aux_sym_5460 p + 1) ^ 2 := by
      exact_mod_cast hD.trans (by nlinarith)
    have := mul_le_mul_of_nonneg_right h2 h1
    linarith
  · choose a' ha using hF
    obtain rfl : a = algebraMap F aux_sym_7787 ∘ a' := funext fun j => (ha j).symm
    refine ⟨aux_sym_3790 p a', fun h => ht' ?_, (mvpoly_poly_le_lem_44 p a').trans hD, (mvpoly_option_eq_of_ring_hom_lem p a' _ y).trans hy⟩
    have := mvpoly_option_eq_of_ring_hom_lem p a' (σ.comp (algebraMap F aux_sym_7787)) t
    rw [h, Polynomial.eval₂_zero] at this
    exact this.symm

end aux_sym_5167.aux_sym_7037
