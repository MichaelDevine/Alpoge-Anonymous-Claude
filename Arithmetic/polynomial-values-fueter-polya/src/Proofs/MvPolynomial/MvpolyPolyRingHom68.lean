module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial Filter Topology
open scoped Polynomial

namespace AuxNs2667

abbrev auxDef_9396 : Subring ℚ := (Int.castRingHom ℚ).range

theorem eval_eq_of_poly_aeval_lem {f : aux_sym_3199} {p q : ℚ[X]} (h : aeval ![p, q] f = Polynomial.X) (r : ℚ) :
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

def polyFinsetCoeffDef_22 (p : ℚ[X]) : ℕ := ∏ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).den

theorem lt_of_poly_lem_12 (p : ℚ[X]) : 0 < polyFinsetCoeffDef_22 p :=
  Finset.prod_pos fun i _ => (p.coeff i).den_pos

theorem coeff_of_poly_lem_5 (p : ℚ[X]) (i : ℕ) : (p.coeff i).den ∣ polyFinsetCoeffDef_22 p := by
  by_cases hi : i < p.natDegree + 1
  · exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem eval_mem_of_poly_coeff_lem_2 (p : ℚ[X]) (D : ℕ) (hD : ∀ i, (p.coeff i).den ∣ D) (n : ℕ) :
    p.eval ((n : ℚ) + D) - p.eval (n : ℚ) ∈ auxDef_9396 := by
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

theorem eval_iff_of_poly_coeff_lem (p : ℚ[X]) (D : ℕ) (hD : ∀ i, (p.coeff i).den ∣ D) (n : ℕ) :
    p.eval (n : ℚ) ∈ auxDef_9396 ↔ p.eval ((n : ℚ) + D) ∈ auxDef_9396 := by
  have h := eval_mem_of_poly_coeff_lem_2 p D hD n
  rw [← sub_add_cancel (p.eval ((n : ℚ) + D)) (p.eval (n : ℚ)), add_mem_cancel_left h]

theorem aux_sym_3440 (p : ℚ[X]) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n : ℚ)) ∨ ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) < 0 := by
  by_cases aux_sym_8921 : 0 < p.degree
  · rcases le_or_gt 0 p.leadingCoeff with hc | hc
    · left
      exact ((Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p aux_sym_8921 hc).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 0)
    · right
      exact ((Polynomial.tendsto_atBot_of_leadingCoeff_nonpos p aux_sym_8921 hc.le).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_lt_atBot 0)
  · rw [Polynomial.eq_C_of_degree_le_zero (not_lt.mp aux_sym_8921)]
    simp only [Polynomial.eval_C]
    rcases le_or_gt 0 (p.coeff 0) with hc | hc
    · exact Or.inl (Eventually.of_forall fun _ => hc)
    · exact Or.inr (Eventually.of_forall fun _ => hc)

theorem eventually_filter_iff_of_poly_lem (p : ℚ[X]) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, (0 ≤ p.eval (n : ℚ) ↔ 0 ≤ p.eval ((n : ℚ) + D)) := by
  have hs : ∀ {P : ℕ → Prop}, (∀ᶠ n in atTop, P n) → ∀ᶠ n in atTop, P (n + D) :=
    fun h => (tendsto_add_atTop_nat D).eventually h
  rcases aux_sym_3440 p with h | h
  · filter_upwards [h, hs h] with n h1 h2
    push_cast at h2
    exact iff_of_true h1 h2
  · filter_upwards [h, hs h] with n h1 h2
    push_cast at h2
    exact iff_of_false (not_le.mpr h1) (not_le.mpr h2)

def polyFinsetEvalDef_9 (f : aux_sym_3199) (S : Set (ℚ × ℚ)) (L : Finset (ℚ[X] × ℚ[X])) (n : ℕ) : Prop :=
  ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n ∧
    (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

theorem eval_iff_of_poly_finset_lem {f : aux_sym_3199} {S : Set (ℚ × ℚ)} {L : Finset (ℚ[X] × ℚ[X])}
    (hL : ∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) (x : ℚ) (n : ℕ) (hx : x = n) :
    polyFinsetEvalDef_9 f S L n ↔ ∃ l ∈ L, l.1.eval x ∈ auxDef_9396 ∧ l.2.eval x ∈ auxDef_9396 ∧
      (l.1.eval x, l.2.eval x) ∈ S := by
  subst hx
  constructor
  · rintro ⟨l, hl, z, h_step_3067, -, hz⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hz
    exact ⟨l, hl, ⟨z.1, by simp [h1]⟩, ⟨z.2, by simp [h2]⟩, hz ▸ h_step_3067⟩
  · rintro ⟨l, hl, ⟨a, ha⟩, ⟨b, hb⟩, hS⟩
    simp only [eq_intCast] at ha hb
    refine ⟨l, hl, (a, b), by simpa [ha, hb] using hS, ?_, by simp [ha, hb]⟩
    have := eval_eq_of_poly_aeval_lem (hL l hl) (n : ℚ)
    rw [← ha, ← hb] at this
    exact this

theorem iff_of_poly_finset_lem {f : aux_sym_3199} {S : Set (ℚ × ℚ)} {L : Finset (ℚ[X] × ℚ[X])}
    (hS : S = aux_sym_5642 ∨ S = Set.univ) (hL : ∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) :
    ∃ D n₁ : ℕ, 0 < D ∧ ∀ n, n₁ ≤ n → ∀ k : ℕ, (polyFinsetEvalDef_9 f S L n ↔ polyFinsetEvalDef_9 f S L (n + k * D)) := by
  let D := ∏ l ∈ L, (polyFinsetCoeffDef_22 l.1 * polyFinsetCoeffDef_22 l.2)
  have hD : 0 < D := Finset.prod_pos fun l _ => Nat.mul_pos (lt_of_poly_lem_12 _) (lt_of_poly_lem_12 _)
  have h_step_33288 : ∀ l ∈ L, ∀ i, (l.1.coeff i).den ∣ D := fun l hl i =>
    (coeff_of_poly_lem_5 l.1 i).trans ((Dvd.intro _ rfl).trans (Finset.dvd_prod_of_mem _ hl))
  have h_step_18534 : ∀ l ∈ L, ∀ i, (l.2.coeff i).den ∣ D := fun l hl i =>
    (coeff_of_poly_lem_5 l.2 i).trans ((Dvd.intro_left _ rfl).trans (Finset.dvd_prod_of_mem _ hl))
  have aux_sym_398 : ∀ᶠ n : ℕ in atTop, ∀ l ∈ L, ((l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ S ↔
      (l.1.eval ((n : ℚ) + D), l.2.eval ((n : ℚ) + D)) ∈ S) := by
    rcases hS with rfl | rfl
    · rw [eventually_all_finset]
      intro l _
      filter_upwards [eventually_filter_iff_of_poly_lem l.1 D, eventually_filter_iff_of_poly_lem l.2 D] with n h1 h2
      simp only [aux_sym_5642, Set.mem_ofPred_eq]
      rw [h1, h2]
    · exact Eventually.of_forall fun n l _ => by simp
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp aux_sym_398
  refine ⟨D, n₁, hD, fun n hn k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih]
    have hnk : n₁ ≤ n + k * D := le_trans hn (Nat.le_add_right _ _)
    rw [eval_iff_of_poly_finset_lem hL _ _ rfl, eval_iff_of_poly_finset_lem hL (((n + k * D : ℕ) : ℚ) + D) (n + (k + 1) * D)
      (by push_cast; ring)]
    refine exists_congr fun l => and_congr_right fun hl => ?_
    rw [eval_iff_of_poly_coeff_lem l.1 D (h_step_33288 l hl), eval_iff_of_poly_coeff_lem l.2 D (h_step_18534 l hl), hn₁ _ hnk l hl]

end AuxNs2667

end aux_sym_5167.AuxNs288.AuxNs4518
