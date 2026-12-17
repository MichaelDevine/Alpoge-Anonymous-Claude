import Proofs.MvPolynomial.MvpolyCard5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H.Y
open MvPolynomial W K Filter
open MvpolyPolyNs67 (aux_sym_924)

theorem prod_of_complex_finset_lem {ι : Type} (s : Finset ι) {d : ι → ℂ} {X : ℝ} (h : ∀ i ∈ s, aux_sym_1830 X (d i)) : aux_sym_1830 (s.card * X) (∏ i ∈ s, d i) :=
  ⟨IsIntegral.prod _ fun i m => (h i m).1, fun σ => by
    rw [map_prod, norm_prod, Real.exp_nat_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i m => (h i m).2 σ⟩
theorem mem_of_complex_lem_148 {d : ℂ} {X : ℝ} (h : aux_sym_1830 X d) (O : ValuationSubring ℂ) : d ∈ O :=
  let ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.1.tower_top (A := O)); e ▸ w.2
variable {e : ℕ} {q : Fin e → MvPolynomial (Fin e) aux_sym_924} {x : Fin e → ℂ}
abbrev aux_sym_5862 (q : Fin e → MvPolynomial (Fin e) aux_sym_924) (x : Fin e → ℂ) (i : Fin e) : Polynomial ℂ := (aux_sym_76 i (q i)).map (aux_sym_3994 x)
theorem aux_lem_9914 {i} (h : aux_sym_3994 x (q i) ≠ 0) : (aux_sym_5862 q x i).coeff 0 ≠ 0 := (coeff_eval_eq_of_ring_hom_lem _ x).trans_ne h
theorem aux_sym_591 {i} (h : aux_sym_3994 x (q i) ≠ 0) : aux_sym_5862 q x i ≠ 0 := fun z => aux_lem_9914 h (by rw [z, Polynomial.coeff_zero])
theorem aux_lem_11139 {i} (h : aux_sym_3994 x (q i) ≠ 0) {r : ℂ} : r ∈ (aux_sym_5862 q x i).roots ↔ aux_sym_3994 (x + Pi.single i r) (q i) = 0 := by
  rw [Polynomial.mem_roots (aux_sym_591 h), Polynomial.IsRoot, eval_eq_of_ring_hom_complex_lem_2]
theorem mvpoly_poly_le_lem_16 (i : Fin e) : (aux_sym_5862 q x i).natDegree ≤ (q i).totalDegree := Polynomial.natDegree_map_le.trans aux_lem_31502.1
theorem mvpoly_card_le_lem_24 (i : Fin e) : (aux_sym_5862 q x i).roots.toFinset.card ≤ (q i).totalDegree :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (mvpoly_poly_le_lem_16 i))
theorem aux_sym_6360 (fr : mvpolyCardDef_18) : auxDef_1208 := fun e n => by
  obtain ⟨c, h1⟩ := aux_sym_10738 fr e n
  have p := (((aux_sym_360.const (e + 1)).mul (aux_sym_360.aux_decl_6.add (aux_sym_360.const 2))).mul aux_sym_360.aux_decl_6)
  replace p := ((p.add p).add (aux_sym_360.const 2)).pow c
  obtain ⟨c', h2⟩ := ((((aux_sym_360.aux_decl_6.pow e).mul p).add p).add ((((aux_sym_360.const e).mul aux_sym_360.aux_decl_6).add (aux_sym_360.const 1)).mul aux_sym_360.aux_decl_6)).exists
  refine ⟨c', fun κ _ ω j o o' q Q w B hn h => ?_⟩
  obtain ⟨aux_sym_9284, h_step_26348, aux_sym_9577⟩ := h.num
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = _ := ⟨_, rfl⟩
  choose! d d0 hd le using fun f r => h1 κ ω j o o' q Q w B hn h f r X hX
  have aux_sym_2679 : 0 ≤ X := hX ▸ by positivity
  have aux_sym_2926 : (Q ^ e : ℕ) * X + X + (e * w + 1 : ℕ) * (Q : ℝ) ≤ (Q + B + 2) ^ c' := by
    refine le_trans ?_ ((le_abs_self _).trans (h2 _ (by positivity)))
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right aux_sym_9577
    have a' : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 h_step_26348).trans a
    rw [hX, add_comm B]
    push_cast
    gcongr
  have n0 := fun i => (h.aux_sym_5331 i).2.1
  have n1 := fun i => (h.aux_sym_5331 i).1.1
  have aux_sym_6544 := fun i => (h.aux_sym_5331 i).2.2
  clear h h1 hX
  generalize ω ∘ j = x at *
  have aux_sym_1186 : ∀ i (c : Fin 2), (c : ℕ) - x i ∈ (aux_sym_5862 q x i).roots := fun i c => (aux_lem_11139 (n0 i)).2 (aux_sym_6544 i _ c (by simp))
  let F := Fintype.piFinset fun i => (aux_sym_5862 q x i).roots.toFinset
  have mF : ∀ f, f ∈ F ↔ aux_decl_474 q x f := fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (aux_lem_11139 (n0 i)))
  have hz : ∀ s ⊆ F, aux_sym_1830 ((Q ^ e : ℕ) * X) (∏ f ∈ s, d f) := fun s l => (prod_of_complex_finset_lem s fun f m => hd f ((mF f).1 (l m))).imp_right fun u σ =>
    (u σ).trans (by
      gcongr
      exact (Finset.card_le_card l).trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ =>
        (mvpoly_card_le_lem_24 i).trans (n1 i)).trans_eq (by simp))))
  have sp : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f m => by rw [← F.prod_erase_mul d m]; ring
  have aux_sym_6568 : ∀ (a : ℂ) i (c : Fin 2), a / (x i - (c : ℕ)) = -(a / ((c : ℕ) - x i)) := fun a i c => by rw [← neg_sub, div_neg]
  refine ⟨∏ f ∈ F, d f, Finset.prod_ne_zero_iff.2 fun f m => d0 f ((mF f).1 m), (hz F le_rfl).imp_right fun u σ => (u σ).trans
    (Real.exp_le_exp.2 (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) aux_sym_2926)), fun O => ?_, fun φ => ?_⟩
  · choose f m k using fun i => (aux_sym_5862 q x i).roots.toFinset.exists_min_image O.valuation ⟨_, Multiset.mem_toFinset.2 (aux_sym_1186 i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (aux_sym_5862 q x i).roots, f i / r ∈ O := fun i r u => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) zero_le)
    refine ⟨f, (mF f).1 m, sp f m ▸ mul_mem (mem_of_complex_lem_148 (hz _ (F.erase_subset f)) O) ?_⟩
    refine (by simpa only [one_pow, one_mul] using ·) ((le f ((mF f).1 m)).1 O 1 ?_)
    rintro (_ | ⟨i, l | l⟩) <;> rw [one_mul]
    exacts [one_mem O, coeff_mem_of_subring_complex_lem (O := O.toSubring) (aux_lem_9914 (n0 i)) (k i) _, (congrArg (· ∈ O) (aux_sym_6568 _ i l)).mpr (neg_mem (k i _ (aux_sym_1186 i l)))]
  · choose f m k using fun i => (aux_sym_5862 q x i).roots.toFinset.exists_min_image (‖φ ·‖) ⟨_, Multiset.mem_toFinset.2 (aux_sym_1186 i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (aux_sym_5862 q x i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r u => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) (norm_nonneg _)
    refine ⟨f, (mF f).1 m, le_trans ?_ (Real.exp_le_exp.2 aux_sym_2926)⟩
    have t : (2 : ℝ) ^ Q ≤ Real.exp Q := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have t' : 1 ≤ Real.exp Q := Real.one_le_exp (by positivity)
    rw [sp f m, map_mul, norm_mul, add_assoc, Real.exp_add, Real.exp_add, Real.exp_nat_mul (Q : ℝ)]
    refine mul_le_mul ((hz _ (F.erase_subset f)).2 φ) (((le f ((mF f).1 m)).2 φ).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (_ | ⟨i, l | l⟩)
    exacts [by simpa using t', (aux_le_lem_3082 (aux_lem_9914 (n0 i)) ((mvpoly_poly_le_lem_16 i).trans (n1 i)) φ (k i) _).trans t,
      (congrArg (‖φ ·‖) (aux_sym_6568 _ i l)).trans_le (by rw [map_neg, norm_neg]; exact (k i _ (aux_sym_1186 i l)).trans t')]

end aux_sym_6671.aux_sym_7188.H.Y
