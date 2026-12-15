import Proofs.PolynomialRings.HLogStruct6

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H.Y
open MvPolynomial W K Filter
open LinearRecurrenceNs124 (MvpolyPolyStruct30)

theorem sum_prod_le_lem_48 {ι : Type} (s : Finset ι) {d : ι → ℂ} {X : ℝ} (h : ∀ i ∈ s, CombinatoricsGraphNs186 X (d i)) : CombinatoricsGraphNs186 (s.card * X) (∏ i ∈ s, d i) :=
  ⟨IsIntegral.prod _ fun i m => (h i m).1, fun σ => by
    rw [map_prod, norm_prod, Real.exp_nat_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i m => (h i m).2 σ⟩
theorem combinatorics_graph_mem_lem_296 {d : ℂ} {X : ℝ} (h : CombinatoricsGraphNs186 X d) (O : ValuationSubring ℂ) : d ∈ O :=
  let ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.1.tower_top (A := O)); e ▸ w.2
variable {e : ℕ} {q : Fin e → MvPolynomial (Fin e) MvpolyPolyStruct30} {x : Fin e → ℂ}
abbrev submoduleDef_184 (q : Fin e → MvPolynomial (Fin e) MvpolyPolyStruct30) (x : Fin e → ℂ) (i : Fin e) : Polynomial ℂ := (mvpolyPolyDef_12 i (q i)).map (complexAnalyticDef_58 x)
theorem artin_galois_eq_lem_3042 {i} (h : complexAnalyticDef_58 x (q i) ≠ 0) : (submoduleDef_184 q x i).coeff 0 ≠ 0 := (poly_coeff_nat_deg_le_lem_32 _ x).trans_ne h
theorem polynomial_rings_ne_zero_lem_20 {i} (h : complexAnalyticDef_58 x (q i) ≠ 0) : submoduleDef_184 q x i ≠ 0 := fun z => artin_galois_eq_lem_3042 h (by rw [z, Polynomial.coeff_zero])
theorem submodule_mem_lem_158 {i} (h : complexAnalyticDef_58 x (q i) ≠ 0) {r : ℂ} : r ∈ (submoduleDef_184 q x i).roots ↔ complexAnalyticDef_58 (x + Pi.single i r) (q i) = 0 := by
  rw [Polynomial.mem_roots (polynomial_rings_ne_zero_lem_20 h), Polynomial.IsRoot, coeff_lt_lem_54]
theorem poly_card_nat_deg_le_lem_2 (i : Fin e) : (submoduleDef_184 q x i).natDegree ≤ (q i).totalDegree := Polynomial.natDegree_map_le.trans witt_subspace_mem_lem_628.1
theorem poly_card_tot_deg_le_lem (i : Fin e) : (submoduleDef_184 q x i).roots.toFinset.card ≤ (q i).totalDegree :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (poly_card_nat_deg_le_lem_2 i))
theorem matrixLinearDef_900 (fr : IsMvpolyPolyFinrankIffPred2) : LogStruct6 := fun e n => by
  obtain ⟨c, h1⟩ := combinatorics_graph_eq_of_card_prod_lem fr e n
  have p := (((CoreArithmeticNs226.const (e + 1)).mul (CoreArithmeticNs226.polynomial_rings_eq_lem_6.add (CoreArithmeticNs226.const 2))).mul CoreArithmeticNs226.polynomial_rings_eq_lem_6)
  replace p := ((p.add p).add (CoreArithmeticNs226.const 2)).pow c
  obtain ⟨c', h2⟩ := ((((CoreArithmeticNs226.polynomial_rings_eq_lem_6.pow e).mul p).add p).add ((((CoreArithmeticNs226.const e).mul CoreArithmeticNs226.polynomial_rings_eq_lem_6).add (CoreArithmeticNs226.const 1)).mul CoreArithmeticNs226.polynomial_rings_eq_lem_6)).exists
  refine ⟨c', fun κ _ ω j o o' q Q w B hn h => ?_⟩
  obtain ⟨CoreArithmeticNs3418, h_step_hyp_29826, constantZero⟩ := h.num
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = _ := ⟨_, rfl⟩
  choose! d d0 hd le using fun f r => h1 κ ω j o o' q Q w B hn h f r X hX
  have MatrixLinearNs766 : 0 ≤ X := hX ▸ by positivity
  have IsMvpolyPolyCardExistsPred10 : (Q ^ e : ℕ) * X + X + (e * w + 1 : ℕ) * (Q : ℝ) ≤ (Q + B + 2) ^ c' := by
    refine le_trans ?_ ((le_abs_self _).trans (h2 _ (by positivity)))
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right constantZero
    have a' : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 h_step_hyp_29826).trans a
    rw [hX, add_comm B]
    push_cast
    gcongr
  have n0 := fun i => (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).2.1
  have n1 := fun i => (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).1.1
  have polynomial_rings_not_lem_24 := fun i => (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).2.2
  clear h h1 hX
  generalize ω ∘ j = x at *
  have convexMeasureDef_106 : ∀ i (c : Fin 2), (c : ℕ) - x i ∈ (submoduleDef_184 q x i).roots := fun i c => (submodule_mem_lem_158 (n0 i)).2 (polynomial_rings_not_lem_24 i _ c (by simp))
  let F := Fintype.piFinset fun i => (submoduleDef_184 q x i).roots.toFinset
  have mF : ∀ f, f ∈ F ↔ IsPolynomialRingsEqZeroPred q x f := fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (submodule_mem_lem_158 (n0 i)))
  have hz : ∀ s ⊆ F, CombinatoricsGraphNs186 ((Q ^ e : ℕ) * X) (∏ f ∈ s, d f) := fun s l => (sum_prod_le_lem_48 s fun f m => hd f ((mF f).1 (l m))).imp_right fun u σ =>
    (u σ).trans (by
      gcongr
      exact (Finset.card_le_card l).trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ =>
        (poly_card_tot_deg_le_lem i).trans (n1 i)).trans_eq (by simp))))
  have sp : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f m => by rw [← F.prod_erase_mul d m]; ring
  have matrix_linear_eq_lem_8260 : ∀ (a : ℂ) i (c : Fin 2), a / (x i - (c : ℕ)) = -(a / ((c : ℕ) - x i)) := fun a i c => by rw [← neg_sub, div_neg]
  refine ⟨∏ f ∈ F, d f, Finset.prod_ne_zero_iff.2 fun f m => d0 f ((mF f).1 m), (hz F le_rfl).imp_right fun u σ => (u σ).trans
    (Real.exp_le_exp.2 (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) IsMvpolyPolyCardExistsPred10)), fun O => ?_, fun φ => ?_⟩
  · choose f m k using fun i => (submoduleDef_184 q x i).roots.toFinset.exists_min_image O.valuation ⟨_, Multiset.mem_toFinset.2 (convexMeasureDef_106 i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (submoduleDef_184 q x i).roots, f i / r ∈ O := fun i r u => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) zero_le)
    refine ⟨f, (mF f).1 m, sp f m ▸ mul_mem (combinatorics_graph_mem_lem_296 (hz _ (F.erase_subset f)) O) ?_⟩
    refine (by simpa only [one_pow, one_mul] using ·) ((le f ((mF f).1 m)).1 O 1 ?_)
    rintro (_ | ⟨i, l | l⟩) <;> rw [one_mul]
    exacts [one_mem O, coeff_mem_lem_64 (O := O.toSubring) (artin_galois_eq_lem_3042 (n0 i)) (k i) _, (congrArg (· ∈ O) (matrix_linear_eq_lem_8260 _ i l)).mpr (neg_mem (k i _ (convexMeasureDef_106 i l)))]
  · choose f m k using fun i => (submoduleDef_184 q x i).roots.toFinset.exists_min_image (‖φ ·‖) ⟨_, Multiset.mem_toFinset.2 (convexMeasureDef_106 i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (submoduleDef_184 q x i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r u => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) (norm_nonneg _)
    refine ⟨f, (mF f).1 m, le_trans ?_ (Real.exp_le_exp.2 IsMvpolyPolyCardExistsPred10)⟩
    have t : (2 : ℝ) ^ Q ≤ Real.exp Q := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have t' : 1 ≤ Real.exp Q := Real.one_le_exp (by positivity)
    rw [sp f m, map_mul, norm_mul, add_assoc, Real.exp_add, Real.exp_add, Real.exp_nat_mul (Q : ℝ)]
    refine mul_le_mul ((hz _ (F.erase_subset f)).2 φ) (((le f ((mF f).1 m)).2 φ).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (_ | ⟨i, l | l⟩)
    exacts [by simpa using t', (abs_le_lem_698 (artin_galois_eq_lem_3042 (n0 i)) ((poly_card_nat_deg_le_lem_2 i).trans (n1 i)) φ (k i) _).trans t,
      (congrArg (‖φ ·‖) (matrix_linear_eq_lem_8260 _ i l)).trans_le (by rw [map_neg, norm_neg]; exact (k i _ (convexMeasureDef_106 i l)).trans t')]

end PureShimura.PolynomialRingsNs1568.H.Y
