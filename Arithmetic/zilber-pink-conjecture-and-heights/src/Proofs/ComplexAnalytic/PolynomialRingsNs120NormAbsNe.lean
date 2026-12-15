import Proofs.ComplexAnalytic.PolynomialRingsNs120CombinatoricsGraphNs978

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120
open MvPolynomial Finset Filter Topology
open scoped Classical
variable {s a a' m m' r r' d d' R R' : ℕ} {ζ : V s} {ρ ρ' : ℝ} {ι : Type}

theorem norm_abs_ne_zero_lem_10 : IsOpen (MatrixLinearNs1610 ρ a) := by
  rw [MatrixLinearNs1610, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j => (isOpen_ne_fun (continuous_apply j) continuous_const).inter (isOpen_lt (continuous_apply j).norm continuous_const)
theorem norm_abs_ne_zero_lem (ρ : ℝ) : IsPreconnected {z : ℂ | z ≠ 0 ∧ ‖z‖ < ρ} := by
  obtain h | h := le_or_gt ρ 0
  · exact Set.Subsingleton.isPreconnected fun z q => ((norm_nonneg z).trans_lt (q.2.trans_le h)).false.elim
  convert (convex_halfSpace_re_lt (Real.log ρ)).isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn using 1
  ext z
  refine ⟨fun q => ⟨_, ?_, Complex.exp_log q.1⟩, ?_⟩
  · exact (Complex.log_re z).trans_lt (Real.log_lt_log (norm_pos_iff.2 q.1) q.2)
  · rintro ⟨w, q, rfl⟩; exact ⟨Complex.exp_ne_zero w, (Complex.norm_exp w).trans_lt ((Real.lt_log_iff_exp_lt h).1 q)⟩
theorem complex_analytic_le_lem_8 : IsPreconnected (MatrixLinearNs1610 ρ a) := by
  convert isPreconnected_univ_pi fun _ : Fin a => norm_abs_ne_zero_lem ρ using 1
  ext x; simp [MatrixLinearNs1610]
theorem complex_analytic_lt_lem_16 (h : ρ ≤ ρ') : MatrixLinearNs1610 ρ a ⊆ MatrixLinearNs1610 ρ' a := fun _ q j => ⟨(q j).1, (q j).2.trans_le h⟩
theorem complex_analytic_mem_lem_158 (h : 1 < ρ) : ArtinGaloisNs846 a ⊆ MatrixLinearNs1610 ρ a := fun _ q j => ⟨(q j).1, (q j).2.trans_lt h⟩
theorem norm_ne_zero_lem_30 {x : V (a + 1)} (h : x ∈ MatrixLinearNs1610 ρ (a + 1)) : Fin.tail x ∈ MatrixLinearNs1610 ρ a := fun j => h j.succ
theorem complex_analytic_mem_of_norm_lem {x : V a} (h : x ∈ MatrixLinearNs1610 ρ a) (j : Fin a) {z : ℂ} (p : z ≠ 0) (q : ‖z‖ < ρ) : Function.update x j z ∈ MatrixLinearNs1610 ρ a := fun l => by
  by_cases c : l = j
  exacts [by subst c; simpa using ⟨p, q⟩, by simpa [c] using h l]
theorem complex_analytic_le_lem_4 {η : ℝ} : IsOpen (IsPolynomialRingsExistsPred124 η a) := by
  rw [IsPolynomialRingsExistsPred124, Set.setOf_forall]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)
theorem analytic_cont_ne_zero_lem (x : V a) (j : Fin a) (z : ℂ) : AnalyticAt ℂ (Function.update x j) z := analyticAt_pi_iff.2 fun l => by
  by_cases c : l = j
  exacts [by subst c; simp only [Function.update_self]; exact analyticAt_id, by simp only [Function.update_of_ne c]; exact analyticAt_const]
theorem complex_analytic_eq_zero_of_analytic_cont_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (o : IsOpen U) (c : IsPreconnected U) {f g : E → ℂ} {x : E}
    (p : x ∈ U) (hf : ContinuousAt f x) (z : f x ≠ 0) (hg : AnalyticOnNhd ℂ g U) (e : ∀ y ∈ U, f y * g y = 0) : ∀ y ∈ U, g y = 0 :=
  hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero c p (by
    filter_upwards [hf.eventually_ne z, o.mem_nhds p] with y n q using (mul_eq_zero.1 (e y q)).resolve_left n)
theorem artin_galois_eq_zero_lem_192 [Fintype ι] {Q : MvPolynomial ι ℂ} {x : ι → ℂ} (h : ∀ᶠ y in 𝓝 x, eval y Q = 0) : Q = 0 := MvPolynomial.funext fun y => by
  rw [map_zero]
  exact (AnalyticOnNhd.eval_mvPolynomial Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial h (Set.mem_univ y)
theorem mvpoly_poly_eq_lem_680 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ι → ℂ} {x : E} (h : ∀ i, AnalyticAt ℂ (f · i) x)
    (P : MvPolynomial ι ℂ) : AnalyticAt ℂ (fun y => eval (f y) P) x := .aeval_mvPolynomial h P
theorem deriv_tot_deg_lt_of_mvpoly_poly_lem (P : MvPolynomial ι ℂ) (i : ι) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun w c => ?_
  rw [pderiv_monomial]
  exact (totalDegree_monomial_le _ _).trans ((Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) fun _ _ => rfl).trans (le_totalDegree c))
theorem deriv_sum_eq_of_mvpoly_poly_lem_78 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] {f : E → ι → ℂ} {x : E} {f' : ι → E →L[ℂ] ℂ}
    (h : ∀ i, HasFDerivAt (f · i) (f' i) x) (P : MvPolynomial ι ℂ) :
    HasFDerivAt (fun y => eval (f y) P) (∑ i, eval (f x) (pderiv i P) • f' i) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasFDerivAt_const c x
  | add P Q p q => simp only [map_add, add_smul, sum_add_distrib]; exact p.add q
  | mul_X P i p =>
    simp only [map_mul, eval_X, pderiv_mul, map_add, add_smul, sum_add_distrib]
    convert p.mul (h i) using 1
    rw [add_comm, smul_sum, sum_eq_single i (fun l _ n => by simp [pderiv_X_of_ne n.symm]) (by simp)]
    simp [mul_comm _ (f x i), mul_smul]

namespace CoreArithmeticNs226
variable {S S' : Set (V a)} {f : V a → V m} {g g' : V a → ℂ}
theorem mono (h : CoreArithmeticNs226 d S f g) (l : d ≤ d') : CoreArithmeticNs226 d' S f g := h.imp fun _ h => ⟨h.1.trans l, h.2⟩
theorem complex_analytic_mem_lem_98 (h : CoreArithmeticNs226 d S f g) (l : S' ⊆ S) : CoreArithmeticNs226 d S' f g := h.imp fun _ h => ⟨h.1, fun x q => h.2 x (l q)⟩
theorem congr (h : CoreArithmeticNs226 d S f g) (e : ∀ x ∈ S, g' x = g x) : CoreArithmeticNs226 d S f g' := h.imp fun _ h => ⟨h.1, fun x q => (e x q).trans (h.2 x q)⟩
theorem pull (h : CoreArithmeticNs226 d S f g) {T : Set (V a')} {ψ : V a' → V a} (l : Set.MapsTo ψ T S) : CoreArithmeticNs226 d T (fun x => f (ψ x)) fun x => g (ψ x) :=
  h.imp fun _ h => ⟨h.1, fun _ q => h.2 _ (l q)⟩
theorem const (c : ℂ) : CoreArithmeticNs226 d S f fun _ => c := ⟨C c, by simp, by simp⟩
theorem polynomialRingsDef_42 (i : Fin m) : CoreArithmeticNs226 1 S f (f · i) := ⟨X i, by simp, by simp⟩
theorem matrix_linear_prop_lem_36 (h : ∃ i, ∀ x ∈ S, g x = f x i) : CoreArithmeticNs226 1 S f g := h.elim fun i e => (polynomialRingsDef_42 i).congr e
theorem add (h : CoreArithmeticNs226 d S f g) (h' : CoreArithmeticNs226 d S f g') : CoreArithmeticNs226 d S f fun x => g x + g' x := by
  obtain ⟨P, p, e⟩ := h; obtain ⟨Q, q, e'⟩ := h'
  exact ⟨P + Q, (totalDegree_add _ _).trans (max_le p q), fun x c => by rw [map_add, ← e x c, ← e' x c]⟩
theorem mul (h : CoreArithmeticNs226 d S f g) (h' : CoreArithmeticNs226 d' S f g') : CoreArithmeticNs226 (d + d') S f fun x => g x * g' x := by
  obtain ⟨P, p, e⟩ := h; obtain ⟨Q, q, e'⟩ := h'
  exact ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add p q), fun x c => by rw [map_mul, ← e x c, ← e' x c]⟩
theorem matrix_det_eq_zero_lem_2 (c : ℂ) (h : CoreArithmeticNs226 d S f g) : CoreArithmeticNs226 d S f fun x => c * g x := ((const (d := 0) c).mul h).mono (zero_add d).le
theorem mvpoly_poly_eq_lem_14 (h : CoreArithmeticNs226 d S f g) : CoreArithmeticNs226 d S f fun x => -g x := (h.matrix_det_eq_zero_lem_2 (-1)).congr fun _ _ => neg_eq_neg_one_mul _
theorem core_arithmetic_prop_lem_12 (h : CoreArithmeticNs226 d S f g) (h' : CoreArithmeticNs226 d S f g') : CoreArithmeticNs226 d S f fun x => g x - g' x := (h.add h'.mvpoly_poly_eq_lem_14).congr fun _ _ => sub_eq_add_neg _ _
theorem pow (h : CoreArithmeticNs226 d S f g) (n : ℕ) : CoreArithmeticNs226 (n * d) S f fun x => g x ^ n := by
  obtain ⟨P, p, e⟩ := h
  exact ⟨P ^ n, (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ p), fun x c => by rw [map_pow, ← e x c]⟩
theorem core_arithmetic_prop_lem_8 {u : ι → V a → ℂ} (T : Finset ι) (h : ∀ i ∈ T, CoreArithmeticNs226 d S f (u i)) : CoreArithmeticNs226 d S f fun x => ∑ i ∈ T, u i x := by
  choose! P p e using h
  exact ⟨∑ i ∈ T, P i, totalDegree_finsetSum_le p, fun x c => by rw [map_sum]; exact sum_congr rfl fun i q => e i q x c⟩
theorem sum_prod_mem_of_mvpoly_poly_lem {d : ι → ℕ} {u : ι → V a → ℂ} (T : Finset ι) (h : ∀ i ∈ T, CoreArithmeticNs226 (d i) S f (u i)) : CoreArithmeticNs226 (∑ i ∈ T, d i) S f fun x => ∏ i ∈ T, u i x := by
  choose! P p e using h
  exact ⟨∏ i ∈ T, P i, (totalDegree_finsetProd _ _).trans (sum_le_sum p), fun x c => by rw [map_prod]; exact prod_congr rfl fun i q => e i q x c⟩
theorem poly_eq_of_mvpoly_lem_20 {u : V a → ι → ℂ} {P : MvPolynomial ι ℂ} (p : P.totalDegree ≤ d) (h : ∀ i, CoreArithmeticNs226 d' S f (u · i)) : CoreArithmeticNs226 (d * d') S f fun x => eval (u x) P :=
  (core_arithmetic_prop_lem_8 P.support fun w c => ((sum_prod_mem_of_mvpoly_poly_lem w.support fun i _ => (h i).pow (w i)).matrix_det_eq_zero_lem_2 (P.coeff w)).mono (by
    rw [← sum_mul]; exact Nat.mul_le_mul_right _ ((le_totalDegree c).trans p))).congr fun x _ => eval_eq _ _
theorem comp {f' : V a → V m'} (h : CoreArithmeticNs226 d S f g) (h' : ∀ i, CoreArithmeticNs226 d' S f' (f · i)) : CoreArithmeticNs226 (d * d') S f' g :=
  h.elim fun _ p => (poly_eq_of_mvpoly_lem_20 p.1 h').congr p.2
theorem ext {f' : V a → V m'} (h : CoreArithmeticNs226 d S f g) (h' : ∀ i, ∃ l, ∀ x ∈ S, f x i = f' x l) : CoreArithmeticNs226 d S f' g :=
  (h.comp fun i => matrix_linear_prop_lem_36 (h' i)).mono (mul_one d).le
theorem witt_subspace_eq_of_mvpoly_poly_lem (h : CoreArithmeticNs226 d S f g) {p : Polynomial ℂ} (l : p.natDegree ≤ d') : CoreArithmeticNs226 (d' * d) S f fun x => p.eval (g x) :=
  (core_arithmetic_prop_lem_8 (range (p.natDegree + 1)) fun i c => ((h.pow i).matrix_det_eq_zero_lem_2 (p.coeff i)).mono
    (Nat.mul_le_mul_right _ ((Nat.lt_succ_iff.1 (mem_range.1 c)).trans l))).congr fun _ _ => Polynomial.eval_eq_sum_range _
theorem complex_analytic_eq_of_matrix_lem_20 {l n k : Type} [Fintype n] {P : V a → Matrix l n ℂ} {Q : V a → Matrix n k ℂ} (p : ∀ i j, CoreArithmeticNs226 d S f (P · i j))
    (q : ∀ i j, CoreArithmeticNs226 d' S f (Q · i j)) (i : l) (j : k) : CoreArithmeticNs226 (d + d') S f fun x => (P x * Q x) i j := core_arithmetic_prop_lem_8 _ fun t _ => (p i t).mul (q t j)
theorem matrix_linear_eq_lem_6810 (o : IsOpen S) (n : AnalyticOnNhd ℂ f S) (h : CoreArithmeticNs226 d S f g) : AnalyticOnNhd ℂ g S := h.elim fun P p =>
  AnalyticOnNhd.congr o (fun x c => mvpoly_poly_eq_lem_680 (analyticAt_pi_iff.1 (n x c)) P) fun x c => (p.2 x c).symm
theorem deriv_sum_eq_of_coeff_lem (o : IsOpen S) (n : PolynomialRingsNs1072 R S f) (h : CoreArithmeticNs226 d S f g) (j : Fin a) : CoreArithmeticNs226 (d + R) S f fun x => fderiv ℂ g x (Pi.single j 1) := by
  obtain ⟨P, p, e⟩ := h
  refine (core_arithmetic_prop_lem_8 univ fun i _ => mul ⟨pderiv i P, (deriv_tot_deg_lt_of_mvpoly_poly_lem P i).trans p, fun _ _ => rfl⟩ (n.2 i j)).congr fun x c => ?_
  rw [EventuallyEq.fderiv_eq (eventually_of_mem (o.mem_nhds c) e),
    (deriv_sum_eq_of_mvpoly_poly_lem_78 (hasFDerivAt_pi'.1 (n.1 x c).differentiableAt.hasFDerivAt) P).fderiv]
  simp
end CoreArithmeticNs226
theorem analytic_deriv_eq_of_diff_lem {f : V a → V m} {x : V a} (h : DifferentiableAt ℂ f x) (v : V a) (i : Fin m) : fderiv ℂ f x v i = fderiv ℂ (f · i) x v := by
  rw [(hasFDerivAt_pi'.1 h.hasFDerivAt i).fderiv]; rfl
theorem PolynomialRingsNs1072.convexMeasureDef_16 {S : Set (V a)} {f : V a → V m} (h : ∀ i, AnalyticOnNhd ℂ (f · i) S ∧ ∀ j, CoreArithmeticNs226 R S f fun x => fderiv ℂ (f · i) x (Pi.single j 1)) : PolynomialRingsNs1072 R S f :=
  have n : AnalyticOnNhd ℂ f S := analyticOnNhd_pi_iff.2 fun i => (h i).1
  ⟨n, fun i j => ((h i).2 j).congr fun x c => analytic_deriv_eq_of_diff_lem (n x c).differentiableAt _ _⟩
theorem PolynomialRingsNs1072.mono {S S' : Set (V a)} {f : V a → V m} (h : PolynomialRingsNs1072 R S f) (l : R ≤ R') (u : S' ⊆ S) : PolynomialRingsNs1072 R' S' f :=
  ⟨h.1.mono u, fun i j => ((h.2 i j).mono l).complex_analytic_mem_lem_98 u⟩
theorem CoreArithmeticNs3388.mono {S S' : Set (V a)} {g g' : V a → ℂ} (h : CoreArithmeticNs3388 ζ R S g) (l : R ≤ R') (u : S' ⊆ S) (e : ∀ x ∈ S', g' x = g x) : CoreArithmeticNs3388 ζ R' S' g' :=
  h.imp fun _ h => ⟨h.1.imp fun _ h => ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Nat.cast_le.2 l)⟩, h.2⟩, h.2.1, fun x c => by
    rw [e x c]; exact h.2.2 x (u c)⟩

variable {φ : V a → V r}
theorem ArtinGaloisNs144.matrix_linear_eq_lem_6810 (h : ArtinGaloisNs144 ζ R ρ φ) : AnalyticOnNhd ℂ φ (MatrixLinearNs1610 ρ a) := by
  obtain ⟨-, -, m, -, f, n, -, e⟩ := h
  exact analyticOnNhd_pi_iff.2 fun k => (CoreArithmeticNs226.matrix_linear_prop_lem_36 (e k)).matrix_linear_eq_lem_6810 norm_abs_ne_zero_lem_10 n.1
theorem ArtinGaloisNs144.complex_analytic_eq_lem_432 (h : ArtinGaloisNs144 ζ R ρ φ) (k : Fin r) : CoreArithmeticNs3388 ζ R (MatrixLinearNs1610 ρ a) (φ · k) := by
  obtain ⟨-, -, m, -, f, -, g, e⟩ := h
  exact (e k).elim fun i e => (g i).mono le_rfl subset_rfl e
theorem ArtinGaloisNs144.mono (h : ArtinGaloisNs144 ζ R ρ φ) (l : R ≤ R') (u : ρ' ≤ ρ) : ArtinGaloisNs144 ζ R' ρ' φ := by
  obtain ⟨p, q, m, b, f, n, g, e⟩ := h
  exact ⟨p.trans l, q.trans l, m, b.trans l, f, n.mono l (complex_analytic_lt_lem_16 u), fun i => (g i).mono l (complex_analytic_lt_lem_16 u) fun _ _ => rfl,
    fun k => (e k).imp fun i e x c => e x (complex_analytic_lt_lem_16 u c)⟩
theorem ArtinGaloisNs144.linear_recurrence_eq_of_computable_lem (h : ArtinGaloisNs144 ζ R ρ φ) {φ' : V a → V r'} (l : r' ≤ R) (u : ∀ k, ∃ k', ∀ x ∈ MatrixLinearNs1610 ρ a, φ' x k = φ x k') : ArtinGaloisNs144 ζ R ρ φ' := by
  obtain ⟨p, -, m, b, f, n, g, e⟩ := h
  exact ⟨p, l, m, b, f, n, g, fun k => (u k).elim fun k' u => (e k').imp fun i e x c => (u x c).trans (e x c)⟩
theorem ArtinGaloisNs144.congr (h : ArtinGaloisNs144 ζ R ρ φ) {φ' : V a → V r} (u : ∀ x ∈ MatrixLinearNs1610 ρ a, φ' x = φ x) : ArtinGaloisNs144 ζ R ρ φ' :=
  h.linear_recurrence_eq_of_computable_lem h.2.1 fun k => ⟨k, fun x c => congrFun (u x c) k⟩
theorem ArtinGaloisNs144.computable_eq_lem_18 {φ : V a → V (r + 1)} (h : ArtinGaloisNs144 ζ R ρ φ) : ArtinGaloisNs144 ζ R ρ fun x => Fin.tail (φ x) :=
  h.linear_recurrence_eq_of_computable_lem (le_self_add.trans h.2.1) fun k => ⟨k.succ, fun _ _ => rfl⟩
theorem PolynomialRingsNs50.mono (h : PolynomialRingsNs50 ζ R ρ φ) (l : R ≤ R') (u : ρ' ≤ ρ) : PolynomialRingsNs50 ζ R' ρ' φ := ⟨h.1.mono l u, fun x c => h.2 x (complex_analytic_lt_lem_16 u c)⟩
theorem PolynomialRingsNs50.comp {R₁ R₂ : ℕ} {ψ : V a' → V a} (h : PolynomialRingsNs50 ζ R₁ ρ φ) (h' : PolynomialRingsNs50 ζ R₂ ρ' ψ) (u : Set.MapsTo ψ (MatrixLinearNs1610 ρ' a') (MatrixLinearNs1610 ρ a))
    (l : ArtinGaloisNs144 ζ R ρ' (φ ∘ ψ)) : PolynomialRingsNs50 ζ R ρ' (φ ∘ ψ) := ⟨l, fun x c => by
  rw [fderiv_comp x (h.1.matrix_linear_eq_lem_6810 _ (u c)).differentiableAt (h'.1.matrix_linear_eq_lem_6810 x c).differentiableAt]
  exact (h.2 _ (u c)).comp (h'.2 x c)⟩
theorem deriv_inj_iff_of_diff_lem {x : V a} (h : DifferentiableAt ℂ φ x) : Function.Injective (fderiv ℂ φ x) ↔ ∀ v, (∀ k, fderiv ℂ (φ · k) x v = 0) → v = 0 := by
  rw [injective_iff_map_eq_zero]
  exact forall_congr' fun v => imp_congr_left (by simp only [funext_iff, analytic_deriv_eq_of_diff_lem h, Pi.zero_apply])

variable {S S' : Set (V r)} {Q Q' : ∀ a, (V a → V r) → Prop}
theorem CoreArithmeticNs1474.convexMeasureDef_16 [Fintype ι] (a : ι → ℕ) (φ : ∀ i, V (a i) → V r) (n : Fintype.card ι ≤ R)
    (h : ∀ p ∈ S, ∃ i, (PolynomialRingsNs50 ζ R 1000 (φ i) ∧ Q _ (φ i)) ∧ ∃ x ∈ ArtinGaloisNs846 (a i), φ i x = p) : CoreArithmeticNs1474 ζ R S Q := by
  let e := (Fintype.equivFin {i // PolynomialRingsNs50 ζ R 1000 (φ i) ∧ Q _ (φ i)}).symm
  refine ⟨_, (Fintype.card_subtype_le _).trans n, fun i => a (e i), fun i => φ (e i), fun i => (e i).2, fun p c => ?_⟩
  obtain ⟨i, q, z⟩ := h p c
  obtain ⟨j, u⟩ := e.surjective ⟨i, q⟩
  obtain rfl : (e j).1 = i := congrArg Subtype.val u
  exact ⟨j, z⟩
theorem CoreArithmeticNs1474.push (h : CoreArithmeticNs1474 ζ R S Q) (l : R ≤ R') (u : S' ⊆ S) (Φ : V r → V r') {Q' : ∀ a, (V a → V r') → Prop}
    (g : ∀ a (ψ : V a → V r), PolynomialRingsNs50 ζ R 1000 ψ → Q a ψ → ∀ x ∈ ArtinGaloisNs846 a, ψ x ∈ S' → PolynomialRingsNs50 ζ R' 1000 (Φ ∘ ψ) ∧ Q' a (Φ ∘ ψ)) : CoreArithmeticNs1474 ζ R' (Φ '' S') Q' := by
  obtain ⟨N, n, a, ψ, c, v⟩ := h
  refine .convexMeasureDef_16 a (fun i => Φ ∘ ψ i) (by simpa using n.trans l) ?_
  rintro _ ⟨p, q, rfl⟩
  obtain ⟨i, x, y, rfl⟩ := v p (u q)
  exact ⟨i, g _ _ (c i).1 (c i).2 x y q, x, y, rfl⟩
theorem CoreArithmeticNs1474.mono (h : CoreArithmeticNs1474 ζ R S Q) (l : R ≤ R') (u : S' ⊆ S) (g : ∀ a ψ, PolynomialRingsNs50 ζ R 1000 ψ → Q a ψ → Q' a ψ := by exact fun _ _ _ => id) :
    CoreArithmeticNs1474 ζ R' S' Q' := by
  simpa using h.push l u id fun a ψ c q _ _ _ => ⟨c.mono l le_rfl, g a ψ c q⟩
theorem CoreArithmeticNs1474.convex_measure_prop_of_measurable_lem_2 [Fintype ι] {T : ι → Set (V r)} (h : ∀ i, CoreArithmeticNs1474 ζ R (T i) Q) (l : R ≤ R') (n : Fintype.card ι * R ≤ R')
    (u : ∀ p ∈ S, ∃ i, p ∈ T i) : CoreArithmeticNs1474 ζ R' S Q := by
  choose N b a ψ c v using h
  refine .convexMeasureDef_16 (ι := Σ i, Fin (N i)) (fun t => a t.1 t.2) (fun t => ψ t.1 t.2) (by
    rw [Fintype.card_sigma]; exact (sum_le_card_nsmul _ _ R fun i _ => by simpa using b i).trans n) fun p q => ?_
  obtain ⟨i, q⟩ := u p q
  obtain ⟨j, z⟩ := v i p q
  exact ⟨⟨i, j⟩, ⟨(c i j).1.mono l le_rfl, (c i j).2⟩, z⟩
theorem CoreArithmeticNs1474.convex_measure_prop_of_measurable_lem (h : CoreArithmeticNs1474 ζ R S Q) (h' : CoreArithmeticNs1474 ζ R S' Q) (n : 2 * R ≤ R') : CoreArithmeticNs1474 ζ R' (S ∪ S') Q :=
  .convex_measure_prop_of_measurable_lem_2 (T := fun b : Bool => cond b S S') (fun b => by cases b <;> assumption) (by omega) n fun _ q => q.elim (⟨true, ·⟩) (⟨false, ·⟩)
theorem CoreArithmeticNs1474.polynomial_rings_eq_lem_4 {R₁ : ℕ} (h : CoreArithmeticNs1474 ζ R S Q) (π : V r' → V r) {T : Set (V r')} {Q' : ∀ a, (V a → V r') → Prop} (u : Set.MapsTo π T S)
    (g : ∀ a (ψ : V a → V r), PolynomialRingsNs50 ζ R 1000 ψ → Q a ψ → CoreArithmeticNs1474 ζ R₁ (T ∩ π ⁻¹' (ψ '' ArtinGaloisNs846 a)) Q') (l : R₁ ≤ R') (n : R * R₁ ≤ R') : CoreArithmeticNs1474 ζ R' T Q' := by
  obtain ⟨N, b, a, ψ, c, v⟩ := h
  exact .convex_measure_prop_of_measurable_lem_2 (fun i => g _ _ (c i).1 (c i).2) l ((Nat.mul_le_mul_right _ (by simpa using b)).trans n) fun p q =>
    (v _ (u q)).imp fun _ z => ⟨q, z⟩
theorem CoreArithmeticNs1474.mvpoly_poly_eq_lem {φ : V a → V r} (c : PolynomialRingsNs50 ζ R 1000 φ) (q : Q a φ) (n : 1 ≤ R) : CoreArithmeticNs1474 ζ R (φ '' ArtinGaloisNs846 a) Q :=
  .convexMeasureDef_16 (ι := Unit) (fun _ => a) (fun _ => φ) n fun _ z => ⟨(), ⟨c, q⟩, z⟩

end PureShimuraBounds.PolynomialRingsNs120
