import Proofs.MvPolynomial.MvpolyPolyMatrixLe24
import Proofs.MvPolynomial.MvpolyPolyMatrix181

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs3922
open MvPolynomial Filter Topology
open scoped Classical
variable {s a k r T T₀ x y : ℕ} {ζ : V s} {F : ℕ → ℕ} {ρ : ℝ} {𝒮 : Finset (MvPolynomial (Option (Fin r)) ℂ)}

theorem aux_sym_9227 {X ι : Type} [TopologicalSpace X] [Fintype ι] {S : Set X} (c : IsPreconnected S) {g : ι → X → ℂ}
    (h : ∀ i, ContinuousOn (g i) S)
    (n : ∀ x ∈ S, ∀ y ∈ S, (Finset.univ.filter (g · x = 0)).card = (Finset.univ.filter (g · y = 0)).card) (i : ι) :
    (∀ x ∈ S, g i x = 0) ∨ ∀ x ∈ S, g i x ≠ 0 := by
  let _ : TopologicalSpace (Finset ι) := ⊥
  have : DiscreteTopology (Finset ι) := ⟨rfl⟩
  have k : ContinuousOn (fun x => Finset.univ.filter (g · x = 0)) S := fun x m => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    have e : ∀ᶠ y in 𝓝[S] x, ∀ j, g j x ≠ 0 → g j y ≠ 0 := eventually_all.2 fun j => by
      by_cases z : g j x = 0
      · simp [z]
      · exact (Tendsto.eventually_ne (h j x m) z).mono fun _ p _ => p
    filter_upwards [e, self_mem_nhdsWithin] with y p q
    refine Finset.eq_of_subset_of_card_le (fun j l => ?_) (n x m y q).le
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, not_not.1 fun z => p j z (Finset.mem_filter.1 l).2⟩
  by_contra! H
  obtain ⟨⟨x, m, p⟩, y, m', q⟩ := H
  have e : Finset.univ.filter (g · y = 0) = Finset.univ.filter (g · x = 0) := c.constant k m' m
  exact p (Finset.mem_filter.1 (e.le (Finset.mem_filter.2 ⟨Finset.mem_univ i, q⟩))).2

theorem aux_sym_624 (o : AuxNs4220 ζ F) {j : ℕ} (p : x ≤ A j T) (l : j ≤ 9 := by decide) : x ≤ F^[1] T := p.trans ((AuxNs4961.aux_le_lem_8047 l).trans (o.aux_sym_8744.le T))
theorem aux_sym_273 (o : AuxNs4220 ζ F) (b : aux_sym_6058 T) (p : x ≤ T) (q : y ≤ T) : x * y ≤ F^[1] T := aux_sym_624 o (AuxNs4961.aux_sym_255 b (j := 0) p q)
theorem aux_sym_43 (o : AuxNs4220 ζ F) (b : aux_sym_6058 T) (p : x ≤ T) : x + 1 ≤ F^[1] T := aux_sym_624 o (AuxNs4961.ad b (j := 0) p (AuxNs4961.aux_sym_2745 b (by norm_num)))

theorem aux_decl_83 (cmp : auxDef_10406) (o : AuxNs4220 ζ F) (b : aux_sym_6058 T) {h : V a → V k} {β : V a → V r} (p : aux_sym_567 ζ T ρ h) (q : aux_sym_567 ζ T ρ β) (i : Fin k) :
    aux_sym_567 ζ (F^[4] T) ρ fun x => (Fin.cons (h x i) (β x) : V (r + 1)) := by
  have u := (cmp _ ζ F T o b _ _ _ _ p).2.2.2.1 _ _ q
  refine u.aux_sym_152 (le_trans (by have := i.2; omega) u.2.1) fun j => ?_
  induction j using Fin.cases with
  | zero => exact ⟨Fin.castAdd r i, fun x _ => by simp⟩
  | succ j => exact ⟨Fin.natAdd k j, fun x _ => by simp⟩

variable (𝒮) in
def AuxStruct77 (a : ℕ) (ψ : V a → V (r + 1)) : Prop := ∀ P ∈ 𝒮, (∀ x ∈ aux_sym_6279 1000 a, (aux_sym_347 P (Fin.tail (ψ x))).eval (ψ x 0) = 0) ∨
  ∀ x ∈ aux_sym_6279 1000 a, (aux_sym_347 P (Fin.tail (ψ x))).eval (ψ x 0) ≠ 0
variable (𝒮 ρ) in
def aux_sym_5292 (β : V a → V r) (h : V a → V k) : Prop := ∀ P ∈ 𝒮, (∀ x ∈ aux_sym_6279 ρ a, aux_sym_347 P (β x) = 0) ∨
  ((∀ x ∈ aux_sym_6279 ρ a, ∀ Y, (aux_sym_347 P (β x)).eval Y = 0 → Y ∈ Set.range (h x)) ∧
    ∀ i, (∀ x ∈ aux_sym_6279 ρ a, (aux_sym_347 P (β x)).eval (h x i) = 0) ∨ ∀ x ∈ aux_sym_6279 ρ a, (aux_sym_347 P (β x)).eval (h x i) ≠ 0)

theorem aux_mem_lem_2513 (cmp : auxDef_10406) (fb : auxDef_11671) (o : AuxNs4220 ζ F) (b : aux_sym_6058 T) {β : V a → V r} {h : V a → V k} (c : AuxNs204 ζ T 1000 β) (l : aux_sym_567 ζ T 1000 h)
    (inj : ∀ x ∈ aux_sym_6279 1000 a, Function.Injective (h x)) (H : aux_sym_5292 1000 𝒮 β h) :
    AuxNs2555 ζ (F^[69] T) {p : V (r + 1) | Fin.tail p ∈ β '' AuxStruct101 a} (AuxStruct77 𝒮) := by
  have aux_sym_8407 := o.aux_sym_7269 b 60
  have aux_sym_6691 := o.aux_sym_7269 aux_sym_8407 4
  have e : F^[4] (F^[4] (F^[60] T)) = F^[68] T := by rw [aux_lem_29368, aux_lem_29368]
  have aux_sym_2265 := (fb _ ζ F T o b a k h l inj).push (R' := F^[68] T) (o.mono T (by omega)) subset_rfl
    (fun p => (Fin.cons (p 0) (β (Fin.tail p)) : V (r + 1))) (Q' := AuxStruct77 𝒮) fun a' ψ h_step_27512 q _ _ _ => by
      have l1 := (cmp _ ζ F _ o aux_sym_8407 _ _ _ _ (c.1.mono (o.le 60 T) le_rfl)).2.2.1 _ _ _ h_step_27512.1.aux_decl_195 fun w m => (q w m).1
      have aux_sym_1247 := aux_decl_83 cmp o aux_sym_6691 (h_step_27512.1.mono (o.le 4 _) le_rfl) l1 0
      rw [e] at aux_sym_1247
      refine ⟨⟨aux_sym_1247, fun w m => (complex_deriv_iff_lem_2 (aux_sym_1247.aux_sym_5420 w m).differentiableAt).2 fun v z => ?_⟩, fun P hP => ?_⟩
      · refine (complex_deriv_iff_lem_2 (h_step_27512.1.aux_sym_5420 w m).differentiableAt).1 (h_step_27512.2 w m) v fun j => ?_
        have dt := (h_step_27512.1.aux_decl_195.aux_sym_5420 w m).differentiableAt
        have z' : fderiv ℂ (fun x => Fin.tail (ψ x)) w v = 0 := c.2 _ (q w m).1 (by
          rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w (c.1.aux_sym_5420 _ (q w m).1).differentiableAt dt]
          exact funext fun i => (complex_deriv_eq_lem_26 (l1.aux_sym_5420 w m).differentiableAt v i).trans (z i.succ))
        induction j using Fin.cases with
        | zero => exact z 0
        | succ j => exact (complex_deriv_eq_lem_26 dt v j).symm.trans (congrFun z' j)
      · simp only [Function.comp_apply, Fin.tail_cons, Fin.cons_zero]
        exact (H P hP).imp (fun z w m => by rw [z _ (q w m).1, Polynomial.eval_zero]) fun z w m u => (q w m).2 (z.1 _ (q w m).1 _ u)
  have sec : ∀ i, AuxNs2555 ζ (F^[68] T) ((fun x => (Fin.cons (h x i) (β x) : V (r + 1))) '' AuxStruct101 a) (AuxStruct77 𝒮) := fun i => by
    have aux_sym_1247 := (aux_decl_83 cmp o b l c.1 i).mono (o.mono T (k := 68) (by omega)) le_rfl
    refine AuxNs2555.aux_sym_62 ⟨aux_sym_1247, fun w m => (complex_deriv_iff_lem_2 (aux_sym_1247.aux_sym_5420 w m).differentiableAt).2 fun v z =>
      (complex_deriv_iff_lem_2 (c.1.aux_sym_5420 w m).differentiableAt).1 (c.2 w m) v fun j => z j.succ⟩ (fun P hP => ?_) (le_trans (by norm_num) (o.aux_sym_7269 b 68))
    simp only [Fin.tail_cons, Fin.cons_zero]
    exact (H P hP).elim (fun z => .inl fun w m => by rw [z w m, Polynomial.eval_zero]) fun z => z.2 i
  refine AuxNs2555.aux_lem_22 (ι := Option (Fin k)) (T := fun i => i.elim ((fun p : V (a + 1) => (Fin.cons (p 0) (β (Fin.tail p)) : V (r + 1))) ''
      {p | Fin.tail p ∈ AuxStruct101 a ∧ p 0 ∉ Set.range (h (Fin.tail p))}) fun i => (fun x => (Fin.cons (h x i) (β x) : V (r + 1))) '' AuxStruct101 a)
    (fun i => by cases i; exacts [aux_sym_2265, sec _]) (o.mono T (by omega)) ?_ ?_
  · rw [Fintype.card_option, Fintype.card_fin]
    exact (aux_sym_273 o (o.aux_sym_7269 b 68) ((aux_sym_43 o b l.2.1).trans (o.mono T (by omega))) le_rfl).trans_eq (aux_lem_29368 F 1 68 T)
  · rintro p ⟨x, m, q⟩
    by_cases u : p 0 ∈ Set.range (h x)
    · obtain ⟨i, u⟩ := u
      exact ⟨some i, x, m, by simp only [u, q, Fin.cons_self_tail]⟩
    · exact ⟨none, Fin.cons (p 0) x, ⟨m, u⟩, by simp only [Fin.tail_cons, Fin.cons_zero, q, Fin.cons_self_tail]⟩

theorem matrix_eq_lem_261 (n : ℕ) (w : V a) : mono (Matrix.diagonal fun _ => n) w = w ^ n := funext fun j =>
  (Finset.prod_eq_single j (fun i _ e => by rw [Matrix.diagonal_apply_ne' _ e, pow_zero]) (by simp)).trans (by simp)

theorem aux_sym_216 (cmp : auxDef_10406) (ref : auxDef_9991) (ord : auxDef_6686) (aux_sym_676 : auxDef_1136) (fb : auxDef_11671) (o : AuxNs4220 ζ F) (b : aux_sym_6058 T) {φ : V a → V r} (c : AuxNs204 ζ T 1000 φ)
    (aux_sym_3081 : T₀.factorial ≤ T) (cl : ∀ P ∈ 𝒮, ∀ p, (aux_sym_347 P p).natDegree ≠ 0 → pderiv none P ∈ 𝒮) (zp : ∀ 𝒬 ⊆ 𝒮, aux_sym_4942 ζ T₀ (∏ P ∈ 𝒬, P))
    (aux_sym_2745 : ∀ Q, aux_sym_4942 ζ T₀ Q → ∀ x ∈ aux_sym_6279 1000 a, ∀ x' ∈ aux_sym_6279 1000 a, (aux_sym_347 Q (φ x)).degree = (aux_sym_347 Q (φ x')).degree ∧
      (aux_sym_347 Q (φ x)).roots.toFinset.card = (aux_sym_347 Q (φ x')).roots.toFinset.card) :
    AuxNs2555 ζ (F^[83] T) {p : V (r + 1) | Fin.tail p ∈ φ '' AuxStruct101 a} (AuxStruct77 𝒮) := by
  have aux_sym_7014 : ∀ P ∈ 𝒮, aux_sym_4942 ζ T₀ P := fun P m => by simpa using zp {P} (by simpa using m)
  have aux_sym_7635 : (1 : V a) ∈ AuxStruct101 a := fun j => by simp
  have m1 : (1 : V a) ∈ aux_sym_6279 1000 a := aux_subset_lem_218 (by norm_num) aux_sym_7635
  have aux_sym_8380 : T₀ ≤ T := (Nat.self_le_factorial _).trans aux_sym_3081
  have aux_sym_1120 : (65536 : ℝ) ≤ T := by exact_mod_cast b
  obtain ⟨𝒬, aux_sym_4563⟩ : ∃ 𝒬 : Finset _, 𝒬 = 𝒮.filter fun P => aux_sym_347 P (φ 1) ≠ 0 := ⟨_, rfl⟩
  have sub : 𝒬 ⊆ 𝒮 := aux_sym_4563 ▸ Finset.filter_subset _ _
  have nz : ∀ P ∈ 𝒮, ∀ x ∈ aux_sym_6279 1000 a, P ∈ 𝒬 ↔ aux_sym_347 P (φ x) ≠ 0 := fun P m x aux_sym_4537 => by
    rw [aux_sym_4563, Finset.mem_filter, and_iff_right m, Ne, Ne, ← Polynomial.degree_eq_bot, ← Polynomial.degree_eq_bot, (aux_sym_2745 P (aux_sym_7014 P m) 1 m1 x aux_sym_4537).1]
  have aux_sym_6313 : ∀ p, aux_sym_347 (∏ P ∈ 𝒬, P) p = ∏ P ∈ 𝒬, aux_sym_347 P p := fun p => map_prod (aeval _) _ _
  have aux_sym_1763 := zp 𝒬 sub
  generalize ∏ P ∈ 𝒬, P = Q at aux_sym_6313 aux_sym_1763
  have aux_sym_9284 : aux_sym_347 Q (φ 1) ≠ 0 := by rw [aux_sym_6313]; exact Finset.prod_ne_zero_iff.2 fun P m => (nz P (sub m) 1 m1).1 m
  have aux_sym_3391 : (aux_sym_347 Q (φ 1)).natDegree ≤ T₀ := (mvpoly_poly_le_lem_54 _ _).trans aux_sym_1763.aux_sym_377
  have aux_sym_1691 : (aux_sym_347 Q (φ 1)).roots.toFinset.card ≤ T := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans (aux_sym_3391.trans aux_sym_8380)
  have aux_sym_10281 := Polynomial.degree_eq_natDegree aux_sym_9284
  generalize (aux_sym_347 Q (φ 1)).natDegree = d at aux_sym_3391 aux_sym_10281
  have aux_sym_10039 : d.factorial ≤ T := (Nat.factorial_le aux_sym_3391).trans aux_sym_3081
  have r1 : (1 : ℝ) < 1 + 1 / T := lt_add_of_pos_right _ (by positivity)
  have aux_sym_1009 : (1 + 1 / T : ℝ) ^ d.factorial ≤ 1000 := by
    refine (pow_le_pow_right₀ r1.le aux_sym_10039).trans ((pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp (1 / T))) T).trans ?_)
    rw [← Real.exp_nat_mul, mul_one_div_cancel (by positivity)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  obtain ⟨h, aux_sym_5420, hh⟩ := aux_sym_676 a d _ (1 + 1 / T) (fun x => aux_sym_347 Q (φ x)) (by positivity)
    (fun i x m => by
      simp only [complex_coeff_eq_lem_6]
      exact complex_analytic_of_mvpoly_lem_9 (analyticAt_pi_iff.1 (c.1.aux_sym_5420 x (aux_subset_lem_139 aux_sym_1009 m))) _)
    fun x m => ⟨(aux_sym_2745 Q aux_sym_1763 x (aux_subset_lem_139 aux_sym_1009 m) 1 m1).1.trans aux_sym_10281, (aux_sym_2745 Q aux_sym_1763 x (aux_subset_lem_139 aux_sym_1009 m) 1 m1).2⟩
  have aux_sym_1713 := (ord _ ζ F T o b a c.1.1).1 (Matrix.diagonal fun _ => d.factorial) (1 + 1 / T)
    (fun i j => by rw [Matrix.diagonal_apply]; split_ifs; exacts [aux_sym_10039, T.zero_le])
    (by rw [Matrix.diagonal_map Nat.cast_zero, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 d.factorial_ne_zero)
  rw [funext (matrix_eq_lem_261 d.factorial)] at aux_sym_1713
  have h_step_35446 : Set.MapsTo (fun w : V a => w ^ d.factorial) (aux_sym_6279 (1 + 1 / T) a) (aux_sym_6279 1000 a) := fun w m j => ⟨pow_ne_zero _ (m j).1,
    ((norm_pow _ _).trans_lt (pow_lt_pow_left₀ (m j).2 (norm_nonneg _) d.factorial_ne_zero)).trans_le aux_sym_1009⟩
  have aux_sym_8407 := o.aux_sym_7269 b 1
  have aux_sym_7089 := o.aux_sym_7269 aux_sym_8407 4
  have aux_sym_1136 := o.aux_sym_7269 aux_sym_7089 4
  have aux_sym_4544 := c.comp aux_sym_1713 h_step_35446 ((cmp _ ζ F _ o aux_sym_8407 _ _ _ _ (c.1.mono (o.le 1 T) le_rfl)).2.2.1 _ _ _ aux_sym_1713.1 h_step_35446)
  have aux_sym_5923 : ∀ P ∈ 𝒬, ∀ w ∈ aux_sym_6279 (1 + 1 / T) a, ∀ Y, (aux_sym_347 P (φ (w ^ d.factorial))).eval Y = 0 → Y ∈ Set.range (h w) := fun P m w aux_sym_4542 Y z =>
    ((hh w aux_sym_4542).2 Y).1 (by rw [aux_sym_6313, Polynomial.eval_prod]; exact Finset.prod_eq_zero m z)
  have co : ∀ P ∈ 𝒬, ∀ i, (∀ w ∈ aux_sym_6279 (1 + 1 / T) a, (aux_sym_347 P (φ (w ^ d.factorial))).eval (h w i) = 0) ∨
      ∀ w ∈ aux_sym_6279 (1 + 1 / T) a, (aux_sym_347 P (φ (w ^ d.factorial))).eval (h w i) ≠ 0 := fun P m => by
    have e : ∀ w ∈ aux_sym_6279 (1 + 1 / T) a, (Finset.univ.filter fun i => (aux_sym_347 P (φ (w ^ d.factorial))).eval (h w i) = 0).card =
        (aux_sym_347 P (φ (w ^ d.factorial))).roots.toFinset.card := fun w aux_sym_4542 => by
      rw [← Finset.card_image_of_injective _ (hh w aux_sym_4542).1]
      congr 1
      ext Y
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ((nz P (sub m) _ (h_step_35446 aux_sym_4542)).1 m), Finset.mem_image]
      exact ⟨fun ⟨i, p, q⟩ => q ▸ (Finset.mem_filter.1 p).2, fun z => (aux_sym_5923 P m w aux_sym_4542 Y z).imp fun i q =>
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [q]; exact z⟩, q⟩⟩
    refine aux_sym_9227 aux_lem_4602 (g := fun i w => (aux_sym_347 P (φ (w ^ d.factorial))).eval (h w i)) (fun i w aux_sym_4542 => ?_) fun w aux_sym_4542 w' h_step_24176 =>
      (e w aux_sym_4542).trans ((aux_sym_2745 P (aux_sym_7014 P (sub m)) _ (h_step_35446 aux_sym_4542) _ (h_step_35446 h_step_24176)).2.trans (e w' h_step_24176).symm)
    simp only [eval_eq_of_complex_lem_16]
    refine (complex_analytic_of_mvpoly_lem_9 (fun j => ?_) P).continuousAt.continuousWithinAt
    cases j
    exacts [analyticAt_pi_iff.1 (aux_sym_5420 w aux_sym_4542) i, analyticAt_pi_iff.1 (aux_sym_4544.1.aux_sym_5420 w aux_sym_4542) _]
  have aux_sym_10448 : ∀ i, ∃ P ∈ 𝒮, ∀ w ∈ aux_sym_6279 (1 + 1 / T) a, (aux_sym_347 P (φ (w ^ d.factorial))).eval (h w i) = 0 ∧
      (aux_sym_347 P (φ (w ^ d.factorial))).derivative.eval (h w i) ≠ 0 := fun i => by
    have m0 : (1 : V a) ∈ aux_sym_6279 (1 + 1 / T) a := aux_subset_lem_218 r1 aux_sym_7635
    have z := ((hh 1 m0).2 _).2 ⟨i, rfl⟩
    rw [aux_sym_6313, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at z
    obtain ⟨P, m, aux_sym_6281⟩ := (𝒬.filter fun P => (aux_sym_347 P (φ (1 ^ d.factorial))).eval (h 1 i) = 0).exists_min_image
      (fun P => (aux_sym_347 P (φ (1 ^ d.factorial))).natDegree) (z.imp fun _ => Finset.mem_filter.2)
    obtain ⟨m, z⟩ := Finset.mem_filter.1 m
    have d0 := (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root ((nz P (sub m) _ (h_step_35446 m0)).1 m) z)).ne'
    have m' := (nz _ (cl P (sub m) _ d0) _ (h_step_35446 m0)).2 fun e => d0 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero ((mvpoly_eq_lem_125 _ _).trans e))
    refine ⟨P, sub m, fun w aux_sym_4542 => ⟨(co P m i).resolve_right (fun q => q 1 m0 z) w aux_sym_4542, ?_⟩⟩
    rw [mvpoly_eq_lem_125]
    refine (co _ m' i).resolve_left (fun q => ?_) w aux_sym_4542
    have := aux_sym_6281 _ (Finset.mem_filter.2 ⟨m', q 1 m0⟩)
    rw [← mvpoly_eq_lem_125] at this
    exact this.not_gt (Polynomial.natDegree_derivative_lt d0)
  choose P aux_sym_8069 hP using aux_sym_10448
  have h_step_45198 : T ≤ F^[4] (F^[1] T) := (o.le 1 T).trans (o.le 4 _)
  have aux_sym_5791 := (cmp _ ζ F _ o aux_sym_7089 _ _ _ _ aux_sym_4544.1).2.2.2.2 _ (aux_sym_1691.trans h_step_45198) h P aux_sym_5420 fun i => ⟨(aux_sym_7014 _ (aux_sym_8069 i)).mono (aux_sym_8380.trans h_step_45198), hP i⟩
  obtain ⟨N, hN, a', ψ, hψ, aux_sym_5928⟩ := ref _ ζ F T o b a c.1.1
  have e : F^[69] (F^[4] (F^[4] (F^[4] (F^[1] T)))) = F^[82] T := by rw [aux_lem_29368, aux_lem_29368, aux_lem_29368, aux_lem_29368]
  refine AuxNs2555.aux_lem_22 (R := F^[82] T) (T := fun i => {p | Fin.tail p ∈ ((φ ∘ fun w => w ^ d.factorial) ∘ ψ i) '' AuxStruct101 (a' i)}) (fun i => ?_)
    (o.mono T (by omega)) ?_ ?_
  · obtain ⟨h_step_27512, h_step_3013, -⟩ := hψ i
    have h_step_54460 := h_step_27512.1.mono ((o.le 4 _).trans (o.le 4 _)) le_rfl
    rw [← e]
    refine aux_mem_lem_2513 cmp fb o (o.aux_sym_7269 aux_sym_1136 4) (aux_sym_4544.comp h_step_27512 h_step_3013 ((cmp _ ζ F _ o aux_sym_1136 _ _ _ _ (aux_sym_4544.1.mono (o.le 4 _) le_rfl)).2.2.1 _ _ _ h_step_54460 h_step_3013))
      ((cmp _ ζ F _ o aux_sym_1136 _ _ _ _ aux_sym_5791).2.2.1 _ _ _ h_step_54460 h_step_3013) (fun x m => (hh _ (h_step_3013 m)).1) fun P m => ?_
    by_cases q : P ∈ 𝒬
    · exact .inr ⟨fun x aux_sym_4537 => aux_sym_5923 P q _ (h_step_3013 aux_sym_4537), fun j => (co P q j).imp (fun z x aux_sym_4537 => z _ (h_step_3013 aux_sym_4537)) fun z x aux_sym_4537 => z _ (h_step_3013 aux_sym_4537)⟩
    · exact .inl fun x aux_sym_4537 => not_not.1 fun z => q ((nz P m _ (h_step_35446 (h_step_3013 aux_sym_4537))).2 z)
  · rw [Fintype.card_fin]
    exact (aux_sym_273 o (o.aux_sym_7269 b 82) (hN.trans (o.mono T (by omega))) le_rfl).trans_eq (aux_lem_29368 F 1 82 T)
  · rintro p ⟨x, m, q⟩
    choose w hw using fun j => IsAlgClosed.exists_pow_nat_eq (x j) d.factorial_pos
    obtain ⟨i, v, mv, e⟩ := aux_sym_5928 w fun j => ⟨fun z => (m j).1 (by rw [← hw, z, zero_pow d.factorial_ne_zero]),
      (pow_le_one_iff_of_nonneg (norm_nonneg _) d.factorial_ne_zero).1 (by rw [← norm_pow, hw]; exact (m j).2)⟩
    exact ⟨i, v, mv, (congrArg φ (funext fun j => (congrArg (fun u : V a => u j ^ d.factorial) e).trans (hw j))).trans q⟩

theorem aux_sym_425 (o : AuxNs4220 ζ F) (b : aux_sym_6058 T) (l : r ≤ T) : ∃ 𝒮 : Finset (MvPolynomial (Option (Fin r)) ℂ),
    (∀ Q, aux_sym_4942 ζ T Q → rename (finSuccEquiv r) Q ∈ 𝒮) ∧ (∀ P ∈ 𝒮, ∀ p, (aux_sym_347 P p).natDegree ≠ 0 → pderiv none P ∈ 𝒮) ∧
      ∀ 𝒬 ⊆ 𝒮, aux_sym_4942 ζ (F^[3] T) (∏ P ∈ 𝒬, P) := by
  have aux_sym_8407 := o.aux_sym_7269 b 1
  have u := o.le 1 T
  have r1 := aux_sym_43 o b l
  have hL : ∀ j ≤ T, AuxNs924.aux_sym_9569^[3] (F^[1] T) * T ^ j ≤ A 2 (F^[1] T) := fun j h => AuxNs4961.aux_sym_255 aux_sym_8407 (AuxNs924.aux_le_lem_5047 aux_sym_8407) (AuxNs4961.aux_sym_9569 aux_sym_8407 (j := 0) u (h.trans u))
  obtain ⟨S, cS, hS⟩ := mvpoly_complex_iff_lem_12 (ζ := ζ) (κ := Option (Fin r)) (AuxNs4961.aux_sym_7269 aux_sym_8407 (j := 2)) le_rfl
    (by rw [Fintype.card_option, Fintype.card_fin]; exact AuxNs4961.ad aux_sym_8407 (AuxNs4961.aux_sym_151 (o.aux_sym_842 0 T)) (AuxNs4961.aux_sym_151 r1))
  rw [AuxNs4961.aux_eq_lem_6854] at cS
  have mk : ∀ P, (∃ j ≤ T, aux_sym_5249 ζ T (AuxNs924.aux_sym_9569^[3] (F^[1] T) * T ^ j) P ∧ ∀ p, (aux_sym_347 P p).natDegree + j ≤ T) → P ∈ S.filter fun P =>
      ∃ j ≤ T, aux_sym_5249 ζ T (AuxNs924.aux_sym_9569^[3] (F^[1] T) * T ^ j) P ∧ ∀ p, (aux_sym_347 P p).natDegree + j ≤ T := fun P ⟨j, h, z⟩ =>
    Finset.mem_filter.2 ⟨(hS P).2 (z.1.aux_decl_54 (AuxNs4961.aux_sym_151 u) (hL j h)), j, h, z⟩
  refine ⟨_, fun Q h => mk _ ?_, fun P m p d => mk _ ?_, fun 𝒬 sub => ?_⟩
  · have z := (h.aux_sym_8412 o (k := 0) u (by rw [Fintype.card_fin]; exact r1)).rename (finSuccEquiv r)
    exact ⟨0, T.zero_le, by rw [pow_zero, mul_one]; exact z, fun p => (mvpoly_poly_le_lem_54 _ p).trans z.aux_sym_377⟩
  · obtain ⟨j, -, z, q⟩ := (Finset.mem_filter.1 m).2
    have := q p
    refine ⟨j + 1, by omega, by rw [pow_succ, ← mul_assoc]; exact z.aux_decl_121 none, fun p' => ?_⟩
    have := q p'
    have := Polynomial.natDegree_derivative_le (aux_sym_347 P p')
    rw [← mvpoly_eq_lem_125]
    omega
  · have z := aux_sym_5249.aux_decl_100 (ζ := ζ) (d := fun _ => T) (L := fun _ => A 2 (F^[1] T)) (p := fun P => P) 𝒬 fun P m =>
      (Finset.mem_filter.1 (sub m)).2.elim fun j h => h.2.1.mono le_rfl (hL j h.1)
    have n := (Finset.card_le_card (sub.trans (Finset.filter_subset _ _))).trans cS
    have e : F^[1] (F^[1] T) ≤ F^[3] T := (aux_lem_29368 F 1 1 T).trans_le (o.mono T (by omega))
    rw [Finset.sum_const, Finset.prod_const, smul_eq_mul] at z
    exact z.aux_decl_54 ((aux_sym_624 o (AuxNs4961.aux_sym_255 aux_sym_8407 n (AuxNs4961.aux_sym_151 u))).trans e) ((aux_sym_624 o (AuxNs4961.aux_sym_9569 aux_sym_8407 (AuxNs4961.up le_rfl) n)).trans e)

theorem aux_sym_302 (cmp : auxDef_10406) (ref : auxDef_9991) (ord : auxDef_6686) (aux_sym_3763 : auxDef_3720) (aux_sym_676 : auxDef_1136) (fb : auxDef_11671) : auxDef_10267 := fun s ζ F R R₁ r o b l u aux_sym_3836 => by
  obtain ⟨𝒮, h1, h2, h3⟩ := aux_sym_425 o b l
  have aux_sym_5404 := o.aux_sym_7269 b 3
  have aux_sym_8407 : aux_sym_6058 R₁ := le_trans (o.aux_sym_7269 b 5) u
  have aux_sym_3081 : (F^[3] R).factorial ≤ R₁ := ((aux_sym_624 o (AuxNs4961.aux_sym_3081 aux_sym_5404 (j := 0) le_rfl)).trans_eq (aux_lem_29368 F 1 3 R)).trans ((o.mono R (by omega)).trans u)
  refine aux_sym_3836.aux_decl_5 (R₁ := F^[83] R₁) Fin.tail (Set.mapsTo_univ _ _) (fun a φ c q => ?_) (o.mono R₁ (by omega))
    (((aux_sym_273 o (o.aux_sym_7269 aux_sym_8407 83) (o.le 83 R₁) le_rfl).trans_eq (aux_lem_29368 F 1 83 R₁)).trans (o.mono R₁ (by omega)))
  refine (aux_sym_216 cmp ref ord aux_sym_676 fb o aux_sym_8407 c aux_sym_3081 h2 h3 fun Q z x m x' m' => aux_sym_3763 _ ζ F _ o aux_sym_5404 r (l.trans (o.le 3 R)) Q z _ _ fun P aux_sym_9791 => ?_).mono
    le_rfl (fun p m => m.2) fun a' ψ _ g Q z => ?_
  · rw [aux_lem_29368] at aux_sym_9791
    exact (q P aux_sym_9791).elim (fun h => iff_of_true (h x m) (h x' m')) fun h => iff_of_false (h x m) (h x' m')
  · have e : ∀ p : V (r + 1), (aux_sym_347 (rename (finSuccEquiv r) Q) (Fin.tail p)).eval (p 0) = eval p Q := fun p => by
      rw [eval_eq_of_complex_lem_16, eval_rename]
      congr 2
      funext i
      induction i using Fin.cases <;> simp [Fin.tail]
    simpa only [e] using g _ (h1 Q z)

theorem aux_decl_164 (st : auxDef_10267) : auxDef_8050 := fun s ζ F R r o b l => by
  induction r generalizing R with
  | zero =>
    refine (AuxNs2555.aux_sym_62 (φ := id) (Q := auxDef_5809 ζ R) ⟨⟨l, l, 0, l, id, ⟨analyticOnNhd_id, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩,
      fun _ _ => Function.injective_of_subsingleton _⟩ (fun Q _ => ?_) (le_trans (by norm_num) b)).mono le_rfl fun p _ => ⟨p, fun i => i.elim0, rfl⟩
    exact (em (eval 0 Q = 0)).imp (fun h x _ => Subsingleton.elim 0 x ▸ h) fun h x _ => Subsingleton.elim 0 x ▸ h
  | succ r ih =>
    have l' : r ≤ R := by omega
    have := st s ζ F R _ r o b l' (o.le _ _) (ih _ (o.aux_sym_7269 b 5) (l'.trans (o.le 5 R)))
    rwa [aux_lem_29368, aux_lem_29368, show 110 + 115 * r + 5 = 115 * (r + 1) by omega] at this
end aux_sym_4729.AuxNs475.AuxNs3922
