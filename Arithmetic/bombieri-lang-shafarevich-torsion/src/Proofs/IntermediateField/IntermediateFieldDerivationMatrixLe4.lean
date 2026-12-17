import Proofs.General.AuxDefs2

open Matrix Set aux_sym_9017 AuxNs5267.aux_sym_2504.J
namespace aux_sym_7646.K
namespace IntermediateFieldDerivationNs23
section
variable {L ι : Type} [Field L] {v : AbsoluteValue L ℝ}
theorem aux_sym_4604 (aux_sym_2268 : IsNonarchimedean v) {s : Finset ι} {f : ι → L} {B : ℝ} (aux_sym_9577 : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (fun x => v x ≤ B) (fun a b p q => (aux_sym_2268 a b).trans (max_le p q)) (by simpa using aux_sym_9577) h
theorem aux_eq_lem_1422 (u : ℤˣ) : v ((u : ℤ) : L) = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
variable [Fintype ι] [DecidableEq ι]
theorem aux_sym_9009 (aux_sym_2268 : IsNonarchimedean v) {A : Matrix ι ι L} {t : ι → ℝ} (h : ∀ i j, v (A i j) ≤ t j) : v A.det ≤ ∏ j, t j := by
  rw [det_apply']
  refine aux_sym_4604 aux_sym_2268 (Finset.prod_nonneg fun j _ => (v.nonneg _).trans (h j j)) fun σ _ => ?_
  rw [map_mul, aux_eq_lem_1422, one_mul, map_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => h _ j
theorem aux_sym_4301 (A : Matrix ι ι L) : aux_sym_2804 v A = v A.det := by
  have : Nonempty (ι → ι) := ⟨id⟩
  refine le_antisymm (ciSup_le fun I => ?_) (le_ciSup (f := fun I : ι → ι => v (A.submatrix I id).det) (Finite.bddAbove_range _) id)
  by_cases h : Function.Injective I
  · exact ((congrArg v (det_permute (Equiv.ofBijective I (Finite.injective_iff_bijective.1 h)) A)).trans (by rw [map_mul, aux_eq_lem_1422, one_mul])).le
  obtain ⟨a, b, e, n⟩ := Function.not_injective_iff.1 h
  rw [det_zero_of_row_eq n (funext fun j => by simp [e]), map_zero]
  exact v.nonneg _
end
theorem aux_decl_49 (aux_sym_7649 : auxDef_12162) {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] {r : ℕ} (aux_sym_6612 : 0 < r) {Ω : IntermediateField k E} {y : Fin r → E}
    {D : Fin r → Derivation Ω E E} (f : AuxStruct153 y D) (η : Derivation k E E) (h : ∀ a ∈ Ω, η a = 0) (a : E) : η a = ∑ j, η (y j) * D j a := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let δ : Derivation Ω E E := .mk' ⟨η.toLinearMap.toAddHom, fun c x => by
    change η (c.1 * x) = c.1 * η x
    rw [η.leibniz, h c c.2, smul_zero, add_zero, smul_eq_mul]⟩ η.leibniz
  have e (x) : (δ - ∑ j, η (y j) • D j) x = η x - ∑ j, η (y j) * D j x := by
    rw [Derivation.sub_apply, ← Derivation.coeFnAddMonoidHom_apply (∑ j, η (y j) • D j), map_sum, Finset.sum_apply]
    rfl
  have := (aux_sym_7649 Ω E f.fg (Fin r) y f.tb).1.unique (⟨f.fg, f.tb, fun i j => by rw [Derivation.add_apply, e]; simp [f.dual]⟩ : AuxStruct153 y fun i => D i + (δ - ∑ j, η (y j) • D j)) f
  rw [← sub_eq_zero, ← e, add_eq_left.1 (congrFun this ⟨0, aux_sym_6612⟩), Derivation.zero_apply]
end IntermediateFieldDerivationNs23
open IntermediateFieldDerivationNs23
theorem aux_lem_7932 : AuxStruct310 → intermediateFieldDerivationDef_14 := by
  rintro o k E _ _ _ _ n z D₀ μ X f₀ - r η c ε Ω y D aux_sym_6612 aux_sym_4565 h_step_54887 f ⟨m, m0, l, b, γ, hγ, W⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have ch (i a) := aux_decl_49 o.aux_sym_7649 aux_sym_6612 f (η i) (fun a h => h_step_54887 a h i) a
  have h_step_1397 : aux_sym_7980 η y ≠ 0 := fun h => by
    obtain ⟨w, aux_sym_6643, e⟩ := exists_vecMul_eq_zero_iff.2 h
    refine aux_sym_6643 (funext (Fintype.linearIndependent_iff.1 aux_sym_4565.ind w (Derivation.ext fun a => ?_)))
    rw [← Derivation.coeFnAddMonoidHom_apply (∑ j, w j • η j), map_sum, Finset.sum_apply]
    change ∑ i, w i * η i a = 0
    simp only [ch _ a, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, show ∑ i, w i * η i (y j) = 0 from congrFun e j, zero_mul]
  let e := algebraMap E (AlgebraicClosure E)
  have key (p) (u : Fin r → E) (t : Fin r → ℝ) (t0 : ∀ j, 0 ≤ t j) (h : ∀ i j, X.A.v p (X.ξ p i (e (u j))) ≤ t j) :
      X.A.v p (c p).det * X.A.v p (e (aux_sym_7980 η y)) * X.A.v p (e (aux_sym_7980 D u)) ≤ ∏ j, t j := by
    choose κ hκ h_step_54949 using aux_sym_4565.lattice p
    have q : (of fun i j => η i (u j)) = (of fun i j => η i (y j)) * of fun i j => D i (u j) := Matrix.ext fun i j => ch i (u j)
    rw [mul_assoc, ← map_mul, ← map_mul, ← map_mul, aux_sym_7980, aux_sym_7980, ← det_mul, ← q, RingHom.map_det, ← det_mul]
    refine aux_sym_9009 (X.A.aux_sym_2268 p) fun i j => le_of_eq_of_le (congrArg _ (h_step_54949 i (u j)).symm) (aux_sym_4604 (X.A.aux_sym_2268 p) (t0 j) fun s _ => ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left ((X.A.v p).nonneg _) (hκ i s).2).trans (h s j)
  have mem (p a) : X.A.v p (e a) ≤ 1 ↔ a ∈ X.O p := by
    have := (X.germ p).val a 1
    rwa [map_one, map_one, map_one, ValuationSubring.valuation_le_one_iff] at this
  have aux_sym_4428 (p i a) (h : a ∈ X.O p) : X.A.v p (X.ξ p i (e a)) ≤ 1 := ((X.germ p).keep i _ ((X.germ p).sub a)).2 ((mem p a).2 h)
  have pos (p) : 0 < X.A.v p (c p).det * X.A.v p (e (aux_sym_7980 η y)) := mul_pos ((X.A.v p).pos (aux_sym_4565.fld_1284.1 p)) ((X.A.v p).pos ((map_ne_zero e).2 h_step_1397))
  have aux_sym_2926 (p M g w) (u : Fin r → E) (t : ℝ) (h : (X.O p).valuation g ≤ (X.O p).valuation w * (X.O p).valuation (aux_sym_7980 D u) ^ M)
      (q : X.A.v p (c p).det * X.A.v p (e (aux_sym_7980 η y)) * X.A.v p (e (aux_sym_7980 D u)) ≤ t) : X.A.v p (e g) * (X.A.v p (c p).det * X.A.v p (e (aux_sym_7980 η y))) ^ M ≤ X.A.v p (e w) * t ^ M := by
    rw [← map_pow, ← map_mul, ← (X.germ p).val, map_mul, map_mul, map_pow, map_pow] at h
    refine (mul_le_mul_of_nonneg_right h (pow_pos (pos p) M).le).trans ?_
    rw [mul_assoc, ← mul_pow, mul_comm (X.A.v p (e (aux_sym_7980 D u)))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (pos p).le ((X.A.v p).nonneg _)) q M) ((X.A.v p).nonneg _)
  have aux_sym_5336 (p) (u : Fin r → E) (h : ∀ j, u j ∈ X.O p) := (key p u (fun _ => 1) (fun _ => zero_le_one) fun i j => aux_sym_4428 p i _ (h j)).trans_eq Finset.prod_const_one
  have loc (M G) (g : aux_sym_1905 D μ M (fun _ => 1) G) (g' : ∀ O (n : ℕ) (u : Fin n → E) i, aux_sym_2744 k O u i → ¬ aux_sym_10583.Over Ω O → aux_sym_6738 D O M G (O.valuation (γ O))) (p) :
      X.A.v p (e G) * (X.A.v p (c p).det * X.A.v p (e (aux_sym_7980 η y))) ^ M ≤ max 1 (X.A.v p (e (γ (X.O p)))) := by
    obtain ⟨u, i, D', s, aux_sym_3308, un, f', hξ, s1, s2⟩ := (X.germ p).frame
    by_cases aux_sym_7136 : aux_sym_10583.Over Ω (X.O p)
    swap
    · obtain ⟨u', h, q⟩ := g' _ _ u i aux_sym_3308 aux_sym_7136
      simpa using le_max_of_le_right (b := 1) (aux_sym_2926 p M G _ u' 1 q (aux_sym_5336 p u' h))
    have aux_sym_8177 : aux_sym_10287 Ω (X.O p) := ⟨(o.aux_sym_1466 k E f₀.fg _ _ u i aux_sym_3308).1.1, aux_sym_7136⟩
    have h_step_47251 : 0 < X.A.v p (e (u i)) := (X.A.v p).pos ((map_ne_zero e).2 un.1)
    have h_step_31248 : X.A.v p (e (u i)) < 1 := not_le.1 fun h => un.2.1.not_ge (by simpa using ((X.germ p).val 1 (u i)).1 (by simpa using h))
    obtain h | ⟨u', i', aux_sym_1620, aux_sym_3782⟩ := o.aux_sym_9242 Ω E f.fg _ y D f _ aux_sym_8177
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pos p) h_step_31248
      obtain ⟨u', h, q⟩ := h (u i ^ N)⁻¹
      have := aux_sym_2926 p 1 (u i ^ N)⁻¹ 1 u' 1 (by rwa [map_one]) (aux_sym_5336 p u' h)
      simp only [map_inv₀, map_pow, pow_one, map_one, mul_one, inv_mul_le_one₀ (pow_pos h_step_47251 N)] at this
      exact (hN.not_ge this).elim
    have πs : X.A.v p (e (u i)) ≤ X.A.v p s := (pow_le_pow_iff_left₀ h_step_47251.le ((X.A.v p).nonneg s) (Nat.pos_iff_ne_zero.1 (le_max_right (μ (X.O p)) 1))).1
      ((pow_le_pow_of_le_one h_step_47251.le h_step_31248.le (Nat.sub_le _ _)).trans s2.ge)
    have := aux_sym_2926 p M (G * u i ^ (M - M ⌈/⌉ μ (X.O p))) 1 u' (X.A.v p s) (by rw [map_one]; exact ((o.aux_sym_9394 Ω E f.fg _ y D f _ aux_sym_8177).2.1 u' i' _ _ _ aux_sym_1620 aux_sym_3782).1 (g _ aux_sym_8177 _ un))
      ((key p u' (fun j => if j = i' then X.A.v p s else 1) (fun j => by split_ifs; exacts [(X.A.v p).nonneg s, zero_le_one]) fun a j => ?_).trans_eq (by simp))
    · rw [map_one, map_one, one_mul, map_mul, map_mul, map_pow, map_pow, mul_right_comm] at this
      exact le_max_of_le_left ((mul_le_iff_le_one_left (pow_pos h_step_47251 _)).1 (this.trans (s1 M)))
    split_ifs with h
    swap
    · exact aux_sym_4428 p a _ ((o.aux_sym_1466 Ω E f.fg _ _ u' i' aux_sym_1620).2.1 j)
    have w : u' i' / u i ∈ X.O p := by
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (un.2.2 _ aux_sym_3782.2.1) zero_le
    rw [h, ← div_mul_cancel₀ (u' i') un.1, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine ((X.A.aux_sym_2268 p) _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · refine (mul_le_of_le_one_left ((X.A.v p).nonneg _) ((mem p _).2 w)).trans ?_
      rw [hξ, f'.dual]
      split_ifs <;> simp
    exact (mul_le_of_le_one_right h_step_47251.le (aux_sym_4428 p a _ w)).trans πs
  have sl := aux_sym_4565.slope r 1 (by rw [transpose_one]; exact linearIndependent_rows_of_det_ne_zero (by simp)) (by simp)
  simp only [aux_sym_377, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, aux_sym_4301] at sl
  have h_step_17803 : 0 < ε * r := mul_pos aux_sym_4565.pos (Nat.cast_pos.2 aux_sym_6612)
  obtain ⟨s, hs⟩ := exists_nat_gt ((∑ᶠ p, Real.log (max 1 (X.A.v p (e (γ (X.O p)))))) / (ε * r))
  obtain ⟨G, aux_sym_4746, g, g'⟩ := W s
  have x0 := mul_ne_zero aux_sym_4746 (pow_ne_zero (m * (s + 1)) h_step_1397)
  have pr := X.A.prod _ x0
  have fn := (((X.A.fin (G * aux_sym_7980 η y ^ (m * (s + 1)))).union (X.A.fin (G * aux_sym_7980 η y ^ (m * (s + 1)))⁻¹)).union aux_sym_4565.fld_1284.2).union (finite_iUnion fun i => X.A.fin (b i))
  simp only [X.emb] at pr fn
  rw [finsum_eq_sum_of_support_subset _ (s := fn.toFinset) fun p h => ?_] at pr sl hs
  · have := Finset.sum_le_sum fun p (_ : p ∈ fn.toFinset) => show Real.log (X.A.v p (e (G * aux_sym_7980 η y ^ (m * (s + 1))))) + (m * (s + 1) : ℕ) * Real.log (X.A.v p (c p).det) ≤ _ from
      le_of_eq_of_le (by
        rw [← Real.log_pow, ← Real.log_mul ((X.A.v p).ne_zero ((map_ne_zero e).2 x0)) (pow_ne_zero _ ((X.A.v p).ne_zero (aux_sym_4565.fld_1284.1 p))), map_mul, map_mul, map_pow, map_pow, mul_pow]
        ring_nf) (Real.log_le_log (mul_pos ((X.A.v p).pos ((map_ne_zero e).2 aux_sym_4746)) (pow_pos (pos p) _)) (loc _ G g g' p))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, pr] at this
    rw [div_lt_iff₀ h_step_17803] at hs
    have : (s : ℝ) ≤ (m * (s + 1) : ℕ) := Nat.cast_le.2 ((Nat.le_succ s).trans (Nat.le_mul_of_pos_left _ m0))
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  all_goals refine fn.coe_toFinset.ge (by_contra fun q => h ?_)
  all_goals simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt, not_not, map_inv₀] at q
  all_goals beta_reduce
  all_goals first
    | rw [(hγ _).2 fun i => (mem p _).1 (q.2 i), map_one, map_one, max_self, Real.log_one]
    | rw [q.1.2.2, Real.log_one]
    | rw [le_antisymm q.1.1.1 ((inv_le_one₀ ((X.A.v p).pos ((map_ne_zero _).2 x0))).1 q.1.1.2), Real.log_one]
end aux_sym_7646.K
