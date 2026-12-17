import Proofs.Valuation.ValuationDerivationMatrixMem
import Proofs.Valuation.ValuationDerivationMvpolyNeZero3
set_option autoImplicit false

namespace AuxNs2186.aux_sym_3068.W
open aux_sym_9017 aux_sym_10583 AuxNs5267.aux_sym_2504.J Set MvPolynomial
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {O : ValuationSubring K}

omit [Fintype σ] in
theorem of_mvpoly_lem_192 {p : MvPolynomial σ k → Prop} (S : Set σ) (c : ∀ c ≠ 0, p (C c)) (d : ∀ P, ∀ j ∈ S, p (pderiv j P) → p P)
    (P : MvPolynomial σ k) (n : P ≠ 0) (s : ∀ j ∈ P.vars, j ∈ S) : p P := by
  induction e : P.totalDegree using Nat.strong_induction_on generalizing P with | _ r ih => ?_
  by_cases h : ∃ m ∈ P.support, m ≠ 0
  swap
  · have q : P = C (P.coeff 0) := MvPolynomial.ext _ _ fun m => by
      rw [coeff_C]
      split_ifs with z
      · rw [z]
      · exact by_contra fun t => h ⟨m, mem_support_iff.2 t, Ne.symm z⟩
    rw [q] at n ⊢
    exact c _ fun z => n (by rw [z, map_zero])
  obtain ⟨m, hm, z⟩ := h
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 z
  have sp : ∀ m ∈ (pderiv j P).support, m + Finsupp.single j 1 ∈ P.support := fun m q =>
    mem_support_iff.2 (left_ne_zero_of_mul ((coeff_pderiv P m).symm.trans_ne (mem_support_iff.1 q)))
  have n' : pderiv j P ≠ 0 := ne_zero_iff.2 ⟨m - Finsupp.single j 1, by
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hj)]
    exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _)⟩
  refine d P j (s j ((mem_vars_iff_mem_support j).2 ⟨m, hm, hj⟩)) (ih _ ?_ _ n' (fun l q => ?_) rfl)
  · obtain ⟨a, ha, q⟩ := (pderiv j P).support.exists_mem_eq_sup (support_nonempty.2 n') fun s => s.sum fun _ e => e
    have := le_totalDegree (sp a ha)
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl, ← q, e] at this
    exact this
  · obtain ⟨a, ha, q⟩ := (mem_vars_iff_mem_support l).1 q
    refine s l ((mem_vars_iff_mem_support l).2 ⟨_, sp a ha, Finsupp.mem_support_iff.2 ?_⟩)
    have := Finsupp.mem_support_iff.1 q
    rw [Finsupp.add_apply]
    omega

omit [CharZero k] in
theorem mvpoly_aeval_eq_lem_41 (D : σ → Derivation k K K) (y : σ → K) (j : σ) (P : MvPolynomial σ k) :
    aux_sym_7980 D (Function.update y j (aeval y P)) = aeval y (pderiv j P) * aux_sym_7980 D y := by
  rw [aux_sym_7980, aux_sym_7980, ← smul_eq_mul, ← Matrix.det_updateCol_sum _ j fun l => aeval y (pderiv l P)]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  by_cases h : b = j
  · subst h
    simp [AuxNs1420.aux_decl_49]
  · simp [h]

omit [CharZero k] in
theorem aux_sym_2745 (o : Over k O) {c : k} (n : c ≠ 0) : O.valuation (algebraMap k K c) = 1 :=
  ((O.valuation_le_one_iff _).2 (o c)).antisymm (by
    have := (O.valuation_le_one_iff _).2 (o c⁻¹)
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 n)))] at this)

theorem aux_sym_9727 (o : Over k O) {e : ℕ} (n : e ≠ 0) : O.valuation (e : K) = 1 := by
  rw [← map_natCast (algebraMap k K)]
  exact aux_sym_2745 o (Nat.cast_ne_zero.2 n)

theorem aux_sym_3512 (aux_sym_7649 : auxDef_12162) (aux_sym_1466 : ringHomAlgHomProdDef) (aux_sym_1508 : auxDef_13631) {z : σ → K} {D : σ → Derivation k K K} (f : AuxStruct153 z D) {v h : σ → K} {i : σ} {N : ℕ}
    (d : aux_sym_2744 k O v i) (u : AuxNs2909 O (v i)) (hh : ∀ j, h j ∈ O ∧ O.valuation (v i) ^ N ≤ O.valuation (h j)) :
    O.valuation (aux_sym_7980 D h) ≤ O.valuation (aux_sym_7980 D v * ∏ j, h j) ∨
      ∃ (i₀ : σ) (y : σ → K), aux_sym_2744 k O y i₀ ∧ y i₀ = h i₀ ∧ ∀ j ≠ i₀, ∃ p ≤ N, ∃ q ≤ N, y j = h j ^ p / h i₀ ^ q := by
  obtain ⟨-, E, aux_sym_9634, e, aux_sym_4428⟩ := AuxNs993.aux_sym_6199 aux_sym_7649 aux_sym_1508 f d u
  obtain ⟨⟨-, o⟩, -, -, -, aux_sym_6360, -⟩ := aux_sym_1466 k K f.fg σ O v i d
  choose a ε e1 e2 using fun j => AuxNs993.aux_lem_23456 u N (h j) (hh j).2 ((O.valuation_le_one_iff _).2 (hh j).1)
  have p0 : 0 < O.valuation (v i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 u.1)
  have aux_sym_8066 : ∀ j, O.valuation (h j) = O.valuation (v i) ^ a j := fun j => by rw [e2 j, map_mul, map_pow, e1, mul_one]
  have aux_sym_5446 : ∀ j, a j ≤ N := fun j => (pow_le_pow_iff_right_of_lt_one₀ p0 u.2.1).1 ((hh j).2.trans_eq (aux_sym_8066 j))
  have h0 : ∀ j, h j ≠ 0 := fun j => (Valuation.ne_zero_iff O.valuation).1 ((aux_sym_8066 j).trans_ne (pow_pos p0 _).ne')
  rw [e h, map_mul, map_mul]
  refine or_iff_not_imp_left.2 fun n => ?_
  replace n : ¬ O.valuation (aux_sym_7980 E h) ≤ O.valuation (∏ j, h j) := fun q => n (mul_le_mul_right q _)
  obtain ⟨i₀, a0⟩ : ∃ j, a j ≠ 0 := by_contra fun q => n (by
    have := (O.valuation_le_one_iff _).2 (AuxNs993.aux_sym_139 (D := E) h 1 fun b c => by simpa using aux_sym_4428 b _ (hh c).1)
    rw [map_prod, Finset.prod_eq_one fun j _ => by rw [aux_sym_8066, not_not.1 fun t => q ⟨j, t⟩, pow_zero]]
    simpa using this)
  obtain ⟨y, aux_sym_3129, aux_sym_2778⟩ : ∃ y : σ → K, y i₀ = h i₀ ∧ ∀ j ≠ i₀, y j = h j ^ a i₀ / h i₀ ^ a j :=
    ⟨Function.update (fun j => h j ^ a i₀ / h i₀ ^ a j) i₀ (h i₀), by simp, fun j q => by simp [q]⟩
  have aux_sym_3417 : ∀ j ≠ i₀, O.valuation (y j) = 1 := fun j q => by
    rw [aux_sym_2778 j q, map_div₀, map_pow, map_pow, aux_sym_8066, aux_sym_8066, ← pow_mul, ← pow_mul, mul_comm, div_self (pow_pos p0 _).ne']
  have aux_sym_10865 : ∀ j, y j ∈ O := fun j => by
    by_cases q : j = i₀
    · rw [q, aux_sym_3129]
      exact (hh _).1
    · exact (O.valuation_le_one_iff _).1 (aux_sym_3417 j q).le
  have aux_sym_7269 : ¬ O.valuation (aux_sym_7980 E y) ≤ O.valuation (h i₀) := fun q => n (by
    obtain ⟨s, s0, s1⟩ : ∃ s : σ → K, s i₀ = 1 ∧ ∀ j ≠ i₀, s j = y j * a i₀ / h j :=
      ⟨Function.update (fun j => y j * a i₀ / h j) i₀ 1, by simp, fun j q => by simp [q]⟩
    have t : aux_sym_7980 E y = (∏ j, s j) * aux_sym_7980 E h := by
      rw [aux_sym_7980, aux_sym_7980, ← Matrix.det_transpose, ← Matrix.det_transpose (Matrix.of fun a b => E a (h b)), ← Matrix.det_mul_column]
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun j => if j = i₀ then 0 else -(y j * a j / h i₀)) i₀ (ite_eq_left rfl) fun j b => ?_
      by_cases q : j = i₀
      · simp [q, aux_sym_3129, s0]
      · have l : ∀ (c : K) (m : ℕ), c ≠ 0 → E b (c ^ m) = c ^ m * (m * E b c / c) := fun c m c0 => by
          rcases m with _ | m
          · simp
          · rw [Derivation.leibniz_pow]
            simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
            field_simp
        have := h0 j
        have := h0 i₀
        simp only [Matrix.transpose_apply, Matrix.of_apply, ite_eq_right q, s0, s1 j q, aux_sym_2778 j q, Derivation.leibniz_div, l _ _ (h0 _), smul_eq_mul]
        field_simp
        ring
    have t' : O.valuation (∏ j, s j) * O.valuation (∏ j, h j) = O.valuation (h i₀) := by
      rw [← map_mul, ← Finset.prod_mul_distrib, map_prod, Finset.prod_eq_single i₀ (fun j _ q => by
        rw [s1 j q, div_mul_cancel₀ _ (h0 j), map_mul, aux_sym_3417 j q, aux_sym_9727 o a0, one_mul]) (by simp), s0, one_mul]
    rw [t, map_mul, ← t'] at q
    exact le_of_mul_le_mul_left q (zero_lt_iff.2 (left_ne_zero_of_mul (t'.trans_ne ((Valuation.ne_zero_iff _).2 (h0 i₀))))))
  refine ⟨i₀, y, ⟨AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite (algebraicIndependent_iff.2 fun P q => by_contra fun t => ?_)
    d.1.cardinalMk_eq_trdeg.ge, ?_, fun P t q => ?_⟩, aux_sym_3129, fun j q => ⟨_, aux_sym_5446 _, _, aux_sym_5446 _, aux_sym_2778 j q⟩⟩
  · refine of_mvpoly_lem_192 (p := fun P => aeval y P ≠ 0) univ (fun c n => by simpa using n) (fun P j _ r t => aux_sym_7269 ?_) P t (fun _ _ => trivial) q
    have := mvpoly_aeval_eq_lem_41 E y j P
    rw [t, aux_sym_7980, Matrix.det_eq_zero_of_column_eq_zero j (by simp)] at this
    rw [(mul_eq_zero.1 this.symm).resolve_left r, map_zero]
    exact zero_le
  · rw [aux_sym_3129, aux_sym_8066]
    exact pow_lt_one₀ p0.le u.2.1 a0
  · refine of_mvpoly_lem_192 (p := fun P => O.valuation (aeval y P) = 1) {j | j ≠ i₀} (fun c n => by simpa using aux_sym_2745 o n)
      (fun P j m r => by_contra fun t => aux_sym_7269 ?_) P t fun j m e => q (e ▸ m)
    have l : O.valuation (aeval y P) ≤ O.valuation (v i) := u.2.2 _ (lt_of_le_of_ne ((O.valuation_le_one_iff _).2
      (eval₂_mem (fun _ _ => o _) aux_sym_10865)) t)
    have := (aux_sym_6360 E aux_sym_9634 (Function.update y j (aeval y P))).1
    rw [mvpoly_aeval_eq_lem_41, map_mul, map_mul, r, one_mul, Finset.prod_eq_mul i₀ j (Ne.symm m) (fun c _ q => by
      rw [Function.update_of_ne q.2, aux_sym_3417 c q.1]) (by simp) (by simp), Function.update_of_ne (Ne.symm m), Function.update_self, aux_sym_3129] at this
    exact le_of_mul_le_mul_right (this.trans (mul_le_mul_right l _)) p0

theorem aux_lem_29297 (aux_sym_7649 : auxDef_12162) (aux_sym_1466 : ringHomAlgHomProdDef) (aux_sym_1508 : auxDef_13631) (fg : AuxNs15 k K) {u : σ → K} {i : σ} (d : aux_sym_2744 k O u i) (δ : Derivation k K K)
    (aux_sym_6786 : ∀ j ≠ i, δ (u j) ∈ O) : (∀ R : Subalgebra k K, IntermediateField.adjoin k (R : Set K) = ⊤ → (∀ a ∈ R, a ∈ O ∧ δ a ∈ R) →
      ∀ a ∈ O, δ a ∈ O) ∧ ∀ β ≠ (0 : K), O.valuation β < 1 → δ β / β ∈ O → ∀ c, O.valuation (δ c) ≤ O.valuation c := by
  obtain ⟨⟨aux_sym_3308, o⟩, -, -, aux_sym_2698, -⟩ := aux_sym_1466 k K fg σ O u i d
  obtain ⟨π, un, fac⟩ := AuxNs1420.aux_sym_3790 O
  obtain ⟨E, aux_sym_9634, -⟩ := (aux_sym_7649 k K fg σ _ (aux_sym_2698 π un).1).1
  have aux_sym_4428 : ∀ δ : Derivation k K K, δ π ∈ O → (∀ j ≠ i, δ (u j) ∈ O) → ∀ a ∈ O, δ a ∈ O := fun δ h h' a m => by
    refine aux_sym_1508 k K fg σ O _ i (δ.restrictScalars ℤ) (aux_sym_2698 π un) (by rw [Function.update_self]; exact un) ?_ a trivial m
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) -
    · exact (δ.map_algebraMap c).symm ▸ O.zero_mem
    · change δ _ ∈ O
      by_cases n : j = i
      · rwa [n, Function.update_self]
      · rw [Function.update_of_ne n]
        exact h' j n
  have aux_sym_10280 : E i π = 1 := by simpa using aux_sym_9634.dual i i
  have aux_sym_5432 : ∀ j ≠ i, E i (u j) = 0 := fun j n => by simpa [n, n.symm] using aux_sym_9634.dual i j
  have sp : ∀ a ∈ O, ∃ b ∈ O, δ a - δ π * b ∈ O := fun y m => ⟨E i y, aux_sym_4428 _ (aux_sym_10280 ▸ one_mem O) (fun j n => aux_sym_5432 j n ▸ zero_mem O) y m,
    aux_sym_4428 (δ - δ π • E i) (by simp [aux_sym_10280, O.zero_mem]) (fun j n => by simpa [aux_sym_5432 j n] using aux_sym_6786 j n) y m⟩
  have aux_sym_6360 : ∀ (w : K) (e : ℕ), w ≠ 0 → δ (w * π ^ e) / (w * π ^ e) = δ w / w + e * (δ π / π) := fun w e aux_sym_6643 => by
    have := un.1
    rcases e with _ | e
    · simp
    · rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
      field_simp
      ring
  have aux_sym_3945 : ∀ {w : K}, O.valuation w = 1 → w ≠ 0 ∧ w ∈ O ∧ w⁻¹ ∈ O := fun h => ⟨(Valuation.ne_zero_iff _).1 (h.trans_ne one_ne_zero),
    (O.valuation_le_one_iff _).1 h.le, (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩
  refine ⟨fun R top hR => aux_sym_4428 δ (AuxNs1420.aux_sym_216 un.1 un.2.1 fac (fun a m => (hR a m).1) ?_ δ (fun a m => (hR a m).2) sp) aux_sym_6786,
    fun β aux_sym_3389 aux_sym_8407 hb c => ?_⟩
  · simpa only [Algebra.adjoin_eq] using IntermediateField.mem_adjoin_iff_div.1 (top.ge (show π ∈ (⊤ : IntermediateField k K) from trivial))
  obtain ⟨e, w, aux_sym_3055, rfl⟩ := fac β ((O.valuation_le_one_iff _).1 aux_sym_8407.le) aux_sym_3389
  obtain ⟨aux_sym_6643, h_step_5050, wi⟩ := aux_sym_3945 aux_sym_3055
  have e0 : e ≠ 0 := by
    rintro rfl
    simp [aux_sym_3055] at aux_sym_8407
  obtain ⟨b, aux_sym_7225, q⟩ := sp w h_step_5050
  have t : O.valuation (e + π * (b * w⁻¹)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left, aux_sym_9727 o e0]
    rw [aux_sym_9727 o e0, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (mul_mem aux_sym_7225 wi))).trans_lt un.2.1
  have aux_sym_8634 : δ π / π ∈ O := by
    have := un.1
    have t0 := (aux_sym_3945 t).1
    rw [aux_sym_6360 w e aux_sym_6643] at hb
    convert mul_mem (sub_mem hb (mul_mem q wi)) (aux_sym_3945 t).2.2 using 1
    rw [eq_mul_inv_iff_mul_eq₀ t0]
    field_simp
    ring
  have h_step_25412 := aux_sym_4428 δ (by simpa [un.1] using mul_mem aux_sym_8634 ((O.valuation_le_one_iff _).1 un.2.1.le)) aux_sym_6786
  have l : ∀ c ∈ O, c ≠ 0 → δ c / c ∈ O := fun c m c0 => by
    obtain ⟨e, w, aux_sym_3055, rfl⟩ := fac c m c0
    rw [aux_sym_6360 w e (aux_sym_3945 aux_sym_3055).1, div_eq_mul_inv]
    exact add_mem (mul_mem (h_step_25412 w (aux_sym_3945 aux_sym_3055).2.1) (aux_sym_3945 aux_sym_3055).2.2) (mul_mem (natCast_mem O e) aux_sym_8634)
  by_cases c0 : c = 0
  · simp [c0]
  refine aux_sym_8780.1 ((O.valuation_le_one_iff _).2 ((O.mem_or_inv_mem c).elim (l c · c0) fun m => ?_))
  simpa using (AuxNs993.aux_sym_5128.aux_decl_130 (r := 1) ⟨inv_ne_zero c0, by simpa using l _ m (inv_ne_zero c0)⟩ : AuxNs993.aux_sym_5128 O δ 1 c⁻¹⁻¹).2

end AuxNs2186.aux_sym_3068.W
