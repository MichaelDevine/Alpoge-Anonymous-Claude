import Proofs.Galois.GaloisIntermediateFieldMvpoly3
import Proofs.Galois.GaloisIntermediateFieldDerivationMem2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H.X
open MvPolynomial W V K
open MvpolyPolyNs67 (aux_sym_924)
open aux_sym_9078.F (aux_sym_4014)

section
variable {a b : ℝ} {n m : ℕ}
def aux_sym_2118 (a : ℝ) (n : ℕ) : Prop := 0 ≤ a ∧ (n : ℝ) ≤ Real.exp a
theorem aux_sym_2118.aux_decl_157 (h : (n : ℝ) ≤ a) : aux_sym_2118 a n := ⟨n.cast_nonneg.trans h, by linarith [Real.add_one_le_exp a]⟩
theorem aux_sym_2118.le (h : aux_sym_2118 a n) (l : m ≤ n) : aux_sym_2118 a m := ⟨h.1, (Nat.cast_le.2 l).trans h.2⟩
theorem aux_sym_2118.mul (h : aux_sym_2118 a n) (h' : aux_sym_2118 b m) : aux_sym_2118 (a + b) (n * m) :=
  ⟨add_nonneg h.1 h'.1, by rw [Nat.cast_mul, Real.exp_add]; exact mul_le_mul h.2 h'.2 m.cast_nonneg (Real.exp_pos _).le⟩
theorem aux_sym_2118.pow (h : aux_sym_2118 a n) (u : (m : ℝ) ≤ b) : aux_sym_2118 (b * a) (n ^ m) := ⟨mul_nonneg (m.cast_nonneg.trans u) h.1, by
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ n.cast_nonneg h.2 m).trans ((Real.exp_nat_mul a m).ge.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right u h.1)))⟩
theorem aux_sym_2118.add (h : aux_sym_2118 a n) (h' : aux_sym_2118 b m) : aux_sym_2118 (a + b + 1) (n + m) := ⟨by linarith [h.1, h'.1], by
  have u := Real.exp_le_exp.2 (le_add_of_nonneg_right h'.1 : a ≤ a + b)
  have v := Real.exp_le_exp.2 (le_add_of_nonneg_left h.1 : b ≤ a + b)
  rw [Nat.cast_add, Real.exp_add]
  nlinarith [Real.add_one_le_exp 1, Real.exp_pos (a + b), h.2, h'.2]⟩
theorem aux_sym_2118.aux_sym_105 (h : aux_sym_2118 a n) : aux_sym_2118 (a + 2 + 1) (n + 2) := h.add (.aux_decl_157 (by simp))
theorem aux_sym_2118.aux_sym_111 (h : (n : ℝ) ≤ a) : aux_sym_2118 (a * a) n.factorial := ((aux_sym_2118.aux_decl_157 h).pow h).le n.factorial_le_pow
theorem aux_sym_2118.aux_decl_106 (h : aux_sym_2118 a n) : aux_sym_1830 a n := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := n), fun σ => by simpa using h.2⟩
end
section
variable {A A' κ : Type} {Y : Set A} {ω : A → κ → ℂ} {y : A} {B B' : ℝ} {k e e' Q Q' : ℕ} {a : A → ℂ} {t : Fin e → ℂ} {f : ℂ} {x : κ → ℂ}
theorem aux_lem_20602 {Y' : Set A'} {π : A' → A} {y : A'} (m : Set.MapsTo π Y' Y ∧ Set.SurjOn π Y' Y) (h : AuxNs2107 Y' (fun x => ω (π x)) y) :
    AuxNs2107 Y ω (π y) := ⟨m.1 h.1, fun R z _ u => let ⟨x, v, w⟩ := m.2 u; w ▸ h.2 R z x v⟩
theorem aux_subset_lem_34 (h : AuxNs2107 Y ω y) : Y ⊆ aux_sym_9078.F.aux_decl_367 Y ω aux_sym_4014 y := fun x u => ⟨u, by
  rintro _ ⟨k, P, -, c, rfl⟩ z
  obtain ⟨q, rfl⟩ := AuxNs6496.lift aux_sym_4014.toSubring P c
  exact (eval_map _ _ q).trans (h.2 q ((eval_map _ _ q).symm.trans z) x u)⟩
theorem aux_sym_3395 {c : ℂ} (h : IsIntegral ℤ c) : c ∈ aux_sym_4014 := mem_algebraicClosure_iff'.2 h.tower_top
theorem aux_lem_13630 (h : aux_sym_9152 Q x f) (l : Q ≤ Q') : aux_sym_9152 Q' x f :=
  let ⟨R, a, b, c, d⟩ := h; ⟨R, a, b.trans l, fun m => ⟨(c m).1.trans l, (c m).2⟩, d⟩
theorem aux_lem_21178 (i j : κ) (n : x j ≠ 0) (h : x j * f = x i) (l : 0 < Q) : aux_sym_9152 Q x f := by
  refine (aux_sym_7376.aux_iff_lem_145 _ _ _).2 ⟨.C (x j) * .X + .C (-x i), fun z => n ?_, le_trans (Polynomial.natDegree_linear_le (a := x j) (b := -x i)) l,
    fun m => aux_sym_7376.aux_sym_9569 (a := 1) (aux_sym_7376.aux_lem_523 _) l ?_, by simp [h]⟩
  · simpa using congrArg (Polynomial.coeff · 1) z
  rw [pow_one, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  refine Submodule.add_mem _ ?_ ?_ <;> split_ifs
  exacts [aux_sym_7376.aux_lem_14903 x j, Submodule.zero_mem _, Submodule.neg_mem _ (aux_sym_7376.aux_lem_14903 x i), Submodule.zero_mem _]
def aux_sym_2554 (t : Fin e → ℂ) : Subfield ℂ := (algebraicClosure (aux_decl_203 t) ℂ).toSubfield
theorem aux_iff_lem_441 : f ∈ aux_sym_2554 t ↔ IsIntegral (aux_decl_203 t) f := mem_algebraicClosure_iff'
theorem aux_le_lem_8579 : aux_decl_203 t ≤ aux_sym_2554 t := fun f h => aux_iff_lem_441.2 (isIntegral_algebraMap (x := (⟨f, h⟩ : aux_decl_203 t)))
theorem aux_mem_lem_1186 (j) : t j ∈ aux_decl_203 t := le_sup_right (a := aux_sym_4014) (Subfield.subset_closure ⟨j, rfl⟩)
theorem aux_mem_lem_2507 (h : f ∈ aux_sym_4014) : f ∈ aux_sym_2554 t := aux_le_lem_8579 (le_sup_left (a := aux_sym_4014) h)
theorem mem_of_subfield_complex_lem_3 {F : Subfield ℂ} (l : F ≤ aux_sym_2554 t) (h : IsIntegral F f) : f ∈ aux_sym_2554 t :=
  aux_iff_lem_441.2 (isIntegral_trans (A := algebraicClosure (aux_decl_203 t) ℂ) f (h.map_of_comp_eq (Subfield.inclusion l) (.id _) rfl))
theorem mem_of_mvpoly_poly_lem_7 {R : Polynomial (MvPolynomial κ ℂ)} (n : R.map (eval x) ≠ 0) (c : ∀ m μ, (R.coeff m).coeff μ ∈ aux_sym_4014) (h : ∀ j, x j ∈ aux_sym_2554 t)
    (z : R.eval₂ (eval x) f = 0) : f ∈ aux_sym_2554 t := by
  obtain ⟨P, p⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap (aux_sym_2554 t) ℂ) (R.map (eval x))).2 fun m =>
    ⟨⟨_, eval_mem (fun μ _ => aux_mem_lem_2507 (c m μ)) h⟩, (Polynomial.coeff_map (eval x) m).symm⟩)
  exact mem_of_subfield_complex_lem_3 le_rfl (IsAlgebraic.isIntegral ⟨P, fun o => n (by rw [← p, o, Polynomial.map_zero]), by
    rw [← Polynomial.eval_map_algebraMap, p, Polynomial.eval_map, z]⟩)
theorem eq_of_complex_lem_1094 {s : Fin (e + 1) → ℂ} (n : s 0 ≠ 0) (j) : (Fin.cons 1 (aux_sym_10778 s) : Fin (e + 1) → ℂ) j = s j / s 0 :=
  j.cases (div_self n).symm fun _ => rfl
theorem aux_lem_2735 {r : ℕ} {A : Fin (e + 1) → Fin r → ℂ} (h : ∀ j i, A j i ∈ aux_sym_4014) (z : Fin r → ℂ) {s : Fin (e + 1) → ℂ}
    (u : ∀ j, s j = ∑ i, A j i * z i) (n : s 0 ≠ 0) : (∀ i, z i / s 0 ∈ aux_sym_53 z) ∧ (∀ j, aux_sym_10778 s j ∈ aux_sym_53 z) ∧
      aux_sym_53 z = aux_decl_203 (aux_sym_10778 s) ⊔ .closure (.range (z · / s 0)) := by
  have v : ∀ j c, (∀ i, z i / c ∈ aux_sym_53 z) → s j / c ∈ aux_sym_53 z := fun j c k => by
    rw [u, Finset.sum_div]
    exact sum_mem fun i _ => (mul_div_assoc (A j i) _ c).symm ▸ mul_mem (le_sup_left (a := aux_sym_4014) (h j i)) (k i)
  have a : ∀ i, z i / s 0 ∈ aux_sym_53 z := fun i => inv_div (s 0) (z i) ▸ inv_mem (v 0 _ fun k =>
    le_sup_right (a := aux_sym_4014) (Subfield.subset_closure ⟨(k, i), rfl⟩))
  refine ⟨a, fun j => v _ _ a, le_antisymm (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans' (Subfield.closure_le.2 ?_)))
    (sup_le (sup_le le_sup_left (Subfield.closure_le.2 ?_)) (Subfield.closure_le.2 ?_))⟩ <;> rintro _ ⟨p, rfl⟩
  exacts [show z p.1 / z p.2 ∈ _ from div_div_div_cancel_right₀ n (z p.1) (z p.2) ▸
    div_mem (Subfield.subset_closure ⟨p.1, rfl⟩) (Subfield.subset_closure ⟨p.2, rfl⟩), v _ _ a, a p]
theorem aux_sym_211 (d : Fin e → Derivation ℚ ℂ ℂ) {s : Fin (e + 1) → ℂ} (n : s 0 ≠ 0) :
    (Matrix.of fun i j => d i (aux_sym_10778 s j)).det = aux_sym_197 s (fun j a => d a (s j)) / s 0 ^ (e + 1) := by
  have := aux_lem_24484 (s 0)⁻¹ (fun a => d a (s 0)⁻¹) s fun j a => d a (s j)
  simp only [← smul_eq_mul, ← Derivation.leibniz] at this
  rw [aux_lem_1437 _ _ fun a => by simp [n], ← Matrix.det_transpose] at this
  simpa [n, div_eq_inv_mul, aux_sym_10778, Matrix.transpose] using this
theorem aux_decl_343 (h : e' = e) (d : Fin e' → Derivation ℚ ℂ ℂ) {s : Fin (e + 1) → ℂ} {s' : Fin (e' + 1) → ℂ} (n : s 0 ≠ 0) (n' : s' 0 ≠ 0)
    {J W W' l l' : ℂ} {w w' : ℕ} (u : aux_sym_197 (fun j => s (j.cast (congrArg (· + 1) h))) (fun j a => d a (s (j.cast (congrArg (· + 1) h)))) = J * W)
    (u' : aux_sym_197 s' (fun j a => d a (s' j)) = W') (v : l * W ^ w ≠ 0) (v' : W' ≠ 0) : ∃ δ, Dual (aux_sym_10778 s') δ ∧
      l' ^ w / l ^ w' * (J ^ w * s 0) ^ w' / s' 0 ^ w = ((Matrix.of fun i j => δ i (aux_sym_10778 s (Fin.cast h j))).det ^ w /
        (l * W ^ w / s 0 ^ (w * (e + 1) + 1))) ^ w' * (l' * W' ^ w' / s' 0 ^ (w' * (e' + 1) + 1)) ^ w := by
  subst h
  have p := (aux_sym_211 d n).trans (congrArg (· / _) u)
  have p' := (aux_sym_211 d n').trans (congrArg (· / _) u')
  generalize hT : (Matrix.of fun i j => d i (aux_sym_10778 s' j)) = T at p'
  have q : ∀ x : Fin e' → ℂ, (Matrix.of fun a j => (∑ i, T⁻¹ a i • d i) (x j)) = T⁻¹ * Matrix.of fun i j => d i (x j) := fun x =>
    Matrix.ext fun a j => (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => T⁻¹ a i • d i) _) _).trans (by simp [Matrix.mul_apply])
  refine ⟨fun a => ∑ i, T⁻¹ a i • d i, fun a j => (congrFun₂ (q _) a j).trans ?_, ?_⟩
  · rw [hT, Matrix.nonsing_inv_mul _ (p'.trans_ne (div_ne_zero v' (pow_ne_zero _ n'))).isUnit, Matrix.one_apply]
  · have := left_ne_zero_of_mul v
    have := right_ne_zero_of_mul v
    simp only [Fin.cast_eq_self]
    rw [q, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', p, p', pow_succ (s 0) (_ * _), pow_succ (s' 0) (_ * _), pow_mul', pow_mul' (s' 0)]
    have := pow_ne_zero (e' + 1) n
    have := pow_ne_zero (e' + 1) n'
    generalize s 0 ^ (e' + 1) = a at *
    generalize s' 0 ^ (e' + 1) = a' at *
    simp only [mul_pow, div_pow, inv_pow]
    rw [pow_right_comm W' w', pow_right_comm a' w']
    generalize W ^ w = b at *
    field_simp
variable [Fintype κ]
theorem aux_lem_11839 (h : AuxNs188 Y B k a ω) (l : B ≤ B') : AuxNs188 Y B' k a ω :=
  let ⟨P, p, q, r, s⟩ := h; ⟨P, p, q, r, fun σ x t z => (s σ x t z).trans (by gcongr)⟩
theorem of_complex_lem_536 (h : AuxNs188 Y B k a ω) (m : y ∈ Y) (ρ : ℂ) (u : f = ρ ^ k * a y) (v : ∀ j, x j = ρ * ω y j) :
    AuxNs188 (Set.univ : Set Unit) B k (fun _ => f) fun _ => x := by
  obtain ⟨P, p, q, r, s⟩ := h
  rw [u, funext v]
  exact (MvpolyPolyNs67.aux_lem_9000 _ _ _ _ B 0 k 1 (fun _ => a y) (fun _ => ω y) (fun _ => x) one_pos ⟨P, p, q, fun _ _ => r y m, s⟩).2.2.2.2 fun _ => ρ
theorem of_option_lem_45 (v : AuxNs2107 Y (fun x (o : Option κ) => o.elim (a x) (ω x)) y) (h : AuxNs188 (Set.univ : Set Unit) B k (fun _ => a y) fun _ => ω y) :
    AuxNs188 Y B k a ω := by
  obtain ⟨P, p, q, r, s⟩ := h
  obtain ⟨F, rfl⟩ := (optionEquivLeft ℂ κ).surjective P
  obtain ⟨R, u⟩ := AuxNs6496.lift aux_sym_4014.toSubring F fun μ => aux_sym_3395 (optionEquivLeft_coeff_some_coeff_none ℂ κ μ F ▸ (q _).2 _)
  have w : ∀ x, (optionEquivLeft ℂ κ F).eval₂ (eval (ω x)) (a x) = aeval (R := aux_sym_4014) (fun o : Option κ => o.elim (a x) (ω x)) R := fun x =>
    (Polynomial.eval_map _ _).symm.trans ((optionEquivLeft_elim_eval ℂ κ _ _ F).symm.trans (u ▸ eval_map _ _ R))
  exact ⟨_, p, q, fun x m => (w x).trans (v.2 R ((w y).symm.trans (r () trivial)) x m), s⟩
theorem mem_of_complex_lem_27 {d : ℂ} (h : AuxNs188 Y B k (fun _ => d * f) ω) (m : y ∈ Y) (n : d ≠ 0 ∧ aux_sym_1830 B' d) (u : ∀ j, ω y j ∈ aux_sym_2554 t) : f ∈ aux_sym_2554 t :=
  let ⟨_, p, q, r, _⟩ := h
  inv_mul_cancel_left₀ n.1 f ▸ mul_mem (inv_mem (aux_mem_lem_2507 (aux_sym_3395 n.2.1))) (mem_of_mvpoly_poly_lem_7 (p.map _).ne_zero (fun m μ => aux_sym_3395 ((q m).2 μ)) u (r y m))
end
variable {D : AuxStruct54} {P P' : aux_sym_3583 D.n ℝ → Prop} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ} {σ : Type} {U : aux_sym_3583 D.n ℝ → σ → ℂ}
def aux_sym_10637 (D : AuxStruct54) (P : aux_sym_3583 D.n ℝ → Prop) : Prop := ∃ (ι : Type) (_ : Countable ι) (F : ι → aux_sym_3583 D.n ℝ → ℂ), (∀ i, D.aux_sym_8435 (F i)) ∧
  ∀ y ∈ D.X, (∀ i, F i y = 0 → ∀ x ∈ D.X, F i x = 0) → P y
theorem aux_sym_10637.aux_decl_400 (h : aux_sym_10637 D P) (h' : aux_sym_10637 D P') : aux_sym_10637 D fun y => P y ∧ P' y :=
  let ⟨_, _, F, a, b⟩ := h; let ⟨_, _, F', a', b'⟩ := h'
  ⟨_, inferInstance, Sum.elim F F', Sum.rec a a', fun y m u => ⟨b y m fun i => u (.inl i), b' y m fun i => u (.inr i)⟩⟩
theorem of_complex_lem_348 {ι : Type} [Countable ι] [Countable σ] {U : ι → aux_sym_3583 D.n ℝ → σ → ℂ} (h : ∀ i o, D.aux_sym_8435 (U i · o)) :
    aux_sym_10637 D fun y => ∀ i, AuxNs2107 D.X (U i) y :=
  have := AuxNs6496.aux_sym_5078; have := AuxNs6496.aux_sym_3979 σ aux_sym_4014
  ⟨ι × MvPolynomial σ aux_sym_4014, inferInstance, fun p x => aeval (U p.1 x) p.2, fun p => eval_of_mvpoly_complex_lem_15 _ (h p.1) p.2,
    fun _ m u i => ⟨m, fun R => u (i, R)⟩⟩
theorem aux_lem_14646 [Countable σ] (h : ∀ o, D.aux_sym_8435 (U · o)) : aux_sym_10637 D (AuxNs2107 D.X U) :=
  let ⟨ι, c, F, a, b⟩ := of_complex_lem_348 (U := fun _ : Unit => U) fun _ => h; ⟨ι, c, F, a, fun y m u => b y m u ()⟩
theorem aux_sym_10637.ex (c : AuxStruct245 D β cd) (h : aux_sym_10637 D P) : ∃ y, P y := let ⟨_, _, F, a, b⟩ := h; let ⟨y, m, u⟩ := c.aux_sym_9042 F a; ⟨y, b y m u⟩
theorem aux_sym_1508 [Fintype σ] (aux_sym_3501 : derivationDef_32) (c : AuxStruct245 D β cd) (h : ∀ o, D.aux_sym_8435 (U · o)) {y} (v : AuxNs2107 D.X U y) (i) :
    ∃ d : Derivation ℚ ℂ ℂ, ∀ o, d (U y o) = aux_decl_266 D (β i) (U · o) y := by
  classical
  let φ : MvPolynomial σ aux_sym_4014 →+* ℂ := eval₂Hom aux_sym_4014.subtype (U y)
  let d : MvPolynomial σ aux_sym_4014 →+ ℂ := .mk' (fun P => ∑ o, φ (pderiv o P) * aux_decl_266 D (β i) (U · o) y) fun P Q => by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  have k : φ.rangeRestrict.toAddMonoidHom.ker ≤ d.ker := fun P z => by
    have := c.aux_eq_lem_3894 (f := fun x => eval (U x) (map aux_sym_4014.subtype P)) (g := fun x => eval (U x) 0) (fun x m =>
      (eval_map _ _ P).trans ((v.2 P (congrArg Subtype.val z) x m).trans (map_zero _).symm)) v.1 i
    rw [c.mvpoly_eval_eq_of_complex_lem_17 h _ v.1, c.mvpoly_eval_eq_of_complex_lem_17 h _ v.1] at this
    simp only [pderiv_map, eval_map, map_zero, zero_mul, Finset.sum_const_zero] at this
    exact this
  obtain ⟨d', e⟩ : ∃ d' : φ.range →+ ℂ, ∀ P, d' (φ.rangeRestrict P) = d P :=
    ⟨φ.rangeRestrict.toAddMonoidHom.liftOfSurjective φ.rangeRestrict_surjective ⟨d, k⟩,
      φ.rangeRestrict.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨d, k⟩⟩
  obtain ⟨δ, u⟩ := aux_sym_3501 _ φ.range.subtype d' Subtype.val_injective (φ.rangeRestrict_surjective.forall₂.2 fun P Q => by
    rw [← map_mul, e, e, e]
    show ∑ _, _ = φ P * ∑ _, _ + φ Q * ∑ _, _
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])
  refine ⟨δ, fun o => (congrArg δ (eval₂Hom_X' _ _ o).symm).trans ((u (φ.rangeRestrict (X o))).trans ((e _).trans ?_))⟩
  show ∑ _, _ = _
  simp [pderiv_X, Pi.single_apply, apply_ite φ]

end aux_sym_6671.aux_sym_7188.H.X
