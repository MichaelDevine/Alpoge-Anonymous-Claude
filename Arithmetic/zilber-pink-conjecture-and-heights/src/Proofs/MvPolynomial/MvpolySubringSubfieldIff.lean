import Proofs.MvPolynomial.MvpolySubfieldComplex

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.M
open MvPolynomial AuxNs1671.T
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_223 mvpolyComplexCoeffDef_14 AuxNs400)
open aux_sym_2832 (Over aux_lem_5346 aux_iff_lem_10 mvpoly_complex_of_subfield_lem_2 of_mvpoly_subfield_lem_8 eval_eq_lem_132 aux_sym_332 aux_sym_4696)
open aux_sym_2832.C (of_mvpoly_subfield_lem_7 aux_sym_1403 eval_eq_of_complex_lem_14 mem_of_subfield_complex_lem_5 aux_lem_29707)
variable {A κ κ' ι ι' : Type} {X W : Set A} {K : Subfield ℂ} {φ : A → κ → ℂ} {ψ : A → ι → ℂ}

theorem aux_lem_4905 {𝓕 : Set (A → ℂ)} : aux_sym_223 X 𝓕 W ↔ W ⊆ X ∧ ∀ p ∈ X, (∀ f ∈ 𝓕, (∀ q ∈ W, f q = 0) → f p = 0) → p ∈ W :=
  ⟨fun ⟨_, s, e⟩ => ⟨fun _ h => (e.le h).1, fun _ m h => e.ge ⟨m, fun f a => h f (s a) fun _ w => (e.le w).2 f a⟩⟩,
    fun ⟨s, h⟩ => ⟨{f ∈ 𝓕 | ∀ q ∈ W, f q = 0}, fun _ h => h.1, subset_antisymm (fun q m => ⟨s m, fun _ a => a.2 q m⟩)
      fun p m => h p m.1 fun f a b => m.2 f ⟨a, b⟩⟩⟩
theorem sum_mem_of_mvpoly_complex_lem_3 {τ : Type} {s : Finset τ} {f : τ → MvPolynomial κ ℂ} (h : ∀ i ∈ s, Over K (f i)) : Over K (∑ i ∈ s, f i) :=
  fun m => by rw [coeff_sum]; exact sum_mem fun i a => h i a m
theorem prod_mem_of_complex_finset_lem_3 {τ : Type} {s : Finset τ} {f : τ → MvPolynomial κ ℂ} (h : ∀ i ∈ s, Over K (f i)) : Over K (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Over K) (fun _ _ => aux_sym_2832.Over.mul) (aux_iff_lem_10.2 ⟨1, map_one _⟩) h
theorem aux_sym_3067 {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) {x y : κ → ℂ} : aux_sym_5591 x y → (eval y P = 0 ↔ eval x P = 0) := by
  rintro ⟨s, s0, rfl⟩
  rw [aux_lem_5346 h, mul_eq_zero_iff_left (pow_ne_zero _ s0)]
theorem aux_sym_7753 {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) (u : κ → ℂ) (v : ι → ℂ) (j) :
    eval (aux_sym_5862 u v) (rename (·, j) P) = v j ^ n * eval u P := by
  rw [eval_rename, show (aux_sym_5862 u v ∘ (·, j)) = v j • u from funext fun _ => mul_comm _ _, aux_lem_5346 h]
theorem aux_eq_lem_11194 {P : MvPolynomial ι ℂ} {n : ℕ} (h : P.IsHomogeneous n) (u : κ → ℂ) (v : ι → ℂ) (i) :
    eval (aux_sym_5862 u v) (rename (i, ·) P) = u i ^ n * eval v P := by
  rw [eval_rename, show (aux_sym_5862 u v ∘ (i, ·)) = u i • v from rfl, aux_lem_5346 h]
theorem eq_of_complex_lem_155 {u : κ → ℂ} {v : ι → ℂ} {i j} (h : aux_sym_5862 u v (i, j) ≠ 0) :
    (fun c => aux_sym_5862 u v (Sum.elim (·, j) (i, ·) c) / aux_sym_5862 u v (i, j)) = Sum.elim ((u i)⁻¹ • u) ((v j)⁻¹ • v) := by
  funext c
  rcases c with c | c
  · exact (mul_div_mul_right _ _ (right_ne_zero_of_mul h)).trans (div_eq_inv_mul _ _)
  · exact (mul_div_mul_left _ _ (left_ne_zero_of_mul h)).trans (div_eq_inv_mul _ _)
theorem of_complex_lem_609 {u u' : κ → ℂ} {v v' : ι → ℂ} (h : aux_sym_5591 (aux_sym_5862 u v) (aux_sym_5862 u' v')) (a : aux_sym_5862 u' v' ≠ 0) : aux_sym_5591 u u' ∧ aux_sym_5591 v v' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨⟨i, j⟩, a⟩ := Function.ne_iff.1 a
  have e : ∀ i j, u' i * v' j = s * (u i * v j) := fun i j => congrFun e (i, j)
  obtain ⟨hi, hj⟩ := mul_ne_zero_iff.1 a
  have z := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((e i j).symm.trans_ne a))
  exact ⟨⟨s * v j / v' j, div_ne_zero (mul_ne_zero s0 z.2) hj, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, e]; ring⟩,
    s * u i / u' i, div_ne_zero (mul_ne_zero s0 z.1) hi, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, e]; ring⟩
theorem aux_decl_122 (nz : ∀ p ∈ X, φ p ≠ 0 ∧ ψ p ≠ 0) (s : W ⊆ X) (h : ∀ p ∈ X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → (∀ Q, Over K Q →
    (∀ q ∈ W, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → eval (Sum.elim (a • φ q) (b • ψ q)) Q = 0) →
      eval (Sum.elim (a • φ p) (b • ψ p)) Q = 0) → p ∈ W) : aux_sym_223 X (mvpolyComplexCoeffDef_14 (fun p => aux_sym_5862 (φ p) (ψ p)) K) W :=
  aux_lem_4905.2 ⟨s, fun p m z => by
    obtain ⟨⟨i, j⟩, c⟩ := Function.ne_iff.1 (aux_sym_591 (nz p m).1 (nz p m).2)
    refine h p m _ _ (inv_ne_zero (left_ne_zero_of_mul c)) (inv_ne_zero (right_ne_zero_of_mul c)) fun Q o w => ?_
    obtain ⟨n, G, g1, g2, aux_sym_8244⟩ := aux_sym_2832.aux_sym_5556 (of_mvpoly_subfield_lem_7 o (Sum.elim (·, j) (i, ·))) (i, j)
    have e : ∀ q, aux_sym_5862 (φ q) (ψ q) (i, j) ≠ 0 → (eval (aux_sym_5862 (φ q) (ψ q)) G = 0 ↔
        eval (Sum.elim ((φ q i)⁻¹ • φ q) ((ψ q j)⁻¹ • ψ q)) Q = 0) := fun q c => by
      rw [aux_sym_8244 _ c, mul_eq_zero_iff_left (pow_ne_zero _ c), eval_rename, ← eq_of_complex_lem_155 c]; rfl
    have := z _ ⟨_, _, (isHomogeneous_X ℂ (i, j)).mul g1, (mvpoly_complex_of_subfield_lem_2 K _).mul g2, rfl⟩ fun q a => by
      simp only [map_mul, eval_X]
      exact mul_eq_zero.2 (or_iff_not_imp_left.2 fun c => (e q c).2
        (w q a _ _ (inv_ne_zero (left_ne_zero_of_mul c)) (inv_ne_zero (right_ne_zero_of_mul c))))
    simp only [map_mul, eval_X] at this
    exact (e p c).1 ((mul_eq_zero.1 this).resolve_left c)⟩
theorem aux_lem_4537 (F : κ' → MvPolynomial κ ℂ) (G : ι' → MvPolynomial ι ℂ) (P : MvPolynomial (κ' × ι') ℂ) (u v) :
    eval (Sum.elim u v) (bind₁ (fun c => rename Sum.inl (F c.1) * rename Sum.inr (G c.2)) P) =
      eval (aux_sym_5862 (fun i => eval u (F i)) fun j => eval v (G j)) P := by
  simp only [eval_eq_lem_132, map_mul, eval_rename]; rfl
theorem aux_sym_7737 {φ' : A → κ' → ℂ} {ψ' : A → ι' → ℂ} (F : κ' → MvPolynomial κ ℂ) (G : ι' → MvPolynomial ι ℂ) (o : ∀ i, Over K (F i))
    (o' : ∀ i, Over K (G i)) (h : ∀ p ∈ X, (φ p ≠ 0 ∧ ψ p ≠ 0) ∧ ∀ a : ℂ, a ≠ 0 → aux_sym_5591 (φ' p) (fun i => eval (a • φ p) (F i)) ∧
      aux_sym_5591 (ψ' p) fun i => eval (a • ψ p) (G i)) (c : aux_sym_223 X (mvpolyComplexCoeffDef_14 (fun p => aux_sym_5862 (φ' p) (ψ' p)) K) W) :
    aux_sym_223 X (mvpolyComplexCoeffDef_14 (fun p => aux_sym_5862 (φ p) (ψ p)) K) W := by
  obtain ⟨s, c⟩ := aux_lem_4905.1 c
  refine aux_decl_122 (fun p m => (h p m).1) s fun p m a b a0 aux_sym_3389 z => c p m ?_
  rintro _ ⟨n, P, hP, h_step_16214, rfl⟩ w
  have e := fun q m a b a0 aux_sym_3389 => aux_sym_3067 hP (of_complex_lem_365 ((h q m).2 a a0).1 ((h q m).2 b aux_sym_3389).2)
  exact (e p m a b a0 aux_sym_3389).1 ((aux_lem_4537 F G P _ _).symm.trans (z _ (of_mvpoly_subfield_lem_8 h_step_16214 _ fun c => (of_mvpoly_subfield_lem_7 (o _) _).mul
    (of_mvpoly_subfield_lem_7 (o' _) _)) fun q u a b a0 aux_sym_3389 => (aux_lem_4537 F G P _ _).trans ((e q (s u) a b a0 aux_sym_3389).2 (w q u))))
theorem eval_of_complex_lem (u : κ → ℂ) {a : ℂ} (h : a ≠ 0) : aux_sym_5591 u fun i => eval (a • u) (.X i) := ⟨a, h, funext fun _ => eval_X _⟩

theorem aux_sym_2838 : complexDef_334 := fun A A' κ κ' _ _ X X' θ θ' 𝒯 h_step_53088 m m' => by
  classical
  refine ⟨⟨((𝒯 ×ˢ h_step_53088) ×ˢ Finset.univ).image fun t : _ × κ × κ' => insert t.2.1 t.1.1 ×ˢ insert t.2.2 t.1.2,
    fun p h => aux_sym_591 (m.ne _ h.1) (m'.ne _ h.2), fun p h => ?_, fun x _ ⟨_, t, t0⟩ z => ?_⟩, fun K W s => ⟨fun c => ?_, fun ⟨𝓡, o, h⟩ =>
      aux_decl_122 (fun p h => ⟨m.ne _ h.1, m'.ne _ h.2⟩) s fun p u a b a0 aux_sym_3389 z => (h _ u.1 _ u.2 a b a0 aux_sym_3389).1 fun f v =>
        z f (o f v) fun q w a b a0 aux_sym_3389 => (h _ (s w).1 _ (s w).2 a b a0 aux_sym_3389).2 w f v⟩⟩
  · obtain ⟨T, t, t0⟩ := m.aux_sym_4076 _ h.1
    obtain ⟨T', t', t1⟩ := m'.aux_sym_4076 _ h.2
    obtain ⟨i, a⟩ := Function.ne_iff.1 (m.ne _ h.1)
    obtain ⟨j, b⟩ := Function.ne_iff.1 (m'.ne _ h.2)
    refine ⟨_, Finset.mem_image_of_mem _ (a := ((T, T'), i, j)) (by simp [t, t']), Finset.prod_ne_zero_iff.2 fun c u => ?_⟩
    obtain ⟨u, v⟩ := Finset.mem_product.1 u
    exact mul_ne_zero ((Finset.mem_insert.1 u).elim (fun e => e ▸ a) (Finset.prod_ne_zero_iff.1 t0 _))
      ((Finset.mem_insert.1 v).elim (fun e => e ▸ b) (Finset.prod_ne_zero_iff.1 t1 _))
  · obtain ⟨⟨⟨T, T'⟩, i, j⟩, u, rfl⟩ := Finset.mem_image.1 t
    obtain ⟨u, v⟩ := Finset.mem_product.1 (Finset.mem_product.1 u).1
    replace t0 := fun a b c d => Finset.prod_ne_zero_iff.1 t0 (a, b) (Finset.mem_product.2 ⟨c, d⟩)
    have c := t0 i j (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    obtain ⟨p, hp, a⟩ := m.image (fun k => x (k, j)) (Function.ne_iff.2 ⟨i, c⟩) ⟨T, u, Finset.prod_ne_zero_iff.2 fun k w =>
      t0 k j (Finset.mem_insert_of_mem w) (Finset.mem_insert_self _ _)⟩ fun n P hP w => (eval_rename (·, j) x P).symm.trans
        (z n _ hP.rename_isHomogeneous fun q y => (aux_sym_7753 hP _ _ j).trans (mul_eq_zero_of_right _ (w _ y.1)))
    obtain ⟨p', hp', b⟩ := m'.image (fun k => x (i, k)) (Function.ne_iff.2 ⟨j, c⟩) ⟨T', v, Finset.prod_ne_zero_iff.2 fun k w =>
      t0 i k (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem w)⟩ fun n P hP w => (eval_rename (i, ·) x P).symm.trans
        (z n _ hP.rename_isHomogeneous fun q y => (aux_eq_lem_11194 hP _ _ i).trans (mul_eq_zero_of_right _ (w _ y.2)))
    refine ⟨(p, p'), ⟨hp, hp'⟩, aux_sym_2832.C.aux_lem_29024 (of_complex_lem_365 a b) (aux_sym_2832.C.aux_lem_7253 ⟨_, c, funext fun k => ?_⟩)⟩
    have := z _ _ (((isHomogeneous_X ℂ (k.1, j)).mul (isHomogeneous_X ℂ (i, k.2))).sub
      ((isHomogeneous_X ℂ (i, j)).mul (isHomogeneous_X ℂ k))) fun q _ => by simp only [map_sub, map_mul, eval_X]; ring
    simp only [map_sub, map_mul, eval_X, sub_eq_zero] at this
    exact this
  · refine ⟨{Q | Over K Q ∧ ∀ q ∈ W, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → eval (Sum.elim (a • θ q.1) (b • θ' q.2)) Q = 0}, fun _ h => h.1,
      fun p u p' v a b a0 aux_sym_3389 => ⟨fun z => (aux_lem_4905.1 c).2 _ ⟨u, v⟩ ?_, fun w f h => h.2 _ w a b a0 aux_sym_3389⟩⟩
    rintro _ ⟨n, P, hP, h_step_16214, rfl⟩ w
    have e := fun (q : A × A') a b a0 aux_sym_3389 => aux_sym_3067 hP (of_complex_lem_365 (eval_of_complex_lem (θ q.1) (a := a) a0) (eval_of_complex_lem (θ' q.2) (a := b) aux_sym_3389))
    exact (e (p, p') a b a0 aux_sym_3389).1 ((aux_lem_4537 .X .X P _ _).symm.trans (z _ ⟨of_mvpoly_subfield_lem_8 h_step_16214 _ fun c => (of_mvpoly_subfield_lem_7 (mvpoly_complex_of_subfield_lem_2 _ _) _).mul
      (of_mvpoly_subfield_lem_7 (mvpoly_complex_of_subfield_lem_2 _ _) _), fun q u a b a0 aux_sym_3389 => (aux_lem_4537 .X .X P _ _).trans ((e q a b a0 aux_sym_3389).2 (w q u))⟩))

theorem eq_of_complex_lem_473 [Fintype κ] [Fintype ι] (hR : aux_sym_2832.aux_sym_8642) {x : κ → ℂ} {y : ι → ℂ} (x0 : x ≠ 0) (aux_sym_3129 : y ≠ 0) :
    aux_sym_332 K (aux_sym_5862 x y) = aux_sym_332 K y + aux_sym_332 (aux_sym_4696 K y) x := by
  have z0 := aux_sym_591 x0 aux_sym_3129
  obtain ⟨i, a⟩ := Function.ne_iff.1 x0
  obtain ⟨j, b⟩ := Function.ne_iff.1 aux_sym_3129
  obtain ⟨-, e1, e2, -⟩ := hR _ _ K _ _ z0 aux_sym_3129
  replace e2 := e2.1 fun c₀ c => aux_lem_29707 ((mul_div_mul_left _ _ a).subst (motive := (· ∈ _)) (mem_of_subfield_complex_lem_5 K (aux_sym_5862 x y) (i, c₀) (i, c)))
  have aux_sym_7858 := aux_sym_2832.aux_le_lem_6591 hR (K := aux_sym_4696 K y) x0 z0 fun c₀ c => aux_lem_29707 (mem_of_subfield_complex_lem_2 (fun _ _ => mem_of_subfield_complex_lem_5 _ _ _ _)
    (fun _ _ => (le_sup_left : aux_sym_4696 K y ≤ _) (mem_of_subfield_complex_lem_5 _ _ _ _)) c c₀)
  have aux_sym_755 := aux_sym_2832.aux_le_lem_6591 hR (K := aux_sym_4696 K y) z0 x0 fun c₀ c =>
    aux_lem_29707 ((mul_div_mul_right _ _ b).subst (motive := (· ∈ _)) (mem_of_subfield_complex_lem_5 _ (aux_sym_5862 x y) (c₀, j) (c, j)))
  omega
theorem den {v : ι → ℂ} {a : ℂ} (a0 : a ≠ 0) {P : MvPolynomial κ ℂ} (o : Over (aux_sym_4696 K v) P) :
    ∃ R, Over K R ∧ ∀ u, eval (Sum.elim u (a • v)) R = 0 ↔ eval u P = 0 := by
  classical
  let S := ((eval (a • v)).comp (map K.subtype)).range
  have le : aux_sym_4696 K v ≤ Subfield.closure S := sup_le (fun t h => Subfield.subset_closure ⟨C ⟨t, h⟩, by simp⟩)
    (Subfield.closure_le.2 (by
      rintro _ ⟨c₀, c, rfl⟩
      rw [← mul_div_mul_left _ _ a0]
      exact div_mem (Subfield.subset_closure ⟨.X c, by simp⟩) (Subfield.subset_closure ⟨.X c₀, by simp⟩)))
  have : ∀ m, ∃ b ∈ S, b ≠ 0 ∧ b * P.coeff m ∈ S := fun m => by
    obtain ⟨y, hy, z, hz, e⟩ := Subfield.mem_closure_iff.1 (le (o m))
    rw [Subring.closure_eq] at hy hz
    by_cases h : z = 0
    · exact ⟨1, one_mem _, one_ne_zero, by rw [← e, h, div_zero, mul_zero]; exact zero_mem _⟩
    · exact ⟨z, hz, h, by rwa [← e, mul_div_cancel₀ _ h]⟩
  choose b aux_sym_8407 aux_sym_3389 aux_sym_6691 using this
  have : ∀ m ∈ P.support, (∏ n ∈ P.support, b n) * P.coeff m ∈ S := fun m h => by
    rw [← Finset.prod_erase_mul _ _ h, mul_assoc]
    exact mul_mem (prod_mem fun n _ => aux_sym_8407 n) (aux_sym_6691 m)
  choose! q hq using this
  refine ⟨∑ m ∈ P.support, rename Sum.inr (map K.subtype (q m)) * rename Sum.inl (monomial m 1), sum_mem_of_mvpoly_complex_lem_3 fun m _ =>
    (of_mvpoly_subfield_lem_7 (aux_iff_lem_10.2 ⟨_, rfl⟩) _).mul (of_mvpoly_subfield_lem_7 (aux_sym_2832.C.aux_lem_1487 K m) _), fun u => ?_⟩
  rw [← mul_eq_zero_iff_left (b := eval u P) (Finset.prod_ne_zero_iff.2 fun n (_ : n ∈ P.support) => aux_sym_3389 n), eval_eq_of_complex_lem_21 u, Finset.mul_sum, map_sum,
    Finset.sum_congr rfl fun m h => ?_]
  rw [map_mul, eval_rename, eval_rename, eval_eq_of_complex_lem_14, one_mul, ← mul_assoc, ← hq m h]; rfl
theorem eval_eq_zero_of_mvpoly_complex_lem_23 {p q : A} (h : q ∈ aux_sym_9078.F.aux_decl_367 X (fun p => aux_sym_5862 (φ p) (ψ p)) K p) (e : ψ q = ψ p) (z : aux_sym_5862 (φ q) (ψ q) ≠ 0)
    {P : MvPolynomial κ ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (o : Over (aux_sym_4696 K (ψ p)) P) (w : eval (φ p) P = 0) : eval (φ q) P = 0 := by
  obtain ⟨⟨i, j⟩, c⟩ := Function.ne_iff.1 z
  have c' := (aux_sym_2832.C.eval_ne_zero_of_subfield_complex_lem h c).1
  obtain ⟨R, h_step_4755, aux_sym_3783⟩ := den (inv_ne_zero (right_ne_zero_of_mul c')) o
  have := aux_sym_2832.C.eval_eq_zero_of_mvpoly_subfield_lem h c (Sum.elim (·, j) (i, ·)) h_step_4755 (by
    rw [eq_of_complex_lem_155 c', aux_sym_3783, aux_lem_5346 hP, w, mul_zero])
  rwa [eq_of_complex_lem_155 c, e, aux_sym_3783, aux_sym_3067 hP ⟨_, inv_ne_zero (left_ne_zero_of_mul c), rfl⟩] at this
end AuxNs1671.M
