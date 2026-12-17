import Mathlib
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_6424
open Matrix Polynomial
variable {n : ℕ}
abbrev M (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
section
variable {R : Type} [CommRing R] {P g g' : M n R}
def aux_decl_266 (P g : M n R) : R := (P * g * P + (1 - P)).det
theorem aux_eq_lem_12450 (i : P * P = P) (h : P * g = P * g * P ∨ g' * P = P * g' * P) : aux_decl_266 P (g * g') = aux_decl_266 P g * aux_decl_266 P g' := by
  have i' : ∀ A, P * (P * A) = P * A := fun A => by rw [← mul_assoc, i]
  have e : P * (g * (g' * P)) = P * (g * (P * (g' * P))) := h.elim (fun h => by rw [← mul_assoc, h]; simp only [mul_assoc])
    fun h => by rw [← mul_assoc P g', ← h]
  rw [aux_decl_266, aux_decl_266, aux_decl_266, ← det_mul]
  congr 1
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, i, i', ← e]
  abel
theorem aux_eq_lem_3634 (i : P * P = P) : aux_decl_266 P 1 = 1 := by rw [aux_decl_266, mul_one, i, add_sub_cancel, det_one]
theorem eq_of_ring_hom_lem_22 {R' : Type} [CommRing R'] (φ : R →+* R') (P g : M n R) : φ (aux_decl_266 P g) = aux_decl_266 (φ.mapMatrix P) (φ.mapMatrix g) := by
  rw [aux_decl_266, RingHom.map_det, map_add, map_mul, map_mul, map_sub, map_one, aux_decl_266]
variable (R) in
def aux_sym_294 (p : Fin n → Prop) [DecidablePred p] : M n R := diagonal fun a => if p a then 1 else 0
variable {p : Fin n → Prop} [DecidablePred p]
theorem aux_eq_lem_7100 : aux_sym_294 R p * aux_sym_294 R p = aux_sym_294 R p := by
  rw [aux_sym_294, diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
theorem of_ring_hom_lem_136 {R' : Type} [CommRing R'] (φ : R →+* R') : φ.mapMatrix (aux_sym_294 R p) = aux_sym_294 R' p := by
  rw [aux_sym_294, RingHom.mapMatrix_apply, diagonal_map (map_zero φ)]; congr 1; funext a; split_ifs <;> simp
theorem aux_eq_lem_15869 (h : ∀ a b, p a → ¬p b → g a b = 0) : aux_sym_294 R p * g = aux_sym_294 R p * g * aux_sym_294 R p := Matrix.ext fun a b => by
  rw [aux_sym_294, mul_diagonal, diagonal_mul]
  by_cases s : p a <;> by_cases t : p b <;> simp [s, t, h]
theorem aux_eq_lem_10299 (h : ∀ a b, ¬p a → p b → g a b = 0) : g * aux_sym_294 R p = aux_sym_294 R p * g * aux_sym_294 R p := Matrix.ext fun a b => by
  rw [aux_sym_294, mul_diagonal, mul_diagonal, diagonal_mul]
  by_cases s : p a <;> by_cases t : p b <;> simp [s, t, h]
variable (ht : Fin n → ℤ) (I : Finset ℤ)
def aux_sym_5268 (g : M n R) : R := ∏ c ∈ I, aux_decl_266 (aux_sym_294 R fun a => c ≤ ht a) g
variable {ht I}
theorem aux_eq_lem_3794 (h : (∀ a b, ht b < ht a → g a b = 0) ∨ ∀ a b, ht a < ht b → g' a b = 0) : aux_sym_5268 ht I (g * g') = aux_sym_5268 ht I g * aux_sym_5268 ht I g' := by
  rw [aux_sym_5268, aux_sym_5268, aux_sym_5268, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun c _ => aux_eq_lem_12450 aux_eq_lem_7100 (h.imp (fun h => aux_eq_lem_15869 fun a b s t => h a b (by omega))
    fun h => aux_eq_lem_10299 fun a b s t => h a b (by omega))
theorem aux_eq_lem_8351 : aux_sym_5268 ht I (1 : M n R) = 1 := Finset.prod_eq_one fun _ _ => aux_eq_lem_3634 aux_eq_lem_7100
theorem eq_of_ring_hom_lem_344 {R' : Type} [CommRing R'] (φ : R →+* R') (g : M n R) : φ (aux_sym_5268 ht I g) = aux_sym_5268 ht I (φ.mapMatrix g) := by
  simp only [aux_sym_5268, map_prod, eq_of_ring_hom_lem_22, of_ring_hom_lem_136]
theorem mem_of_subring_lem_16 {S : Subring R} (h : ∀ a b, g a b ∈ S) : aux_sym_5268 ht I g ∈ S := by
  have := eq_of_ring_hom_lem_344 (ht := ht) (I := I) S.subtype (of fun a b => ⟨g a b, h a b⟩)
  exact (show _ = aux_sym_5268 ht I g from this) ▸ Subtype.mem _
theorem aux_lem_5108 {S : Subring R} (h : ∀ a b, g a b ∈ S) (h' : ∀ a b, g' a b ∈ S) (a b) : (g * g') a b ∈ S := by
  rw [Matrix.mul_apply]; exact sum_mem fun s _ => mul_mem (h _ _) (h' _ _)
theorem poly_coeff_le_lem_5 (W : M n R[X]) : (aux_sym_5268 ht I (1 + (X : R[X]) • W)).coeff 0 = 1 ∧
    (aux_sym_5268 ht I (1 + (X : R[X]) • W)).coeff 1 = ∑ c ∈ I, ∑ a, if c ≤ ht a then (W a a).coeff 0 else 0 := by
  induction I using Finset.cons_induction with
  | empty => simp [aux_sym_5268, coeff_one]
  | cons c I h ih =>
    have e : ∀ P : M n R[X], P * P = P → ∃ q, aux_decl_266 P (1 + (X : R[X]) • W) = 1 + (P * W).trace * X + q * X * X := fun P i => ⟨_, by
      rw [aux_decl_266, mul_add, add_mul, mul_one, i, mul_smul_comm, smul_mul_assoc, add_right_comm, add_sub_cancel, det_one_add_smul,
        trace_mul_comm, ← mul_assoc, i, pow_two, ← mul_assoc]⟩
    obtain ⟨q, e⟩ := e (aux_sym_294 _ fun a => c ≤ ht a) aux_eq_lem_7100
    rw [aux_sym_5268] at ih ⊢
    rw [Finset.prod_cons, Finset.sum_cons, mul_coeff_zero, mul_coeff_one, ih.1, ih.2, e]
    have : ((aux_sym_294 R[X] fun a => c ≤ ht a) * W).trace.coeff 0 = ∑ a, if c ≤ ht a then (W a a).coeff 0 else 0 := by
      rw [trace, finset_sum_coeff]
      exact Finset.sum_congr rfl fun a _ => by rw [diag_apply, aux_sym_294, diagonal_mul]; split_ifs <;> simp
    simp [coeff_one, coeff_mul_X, this, add_comm]
end
variable {K : Type} [NormedField K] {ι : Type}
variable (ι K) in
def aux_sym_5171 : Subring (ι → K) where
  carrier := {f | ∃ C, ∀ i, ‖f i‖ ≤ C}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨C, a⟩ ⟨D, b⟩ => ⟨C + D, fun i => norm_add_le_of_le (a i) (b i)⟩
  neg_mem' := fun ⟨C, a⟩ => ⟨C, fun i => (norm_neg _).trans_le (a i)⟩
  mul_mem' := fun ⟨C, a⟩ ⟨D, b⟩ => ⟨C * D, fun i => norm_mul_le_of_le (a i) (b i)⟩
theorem aux_mem_lem_351 (c : K) : (fun _ => c) ∈ aux_sym_5171 K ι := ⟨‖c‖, fun _ => le_rfl⟩
theorem aux_mem_lem_191 {κ : Type} {s : Set κ} (hs : s.Finite) {f : κ → ι → K} {p : ι → κ} (hp : ∀ i, p i ∈ s) (h : ∀ q ∈ s, f q ∈ aux_sym_5171 K ι) :
    (fun i => f (p i) i) ∈ aux_sym_5171 K ι := by
  haveI := hs.to_subtype
  choose C hC using fun q : s => h q.1 q.2
  obtain ⟨D, hD⟩ := Finite.exists_le C
  exact ⟨D, fun i => (hC ⟨_, hp i⟩ i).trans (hD _)⟩
theorem sum_lem_159 {κ : Type} (s : Finset κ) {f : κ → ι → K} (h : ∀ q ∈ s, f q ∈ aux_sym_5171 K ι) : (fun i => ∑ q ∈ s, f q i) ∈ aux_sym_5171 K ι := by
  convert sum_mem h using 1; funext i; simp
theorem aux_mem_lem_1650 {f g : ι → K} (a : f ∈ aux_sym_5171 K ι) (b : g ∈ aux_sym_5171 K ι) : (fun i => f i * g i) ∈ aux_sym_5171 K ι := mul_mem a b
theorem aux_decl_760 [CharZero K] (p : (ι → K)[X]) (h : ∀ s : ℕ, p.eval (s : ι → K) ∈ aux_sym_5171 K ι) : p.coeff 1 ∈ aux_sym_5171 K ι := by
  classical
  convert sum_lem_159 (Finset.range (p.natDegree + 1)) fun s _ => aux_mem_lem_1650 (h s)
    (aux_mem_lem_351 ((Lagrange.basis (Finset.range (p.natDegree + 1)) (Nat.cast : ℕ → K) s).coeff 1)) using 1
  funext i
  have := congrArg (·.coeff 1) (Lagrange.eq_interpolate (s := Finset.range (p.natDegree + 1)) (v := (Nat.cast : ℕ → K))
    (f := p.map (Pi.evalRingHom (fun _ => K) i)) Nat.cast_injective.injOn (by
      rw [Finset.card_range]; exact degree_map_le.trans_lt (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))))
  simp only [Lagrange.interpolate_apply, finset_sum_coeff, coeff_C_mul, coeff_map, eval_natCast_map] at this
  exact this
def aux_sym_10922 (g : ι → M n K) : Prop := ∀ a b, (fun i => g i a b) ∈ aux_sym_5171 K ι
variable {g g' : ι → M n K}
theorem aux_sym_10922.mul (h : aux_sym_10922 g) (h' : aux_sym_10922 g') : aux_sym_10922 fun i => g i * g' i := fun a b => by
  simp only [Matrix.mul_apply]; exact sum_lem_159 _ fun s _ => aux_mem_lem_1650 (h a s) (h' s b)
theorem aux_sym_10922.const (A : M n K) : aux_sym_10922 fun _ : ι => A := fun _ _ => aux_mem_lem_351 _
theorem aux_sym_10922.fin {s : Set (M n K)} (hs : s.Finite) (h : ∀ i, g i ∈ s) : aux_sym_10922 g := fun a b =>
  aux_mem_lem_191 hs (f := fun A _ => A a b) h fun _ _ => aux_mem_lem_351 _
theorem aux_sym_10922.aux_sym_79 (h : aux_sym_10922 g) : aux_sym_10922 fun i => (g i)ᵀ := fun a b => h b a
theorem norm_iff_lem_23 : aux_sym_10922 g ↔ ∃ C, ∀ i a b, ‖g i a b‖ ≤ C := by
  refine ⟨fun h => ?_, fun ⟨C, h⟩ a b => ⟨C, fun i => h i a b⟩⟩
  choose C hC using h
  obtain ⟨D, hD⟩ := Finite.exists_le fun p : Fin n × Fin n => C p.1 p.2
  exact ⟨D, fun i a b => (hC a b i).trans (hD (a, b))⟩
theorem AuxNs336 [CharZero K] {ht : Fin n → ℤ} {I : Finset ℤ} {N : ℕ} (n0 : ∀ i, g i ^ N = 0)
    (h : ∀ s : ℕ, (fun i => aux_sym_5268 ht I (IsNilpotent.exp ((s : K) • g i))) ∈ aux_sym_5171 K ι) :
    (fun i => ∑ c ∈ I, ∑ a, if c ≤ ht a then g i a a else 0) ∈ aux_sym_5171 K ι := by
  let W : M n (ι → K)[X] := of fun a b => ∑ k ∈ Finset.range (N + 1), C (fun i => ((((k + 1).factorial : ℕ) : ℚ)⁻¹ • g i ^ (k + 1)) a b) * X ^ k
  have := aux_decl_760 (aux_sym_5268 ht I (1 + (X : (ι → K)[X]) • W)) fun s => by
    convert h s using 1
    funext i
    refine (eq_of_ring_hom_lem_344 ((Pi.evalRingHom (fun _ => K) i).comp (evalRingHom (s : ι → K))) _).trans (congrArg _ ?_)
    rw [IsNilpotent.exp_eq_sum (k := N + 1 + 1) (by rw [_root_.smul_pow, pow_succ (g i), pow_succ (g i), n0,
      zero_mul, zero_mul, smul_zero]), Finset.sum_range_succ', map_add, map_one, add_comm]
    congr 1
    · ext a b
      simp only [W, RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, of_apply, smul_eq_mul, map_mul, map_sum, map_pow, RingHom.comp_apply,
        coe_evalRingHom, eval_X, eval_C, Pi.evalRingHom_apply, Pi.natCast_apply, Matrix.sum_apply, Finset.mul_sum, _root_.smul_pow, Rat.smul_def]
      exact Finset.sum_congr rfl fun k _ => by ring
    · simp
  rw [(poly_coeff_le_lem_5 W).2] at this
  convert this using 1
  funext i
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · simp [W, Finset.sum_range_succ']
  · rfl
variable {Y : Type}
variable (ι K Y) in
def aux_sym_789 : Subring (ι → Y → K) where
  carrier := {f | ∃ W : Submodule K (Y → K), W.FG ∧ ∀ i, f i ∈ W}
  zero_mem' := ⟨⊥, Submodule.fg_bot, fun _ => zero_mem _⟩
  one_mem' := ⟨_, Submodule.fg_span_singleton 1, fun _ => Submodule.mem_span_singleton_self _⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.sup c, fun i => Submodule.add_mem_sup (b i) (d i)⟩
  neg_mem' := fun ⟨W, a, b⟩ => ⟨W, a, fun i => neg_mem (b i)⟩
  mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul c, fun i => Submodule.mul_mem_mul (b i) (d i)⟩
theorem aux_sym_94 {φ : ι → Y → K} (h : φ ∈ aux_sym_789 K ι Y) (nz : ∀ y, ∃ i, φ i y ≠ 0) : ∃ (s : Set ι) (p : Y → ι), s.Finite ∧ (∀ y, p y ∈ s) ∧
    (∀ y, φ (p y) y ≠ 0) ∧ ∀ i, (fun y => φ i y / φ (p y) y) ∈ aux_sym_5171 K Y := by
  obtain ⟨W, a, b⟩ := h
  obtain ⟨t, t1, t2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range φ)).1
    (a.of_le (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact b i)))
  obtain ⟨s, s1, s2⟩ := t.finite_toSet.exists_subset_finite_image_eq (s := Set.univ) (f := φ) (by rwa [Set.image_univ]) |>.imp fun _ h => h.2
  have k : ∀ {P : (Y → K) → Prop}, (∀ j ∈ s, P (φ j)) → P 0 → (∀ f g, P f → P g → P (f + g)) → (∀ (c : K) f, P f → P (c • f)) → ∀ i, P (φ i) :=
    fun {P} p1 p2 aux_sym_838 aux_sym_2364 i => Submodule.span_induction (p := fun f _ => P f) (by rw [← s2]; rintro _ ⟨j, q, rfl⟩; exact p1 j q) p2
      (fun f g _ _ => aux_sym_838 f g) (fun c f _ => aux_sym_2364 c f) (t2 ▸ Submodule.subset_span ⟨i, rfl⟩ : φ i ∈ Submodule.span K (t : Set (Y → K)))
  have z : ∀ y, ∃ j ∈ s, φ j y ≠ 0 := fun y => by
    by_contra! f
    obtain ⟨i, e⟩ := nz y
    exact e (k (P := fun f => f y = 0) f rfl (fun _ _ a b => by simp [a, b]) (fun _ _ a => by simp [a]) i)
  choose p p1 p2 using fun y => Set.exists_max_image s (fun j => ‖φ j y‖) s1 ((z y).imp fun _ h => h.1)
  refine ⟨s, p, s1, p1, fun y e => ?_, k (P := fun f => (fun y => f y / φ (p y) y) ∈ aux_sym_5171 K Y) (fun j q => ⟨1, fun y => ?_⟩)
    ⟨0, by simp⟩ (fun f g a b => ?_) fun c f a => ?_⟩
  · obtain ⟨j, q, r⟩ := z y
    exact r (by simpa [e] using p2 y j q)
  · rw [norm_div]; exact div_le_one_of_le₀ (p2 y j q) (norm_nonneg _)
  · convert add_mem a b using 1; funext y; exact add_div _ _ _
  · convert aux_mem_lem_1650 (aux_mem_lem_351 c) a using 1; funext y; exact mul_div_assoc _ _ _
theorem mem_of_finset_lem_56 {ht : Fin n → ℤ} {I : Finset ℤ} (k k' : ι → M n K) (g : Y → M n K) : (fun i y => aux_sym_5268 ht I (k i * g y * k' i)) ∈ aux_sym_789 K ι Y := by
  have c : ∀ f : ι → K, (fun i _ => f i) ∈ aux_sym_789 K ι Y := fun f => ⟨_, Submodule.fg_span_singleton 1, fun i =>
    Submodule.mem_span_singleton.2 ⟨f i, funext fun _ => by simp⟩⟩
  have c' : ∀ f : Y → K, (fun _ => f) ∈ aux_sym_789 K ι Y := fun f => ⟨_, Submodule.fg_span_singleton f, fun _ => Submodule.mem_span_singleton_self _⟩
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ : ∃ Z : M n (ι → Y → K), (∀ a b, Z a b ∈ aux_sym_789 K ι Y) ∧ ∀ i y a b, Z a b i y = (k i * g y * k' i) a b :=
    ⟨of fun a b => ∑ t, (∑ s, (fun i _ => k i a s) * fun _ y => g y s t) * fun i _ => k' i t b, fun a b => by
      rw [of_apply]; exact sum_mem fun t _ => mul_mem (sum_mem fun s _ => mul_mem (c _) (c' _)) (c _), fun i y a b => by
      simp only [of_apply, Finset.sum_apply, Pi.mul_apply, Matrix.mul_apply]⟩
  rw [show (fun i y => aux_sym_5268 ht I (k i * g y * k' i)) = aux_sym_5268 ht I Z from funext fun i => funext fun y => ((eq_of_ring_hom_lem_344
    ((Pi.evalRingHom (fun _ => K) y).comp (Pi.evalRingHom (fun _ => Y → K) i)) Z).trans (congrArg _ (Matrix.ext (aux_sym_619 i y)))).symm]
  exact mem_of_subring_lem_16 aux_sym_7014
theorem aux_sym_1588 {K : Type} [NontriviallyNormedField K] [ProperSpace K] (V : Submodule K (M n K)) {δ : M n K → K} (c : Continuous δ) {N : ℕ}
    (aux_sym_3759 : N ≠ 0) (h : ∀ (t : K) x, δ (t • x) = t ^ N * δ x) (nz : ∀ x ∈ V, x ≠ 0 → δ x ≠ 0) {g : ι → M n K} (hg : ∀ i, g i ∈ V)
    (b : (fun i => δ (g i)) ∈ aux_sym_5171 K ι) : aux_sym_10922 g := by
  letI : NormedAddCommGroup (M n K) := Matrix.normedAddCommGroup
  letI : NormedSpace K (M n K) := Matrix.normedSpace
  haveI : ProperSpace (M n K) := FiniteDimensional.proper K _
  obtain ⟨μ, m0, hμ⟩ := ((isCompact_sphere (0 : M n K) 1).inter_left V.closed_of_finiteDimensional).exists_forall_le' c.norm.continuousOn
    (a := 0) fun x p => norm_pos_iff.2 (nz x p.1 fun e => by simpa [e] using p.2)
  obtain ⟨C, hC⟩ := b
  refine norm_iff_lem_23.2 ⟨max 1 (C / μ), fun i a b => ?_⟩
  haveI : Nonempty (Fin n × Fin n) := ⟨(a, b)⟩
  obtain ⟨q, hq⟩ := Finite.exists_max fun q : Fin n × Fin n => ‖g i q.1 q.2‖
  refine (hq (a, b)).trans ((le_or_gt _ 1).elim le_max_of_le_left fun o => le_max_of_le_right ?_)
  have t0 : g i q.1 q.2 ≠ 0 := norm_pos_iff.1 (one_pos.trans o)
  have e : ‖g i‖ = ‖g i q.1 q.2‖ := le_antisymm ((Matrix.norm_le_iff (norm_nonneg _)).2 fun a b => hq (a, b))
    (Matrix.norm_entry_le_entrywise_sup_norm _)
  have := hμ ((g i q.1 q.2)⁻¹ • g i) ⟨V.smul_mem _ (hg i), by rw [mem_sphere_zero_iff_norm, norm_smul, e, ← norm_mul, inv_mul_cancel₀ t0, norm_one]⟩
  have f : ‖δ (g i)‖ ≤ C := hC i
  rw [← smul_inv_smul₀ t0 (g i), h, norm_mul, norm_pow] at f
  exact (le_div_iff₀ m0).2 ((mul_le_mul (le_self_pow₀ o.le aux_sym_3759) this m0.le (by positivity)).trans f)

end aux_sym_6671.aux_sym_2639.aux_sym_6424
