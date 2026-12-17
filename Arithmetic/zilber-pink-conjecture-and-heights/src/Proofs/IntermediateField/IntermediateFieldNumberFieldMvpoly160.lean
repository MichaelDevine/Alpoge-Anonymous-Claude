import Proofs.Complex.ComplexLe4
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq38
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix58

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs1620
open AuxNs1671 MvPolynomial
open aux_sym_4729 (aux_sym_6058 A aux_sym_1701 AuxNs30 aux_sym_7604 AuxNs165)
open aux_sym_4729.AuxNs924 (aux_sym_8505 aux_sym_738 card_le_of_mvpoly_lem_16)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
open aux_sym_3620 (Le aux_sym_10407)
variable {σ τ : Type} {R d : ℕ}

theorem aux_lem_27216 {P : MvPolynomial σ ℂ} (h : AuxNs30 R P) (l : R ≤ d) (p : 1 ≤ d) {e : σ → τ} (i : Function.Injective e) : AuxNs30 d (rename e P) :=
  ⟨((totalDegree_rename_le _ _).trans h.1).trans l, fun m => by
    by_cases z : (rename e P).coeff m = 0
    · rw [z]; exact aux_sym_738 p
    obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ z
    rw [coeff_rename_mapDomain _ i]
    exact aux_sym_8505 (h.2 u) l⟩
theorem complex_lem_141 [Fintype σ] [Fintype τ] {S : (σ → ℂ) × (τ → ℂ) → Prop} (h : aux_sym_7604 R S) (l : R ≤ d) (p : 1 ≤ d) :
    aux_sym_7604 d fun w : Unit × (σ ⊕ τ → ℂ) => S (w.2 ∘ .inl, w.2 ∘ .inr) := fun _ w _ w' u => h () _ () _ fun P Q a b => by
  let e : σ × Unit ⊕ τ × Unit → Empty ⊕ (σ ⊕ τ) × Unit := fun x => .inr (x.map Prod.fst Prod.fst, ())
  have i : Function.Injective e := by rintro (⟨x, _⟩ | ⟨x, _⟩) (⟨y, _⟩ | ⟨y, _⟩) c <;> simp_all [e]
  have v : ∀ (w : Unit × (σ ⊕ τ → ℂ)) P, aux_sym_4729.ev (K := ℂ) w (rename e P) = aux_sym_4729.ev (K := ℂ) (w.2 ∘ Sum.inl, w.2 ∘ Sum.inr) P := fun w P =>
    (eval_rename e _ P).trans (congrArg (eval · P) (funext (by rintro (x | x) <;> rfl)))
  rw [← v, ← v, ← v, ← v]
  exact u _ _ (aux_lem_27216 a l p i) (aux_lem_27216 b l p i)
theorem lift [Fintype σ] (ζ : ℂ) {N : ℕ} {f : MvPolynomial σ ℂ} (h : f.totalDegree ≤ d) (n : (σ →₀ ℕ) → ℕ → ℤ) (c : ℂ)
    (b : ∀ m i, |n m i| ≤ N) (e : ∀ m, c * f.coeff m = ∑ i ∈ Finset.range (d + 1), n m i * ζ ^ i) :
    ∃ F : MvPolynomial (Unit ⊕ σ) ℤ, aux_sym_4958 F (d + d) (f.support.card * ((d + 1) * N) : ℕ) ∧
      ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = c * eval w f := by
  refine ⟨∑ m ∈ f.support, ∑ i ∈ Finset.range (d + 1), C (n m i) * (X (.inl ()) ^ i * ∏ k ∈ m.support, X (.inr k) ^ m k),
    fun t ρ r1 r2 => ?_, fun w => ?_⟩
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ ((d + 1) * N * ρ ^ (d + d)) fun m u => ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (N * ρ ^ (d + d)) fun i v => ?_)).trans (by simp [mul_assoc]))).trans (by simp [mul_assoc])
    have a : ‖∏ k ∈ m.support, t (.inr k) ^ m k‖ ≤ ρ ^ d := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun k => ρ ^ m k) (fun _ _ => norm_nonneg _) fun k _ => (norm_pow _ _).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ r1 ((le_totalDegree u).trans h)
    have a' : ‖t (.inl ()) ^ i‖ ≤ ρ ^ d := ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans
      (pow_le_pow_right₀ r1 (Nat.le_of_lt_succ (Finset.mem_range.1 v)))
    rw [norm_mul, norm_mul, pow_add, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast b m i) (mul_le_mul a' a (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast, Sum.elim_inl, Sum.elim_inr]
    rw [eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
theorem aux_sym_138 (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) {q : ℚ} (h : aux_sym_1701 d q) : ∃ n : ℤ, |n| ≤ (d.factorial * d : ℕ) ∧ (n : ℂ) = d.factorial * q := by
  obtain ⟨P, a, b, c, e⟩ := h
  obtain ⟨u, v⟩ := (aux_sym_1298 d q ⟨P, a, b, c, (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans
    ((congrArg _ e).trans (map_zero _))⟩).2.2.2.2.2.2 q rfl
  obtain ⟨k, hk⟩ := Nat.dvd_factorial q.den_pos u
  refine ⟨k * q.num, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (hk ▸ Nat.le_mul_of_pos_left _ q.den_pos)) v (abs_nonneg _) (Nat.cast_nonneg _)
  · have : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
    rw [hk, Rat.cast_def]
    push_cast
    field_simp
theorem aux_sym_4418 (S : AuxNs576) {p : S.A} (m : p ∈ S.X) {u x : S.κ → ℂ} (a : aux_sym_5591 (S.θ p) u) (n : ∀ i, u i ≠ 0 → x i ≠ 0)
    (h : ∀ P : MvPolynomial S.κ ℂ, (∀ q ∈ S.X, ∀ y, aux_sym_5591 (S.θ q) y → eval y P = 0) → eval x P = 0) : ∃ T ∈ S.X, aux_sym_5591 (S.θ T) x := by
  obtain ⟨s, s0, rfl⟩ := a
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (S.model.ne p m)
  obtain ⟨T, t1, t2⟩ := S.model.aux_sym_4076 p m
  refine S.model.image x (fun z => n i (mul_ne_zero s0 hi) (congrFun z i)) ⟨T, t1, Finset.prod_ne_zero_iff.2 fun i v =>
    n i (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i v))⟩ fun k P b c => h P ?_
  rintro q v _ ⟨t, -, rfl⟩
  rw [aux_sym_2832.aux_lem_5346 b, c q v, mul_zero]
theorem aux_eq_lem_6854 (m n R : ℕ) : A m (A n R) = A (m + n) R := (Function.iterate_add_apply _ _ _ _).symm
theorem aux_le_lem_2368 {a : ℕ} (b : aux_sym_6058 R) (h : Le 99 R a) : a ≤ A 1 R :=
  have : 65536 ≤ R := b
  (aux_sym_10407 b h).trans (aux_le_lem_10503 (by omega) (by omega))
theorem aux_le_lem_9898 (k R : ℕ) : R ≤ A k R := aux_le_lem_6523 (Nat.zero_le k) R
attribute [local irreducible] aux_sym_4729.A

theorem aux_lem_26234 (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) : auxDef_7790 := fun aux_sym_407 aux_sym_4696 b B => by
  have aux_sym_10729 : ∀ k, aux_sym_6058 (A k b) := fun k => le_trans B (aux_le_lem_9898 k b)
  obtain ⟨-, -, ζ, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603, h_step_14060⟩ := aux_sym_4696 (A 10 b) {z | aux_sym_1701 (A 10 b) z} (aux_sym_10729 10) fun _ h => h
  rw [aux_eq_lem_6854] at aux_sym_7014 aux_sym_6603 h_step_14060
  have l1 : A (1 + 10) b ≤ A 20 b := aux_le_lem_6523 (by norm_num) b
  have aux_sym_1247 : A 10 b ≤ A (1 + 10) b := aux_le_lem_6523 (by norm_num) b
  have aux_sym_2187 : A 1 (A (1 + 10) b) ≤ A 20 b := (aux_eq_lem_6854 _ _ _).trans_le (aux_le_lem_6523 (by norm_num) b)
  have aux_sym_5701 := aux_sym_10729 (1 + 10)
  generalize A (1 + 10) b = d at *
  refine ⟨ζ, ?_, fun s e x h => ?_, fun S S' aux_sym_3505 c c' aux_sym_7769 p p' u u' x x' r a a' hf n n' => ?_⟩
  · rw [← aux_sym_2634] at h_step_14060
    have : NumberField (IntermediateField.adjoin ℚ {ζ}) :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional aux_sym_619.tower_top }
    refine ⟨_, this, fun _ => ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩, h_step_14060.1.trans l1, fun _ => rfl, ?_⟩
    have h := aux_sym_6671.aux_sym_2639.aux_sym_1633.aux_sym_2116 (H := d + 1) (algebraMap (IntermediateField.adjoin ℚ {ζ}) ℂ)
      (x := (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ : IntermediateField.adjoin ℚ {ζ})) one_ne_zero (by
        rw [map_one, one_mul]
        rintro _ (rfl | rfl)
        · exact ⟨isIntegral_one, fun s => by rw [map_one, norm_one]; exact le_add_of_nonneg_left d.cast_nonneg⟩
        · exact ⟨aux_sym_619, fun s => (aux_sym_1298 _ _ ((aux_sym_1298 _ _ aux_sym_7014).2.2.2.1 s)).1⟩)
    have h' := Real.log_le_log (Height.mulHeight₁_pos _) h
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity)
    rw [Real.log_pow] at h'
    rw [aux_sym_2832.aux_sym_7288.ht, Fintype.sum_unique, div_le_iff₀' (Nat.cast_pos.2 Module.finrank_pos)]
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_le (α := ℝ)).2 l1]) (Nat.cast_nonneg _))
  · obtain ⟨q, -, -, rfl⟩ := aux_sym_6603 x (aux_sym_8505 h (aux_le_lem_9898 10 b))
    exact (Polynomial.aeval_algHom_apply (s : ℂ →+* ℂ).toRatAlgHom ζ q).symm.trans (congrArg (Polynomial.aeval · q) e)
  have c2 : Fintype.card (S.κ ⊕ S'.κ) ≤ A 1 b := aux_le_lem_2368 B (by rw [Fintype.card_sum]; exact Le.add (Le.aux_decl_256 c) (Le.aux_decl_256 c'))
  have id := ((aux_sym_407 Unit _ (A 1 b) _ () (aux_sym_10729 1) (Nat.zero_le _) c2 (complex_lem_141 aux_sym_7769 (aux_le_lem_9898 1 b) (le_trans (by norm_num) (aux_sym_10729 1)))).2 _
    (Or.inl rfl)).2 (·.elim)
  rw [aux_eq_lem_6854] at id
  have key : ∀ f : MvPolynomial (S.κ ⊕ S'.κ) ℂ, (∀ q q' y y', aux_sym_3505.R q q' → aux_sym_5591 (S.θ q) y → aux_sym_5591 (S'.θ q') y' →
      eval (Sum.elim y y') f = 0) → eval (Sum.elim x x') f = 0 := fun f h => by
    refine (id.le.trans (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker (eval (Sum.elim x x'))) fun w ⟨q, q', r, a, a'⟩ =>
      (congrArg (eval · f) (Sum.elim_comp_inl_inr w).symm).trans (h q q' _ _ r a a')
    rintro g ⟨g1, g2, aux_sym_8244⟩
    choose q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun m => aux_sym_6603 _ (aux_sym_8244 m)
    choose k aux_sym_5336 aux_sym_5555 using fun m i => aux_sym_138 aux_sym_1298 (aux_sym_1492 m i)
    obtain ⟨F, f1, f2⟩ := lift ζ (g2.trans aux_sym_1247) k d.factorial aux_sym_5336 fun m => by
      rw [← aux_sym_4257, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (aux_sym_1323 m)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [aux_sym_5555, Rat.smul_def, mul_assoc]
    have aux_sym_6713 : eval (Sum.elim u u') g = 0 := g1 _ ⟨p, p', r, a, a'⟩
    have D : ∀ {j}, Le j d d := Le.aux_decl_256 le_rfl
    have := hf F (fun t ρ r1 r2 => (f1 t ρ r1 r2).trans (mul_le_mul (by
      exact_mod_cast ((aux_le_lem_2368 aux_sym_5701 (Le.mul (Le.aux_sym_224 (card_le_of_mvpoly_lem_16 (c2.trans ((aux_le_lem_6523 (by norm_num) b).trans aux_sym_1247)) (g2.trans aux_sym_1247))
        (Le.pow (Le.add D Le.aux_sym_373) (Le.add D Le.aux_sym_373))) (Le.mul (Le.add D Le.aux_sym_373) (Le.mul (Le.aux_lem_357 D) D)))).trans aux_sym_2187).trans
        Nat.lt_two_pow_self.le) (pow_le_pow_right₀ r1 ((aux_le_lem_2368 aux_sym_5701 (Le.add D D)).trans aux_sym_2187)) (by positivity) (by positivity)))
      (by rw [f2, aux_sym_6713, mul_zero])
    rw [f2] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 d.factorial_ne_zero)
  obtain ⟨T, t1, t2⟩ := aux_sym_4418 S (aux_sym_3505.mem _ _ r).1 a n fun P h => (eval_rename Sum.inl (Sum.elim x x') P).symm.trans
    (key _ fun q q' y y' r a _ => (eval_rename _ _ _).trans (h q (aux_sym_3505.mem _ _ r).1 y a))
  obtain ⟨T', aux_sym_9222, aux_sym_8421⟩ := aux_sym_4418 S' (aux_sym_3505.mem _ _ r).2.1 a' n' fun P h => (eval_rename Sum.inr (Sum.elim x x') P).symm.trans
    (key _ fun q q' y y' r _ a => (eval_rename _ _ _).trans (h q' (aux_sym_3505.mem _ _ r).2.1 y' a))
  obtain ⟨𝓡, -, cl⟩ := aux_sym_3505.cl
  refine ⟨T, T', ?_, t2, aux_sym_8421⟩
  obtain ⟨s, s0, rfl⟩ := t2
  obtain ⟨s', s1, rfl⟩ := aux_sym_8421
  refine (cl T t1 T' aux_sym_9222 s s' s0 s1).1 fun f m => key f ?_
  rintro q q' _ _ r ⟨t, t0, rfl⟩ ⟨t', t1, rfl⟩
  exact (cl q (aux_sym_3505.mem _ _ r).1 q' (aux_sym_3505.mem _ _ r).2.1 t t' t0 t1).2 r f m
end AuxNs5875.AuxNs1620
