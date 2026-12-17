import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly160
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff18
import Proofs.MvPolynomial.MvpolyPolyIdeal47
import Proofs.MvPolynomial.MvpolySubmoduleComplexLe
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace AuxNs5875.aux_sym_10665
open MvPolynomial aux_sym_4729 aux_sym_4729.K aux_sym_4729.U.aux_sym_3755 Set
open aux_sym_3620 (AuxNs6792 AuxNs781 Le)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
open AuxNs893 (AuxNs2430 AuxNs473 aux_sym_6599 AuxNs6861)
open aux_sym_6671.AuxStruct23 (aux_eq_lem_10476)
variable {B B' κ κ' : Type} {X V W : Set B} {θ : B → κ → ℂ} {θ' : B → κ' → ℂ} {R : ℕ}
theorem aux_decl_167 {a x : κ → ℂ} {b y : κ' → ℂ} (h : aux_sym_5591 (fun k : κ × κ' => a k.1 * b k.2) fun k => x k.1 * y k.2)
    (n : (fun k : κ × κ' => a k.1 * b k.2) ≠ 0) : aux_sym_5591 a x ∧ aux_sym_5591 b y := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨k, n⟩ := Function.ne_iff.1 n
  obtain ⟨n1, aux_sym_6544⟩ := mul_ne_zero_iff.1 ((congrFun e k).trans_ne (mul_ne_zero s0 n))
  exact ⟨⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n)) aux_sym_6544, funext fun i =>
    (eq_div_of_mul_eq aux_sym_6544 (congrFun e (i, k.2))).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩,
    _, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n)) n1, funext fun i =>
      (eq_div_of_mul_eq n1 ((mul_comm _ _).trans (congrFun e (k.1, i)))).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩
variable [Fintype κ] [Fintype κ']
theorem lift (ζ : ℂ) {N d k : ℕ} {f : MvPolynomial κ ℂ} (h : f.totalDegree ≤ d) (w : f.IsHomogeneous k) (n : (κ →₀ ℕ) → ℕ → ℤ) (c : ℂ)
    (b : ∀ m i, |n m i| ≤ N) (e : ∀ m, c * f.coeff m = ∑ i ∈ Finset.range (d + 1), n m i * ζ ^ i) :
    ∃ F : MvPolynomial (Fin 1 ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k ∧
      aux_sym_4958 F (d + d) (f.support.card * ((d + 1) * N) : ℕ) ∧ ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = c * eval w f := by
  refine ⟨∑ m ∈ f.support, ∑ i ∈ Finset.range (d + 1), C (n m i) * (MvPolynomial.X (.inl 0) ^ i * ∏ k ∈ m.support, MvPolynomial.X (.inr k) ^ m k),
    .sum _ _ _ fun m u => .sum _ _ _ fun i _ => ?_, fun t ρ r1 r2 => ?_, fun w => ?_⟩
  · convert (isWeightedHomogeneous_C _ _).mul (((isWeightedHomogeneous_X ℤ _ _).pow i).mul
      (IsWeightedHomogeneous.prod m.support (fun k => MvPolynomial.X (Sum.inr k : Fin 1 ⊕ κ) ^ m k) (fun k => m k • 1)
        (w := Sum.elim (fun _ => 0) fun _ => 1) fun k _ => (isWeightedHomogeneous_X ℤ _ (Sum.inr k)).pow (m k)))
    rw [← w (mem_support_iff.1 u)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ ((d + 1) * N * ρ ^ (d + d)) fun m u => ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (N * ρ ^ (d + d)) fun i v => ?_)).trans (by simp [mul_assoc]))).trans (by simp [mul_assoc])
    have a : ‖∏ k ∈ m.support, t (.inr k) ^ m k‖ ≤ ρ ^ d := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun k => ρ ^ m k) (fun _ _ => norm_nonneg _) fun k _ => (norm_pow _ _).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ r1 ((le_totalDegree u).trans h)
    have a' : ‖t (.inl 0) ^ i‖ ≤ ρ ^ d := ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans
      (pow_le_pow_right₀ r1 (Nat.le_of_lt_succ (Finset.mem_range.1 v)))
    rw [norm_mul, norm_mul, pow_add, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast b m i) (mul_le_mul a' a (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast, Sum.elim_inl, Sum.elim_inr]
    rw [eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
attribute [local irreducible] aux_sym_4729.A
theorem aux_sym_10563 (aux_sym_1298 : ringHomComplexNormDef) (aux_sym_4696 : auxDef_9620) (b : aux_sym_6058 R) (c : Fintype.card κ ≤ R) : ∃ ζ : ℂ, aux_sym_6599 (fun _ : Fin 1 => ζ) (A 1 R) (A 1 R) ∧
    ∀ (f : MvPolynomial κ ℂ) k, AuxNs30 R f → f.IsHomogeneous k → ∃ F : MvPolynomial (Fin 1 ⊕ κ) ℤ, AuxNs2430 (A 1 (A 1 R)) {F} ∧
      ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = 0 ↔ eval w f = 0 := by
  obtain ⟨-, -, ζ, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603, h_step_14060⟩ := aux_sym_4696 R {z | aux_sym_1701 R z} b fun _ h => h
  have aux_sym_1247 := AuxNs924.aux_le_lem_2368 1 R
  have aux_sym_5701 : aux_sym_6058 (A 1 R) := b.trans aux_sym_1247
  generalize A 1 R = d at *
  have l1 := le_refl d
  refine ⟨ζ, ?_, fun g k ⟨g2, aux_sym_8244⟩ w => ?_⟩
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
  choose q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun m => aux_sym_6603 _ (aux_sym_8244 m)
  choose n aux_sym_5336 aux_sym_5555 using fun m i => AuxNs1620.aux_sym_138 aux_sym_1298 (aux_sym_1492 m i)
  obtain ⟨F, aux_sym_1305, f1, f2⟩ := lift ζ (g2.trans aux_sym_1247) w n d.factorial aux_sym_5336 fun m => by
    rw [← aux_sym_4257, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (aux_sym_1323 m)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [aux_sym_5555, Rat.smul_def, mul_assoc]
  have D : ∀ {j}, Le j d d := Le.aux_decl_256 le_rfl
  refine ⟨F, forall_eq.2 ⟨fun t ρ r1 r2 => (f1 t ρ r1 r2).trans (mul_le_mul (by
    exact_mod_cast (AuxNs1620.aux_le_lem_2368 aux_sym_5701 (Le.mul (Le.aux_sym_224 (AuxNs924.card_le_of_mvpoly_lem_16 (c.trans aux_sym_1247) (g2.trans aux_sym_1247))
      (Le.pow (Le.add D Le.aux_sym_373) (Le.add D Le.aux_sym_373))) (Le.mul (Le.add D Le.aux_sym_373) (Le.mul (Le.aux_lem_357 D) D)))).trans
      Nat.lt_two_pow_self.le) (pow_le_pow_right₀ r1 (AuxNs1620.aux_le_lem_2368 aux_sym_5701 (Le.add D D))) (by positivity) (by positivity)), k, aux_sym_1305⟩, fun w => ?_⟩
  rw [f2, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
theorem aux_sym_1048 (p1 : aux_sym_9078.aux_sym_3096.aux_sym_918) {r : ℕ} {𝒢 : Set (MvPolynomial (Fin 0 ⊕ κ) ℤ)} (h : AuxNs2430 r 𝒢) (l : 2 ^ r ≤ R) :
    ∃ T : Set (MvPolynomial κ ℂ), (∀ P ∈ T, AuxNs30 R P ∧ ∃ k, P.IsHomogeneous k) ∧ AuxNs473 X θ 𝒢 0 = {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0} := by
  refine ⟨(fun F => rename (Sum.elim Fin.elim0 id) (map (algebraMap ℤ ℂ) F)) '' 𝒢, forall_mem_image.2 fun F m => ⟨AuxNs924.of_mvpoly_lem_49 (by
    rintro (i | i) (i' | i') e; exacts [i.elim0, i.elim0, i'.elim0, congrArg _ e]) ⟨((Finset.sup_mono (support_map_subset _ F)).trans
      (p1 _ F _ _ (h F m).1).1).trans (Nat.lt_two_pow_self.le.trans l), fun μ => ?_⟩, (h F m).2.imp fun k i => ?_⟩,
    Set.ext fun p => and_congr_right' ((forall₂_congr fun F _ => ?_).trans forall_mem_image.symm)⟩
  · rw [coeff_map]
    exact AuxNs924.aux_lem_17504 (by exact_mod_cast ((p1 _ F _ _ (h F m).1).2 μ).trans (show (2 : ℝ) ^ r ≤ R by exact_mod_cast l)) (Nat.one_le_two_pow.trans l)
  · rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ κ → ℕ) = 1 from funext (Sum.rec (·.elim0) fun _ => rfl)] at i
    exact ((show F.IsHomogeneous k from i).map _).rename_isHomogeneous
  · rw [eval_rename, eval_map, aeval_def, show θ p ∘ Sum.elim Fin.elim0 id = Sum.elim (0 : Fin 0 → ℂ) (θ p) from funext (Sum.rec (·.elim0) fun _ => rfl)]

variable (aux_sym_3597 : auxDef_12621) (b : aux_sym_6058 R) (c : Fintype.card κ ≤ R) (c' : Fintype.card κ' ≤ R)
include aux_sym_3597 b c c'
theorem self (ε : κ' ≃ κ) (e : ∀ p i, θ' p i = θ p (ε i)) (g : aux_sym_7604 R fun x => ∃ p ∈ X, aux_sym_5591 (θ' p) x) : aux_sym_7604 (A 9 R) (complexDef_366 X θ θ) := by
  have := aux_sym_1728.aux_sym_10768 aux_sym_3597 b
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card κ) 0 := ⟨c⟩
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card κ') 0 := ⟨c'⟩
  generalize hS : (fun x => ∃ p ∈ X, aux_sym_5591 (θ' p) x) = S at g
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) g).comp
  have k : aux_sym_7604 ((aux_sym_10768 b).aux_sym_326 9) fun p : (κ → ℂ) × (κ → ℂ) => S (fun i => p.1 (ε i)) ∧ ∃ t : ℂ, ¬t = 0 ∧ ∀ i, p.2 i = t * p.1 i := aux_sym_10488 (aux_sym_10768 b) 9
  subst hS
  unfold A
  refine (congrArg (aux_sym_7604 _) (funext fun p => propext ⟨?_, fun ⟨⟨y, u, s, s0, o⟩, t, t0, o'⟩ => ?_⟩)).mpr k
  · rintro ⟨y, u, s, t, s0, t0, rfl⟩
    exact ⟨⟨y, u, s, s0, funext fun i => congrArg (s * ·) (e y i).symm⟩, t / s, div_ne_zero t0 s0, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
  · have : p.1 = s • θ y := funext fun i => by simpa [e] using congrFun o (ε.symm i)
    exact ⟨y, u, s, t * s, s0, mul_ne_zero t0 s0, Prod.ext this (funext fun i => by rw [o', this]; exact (mul_assoc _ _ _).symm)⟩
variable (aux_sym_407 : auxDef_9569) (g : aux_sym_7604 R (complexDef_366 X θ θ'))
include aux_sym_407 g
theorem aux_sym_9767 (v : AuxNs6792 X θ univ R V) (l : V ⊆ W) (h : ∀ q ∈ W, ∃ p ∈ V, aux_sym_5591 (θ' p) (θ' q)) {w ω : ℕ} (d : AuxNs6861 θ' w ω W) :
    AuxNs6861 θ' w (A 27 (A 9 R)) W := fun a => by
  have aux_sym_5791 := AuxNs924.aux_le_lem_2368 9 R
  by_cases z : Fintype.card κ' < Fintype.card (Fin (w + 2))
  · obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt a z
    exact ⟨.X i - .X i', sub_ne_zero.2 (X_injective.ne n), ⟨⟨1, (P.aux_sym_105 b (k := 1)).trans (aux_sym_5791.trans (AuxNs924.aux_le_lem_2368 27 _)), IsHomogeneous.sub
      (isHomogeneous_X ℂ i) (isHomogeneous_X ℂ i')⟩, fun _ => trivial⟩, fun p _ => by simp [e]⟩
  replace z := (not_lt.1 z).trans c'
  have k : aux_sym_7604 (A 9 R) fun p : (κ → ℂ) × (Fin (w + 2) → ℂ) => ∃ u : κ' → ℂ, complexDef_366 X θ θ' (p.1, u) ∧ ∀ i, p.2 i = u (a i) := by
    have := aux_sym_1728.aux_sym_10768 aux_sym_3597 b
    have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card κ) 0 := ⟨c⟩
    have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card κ') 0 := ⟨c'⟩
    have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card (Fin (w + 2))) 0 := ⟨z⟩
    have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) g).comp
    unfold A
    exact aux_sym_10488 (aux_sym_10768 b) 9
  have g' : aux_sym_7604 (A 9 R) (complexDef_366 X θ fun p => θ' p ∘ a) := by
    refine (congrArg (aux_sym_7604 _) (funext fun p => propext ⟨?_, fun ⟨u, ⟨y, m, s, t, s0, t0, o⟩, o'⟩ => ⟨y, m, s, t, s0, t0,
      Prod.ext (congrArg Prod.fst o :) (funext fun i => (o' i).trans (congrFun (congrArg Prod.snd o :) _))⟩⟩)).mpr k
    rintro ⟨y, m, s, t, s0, t0, rfl⟩
    exact ⟨_, ⟨y, m, s, t, s0, t0, rfl⟩, fun _ => rfl⟩
  obtain ⟨f, aux_sym_1305, ⟨⟨k, -, f1⟩, -⟩, f2⟩ := d a
  obtain ⟨x, n⟩ := U.aux_lem_19921 aux_sym_1305
  have := mt (fun h => eval_eq_zero_of_mvpoly_complex_lem_12 (x := x) (b.trans aux_sym_5791) (c.trans aux_sym_5791) (z.trans aux_sym_5791) aux_sym_407 aux_sym_3597 g' (v.imp fun _ u => ⟨fun P m => aux_lem_24547 (u.1 P m) aux_sym_5791, u.2⟩) h f1
    fun y m => f2 y (l m)) n
  simp only [not_forall] at this
  obtain ⟨P, p1, p2, aux_sym_838⟩ := this
  refine ⟨P, fun e => aux_sym_838 (by rw [e, map_zero]), p1, fun q m => ?_⟩
  obtain ⟨p, m', s, -, e⟩ := h q m
  obtain ⟨k, -, o⟩ := p1.1
  rw [e, show (s • θ' p) ∘ a = s • (θ' p ∘ a) from rfl, aux_eq_lem_10476 o, p2 p m', mul_zero]
theorem aux_sym_9863 (aux_sym_1298 : ringHomComplexNormDef) (aux_sym_4696 : auxDef_9620) {T : Set (MvPolynomial κ ℂ)} (t : ∀ P ∈ T, AuxNs30 R P ∧ ∃ k, P.IsHomogeneous k) {X' V' : Set B'} {Θ : B' → κ' → ℂ}
    (cl : aux_sym_9078.F.aux_sym_223 X' (aux_sym_4243 Θ) V') (h : ∀ w ∈ V', ∃ p ∈ {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0}, aux_sym_5591 (θ' p) (Θ w))
    (h' : ∀ p ∈ {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0}, ∃ w ∈ V', θ' p = Θ w) : ∃ (𝒢 : Set (MvPolynomial (Fin 1 ⊕ κ') ℤ)) (a : Fin 1 → ℂ),
      AuxNs2430 (A 20 R) 𝒢 ∧ aux_sym_6599 a (A 19 R) (A 19 R) ∧ V' = AuxNs473 X' Θ 𝒢 a := by
  have d : aux_sym_7604 R fun u : κ → ℂ => ∀ P ∈ T, eval u P = 0 := fun _ u _ u' e z P m => by
    have k : ∀ u : κ → ℂ, ev u (rename (·, ()) P) = eval u P := fun u => eval_rename _ _ _
    exact (k u').symm.trans (((e _ _ (AuxNs924.of_mvpoly_lem_49 (Prod.mk_left_injective ()) (t P m).1) (AuxNs924.mvpoly_lem_295 (AuxNs924.aux_sym_738 (aux_sym_4729.K.P.aux_sym_105 b)))).1
      ((k u).trans ((z P m).trans (eval_C _).symm))).trans (eval_C _))
  have k : aux_sym_7604 (A 9 R) fun p : Unit × (κ' → ℂ) => ∃ u : κ → ℂ, complexDef_366 X θ θ' (u, p.2) ∧ (fun u => ∀ P ∈ T, eval u P = 0) u := by
    have := aux_sym_1728.aux_sym_10768 aux_sym_3597 b
    have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card κ) 0 := ⟨c⟩
    have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card κ') 0 := ⟨c'⟩
    generalize (fun u : κ → ℂ => ∀ P ∈ T, eval u P = 0) = S at d
    have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) g).comp
    have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) d).comp
    unfold A
    exact aux_sym_10488 (aux_sym_10768 b) 9
  have id := ((aux_sym_407 Unit _ _ _ () (b.trans (AuxNs924.aux_le_lem_2368 9 R)) (Nat.zero_le _) (c'.trans (AuxNs924.aux_le_lem_2368 9 R)) k).2 _ (Or.inl rfl)).2 (·.elim)
  rw [AuxNs924.aux_eq_lem_6854] at id
  obtain ⟨ζ, aux_sym_7014, aux_sym_619⟩ := aux_sym_10563 aux_sym_1298 aux_sym_4696 (b.trans (AuxNs924.aux_le_lem_2368 (9 + 9) R)) (c'.trans (AuxNs924.aux_le_lem_2368 _ R))
  simp only [AuxNs924.aux_eq_lem_6854] at aux_sym_7014 aux_sym_619
  obtain ⟨U, u, e⟩ := cl
  refine ⟨{F | AuxNs2430 (A 20 R) {F} ∧ ∀ w ∈ V', aeval (Sum.elim (fun _ => ζ) (Θ w)) F = 0}, _, fun F m => m.1 F rfl, aux_sym_7014, Subset.antisymm
    (fun w m => ⟨(e.le m).1, fun F n => n.2 w m⟩) fun w m => e.ge ⟨m.1, fun f n => ?_⟩⟩
  obtain ⟨i, P, p, -, rfl⟩ := u n
  refine (id.le.trans (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker (eval (Θ w))) ?_
  · rintro f ⟨f1, f2, aux_sym_2616⟩
    refine (sum_homogeneousComponent f).subst (motive := (· ∈ RingHom.ker (eval (Θ w)))) (sum_mem fun i l => ?_)
    obtain ⟨F, a1, a2⟩ := aux_sym_619 _ i ⟨(homogeneousComponent_isHomogeneous i f).totalDegree_le.trans ((Finset.mem_range_succ_iff.1 l).trans f2), fun μ => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [aux_sym_2616 μ, AuxNs924.aux_sym_738 (AuxNs924.aux_lem_863 (aux_sym_2616 μ))]⟩ (homogeneousComponent_isHomogeneous i f)
    refine (a2 _).1 (m.2 F ⟨a1, fun y v => (a2 _).2 (eq_zero_of_mvpoly_lem_3 (fun s s0 => ?_) (Finset.mem_range.1 l))⟩)
    obtain ⟨p, q, s', s1, o⟩ := h y v
    exact f1 _ ⟨_, ⟨p, q.1, 1, s * s', one_ne_zero, mul_ne_zero s0 s1, Prod.ext (one_smul _ _).symm (by rw [o, smul_smul])⟩, q.2⟩
  · rintro x ⟨v, ⟨y, m, s, s', s0, -, o⟩, z⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj o
    obtain ⟨w', aux_sym_3055, aux_sym_2416⟩ := h' y ⟨m, fun P n => (t P n).2.elim fun k q =>
      (mul_eq_zero.1 ((aux_eq_lem_10476 q _ _).symm.trans (z P n))).resolve_left (pow_ne_zero _ s0)⟩
    exact (aux_eq_lem_10476 p _ _).trans (mul_eq_zero_of_right _ (aux_sym_2416 ▸ (e.le aux_sym_3055).2 _ n))
end AuxNs5875.aux_sym_10665
