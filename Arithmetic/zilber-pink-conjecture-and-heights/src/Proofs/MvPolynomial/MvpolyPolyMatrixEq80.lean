import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq43
import Proofs.MvPolynomial.MvpolyPolyComplex29
import Proofs.MvPolynomial.MvpolyMatrixDet203

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs6331
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_4729.K MvPolynomial Matrix aux_sym_6671.W.AuxNs3346 aux_sym_6671.aux_sym_7188.A aux_sym_6671.aux_sym_7188.K aux_sym_6671.aux_sym_10278.AuxNs3009 aux_sym_6671.aux_sym_10665.P
open W (Int AuxNs292 aux_decl_190)
open aux_sym_10278.AuxNs5612 (aux_iff_lem_1079)
variable {D : AuxStruct54} {M w r j h Δ N δ : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} {f : aux_sym_3583 D.n ℝ → ℂ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ}
  {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ}
theorem aux_lem_24323 (aux_sym_10261 : auxDef_369) (m0 : 0 < M) (aux_sym_9946 : 3 ∣ M) (hf : D.AuxStruct153 M 0 f) : ∃ c, ∀ y ∈ D.X, f y = c := by
  obtain ⟨_, θ, _, b⟩ := aux_sym_10261 D M m0 aux_sym_9946
  obtain ⟨k, -, hk⟩ := b.full
  obtain ⟨P, p, e⟩ := (hk 0 f).1 hf
  exact ⟨_, fun y m => by rw [e y m, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 p.totalDegree_le), eval_C]⟩
theorem aux_sym_4537 {k : ℕ} (aux_sym_9439 : ∀ n (f : _ → Fin n → ℂ), (∀ i, D.AuxStruct153 M k (f · i)) → aux_sym_7591 D f → n ≤ N) : ∃ n ≤ N, (∃ η : _ → Fin n → ℂ,
    (∀ i, D.AuxStruct153 M k (η · i)) ∧ aux_sym_7591 D η) ∧ ∀ η : _ → Fin n → ℂ, (∀ i, D.AuxStruct153 M k (η · i)) → aux_sym_7591 D η → ∀ f, D.AuxStruct153 M k f →
      ∃ c : Fin n → ℂ, ∀ y ∈ D.X, f y = ∑ i, c i * η y i := by
  classical
  let P := fun n => ∃ η : _ → Fin n → ℂ, (∀ i, D.AuxStruct153 M k (η · i)) ∧ aux_sym_7591 D η
  refine ⟨_, Nat.findGreatest_le (P := P) N, Nat.findGreatest_spec (P := P) N.zero_le ⟨fun _ => 0, (·.elim0), linearIndependent_empty_type⟩,
    fun η a b f hf => ?_⟩
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := fun i (y : D.X) => η y i) (x := fun y => f y)).1 (by_contra fun n => by
    have p : P (_ + 1) := ⟨fun y => Fin.cons (f y) (η y), fun i => by cases i using Fin.cases; exacts [hf, a _], by
      unfold aux_sym_7591
      convert LinearIndependent.finCons b n using 1
      funext i
      cases i using Fin.cases <;> rfl⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (p.elim fun g u => aux_sym_9439 _ g u.1 u.2) p)
  exact ⟨c, fun y m => by simpa using (congrFun e ⟨y, m⟩).symm⟩
theorem aux_sym_4890.wt (S : aux_sym_4890 D M w z) (aux_sym_10261 : auxDef_369) {n : ℕ} {η : _ → Fin n → ℂ} (h0 : 0 < h) (a : ∀ i, D.AuxStruct153 M (w * h) (η · i))
    (b : ∀ f, D.AuxStruct153 M (w * h) f → ∃ c : Fin n → ℂ, ∀ y ∈ D.X, f y = ∑ i, c i * η y i)
    (dec : ∀ j f, D.AuxStruct153 M (w * j) f → ∃ (m : ℕ) (d : Fin m → ℕ) (c : Fin m → MvPolynomial (Fin r) ℂ) (φ : Fin m → _ → ℂ),
      (∀ t, d t ≤ h ∧ (c t).IsHomogeneous (j - d t) ∧ D.AuxStruct153 M (w * d t) (φ t)) ∧ ∀ y ∈ D.X, f y = ∑ t, eval (z y) (c t) * φ t y) :
    AuxStruct23.aux_sym_7418 D M η (w * h) := by
  have p1 : ∀ f, D.AuxStruct153 M (w * h) f → ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous 1 ∧ ∀ y ∈ D.X, f y = eval (η y) P := fun f hf =>
    (b f hf).elim fun c e => ⟨_, of_complex_lem_971 (fun p : Unit × _ => c p.2) (), fun y m => (e y m).trans (eval_eq_of_complex_lem_11 (fun p : Unit × _ => c p.2) (η y) ()).symm⟩
  have k : ∀ d ≤ h, ∀ φ, D.AuxStruct153 M (w * d) φ → ∀ i (c : MvPolynomial (Fin r) ℂ), c.IsHomogeneous (h - d + h * i) →
      ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (i + 1) ∧ ∀ y ∈ D.X, eval (z y) c * φ y = eval (η y) P := fun d l φ q i => by
    induction i with
    | zero => exact fun c u => p1 _ (by simpa only [← mul_add, mul_zero, add_zero, Nat.sub_add_cancel l] using aux_lem_6664 (S.ev u) q)
    | succ i ih =>
      intro c u
      rw [← mem_homogeneousSubmodule, mul_add_one, ← add_assoc, ← homogeneousSubmodule_one_pow, pow_add, homogeneousSubmodule_one_pow,
        homogeneousSubmodule_one_pow] at u
      refine Submodule.mul_induction_on (C := fun c => ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (i + 1 + 1) ∧
        ∀ y ∈ D.X, eval (z y) c * φ y = eval (η y) P) u (fun c u c' u' => ?_) fun c c' ⟨P, u, v⟩ ⟨P', u', v'⟩ =>
          ⟨_, u.add u', fun y m => by rw [map_add, add_mul, v y m, v' y m, map_add]⟩
      obtain ⟨⟨P, u, v⟩, P', u', v'⟩ := And.intro (ih c u) (p1 _ (S.ev u'))
      exact ⟨_, u.mul u', fun y m => by rw [map_mul, mul_right_comm, v y m, map_mul, ← v' y m]⟩
  refine ⟨Nat.mul_pos S.aux_sym_6643 h0, fun j f => ⟨fun hf => ?_, fun ⟨P, p, e⟩ => aux_lem_7548 (eval_of_mvpoly_complex_lem (wt := 1) (by simpa using a) p) e⟩⟩
  obtain _ | j := j
  · exact (aux_lem_24323 aux_sym_10261 S.m0 S.aux_sym_9946 hf).elim fun c e => ⟨C c, isHomogeneous_C _ c, fun y m => (e y m).trans (eval_C c).symm⟩
  obtain ⟨m, d, c, φ, e1, e2⟩ := dec _ f (mul_assoc w h _ ▸ hf)
  choose P u v using fun t => k _ (e1 t).1 _ (e1 t).2.2 j _ (by
    convert (e1 t).2.1 using 1
    have := (e1 t).1
    rw [mul_add_one]; omega)
  exact ⟨_, IsHomogeneous.sum Finset.univ P _ fun t _ => u t, fun y m => by simp only [e2 y m, v _ y m, map_sum]⟩
variable (c : AuxStruct245 D β cd)
include c
theorem aux_sym_4890.aux_decl_124 (S : aux_sym_4890 D M w z) {A₀ : Matrix (Fin (aux_decl_190 D + 1)) (Fin r) ℂ} (ind : AuxNs292 D.X fun y => A₀ *ᵥ z y)
    (it : ∀ k f, D.AuxStruct153 M (w * k) f → Int D.X Set.univ k f fun y => A₀ *ᵥ z y) (hf : D.AuxStruct153 M (w * j) f)
    (dg : AuxNs6552 D.X (aux_sym_8840 j) (fun y o => o.elim (f y) (z y)) (aux_decl_190 D) Δ) : ∃ n ≤ Δ * (aux_decl_190 D + 1) ^ aux_decl_190 D, ∃ p : ℕ → MvPolynomial (Fin r) ℂ,
      (∀ i, (p i).IsHomogeneous ((n - i) * j)) ∧ ∀ y ∈ D.X, f y ^ n + ∑ i : Fin n, eval (z y) (p i) * f y ^ (i : ℕ) = 0 := by
  have aux_sym_4960 := S.aux_sym_4960 hf
  have := c.aux_sym_94 aux_sym_4960.aux_sym_4243
  let g : Fin (aux_decl_190 D + 1) → MvPolynomial (Option (Fin r)) ℂ := fun o => ∑ i, C (A₀ o i) * X (some i)
  have g1 : ∀ o, IsWeightedHomogeneous (aux_sym_8840 j) (g o) 1 := fun o => IsWeightedHomogeneous.sum _ _ _ fun i _ =>
    (isWeightedHomogeneous_C _ _).mul (isWeightedHomogeneous_X ℂ _ (some i))
  have g2 : (fun y o => eval (fun o : Option _ => o.elim (f y) (z y)) (g o)) = fun y => A₀ *ᵥ z y := by
    funext y o; simp [g, mulVec, dotProduct]
  obtain ⟨-, n, n1, H, aux_sym_1403, aux_sym_3308⟩ := aux_decl_78 dg _ ((aux_iff_lem_877 g1).2 (g2 ▸ ind)) j (fun o => o.elim (X none) g)
    (fun o => by cases o; exacts [isWeightedHomogeneous_X ℂ _ none, g1 _]) fun T t s => gen T fun o =>
      aux_lem_29077 (a := 1) (k := aux_sym_8840 j o) g1 ((one_mul (aux_sym_8840 j o)).symm ▸ isWeightedHomogeneous_X ℂ _ o) (by
        rw [g2]; simpa only [eval_X] using it _ _ (aux_sym_4960.aux_sym_4243 o)) t s
  refine ⟨n, n1, fun i => aeval (L fun p => A₀ p.1 p.2) ((optionEquivLeft ℂ _ H).coeff i), fun i => aeval_of_mvpoly_complex_lem_5 _ (aux_sym_1403.co i), fun y m => ?_⟩
  have := (aux_lem_33271 H _).trans ((aeval_eq_lem_122 _ _ H).symm.trans (aux_iff_lem_883.1 ((aux_sym_3308 H).2 dvd_rfl) (fun o : Option _ => o.elim (f y) (z y)) ⟨y, m, 1, by simp⟩))
  rw [aux_sym_251, Polynomial.eval_map, aux_sym_1403.mon.as_sum, aux_sym_1403.deg, show _ ∘ some = _ from congrFun g2 y, Finset.sum_range] at this
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Option.elim, eval_X] at this
  simp only [aeval_eval_eq_of_mvpoly_lem_8]
  exact this
theorem aux_sym_23 {g : aux_sym_3583 D.n ℝ → ℂ} (a : D.aux_sym_8435 f) (b : D.aux_sym_8435 g) (n : ∃ y ∈ D.X, g y ≠ 0) (e : ∀ y ∈ D.X, g y ≠ 0 → f y = 0) : ∀ y ∈ D.X, f y = 0 := by
  exact (c.aux_sym_10829 a b fun y m => mul_eq_zero.2 (or_iff_not_imp_right.2 (e y m))).resolve_right fun k => n.elim fun y m => m.2 (k y m.1)
theorem aux_sym_4890.aux_sym_10954 (S : aux_sym_4890 D M w z) (cn : aux_sym_10665.auxDef_10560) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (aux_sym_4077 : aux_sym_6529.auxDef_9049) (aux_sym_10261 : auxDef_369) (f1 : aux_sym_6529.matrixComplexNormDef_4) {F : ℕ → ℕ} (g : AuxStruct114 F) {B m : ℕ}
    (Q : aux_sym_2117 F D B) (aux_sym_8287 : M ≤ B) (m0 : 0 < m) (m1 : m ≤ B) (aux_sym_3055 : w ≤ F^[4] B) (r1 : r ≤ F^[4] B) (va : Val F^[9] D B z) :
    ∃ (w r : ℕ) (η : _ → Fin r → ℂ), m ∣ w ∧ w + r ≤ aux_sym_8270 F B ∧ aux_decl_960 D M w η ∧ Val (aux_sym_8270 F) D B η := by
  classical
  have aux_sym_8675 := Q.sd.1
  have up : ∀ j B', B ≤ B' → B ≤ F^[j] B' := fun j B' b => b.trans (aux_lem_14776 g j.zero_le B')
  have : aux_sym_2733 (aux_sym_6872 g aux_sym_8675) w 4 := ⟨aux_sym_3055⟩
  have : aux_sym_2733 (aux_sym_6872 g aux_sym_8675) M 0 := ⟨aux_sym_8287⟩
  have : aux_sym_2733 (aux_sym_6872 g aux_sym_8675) m 0 := ⟨m1⟩
  have : aux_sym_2733 (aux_sym_6872 g aux_sym_8675) D.n 0 := ⟨Q.sd.2.1.1⟩
  have : aux_sym_2733 (aux_sym_6872 g aux_sym_8675) (aux_decl_190 D) 0 := ⟨aux_sym_6529.AuxNs5161.aux_le_lem_2449.trans Q.sd.2.1.1⟩
  have : aux_sym_2733 (aux_sym_6872 g aux_sym_8675) (F (F^[2] B)) 3 := ⟨le_rfl⟩
  have aux_sym_3872 := aux_sym_6529.AuxNs5161.aux_sym_5190 (D := D) S.m0 S.aux_sym_9946
  have aux_sym_9439 := fun k n (f : _ → Fin n → ℂ) (a : ∀ i, D.AuxStruct153 M k (f · i)) =>
    Q.dim _ (up 2 B le_rfl) _ k n f (aux_lem_5725 aux_sym_3872 (aux_sym_5 (aux_sym_6872 g aux_sym_8675) _ 2)) fun i => aux_iff_lem_1079.2 (a i)
  have dg : ∀ (σ : Type) wt (u : _ → σ → ℂ), (∀ o, D.AuxStruct153 M (w * wt o) (u · o)) → AuxNs6552 D.X wt u (aux_decl_190 D) (F (F^[2] B) * w ^ aux_decl_190 D) :=
    fun σ wt u a j n P p q => (aux_sym_9439 _ n (fun y i => eval (u y) (P i)) (fun i => eval_of_mvpoly_complex_lem a (p i)) q).trans (by
      rw [mul_assoc, ← mul_pow, mul_add_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left S.aux_sym_6643 _) _))
  obtain ⟨A₀, ind, it⟩ := f1 D M w r z S.m0 S.aux_sym_9946 S.aux_sym_6643 S.aux_sym_4243 S.aux_sym_2926
  replace it := fun k f (a : D.AuxStruct153 M (w * k) f) => it _ _ k f aux_sym_3872 (aux_iff_lem_1079.2 a)
  obtain ⟨δ, 𝒟, h_step_52365, d1, d0, nm⟩ := AuxStruct196.aux_lem_31794 _ _ _ _ D.X z (fun j j' P P' a b e => c.aux_sym_10829 (S.ev a).1.1 (S.ev b).1.1 fun y m =>
    (map_mul _ _ _).symm.trans (e y m)) (dg _ 1 z (by simpa using S.aux_sym_4243)) ⟨A₀, ind⟩
  have eq := fun j f (a : D.AuxStruct153 M (w * j) f) => S.aux_decl_124 c ind it a (dg _ _ _ (S.aux_sym_4960 a).aux_sym_4243)
  have aux_sym_9923 : aux_sym_2733 (aux_sym_6872 g aux_sym_8675) (F (F^[2] B) * w ^ aux_decl_190 D * (aux_decl_190 D + 1) ^ aux_decl_190 D) 7 := ⟨aux_sym_5 _ _ 7⟩
  beta_reduce at nm
  generalize F (F^[2] B) * w ^ aux_decl_190 D * (aux_decl_190 D + 1) ^ aux_decl_190 D = n₀ at aux_sym_9923 eq nm h_step_52365
  have h_step_132 : aux_sym_2733 (aux_sym_6872 g aux_sym_8675) ((ack 5)^[8] (n₀ + aux_decl_190 D + 16)) 10 := ⟨((ack_mono_right 6).le_iterate_of_le (fun y => ack_mono_left y
    (by omega : 5 ≤ 6)) 8 _).trans ((aux_le_lem_6523 (by omega : 8 ≤ 9) _).trans ((g.le _).trans ((g.mono (aux_sym_5 (aux_sym_6872 g aux_sym_8675) _ 9)).trans ((aux_sym_6872 g aux_sym_8675).aux_decl_289 9).ge)))⟩
  generalize (ack 5)^[8] (n₀ + aux_decl_190 D + 16) = N₀ at h_step_132 nm
  obtain ⟨h, hh⟩ : ∃ h, h = m * (N₀ + 1) := ⟨_, rfl⟩
  have h1 : N₀ < h := hh ▸ Nat.le_mul_of_pos_left _ m0
  have : aux_sym_2733 (aux_sym_6872 g aux_sym_8675) h 12 := ⟨hh ▸ aux_sym_5 _ _ 12⟩
  have dec : ∀ j f, D.AuxStruct153 M (w * j) f → (∃ (m : ℕ) (d : Fin m → ℕ) (c : Fin m → MvPolynomial (Fin r) ℂ) (φ : Fin m → _ → ℂ),
      (∀ t, d t ≤ h ∧ (c t).IsHomogeneous (j - d t) ∧ D.AuxStruct153 M (w * d t) (φ t)) ∧ ∀ y ∈ D.X, f y = ∑ t, eval (z y) (c t) * φ t y) ∧
      ∃ R : MvPolynomial (Fin r) ℂ, R.IsHomogeneous (δ + j) ∧ ∀ y ∈ D.X, eval (z y) R = f y * eval (z y) 𝒟 := fun j f a => by
    obtain ⟨i, P, P', p1, p2, aux_sym_838, aux_sym_2364⟩ := S.aux_sym_5256 c aux_sym_10261 (fun k f a => of_matrix_complex_lem_65 (it k f a)) a
    obtain ⟨m, d, e, R, e1, e2⟩ := nm j f i P P' (of_matrix_complex_lem_65 (it j f a)) p1 p2 aux_sym_838 aux_sym_2364
    choose φ aux_sym_7858 aux_sym_755 using fun t => S.aux_sym_7649 c cn h_step_5116 aux_sym_4077 (e1 t).2.2.2.1 d1 d0 (e1 t).2.2.2.2
    have aux_sym_6595 : D.aux_sym_8435 fun y => f y - ∑ t, eval (z y) (e t) * φ t y := (aux_decl_241 D).sub_mem a.1.1
      (aux_sym_5526 _ fun t => (aux_lem_6664 (S.ev (e1 t).2.2.1) (aux_sym_7858 t)).1).1
    have aux_sym_8197 := fun y m => sub_eq_zero.1 (aux_sym_23 c aux_sym_6595 (S.ev d1).1.1 d0 (fun y m n => (mul_eq_zero.1 (aux_sym_23 c ((aux_decl_241 D).mul_mem aux_sym_6595 (S.ev d1).1.1)
      (S.ev p2).1.1 aux_sym_838 (fun y m n => by
        simp only [Pi.mul_apply, sub_mul, e2 y m n, Finset.sum_mul, aux_sym_755 _ y m, mul_assoc, sub_self]) y m)).resolve_right n) y m)
    refine ⟨⟨m, d, e, φ, fun t => ⟨(e1 t).1.trans h1.le, (e1 t).2.2.1, aux_sym_7858 t⟩, aux_sym_8197⟩, ∑ t, e t * R t, IsHomogeneous.sum _ _ _ fun t _ => ?_,
      fun y m => by simp only [map_sum, map_mul, aux_sym_8197 y m, Finset.sum_mul, aux_sym_755 _ y m, mul_assoc]⟩
    convert (e1 t).2.2.1.mul (e1 t).2.2.2.1 using 1
    have := (e1 t).2.1
    omega
  obtain ⟨r₀, r2, ⟨h_step_565, a1, a2⟩, sp⟩ := aux_sym_4537 (aux_sym_9439 (w * h))
  have : aux_sym_2733 (aux_sym_6872 g aux_sym_8675) r₀ 16 := ⟨r2.trans (aux_sym_5 _ _ 16)⟩
  choose n n1 p p1 p2 using fun t => eq h _ (a1 t)
  choose R aux_sym_6736 aux_sym_7689 using fun t => (dec h _ (a1 t)).2
  obtain ⟨N, hN⟩ : ∃ N, N = (n₀ + h + 1) * (n₀ + 1) := ⟨_, rfl⟩
  have : aux_sym_2733 (aux_sym_6872 g aux_sym_8675) N 15 := ⟨hN ▸ aux_sym_5 _ _ 15⟩
  have aux_sym_10678 : ∀ t, (δ + h) * n t + (δ + h) + n t < N := fun t => by
    nlinarith [Nat.mul_le_mul (Nat.add_le_add_right h_step_52365 h) (n1 t), n1 t]
  have N2 : δ + h < N := by nlinarith [Nat.zero_le ((n₀ + h + 1) * n₀)]
  have l : ∀ t, n t ≤ N := fun t => by have := aux_sym_10678 t; omega
  obtain ⟨u₁, u1⟩ := complex_eq_of_mvpoly_lem (N := N) d1 (by omega)
  choose aux_sym_2424 aux_sym_8753 using fun t => complex_eq_of_mvpoly_lem (aux_sym_6736 t) N2
  choose u₃ aux_sym_10939 using fun t (i : Fin N) => complex_eq_of_mvpoly_lem (N := N) (p1 t i) (by
    nlinarith [aux_sym_10678 t, Nat.mul_le_mul_right h (Nat.sub_le (n t) i), Nat.zero_le (δ * n t)])
  choose s s0 s1 using fun y : {y // aux_sym_1951 D (F (F^[16] B)) y} => (va _ ((up 16 B le_rfl).trans (aux_sym_10656 g _)) y y.2).2
  have aux_sym_9445 : ∀ j ≤ N, ∀ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j → ((∀ y : D.X, eval (z y) P = 0) ↔ ∀ y, eval (s y • z y) P = 0) :=
    fun j l P a => ⟨fun e y => by rw [aux_eq_lem_10476 a, e ⟨y, y.2.1.1⟩, mul_zero], fun e y => Q.aux_sym_4091 _ (up 16 B le_rfl) _ _
      ((Nat.mul_le_mul_left w l).trans (aux_sym_5 (aux_sym_6872 g aux_sym_8675) _ 16)) _ (aux_lem_5725 aux_sym_3872 (aux_sym_5 (aux_sym_6872 g aux_sym_8675) _ 16)) (aux_iff_lem_1079.2 (S.ev a)) (fun y m =>
        (mul_eq_zero.1 ((aux_eq_lem_10476 a _ _).symm.trans (e ⟨y, m⟩))).resolve_left (pow_ne_zero _ (s0 _))) y y.2⟩
  have t1 := fun t => (le_of_add_le_left (le_of_add_le_left (aux_sym_10678 t).le))
  obtain ⟨⟨v₁, v₂, v₃⟩, v1, v2⟩ := (aux_sym_2157.aux_sym_79 (l := l) (x := fun y : D.X => z y) (p := (u₁, aux_sym_2424, u₃)) ⟨fun e => d0.elim fun y m => m.2 (u1 ▸ e ⟨y, m.1⟩),
    fun a e => funext (Fintype.linearIndependent_iff.1 a2 a (funext fun y => by
      simpa using aux_sym_23 c (sum_of_finset_lem_4 Finset.univ fun t _ => of_complex_lem_757 (a t) (a1 t)).1.1 (S.ev d1).1.1 d0 (fun y m n => mul_right_cancel₀ n (by
        simpa only [aux_sym_8753, aux_sym_7689 _ y m, Finset.sum_mul, mul_assoc, zero_mul] using e ⟨y, m⟩)) y y.2)), fun t y => by
      rw [← zero_mul (eval (z y) 𝒟 ^ n t), ← p2 t y y.2, add_mul, Finset.sum_mul]
      simp only [u1, aux_sym_8753, aux_sym_7689 _ _ y.2, mul_pow]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [show aux_sym_41 ((n t - i) * h) _ = p t i from aux_sym_10939 t (i.castLE (l t)), ← pow_mul_pow_sub (eval (z y) 𝒟) i.2.le]
      ring⟩ t1 N2.le aux_sym_9445).aux_sym_7314 (R := F^[26] B) ((aux_sym_6872 g aux_sym_8675).aux_sym_8675 26) ((Fintype.card_fin r).le.trans (r1.trans (aux_lem_14776 g (by omega) B)))
    (aux_sym_5 (aux_sym_6872 g aux_sym_8675) _ 26) (aux_sym_5 (aux_sym_6872 g aux_sym_8675) _ 26) fun y i => s1 y i.1
  obtain ⟨v3, aux_sym_5719, aux_sym_3314⟩ := v1.aux_sym_79 (x' := fun y : D.X => z y) t1 N2.le fun j l P a => (aux_sym_9445 j l P a).symm
  replace v3 : ∃ y ∈ D.X, eval (z y) (aux_sym_41 δ v₁) ≠ 0 := by simpa using v3
  have v6 : ∀ t, ∀ y ∈ D.X, ∀ τ, eval (z y) (aux_sym_41 δ v₁) ≠ 0 → eval (z y) (aux_sym_41 (δ + h) (v₂ t)) = τ * eval (z y) (aux_sym_41 δ v₁) →
      τ ^ n t + ∑ i : Fin (n t), eval (z y) (aux_sym_41 ((n t - i) * h) (v₃ t (i.castLE (l t)))) * τ ^ (i : ℕ) = 0 := fun t y m τ a e => by
    refine mul_right_cancel₀ (pow_ne_zero (n t) a) ?_
    rw [zero_mul, ← aux_sym_3314 t ⟨y, m⟩, add_mul, Finset.sum_mul]
    simp only [e, mul_pow]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← pow_mul_pow_sub (eval (z y) (aux_sym_41 δ v₁)) i.2.le]
    ring
  choose η aux_sym_8407 aux_sym_6691 using fun t => S.aux_sym_7649 c cn h_step_5116 aux_sym_4077 (of_complex_lem_49 _ (v₂ t)) (of_complex_lem_49 _ v₁) v3 (aux_lem_4247 (fun i => of_complex_lem_49 _ _) fun y m =>
    v6 t y m.1 _ m.2 (div_mul_cancel₀ _ m.2).symm)
  have aux_sym_5404 : aux_sym_7591 D fun y t => η t y := Fintype.linearIndependent_iff.2 fun a e => congrFun (aux_sym_5719 a fun y => by
    simpa [aux_sym_6691 _ _ y.2, ← mul_assoc, ← Finset.sum_mul] using Or.inl (by simpa using congrFun e y))
  have aux_sym_9087 := sp _ aux_sym_8407 aux_sym_5404
  refine ⟨w * h, r₀, fun y t => η t y, (hh ▸ dvd_mul_right m _ : m ∣ h).mul_left w, aux_sym_5 (aux_sym_6872 g aux_sym_8675) _ 99,
    ⟨aux_sym_5404, S.wt aux_sym_10261 (by omega) aux_sym_8407 aux_sym_9087 fun j f a => (dec j f a).1⟩, fun B' b y k => ?_⟩
  obtain ⟨z0, σ, h_step_6593, σ1⟩ := va B' b y k
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
  obtain ⟨a, e⟩ := aux_sym_9087 _ (mul_comm h w ▸ aux_sym_7250 (S.aux_sym_4243 i) h)
  have aux_sym_1403 : ∀ x j, x ≤ F^[j] B → j ≤ 33 → x ≤ F^[33] B' := fun x j a l => a.trans ((aux_mono_lem_10 g j b).trans (aux_lem_14776 g l B'))
  refine ⟨fun o => pow_ne_zero h hi (by simp [e y k.1.1, show ∀ t, η t y = 0 from congrFun o]), σ ^ h, pow_ne_zero h h_step_6593, fun t =>
    aux_lem_7231 (aux_sym_196 (c := fun i : Fin (n t) => v₃ t (i.castLE (l t))) (x := σ • z y) (e := fun i => (n t - i) * h) (le_trans aux_sym_8675 (up 33 B' b))
      ((Fintype.card_fin r).le.trans (aux_sym_1403 _ 4 r1 (by omega))) (aux_sym_1403 _ 15 (aux_sym_5 (aux_sym_6872 g aux_sym_8675) _ 15) (by omega))
      ((l t).trans (aux_sym_1403 _ 15 (aux_sym_5 (aux_sym_6872 g aux_sym_8675) _ 15) (by omega))) (fun q => aux_lem_7231 (v2 (.inr (.inr (t, q.1.castLE (l t), q.2))))
        (aux_sym_1403 _ 33 ((aux_le_lem_302 g 7 _).trans (Function.iterate_add_apply F 7 26 B).ge) le_rfl)) (fun q => aux_lem_7231 (σ1 q.1) (aux_lem_14776 g (by omega) B')) ?_)
      ((aux_le_lem_302 g 3 _).trans ((Function.iterate_add_apply F 3 33 B').ge.trans (aux_lem_14776 g (by omega) B')))⟩
  rw [← mul_zero ((σ ^ h) ^ n t), ← aux_sym_23 c ((aux_decl_241 D).add_mem (aux_sym_7250 (aux_sym_8407 t) (n t)).1.1 (aux_sym_5526 _ fun i => (aux_lem_6664 (S.ev (of_complex_lem_49 _ _))
    (aux_sym_7250 (aux_sym_8407 t) _)).1).1) (S.ev (of_complex_lem_49 δ v₁)).1.1 v3 (fun y m a => v6 t y m _ a (aux_sym_6691 t y m)) y k.1.1, Pi.add_apply, mul_add,
    Finset.mul_sum, mul_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [aux_eq_lem_10476 (of_complex_lem_49 _ _), mul_comm _ h, pow_mul, ← pow_sub_mul_pow (σ ^ h) i.2.le]
  ring
omit c in
theorem pull (aux_sym_10261 : auxDef_369) (aux_sym_1028 : aux_sym_7188.complexDef_243) (cn : aux_sym_10665.auxDef_10560) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (aux_sym_4077 : aux_sym_6529.auxDef_9049) (f1 : aux_sym_6529.matrixComplexNormDef_4) (aux_sym_3558 : complexNormDef_24) (aux_sym_7193 : auxDef_11857)
    {F : ℕ → ℕ} (g : AuxStruct114 F) : auxDef_1957 F := by
  intro D R Q s B b M m v m0 m1
  obtain ⟨β, hβ⟩ := (aux_sym_1028 D).1
  obtain ⟨cd, c⟩ := aux_sym_7188.K.ex aux_sym_1028 hβ
  obtain ⟨Γ, l, k, r, u, S⟩ := s B b M v
  obtain ⟨w, r, z, S, aux_sym_3055, r1, va⟩ := aux_decl_34 cn h_step_5116 aux_sym_3558 aux_sym_7193 g (aux_sym_9924 Q.sd b) v (Q.gen B b M v) l S
  exact S.aux_sym_10954 c cn h_step_5116 aux_sym_4077 aux_sym_10261 f1 g (Q.mono (fun _ => le_rfl) b) v.2.2 m0 m1 aux_sym_3055 r1 va
omit c in
theorem aux_sym_7193 (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) : auxDef_11857 := by
  exact fun _ _ _ _ _ => AuxNs2714.aux_lem_24160 lv aux_sym_10256 aux_sym_6849 aux_sym_1033

end aux_sym_4729.aux_sym_6445.AuxNs6331
