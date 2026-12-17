import Proofs.MvPolynomial.MvpolySubgroupComplex8
import Proofs.MvPolynomial.MvpolyPolyIdeal46
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleMem5
import Proofs.Polynomial.PolyMatrixDet67
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff18
import Proofs.MvPolynomial.MvpolyAlgHomComplex10
import Proofs.General.AuxLemmas1470

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Q.H
open aux_sym_6671 MvPolynomial aux_sym_4729.K aux_sym_4729.aux_sym_6412 aux_sym_4729.B.aux_sym_6119 aux_sym_4729.B.aux_sym_7106 Set AuxNs4961
variable {D : AuxStruct54} {r N k j : ℕ} {θ : Fin r → aux_sym_2504 D.L D.y₀ → ℂ} {Γ : Subgroup (aux_sym_5527 D.n)} {η : ℂ}

theorem eval_of_mvpoly_complex_lem_6 (h : ∀ i, AuxNs2025 D.L D.y₀ Γ k (θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous j) :
    AuxNs2025 D.L D.y₀ Γ (k * j) fun B => eval (θ · B) P := by
  rw [show (fun B => eval (θ · B) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) * ∏ i, θ i ^ m i from funext fun B => by simp [eval_eq']]
  refine Finset.sum_induction _ _ (fun _ _ => aux_sym_7784) aux_sym_6420 fun m a => ?_
  have := aux_sym_2407 (k := 0) (f := fun _ => P.coeff m) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖P.coeff m‖ ^ 2,
    fun _ _ _ => by simp⟩ (prod_lem_54 Finset.univ fun i => aux_lem_16094 (h i) (m i))
  rwa [zero_add, ← Finset.mul_sum, ← Finsupp.degree_eq_sum, show m.degree = j from
    by_contra fun n => mem_support_iff.1 a (p.coeff_eq_zero n)] at this
theorem aux_lem_3444 {σ : Type} {P : MvPolynomial σ ℤ} (h : aux_sym_1601 k P) (l : k ≤ N) : aux_sym_1601 N P := ⟨h.1.trans l, fun m => (h.2 m).trans (Nat.cast_le.2 l)⟩
theorem aux_sym_3824 : AuxStruct114 aux_sym_10288 := ⟨fun _ _ h => J.aux_decl_43 20 (Nat.add_le_add_right h 9), fun R => (J.aux_le_lem_4610 6 9 R).trans (ack_mono_left _ (by decide))⟩
theorem aux_sym_6869 : aux_sym_6058 (aux_sym_10288 k) := le_trans (by decide) (J.aux_decl_751 (m := 19) (i := 3) (by decide) (by decide) _)
theorem aux_sym_7235 (h : k ≤ N) : A j k ≤ A j N := (J.aux_decl_43 6).iterate j h
attribute [local irreducible] A aux_sym_10288
theorem aux_sym_2347 (b : aux_sym_6058 N) {x x' : Fin r → ℂ} (e : Eqv auxDef_12410 N () x () x') {i : Fin r} (h : x i = 1) : x' i = 1 := by
  have := e (X (i, ())) (C 1) (aux_sym_10128 (le_trans (by decide) b) _) (AuxNs924.mvpoly_lem_295 (aux_sym_5021.aux_lem_14744 b))
  rw [ev, ev, ev, ev, eval_X, eval_X, eval_C, eval_C] at this
  exact this.1 h
theorem aux_sym_6659 (b : aux_sym_6058 N) (c : r + 1 ≤ N) (a : aux_sym_1701 N η) {P : MvPolynomial (Option (Fin r)) ℂ} (h : AuxNs30 N P) :
    ∃ Q, AuxNs30 (A 1 N) Q ∧ ∀ x, eval x Q = eval (fun o => o.elim η x) P := by
  have l : 1 ≤ N := le_trans (by decide) b
  have p1 : aux_sym_7951 ℂ N fun (x : Fin r → ℂ) (o : Option (Fin r)) => o.elim η x := by
    rintro ⟨_ | i, _⟩
    · refine ⟨C η, AuxNs924.mvpoly_lem_295 a, fun _ => ?_⟩
      rw [ev, eval_C]; rfl
    · refine ⟨X (i, ()), aux_sym_10128 l _, fun _ => ?_⟩
      rw [ev, eval_X]; rfl
  have p2 : aux_sym_7951 ℂ N fun v : Option (Fin r) → ℂ => eval v P := fun _ => by
    refine ⟨rename (fun i => (i, ())) P, aux_lem_27216 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h, fun v => ?_⟩
    exact (eval_rename (fun i => (i, ())) (fun p : Option (Fin r) × Unit => v p.1) P).symm
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := (AuxNs366.aux_sym_5331 ℂ _ _ N b (((aux_sym_4790 _).trans (Fintype.card_fin r)).trans_le (le_self_add.trans c))
    (((aux_sym_4790 _).trans (by simp)).trans_le c)).2.2.2.2.1 ℂ _ _ p1 p2 ()
  exact ⟨rename (Prod.fst : Fin r × Unit → Fin r) Q, aux_lem_27216 (aux_sym_151 l) (fun _ _ e => Prod.ext e rfl) aux_sym_1323, fun x =>
    (eval_rename (Prod.fst : Fin r × Unit → Fin r) x Q).trans (aux_sym_1492 x).symm⟩
theorem aux_sym_238 (b : aux_sym_6058 N) (c : r ≤ N) (a : aux_sym_1701 (A 2 N) η) {P : MvPolynomial (Option (Fin r)) ℤ} (h : aux_sym_1601 N P) :
    ∃ Q, AuxNs30 (A 3 N) Q ∧ ∀ x, eval x Q = aeval (fun o => o.elim η x) P :=
  (aux_sym_6659 (aux_sym_7269 b) (AuxNs4961.ad (j := 1) b (aux_sym_151 c) (aux_sym_2745 b (by decide))) a (of_mvpoly_lem_194 (AuxNs6332.AuxNs5707.alg_hom_complex_of_mvpoly_lem_4 b h) (aux_sym_151 le_rfl))).imp fun _ q =>
    ⟨of_mvpoly_lem_194 q.1 aux_eq_lem_6854.le, fun x => (q.2 x).trans (eval_map _ _ _)⟩
theorem aux_sym_165 {n κ R : ℕ} (b : aux_sym_6058 R) (c : n ≤ R) (l : κ ≤ R) : aux_sym_1797 n κ (A 3 R) 1 * A 4 R ≤ A 9 R :=
  aux_sym_255 b ((U.aux_sym_3755.aux_le_lem_3308 _ _).trans ((ack_le_ack (by decide) (AuxNs4961.ad (j := 6) b (AuxNs4961.ad b (AuxNs4961.ad b (aux_le_lem_8047 (by decide)) (aux_sym_2745 b (by decide))) (aux_sym_151 l))
    (AuxNs4961.ad b (AuxNs4961.aux_sym_9569 b (aux_sym_151 c) (aux_sym_2745 b (by decide))) (aux_sym_2745 b (by decide))))).trans_eq aux_eq_lem_3028.symm)) (aux_le_lem_8047 (by decide))
variable (lv : aux_sym_6671.F.aux_sym_3085) (fr : AuxStruct23.auxDef_9268) (ho : AuxStruct23.complexContinuousNormDef_2) (aux_sym_4243 : AuxStruct23.auxDef_12162) (aux_sym_1793 : B.aux_sym_7322) (n1 : aux_sym_9078.F.aux_sym_10678)
include lv fr ho aux_sym_4243 aux_sym_1793 n1
theorem aux_sym_1270 {M s : ℕ} {ζ : ℂ} (aux_sym_10448 : D.n ≤ s) (M0 : 0 < M) (aux_sym_1403 : AuxNs400 D.L D.y₀ θ M (aux_sym_10288 s) ζ)
    (aux_sym_2926 : AuxNs203 D.L D.y₀ θ M ζ (aux_sym_1797 D.n (aux_sym_10288 (aux_sym_10288 s))) (aux_sym_10288 (aux_sym_10288 s))) (eq : auxDef_147 D.L D.y₀ θ M fun ω => aux_sym_10288 (ω + s)) :
    auxDef_7968 D.L D.y₀ θ M fun b => aux_sym_10288^[12] (b + s) := fun Γ u v V c b z => by
  obtain ⟨d, d0, aux_sym_3501, up', -⟩ := AuxStruct23.aux_sym_6412.aux_sym_7086 lv fr ho (Γ := D.aux_sym_5807 M) (u.trans v)
  obtain ⟨k, -, -, f1, -⟩ := aux_sym_1403.form
  choose φ p1 p2 using fun i => up' _ _ (f1 i)
  obtain ⟨φ, rfl⟩ : ∃ Θ : aux_sym_3583 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have aux_sym_6643 := fun y F h => pow_ne_zero k (d0 y F h)
  have aux_sym_2616 : ∀ y F, AuxNs564 D.L D.y₀ y F → φ y = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have cn : ∀ W ⊆ D.X, aux_decl_194 D.L D.y₀ θ W = aux_sym_10149 φ W := fun W w => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (aux_sym_6643 y F h), by rw [aux_sym_2616 y F h, smul_smul, div_mul_cancel₀ _ (aux_sym_6643 y F h)]; exact e⟩,
      fun ⟨y, a, s, s0, e⟩ => (aux_sym_3501 y (w a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero s0 (aux_sym_6643 y F h), by rw [e, aux_sym_2616 y F h, smul_smul]; rfl⟩⟩
  have c0 : ∀ y ∈ D.X, ∀ p : (Fin r → ℂ) → Prop, (∀ x ∈ aux_decl_194 D.L D.y₀ θ {y}, p x) ↔ ∀ s : ℂ, s ≠ 0 → p (s • φ y) := fun y a p => by
    rw [cn _ (singleton_subset_iff.2 a)]
    exact ⟨fun h s s0 => h _ ⟨y, rfl, s, s0, rfl⟩, by rintro h _ ⟨_, rfl, s, s0, rfl⟩; exact h s s0⟩
  have c1 : ∀ 𝒢, {y ∈ aux_sym_94 D.L D.y₀ | ∀ P ∈ 𝒢, ∀ x ∈ aux_decl_194 D.L D.y₀ θ {y}, eval x P = 0} = aux_sym_4529 D.X φ 𝒢 := fun 𝒢 =>
    Set.ext fun y => and_congr_right fun a => forall₂_congr fun P _ => c0 y a _
  have cl : ∀ 𝒢, aux_sym_223 D.L D.y₀ (D.aux_sym_5807 M) (aux_sym_4529 D.X φ 𝒢) := fun 𝒢 => by
    refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (θ · B) (homogeneousComponent n P)}, ?_, Set.ext fun y =>
      and_congr_right fun a => ⟨fun h => ?_, fun h P p => (aux_sym_215 P _).2 fun n l => (aux_sym_3501 y a).elim fun F w => ?_⟩⟩
    · rintro _ ⟨P, -, n, -, rfl⟩
      exact ⟨_, eval_of_mvpoly_complex_lem_6 f1 (homogeneousComponent_isHomogeneous n P)⟩
    · rintro _ ⟨P, p, n, l, rfl⟩ F w
      have := (aux_sym_215 P _).1 (h P p) n l
      rw [aux_sym_2616 y F w, aux_sym_2832.aux_lem_5346 (homogeneousComponent_isHomogeneous n P)] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (aux_sym_6643 y F w))
    · rw [aux_sym_2616 y F w, aux_sym_2832.aux_lem_5346 (homogeneousComponent_isHomogeneous n P)]
      exact mul_eq_zero_of_right _ (h _ ⟨P, p, n, l, rfl⟩ F w)
  have aux_sym_7755 : ∀ W, aux_sym_223 D.L D.y₀ (D.aux_sym_5807 M) W → ∃ 𝒢, W = aux_sym_4529 D.X φ 𝒢 := fun W w =>
    let ⟨_, _, _, _, _, 𝒢, _, e⟩ := (aux_sym_2926 _ le_rfl (u.trans v) W w).1; ⟨𝒢, e.trans (c1 𝒢)⟩
  have zc : ∀ N a W, aux_sym_6058 N → r ≤ N → a ≤ N → mvpolyComplexOptionDef_6 D.L D.y₀ θ a W → ∃ 𝒢, (∀ P ∈ 𝒢, AuxNs30 (A 3 N) P) ∧ W = aux_sym_4529 D.X φ 𝒢 := by
    rintro N a _ B c l ⟨η, ⟨P, p⟩, 𝓔, x, rfl⟩
    choose Q aux_sym_1323 aux_sym_1492 using fun G : 𝓔 => aux_sym_238 B c (AuxNs6332.AuxNs5707.of_mvpoly_aeval_lem_12 B p.1 (aux_lem_3444 p.2.1 l) p.2.2) (aux_lem_3444 (x _ G.2) l)
    exact ⟨range Q, forall_mem_range.2 aux_sym_1323, Eq.trans (by simp only [forall_mem_range, aux_sym_1492, Subtype.forall]) (c1 _)⟩
  have le := aux_le_lem_151
  have aux_sym_5336 : aux_sym_10288 s ≤ aux_sym_10288 (b + s) := aux_sym_3824.mono le_add_self
  have aux_sym_5555 := aux_sym_3824.mono aux_sym_5336
  have B : aux_sym_6058 (aux_sym_10288 (aux_sym_10288 (b + s))) := aux_sym_6869
  have aux_sym_3657 : b + s ≤ aux_sym_10288 (aux_sym_10288 (b + s)) := (le _).trans (le _)
  have aux_sym_9236 := (le _).trans aux_sym_5555
  have aux_sym_4183 : ∀ j, j ≤ 63 → A j (aux_sym_10288^[3] (aux_sym_10288 (aux_sym_10288 (b + s)))) ≤ aux_sym_10288^[12] (b + s) := fun j l =>
    (aux_sym_4136 aux_sym_3824 (n := 7) l _).trans (Function.iterate_add_apply aux_sym_10288 7 5 (b + s)).ge
  beta_reduce
  generalize aux_sym_10288^[12] (b + s) = E, aux_sym_10288 (aux_sym_10288 (b + s)) = R at aux_sym_5555 B aux_sym_3657 aux_sym_9236 aux_sym_4183 ⊢
  have aux_sym_4211 : ∀ j, j ≤ 18 → aux_sym_10288 (A j R) ≤ aux_sym_10288^[3] R := fun j l => (aux_sym_3824.mono (aux_sym_4136 aux_sym_3824 (n := 2) l R)).trans (Function.iterate_succ_apply' aux_sym_10288 2 R).ge
  have aux_sym_5720 : R ≤ aux_sym_10288^[3] R := (aux_sym_151 le_rfl).trans ((le _).trans (aux_sym_4211 0 (by decide)))
  generalize aux_sym_10288^[3] R = N at aux_sym_4183 aux_sym_4211 aux_sym_5720
  have BN : aux_sym_6058 N := B.trans aux_sym_5720
  have rR := aux_sym_1403.card.trans aux_sym_9236
  obtain ⟨P₀, z0, aux_sym_7014, aux_sym_619⟩ := aux_sym_1403.alg
  obtain ⟨𝒱, v1, rfl⟩ := zc R b V B rR (by omega) z
  obtain ⟨K, g1, -, g2⟩ := U.aux_sym_3755.aux_mem_lem_2254 AuxNs366.aux_sym_4696 (aux_sym_7269 (j := 3) B)
  rw [aux_eq_lem_6854] at g1
  have az := AuxNs6332.AuxNs5707.of_mvpoly_aeval_lem_12 B z0 (aux_lem_3444 aux_sym_7014 aux_sym_9236) aux_sym_619
  obtain ⟨a1, a2, a3⟩ := (aux_sym_2926 Γ u v _ c).2 (A 3 R) _ 1 K one_pos g1 (g2 _ (aux_lem_7231 az (aux_le_lem_8047 (by decide))))
    ⟨𝒱, fun P p => ⟨Nat.cast_le.2 (v1 P p).1, fun m => g2 _ ((v1 P p).2 m)⟩, (c1 _).symm⟩
  have o := aux_sym_165 B (aux_sym_10448.trans (by omega)) aux_sym_5555
  rw [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at a2
  refine ⟨a1, (Nat.cast_le.1 a2).trans (o.trans ((le _).trans ((aux_sym_4211 9 (by decide)).trans ((aux_sym_151 le_rfl).trans (aux_sym_4183 0 (by decide)))))), fun W w => ?_⟩
  obtain ⟨-, S, s1, s2⟩ := a3 W w
  rw [← Nat.cast_mul, ← Nat.cast_pow] at s2
  obtain ⟨𝒮, aux_sym_7098, rfl⟩ := zc N _ S BN (rR.trans aux_sym_5720) ((aux_sym_3824.mono (AuxNs4961.ad B (AuxNs4961.aux_sym_9569 B o (aux_sym_151 aux_sym_5555)) (aux_sym_151 (by omega)))).trans (aux_sym_4211 11 (by decide)))
    ((eq Γ u v S).1 _ s2)
  have ar := aux_sym_4329 lv M0 u v
  obtain ⟨T, -, q⟩ := aux_sym_626 lv aux_sym_4243 aux_sym_1793 (aux_sym_9853 lv fr) (aux_sym_4729.F.index lv M0) (Γ := Γ) (let ⟨_, T, t, h⟩ := aux_sym_4729.F.index (D := D) lv M0
    ⟨ar.1, T, t, fun γ g => (h γ g).imp fun _ a => ⟨a.1, u a.2⟩⟩) u (aux_sym_4729.F.aux_sym_2804 lv)
  let := aux_sym_9440 D.n
  have i : aux_sym_4529 D.X φ 𝒱 ∩ aux_sym_4529 D.X φ 𝒮 = aux_sym_4529 D.X φ (𝒱 ∪ 𝒮) := Set.ext fun y =>
    ⟨fun h => ⟨h.1.1, fun P p => p.elim (h.1.2 P) (h.2.2 P)⟩, fun h => ⟨aux_subset_lem_23 subset_union_left h, aux_subset_lem_23 subset_union_right h⟩⟩
  have aux_sym_7235 : A 3 R ≤ A 3 N := aux_sym_7235 aux_sym_5720
  have dX : aux_sym_7604 (A 3 N) (· ∈ aux_sym_10149 φ D.X) := by
    obtain ⟨𝓔, 𝓧, aux_sym_2634, aux_sym_6603⟩ := aux_sym_1403.eqn
    have : ∀ {x x' : Fin r → ℂ}, Eqv auxDef_12410 (A 3 N) () x () x' → ∀ P ∈ 𝓔 ∪ 𝓧,
        aeval (fun o => o.elim ζ x) P = 0 ↔ aeval (fun o => o.elim ζ x') P = 0 := fun e P p =>
      let ⟨_, a, b⟩ := aux_sym_238 B rR az (aux_lem_3444 (aux_sym_2634 P p) aux_sym_9236); b _ ▸ b _ ▸ aux_sym_11028 (aux_sym_2745 BN (by decide)) e (of_mvpoly_lem_194 a aux_sym_7235)
    rw [← cn _ le_rfl, show aux_decl_194 D.L D.y₀ θ D.X = _ from aux_sym_6603]
    exact fun _ _ _ _ e h => ⟨fun P p => (this e P (.inl p)).1 (h.1 P p), h.2.imp fun P a => ⟨a.1, mt (this e P (.inr a.1)).2 a.2⟩⟩
  have aux_sym_4323 := (eq Γ u v _).2 _ W w s1
  have aux_sym_1850 := subset_inter ((aux_subset_lem_170 inter_subset_left).trans (q.inv c)) ((aux_subset_lem_170 inter_subset_right).trans (q.inv ((aux_sym_1793 D Γ ar).2.2.1 _ s1.1.1).1))
  rw [i] at aux_sym_4323 aux_sym_1850
  have aux_sym_4404 := mem_of_subgroup_lem_28 cl aux_sym_7755 q (aux_sym_7269 BN) (aux_sym_151 (rR.trans aux_sym_5720)) dX (fun P p => p.elim (fun p => of_mvpoly_lem_194 (v1 P p) aux_sym_7235) (aux_sym_7098 P)) aux_sym_1850 aux_sym_4323
  rw [aux_eq_lem_6854] at aux_sym_4404
  obtain ⟨𝒲, h_step_35953⟩ := aux_sym_7755 W (q.aux_sym_135 w.1.1)
  have h_step_53111 : W ⊆ D.X := h_step_35953.le.trans (sep_subset _ _)
  refine ⟨?_, fun d x hx i j => ?_⟩
  · have g := aux_sym_1281 (aux_sym_7269 BN) (aux_sym_151 (rR.trans aux_sym_5720)) aux_sym_4404 (mem_insert _ _)
    rw [aux_eq_lem_6854] at g
    have B' := aux_sym_7269 (j := 25) BN
    obtain ⟨-, -, η, a1, -, -, a3, -⟩ := AuxNs366.aux_sym_4696 _ {z | aux_sym_1701 (A 25 N) z} B' fun _ h => h
    have e : A 1 (A 25 N) ≤ A 1 (A 25 N) := le_rfl
    have e' : A 9 (A 25 N) ≤ E := aux_eq_lem_6854.le.trans (aux_sym_4183 34 (by decide))
    choose H h1 h2 using fun q : {f ∈ aux_sym_5750 φ W | AuxNs30 (A 25 N) f} => aux_sym_1009 AuxNs366.aux_sym_1298 a3 (R := E) ((AuxNs4961.up (AuxNs4961.ad B' e (aux_sym_151 le_rfl))).trans e')
      ((AuxNs4961.up (aux_sym_255 B' (aux_sym_3081 B' e) (AuxNs4961.up e))).trans e') q.2.2
    refine ⟨η, aux_sym_8209 (aux_lem_7231 a1 ((AuxNs4961.up e).trans e')), range H, forall_mem_range.2 h1, Eq.trans (Eq.trans ?_ (c1 {f ∈ aux_sym_5750 φ W | AuxNs30 (A 25 N) f}).symm)
      (by simp only [forall_mem_range, h2, Subtype.forall])⟩
    exact ((aux_subset_lem_33 h_step_53111 le_rfl).trans (aux_subset_lem_23 fun _ => And.left)).antisymm ((subset_of_ideal_lem g).trans ((aux_subset_lem_71 (aux_le_lem_5337 h_step_35953.le)).trans h_step_35953.ge))
  · refine aux_sym_8209 ?_
    rcases eq_or_ne (x j) 0 with o | o
    · rw [o, div_zero]; exact AuxNs924.aux_sym_738 ((aux_sym_2745 BN (by decide)).trans (aux_sym_4183 0 (by decide)))
    obtain ⟨y, aux_sym_2778, t, t0, rfl⟩ := (cn W h_step_53111).le hx
    have aux_sym_1771 : W.Countable := by
      obtain ⟨n, aux_sym_4919⟩ := aux_sym_1793 D Γ ar
      have e : auxDef_14139 D.L D.y₀ Γ = aux_sym_9078.F.auxDef_14139 D.X (AuxStruct23.aux_sym_3597 D Γ) := by
        unfold auxDef_14139; rw [show aux_sym_223 D.L D.y₀ Γ = _ from funext fun W => propext (aux_sym_4243 D Γ v W)]; rfl
      have e' : dim D.L D.y₀ Γ = aux_sym_9078.F.dim D.X (AuxStruct23.aux_sym_3597 D Γ) := by unfold dim aux_decl_20; rw [e]; rfl
      have : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
      have : Countable (aux_sym_5527 D.n) := Units.val_injective.countable
      have aux_sym_9003 := aux_sym_4919.1 y (h_step_53111 aux_sym_2778)
      have aux_sym_6212 : {J' | ∃ γ ∈ Γ, J' = aux_sym_47 γ y} ⊆ W := fun _ ⟨γ, g, e⟩ => q.inv w.1.1 ⟨γ, g, y, aux_sym_2778, e⟩
      have aux_sym_2337 := w.1
      rw [e] at aux_sym_9003 aux_sym_2337
      have aux_sym_4882 : {J' | ∃ γ ∈ Γ, J' = aux_sym_47 γ y} ⊆ range fun γ => aux_sym_47 γ y := fun _ ⟨γ, _, e⟩ => ⟨γ, e.symm⟩
      refine (countable_range _).mono (Subset.trans (by_contra fun k => ?_) aux_sym_4882)
      have := ((n1 _ _ _ n).2.2.2.2 _ aux_sym_9003).2 W aux_sym_2337 ⟨aux_sym_6212, k⟩
      rw [← e', d] at this
      exact Nat.not_lt_zero _ this
    have := ((aux_sym_3388.complex_le_lem_20 (aux_sym_7269 (j := 14) BN) (S := fun x => x ∈ aux_sym_10149 φ W ∧ x j = 1) (((aux_sym_4790 _).trans (Fintype.card_fin r)).trans_le
      (aux_sym_151 (rR.trans aux_sym_5720))) (fun _ x _ x' e h => ⟨aux_sym_4404 _ _ _ _ e h.1, aux_sym_2347 (aux_sym_7269 BN) e h.2⟩) (x := ((t • φ y) j)⁻¹ • t • φ y)
      ⟨⟨y, aux_sym_2778, _, mul_ne_zero (inv_ne_zero o) t0, smul_smul _ _ _⟩, inv_mul_cancel₀ o⟩).2 ((aux_sym_1771.image fun y => (φ y j)⁻¹ • φ y).mono (by
        rintro _ ⟨⟨y, a, s, -, rfl⟩, e⟩
        exact ⟨y, a, congrArg (· • φ y) (eq_inv_of_mul_eq_one_left e).symm⟩))).1 (i, ())
    rw [div_eq_inv_mul]
    exact aux_lem_7231 this (aux_eq_lem_6854.le.trans (aux_sym_4183 19 (by decide)))
theorem aux_sym_6661 (h : AuxNs237) : AuxNs1028 := fun n L J M s m aux_sym_10448 M0 aux_sym_7414 l =>
  let ⟨r, θ, ζ, a, b, c⟩ := h n L J M s m aux_sym_10448 M0 aux_sym_7414 l; ⟨r, θ, ζ, a, b, c, aux_sym_1270 (D := ⟨n, L, J, m⟩) lv fr ho aux_sym_4243 aux_sym_1793 n1 aux_sym_10448.1 M0 a b c⟩

end aux_sym_4729.Q.H
