import Proofs.MvPolynomial.MvpolySubgroupComplex4
import Proofs.Convex.ConvexIntermediateFieldMvpoly
import Proofs.MvPolynomial.MvpolySubgroupComplex5

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Q.H
open aux_sym_6671 MvPolynomial aux_sym_4729.K aux_sym_4729.aux_sym_6412 aux_sym_4729.B.aux_sym_6119 aux_sym_4729.B.aux_sym_7106 Set AuxNs4961
variable {D : AuxStruct54} {r N k j : ℕ} {θ : Fin r → aux_sym_2504 D.L D.y₀ → ℂ} {Γ : Subgroup (aux_sym_5527 D.n)} {η : ℂ}

attribute [local irreducible] A aux_sym_10288
variable (lv : aux_sym_6671.F.aux_sym_3085) (fr : AuxStruct23.auxDef_9268) (ho : AuxStruct23.complexContinuousNormDef_2) (aux_sym_4243 : AuxStruct23.auxDef_12162) (aux_sym_1793 : B.aux_sym_7322) (n1 : aux_sym_9078.F.aux_sym_10678)
include lv fr aux_sym_4243 aux_sym_1793
attribute [local instance] aux_sym_9440 in
theorem finset_exists_lem_15 {M s : ℕ} (M0 : 0 < M) (h' : AuxNs73 D.L D.y₀ Γ s) : ∃ T : Finset (aux_sym_5527 D.n) × ℕ, aux_sym_3604 Γ T.1 T.2 (aux_sym_223 D.L D.y₀ (Γ ⊓ D.aux_sym_5807 M))
    (aux_sym_223 D.L D.y₀ Γ) (AuxNs5216 D.L D.y₀ (Γ ⊓ D.aux_sym_5807 M)) (AuxNs5216 D.L D.y₀ Γ) (AuxNs200 D.L D.y₀ (Γ ⊓ D.aux_sym_5807 M)) (AuxNs200 D.L D.y₀ Γ) := by
  classical
  have n : ∀ γ ∈ Γ, ∀ β ∈ Γ ⊓ D.aux_sym_5807 M, γ * β * γ⁻¹ ∈ Γ ⊓ D.aux_sym_5807 M := fun γ g β u => Subgroup.mem_inf.2
    ⟨mul_mem (mul_mem g (Subgroup.mem_inf.1 u).1) (inv_mem g), aux_sym_4729.F.aux_sym_2804 lv γ (AuxStruct23.aux_mem_lem_1826 lv (h'.1 γ g)) β u.2⟩
  obtain ⟨i, h⟩ : ∃ i, AuxNs73 D.L D.y₀ (Γ ⊓ D.aux_sym_5807 M) i := by
    obtain ⟨T, -, t⟩ := h'.2
    obtain ⟨-, T', -, t'⟩ := aux_sym_4729.F.index (D := D) lv M0
    obtain ⟨_, U, n1, aux_sym_6544, -, -, aux_sym_9878⟩ := aux_sym_216 (H := D.aux_sym_5807 1) (fun γ g => t γ (AuxStruct23.aux_decl_416 lv g)) fun γ g => t' γ (AuxStruct23.aux_decl_416 lv g)
    exact ⟨_, fun γ g => h'.1 γ g.1, U, le_rfl, fun γ g => (aux_sym_9878 γ (AuxStruct23.aux_mem_lem_1826 lv g)).imp fun _ a => ⟨a.1, n1 a.2, aux_sym_6544 a.2⟩⟩
  have l : Γ ⊓ D.aux_sym_5807 M ≤ Γ := inf_le_left
  generalize Γ ⊓ D.aux_sym_5807 M = N at *
  obtain ⟨T, t1, t2⟩ := h.2
  have le : Γ ≤ D.aux_sym_5807 1 := fun γ g => AuxStruct23.aux_mem_lem_1826 lv (h'.1 γ g)
  obtain ⟨⟨a, b, c, -⟩, s⟩ := aux_sym_1793 D N (B.aux_sym_6119.aux_sym_4329 h)
  rw [← B.aux_sym_6119.aux_decl_224 lv aux_sym_4243 h] at a b c
  refine ⟨(T.filter (· ∈ Γ), i ^ 2), aux_sym_1771 lv aux_sym_4243 aux_sym_1793 h, aux_sym_1771 lv aux_sym_4243 aux_sym_1793 h', a, b, c, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun f m => (z f m).imp fun _ z => ⟨z.1, z.2.holo, z.2.wt, fun γ g => z.2.inv γ (l g), z.2.bdd⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => ?_, fun k => aux_sym_9853 lv fr D N Γ i _ _ h l le n k, B.aux_sym_6119.aux_decl_130 lv aux_sym_4243 h', AuxStruct23.aux_lem_31090 l, fun z => ⟨(s.2.1 _ z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => aux_eq_lem_17 (B.aux_sym_6119.aux_decl_130 lv aux_sym_4243 h y) u⟩
  · choose! S s1 s2 using k
    refine ⟨⋃ V ∈ 𝒱, S V, fun f m => ?_, Set.ext fun J => ⟨fun a => ⟨((s2 V v).subset (a V v)).1, fun f m => ?_⟩,
      fun a W w => (s2 W w).superset ⟨a.1, fun f m => a.2 f (mem_biUnion w m)⟩⟩⟩ <;> obtain ⟨W, w, m⟩ := mem_iUnion₂.1 m
    exacts [s1 W w f m, ((s2 W w).subset (a W w)).2 f m]
  · obtain ⟨U, u1, aux_sym_8753, rfl⟩ := z
    intro γ g
    obtain ⟨U', v1, v2⟩ := AuxStruct23.aux_eq_lem_7843 lv (le g) u1
    exact ⟨U', v1, v2 ▸ aux_sym_8753.image _, Eq.trans (Subset.antisymm (by
      rintro _ ⟨_, ⟨s, u, x, v, rfl⟩, rfl⟩
      exact ⟨_, n γ g s u, _, ⟨x, v, rfl⟩, by rw [AuxStruct23.aux_sym_10662, AuxStruct23.aux_sym_10662, AuxStruct23.aux_sym_3653]; rfl⟩) (by
      rintro _ ⟨s, u, _, ⟨x, v, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, n _ (inv_mem g) s u, x, v, rfl⟩, by rw [AuxStruct23.aux_sym_10662, AuxStruct23.aux_sym_10662, inv_inv]; exact AuxStruct23.aux_sym_3653 γ⁻¹ _⟩))
      (congrArg (aux_sym_1032 N) v2)⟩
include ho n1
theorem aux_lem_15866 (aux_sym_1945 : AuxNs6211.AuxNs4361) {M s : ℕ} {ζ : ℂ} (aux_sym_10448 : D.n ≤ s) (M0 : 0 < M) (aux_sym_9982 : AuxNs73 D.L D.y₀ Γ s)
    (aux_sym_1403 : MvpolyComplexCardStruct2 D.L D.y₀ θ (Γ ⊓ D.aux_sym_5807 M) (aux_sym_10288 s) ζ) (aux_sym_2926 : intermediateFieldComplexDef_2 D.L D.y₀ θ Γ ζ (aux_sym_1797 D.n (aux_sym_10288 (aux_sym_10288 s))) (aux_sym_10288 (aux_sym_10288 s)))
    (eq : auxDef_1373 D.L D.y₀ θ M fun ω => aux_sym_10288 (ω + aux_sym_10288 s)) : mvpolyAevalDef_99 D.L D.y₀ θ Γ fun b => aux_sym_10288^[12] (b + s) := fun V c b z => by
  have v : Γ ≤ D.aux_sym_5807 1 := fun γ g => AuxStruct23.aux_mem_lem_1826 lv (aux_sym_9982.1 γ g)
  have ar := B.aux_sym_6119.aux_sym_4329 aux_sym_9982
  obtain ⟨T, q⟩ := finset_exists_lem_15 lv fr aux_sym_4243 aux_sym_1793 M0 aux_sym_9982
  obtain ⟨d, d0, aux_sym_3501, up', -⟩ := AuxStruct23.aux_sym_6412.aux_sym_7086 lv fr ho (Γ := Γ ⊓ D.aux_sym_5807 M) (inf_le_left.trans v)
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
  have cl : ∀ 𝒢, aux_sym_223 D.L D.y₀ (Γ ⊓ D.aux_sym_5807 M) (aux_sym_4529 D.X φ 𝒢) := fun 𝒢 => by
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
  have aux_sym_7755 : ∀ W, aux_sym_223 D.L D.y₀ (Γ ⊓ D.aux_sym_5807 M) W → ∃ 𝒢, W = aux_sym_4529 D.X φ 𝒢 := fun W w =>
    let ⟨_, _, _, _, _, 𝒢, _, e⟩ := aux_sym_1945 _ _ _ _ _ _ _ _ _ W aux_sym_1403 le_rfl w; ⟨𝒢, e.trans (c1 𝒢)⟩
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
  obtain ⟨a1, a2, a3⟩ := (aux_sym_2926 _ c).2 (A 3 R) _ 1 K one_pos g1 (g2 _ (aux_lem_7231 az (aux_le_lem_8047 (by decide))))
    ⟨𝒱, fun P p => ⟨Nat.cast_le.2 (v1 P p).1, fun m => g2 _ ((v1 P p).2 m)⟩, (c1 _).symm⟩
  have o := aux_sym_165 B (aux_sym_10448.trans (by omega)) aux_sym_5555
  rw [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at a2
  refine ⟨a1, (Nat.cast_le.1 a2).trans (o.trans ((le _).trans ((aux_sym_4211 9 (by decide)).trans ((aux_sym_151 le_rfl).trans (aux_sym_4183 0 (by decide)))))), fun W w => ?_⟩
  obtain ⟨-, S, s1, s2⟩ := a3 W w
  rw [← Nat.cast_mul, ← Nat.cast_pow] at s2
  obtain ⟨𝒮, aux_sym_7098, eZ⟩ := zc N _ (aux_sym_1032 (D.aux_sym_5807 M) S) BN (rR.trans aux_sym_5720) ((aux_sym_3824.mono (AuxNs4961.ad B (AuxNs4961.aux_sym_9569 B o (aux_sym_151 aux_sym_5555)) (aux_sym_151 aux_sym_9236))).trans (aux_sym_4211 11 (by decide)))
    ((eq Γ ar S).1 _ s2)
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
  have aux_sym_4323 : AuxNs5 D.L D.y₀ Γ W (_ ∩ aux_sym_1032 (D.aux_sym_5807 M) S) := (eq Γ ar S).2 _ W w s1
  have aux_sym_1850 := subset_inter ((aux_subset_lem_170 inter_subset_left).trans (q.inv c)) ((aux_subset_lem_170 inter_subset_right).trans (show aux_sym_6407 Γ (aux_sym_1032 (D.aux_sym_5807 M) S) ⊆ aux_sym_1032 (D.aux_sym_5807 M) S by
    rintro _ ⟨γ, g, x, h, rfl⟩
    exact aux_subset_lem_170 (W := aux_sym_47 γ '' S) (fun _ ⟨y, a, e⟩ => q.inv ((aux_sym_1793 D Γ ar).2.2.1 _ s1.1.1).1 ⟨γ, g, y, a, e.symm⟩)
      ((AuxStruct23.aux_eq_lem_16542 (aux_sym_4729.F.aux_sym_2804 lv) (v g) S).le ⟨x, h, rfl⟩)))
  rw [eZ, i] at aux_sym_4323 aux_sym_1850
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
theorem aux_lem_26969 (aux_sym_1945 : AuxNs6211.AuxNs4361) (h : complexDef_270) : complexDef_507 := fun n L J M s m aux_sym_10448 M0 aux_sym_7414 l Γ aux_sym_9982 =>
  let ⟨r, θ, ζ, a, b, c⟩ := h n L J M s m aux_sym_10448 M0 aux_sym_7414 l Γ aux_sym_9982
  ⟨r, θ, ζ, a, b, c, aux_lem_15866 (D := ⟨n, L, J, m⟩) lv fr ho aux_sym_4243 aux_sym_1793 n1 aux_sym_1945 aux_sym_10448.1 M0 aux_sym_9982 a b c⟩

end aux_sym_4729.Q.H
