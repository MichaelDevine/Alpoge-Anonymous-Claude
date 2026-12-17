import Proofs.IntermediateField.IntermediateFieldRingHomSubgroupDefs
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleNeZero7
import Proofs.MvPolynomial.MvpolyMatrixDet210
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe25

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6148.AuxNs3854
open Matrix aux_sym_6671 aux_sym_2281.B aux_sym_2281.AuxNs2912 B.aux_sym_7106 MvPolynomial
open aux_sym_6671.AuxStruct23 (aux_decl_416 aux_sym_9938 aux_sym_10662 aux_sym_3653)
variable {D : AuxStruct54} {Γ N : Subgroup (aux_sym_5527 D.n)} {M R k w r r' : ℕ} {θ : Fin r → aux_sym_2504 D.L D.y₀ → ℂ} {Θ : Fin r' → aux_sym_2504 D.L D.y₀ → ℂ} {ζ : ℂ}
  (lv : F.aux_sym_3085) (fr : AuxStruct23.auxDef_9268) (aux_sym_4243 : AuxStruct23.auxDef_12162) (aux_sym_1793 : B.aux_sym_7322) {Q : Type} [Fintype Q] {o : Q → aux_sym_5527 D.n} (aux_sym_9003 : ∀ q, o q ∈ D.aux_sym_5807 M)
  (aux_sym_6212 : ∀ μ ∈ D.aux_sym_5807 M, (∃ q, o q * μ ∈ Γ) ∧ ∃ π : Q ≃ Q, ∀ q, o (π q) * μ * (o q)⁻¹ ∈ Γ)
include lv fr aux_sym_4243 aux_sym_1793 aux_sym_9003 aux_sym_6212 in
theorem aux_sym_138 (m : AuxNs400 D.L D.y₀ θ M R ζ) (a : AuxNs326 D.L D.y₀ (D.aux_sym_5807 M)) (h : ∀ i, AuxNs2025 D.L D.y₀ (D.aux_sym_5807 M) k (θ i))
    (ch : ∀ j f, AuxNs2025 D.L D.y₀ (D.aux_sym_5807 M) (k * j) f → ∀ x ∈ aux_decl_194 D.L D.y₀ θ D.X, ∃ (e : ℕ) (P T : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ T.IsHomogeneous e ∧ eval x T ≠ 0 ∧ ∀ J B, AuxNs564 D.L D.y₀ J B → f B * eval (θ · B) T = eval (θ · B) P)
    (h' : ∀ i, AuxNs2025 D.L D.y₀ Γ (k * w) (Θ i)) (ne : ∀ J B, AuxNs564 D.L D.y₀ J B → (Θ · B) ≠ 0) :
    ∃ S : Set ℂ, S.Finite ∧ ζ ∈ S ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ S, σ z = z) → ∀ J ∈ D.X, ∃ J' ∈ D.X,
      (σ ∘ ·) '' aux_decl_194 D.L D.y₀ θ {J} = aux_decl_194 D.L D.y₀ θ {J'} ∧ (σ ∘ ·) '' aux_decl_194 D.L D.y₀ Θ {J} = aux_decl_194 D.L D.y₀ Θ {J'} := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin r' → Fin (Fintype.card Q + 1)) → aux_sym_2504 D.L D.y₀ → ℂ, ∀ x B, g x B = ∏ q, ∑ i, ((x i).1 : ℂ) * Θ i (aux_sym_192 (o q) B) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∑ _ : Q, k * w = k * j := ⟨_, (Finset.mul_sum _ _ _).symm⟩
  have fg : ∀ x, AuxNs2025 D.L D.y₀ (D.aux_sym_5807 M) (k * j) (g x) := fun x => by
    have := prod_lem_54 (Γ := ⊥) Finset.univ (k := fun _ => k * w) (f := fun q => ∑ i, ((x i).1 : ℂ) • (Θ i ∘ aux_sym_192 (o q))) fun q =>
      (AuxNs54 ⊥ (k * w)).sum_mem fun i _ => (AuxNs54 ⊥ _).smul_mem _ (aux_lem_27895 (aux_decl_416 lv (aux_sym_9003 q)) (h' i) fun β u => by
        rw [Subgroup.mem_bot.1 u, mul_one, mul_inv_cancel]; exact one_mem _)
    rw [hj, show (∏ q, ∑ i, ((x i).1 : ℂ) • (Θ i ∘ aux_sym_192 (o q))) = g x from funext fun B => by simp [hg]] at this
    refine ⟨this.1, this.2, fun μ u J B v => ?_, this.4⟩
    obtain ⟨π, p⟩ := (aux_sym_6212 μ u).2
    show g x (aux_sym_192 μ B) = g x B
    rw [hg, hg, ← π.prod_comp]
    refine Finset.prod_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (Eq.trans (congrArg (Θ i) ?_)
      ((h' i).inv _ (p q) _ _ (complex_lem_254 (aux_decl_416 lv (aux_sym_9003 q)) v)))
    show aux_sym_192 _ (aux_sym_192 μ B) = aux_sym_192 _ (aux_sym_192 (o q) B)
    rw [← aux_lem_29333, ← aux_lem_29333, inv_mul_cancel_right]
  choose s s1 s2 using fun x => fin lv aux_sym_4243 aux_sym_1793 a (fun (c : {c : ℕ × MvPolynomial (Fin r) ℂ × MvPolynomial (Fin r) ℂ //
    c.2.1.IsHomogeneous (c.1 + j) ∧ c.2.2.IsHomogeneous c.1 ∧ ∀ J B, AuxNs564 D.L D.y₀ J B → g x B * eval (θ · B) c.2.2 = eval (θ · B) c.2.1})
      B => eval (θ · B) c.1.2.2) fun c => ⟨_, eval_of_mvpoly_complex_lem_6 h c.2.2.1⟩
  refine ⟨insert ζ (⋃ x, ⋃ c ∈ s x, c.1.2.1.coeff '' c.1.2.1.support ∪ c.1.2.2.coeff '' c.1.2.2.support), (Set.finite_iUnion fun x =>
    (s1 x).biUnion fun c _ => ((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)).insert ζ, .inl rfl, fun σ t J u => ?_⟩
  obtain ⟨B, b, b'⟩ := tor fr u
  have aux_sym_8407 : (θ · B) ∈ aux_decl_194 D.L D.y₀ θ D.X := ⟨J, u, B, b, 1, one_ne_zero, funext fun _ => (one_mul _).symm⟩
  obtain ⟨𝓔, 𝓧, -, e⟩ := m.eqn
  have ae := aeval_eq_of_mvpoly_ring_hom_lem_27 σ (t ζ (.inl rfl)) (θ · B)
  obtain ⟨J₁, u₁, B₁, b₁, c, c0, e₁⟩ : σ ∘ (θ · B) ∈ aux_decl_194 D.L D.y₀ θ D.X := e.ge ⟨fun P p => (ae P).trans
    ((congrArg σ ((e.le aux_sym_8407).1 P p)).trans (map_zero σ)), (e.le aux_sym_8407).2.imp fun P p => ⟨p.1, (ae P).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
  replace e₁ : ∀ i, σ (θ i B) = c * θ i B₁ := congrFun e₁
  obtain ⟨q₀, p₀⟩ := (aux_sym_6212 1 (one_mem _)).1
  rw [mul_one] at p₀
  obtain ⟨q, c', c1, c2⟩ := aux_sym_111 (u := fun q i => σ (Θ i (aux_sym_192 (o q) B))) (v := fun q i => Θ i (aux_sym_192 (o q) B₁)) (pow_ne_zero j c0)
    (fun q => ne _ _ (complex_lem_254 (aux_decl_416 lv (aux_sym_9003 q)) b₁)) (fun x => by
      obtain ⟨d, y, z⟩ : ∃ d ∈ s x, eval (θ · B) d.1.2.2 ≠ 0 := by_contra fun n =>
        let ⟨e, P, T, p1, p2, aux_sym_838, aux_sym_2364⟩ := ch j _ (fg x) _ aux_sym_8407
        aux_sym_838 (s2 x J u (fun d y => b' _ _ _ (eval_of_mvpoly_complex_lem_6 h d.2.2.1) (by_contra fun z => n ⟨d, y, z⟩)) ⟨(e, P, T), p1, p2, aux_sym_2364⟩ B b)
      have aux_sym_5336 := eval_eq_of_mvpoly_ring_hom_lem_23 σ d.2.1 (fun μ v => t _ (.inr (Set.mem_iUnion.2 ⟨x, Set.mem_biUnion y (.inl ⟨μ, v, rfl⟩)⟩))) e₁
      have aux_sym_5555 := eval_eq_of_mvpoly_ring_hom_lem_23 σ d.2.2.1 (fun μ v => t _ (.inr (Set.mem_iUnion.2 ⟨x, Set.mem_biUnion y (.inr ⟨μ, v, rfl⟩)⟩))) e₁
      rw [← d.2.2.2 J B b, ← d.2.2.2 J₁ B₁ b₁, map_mul] at aux_sym_5336
      have : σ (g x B) = c ^ j * g x B₁ := mul_right_cancel₀ ((map_ne_zero σ).2 z) (by rw [aux_sym_5336, aux_sym_5555]; ring)
      simpa only [hg, map_prod, map_sum, map_mul, map_natCast] using this) q₀
  have b₂ := complex_lem_254 (aux_decl_416 lv (aux_sym_9003 q)) b₁
  exact ⟨_, b₂.1, aux_lem_2680 fr h σ b b₂ c0 fun i => (e₁ i).trans (congrArg (c * ·) ((h i).inv _ (aux_sym_9003 q) _ _ b₁).symm),
    aux_lem_2680 fr h' σ b b₂ c1 fun i => (congrArg σ ((h' i).inv _ p₀ _ _ b)).symm.trans (c2 i)⟩
include lv aux_sym_4243 aux_sym_1793 aux_sym_9003 in
theorem aux_lem_12435 (a : AuxNs326 D.L D.y₀ Γ) (a' : AuxNs326 D.L D.y₀ N) (l : N ≤ Γ) (n : ∀ γ ∈ D.aux_sym_5807 M, ∀ β ∈ N, γ * β * γ⁻¹ ∈ Γ) :
    ∃ S : Set {p : ℕ × (aux_sym_2504 D.L D.y₀ → ℂ) // AuxNs2025 D.L D.y₀ Γ p.1 p.2}, S.Finite ∧ ∀ q, ∀ J ∈ D.X, (∀ p ∈ S, ∀ B, AuxNs564 D.L D.y₀ J B →
      p.1.2 (aux_sym_192 (o q) B) ^ (k + 1) = p.1.2 B ^ (k + 1)) → ∃ γ ∈ Γ, aux_sym_47 (o q) J = aux_sym_47 γ J := by
  choose s s1 s2 using fun q => fin lv aux_sym_4243 aux_sym_1793 a' (fun p : {p : ℕ × (aux_sym_2504 D.L D.y₀ → ℂ) // AuxNs2025 D.L D.y₀ Γ p.1 p.2} =>
    (p.1.2 ∘ aux_sym_192 (o q)) ^ (k + 1) - p.1.2 ^ (k + 1)) fun p => ⟨_, (AuxNs54 N _).sub_mem (aux_lem_16094 (aux_lem_27895 (aux_decl_416 lv (aux_sym_9003 q)) p.2 (n _ (aux_sym_9003 q))) _)
      (aux_lem_16094 (aux_sym_1246 l p.2) _)⟩
  refine ⟨_, Set.finite_iUnion s1, fun q J u h => ?_⟩
  obtain ⟨T, t, e⟩ := ((aux_sym_1793 D Γ a).2.1 J u).1
  refine e.ge ⟨aux_sym_9938 lv (aux_sym_9003 q) u, fun f v => (aux_iff_lem_1109 lv (AuxStruct23.aux_mem_lem_1826 lv (aux_decl_416 lv (aux_sym_9003 q)))).1 fun B b => ?_⟩
  obtain ⟨j, x⟩ := t f v
  have : f (aux_sym_192 (o q) B) ^ (k + 1) - f B ^ (k + 1) = 0 :=
    s2 q J u (fun p y B b => sub_eq_zero.2 (h p (Set.mem_iUnion.2 ⟨q, y⟩) B b)) ⟨(j, f), x⟩ B b
  simpa [(e.le ⟨1, one_mem _, (AuxStruct23.aux_sym_324 J).symm⟩).2 f v B b] using this
include lv fr aux_sym_4243 aux_sym_1793
theorem aux_lem_30253 (aux_sym_9982 : AuxStruct23.auxDef_13616) (M0 : 0 < M) (m : AuxNs400 D.L D.y₀ θ M R ζ) (a : AuxNs326 D.L D.y₀ Γ) {V} (cl : aux_sym_223 D.L D.y₀ Γ V) :
    ∃ (s r' : ℕ) (Θ : Fin r' → aux_sym_2504 D.L D.y₀ → ℂ) (δ d : ℕ) (K : IntermediateField ℚ ℂ),
      AuxNs317 d K ∧ ζ ∈ K ∧ aux_sym_280 D.L D.y₀ θ (Γ ⊓ D.aux_sym_5807 M) Θ K s ∧ mvpolyComplexCoeffDef_13 D.L D.y₀ Θ K δ V := by
  obtain ⟨T, t, rfl⟩ := cl
  obtain ⟨g1, Λ, le, f1, -, nm⟩ := (aux_sym_9982 D).2 Γ a
  have f2 := (aux_sym_9982 D).1 M M0
  have aux_sym_2616 : ((Λ ⊓ D.aux_sym_5807 M).subgroupOf (D.aux_sym_5807 1)).FiniteIndex := by
    have := f1.2
    have := f2.2
    exact inferInstanceAs (Λ.subgroupOf (D.aux_sym_5807 1) ⊓ (D.aux_sym_5807 M).subgroupOf (D.aux_sym_5807 1)).FiniteIndex
  have aux_sym_7933 := inf_le_inf_right (D.aux_sym_5807 M) le
  have a0 := aux_decl_340 lv aux_sym_7933 (inf_le_right.trans f2.1) aux_sym_2616
  obtain ⟨T₀, t1, t2⟩ := a0.2
  obtain ⟨Q, _, o, -, aux_sym_9003, aux_sym_6212⟩ := aux_lem_184 (Λ := D.aux_sym_5807 M) (T := t1.toFinset) fun γ u => (t2 γ (aux_decl_416 lv u)).imp fun _ v => ⟨t1.mem_toFinset.2 v.1, v.2⟩
  obtain ⟨k, aux_sym_5270, -, h, ch⟩ := m.form
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_5270.ne'
  replace h : ∀ i, AuxNs2025 D.L D.y₀ (D.aux_sym_5807 M) (k + 1) (θ i) := h
  obtain ⟨S, s1, s2⟩ := aux_lem_12435 (k := k) lv aux_sym_4243 aux_sym_1793 aux_sym_9003 a0 (aux_decl_340 lv le_rfl (inf_le_right.trans f2.1) aux_sym_2616) aux_sym_7933 fun γ u β v =>
    ⟨le (nm γ (f2.1 u) β v.1), (D.aux_sym_5807 M).mul_mem ((D.aux_sym_5807 M).mul_mem u v.2) ((D.aux_sym_5807 M).inv_mem u)⟩
  obtain ⟨S', aux_sym_7098, aux_sym_9858⟩ := fin lv aux_sym_4243 aux_sym_1793 a (fun f : T => f.1) fun f => t f f.2
  choose w hw using fun f : T => t f f.2
  have := s1.fintype
  have := aux_sym_7098.fintype
  obtain ⟨φ, c, p0, p1, p2, aux_sym_838⟩ : ∃ (φ : Fin r ⊕ S ⊕ S' → aux_sym_2504 D.L D.y₀ → ℂ) (c : _ → ℕ), (∀ a, AuxNs2025 D.L D.y₀ (Γ ⊓ D.aux_sym_5807 M) ((k + 1) * c a) (φ a)) ∧
      (∀ i, φ (.inl i) = θ i ∧ c (.inl i) = 1) ∧ (∀ p B, φ (.inr (.inl p)) B = p.1.1.2 B ^ (k + 1)) ∧
        ∀ f B, φ (.inr (.inr f)) B = f.1.1 B ^ (k + 1) :=
    ⟨Sum.elim θ (Sum.elim (fun p => p.1.1.2 ^ (k + 1)) fun f => f.1.1 ^ (k + 1)), Sum.elim 1 (Sum.elim (fun p => p.1.1.1) fun f => w f.1),
      fun a => by
        rw [mul_comm]
        rcases a with i | p | f
        exacts [(congrArg (AuxNs2025 _ _ _ · (θ i)) (one_mul _)).mpr (aux_sym_1246 inf_le_right (h i)), aux_lem_16094 p.1.2 _, aux_lem_16094 (aux_sym_1246 inf_le_left (hw f.1)) _],
      fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, ∀ a, c a ≤ W := ⟨_, fun a => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)⟩
  have e := Fintype.equivFin ((Fin r ⊕ S ⊕ S') × Fin r)
  obtain ⟨Θ, h', aux_sym_1323⟩ : ∃ Θ : Fin _ → aux_sym_2504 D.L D.y₀ → ℂ, (∀ i, AuxNs2025 D.L D.y₀ (Γ ⊓ D.aux_sym_5807 M) ((k + 1) * W) (Θ i)) ∧
      ∀ a j B, Θ (e (a, j)) B = φ a B * θ j B ^ (W - c a) :=
    ⟨fun i => φ (e.symm i).1 * θ (e.symm i).2 ^ (W - c (e.symm i).1), fun i => by
      have := aux_sym_2407 (p0 (e.symm i).1) (aux_lem_16094 (aux_sym_1246 inf_le_right (h (e.symm i).2)) (W - c (e.symm i).1))
      rwa [← mul_add, Nat.add_sub_cancel' (hW _)] at this, fun a j B => by simp⟩
  have nz : ∀ J B, AuxNs564 D.L D.y₀ J B → ∃ j, θ j B ≠ 0 := fun J B b => by_contra fun z =>
    m.ne ⟨J, b.1, B, b, 1, one_ne_zero, funext fun j => ((one_mul _).trans (by_contra fun y => z ⟨j, y⟩)).symm⟩
  obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_138 lv fr aux_sym_4243 aux_sym_1793 aux_sym_9003 aux_sym_6212 m (aux_decl_340 lv le_rfl f2.1 f2.2) h ch h' fun J B b z => (nz J B b).elim fun j y =>
    mul_ne_zero ((congrFun (p1 j).1 B).trans_ne y) (pow_ne_zero _ y) ((aux_sym_1323 (.inl j) j B).symm.trans (congrFun z _))
  obtain ⟨d, K, aux_sym_5336, aux_sym_5555⟩ := AuxNs6332.IntermediateFieldMvpolyNs32.mem_of_complex_finset_lem_2 aux_sym_7014.toFinset
  refine ⟨_, _, Θ, 1, d, K, aux_sym_5336, aux_sym_5555 ζ (aux_sym_7014.mem_toFinset.2 aux_sym_619), ⟨⟨_, le_rfl, h'⟩, fun J u J' u' v => ?_, fun σ x =>
    aux_sym_2634 σ fun z y => x z (aux_sym_5555 z (aux_sym_7014.mem_toFinset.2 y))⟩, Set.range fun p : S' × Fin r => X (e (.inr (.inr p.1), p.2)),
      Set.forall_mem_range.2 fun p => ⟨by simp, fun μ => by rw [MvPolynomial.X, coeff_monomial]; split_ifs; exacts [one_mem K, zero_mem K]⟩,
        Set.ext fun J => and_congr_right fun u => ⟨fun x => Set.forall_mem_range.2 fun p => ?_, fun x f y => aux_sym_9858 J u (fun f y B b => ?_) ⟨f, y⟩⟩⟩
  · have pa : ∀ B B', AuxNs564 D.L D.y₀ J B → AuxNs564 D.L D.y₀ J' B' → ∃ s : ℂ, s ≠ 0 ∧
        ∀ a j, φ a B' * θ j B' ^ (W - c a) = s * (φ a B * θ j B ^ (W - c a)) := fun B B' b b' =>
      ((complex_lem_371 fr h' b).1 (v.ge ((complex_lem_371 fr h' b').2 ⟨1, one_ne_zero, rfl⟩))).imp fun s x => ⟨x.1, fun a j => by
        simpa only [aux_sym_1323, one_mul] using congrFun x.2 (e (a, j))⟩
    obtain ⟨B, b, -⟩ := tor fr u
    obtain ⟨B', b', -⟩ := tor fr u'
    obtain ⟨s, s0, x⟩ := pa B B' b b'
    obtain ⟨j, y⟩ := nz J' B' b'
    replace x : ∀ i, θ i B' = s * θ j B ^ (W - 1) / θ j B' ^ (W - 1) * θ i B := fun i => by
      have := x (.inl i) j
      rw [(p1 i).1, (p1 i).2] at this
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ y), this]; ring
    obtain ⟨γ, g, rfl⟩ := m.sep J u J' u' ((aux_lem_2680 fr h (.refl ℂ) b' b (left_ne_zero_of_mul ((x j).symm.trans_ne y)) x).symm.trans
      (Set.image_id _))
    replace g : γ ∈ D.aux_sym_5807 M := g
    obtain ⟨q, i⟩ := (aux_sym_6212 _ (inv_mem g)).1
    obtain ⟨β, i', z⟩ := s2 q J u fun p y B b => by
      have b' := complex_lem_254 (aux_decl_416 lv g) b
      obtain ⟨s, -, x⟩ := pa B (aux_sym_192 γ B) b b'
      obtain ⟨j, y'⟩ := nz J B b
      have aux_sym_1850 : θ j (aux_sym_192 γ B) = θ j B := (h j).inv γ g _ _ b
      have x1 := x (.inl j) j
      have aux_sym_9368 := x (.inr (.inl ⟨p, y⟩)) j
      rw [(p1 j).1, aux_sym_1850, right_eq_mul₀ (mul_ne_zero y' (pow_ne_zero _ y'))] at x1
      rw [x1, aux_sym_1850, one_mul, mul_left_inj' (pow_ne_zero _ y'), p2, p2] at aux_sym_9368
      refine Eq.trans ?_ aux_sym_9368
      rw [← inv_mul_cancel_right (o q) γ, aux_lem_29333]
      exact congrArg (· ^ (k + 1)) (p.2.inv _ i _ _ b')
    exact ⟨_, mul_mem (inv_mem i) i', by rw [aux_sym_10662, ← z, ← aux_sym_10662, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩
  · rintro _ ⟨_, rfl, B, b, s, -, rfl⟩
    rw [eval_X, aux_sym_1323, aux_sym_838, x _ p.1.1.2 B b, zero_pow k.succ_ne_zero, zero_mul, mul_zero]
  · obtain ⟨j, y'⟩ := nz J B b
    simpa [aux_sym_1323, aux_sym_838, y'] using x _ ⟨(⟨f, y⟩, j), rfl⟩ _ ⟨J, rfl, B, b, 1, one_ne_zero, rfl⟩
theorem aux_lem_446 (aux_sym_9982 : AuxStruct23.auxDef_13616) : AuxNs295 := fun n L J₀ _ _ h₀ _ M0 _ _ _ _ _ m _ a _ cl =>
  aux_lem_30253 (D := ⟨n, L, J₀, h₀⟩) lv fr aux_sym_4243 aux_sym_1793 aux_sym_9982 M0 m a cl
end aux_sym_4729.AuxNs6148.AuxNs3854
