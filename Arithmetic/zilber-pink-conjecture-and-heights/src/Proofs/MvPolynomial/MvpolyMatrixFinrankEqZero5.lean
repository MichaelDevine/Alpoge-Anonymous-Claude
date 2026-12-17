import Proofs.Matrix.MatrixLinearMapRingHomIff3
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_4503
open Matrix Module MvPolynomial aux_sym_6671.AuxStruct54
open aux_sym_9078.F (aux_sym_4243 aux_sym_4418)
open aux_sym_6671.L (aux_lem_8125)
open aux_sym_6671.aux_sym_122 (subset_of_subgroup_lem_4 aux_mem_lem_1481 aux_eq_lem_15017)

section
variable {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} {f : A → ℂ}
theorem aux_lem_10156 (h : f ∈ 𝓕) : aux_sym_9078.F.aux_sym_223 X 𝓕 {x ∈ X | f x = 0} := ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem aux_sym_4359 (h : aux_sym_9078.F.aux_sym_223 X 𝓕 W) : W ⊆ X := let ⟨_, _, e⟩ := h; fun _ a => (e.subset a).1
theorem aux_eq_zero_lem_81 : aux_sym_9078.F.aux_sym_223 X {f | aux_sym_9078.F.aux_sym_223 X 𝓕 {x ∈ X | f x = 0}} = aux_sym_9078.F.aux_sym_223 X 𝓕 := by
  refine funext fun W => propext ⟨?_, fun ⟨T, a, e⟩ => ⟨T, fun f b => aux_lem_10156 (a b), e⟩⟩
  rintro ⟨T, a, rfl⟩
  refine ⟨{g ∈ 𝓕 | ∀ x ∈ X, (∀ f ∈ T, f x = 0) → g x = 0}, fun _ => And.left, Set.ext fun x => and_congr_right fun m =>
    ⟨fun h g b => b.2 x m h, fun h f b => ?_⟩⟩
  obtain ⟨S, c, d⟩ := a b
  exact (d.symm.subset ⟨m, fun g k => h g ⟨c k, fun z p q => (d.subset ⟨p, q f b⟩).2 g k⟩⟩).2
end

section
variable {n : ℕ} {Γ : Subgroup (aux_sym_5527 n)} {γ : aux_sym_5527 n} {S S' : Set (aux_sym_3583 n ℝ)}
theorem aux_eq_lem_2164 (γ : aux_sym_5527 n) (x : aux_sym_3583 n ℝ) : aux_sym_47 γ⁻¹ (aux_sym_47 γ x) = x := by rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324]
theorem aux_eq_lem_12731 (h : aux_sym_47 γ⁻¹ '' S = S') : aux_sym_47 γ '' S' = S := by rw [← h, ← L.aux_sym_10662, mul_inv_cancel, L.aux_sym_324]
theorem aux_subset_lem_64 (h : S ⊆ S') : aux_sym_1032 Γ S ⊆ aux_sym_1032 Γ S' := fun _ ⟨γ, a, x, b, e⟩ => ⟨γ, a, x, h b, e⟩
theorem aux_eq_lem_8051 (h : γ ∈ Γ) : aux_sym_1032 Γ (aux_sym_47 γ '' S) = aux_sym_1032 Γ S := Set.ext fun _ =>
  ⟨fun ⟨δ, a, _, ⟨x, b, c⟩, e⟩ => ⟨δ * γ, Γ.mul_mem a h, x, b, by rw [aux_sym_122.aux_sym_10662, c, e]⟩,
    fun ⟨δ, a, x, b, e⟩ => ⟨δ * γ⁻¹, Γ.mul_mem a (Γ.inv_mem h), _, ⟨x, b, rfl⟩, by rw [aux_sym_122.aux_sym_10662, aux_eq_lem_2164, e]⟩⟩
theorem aux_eq_lem_9246 (γ : aux_sym_5527 n) (U : aux_sym_5898 n) : finrank ℚ (U.map (aux_sym_5088 γ).mulVecLin) = finrank ℚ U :=
  (U.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (L.aux_eq_lem_10532 γ).1))).finrank_eq.symm
end

variable {D : AuxStruct54} {T : AuxNs3698 D} {σ : ℂ ≃+* ℂ} {x x' y y' : aux_sym_3583 D.n ℝ} {u v : ℕ → aux_sym_5046 D.n ℤ} {M N : ℕ} {γ : aux_sym_5527 D.n}
  {U V : aux_sym_5898 D.n} {B W : Set (aux_sym_3583 D.n ℝ)}
theorem aux_decl_416 (h : γ ∈ D.aux_sym_5807 M) : auxDef_4889 D.L D.y₀ γ := (((aux_lem_8125 D M).1 γ).1 h).1
theorem aux_sym_10111 (d : M ∣ N) : D.aux_sym_5807 N ≤ D.aux_sym_5807 M := Subgroup.closure_mono fun _ h => ⟨h.1, aux_sym_9260 d h.2⟩
theorem aux_lem_15117 (m : T.AuxNs1714 σ y y' u) (k : T.aux_sym_2561 σ v N x x') : T.aux_sym_2561 σ u 3 x x' :=
  let ⟨w, k, _⟩ := k; ⟨w, k, aux_lem_30736 (T.wf _ _ _ _ k).2.2.1 (aux_lem_4726 (T.wf _ _ _ _ m).2.2.1)⟩
theorem aux_lem_5228 (m : T.AuxNs1714 σ y y' u) (p : 0 < M) (d : N ∣ M) (k : T.aux_sym_2561 σ u M x x') : T.aux_sym_2561 σ u N x x' :=
  let ⟨w, k, c⟩ := k
  ⟨w, k, aux_lem_30736 ((T.wf _ _ _ _ k).2.2.2.1 N M p d) (aux_lem_30736 (aux_sym_9260 d c) (aux_lem_4726 ((T.wf _ _ _ _ m).2.2.2.1 N M p d)))⟩
theorem aux_eq_lem_14989 (h : AuxStruct23.aux_sym_929 D 1 (D.aux_sym_5807 M)) (S : Set (aux_sym_3583 D.n ℝ)) :
    {Z | ∃ γ ∈ D.aux_sym_5807 3, Z = aux_sym_1032 (D.aux_sym_5807 M) (aux_sym_47 γ '' S)}.Finite := by
  have := h.2
  refine (Set.finite_range fun q : D.aux_sym_5807 1 ⧸ (D.aux_sym_5807 M).subgroupOf (D.aux_sym_5807 1) => aux_sym_1032 (D.aux_sym_5807 M) (aux_sym_47 q.out.1⁻¹ '' S)).subset ?_
  rintro _ ⟨γ, a, rfl⟩
  obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul ((D.aux_sym_5807 M).subgroupOf (D.aux_sym_5807 1)) ⟨γ⁻¹, inv_mem (aux_sym_10111 (one_dvd 3) a)⟩
  refine ⟨_, (congrArg (fun z : D.aux_sym_5807 1 => aux_sym_1032 (D.aux_sym_5807 M) (aux_sym_47 z.1⁻¹ '' S)) e).trans ?_⟩
  rw [Subgroup.coe_mul, _root_.mul_inv_rev, inv_inv, L.aux_sym_10662, aux_eq_lem_8051 (inv_mem δ.2)]
theorem AuxNs334 (hB : B ⊆ D.X) (ne : x ∈ B) (aux_sym_4779 : D.auxDef_5201 B) {𝒞 : Set (Set (aux_sym_3583 D.n ℝ))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 Y) (aux_sym_5928 : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra! hc
  suffices ∃ f, D.aux_sym_8435 f ∧ (∀ Y ∈ 𝒞, ∀ x ∈ Y, f x = 0) ∧ ¬ ∀ x ∈ B, f x = 0 from
    let ⟨_, _, a, b⟩ := this; b fun x m => let ⟨Y, c, d⟩ := aux_sym_5928 m; a Y c x d
  clear aux_sym_5928
  induction 𝒞, fin using Set.Finite.induction_on with
  | empty => exact ⟨1, ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩, by simp, fun h => one_ne_zero (h _ ne)⟩
  | @insert Y s _ _ ih =>
    rw [Set.forall_mem_insert] at cl hc
    obtain ⟨f, ⟨φ, a, b⟩, aux_sym_1305, f1⟩ := ih cl.2 hc.2
    obtain ⟨S, c, e⟩ := cl.1
    obtain ⟨g, g1, g2⟩ : ∃ g ∈ S, ¬ ∀ x ∈ B, g x = 0 := by
      by_contra! k
      exact hc.1 fun x m => e.symm.subset ⟨hB m, fun g l => k g l x m⟩
    obtain ⟨ψ, a', b'⟩ := (c g1).1
    exact ⟨f * g, ⟨φ * ψ, a.mul a', fun y m => congrArg₂ (· * ·) (b y m) (b' y m)⟩, Set.forall_mem_insert.2
      ⟨fun x m => mul_eq_zero_of_right _ ((e.subset m).2 g g1), fun Z l x m => mul_eq_zero_of_left (aux_sym_1305 Z l x m) _⟩,
      fun k => (aux_sym_4779 f g ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ k).elim f1 g2⟩

section
variable (m0 : aux_sym_67) (m : T.AuxNs1714 σ y y' u)
include m0 m
theorem aux_decl_16 : ∃ u', T.AuxNs1714 σ.symm y' y u' ∧ ∀ N, 0 < N → flip (T.aux_sym_2561 σ u N) = T.aux_sym_2561 σ.symm u' N :=
  let ⟨u', _, a, b⟩ := (m0 D T σ y y' u m).1
  ⟨u', a, fun N p => funext₂ fun x' x => propext (b N p x x')⟩
theorem aux_sym_1139 (p : 0 < M) (d : 3 ∣ M) (h : x' ∈ D.X) : ∃ x, T.aux_sym_2561 σ u M x x' :=
  let ⟨_, a, b⟩ := aux_decl_16 m0 m
  (T.tot M _ _ _ _ p d a x' h).imp fun x => (congrFun₂ (b M p) x' x).mpr
theorem aux_iff_lem_1484 (p : 0 < M) (d : 3 ∣ M) (w : aux_sym_1032 (D.aux_sym_5807 M) W = W) (r : T.aux_sym_2561 σ u M x x') : x ∈ W ↔ x' ∈ aux_sym_4418 (T.aux_sym_2561 σ u M) W :=
  ⟨fun a => ⟨x, a, r⟩, fun ⟨z, a, b⟩ => w.subset (aux_subset_lem_64 (Set.singleton_subset_iff.2 a)
    ((((m0 D T σ y y' u m).2.2.2 M z x' p d b).2 x x' r).2 (subset_of_subgroup_lem_4 _ _ rfl)))⟩
end

open Classical in
theorem aux_sym_752 (tr : aux_sym_9078.F.aux_sym_10769) (aux_sym_1389 : auxDef_4396) (m0 : aux_sym_67) : auxDef_10878 := by
  intro D M κ _ θ 𝒯 p d b T σ y y' u co m W w
  have z := aux_sym_1389 D M κ θ 𝒯 p d b
  have f : ∀ {σ y y' u}, T.AuxNs1714 σ y y' u → ∀ f : _ → ℂ, aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) {x ∈ D.X | f x = 0} → ∃ f' : _ → ℂ,
      aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) {x ∈ D.X | f' x = 0} ∧ ∀ x x', T.aux_sym_2561 σ u M x x' → (f x = 0 ↔ f' x' = 0) := fun {σ _ _ u} m f a => by
    have c := (z _).2 (co M _ _ _ _ p d m _ ((z _).1 a))
    have e := fun x x' => aux_iff_lem_1484 m0 m p d ((z _).1 a).2 (x := x) (x' := x')
    generalize aux_sym_4418 (T.aux_sym_2561 σ u M) _ = Z at c e
    refine ⟨fun x => if x ∈ Z then 0 else 1, ?_, fun x x' r => ((and_iff_right (T.wf _ _ _ _ r.choose_spec.1).1).symm.trans
      (e x x' r)).trans (by simp)⟩
    convert c using 1
    exact Set.ext fun x => by simpa using @aux_sym_4359 _ _ _ _ c x
  obtain ⟨u', m', e⟩ := aux_decl_16 m0 m
  have := (tr _ D.X {f | aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) {x ∈ D.X | f x = 0}} _ ⟨fun _ _ ⟨_, a, _⟩ => (T.wf _ _ _ _ a).imp_right And.left,
    T.tot M _ _ _ _ p d m, fun _ => aux_sym_1139 m0 m p d, f m, fun g a => (f m' g a).imp fun _ => And.imp_right fun h x x' r =>
      (h x' x ((congrFun₂ (e M p) x' x).mp r)).symm⟩).2 W
  simp only [aux_sym_9078.F.aux_decl_20, aux_sym_9078.F.auxDef_14139, aux_eq_zero_lem_81] at this ⊢
  exact ⟨(this w).1, (this w).2.1, (this w).2.2.2⟩

theorem aux_decl_96 {κ : Type} [Fintype κ] (σ : ℂ ≃+* ℂ) (A : Matrix κ κ ℂ) {k : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 * k) ∧
      ∀ a b : κ → ℂ, aux_sym_9078.aux_sym_5591 (fun i => σ (a i)) (A *ᵥ b) → (eval a P = 0 ↔ eval b Q = 0) := by
  refine ⟨_, h.eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun i => ∑ j, C (A i j) * MvPolynomial.X j) (fun _ => isHomogeneous_C _ _)
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => (isHomogeneous_X ℂ j).C_mul _, fun a b ⟨s, s0, e⟩ => ?_⟩
  have e₁ : (eval b).comp (C.comp (σ : ℂ →+* ℂ)) = σ := RingHom.ext fun _ => eval_C _
  have e₂ : (fun i => eval b (∑ j, C (A i j) * MvPolynomial.X j)) = fun i => s * (σ ∘ a) i :=
    funext fun i => .trans (by simp [mulVec, dotProduct]) (congrFun e i)
  rw [eval_eval₂, e₁, e₂, aux_sym_9078.aux_sym_918.of_mvpoly_lem_378 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0), ← σ.map_eq_zero_iff]
  exact Eq.congr_left (eval₂_comp (σ : ℂ →+* ℂ) a P)

theorem aux_sym_173 (aux_sym_1389 : auxDef_4396) (m0 : aux_sym_67) : AuxNs335 := by
  intro D C M σ y y' u p d m W w
  have z := aux_sym_1389 D M _ _ _ p d (C.base M p d).1
  obtain ⟨S, a, rfl⟩ := (z W).2 w
  obtain ⟨A, -, h⟩ := C.lin M σ y y' u p d m
  refine (z _).1 ⟨{g ∈ aux_sym_4243 (C.θ M) | ∃ f ∈ S, ∀ x x', (auxDef_13783 C).aux_sym_2561 σ u M x x' → (f x = 0 ↔ g x' = 0)}, fun _ => And.left,
    Set.ext fun x' => ⟨fun ⟨x, b, r⟩ => ⟨(C.wf _ _ _ _ r.choose_spec.1).2.1, fun g ⟨_, f, c, e⟩ => (e x x' r).1 (b.2 f c)⟩,
      fun b => ?_⟩⟩
  obtain ⟨x, r⟩ := aux_sym_1139 m0 m p d b.1
  refine ⟨x, ⟨(C.wf _ _ _ _ r.choose_spec.1).1, fun f c => ?_⟩, r⟩
  obtain ⟨k, P, h1, -, rfl⟩ := a c
  obtain ⟨Q, q, e⟩ := aux_decl_96 σ A h1
  have e := fun x x' (r : (auxDef_13783 C).aux_sym_2561 σ u M x x') => let ⟨v, k, c⟩ := r; e _ _ ((h x (C.wf _ _ _ _ k).1).2 x' v k c)
  exact (e x x' r).2 (b.2 _ ⟨⟨_, Q, q, fun _ => trivial, rfl⟩, _, c, e⟩)

theorem aux_sym_10046 (base : auxDef_369) (aux_sym_1389 : auxDef_4396) (alg : auxDef_9491) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_3939 : F.compactDef_3) (idx : AuxStruct23.auxDef_13616) (m0 : aux_sym_67) : aux_sym_8862 := by
  intro D T σ x' x u U y B co m hn hx' hB aux_sym_4779 h
  obtain ⟨u', m', fl⟩ := aux_decl_16 m0 m
  suffices ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ D.aux_sym_5807 3, Y = aux_sym_47 γ '' D.aux_sym_179 U y ∧ x ∈ Y}, ∀ b ∈ B, ∃ z ∈ Y, T.aux_sym_2561 σ u n b z by
    obtain ⟨_, ⟨γ, a, rfl, b⟩, c⟩ := aux_sym_9078.aux_sym_918.aux_sym_10126 (((aux_sym_3939 D U y hn).1 {x} (Set.singleton_subset_iff.2 (T.wf _ _ _ _ m).2.1)
      isCompact_singleton).subset (by exact fun Y ⟨γ, a, e, b⟩ => ⟨⟨γ, aux_decl_416 a, e⟩, x, b, rfl⟩))
      (fun Y n => ∀ b ∈ B, ∃ z ∈ Y, T.aux_sym_2561 σ u n b z) (fun Y n n' p d c b k => (c b k).imp fun _ => And.imp_right (aux_lem_5228 m p d)) this
    exact ⟨γ, a, b, c⟩
  intro n aux_sym_1930
  have p := Nat.mul_pos three_pos aux_sym_1930
  have d := dvd_mul_right 3 n
  obtain ⟨_, θ, 𝒯, b⟩ := base D _ p d
  have cl : ∀ γ ∈ D.aux_sym_5807 3, aux_sym_995 D (3 * n) (aux_sym_1032 (D.aux_sym_5807 (3 * n)) (aux_sym_47 γ '' D.aux_sym_179 U y)) := fun γ a =>
    let ⟨c, e, _⟩ := aux_sym_122.aux_sym_79 aux_lem_8125 aux_sym_6849 (aux_decl_416 a) hn
    e ▸ (aux_sym_1389 D _ _ θ 𝒯 p d b _).1 (alg D _ _ θ 𝒯 p d b _ _ c).1.1
  obtain ⟨_, ⟨_, ⟨γ, a, rfl⟩, rfl⟩, s⟩ := AuxNs334 hB hx' aux_sym_4779 ((aux_eq_lem_14989 ((idx D).1 _ p) (D.aux_sym_179 U y)).image
    (aux_sym_4418 (T.aux_sym_2561 σ.symm u' (3 * n)))) (by rintro _ ⟨_, ⟨γ, a, rfl⟩, rfl⟩; exact (co _ _ _ _ _ p d m' _ (cl γ a)).1) fun b k => by
      obtain ⟨_, ⟨γ, a, z, c, rfl⟩, r⟩ := h b k
      obtain ⟨_, r'⟩ := T.tot _ _ _ _ _ p d m b (hB k)
      obtain ⟨δ, a', _, rfl, rfl⟩ := (((m0 D T σ x' x u m).2.2.2 3 _ _ three_pos dvd_rfl r).2 _ _ (aux_lem_15117 m r')).1 (subset_of_subgroup_lem_4 _ _ rfl)
      exact ⟨_, ⟨_, ⟨δ * γ, mul_mem a' a, rfl⟩, rfl⟩, _, subset_of_subgroup_lem_4 _ _ ⟨z, c, aux_sym_122.aux_sym_10662 δ γ z⟩, (congrFun₂ (fl _ p) _ b).mp r'⟩
  obtain ⟨δ, a', z, c, e⟩ := (aux_iff_lem_1484 m0 m' p d (cl γ a).2 ⟨u', m', aux_sym_6933⟩).2 (s hx')
  rw [← aux_eq_lem_8051 a', ← L.aux_sym_10662, ← fl _ p] at s
  refine ⟨_, ⟨δ * γ, mul_mem (aux_sym_10111 d a') a, rfl, L.aux_sym_10662 δ γ _ ▸ ⟨z, c, e.symm⟩⟩, fun b k => ?_⟩
  obtain ⟨_, ⟨ε, a₂, z, c, rfl⟩, v, k, r⟩ := s k
  exact ⟨z, c, aux_lem_5228 m p (dvd_mul_left n 3) ⟨_, aux_eq_lem_2164 ε z ▸ ((m0 D T σ _ _ v k).2.2.1 ε⁻¹ (inv_mem (aux_sym_10111 d a₂))).1,
    (one_mul (u (3 * n))).subst (aux_sym_6724 (((aux_lem_8125 D _).1 _).1 (inv_mem a₂)).2 r)⟩⟩

theorem aux_sym_6327 (base : auxDef_369) (aux_sym_1389 : auxDef_4396) (aux_sym_6313 : aux_sym_122) (alg : auxDef_9491) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6762 : F.auxDef_1449) (hx : AuxStruct23.complexContinuousNormDef_2) (m0 : aux_sym_67) (tr : auxDef_10878)
    (aux_sym_10046 : aux_sym_8862) (aux_sym_4544 : aux_sym_11020) : aux_sym_10324 := by
  intro D T σ y' y u₀ U y₀ co m ht
  obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
  obtain ⟨u', m', fl⟩ := aux_decl_16 m0 m
  replace alg := alg D 3 _ θ 𝒯 three_pos dvd_rfl b
  replace tr := tr D 3 _ θ 𝒯 three_pos dvd_rfl b T
  have aux_sym_10804 := (tr _ _ _ _ co m' _ (alg U y₀ ht.1).1.1).2.2.1 (alg U y₀ ht.1).1
  rw [← fl 3 three_pos] at aux_sym_10804
  obtain ⟨B, h, U', hB, hh, ⟨w, hw, aux_sym_6643⟩, aux_sym_5928, aux_sym_4779, aux_sym_1530, mono⟩ := aux_sym_6313 D 3 _ θ 𝒯 three_pos dvd_rfl b _ aux_sym_10804
  obtain ⟨c, e, -⟩ := tr _ _ _ _ co m _ (aux_lem_10156 hh)
  obtain ⟨⟨S, s1, s2⟩, aux_sym_7098⟩ := (aux_sym_1389 D 3 _ θ 𝒯 three_pos dvd_rfl b _).1 c
  obtain ⟨f, f1, z, aux_sym_7014, aux_sym_619⟩ : ∃ f ∈ S, ∃ z ∈ D.aux_sym_179 U y₀, f z ≠ 0 := by
    by_contra! k
    obtain ⟨t, a, r⟩ := hw
    exact aux_sym_6643 ((e w t r).2 (aux_sym_7098.subset (aux_subset_lem_64 (fun z a => s2.symm.subset ⟨a.1, fun f l => k f l z a⟩) a))).2
  obtain ⟨O, aux_sym_9003, aux_sym_6212⟩ := continuousOn_iff'.1 ((hx D).2.1 f (s1 f1).1).1 {0}ᶜ isOpen_compl_singleton
  obtain ⟨x, x1, hg⟩ := aux_sym_6762 D U y₀ O ht.1 aux_sym_9003 ⟨z, (aux_sym_6212.subset ⟨aux_sym_619, aux_sym_7014.1⟩).1, aux_sym_7014⟩
  obtain ⟨x'', r⟩ := aux_sym_1139 m0 m three_pos dvd_rfl hg.1.1
  have k : x'' ∈ aux_sym_4418 (flip (T.aux_sym_2561 σ u₀ 3)) (aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y₀)) := ⟨x, subset_of_subgroup_lem_4 _ _ hg.1, r⟩
  obtain ⟨ε, a, x', hx', rfl⟩ := aux_sym_5928 x'' k fun h0 => (aux_sym_6212.symm.subset ⟨x1, hg.1.1⟩).1
    ((s2.subset ⟨x'', ⟨aux_sym_4359 aux_sym_10804.1 k, h0⟩, r⟩).2 f f1)
  obtain ⟨v, m₁, -⟩ := r
  have m₂ := ((m0 D T σ _ x v m₁).2.2.1 ε⁻¹ (inv_mem a)).2
  rw [aux_eq_lem_2164] at m₂
  obtain ⟨δ, a', ⟨t, t1, t2⟩, aux_sym_10976⟩ := aux_sym_10046 D T σ x' x _ U y₀ B co m₂ ht.1 hx' (hB.trans (aux_sym_4359 aux_sym_10804.1)) aux_sym_4779 fun b k =>
    (hB k).imp fun _ => And.imp_right (aux_lem_15117 m₂)
  rw [aux_eq_lem_12731 (hg.2 δ⁻¹ (inv_mem a') (by rwa [← t2, aux_eq_lem_2164])), ← aux_eq_lem_15017 hg.1.2] at aux_sym_10976
  exact ⟨U', x', x, _, (aux_sym_1530 x' hx').1, hg, m₂, aux_sym_4544 D T σ x' x _ U U' B m₂ (((aux_sym_5655 D U y₀).2 ht).1 x hg.1) (aux_eq_lem_15017 hg.1.2 ▸ hg :)
    hx' aux_sym_10976 (aux_sym_1530 x' hx').1 mono, (aux_sym_10804.2.2 _ _ (alg U' x' (aux_sym_1530 x' hx').1.1).1.1 (aux_lem_10156 hh) fun t a => (em (h t = 0)).elim
      (fun z => .inr ⟨aux_sym_4359 aux_sym_10804.1 a, z⟩) fun z => .inl (aux_subset_lem_64 (aux_sym_1530 x' hx').2 (aux_sym_5928 t a z))).resolve_right fun s => aux_sym_6643 (s hw).2⟩

end aux_sym_6671.aux_sym_2902.aux_sym_4503
