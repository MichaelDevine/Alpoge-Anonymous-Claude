import Proofs.Polynomial.PolyMatrixSubmoduleIff6

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.J
open aux_sym_6671 AuxNs1671.L AuxNs6218 aux_sym_9078.F Matrix Metric MvPolynomial
open aux_sym_6671.aux_sym_2902.aux_sym_6279 (aux_eq_lem_4363 aux_eq_lem_14707 aux_iff_lem_1557 aux_eq_lem_6504 aux_eq_lem_15578)
open aux_sym_9078 (aux_sym_5591 aux_sym_8435 mvpolyComplexDistDef_12)
open aux_sym_2832 (aux_sym_2836 aux_decl_215 AuxNs3229 aux_sym_6586 AuxNs1460.mono AuxNs1460.aux_decl_400 aux_lem_5346)
open aux_sym_2832.N (aux_sym_4359 aux_lem_14402 aux_lem_7253)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {κ S : Type}

theorem aux_lem_20438 {f : ℂ → κ → ℂ} {m n : ℕ} (h : mvpolyComplexDistDef_12 m f) (u : m ≤ n) : mvpolyComplexDistDef_12 n f := fun j =>
  let ⟨P, a, b⟩ := h (j ∘ Fin.castLE (Nat.succ_le_succ u))
  ⟨rename (Fin.castLE (Nat.succ_le_succ u)) P, fun e => a (rename_injective _ (Fin.castLE_injective _) (e.trans (map_zero _).symm)),
    fun t m => (eval_rename _ _ _).trans (b t m)⟩
theorem aux_lem_1816 : Countable (aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n) :=
  have : Countable (aux_sym_9078.AuxNs196 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have : Countable (aux_sym_5046 B.D.n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have : Countable (aux_sym_5527 B.D.n) := Units.val_injective.countable
  inferInstance
def aux_sym_2031 (Θ : B.P r → κ → ℂ) (𝔲 : aux_sym_2832.Sub r) (PP : Finset (aux_sym_5527 B.D.n)) (c : ℝ) (Q : S → ℕ → B.P r → Prop) : Prop :=
  ∀ (f : Finset (MvPolynomial κ ℂ)) (ε : ℝ), (∀ P ∈ f, ∃ e, P.IsHomogeneous e) → 0 < ε → ∃ C : ℝ, ∀ s (k N : ℕ) (F : Finset (B.P r)),
    1 ≤ N → (∀ p ∈ F, aux_sym_6687 PP c p ∧ (∀ P ∈ f, eval (Θ p) P = 0) ∧ aux_sym_5355 (aux_sym_2974 𝔲 p) p = k ∧ Q s N p) → C * (N : ℝ) ^ ε < F.card →
    ∃ x : ℂ → B.P r, AuxNs4853 x ∧ x 0 ∈ F ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ P ∈ f, eval (Θ (x t)) P = 0) ∧
      ∀ l, aux_sym_5787 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ aux_sym_179 l (x 0)) → mvpolyComplexDistDef_12 (1 + aux_sym_5355 (l ⊓ aux_sym_2974 𝔲 (x 0)) (x 0)) fun t => aux_decl_368 (x t)
theorem aux_sym_6687.aux_sym_208 {PP c} {p : B.P r} (h : aux_sym_6687 PP c p) : p ∈ B.X r := ⟨h.1.1, h.2.elim fun _ u => u.2.1⟩
variable (a : AuxStruct182) (x₀ : AuxStruct44) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) {PP : Finset (aux_sym_5527 B.D.n)} {c : ℝ}
include a l1 aux_sym_4960
theorem subset_of_complex_lem_9 {Θ : B.P r → κ → ℂ} (h : ∀ (β : Type) [Fintype β] δ ε, 0 < ε → aux_sym_9729 Θ β δ ε {p | aux_sym_6687 PP c p}) :
    aux_sym_2031 Θ 𝔲 PP c fun (_ : Unit) N p => ∃ l, aux_sym_7570 l p ∧ aux_sym_1601 l N ∧ aux_sym_179 l p ⊆ aux_sym_179 (aux_sym_2974 𝔲 p) p := fun f ε hf hε => by
  choose e he using fun P : f => hf P P.2
  obtain ⟨δ, hδ⟩ := Finite.exists_le e
  refine (h f δ ε hε).imp fun C h _ k N F n1 hF hc => ?_
  choose! l aux_sym_8407 aux_sym_6691 aux_sym_5404 using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', u, x, u1, rfl, aux_sym_8753, aux_sym_10939⟩ := h N F l (↑) n1 (fun P => ⟨_, hδ P, he P⟩)
    (fun p m => ⟨(hF p m).1, aux_sym_8407 p m, aux_sym_6691 p m, fun P => (hF p m).2.1 P P.2⟩) hc
  have L := (l1 g r B).2
  obtain ⟨aux_sym_6544, aux_sym_1186, -⟩ := ((L _ _).2 ((L _ _).1 (aux_sym_8407 p' m')).1).2.2.1 _ u
  refine ⟨x, u1, m, fun t w P v => aux_sym_8753 t w ⟨P, v⟩, fun k v w => aux_lem_20438 (aux_sym_10939 k v w) (Nat.add_le_add_left ?_ 1)⟩
  obtain ⟨⟨v1, v2⟩, v3, aux_sym_5719⟩ := And.intro (aux_sym_8084 a v aux_sym_6544) (aux_sym_8084 a v ((L _ _).1 ((l1 g r B).1 𝔲 aux_sym_4960 _ (hF _ m).1.aux_sym_208).1).1)
  refine aux_le_lem_5516 l1 v1 v3 ?_
  rw [v2, aux_sym_5719, aux_sym_1186, ← aux_sym_1626 a l1 aux_sym_4960 (hF _ m').1.aux_sym_208 (aux_sym_5404 p' m' u) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  exact Set.inter_subset_inter_right _ (aux_sym_5404 p' m')
omit l1 aux_sym_4960
variable {B₂ : AuxNs6218 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : aux_sym_2902.auxDef_688 e) [Fintype κ] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {𝒯 h_step_53088}
omit a in
theorem aux_eq_lem_11736 {s p s' p' : B.P r} (h : aux_sym_4775 e s p = aux_sym_4775 e s' p') : s = s' ∧ p = p' :=
  let ⟨u, v⟩ := aux_eq_lem_14366 (congrArg Prod.fst h)
  let ⟨u', v'⟩ := (aux_sym_2902.aux_sym_6279.aux_iff_lem_1301 _ _ _ _).1 (congrArg Prod.snd h)
  ⟨Prod.ext u u', Prod.ext v v'⟩
include q
theorem aux_sym_2835 {α : Type} [Fintype α] {η : aux_sym_9078.aux_sym_3628 (g + r) → α → ℂ} (n1 : ∀ T ∈ aux_sym_2832.aux_sym_10858 g r, η T ≠ 0) (s1 : ∀ T ∈ aux_sym_2832.aux_sym_10858 g r,
    ∀ T' ∈ aux_sym_2832.aux_sym_10858 g r, aux_sym_5591 (η T) (η T') → ∃ γ ∈ aux_sym_2832.aux_sym_5353 g r M, T' = aux_sym_9078.aux_sym_47 γ.1 T) (hb : B.D.Base M θ h_step_53088) {f : Finset (MvPolynomial (α × κ) ℂ)} (hf : ∀ P ∈ f, ∃ e, P.IsHomogeneous e) :
    ∃ (β : Type) (_ : Fintype β) (δ : ℕ), ∀ s ∈ B.X r, ∃ f₂ : β → MvPolynomial _ ℂ, (∀ k, ∃ e ≤ δ, (f₂ k).IsHomogeneous e) ∧
      (∀ p, (∀ P ∈ f, eval (aux_sym_2838 η θ p) P = 0) → ∀ k, eval (aux_sym_2838 (auxDef_12874 η) (aux_sym_2902.aux_sym_2838 e θ θ) (aux_sym_4775 e s p)) (f₂ k) = 0) ∧
      ∀ z ∈ B₂.X (r + r), (∀ k, eval (aux_sym_2838 (auxDef_12874 η) (aux_sym_2902.aux_sym_2838 e θ θ) z) (f₂ k) = 0) → ∃ s' ∈ B.X r, ∃ p ∈ B.X r, z = aux_sym_4775 e s' p ∧
        (∃ γ : aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n, aux_sym_192 γ.1 γ.2 s = s') ∧ ∀ P ∈ f, eval (aux_sym_2838 η θ p) P = 0 := by
  choose d hd using fun P : f => hf P P.2
  obtain ⟨δ, hδ⟩ := Finite.exists_le d
  obtain ⟨ι, e1⟩ : ∃ ι : α × κ → α × κ → _, ∀ (s p : B.P r) i j, aux_sym_2838 (auxDef_12874 η) (aux_sym_2902.aux_sym_2838 e θ θ) (aux_sym_4775 e s p) (ι i j) =
      aux_sym_2838 η θ s i * aux_sym_2838 η θ p j := ⟨fun i j => (some (i.1, j.1), i.2, j.2), fun s p i j => by
    simp only [aux_sym_2838, aux_sym_4775, auxDef_12874, aux_eq_lem_6378, aux_eq_lem_15091, aux_sym_2902.aux_sym_2838, aux_eq_lem_9479, aux_eq_lem_11551, Option.elim]
    ring⟩
  have e2 : ∀ (s p : B.P r) i (P : f), eval (aux_sym_2838 (auxDef_12874 η) (aux_sym_2902.aux_sym_2838 e θ θ) (aux_sym_4775 e s p)) (rename (ι i) P.1) =
      aux_sym_2838 η θ s i ^ d P * eval (aux_sym_2838 η θ p) P.1 := fun s p i P => by
    rw [eval_rename, show aux_sym_2838 (auxDef_12874 η) (aux_sym_2902.aux_sym_2838 e θ θ) (aux_sym_4775 e s p) ∘ ι i = aux_sym_2838 η θ s i • aux_sym_2838 η θ p from funext (e1 s p i), aux_lem_5346 (hd P)]
  have n0 : ∀ p ∈ B.X r, ∃ i, aux_sym_2838 η θ p i ≠ 0 := fun p h =>
    let ⟨i, u⟩ := Function.ne_iff.1 (n1 _ h.1); let ⟨j, v⟩ := Function.ne_iff.1 (hb.model.ne _ h.2); ⟨(i, j), mul_ne_zero u v⟩
  refine ⟨(κ × κ) ⊕ ((α × κ) × f) ⊕ (α × κ) × (α × κ) × α × κ, inferInstance, δ + 1, fun s hs => ⟨Sum.elim (fun j => X (none, j)) (Sum.elim
      (fun i => rename (ι i.1) i.2.1) fun i => C (aux_sym_2838 η θ s i.1) * X (ι i.2.1 i.2.2) - C (aux_sym_2838 η θ s i.2.1) * X (ι i.1 i.2.2)),
    ?_, fun p m => ?_, ?_⟩⟩
  · rintro (j | i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [⟨1, le_add_self, isHomogeneous_X _ _⟩, ⟨_, (hδ i.2).trans le_self_add, (hd i.2).rename_isHomogeneous⟩,
      ⟨1, le_add_self, (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)⟩]
  · rintro (j | i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, e1]
    · simp only [aux_sym_2838, auxDef_12874, aux_sym_4775, aux_eq_lem_6378, aux_eq_lem_15091, Option.elim, if_true, zero_mul]
    · rw [e2, m _ i.2.2, mul_zero]
    · ring
  rintro ⟨T, y⟩ w u
  obtain ⟨y, y', rfl⟩ := aux_eq_lem_12433 e y
  obtain ⟨v2, v3⟩ := (q.2.1 _ _).1 w.2
  obtain ⟨T, T', rfl⟩ : ∃ s p, T = aux_sym_2836 s p := ⟨_, _, by_contra fun v => by
    obtain ⟨⟨i, aux_sym_5719⟩, j, aux_sym_3314⟩ := And.intro (Function.ne_iff.1 (hb.model.ne _ v2)) (Function.ne_iff.1 (hb.model.ne _ v3))
    have := u (.inl (i, j))
    rw [Sum.elim_inl, eval_X, aux_sym_2838, auxDef_12874, Option.elim, if_neg v, one_mul] at this
    simp only [aux_sym_2902.aux_sym_2838, aux_eq_lem_9479, aux_eq_lem_11551] at this
    exact mul_ne_zero aux_sym_5719 aux_sym_3314 this⟩
  obtain ⟨h_step_35123, h_step_5270⟩ := ((a.l.fld_172 g r g r).1 _ _).1.1 w.1
  change ∀ k, eval (aux_sym_2838 _ _ (aux_sym_4775 e (T, y) (T', y'))) _ = 0 at u
  obtain ⟨⟨i, v1⟩, ⟨i', v6⟩, j, h_step_12548⟩ := And.intro (n0 s hs) (And.intro (n0 (T, y) ⟨h_step_35123, v2⟩) (n0 (T', y') ⟨h_step_5270, v3⟩))
  refine ⟨(T, y), ⟨h_step_35123, v2⟩, (T', y'), ⟨h_step_5270, v3⟩, rfl, ?_, fun P m => ?_⟩
  · have aux_sym_5719 : aux_sym_2838 η θ (T, y) = (aux_sym_2838 η θ (T, y) i / aux_sym_2838 η θ s i) • aux_sym_2838 η θ s := funext fun k => by
      have := u (.inr (.inr (i, k, j)))
      simp only [Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, e1] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v1]
      exact mul_right_cancel₀ h_step_12548 (by linear_combination this)
    obtain ⟨v6, aux_sym_3314⟩ := aux_lem_12394 (u := η s.1) (v := θ s.2) ⟨_, fun v => v6 (by rw [aux_sym_5719, v, zero_smul]; rfl), aux_sym_5719⟩ (n1 _ h_step_35123)
      (hb.model.ne _ v2)
    obtain ⟨⟨γ, -, h_step_5270⟩, γ', -, h_step_12548⟩ := And.intro (s1 _ hs.1 _ h_step_35123 v6) ((hb.sep _ hs.2 _ v2).1 aux_sym_3314)
    exact ⟨(γ, γ'), Prod.ext h_step_5270.symm h_step_12548.symm⟩
  · have := u (.inr (.inl (i', ⟨P, m⟩)))
    rw [Sum.elim_inr, Sum.elim_inl, e2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ v6)
include x₀
omit a in
theorem aux_sym_7632 {z : ℂ → B₂.P (r + r)} (u : AuxNs4853 z) {s p : B.P r} (u0 : z 0 = aux_sym_4775 e s p) {Q : B.P r → Prop} (h : ∀ t ∈ ball (0 : ℂ) 1,
    ∃ s' ∈ B.X r, ∃ p ∈ B.X r, z t = aux_sym_4775 e s' p ∧ (∃ γ : aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n, aux_sym_192 γ.1 γ.2 s = s') ∧ Q p) : ∃ x : ℂ → B.P r, AuxNs4853 x ∧
      p = x 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, z t = aux_sym_4775 e s (x t) ∧ Q (x t)) ∧ ∀ n, mvpolyComplexDistDef_12 n (fun t => aux_decl_368 (z t)) → mvpolyComplexDistDef_12 n fun t => aux_decl_368 (x t) := by
  obtain ⟨φ, φ', k⟩ : ∃ φ φ' : _ → _, ∀ s ∈ B.X r, ∀ p ∈ B.X r, ∀ i, aux_decl_368 s i = aux_decl_368 (aux_sym_4775 e s p) (φ i) ∧ aux_decl_368 p i = aux_decl_368 (aux_sym_4775 e s p) (φ' i) :=
    ⟨Sum.map (Prod.map (aux_sym_6586 g r g r ∘ .inl) (aux_sym_6586 g r g r ∘ .inl)) (e ∘ .inl),
      Sum.map (Prod.map (aux_sym_6586 g r g r ∘ .inr) (aux_sym_6586 g r g r ∘ .inr)) (e ∘ .inr), fun s u p v => Sum.rec
        (fun i => ⟨congrFun₂ (aux_eq_lem_6378 s.1 p.1).symm i.1 i.2, congrFun₂ (aux_eq_lem_15091 s.1 p.1).symm i.1 i.2⟩) fun i =>
          ⟨((congrFun (aux_eq_lem_6504 q x₀.ch u.2 v.2) _).trans (aux_eq_lem_15578 _ _ (.inl i))).symm,
            ((congrFun (aux_eq_lem_6504 q x₀.ch u.2 v.2) _).trans (aux_eq_lem_15578 _ _ (.inr i))).symm⟩⟩
  choose! w aux_sym_3055 x x1 d1 d2 d3 using h
  replace k : ∀ t ∈ ball (0 : ℂ) 1, ∀ i, aux_decl_368 (w t) i = aux_decl_368 (z t) (φ i) ∧ aux_decl_368 (x t) i = aux_decl_368 (z t) (φ' i) := fun t m => by
    rw [d1 t m]; exact k _ (aux_sym_3055 t m) _ (x1 t m)
  have aux_sym_5663 : aux_sym_8435 fun t => aux_decl_368 (w t) := fun i => (aux_lem_21523 u _).congr fun t m => (k t m i).1
  have aux_sym_6133 : aux_sym_8435 fun t => aux_decl_368 (x t) := fun i => (aux_lem_21523 u _).congr fun t m => (k t m i).2
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨aux_sym_7310, h_step_35166⟩ := aux_eq_lem_11736 (u0.symm.trans (d1 0 z0))
  have := aux_lem_1816 (B := B) (r := r)
  have h_step_52562 : ∀ t ∈ ball (0 : ℂ) 1, z t = aux_sym_4775 e s (x t) := fun t m => by
    rw [d1 t m, aux_eq_lem_2597 x₀ (aux_sym_3055 t m) (aux_sym_3055 0 z0) (funext fun i =>
      (Set.countable_range fun γ : aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n => aux_decl_368 (aux_sym_192 γ.1 γ.2 s) i).isTotallyDisconnected _
        (Set.image_subset_iff.2 fun t w => (d2 t w).imp fun _ e => congrArg (aux_decl_368 · i) e)
        ((convex_ball _ _).isPreconnected.image _ (aux_sym_5663 i).continuousOn) ⟨t, m, rfl⟩ ⟨0, z0, rfl⟩), ← aux_sym_7310]
  exact ⟨x, ⟨⟨fun i => aux_sym_6133 (.inl i), fun t m => (x1 t m).1⟩, fun i => aux_sym_6133 (.inr i), fun t m => (x1 t m).2,
    u.2.2.2.imp fun t m => ⟨m.1, fun v => m.2 (by rw [h_step_52562 t m.1, v, h_step_52562 0 z0])⟩⟩, h_step_35166, fun t m => ⟨h_step_52562 t m, d3 t m⟩,
    fun n v j => (v (φ' ∘ j)).imp fun P o => ⟨o.1, fun t m => (congrArg (eval · P) (funext fun i => (k t m (j i)).2)).trans (o.2 t m)⟩⟩
include l1 aux_sym_4960
theorem aux_lem_27909 (y₀ : AuxStruct119) (two : aux_sym_7009) (aux_sym_9404 : aux_sym_2832.DetComplexDerivStruct g r M 𝒯) (hb : B.D.Base M θ h_step_53088) (h : ∀ (β : Type) [Fintype β] δ ε, 0 < ε →
      aux_sym_9729 (aux_sym_2838 (auxDef_12874 (aux_sym_2832.co M)) (aux_sym_2902.aux_sym_2838 e θ θ)) β δ ε {z | ∃ s p : B.P r, aux_sym_6687 PP c s ∧ aux_sym_6687 PP c p ∧ z = aux_sym_4775 e s p}) :
    aux_sym_2031 (aux_sym_2838 (aux_sym_2832.co M) θ) 𝔲 PP c fun (s : {s : B.P r // aux_sym_6687 PP c s}) => auxDef_1691 e 𝔲 s.1 := fun f ε hf hε => by
  classical
  obtain ⟨E₂, e₂, q₂⟩ := y₀.pd B.E B.E
  obtain ⟨aux_sym_8248, -⟩ := two g r B B B₂ e E₂ e₂ q q₂
  obtain ⟨β, _, δ, k⟩ := aux_sym_2835 a q (fun T h => let ⟨i, u⟩ := (aux_sym_9404.off T h).2 none; Function.ne_iff.2 ⟨_, u⟩) aux_sym_9404.sep hb hf
  refine (h β δ ε hε).imp fun C h ⟨s, hs⟩ _ N F aux_sym_10678 hF hc => ?_
  obtain ⟨f₂, f1, f2, aux_sym_2616⟩ := k s hs.aux_sym_208
  choose! l aux_sym_8407 aux_sym_6691 aux_sym_5404 using fun p m => (hF p m).2.2.2
  have aux_sym_9412 : Function.Injective (aux_sym_4775 e s) := fun _ _ v => (aux_eq_lem_11736 v).2
  obtain ⟨π, e2⟩ := aux_sym_9412.hasLeftInverse
  obtain ⟨_, m₁, _, m₂, u, z, u1, u0, aux_sym_8753, aux_sym_10939⟩ := h N (F.image (aux_sym_4775 e s)) (l ∘ π) f₂ aux_sym_10678 f1 (Finset.forall_mem_image.2 fun p m => by
      rw [Function.comp_apply, e2]
      exact ⟨⟨s, p, hs, (hF p m).1, rfl⟩, aux_sym_8407 p m, aux_sym_6691 p m, f2 p (hF p m).2.1⟩) (by rwa [Finset.card_image_of_injective _ aux_sym_9412])
  obtain ⟨⟨p, m, rfl⟩, p', m', rfl⟩ := And.intro (Finset.mem_image.1 m₁) (Finset.mem_image.1 m₂)
  rw [Function.comp_apply, e2] at u aux_sym_10939
  obtain ⟨x, x1, rfl, aux_sym_9368, aux_sym_9616⟩ := aux_sym_7632 x₀ q u1 u0 fun t w => aux_sym_2616 _ (aux_mem_lem_668 u1 t w) (aux_sym_8753 t w)
  refine ⟨x, x1, m, fun t w => (aux_sym_9368 t w).2, fun k v w => ?_⟩
  have L := (l1 _ (r + r) B₂).2
  have ad := (((L _ _).1 (aux_sym_8407 p' m')).2 _).1 u
  obtain ⟨aux_sym_6544, aux_sym_1186⟩ := (L _ _).1 ad
  obtain ⟨v3, aux_sym_5719⟩ := aux_sym_8084 a v (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 aux_sym_4960 _ (hF _ m).1.aux_sym_208).1).1
  obtain ⟨⟨k₂, aux_sym_5336, aux_sym_5555, -⟩, k₃, aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ := And.intro (aux_sym_8248 s hs.aux_sym_208 k _ v) (aux_sym_8248 s hs.aux_sym_208 _ _ v3)
  obtain ⟨v1, v2⟩ := aux_sym_8084 a aux_sym_5336 aux_sym_6544
  refine aux_lem_20438 (aux_sym_9616 _ (aux_sym_10939 k₂ aux_sym_5336 fun t o => aux_sym_5555.ge ⟨_, w t o, (aux_sym_9368 t o).1.symm⟩)) (Nat.add_le_add_left ((aux_le_lem_5516 l1 v1 aux_sym_3657 ?_).trans aux_sym_4183.le) 1)
  rw [v2, aux_sym_5555, aux_sym_9236, aux_sym_5719, ← aux_sym_1626 a l1 aux_sym_4960 (hF _ m').1.aux_sym_208 (aux_sym_5404 p' m' _ (hF _ m).1.aux_sym_208 ad) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  rintro _ ⟨⟨o, aux_sym_9003, rfl⟩, aux_sym_6212⟩
  exact ⟨o, ⟨aux_sym_9003, aux_sym_5404 p' m' o ((((l1 g r B).2 _ _).2 v).2.1 aux_sym_9003) ((aux_sym_1186 _).1 aux_sym_6212)⟩, rfl⟩
end AuxNs1671.J
