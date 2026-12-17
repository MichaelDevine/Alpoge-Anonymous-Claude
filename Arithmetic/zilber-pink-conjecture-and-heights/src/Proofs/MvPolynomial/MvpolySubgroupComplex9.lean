import Proofs.MvPolynomial.MvpolyPolyMatrix162
import Proofs.Finset.FinsetIUnionLe
import Proofs.Matrix.MatrixDetSubmoduleEq26
import Proofs.Matrix.MatrixDetFinrankEq20
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B.AuxNs1994
open Set MvPolynomial AuxNs383.Top
open AuxNs383.aux_sym_5538 (aux_iff_lem_658)
open aux_sym_3620 (AuxNs781 complexDef_231)
open aux_sym_3620.U (Sub aux_sym_4123 AuxNs34)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
open aux_sym_9078
variable {g M b b' : ℕ} {Y : Set (aux_sym_3628 g)}
theorem of_mvpoly_complex_lem_14 {κ : Type} {P : MvPolynomial κ ℂ} (l : b ≤ b') (h : AuxNs781 univ b P) : AuxNs781 univ b' P :=
  ⟨h.1.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.2⟩
theorem aux_sym_3433 (l : b ≤ b') (h : complexDef_231 univ M b Y) : complexDef_231 univ M b' Y := h.imp fun _ k => ⟨fun P m => of_mvpoly_complex_lem_14 l (k.1 P m), k.2⟩
theorem eval_eq_zero_lem_13 (h : complexDef_231 univ M b Y) {Θ} (t : AuxNs781 univ b Θ) : complexDef_231 univ M b {σ ∈ Y | eval (aux_sym_9136 M σ) Θ = 0} := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨insert Θ 𝒢, forall_mem_insert.2 ⟨t, a⟩, Set.ext fun σ => ⟨fun m => ⟨m.1.1, forall_mem_insert.2 ⟨m.2, m.1.2⟩⟩,
    fun m => ⟨⟨m.1, fun P u => m.2 P (.inr u)⟩, m.2 Θ (.inl rfl)⟩⟩⟩
theorem aux_lem_22682 (h : complexDef_231 univ M b Y) : aux_sym_223 (complexDef_327 M) Y := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨(fun P τ => eval (aux_sym_9136 M τ) P) '' 𝒢, image_subset_iff.2 fun P m => let ⟨⟨k, _, u⟩, v⟩ := a P m; ⟨k, P, u, v, rfl⟩,
    Set.ext fun σ => and_congr_right fun _ => by rw [forall_mem_image]⟩
theorem aux_exists_lem_57 (no : F.AuxStruct322 (aux_sym_5808 g) (complexDef_327 M)) (h : aux_sym_223 (complexDef_327 M) Y) : ∃ b, complexDef_231 univ M b Y := by
  obtain ⟨s, k⟩ := aux_iff_lem_658.1 h
  obtain ⟨Z, ⟨⟨b, c⟩, l⟩, m⟩ := no.wf {Z | (∃ b, complexDef_231 univ M b Z) ∧ Y ⊆ Z} ⟨aux_sym_5808 g, ⟨0, ∅, by simp, by simp⟩, s⟩
    fun Z z => z.1.elim fun _ => aux_lem_22682
  refine ⟨b, (l.antisymm fun σ u => by_contra fun n => ?_) ▸ c⟩
  obtain ⟨_, ⟨e, P, p, q, rfl⟩, v, w⟩ := k σ ((aux_iff_lem_658.1 (aux_lem_22682 c)).1 u) n
  exact v (m ⟨⟨_, eval_eq_zero_lem_13 (aux_sym_3433 (le_max_left b e) c) ⟨⟨e, le_max_right b e, p⟩, q⟩⟩, fun x y => ⟨l y, w x y⟩⟩ (sep_subset _ _) u).2
theorem aux_sym_4919 (aux_sym_1247 : AuxNs459) (E : Set (aux_sym_3628 g)) : E ⊆ aux_sym_1032 (aux_sym_472 g M) E := fun x u => ⟨1, one_mem _, x, u, (aux_eq_lem_2299 aux_sym_1247 x).symm⟩

theorem aux_sym_8235 (f : aux_sym_3620.aux_sym_4831) (alg : auxDef_11124) : AuxNs6788 := fun g M a C S V L _ le aux_sym_3750 s c l o => by
  obtain ⟨-, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := f.fld_1254 _ _ _ (f.fld_1818 _ _ _ _ _ (f.fld_1549 g M _ L.1)).1
  have d : dim (complexDef_327 M) S < g ^ 2 + 2 := by
    obtain ⟨τ, t⟩ := s.2.1
    have u := (aux_iff_lem_658.1 s.1).1
    obtain ⟨-, -, 𝔰, a, b, e⟩ := (f.fld_2942 g τ).2.2.2 (u t)
    obtain ⟨n, w, -⟩ := (f.fld_2942 g τ).2.1 𝔰 a
    refine ((aux_sym_9071 _ _ (u.trans ((b.symm.trans w).le.trans (aux_sym_4919 f.fld_1768 _)))).trans_eq (((alg g M _ L.1).1 𝔰 τ n).2.trans e)).trans_lt
      (Nat.div_lt_of_lt_mul ?_)
    nlinarith [Nat.le_mul_self g]
  obtain ⟨t1, t2, aux_sym_9222⟩ := aux_le_lem_57 (O := fun Z => {W | aux_sym_4123 M Z W}) (T := fun Y => {W | aux_sym_4123 M V W ∧ W ⊆ Y}) (P := fun Y => Sub M Y ∧ Y ⊆ S)
    (aux_sym_9729 := complexDef_231 univ M) (r := dim (complexDef_327 M)) (a := a) le aux_sym_3433 aux_sym_3750 (fun b Y u p y => (em (Y ⊆ V)).imp (fun v W w => ⟨w.1.1, w.2, fun W' i j k => w.1.2.2 W' i j (k.trans v)⟩)
      fun v => by
        obtain ⟨Θ, t, ⟨σ, m, n⟩, z⟩ := o.2 Y p.1 p.2 v
        have k := eval_eq_zero_lem_13 y (of_mvpoly_complex_lem_14 u t)
        refine ⟨_, k, fun W w => have i := w.2.1.trans (sep_subset _ _)
          ⟨⟨w.1, i.trans p.2⟩, (aux_sym_9878 W w.1).2 Y p.1 ⟨i, fun j => n (w.2.1 (j m)).2⟩⟩, fun W w => ?_⟩
        obtain ⟨q, e⟩ := aux_sym_6544 _ (aux_lem_22682 k)
        obtain ⟨Z, i, j⟩ := (aux_sym_1186 _ q fun _ h => h.1.1.1).2 W w.1.1 fun x h => e.le ⟨w.2 h, z x ⟨w.2 h, w.1.2.1 h⟩⟩
        exact mem_biUnion (show aux_sym_4123 M _ Z from ⟨i.1.1, i.1.2, fun W' r s t => absurd (i.2 ⟨r, t⟩ s.1) s.2⟩) ⟨w.1, j⟩)
    _ a S le_rfl ⟨s, subset_rfl⟩ c d
  have e : {W | aux_sym_4123 M V W} ⊆ {W | aux_sym_4123 M V W ∧ W ⊆ S} := fun W w => ⟨w, w.2.1.trans l⟩
  exact ⟨t1.subset e, (ncard_le_ncard e t1).trans t2, fun W w => aux_sym_3433 (Nat.le_self_pow (by simp) _) (aux_sym_9222 W (e w))⟩

theorem aux_sym_6591 (f : aux_sym_3620.aux_sym_4831) (aux_sym_3490 : aux_sym_1764) (aux_sym_3939 : compactDef_3) (L : AuxNs34 g M) {𝔥 : Lie g} {τ} (h : aux_sym_7570 𝔥 τ) (t1 : AuxNs5216 (aux_sym_472 g M) Y)
    (t2 : Y ⊆ aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔥)) : ∃ 𝔨 ≤ 𝔥, (aux_sym_108 𝔨).Nonempty ∧ Y = aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔨) := by
  have aux_sym_1247 := f.fld_1768
  obtain ⟨aux_sym_10648, aux_sym_1682, -, ad, -⟩ := (f.fld_2942 g τ).2.1 𝔥 h
  obtain ⟨𝔨, x, aux_sym_5336, rfl⟩ := ((f.fld_2350 g M _ L.1).1 Y).1 t1
  obtain ⟨s, s1, s2⟩ := ((aux_sym_3939 g 𝔥 τ aux_sym_10648).2 (aux_sym_472 g M)).2 𝔨 x ((f.fld_2942 g x).2.1 𝔨 aux_sym_5336).1 (aux_sym_1682 ▸ (aux_sym_4919 aux_sym_1247 _).trans t2)
  obtain ⟨c1, -, c2⟩ := f.fld_2676 g _ ((aux_sym_1247 g).2.1 s⁻¹).1
  obtain ⟨h_step_22272, c⟩ := c1 𝔨
  obtain ⟨-, -, aux_sym_8407, aux_sym_6691, -⟩ := (c2 𝔨 h_step_22272 c).2.2 x aux_sym_5336.1
  obtain ⟨-, aux_sym_5404, -, aux_sym_9087, -⟩ := (f.fld_2942 g _).2.1 h_step_22272 (aux_sym_8407 aux_sym_5336)
  rw [← aux_sym_5404, ← _root_.funext ((aux_sym_1247 g).1 (s⁻¹).1)] at aux_sym_6691
  rw [← aux_sym_1682] at s2
  have aux_sym_4226 : aux_sym_108 (h_step_22272 ⊓ 𝔥) = aux_sym_108 h_step_22272 := (aux_lem_11839 inf_le_left).antisymm fun y u => by
    obtain ⟨m1, aux_sym_1112⟩ := (aux_sym_3490 g).2.2.2.2 y u.1
    refine aux_lem_11839 (le_inf (aux_sym_1112 _ ((aux_sym_9087 y).1 u).2.2) (aux_sym_1112 _ ((ad y).1 ?_).2.2)) ((((f.fld_2942 g y).2.1 _ m1).2.2.2.1 y).2 m1)
    obtain ⟨z, aux_sym_7014, rfl⟩ := aux_sym_6691.superset u
    obtain ⟨z', aux_sym_619, rfl⟩ := s2 aux_sym_7014
    rwa [aux_sym_3653 aux_sym_1247 s aux_sym_619.1]
  refine ⟨h_step_22272 ⊓ 𝔥, inf_le_right, aux_sym_4226.symm ▸ ⟨_, (aux_sym_9087 _).2 (aux_sym_8407 aux_sym_5336)⟩, aux_sym_4226.symm ▸ Subset.antisymm
    (fun _ ⟨t, t1, y, aux_sym_2778, e⟩ => ⟨t * s, mul_mem t1 s1, _, aux_sym_6691.subset ⟨y, aux_sym_2778, rfl⟩, by
      rw [← aux_eq_lem_2185 aux_sym_1247 _ _ aux_sym_2778.1, mul_inv_cancel_right, e]⟩) fun _ ⟨t, t1, y, aux_sym_2778, e⟩ => ?_⟩
  obtain ⟨z, aux_sym_7014, rfl⟩ := aux_sym_6691.superset aux_sym_2778
  exact ⟨t * s⁻¹, mul_mem t1 (inv_mem s1), z, aux_sym_7014, e.trans (aux_eq_lem_2185 aux_sym_1247 _ _ aux_sym_7014.1).symm⟩
end

open aux_sym_6671
open aux_sym_9078 (aux_sym_472 complexDef_327)
theorem eq_of_subgroup_lem_18 {D : AuxStruct54} {Λ : Subgroup (aux_sym_5527 D.n)} (aux_sym_1524 : ∀ γ ∈ Λ, auxDef_4889 D.L D.y₀ γ) {k f} (h : AuxNs2025 D.L D.y₀ Λ k f) :
    aux_sym_1032 Λ (aux_sym_3459 D f) = aux_sym_3459 D f := by
  have o : ∀ y : aux_sym_3583 D.n ℝ, aux_sym_47 1 y = y := fun y => by simp [aux_sym_47]
  refine Subset.antisymm ?_ fun y m => ⟨1, one_mem _, y, m, (o y).symm⟩
  rintro _ ⟨γ, l, y, m, rfl⟩
  refine ⟨(aux_sym_1524 γ l).2.le ⟨y, m.1, rfl⟩, fun B b => (h.inv _ (inv_mem l) _ B b).symm.trans (m.2 _ ?_)⟩
  have := aux_sym_2281.AuxNs2912.complex_lem_254 (aux_sym_1524 _ (inv_mem l)) b
  rwa [← aux_sym_122.aux_sym_10662, inv_mul_cancel, o] at this

theorem aux_sym_7180 (f : aux_sym_3620.aux_sym_4831) (l1 : aux_sym_9078.AuxNs382) (aux_sym_3490 : aux_sym_9078.aux_sym_1764) (aux_sym_3939 : aux_sym_9078.compactDef_3) (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_8060 : aux_sym_2281.auxDef_2992) (aux_sym_2028 : aux_sym_2281.auxDef_4074) : auxDef_12483 := by
  intro D g m c τ M Λ a w F aux_sym_4565 L lam aux_sym_9440 wl aux_sym_1254 off aux_sym_3750
  have aux_sym_1247 := f.fld_1768
  have aux_sym_5355 := f.fld_1549 g M _ L.1
  have no := (f.fld_1818 _ _ _ _ _ aux_sym_5355).1
  have s0 := (f.fld_2746 _ _ _ _ _ _ _ _ _ aux_sym_5355 (f.fld_438 g M _ L.1 L.2)).1
  have inv := (f.fld_1605 g M _ L.1).2.2.2.2.2.1
  obtain ⟨x1, aux_sym_9368, -⟩ := aux_sym_2028 _ _ _ _ _ c D.mem
  have aux_sym_3129 := aux_sym_4565 _ (mem_connectedComponentIn D.mem)
  have on : ∀ σ ∈ aux_sym_9078.aux_sym_108 c.aux_sym_260, ∃ x ∈ D.X, τ x = σ := fun σ h =>
    let ⟨x, u, o⟩ := aux_sym_8060 _ _ _ _ _ c D.mem σ h; ⟨x, u, (l1 g).2.1 (aux_sym_4565 x u).1.1 h.1 ((aux_sym_4565 x u).2.trans o.2.symm)⟩
  have aux_sym_1524 : ∀ γ ∈ Λ, auxDef_4889 D.L D.y₀ γ := fun γ h => let ⟨_, _, t⟩ := (lam.1 γ).1 h; (((lv D 3).1 γ).1 t.1).1
  have aux_sym_3354 : ∀ γ ∈ Λ, ∀ x ∈ D.X, aux_sym_47 γ x ∈ D.X := fun γ h x u => (aux_sym_1524 γ h).2.le ⟨x, u, rfl⟩
  have key : ∀ E ⊆ D.X, aux_decl_11 D.X τ (aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (τ '' E)) = aux_sym_1032 Λ E := fun E h => Set.ext fun x => by
    constructor
    · rintro ⟨u, δ, d, _, ⟨y, v, rfl⟩, e⟩
      obtain ⟨γ, t⟩ := lam.2 δ d y (h v) x u e
      have l := (lam.1 γ).2 ⟨δ, d, t⟩
      exact ⟨γ, l, y, v, aux_sym_2281.B.aux_injective_lem_323 c ((aux_sym_4565 x u).2.symm.trans ((congrArg aux_sym_9078.aux_sym_822 (e.trans (t.2 y (h v)).symm)).trans
        (aux_sym_4565 _ (aux_sym_3354 γ l y (h v))).2))⟩
    · rintro ⟨γ, l, y, v, rfl⟩
      obtain ⟨δ, d, t⟩ := (lam.1 γ).1 l
      exact ⟨aux_sym_3354 γ l y (h v), δ, d, _, ⟨y, v, rfl⟩, t.2 y (h v)⟩
  have im : ∀ 𝔨 ≤ c.aux_sym_260, ∀ U, (∀ σ x, c.aux_sym_9773 σ x → (σ ∈ aux_sym_9078.aux_sym_108 𝔨 ↔ x ∈ aux_sym_108 D.L D.y₀ U)) → τ '' aux_sym_108 D.L D.y₀ U = aux_sym_9078.aux_sym_108 𝔨 :=
    fun 𝔨 l U k => Subset.antisymm (image_subset_iff.2 fun x u => (k _ x (aux_sym_4565 x u.1)).2 u) fun σ u => by
      obtain ⟨x, v, rfl⟩ := on σ (aux_lem_11839 l u)
      exact ⟨x, (k _ x (aux_sym_4565 x v)).1 u, rfl⟩
  have hS : aux_sym_9078.AuxNs5216 (aux_sym_472 g M) (aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (aux_sym_9078.aux_sym_108 c.aux_sym_260)) := ⟨_, ⟨_, aux_sym_3129.1⟩, rfl⟩
  have aux_sym_4665 : ∀ x ∈ D.X, τ x ∈ aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (aux_sym_9078.aux_sym_108 c.aux_sym_260) := fun x u => aux_sym_4919 aux_sym_1247 _ (aux_sym_4565 x u).1
  have sp : ∀ Y, AuxNs5216 D.L D.y₀ Λ Y ↔ ∃ T, aux_sym_9078.AuxNs5216 (aux_sym_472 g M) T ∧ T ⊆ aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (aux_sym_9078.aux_sym_108 c.aux_sym_260) ∧ Y = aux_decl_11 D.X τ T := by
    refine fun Y => ⟨fun ⟨U, s, n, e⟩ => ?_, fun ⟨T, t1, t2, e⟩ => ?_⟩
    · obtain ⟨𝔨, l, k⟩ := x1 U s
      have i := im 𝔨 l U k
      exact ⟨_, ⟨𝔨, i ▸ n.image τ, rfl⟩, fun _ ⟨s, u, x, v, e⟩ => ⟨s, u, x, aux_lem_11839 l v, e⟩,
        e.trans ((key _ (sep_subset _ _)).symm.trans (congrArg (fun E => aux_decl_11 D.X τ (aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) E)) i))⟩
    · obtain ⟨𝔨, l, n, rfl⟩ := aux_sym_6591 f aux_sym_3490 aux_sym_3939 L (aux_sym_2281.B.aux_decl_282 aux_sym_3490 aux_sym_3129) t1 t2
      obtain ⟨U, s, k⟩ := aux_sym_9368 𝔨 l n
      rw [← im 𝔨 l U k] at n e
      exact ⟨U, s, n.of_image, e.trans (key _ (sep_subset _ _))⟩
  have le : ∀ Z Z', aux_sym_9078.aux_sym_223 (complexDef_327 M) Z → aux_sym_9078.aux_sym_223 (complexDef_327 M) Z' → Z ⊆ aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (aux_sym_9078.aux_sym_108 c.aux_sym_260) →
      aux_decl_11 D.X τ Z ⊆ aux_decl_11 D.X τ Z' → Z ⊆ Z' := fun Z Z' z z' u v σ h => by
    obtain ⟨s, s1, y, aux_sym_2778, rfl⟩ := u h
    obtain ⟨x, t, rfl⟩ := on y aux_sym_2778
    exact (inv Z' z').subset ⟨s, s1, _, (v ⟨t, (inv Z z).subset ⟨s⁻¹, inv_mem s1, _, h, (aux_sym_3653 aux_sym_1247 s aux_sym_2778.1).symm⟩⟩).2, rfl⟩
  have cS := aux_iff_lem_658.1 (s0.1 _ hS).1
  generalize aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (aux_sym_9078.aux_sym_108 c.aux_sym_260) = S at *
  have mk : ∀ T : Set (aux_sym_2504 D.L D.y₀ → ℂ), (∀ f ∈ T, ∃ k, AuxNs2025 D.L D.y₀ Λ k f) →
      aux_sym_9078.aux_sym_223 (complexDef_327 M) {σ ∈ S | ∀ f ∈ T, σ ∈ aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (τ '' aux_sym_3459 D f)} ∧
      aux_decl_11 D.X τ {σ ∈ S | ∀ f ∈ T, σ ∈ aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (τ '' aux_sym_3459 D f)} =
        {J ∈ aux_sym_94 D.L D.y₀ | ∀ f ∈ T, ∀ B, AuxNs564 D.L D.y₀ J B → f B = 0} := fun T t => by
    have z : ∀ f ∈ T, aux_decl_11 D.X τ (aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (τ '' aux_sym_3459 D f)) = aux_sym_3459 D f := fun f u => (t f u).elim fun _ k =>
      (key _ (sep_subset _ _)).trans (eq_of_subgroup_lem_18 aux_sym_1524 k)
    refine ⟨aux_iff_lem_658.2 ⟨(sep_subset _ _).trans cS.1, fun σ u n => ?_⟩, Set.ext fun x => and_congr_right fun u =>
      ⟨fun v f i => ((z f i).le ⟨u, v.2 f i⟩).2, fun v => ⟨aux_sym_4665 x u, fun f i => ((z f i).ge ⟨u, v f i⟩).2⟩⟩⟩
    by_cases s : σ ∈ S
    · obtain ⟨f, i, j⟩ := not_forall₂.1 fun v => n ⟨s, v⟩
      obtain ⟨k, q⟩ := t f i
      exact ((aux_iff_lem_658.1 (off k f q).1).2 σ u j).imp fun _ v => ⟨v.1, v.2.1, fun y r => v.2.2 y (r.2 f i)⟩
    · exact (cS.2 σ u s).imp fun _ v => ⟨v.1, v.2.1, fun y r => v.2.2 y r.1⟩
  rintro V ⟨T₀, t₀, e₀⟩
  refine ⟨(aux_exists_lem_57 no (mk T₀ t₀).1).elim fun b k => ⟨_, (congrArg (AuxNs200 D.L D.y₀ Λ (w b)) ((mk T₀ t₀).2.trans e₀.symm)).mp (aux_sym_1254 b _ k)⟩,
    fun δ ⟨T, t, e⟩ => ?_⟩
  clear e₀
  obtain ⟨v1, v2⟩ := mk T fun f u => (t f u).imp fun _ k => k.2
  obtain ⟨f1, f2, aux_sym_2616⟩ := aux_sym_3750 δ _ (sep_subset _ _) ⟨v1, fun Y y s n => by
    obtain ⟨f, i, j⟩ := not_forall₂.1 fun v : ∀ f ∈ T, Y ⊆ aux_sym_9078.aux_sym_1032 (aux_sym_472 g M) (τ '' aux_sym_3459 D f) => n fun σ u => ⟨s u, fun f i => v f i u⟩
    obtain ⟨k, l, q⟩ := t f i
    exact ((off k f q).2 Y y s j).imp fun Θ v => ⟨of_mvpoly_complex_lem_14 (aux_sym_9440 l) v.1, v.2.1, fun σ u => v.2.2 σ ⟨u.1, u.2.2 f i⟩⟩⟩
  have i := aux_sym_369 (X := D.X) (τ := τ) (aux_sym_995 := aux_sym_223 D.L D.y₀ Λ) (h_step_21961 := aux_sym_9078.aux_sym_223 (complexDef_327 M)) (S := S) (fun Z z => (aux_exists_lem_57 no z).elim fun b k => (aux_sym_1254 b Z k).imp fun _ u =>
    ⟨fun f i => (u.1 f i).imp fun _ k => k.2, u.2⟩) (fun Y ⟨T, t, e⟩ => ⟨_, (mk T t).1, sep_subset _ _, (mk T t).2.trans e.symm⟩)
    le no.empty no.union sp hS (fun T t => (s0.1 T t).1) s0.2 (f.fld_1254 _ _ _ no).2.2.2.1 v1 (sep_subset _ _)
  rw [v2, ← e] at i
  refine ⟨(f1.image _).subset i, (ncard_le_ncard i (f1.image _)).trans ((ncard_image_le f1).trans (f2.trans (wl _))), fun Y y => ?_⟩
  obtain ⟨W, u, rfl⟩ := i y
  exact ⟨_, aux_sym_1254 _ W (aux_sym_2616 W u), ⟨y.1, subset_rfl⟩, fun _ v _ => v.2⟩

end aux_sym_4729.B.AuxNs1994
