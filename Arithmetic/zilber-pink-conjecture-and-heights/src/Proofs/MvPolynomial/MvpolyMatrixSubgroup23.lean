import Proofs.MvPolynomial.MvpolyMatrixSubmodule53
import Proofs.MvPolynomial.MvpolyPolyMatrix187
import Proofs.Scheme.SchemeSubgroupComplex

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165
open Matrix Set aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 MvPolynomial
open AuxNs383.aux_sym_5238 (aux_sym_9434 aux_subset_lem_65)
open aux_sym_9078.F (aux_sym_4243)
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_sym_5701)
variable {D : AuxStruct54} {Γ Λ : Subgroup (aux_sym_5527 D.n)} {k w : ℕ} {u f : aux_sym_3583 D.n ℝ → ℂ} {V : Set (aux_sym_3583 D.n ℝ)}

theorem aux_lem_24731 (a : aux_sym_4778 D Γ k u) (b : aux_sym_4778 D Γ w f) : aux_sym_4778 D Γ (k + w) (u * f) := fun γ g y m => by
  rw [Pi.mul_apply, a γ g y m, b γ g y m, pow_add, mul_mul_mul_comm]; rfl
variable (D Λ w V) in
def auxDef_2142 : Prop := V ⊆ D.X ∧ ∀ y ∈ D.X, y ∉ V → ∃ u ∈ D.aux_sym_4913, aux_sym_4778 D Λ w u ∧ u y ≠ 0 ∧ ∀ x ∈ V, u x = 0
variable (v : aux_sym_6649)
include v
theorem aux_decl_446 (le : Λ ≤ D.aux_sym_5807 1) (nm : ∀ γ ∈ D.aux_sym_5807 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) {γ} (g : γ ∈ D.aux_sym_5807 1) (m : u ∈ D.aux_sym_4913)
    (l : aux_sym_4778 D Λ w u) : ∃ f ∈ D.aux_sym_4913, aux_sym_4778 D Λ w f ∧ ∀ y ∈ D.X, f y = 0 ↔ u (aux_sym_47 γ y) = 0 := by
  have K := (v.nu D).2 _ le_rfl
  refine ⟨(fun y => u (aux_sym_47 γ y)) * (D.aux_sym_9256 (aux_sym_364 D γ))⁻¹ ^ w, ?_, fun s a y b => ?_, fun y b =>
    mul_eq_zero.trans (or_iff_left (pow_ne_zero _ (inv_ne_zero (K.aux_sym_9316 ⟨γ, g⟩ b))))⟩
  · obtain ⟨C, n, n0, hC⟩ := K.dec
    exact mul_mem (aux_mem_lem_359 v.ho (aux_decl_416 v.lv g) m) (pow_mem (aux_mem_lem_2278 (k := 1) v.nu (aux_lem_14905 ((v.ho D).1 _) fun y b => K.aux_sym_9316 ⟨γ, g⟩ b)
      (aux_iff_lem_1129.2 ⟨max 1 C, fun y b => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem ⟨γ, g⟩ y b)
        rw [pow_one, ← K.aux_sym_3790 ⟨γ, g⟩ y b, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.aux_sym_9316 ⟨γ, g⟩ b))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem ⟨γ, g⟩ y b)))⟩)) w)
  · have e := l _ (nm γ g s a) _ (aux_sym_9938 v.lv g b)
    have e1 : D.aux_sym_9256 (aux_sym_364 D (γ * s)) y = D.aux_sym_9256 (aux_sym_364 D γ) (aux_sym_47 s y) * D.aux_sym_9256 (aux_sym_364 D s) y := (K.mul ⟨γ, g⟩ ⟨s, le a⟩ y b).2
    have e2 : D.aux_sym_9256 (aux_sym_364 D (γ * s * γ⁻¹ * γ)) y = D.aux_sym_9256 (aux_sym_364 D (γ * s * γ⁻¹)) (aux_sym_47 γ y) * D.aux_sym_9256 (aux_sym_364 D γ) y :=
      (K.mul ⟨_, le (nm γ g s a)⟩ ⟨γ, g⟩ y b).2
    have n1 : D.aux_sym_9256 (aux_sym_364 D γ) y ≠ 0 := K.aux_sym_9316 ⟨γ, g⟩ b
    have aux_sym_6544 : D.aux_sym_9256 (aux_sym_364 D γ) (aux_sym_47 s y) ≠ 0 := K.aux_sym_9316 ⟨γ, g⟩ (aux_sym_9938 v.lv (le a) b)
    rw [inv_mul_cancel_right, e1] at e2
    rw [aux_sym_10662, aux_sym_3653, aux_sym_10662, (eq_div_iff n1).2 e2.symm] at e
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, e, div_pow, mul_pow, inv_pow]
    field_simp
theorem exists_of_complex_lem_15 (aux_sym_10648 : AuxNs6120) {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (f : aux_sym_929 D 3 Λ) (w : ℕ) :
    ∃ N, ∀ V, auxDef_2142 D Λ w V → AuxNs200 D.X θ N (aux_sym_1032 (D.aux_sym_5807 3) V) := by
  classical
  obtain ⟨N, h⟩ := aux_sym_10648 D 3 κ θ 𝒯 three_pos dvd_rfl B Λ w f
  obtain ⟨T, t, r⟩ := aux_lem_184 f.2
  refine ⟨N, fun V ⟨a, b⟩ => ⟨{P | P.IsHomogeneous N ∧ ∀ x ∈ aux_sym_1032 (D.aux_sym_5807 3) V, eval (θ x) P = 0}, fun _ => And.left,
    Subset.antisymm (fun x m => ⟨m.elim fun _ ⟨g, _, i, e⟩ => e ▸ aux_sym_9938 v.lv g (a i), fun _ p => p.2 x m⟩)
      fun y m => by_contra fun n => ?_⟩⟩
  choose u u1 aux_sym_8753 aux_sym_10939 u4 using fun s : T => b _ (aux_sym_9938 v.lv (t s s.2) m.1) fun z => n ⟨_, inv_mem (t s s.2), _, z, (aux_sym_3653 _ y).symm⟩
  obtain ⟨P, p1, p2⟩ := h T u fun i => ⟨u1 i, aux_sym_8753 i⟩
  have q : ∀ (a : T → ℂ) x, eval (θ x) (eval (C ∘ a) P) = eval a (map (eval (θ x)) P) := fun a x => by
    rw [map_eval]; exact congrArg (eval · _) (funext fun _ => eval_C _)
  obtain ⟨γ, g, o⟩ := sum_eq_zero_of_submodule_complex_lem v (u := fun y i => u i y) f aux_sym_8753 m.1 ⊤ fun c _ => (p2 c y m.1).1 ((q c y).symm.trans (m.2 _ ⟨by
    rw [eval_eq']
    refine IsHomogeneous.sum _ _ _ fun d _ => (p1 d).mul (n := 0) ?_
    simpa only [map_prod, map_pow, Function.comp_apply] using isHomogeneous_C κ (∏ i, c i ^ d i), fun _ ⟨γ, g, x, i, e⟩ =>
      (q c _).trans ((p2 c _ (e ▸ aux_sym_9938 v.lv g (a i))).2 ⟨_, inv_mem g, by simp [e, aux_sym_3653, u4 _ x i]⟩)⟩))
  obtain ⟨β, i, s, j, rfl⟩ := r γ g
  have := o (Pi.single ⟨β, i⟩ 1) trivial
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, aux_sym_10662,
    aux_sym_8753 _ s j _ (aux_sym_9938 v.lv (t β i) m.1)] at this
  exact mul_ne_zero (pow_ne_zero _ (((v.nu D).2 _ le_rfl).aux_sym_9316 ⟨s, aux_mem_lem_1826 v.lv (aux_decl_416 v.lv (f.1 j))⟩
    (aux_sym_9938 v.lv (t β i) m.1))) (aux_sym_10939 ⟨β, i⟩) this

theorem aux_sym_250 (zp : auxDef_11364) (fb : auxDef_11671) (sc : complexDef_115) (aux_sym_3836 : auxDef_10081) (aux_sym_10648 : AuxNs6120) (aux_sym_7769 : auxDef_4049) (dg : auxDef_13858) (c2 : subgroupComplexIInterDef) (aux_sym_10091 : complexIInterDef)
    (S : aux_sym_10109) (ar : AuxNs326 D.L D.y₀ Γ) : auxDef_122 D.L D.y₀ Γ := by
  have h := aux_sym_5190 v ar
  refine ⟨fun V ⟨T, t, e⟩ => ?_, fun δ => ?_⟩
  · obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h.n.wf (range fun δ : ℕ => {J ∈ D.X | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, AuxNs2025 D.L D.y₀ Γ k f},
      ∀ B, AuxNs564 D.L D.y₀ J B → f B = 0}) (range_nonempty _)
      (forall_mem_range.2 fun δ => h.e ▸ ⟨_, fun f a => t f a.1, rfl⟩)
    refine ⟨δ, _, fun _ => And.right, e.trans (Subset.antisymm (fun J j => ⟨j.1, fun f a => j.2 f a.1⟩) fun J j =>
      ⟨j.1, fun f a => (t f a).elim fun k b => (m ⟨δ + k, rfl⟩ (fun J j => ⟨j.1, fun f a => j.2 f
        ⟨a.1, a.2.imp fun _ z => ⟨z.1.trans le_self_add, z.2⟩⟩⟩) j).2 f ⟨a, k, le_add_self, b⟩⟩)⟩
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨Λ, g1, aux_sym_2187, le, aux_sym_4912, nm, c, c', -, n, -⟩ := aux_sym_6199 v.n1 v.aux_sym_6806 v.p2 v.lv v.aux_sym_10622 v.aux_sym_9982 v.ho v.aux_sym_6886 v.aux_sym_4243 v.sp B ar
  have a := aux_sym_5190 v (aux_sym_4329 v.lv (Γ := Λ) ⟨le.trans g1, ⟨Subgroup.relIndex_ne_zero_trans c.fin.index_ne_zero
    ((v.aux_sym_9982 D).1 3 three_pos).2.index_ne_zero⟩⟩)
  have mv : ∀ S, AuxNs5216 D.L D.y₀ Λ S → ∀ γ ∈ D.aux_sym_5807 1, AuxNs5216 D.L D.y₀ Λ (aux_sym_47 γ '' S) := by
    rintro _ ⟨U, a, b, rfl⟩ γ g
    obtain ⟨U', a', e⟩ := aux_eq_lem_7843 v.lv g a
    exact ⟨U', a', e ▸ b.image _, (aux_eq_lem_16542 nm g _).trans (congrArg _ e)⟩
  obtain ⟨k₀, aux_sym_5270, aux_sym_4002⟩ := B.full
  obtain ⟨N, hN⟩ := exists_of_complex_lem_15 v aux_sym_10648 B ⟨aux_sym_4912, c.fin⟩ (k₀ * δ)
  obtain ⟨C, hC⟩ := sc _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (aux_sym_3750 v zp fb B) N
  obtain ⟨C', up⟩ := (aux_sym_3836 _ _ _ _ _ _ _ _ D.aux_sym_1043 c n (fun S h γ => mv S h _ (aux_sym_2187 γ.2))
    (fun S => by simpa only [aux_sym_4919] using aux_lem_31090 aux_sym_4912 S) (a.snd v)).2 C
  have aux_sym_2730 : ∀ V ∈ {V | auxDef_2142 D Λ (k₀ * δ) V}, aux_sym_9078.F.aux_sym_223 D.X (aux_sym_3597 D Λ) V ∧ (∀ γ : D.aux_sym_5807 3, auxDef_2142 D Λ (k₀ * δ) (aux_sym_47 γ.1 '' V)) ∧
      ∀ V' ∈ {V | auxDef_2142 D Λ (k₀ * δ) V}, auxDef_2142 D Λ (k₀ * δ) (V ∩ V') := fun V b => ⟨(a.cl V).2 ⟨aux_sym_9434.2 ⟨b.1, fun y i j =>
      (b.2 y i j).imp fun _ z => ⟨z.1, z.2.2⟩⟩, of_subgroup_lem_10.2 fun γ g x i => by_contra fun j =>
      let ⟨_, _, aux_sym_8753, aux_sym_10939, u4⟩ := b.2 _ (aux_sym_9938 v.lv (aux_sym_4912 g) (b.1 i)) j
      aux_sym_10939 ((aux_sym_8753 γ g x (b.1 i)).trans (mul_eq_zero_of_right _ (u4 x i)))⟩,
    fun γ => ⟨forall_mem_image.2 fun x i => aux_sym_9938 v.lv γ.2 (b.1 i), fun y i j => by
      obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, u4⟩ := b.2 _ (aux_sym_9938 v.lv γ⁻¹.2 i) fun z => j ⟨_, z, aux_sym_3653 γ.1⁻¹ y⟩
      obtain ⟨f, f1, f2, aux_sym_2616⟩ := aux_decl_446 v a.g1 nm (aux_sym_2187 γ⁻¹.2) u1 aux_sym_8753
      exact ⟨f, f1, f2, mt (aux_sym_2616 y i).1 aux_sym_10939, forall_mem_image.2 fun x z => (aux_sym_2616 _ (aux_sym_9938 v.lv γ.2 (b.1 z))).2
        ((congrArg u (aux_sym_3653 γ.1 x)).trans (u4 x z))⟩⟩,
    fun V' b' => ⟨inter_subset_left.trans b.1, fun y i j => (not_and_or.1 j).elim
      (fun j => (b.2 y i j).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun x s => z.2.2.2 x s.1⟩)
      fun j => (b'.2 y i j).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun x s => z.2.2.2 x s.2⟩⟩⟩
  replace up := up _ fun V b => ⟨(aux_sym_2730 V b).1, (aux_sym_2730 V b).2.1, (aux_sym_2730 V b).2.2, (aux_sym_4919 _ V).symm ▸ hC _ (hN V b)⟩
  obtain ⟨N', dg⟩ := dg _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (aux_sym_3750 v zp fb B) N
  obtain ⟨-, u1, aux_sym_8753, -⟩ := c2 _ _ _ _ _ _ _ _ D.aux_sym_1043 c n (fun S h γ => mv S h _ (aux_sym_2187 γ.2))
    (fun S => by simpa only [aux_sym_4919] using aux_lem_31090 aux_sym_4912 S) (a.snd v)
  obtain ⟨aux_sym_10939, -, -, u4⟩ := c2 _ _ _ _ _ _ _ _ (AuxNs5216 D.L D.y₀ Γ) c' n (fun S h γ => mv S h _ (g1 γ.2))
    (fun S => by simpa only [aux_sym_4919] using aux_lem_31090 le S) (a.snd v)
  have := c'.fin
  choose b aux_sym_10091 using aux_sym_10091 D Γ _ _ _ ar B N' (Γ ⧸ Λ.subgroupOf Γ) fun q => q.out
  obtain ⟨C₁, c1⟩ := (finite_range b).bddAbove
  obtain ⟨F, d1, d2, d3⟩ := aux_sym_7769 D
  refine ⟨C' + C₁, fun V ⟨T, t, e⟩ => ?_⟩
  have cl : aux_sym_9078.F.aux_sym_223 D.X (aux_sym_3597 D Γ) V := h.e ▸ ⟨T, fun f i => (t f i).imp fun _ => And.right, e⟩
  have aux_sym_4640 : auxDef_2142 D Λ (k₀ * δ) V := ⟨fun _ i => (e.le i).1, fun y i j => by
      obtain ⟨f, f1, G, f2, aux_sym_2616⟩ : ∃ f ∈ T, ∃ G, AuxNs564 D.L D.y₀ y G ∧ f G ≠ 0 := by
        by_contra! z
        exact j (e.ge ⟨i, z⟩)
      obtain ⟨k, l, b⟩ := t f f1
      obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (d3 Γ g1 k).1 f b
      obtain ⟨s, -, q⟩ := d2 y G f2
      obtain ⟨r, p⟩ := Function.ne_iff.1 (B.model.ne y i)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
      obtain ⟨x1, aux_sym_9368⟩ := (aux_sym_4002 m fun x => (S.C D).θ 3 x r ^ m).2 ⟨_, isHomogeneous_X_pow r m, by simp⟩
      exact ⟨_, mul_mem (pow_mem (aux_mem_lem_2278 v.nu aux_sym_8407 aux_sym_5404) k₀) (show _ ∈ aux_sym_5355 D from x1), mul_add k₀ k m ▸ aux_lem_24731
        (aux_lem_18473 (fun γ g => aux_sym_6691 γ (le g)) k₀) fun γ g => aux_sym_9368 γ (aux_sym_4912 g), mul_ne_zero
          (pow_ne_zero _ (right_ne_zero_of_mul (q Γ k f b ▸ aux_sym_2616))) (pow_ne_zero _ p), fun x z => mul_eq_zero_of_left
            (pow_eq_zero_iff aux_sym_5270.ne' |>.2 ((e.le z).2 f f1 _ (d1 x (e.le z).1))) _⟩⟩
  unfold auxDef_1201 aux_sym_3781 dim aux_decl_20 auxDef_14139
  rw [h.e]
  refine ⟨(((aux_sym_3836 _ _ _ _ _ _ _ _ (AuxNs5216 D.L D.y₀ Γ) c' n (fun S h γ => mv S h _ (g1 γ.2)) (fun S => by
    simpa only [aux_sym_4919] using aux_lem_31090 le S) (a.snd v)).1 V cl).trans (up V aux_sym_4640)).trans (Nat.cast_le.2 le_self_add), fun W w => ?_⟩
  obtain ⟨Y, y, rfl⟩ := aux_sym_10939 V W cl w
  obtain ⟨V', i, j⟩ := u1 _ aux_sym_2730 V aux_sym_4640 Y y
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := dg _ ((aux_sym_4919 _ V').symm ▸ hN V' i) _ j
  have z : aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 ((S.C D).θ 3)) Z := let ⟨T, a, e⟩ := aux_sym_7014; ⟨(fun P x => eval ((S.C D).θ 3 x) P) '' T,
    forall_mem_image.2 fun P m => ⟨N', P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, o⟩ := u4 Z Y ((c.cl Z).1 z).1 (aux_sym_8753 Z Y z y.1 aux_sym_619)
  obtain ⟨R, r1, r2⟩ := aux_sym_10091 s Z aux_sym_7014
  exact ⟨_, ⟨R, fun f m => (r1 f m).imp fun _ l => ⟨l.1.trans ((c1 ⟨s, rfl⟩).trans le_add_self), l.2⟩, (aux_sym_4919 _ _).trans r2⟩, o⟩

end aux_sym_6671.AuxNs165
