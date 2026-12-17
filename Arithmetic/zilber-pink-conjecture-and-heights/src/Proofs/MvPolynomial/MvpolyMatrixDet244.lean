import Proofs.Matrix.MatrixFinrankSubmodule54
import Proofs.Scheme.SchemeMvpolyMatrix5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165
open Matrix Set aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 MvPolynomial
open AuxNs383.aux_sym_5238 (aux_sym_9434 aux_subset_lem_65)
open aux_sym_9078.F (aux_sym_4243 AuxNs156)

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝓕 : Set (A → ℂ)} {c c' δ : ℕ} {V V' : Set A}
theorem AuxNs1384.mono (h : AuxNs1384 θ c V) (l : V' ⊆ V) : AuxNs1384 θ c V' := fun S a => h S (a.trans l)
theorem AuxNs1384.le (h : AuxNs1384 θ c V) (l : c ≤ c') : AuxNs1384 θ c' V := fun S a b => (h S a b).trans l
theorem aux_lem_1580 (h : ∀ p ∈ V, AuxNs1384 θ c V) : AuxNs1384 θ c V := fun S a =>
  S.eq_empty_or_nonempty.elim (fun z _ => by simp [z]) fun ⟨p, u⟩ => h p (a u) S a
theorem AuxNs1384.aux_lem_9 (h : AuxNs1384 θ c V) (h' : AuxNs1384 θ c' V') : AuxNs1384 θ (c + c') (V ∪ V') := fun S a b => by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := S) (· ∈ V)]
  have k := fun (P : A → Prop) p (u : p ∈ S.filter P) q (w : q ∈ S.filter P) => b p (Finset.mem_filter.1 u).1 q (Finset.mem_filter.1 w).1
  exact add_le_add (h _ (fun _ u => (Finset.mem_filter.1 u).2) (k _))
    (h' _ (fun _ u => (a (Finset.mem_filter.1 u).1).resolve_left (Finset.mem_filter.1 u).2) (by convert k fun p => p ∉ V))
theorem aux_sym_8070 (n1 : aux_sym_9078.F.aux_sym_10678) (n : aux_sym_9078.F.AuxStruct322 X 𝓕) {T : Set A → Prop} (t0 : T ∅) (t1 : ∀ Y Z W, T Y → T Z → W ⊆ Y ∪ Z → T W)
    (v : aux_sym_9078.F.aux_sym_223 X 𝓕 V) (h : ¬ T V) :
    ∃ W ⊆ V, aux_sym_9078.F.auxDef_14139 X 𝓕 W ∧ ∀ W', aux_sym_9078.F.aux_sym_223 X 𝓕 W' → ¬ W ⊆ W' → ¬ T (W \ W') := by
  obtain ⟨W, ⟨a, b, c⟩, m⟩ := n.wf {W | aux_sym_9078.F.aux_sym_223 X 𝓕 W ∧ W ⊆ V ∧ ¬ T W} ⟨V, v, subset_rfl, h⟩ fun _ u => u.1
  have k : ∀ Y, aux_sym_9078.F.aux_sym_223 X 𝓕 Y → ¬ W ⊆ Y → T (W ∩ Y) := fun Y y z => by_contra fun t =>
    z ((m ⟨(n1 _ _ _ n).1 W Y a y, inter_subset_left.trans b, t⟩ inter_subset_left).trans inter_subset_right)
  exact ⟨W, b, ⟨a, nonempty_iff_ne_empty.2 fun z => c (z ▸ t0), fun Y Z y z l => by_contra fun t => c (t1 _ _ _
    (k Y y (not_or.1 t).1) (k Z z (not_or.1 t).2) fun p u => (l u).imp (And.intro u) (And.intro u))⟩,
    fun Y y z t => c (t1 _ _ _ (k Y y z) t (inter_union_diff W Y).ge)⟩
variable (θ δ) in
def aux_sym_235 {r : ℕ} (y : Fin r → A) : Prop :=
  ∀ P : Fin r → MvPolynomial κ ℂ, (∀ i, (P i).IsHomogeneous δ) → (of fun i l => eval (θ (y l)) (P i)).det = 0
theorem aux_decl_443 [Fintype κ] (δ : ℕ) : ∃ μ : ℕ, ∀ V, AuxNs200 X θ δ V → ∃ r ≤ μ, ∃ y : Fin r → A, (∀ l, y l ∈ X) ∧
    V = {p ∈ X | aux_sym_235 θ δ (Fin.cons p y : Fin (r + 1) → A)} := by
  refine ⟨Module.finrank ℂ (restrictTotalDegree κ ℂ δ), fun V ⟨T, t, e⟩ => ?_⟩
  have aux_sym_2926 : Module.finrank ℂ (restrictTotalDegree κ ℂ δ) ∈ upperBounds {r | ∃ y : Fin r → A, (∀ l, y l ∈ V) ∧ ¬ aux_sym_235 θ δ y} := by
    rintro r ⟨y, -, d⟩
    obtain ⟨P, d⟩ := not_forall.1 d
    obtain ⟨p, d⟩ := Classical.not_imp.1 d
    simpa using (LinearIndependent.of_comp (v := fun i => (⟨P i, (mem_restrictTotalDegree _ _ _).2 (p i).totalDegree_le⟩ :
      restrictTotalDegree κ ℂ δ)) ((LinearMap.pi fun l => (aeval (θ (y l))).toLinearMap).comp (Submodule.subtype _))
      (linearIndependent_rows_of_det_ne_zero d)).fintype_card_le_finrank
  have m := Nat.sSup_mem (s := {r | ∃ y : Fin r → A, (∀ l, y l ∈ V) ∧ ¬ aux_sym_235 θ δ y}) ⟨0, Fin.elim0, nofun, fun d => one_ne_zero (det_fin_zero.symm.trans (d Fin.elim0 nofun))⟩ ⟨_, aux_sym_2926⟩
  obtain ⟨y, a, d⟩ := id m
  refine ⟨_, aux_sym_2926 m, y, fun l => (e.le (a l)).1, Subset.antisymm (fun p u => ⟨(e.le u).1, by_contra fun z =>
    (Nat.lt_succ_self _).not_ge (le_csSup ⟨_, aux_sym_2926⟩ ⟨_, Fin.cases u a, z⟩)⟩) fun p u => e.ge ⟨u.1, fun Q q => by_contra fun z =>
      d fun P w => ?_⟩⟩
  have := u.2 (Fin.cons Q P) (Fin.cases (t Q q) w)
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun l _ => by simp [(e.le (a l)).2 Q q], add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (by simpa using z)
end

variable {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D'.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {𝓕 : Set (aux_sym_3583 D.n ℝ → ℂ)} {𝓖 : Set (aux_sym_3583 E.n ℝ → ℂ)} {δ r : ℕ}
structure aux_sym_8954 (D D' : AuxStruct54) (π : aux_sym_3583 D.n ℝ → aux_sym_3583 D'.n ℝ) : Prop where
  mem : ∀ x ∈ D.X, π x ∈ D'.X
  aux_sym_5355 : ∀ f ∈ D'.aux_sym_4913, (fun x => f (π x)) ∈ D.aux_sym_4913
  eqv : ∀ γ ∈ D.aux_sym_5807 3, ∃ β ∈ D'.aux_sym_5807 3, ∀ x, π (aux_sym_47 γ x) = aux_sym_47 β (π x)
theorem aux_sym_8954.comp {π ρ} (a : aux_sym_8954 D D' π) (b : aux_sym_8954 E D ρ) : aux_sym_8954 E D' fun z => π (ρ z) :=
  ⟨fun z u => a.mem _ (b.mem z u), fun f u => b.aux_sym_5355 _ (a.aux_sym_5355 f u), fun γ u =>
    let ⟨β, w, k⟩ := b.eqv γ u; (a.eqv β w).imp fun _ t => ⟨t.1, fun z => (congrArg π (k z)).trans (t.2 _)⟩⟩
variable (v : aux_sym_6649)
include v
theorem aux_decl_305 (h : auxDef_688 e) : aux_sym_8954 E D (fun z i => z (e (.inl i))) ∧ aux_sym_8954 E D' fun z i => z (e (.inr i)) := by
  refine ⟨⟨fun z u => ?_, fun _ => mem_of_complex_lem_82 h v.ch, fun γ u => ?_⟩, fun z u => ?_, fun _ => mem_of_complex_lem_200 h v.ch, fun γ u => ?_⟩
  · obtain ⟨x, y, rfl⟩ := aux_sym_1815 e z
    exact (aux_eq_lem_4363 x y).symm ▸ ((aux_iff_lem_1557 h x y).1 u).1
  · obtain ⟨α, a, β, -, rfl⟩ := (aux_lem_18236 h v γ).1 u
    exact ⟨α, a, fun z => by obtain ⟨x, y, rfl⟩ := aux_sym_1815 e z; rw [aux_eq_lem_1239, aux_eq_lem_4363, aux_eq_lem_4363]⟩
  · obtain ⟨x, y, rfl⟩ := aux_sym_1815 e z
    exact (aux_eq_lem_14707 x y).symm ▸ ((aux_iff_lem_1557 h x y).1 u).2
  · obtain ⟨α, -, β, a, rfl⟩ := (aux_lem_18236 h v γ).1 u
    exact ⟨β, a, fun z => by obtain ⟨x, y, rfl⟩ := aux_sym_1815 e z; rw [aux_eq_lem_1239, aux_eq_lem_14707, aux_eq_lem_14707]⟩
theorem aux_sym_9569 (D' : AuxStruct54) (r : ℕ) : ∃ (D : AuxStruct54) (π : Fin r → aux_sym_3583 D.n ℝ → aux_sym_3583 D'.n ℝ), (∀ l, aux_sym_8954 D D' (π l)) ∧
    ∀ y : Fin r → aux_sym_3583 D'.n ℝ, (∀ l, y l ∈ D'.X) → ∃ x ∈ D.X, (fun l => π l x) = y := by
  induction r with
  | zero => exact ⟨D', Fin.elim0, nofun, fun _ _ => ⟨_, aux_sym_363 D', funext nofun⟩⟩
  | succ r ih =>
    obtain ⟨D, π, a, b⟩ := ih
    obtain ⟨E, e, h⟩ := aux_decl_266 D D'
    refine ⟨E, Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)),
      Fin.cases (aux_decl_305 v h).2 fun l => (a l).comp (aux_decl_305 v h).1, fun y u => ?_⟩
    obtain ⟨x, w, k⟩ := b (fun l => y l.succ) fun l => u _
    exact ⟨_, (aux_iff_lem_1557 h x _).2 ⟨w, u 0⟩, funext (Fin.cases (aux_eq_lem_14707 _ _) fun l => (congrArg (π l) (aux_eq_lem_4363 _ _)).trans (congrFun k l))⟩
variable (B : D'.Base 3 θ 𝒯) (a : AuxNs34 D (D.aux_sym_5807 3) 𝓕)
include B a
theorem aux_mem_lem_237 {π : Fin r → aux_sym_3583 D.n ℝ → aux_sym_3583 D'.n ℝ} (p : ∀ l, aux_sym_8954 D D' (π l)) :
    aux_sym_9078.F.aux_sym_223 D.X 𝓕 {x ∈ D.X | aux_sym_235 θ δ fun l => π l x} := by
  refine (a.cl _).2 ⟨aux_sym_9434.2 ⟨fun _ u => u.1, fun x u n => ?_⟩, of_subgroup_lem_10.2 fun γ g x u => ⟨aux_sym_9938 v.lv g u.1, fun P w => ?_⟩⟩
  · obtain ⟨P, d⟩ := not_forall.1 fun z => n ⟨u, z⟩
    obtain ⟨w, d⟩ := Classical.not_imp.1 d
    refine ⟨fun x => (of fun i l => eval (θ (π l x)) (P i)).det, ?_, d, fun y t => t.2 P w⟩
    simp only [det_apply', of_apply]
    exact aux_sym_5526 (R := aux_sym_5355 D) fun s _ => mul_mem (mem_of_complex_lem_118 _) (prod_lem_85 (R := aux_sym_5355 D) fun l _ => (p l).aux_sym_5355 _ (mvpoly_eval_mem_of_complex_lem_3 B.aux_sym_5811 _))
  · choose β b k using fun l => (p l).eqv γ g
    choose s _ t using fun l => (B.sep _ ((p l).mem x u.1) _ (aux_sym_9938 v.lv (b l) ((p l).mem x u.1))).2 ⟨_, b l, rfl⟩
    simp only [k, t, fun i => aux_eq_lem_10476 (w i)]
    exact (det_mul_row (fun l => s l ^ δ) _).trans (mul_eq_zero_of_right _ (u.2 P w))
variable (h : auxDef_688 e) (b : AuxNs34 E (E.aux_sym_5807 3) 𝓖) {Z : Set (aux_sym_3583 D.n ℝ)} {W : Set (aux_sym_3583 E.n ℝ)} (w : aux_sym_9078.F.auxDef_14139 E.X 𝓖 W)
include h b w
theorem aux_decl_602 (fb : auxDef_11671) (z : aux_sym_9078.F.auxDef_14139 D.X 𝓕 Z) (l : ∀ x y, aux_sym_5035 e x y ∈ W → x ∈ Z) :
    ∃ (m c : ℕ) (W' : Set (aux_sym_3583 E.n ℝ)), aux_sym_9078.F.aux_sym_223 E.X 𝓖 W' ∧ ¬ W ⊆ W' ∧ aux_sym_9078.F.dim E.X 𝓖 W ≤ aux_sym_9078.F.dim D.X 𝓕 Z + m ∧
      (∀ x y, aux_sym_5035 e x y ∈ W \ W' → ∃ F, aux_sym_9078.F.auxDef_14139 D'.X (aux_sym_4243 θ) F ∧ y ∈ F ∧ (∀ t ∈ F, aux_sym_5035 e x t ∈ W) ∧
        m ≤ aux_sym_9078.F.dim D'.X (aux_sym_4243 θ) F) ∧ (m = 0 → ∀ x, AuxNs1384 θ c {y | aux_sym_5035 e x y ∈ W \ W'}) := by
  obtain ⟨_, η, 𝒰, B'⟩ := v.aux_sym_10261 D 3 three_pos dvd_rfl
  have e1 := a.e.symm.trans (aux_sym_862 v B').e
  have e2 := b.e.symm.trans (b.congr fun W => (v.aux_sym_9240 D D' E e h 3 _ _ η 𝒰 θ 𝒯 three_pos dvd_rfl B' B W).symm).e
  unfold aux_sym_9078.F.auxDef_14139 at z w
  unfold aux_sym_9078.F.dim aux_sym_9078.F.aux_decl_20 aux_sym_9078.F.auxDef_14139
  rw [e1] at z ⊢
  rw [e2] at w ⊢
  exact fb _ _ _ _ _ _ _ _ (aux_sym_5035 e) η θ _ 𝒰 𝒯 B'.model B.model (aux_sym_1815 e) (fun x y => ⟨aux_iff_lem_1557 h x y, eq_of_complex_lem_867 η θ⟩) Z W z w l
theorem aux_sym_4865 {x y F V} (d : ∀ Y, aux_sym_9078.F.aux_sym_223 D.X 𝓕 Y → (∀ x y, aux_sym_5035 e x y ∈ W → x ∈ Y) → Z ⊆ Y)
    (f : aux_sym_9078.F.auxDef_14139 D'.X (aux_sym_4243 θ) F) (u : y ∈ F) (l : F ⊆ aux_sym_120 e x W) (l' : F ⊆ V) (m : 1 ≤ aux_sym_9078.F.dim D'.X (aux_sym_4243 θ) F)
    (m' : aux_sym_9078.F.dim E.X 𝓖 W ≤ aux_sym_9078.F.dim D.X 𝓕 Z + aux_sym_9078.F.dim D'.X (aux_sym_4243 θ) F) (j : ¬ AuxNs156 D'.X θ D'.aux_sym_3023 V y) :
    E.sd (aux_sym_5035 e x y) + aux_sym_9078.F.aux_sym_3781 D.X 𝓕 D.aux_sym_1043 Z < D.sd x + aux_sym_9078.F.aux_sym_3781 E.X 𝓖 E.aux_sym_1043 W := by
  have a' := aux_sym_862 v B
  obtain ⟨T, t⟩ := (b.snd v).2 W w
  obtain ⟨G, g, rfl, k⟩ := aux_sym_110 h v (aux_lem_18236 h v) a' b t.1.1 f (fun _ s => t.1.2 (l s)) u
  have i := a.aux_sym_4565 _ _ (L.aux_lem_4423 (aux_lem_18702 h g))
  have aux_sym_5336 := aux_le_lem_2222 (X := D.X) (𝓕 := 𝓕) (aux_lem_29455 (aux_lem_18702 h g)) (d _ i.1.1 fun p q s => by
    obtain ⟨γ, c, z, o, s⟩ := t.1.2 s
    obtain ⟨α, c', β, -, rfl⟩ := (aux_lem_18236 h v γ).1 c
    obtain ⟨p', q', rfl⟩ := aux_sym_1815 e z
    rw [aux_eq_lem_1239] at s
    exact ⟨α, c', p', ⟨((aux_iff_lem_1557 h _ _).1 o.1).1, aux_iff_lem_412.2 ⟨_, (congrArg (· ∈ aux_sym_4713 G) (aux_eq_lem_2964 _ _ _ _)).mp o.2⟩⟩, ((aux_iff_lem_1301 _ _ _ _).1 s).1⟩)
  have n := (aux_eq_lem_11792 h g).1
  obtain ⟨aux_sym_5555, aux_sym_3657⟩ := (v.aux_sym_9088 D' _ y).2 n
  have aux_sym_9236 := (v.aux_sym_10256 D' _ y (L.aux_lem_24833 n (L.aux_lem_4423 (L.aux_lem_32166 n.1)))).2.2.2.2.2.2.1
  rw [AuxStruct54.slice, L.aux_eq_lem_4102, inf_inf_distrib_right] at aux_sym_9236
  rw [AuxStruct54.slice, AuxStruct54.slice, aux_sym_9236] at aux_sym_3657
  have aux_sym_4183 := aux_le_lem_6047 h g
  have o : ∀ p ∈ F, aux_sym_9078.F.dim D'.X (aux_sym_4243 θ) (D'.aux_sym_3023 p) = D'.sd p := fun p s =>
    (a'.aux_sym_4565 _ p (L.aux_lem_4423 (L.aux_lem_32166 (aux_subset_lem_65 f.1 s)))).2
  have aux_sym_7150 : ¬ D'.aux_sym_5355 (aux_sym_6806 e G ⊔ D'.aux_decl_364 y) y ≤ D'.sd y + aux_sym_9078.F.dim D'.X (aux_sym_4243 θ) F := fun z => j ⟨F, f, u, l', m, fun p s => by
    rw [o p s, o y u]
    exact ((a'.aux_lem_26632 v (aux_lem_29455 aux_sym_5555) (aux_subset_lem_64 (fun _ c => And.intro c.1 (L.aux_sym_2070.2 le_sup_left c.2)) (k s))).trans
      (a'.aux_sym_4565 _ _ (L.aux_lem_4423 aux_sym_5555)).2.le).trans z⟩
  rw [aux_lem_29336 v.n1 b.n t, (b.aux_sym_4565 _ _ (L.aux_lem_4423 g)).2, aux_eq_lem_15062 h g]
  rw [i.2] at aux_sym_5336
  change aux_sym_9078.F.aux_sym_3781 D.X 𝓕 D.aux_sym_1043 Z ≤ _ at aux_sym_5336
  omega

end aux_sym_6671.AuxNs165
