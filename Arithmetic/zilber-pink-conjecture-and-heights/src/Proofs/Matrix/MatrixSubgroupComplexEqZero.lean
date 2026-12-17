import Proofs.Scheme.SchemeSubgroupComplex
import Proofs.MvPolynomial.MvpolyMatrixDet244
import Proofs.MvPolynomial.MvpolyPolyMatrix187

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165.AuxNs3579
open Matrix Set aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279
open AuxNs383.aux_sym_5238 (aux_sym_9434)
open aux_sym_6671.aux_sym_10665 (aux_sym_364)
open aux_sym_6671.L (aux_sym_7426 aux_eq_lem_9070)

theorem eq_zero_of_complex_lem_66 {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (n : aux_sym_9078.F.AuxStruct322 X 𝓕) (h : aux_sym_9078.F.aux_sym_223 X 𝓕 W) :
    ∃ T ⊆ 𝓕, T.Finite ∧ W = {τ ∈ X | ∀ f ∈ T, f τ = 0} := by
  obtain ⟨S, s, rfl⟩ := h
  obtain ⟨_, ⟨T, t, f, rfl⟩, m⟩ := n.wf {Y | ∃ T ⊆ S, T.Finite ∧ Y = {τ ∈ X | ∀ f ∈ T, f τ = 0}} ⟨_, ∅, empty_subset _, finite_empty, rfl⟩
    fun _ ⟨T, t, _, e⟩ => ⟨T, t.trans s, e⟩
  exact ⟨T, t.trans s, f, Subset.antisymm (fun _ u => ⟨u.1, fun g a => u.2 g (t a)⟩) fun τ u => ⟨u.1, fun g a =>
    (m ⟨insert g T, insert_subset a t, f.insert g, rfl⟩ (fun _ w => ⟨w.1, fun g' a' => w.2 g' (mem_insert_of_mem _ a')⟩) u).2 g (mem_insert ..)⟩⟩
theorem aux_mem_lem_215 (v : aux_sym_6649) {E : AuxStruct54} {Δ} (a : AuxNs326 E.L E.y₀ Δ) {R} (c : aux_sym_9078.F.aux_sym_223 E.X E.aux_sym_4913 R) (i : aux_sym_1032 (E.aux_sym_5807 3) R = R)
    {S : Set (aux_sym_5527 E.n)} (s : S ⊆ Δ) : aux_sym_9078.F.aux_sym_223 E.X (aux_sym_3597 E Δ) (aux_sym_1032 Δ {z ∈ R | ∀ g ∈ S, aux_sym_47 g z ∈ R}) := by
  obtain ⟨le, Λ, -, f1, aux_sym_2616, nm⟩ := (v.aux_sym_9982 E).2 Δ a
  obtain ⟨T, t1, t2⟩ := aux_lem_184 (Λ := Λ) (H := Δ) ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le) f1.2.1⟩
  obtain ⟨c1, c2⟩ := aux_sym_9434.1 c
  refine ((aux_sym_5190 v a).cl _).2 ⟨aux_sym_9434.2 ⟨fun _ ⟨g, u, z, w, e⟩ => e ▸ aux_sym_9938 v.lv (le u) (c1 w.1), fun τ u n => ?_⟩,
    of_subgroup_lem_10.2 fun γ u _ ⟨g, u', z, w, e⟩ => ⟨_, mul_mem u u', z, w, by rw [e, AuxStruct23.aux_sym_10662]⟩⟩
  choose! f g1 g2 aux_sym_8244 using fun t (w : t ∈ T) => show ∃ f ∈ aux_sym_5355 E, f (aux_sym_47 t τ) ≠ 0 ∧ ∀ z ∈ R, (∀ g ∈ S, aux_sym_47 g z ∈ R) → f z = 0 by
    have m := aux_sym_9938 v.lv (le (t1 t w)) u
    by_cases o : aux_sym_47 t τ ∈ R
    · obtain ⟨g, p, q⟩ : ∃ g ∈ S, aux_sym_47 g (aux_sym_47 t τ) ∉ R := by_contra fun z => n ⟨_, inv_mem (t1 t w), _,
        ⟨o, fun g p => by_contra fun q => z ⟨g, p, q⟩⟩, (AuxStruct23.aux_sym_3653 t τ).symm⟩
      obtain ⟨f, b, b', d⟩ := c2 _ (aux_sym_9938 v.lv (le (s p)) m) q
      exact ⟨_, aux_mem_lem_359 v.ho (a.1 g (s p)) b, b', fun z _ k => d _ (k g p)⟩
    · exact (c2 _ m o).imp fun f b => ⟨b.1, b.2.1, fun z k _ => b.2.2 z k⟩
  refine ⟨fun z => ∏ t ∈ T, f t (aux_sym_47 t z), prod_lem_85 (R := aux_sym_5355 E) fun t w => aux_mem_lem_359 v.ho (a.1 t (t1 t w)) (g1 t w), Finset.prod_ne_zero_iff.2 g2, ?_⟩
  rintro _ ⟨g, w, z, k, rfl⟩
  obtain ⟨t, p, l, q, e⟩ := t2 _ (inv_mem w)
  refine Finset.prod_eq_zero p ?_
  rw [← AuxStruct23.aux_sym_10662, show t * g = l⁻¹ by rw [← inv_inv g, e, _root_.mul_inv_rev, mul_inv_cancel_left]]
  refine aux_sym_8244 t p _ (of_subgroup_lem_10.1 i _ (aux_sym_2616.1 (inv_mem q)) z k.1) fun g' p' => ?_
  rw [← AuxStruct23.aux_sym_10662, ← inv_mul_cancel_right (g' * l⁻¹) g', AuxStruct23.aux_sym_10662]
  exact of_subgroup_lem_10.1 i _ (aux_sym_2616.1 (nm _ (le (s p')) _ (inv_mem q))) _ (k.2 g' p')

theorem aux_lem_17096 : auxDef_12017 := fun v aux_sym_9439 D Γ κ _ θ 𝒯 ar B N ι _ γ s => by
  obtain ⟨μ, hu⟩ := aux_decl_443 (X := D.X) (θ := θ) N
  suffices ∀ r, ∃ C, ∀ y : Fin r → _, (∀ l, y l ∈ D.X) → ∀ Z, Z = {p ∈ D.X | aux_sym_235 θ N (Fin.cons p y : Fin (r + 1) → _)} →
      complexDef_231 D.L D.y₀ Γ C (aux_sym_1032 Γ (Z ∩ ⋂ q ∈ s, aux_sym_47 (γ q).1 '' Z)) by
    choose C c using this
    refine ⟨(Finset.range (μ + 1)).sup C, fun Z z => ?_⟩
    obtain ⟨r, l, y, a, b⟩ := hu Z z
    exact (c r y a Z b).imp fun T t => ⟨fun f u => (t.1 f u).imp fun k w =>
      ⟨w.1.trans (Finset.le_sup (f := C) (Finset.mem_range.2 (Nat.lt_succ_of_le l))), w.2⟩, t.2⟩
  intro r
  obtain ⟨P, π, p1, p2⟩ := aux_sym_9569 v D r
  obtain ⟨E, e, h⟩ := aux_decl_266 P D
  have a3 := fun D => aux_sym_4329 v.lv ((v.aux_sym_9982 D).1 3 three_pos)
  obtain ⟨Δ, g, a⟩ := aux_exists_lem_158 h v (a3 P) ar
  obtain ⟨R, c, i, m⟩ : ∃ R, aux_sym_9078.F.aux_sym_223 E.X E.aux_sym_4913 R ∧ aux_sym_1032 (E.aux_sym_5807 3) R = R ∧ ∀ x ∈ P.X, ∀ p,
      aux_sym_5035 e x p ∈ R ↔ p ∈ D.X ∧ aux_sym_235 θ N (Fin.cons p fun l => π l x : Fin (r + 1) → _) := by
    obtain ⟨c, i⟩ := ((aux_sym_5190 v (a3 E)).cl _).1 (aux_mem_lem_237 (δ := N) v B (aux_sym_5190 v (a3 E)) (π := Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)))
      (Fin.cases (aux_decl_305 v h).2 fun l => (p1 l).comp (aux_decl_305 v h).1))
    refine ⟨_, c, i, fun x w p => and_congr ((aux_iff_lem_1557 h x p).trans (and_iff_right w)) (iff_of_eq (congrArg (aux_sym_235 θ N) (funext fun l => ?_)))⟩
    cases l using Fin.cases
    exacts [aux_eq_lem_14707 (e := e) x p, congrArg (π _) (aux_eq_lem_4363 (e := e) x p)]
  obtain ⟨T, t1, t2, aux_sym_9222⟩ := eq_zero_of_complex_lem_66 (aux_sym_5190 v a).n (aux_mem_lem_215 v a c i (S := (fun q => aux_sym_352 e 1 (γ q).1⁻¹) '' s)
    (forall_mem_image.2 fun q _ => (g _).2 ⟨1, one_mem _, _, inv_mem (γ q).2, rfl⟩))
  choose! k aux_sym_5336 using fun f (u : f ∈ T) => t1 u
  obtain ⟨C, hC⟩ := (t2.image k).bddAbove
  refine ⟨C, fun y u Z z => ?_⟩
  obtain ⟨x, w, rfl⟩ := p2 y u
  obtain ⟨Φ, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_9439 D
  have aux_sym_6713 : aux_sym_10665.aux_decl_156 P x ≠ 0 := fun o => by
    obtain ⟨_, _, q⟩ := (v.nu P).1
    exact (q x w).not_gt (by simp [o])
  have aux_sym_7167 : P.aux_sym_9256 (aux_sym_7426 ℂ 1) x = 1 := by
    have := (aux_sym_7843 v.fr (aux_decl_416 v.lv (one_mem (P.aux_sym_5807 1))) w).2 (aux_sym_10665.aux_sym_6806 P x)
    rw [AuxStruct23.aux_sym_324, show aux_sym_10665.aux_sym_6806 P x * aux_sym_364 P 1 = _ from (congrArg _ aux_eq_lem_9070).trans (mul_one _)] at this
    exact (left_eq_mul₀ (norm_ne_zero_iff.1 aux_sym_6713)).1 this
  choose! F f1 f2 using fun f (u : f ∈ T) => (aux_sym_5404 Γ (aux_sym_5190 v ar).g1 (k f)).2 (fun p => f (aux_sym_5035 e x p))
    (aux_mem_lem_982 h v.ch ((v.aux_sym_6886 E Δ (aux_sym_5190 v a).g1).1 (t1 u)) w).1 (fun β m p q => by
      have := (aux_sym_5336 f u).2.1 _ ((g _).2 ⟨1, one_mem _, β, m, rfl⟩) _ ((aux_iff_lem_1557 h x p).2 ⟨w, q⟩)
      rwa [aux_eq_lem_1239, AuxStruct23.aux_sym_324, aux_sym_364, aux_lem_32126, complex_eq_lem_499 h v.ch w q, aux_sym_7167, one_mul] at this) ((aux_sym_5336 f u).2.2.elim fun C o => ⟨C / aux_sym_10665.aux_decl_156 P x ^ k f, fun p q => by
      have := o _ ((aux_iff_lem_1557 h x p).2 ⟨w, q⟩)
      rw [aux_sym_10665.aux_decl_156, aux_sym_10665.aux_sym_6806, aux_eq_lem_6504 h v.ch w q, show -star (aux_sym_5035 e _ _) = _ from aux_eq_lem_10637 _ _ fun t : ℂ => -star t, complex_eq_lem_179 h, complex_eq_lem_499 h v.ch w q, norm_mul,
        mul_pow, mul_comm (_ ^ k f), ← mul_assoc] at this
      exact (le_div_iff₀ (pow_pos ((norm_nonneg _).lt_of_ne' aux_sym_6713) _)).2 this⟩)
  replace m : ∀ p, p ∈ Z ↔ aux_sym_5035 e x p ∈ R := fun p => by rw [z]; exact (m x w p).symm
  refine ⟨F '' T, forall_mem_image.2 fun f u => ⟨_, hC ⟨f, u, rfl⟩, f1 f u⟩, Set.ext fun p => Iff.trans ?_ ((Set.ext_iff.1 aux_sym_9222 (aux_sym_5035 e x p)).trans
    ((and_congr_left' ((aux_iff_lem_1557 h x p).trans (and_iff_right w))).trans (and_congr_right fun q => ⟨fun o => forall_mem_image.2 fun f u G b => ?_,
      fun o f u => (f2 f u p q).symm.trans (o _ ⟨f, u, rfl⟩ _ (aux_sym_8407 p q))⟩)))⟩
  · refine ⟨fun ⟨β, o, p', q, r⟩ => ⟨_, (g _).2 ⟨1, one_mem _, β, o, rfl⟩, aux_sym_5035 e x p', ⟨(m _).1 q.1, forall_mem_image.2 fun j l => ?_⟩, by
      rw [aux_eq_lem_1239, AuxStruct23.aux_sym_324, r]⟩, fun ⟨δ, o, z', q, r⟩ => ?_⟩
    · obtain ⟨t, l', rfl⟩ := mem_iInter₂.1 q.2 j l
      rwa [aux_eq_lem_1239, AuxStruct23.aux_sym_324, AuxStruct23.aux_sym_3653, ← m]
    obtain ⟨α, aux_sym_9003, β, aux_sym_6212, rfl⟩ := (g δ).1 o
    obtain ⟨x', p', rfl⟩ := aux_sym_1815 e z'
    rw [aux_eq_lem_1239, aux_iff_lem_1301] at r
    have n : ∀ t, aux_sym_5035 e x' t ∈ R → t ∈ Z := fun t l => (m t).2 (by
      simpa only [aux_eq_lem_1239, AuxStruct23.aux_sym_324, ← r.1] using of_subgroup_lem_10.1 i _ ((aux_lem_18236 h v _).2 ⟨α, aux_sym_9003, 1, one_mem _, rfl⟩) _ l)
    exact ⟨β, aux_sym_6212, p', ⟨n _ q.1, mem_iInter₂.2 fun j l => ⟨_, n _ (by simpa only [aux_eq_lem_1239, AuxStruct23.aux_sym_324] using q.2 _ ⟨j, l, rfl⟩),
      AuxStruct23.aux_sym_3653 (γ j).1⁻¹ p'⟩⟩, r.2⟩
  · obtain ⟨t, -, l⟩ := aux_sym_6691 p G b
    rw [l Γ _ _ (f1 f u), f2 f u p q, o f u, mul_zero]

end aux_sym_6671.AuxNs165.AuxNs3579
