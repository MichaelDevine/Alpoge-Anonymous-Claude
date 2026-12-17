import Proofs.MvPolynomial.MvpolyMatrixFinrank36
import Proofs.Matrix.MatrixSubmoduleComplexLe2
import Proofs.Matrix.MatrixComplex25
import Proofs.MvPolynomial.MvpolyMatrixComplexMem4

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.J
open aux_sym_6671 AuxNs1671.L AuxNs6218 aux_sym_9078.F Module Matrix Metric Filter Topology MvPolynomial
open aux_sym_9078 (aux_sym_5591 aux_sym_8435 mvpolyComplexDistDef_12 aux_sym_3628)
open aux_sym_2832 (AuxNs1460.mono AuxNs1460.aux_decl_400 aux_decl_215)
open aux_sym_2832.N (complex_lem_354 complex_dist_lem_6 complex_dist_iff_lem aux_sym_50 of_complex_lem_867 aux_lem_19921 of_complex_lem_780 aux_sym_4359)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {x : ℂ → B.P r} {l k : B.L r} {p z : B.P r}

theorem aux_eq_lem_2597 (x₀ : AuxStruct44) (h : p ∈ B.X r) (h' : z ∈ B.X r) (e : aux_decl_368 p = aux_decl_368 z) : p = z := by
  have c := ((x₀.ch B.D).1 _ N.AuxNs1064.aux_sym_3129).2
  have u := (x₀.aut B.D).2.2 _ N.AuxNs1064.aux_sym_3129
  have e' : B.D.co B.D.y₀ p.2 = B.D.co B.D.y₀ z.2 := funext fun i => congrFun e (.inr i)
  exact Prod.ext (Matrix.ext fun i j => congrFun e (.inl (i, j)))
    ((u.2.2.2 _ _ ((x₀.aut B.D).1 _ (u.2.1 _ (c _ h'.2).1)) (c _ h'.2).2.1).1 _ (e' ▸ (c _ h.2).2.1))
theorem aux_lem_21523 (h : AuxNs4853 x) : aux_sym_8435 fun t => aux_decl_368 (x t) := Sum.rec h.1.1 h.2.1
theorem aux_mem_lem_668 (h : AuxNs4853 x) : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h.1.2 t m, h.2.2.1 t m⟩
theorem of_complex_lem_657 (h : AuxNs4853 x) {κ : Type} [Fintype κ] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {𝒯} (b : B.D.Base M θ 𝒯) : aux_sym_8435 fun t => θ (x t).2 := fun i =>
  let ⟨_, u, v⟩ := (b.aux_sym_5811 i).1
  (u.comp (differentiableOn_pi.2 h.2.1) fun t m => ⟨_, h.2.2.1 t m, rfl⟩).congr fun t m => v _ (h.2.2.1 t m)
theorem complex_dist_of_eventually_lem (x₀ : AuxStruct44) (aux_sym_2187 : complexEventuallyNhdsDef_6) (h : AuxNs4853 x) {P : B.P r → Prop} (hP : ∀ᶠ t in 𝓝 0, P (x t)) : ∃ x' : ℂ → B.P r, AuxNs4853 x' ∧
    x 0 = x' 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, P (x' t)) ∧ (∀ n, mvpolyComplexDistDef_12 n (fun t => aux_decl_368 (x t)) → mvpolyComplexDistDef_12 n fun t => aux_decl_368 (x' t)) ∧
      ∀ l p, aux_sym_5787 l p → (∀ t ∈ ball (0 : ℂ) 1, x' t ∈ aux_sym_179 l p) → ∀ t ∈ ball (0 : ℂ) 1, x t ∈ aux_sym_179 l p := by
  obtain ⟨ρ, r1, r2⟩ := aux_sym_50 hP
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  refine ⟨fun t => x (ρ * t), ⟨⟨of_complex_lem_867 h.1.1 fun t h => (r1 t h).2, fun t a => h.1.2 _ (r1 t a).2⟩, of_complex_lem_867 h.2.1 fun t h => (r1 t h).2,
    fun t a => h.2.2.1 _ (r1 t a).2, ?_⟩, by simp, fun t a => (r1 t a).1,
    fun a b j => (b j).imp fun P c => ⟨c.1, fun t ht => c.2 _ (r1 t ht).2⟩, fun l p a b t m => ?_⟩
  · by_contra! a
    obtain ⟨t, t1, t2⟩ := h.2.2.2
    exact t2 (aux_eq_lem_2597 x₀ (aux_mem_lem_668 h t t1) (aux_mem_lem_668 h 0 z0) (funext fun i => (complex_lem_354 (aux_lem_21523 h) i).eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => aux_decl_368 (x 0) i) analyticOnNhd_const (convex_ball _ _).isPreconnected z0
      ((r2 (x · = x 0) (by simpa using a)).mono fun s e => by simp only [e]) t1))
  · obtain ⟨_, rfl, e⟩ := aux_sym_2187 g r B Unit (ball 0 1) (fun w => x (w ())) {aux_sym_179 l p} isOpen_ball
      ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos)) (analyticOnNhd_pi_iff.2 fun i => complex_dist_lem_6 (complex_lem_354 (aux_lem_21523 h) i))
      (Set.image_subset_iff.2 fun _ hw => aux_mem_lem_668 h _ (complex_dist_iff_lem.1 hw)) (Set.countable_singleton _) (fun _ e => ⟨l, p, a, e⟩)
      ⟨0, mem_ball_self one_pos, ((continuous_apply ()).tendsto (0 : Unit → ℂ)).eventually
        (p := (x · ∈ ⋃₀ {aux_sym_179 l p})) (by simpa using r2 (x · ∈ aux_sym_179 l p) b)⟩
    exact e ⟨fun _ => t, complex_dist_iff_lem.2 m, rfl⟩
theorem of_complex_dist_lem_5 (a : AuxStruct182) (aux_sym_1247 : convexMvpolyDetDef) (h : AuxNs4853 x) (n : aux_sym_5787 l (x 0)) (s : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ aux_sym_179 l (x 0)) :
    mvpolyComplexDistDef_12 (0 + aux_sym_5355 l (x 0)) fun t => aux_decl_368 (x t) := by
  obtain ⟨-, e, -, 𝒬, aux_sym_1323, aux_sym_1492⟩ := aux_sym_1247 g r B l _ n
  rw [← e]
  exact N.finrank_complex_of_submodule_lem (S := {u | ∃ z ∈ aux_sym_179 l (x 0), u = Sum.elim Empty.elim (aux_decl_368 z)}) a.G.f.fld_993 (w := fun _ => Empty.elim) (·.elim)
    (aux_lem_21523 h) (fun j => (j 0).elim) (fun t m => ⟨_, s t m, rfl⟩) fun Δ u => aux_sym_1492 Δ fun P m => u _ (N.eval_mem_of_mvpoly_complex_lem_2 N.aux_lem_8268 P) (by
      rintro _ ⟨z, w, rfl⟩; exact aux_sym_1323 P m z w)
theorem aux_le_lem_5516 (l1 : finrankDef_40) (h : aux_sym_5787 l p) (h' : aux_sym_5787 k p) (s : aux_sym_179 l p ⊆ aux_sym_179 k p) : aux_sym_5355 l p ≤ aux_sym_5355 k p :=
  ((((((l1 g r B).2 l p).2 h).2.2.2 k h').2.2.2.1 s).trans_eq (by rw [inf_comm])).trans ((((l1 g r B).2 k p).2 h').2.2.2 l h).2.2.1
theorem aux_subset_lem_144 (h : l ≤ k) : aux_sym_179 l p ⊆ aux_sym_179 k p := fun _ u => ⟨aux_sym_2832.aux_subset_lem_45 h.1 _ u.1, aux_subset_lem_45 h.2 u.2⟩
theorem aux_eq_lem_9041 (a : AuxStruct182) (aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) (h : aux_sym_5787 l p) : aux_sym_5787 (aux_decl_215 g 𝔲 ⊔ l.1, l.2) p ∧
    aux_sym_5355 (aux_decl_215 g 𝔲 ⊔ l.1, l.2) p + aux_sym_2832.aux_sym_5355 (aux_decl_215 g 𝔲 ⊓ l.1) p.1 = aux_sym_5355 l p + aux_sym_2832.aux_sym_5355 (aux_decl_215 g 𝔲) p.1 := by
  have nu := (((a.l.fld_1691 g r).2.2 _ h.1.1).2.2.2.2.2 𝔲 aux_sym_4960).2.1
  obtain ⟨m1, aux_sym_1112⟩ := ((a.l.fld_256 g r _ _ nu).2.2.2.1 _ h.1).2.2.2.2 (aux_sym_2832.N.aux_lem_6522 a.l 𝔲 h.1.2.1)
  have e : aux_sym_68 (aux_decl_215 g 𝔲 ⊔ l.1) = aux_sym_68 l.1 := le_antisymm ((aux_le_lem_9372 ((sup_le_sup_right (aux_le_lem_1375 a nu.2.1).1 _).trans
    (aux_eq_lem_3888 a h.1.2.1).le)).trans (aux_le_lem_7343 a)) (aux_le_lem_9372 le_sup_right)
  have aux_sym_9946 := (aux_lem_13849 a m1).2.1
  have aux_sym_3185 := (aux_lem_13849 a h.1).2.1
  refine ⟨⟨m1, h.2⟩, ?_⟩
  rw [aux_eq_lem_13396 a h.1.2.1, aux_eq_lem_13396 (l := (aux_decl_215 g 𝔲 ⊔ l.1, l.2)) a m1.2.1, show aux_sym_4565 (B := B) (aux_decl_215 g 𝔲 ⊔ l.1, l.2) = aux_sym_4565 l by
    simp only [aux_sym_4565, aux_decl_220, e]]
  rw [e] at aux_sym_9946
  dsimp only
  omega
theorem of_complex_lem_965 {κ κ' κ₂ : Type} {u : κ → ℂ} {v : κ' → ℂ} {w : κ₂ → ℂ} {i₀ j₀} (hu : u i₀ ≠ 0) (aux_sym_6589 : v j₀ ≠ 0) (h : aux_sym_2832.subfieldComplexDef_11 ⊥ u w) :
    aux_sym_2832.subfieldComplexDef_11 ⊥ (fun i : κ × κ' => u i.1 * v i.2) fun i : κ₂ × κ' => w i.1 * v i.2 := fun c₀ c => by
  have m : ∀ i j : κ × κ', u i.1 * v i.2 / (u j.1 * v j.2) ∈ aux_sym_2832.aux_sym_4696 ⊥ fun i : κ × κ' => u i.1 * v i.2 := fun i j =>
    (le_sup_right (a := (⊥ : Subfield ℂ))) (Subfield.subset_closure ⟨j, i, rfl⟩)
  have le : aux_sym_2832.aux_sym_4696 ⊥ u ≤ aux_sym_2832.aux_sym_4696 ⊥ fun i : κ × κ' => u i.1 * v i.2 := sup_le bot_le (Subfield.closure_le.2 fun _ ⟨i, j, e⟩ => by
    rw [e, ← mul_div_mul_right _ _ aux_sym_6589]; exact m (j, j₀) (i, j₀))
  rw [mul_div_mul_comm, ← mul_div_mul_left (v c.2) _ hu]
  exact ((h c₀.1 c.1).ringHom_of_comp_eq (Subfield.inclusion le) (RingHom.id ℂ) (RingHom.injective _) rfl).mul
    (isAlgebraic_algebraMap (⟨_, m (i₀, c.2) (i₀, c₀.2)⟩ : aux_sym_2832.aux_sym_4696 ⊥ _))

set_option maxHeartbeats 800000 in
theorem aux_lem_19165 (a : AuxStruct182) (x₀ : AuxStruct44) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (aux_sym_1247 : convexMvpolyDetDef) (aux_sym_2187 : complexEventuallyNhdsDef_6) (aux_sym_1403 : auxDef_4306) (as : complexDistDef_27) (al : auxDef_11638) : complexDistDef_17 := fun g =>
    AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (a.b.fld_134 g) (al g)) (AuxNs1460.aux_decl_400 (as g) (aux_sym_1403 g)))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, al⟩, as, aux_sym_1403⟩ r 𝔲 D h3 B κ _ θ h_step_53088 hb V Z x₁ hV hx hO aux_sym_5944 hr => by
  obtain ⟨c₀, hc⟩ := ((a.b.aux_sym_9596 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.aux_sym_82 hO.1)
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (hb.model.ne _ (hx.2.2.1 0 (mem_ball_self one_pos)))
  obtain ⟨⟨_, m⟩, -⟩ := aux_sym_1403 r 𝔲 D h3 B κ θ h_step_53088 hb
  replace al := al r 𝔲 D h3 B κ θ h_step_53088 hb
  have c1 := aux_sym_2832.N.of_complex_lem_331 a.b hx.1 M
  obtain ⟨x, hT, e0, h1, h_step_54981, h4⟩ := complex_dist_of_eventually_lem x₀ aux_sym_2187 hx (P := fun p => ((aux_sym_2832.co M p.1 (none, c₀) ≠ 0 ∧ aux_sym_2832.aux_sym_176 D.α (aux_sym_2832.co M p.1) i₀ ≠ 0) ∧
    θ p.2 j₀ ≠ 0) ∧ (∀ i, aux_sym_2832.aux_sym_176 Z.β (aux_sym_2832.co M p.1) i ≠ 0 ∧ aux_sym_2832.aux_sym_176 Z.β' (aux_sym_2832.co M p.1) i ≠ 0) ∧ p ∈ V ∧ p.1 ∈ Z.Z)
    ((((aux_lem_19921 c1 hc).and (aux_lem_19921 (of_complex_lem_780 c1 D.α) hi)).and (aux_lem_19921 (of_complex_lem_657 hx hb) hj)).and
      ((eventually_all.2 fun i => (aux_lem_19921 (of_complex_lem_780 c1 Z.β) (hO.2 i).1).and (aux_lem_19921 (of_complex_lem_780 c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) aux_sym_5944)))
  have n0 : ∀ t ∈ ball (0 : ℂ) 1, aux_sym_2838 (aux_sym_2832.co M) θ (x t) ((none, c₀), j₀) ≠ 0 ∧ aux_sym_2838 D.θ θ (x t) (i₀, j₀) ≠ 0 := fun t h =>
    ⟨mul_ne_zero (h1 t h).1.1.1 (h1 t h).1.2, mul_ne_zero (h1 t h).1.1.2 (h1 t h).1.2⟩
  obtain ⟨l, a1, a2, a3⟩ := as h3 r B κ θ h_step_53088 hb x _ hT fun t h => (n0 t h).1
  rw [e0] at hr ⊢
  have c2 := aux_sym_2832.N.of_complex_lem_331 a.b hT.1 M
  have aux_sym_10146 : aux_sym_8435 fun t => aux_sym_2838 D.θ θ (x t) := fun i => (of_complex_lem_780 c2 D.α i.1).fun_mul (of_complex_lem_657 hT hb i.2)
  replace c2 : aux_sym_8435 fun t => aux_sym_2838 (aux_sym_2832.co M) θ (x t) := fun i => (c2 i.1).fun_mul (of_complex_lem_657 hT hb i.2)
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ := aux_sym_2832.N.complex_dist_mem_of_finset_lem a.G m aux_sym_10146 fun t h => ⟨aux_mem_lem_668 hT t h, (n0 t h).2⟩
  have aux_sym_10046 : aux_sym_8435 fun t => aux_sym_138 (aux_sym_2838 D.θ θ) (i₀, j₀) (x t) := fun i => (aux_sym_10146 i).fun_div (aux_sym_10146 _) fun t h => (n0 t h).2
  have aux_sym_4544 : aux_sym_8435 fun t => aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) ((none, c₀), j₀) (x t) := fun i => (c2 i).fun_div (c2 _) fun t h => (n0 t h).1
  have h_step_39768 := (a.G.f.fld_1842 _ _ _ _ _ aux_sym_10046 aux_sym_4544 aux_sym_4648).2 fun j => aux_sym_2832.N.mvpoly_poly_ne_zero_lem_6 a.k aux_sym_10046 (f := fun t => aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) ((none, c₀), j₀) (x t) j)
    (fun _ => aux_sym_4544 j) fun t ht => aux_sym_2832.N.of_complex_lem_278 (x := aux_sym_2838 D.θ θ (x t)) (n0 t ht).2 (of_complex_lem_965 (h1 t ht).1.1.2 (h1 t ht).1.2
      (((a.b.fld_1274 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.1.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2) _ j)
  have aux_sym_6135 := a3 _ _ (of_complex_dist_lem_5 a aux_sym_1247 hT a1 a2) h_step_39768
  have aux_sym_6438 := a3 _ _ (h_step_54981 _ (hr l a1 (h4 _ _ a1 a2))) h_step_39768
  have L := (l1 g r B).2
  have nm := fun p h => ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1
  have aux_sym_4711 := fun p h => (al _ p (nm p h) le_sup_right).2
  have m0 := aux_sym_4359 aux_sym_3055.1 aux_sym_2416
  obtain ⟨n1, aux_sym_6544⟩ := aux_eq_lem_9041 a D.symm a1
  obtain ⟨aux_sym_1186, aux_sym_9071⟩ := aux_eq_lem_9041 a D.symm (aux_sym_8084 a a1 (nm _ m0)).1
  have aux_sym_9878 := aux_le_lem_5516 l1 aux_sym_1186 (aux_sym_8084 a n1 (nm _ m0)).1 (aux_subset_lem_144 ⟨le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right), le_rfl⟩)
  have aux_sym_6223 := aux_sym_2832.aux_le_lem_2017 (inf_le_inf_left (aux_decl_215 g 𝔲) (inf_le_left (a := l) (b := aux_sym_2974 𝔲 (x 0))).1) (x 0).1
  refine ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490 V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => ?_⟩
  obtain ⟨γ, u, δ, v, z, w, e⟩ := aux_sym_9490 _ (al _ _ n1 le_sup_left).1.1 (fun t h => aux_mem_lem_2483 (aux_subset_lem_144 (l := l) (k := (aux_decl_215 g 𝔲 ⊔ l.1, l.2)) ⟨le_sup_right, le_rfl⟩ (a2 t h))) hτ
  have aux_sym_9923 := ((((L _ _).2 n1).2.2.1 z w).2.2.2 𝔲 le_sup_left)
  have h_step_30105 := (aux_eq_lem_825 aux_sym_8424 l1 D.symm (aux_sym_2832.aux_sym_9218 a.l u) (aux_sym_10111 x₀.lv _ h3 v) (((L _ _).2 n1).2.1 w)).2.2
  have h_step_11793 := aux_sym_4711 τ (aux_sym_4359 aux_sym_3055.1 hτ)
  have h_step_132 := aux_sym_4711 _ m0
  rw [← show τ = aux_sym_192 γ δ z from e] at h_step_30105
  simp only [aux_sym_251]
  omega
end AuxNs1671.J
