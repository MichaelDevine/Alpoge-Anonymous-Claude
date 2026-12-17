import Proofs.MvPolynomial.MvpolyPolyMatrixEq102
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq21
import Proofs.MvPolynomial.MvpolyPolyMatrix240
import Proofs.MvPolynomial.MvpolyPolyMatrixEq89
import Proofs.MvPolynomial.MvpolyPolySubmoduleNeZero5
import Proofs.MvPolynomial.MvpolyPolyMatrix178
import Proofs.MvPolynomial.MvpolyMatrixSubmodule69
import Proofs.Matrix.MatrixDetLinearMapNeZero4
import Proofs.Convex.ConvexMvpolyPoly8

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.G
open Matrix MvPolynomial Filter Topology Metric aux_sym_6671 AuxNs1671.A AuxNs6218
open aux_sym_9078.aux_sym_5475 (sym aux_sym_1184 AuxNs1017)
open aux_sym_2832.aux_sym_5475 (complexFinsetProdDef_5 aux_sym_8103)
open aux_sym_9078.F (aux_sym_138 aux_sym_4243)

theorem of_complex_finset_lem_9 {E d κ : Type} {D : Set E} {a : E → d → ℂ} {θ : E → κ → ℂ} {c : κ} {𝒰 : Finset κ} (m : c ∈ 𝒰)
    (h : ∀ k, AuxNs1017 D a (aux_sym_138 θ c · k)) (n : ∀ v ∈ D, ∏ k ∈ 𝒰, θ v k ≠ 0) (o) : AuxNs1017 D a (aux_sym_8103 θ c 𝒰 · o) := by
  have e : ∀ x, eval (aux_sym_138 θ c x) (∏ k ∈ 𝒰, .X k) = (∏ k ∈ 𝒰, θ x k) / θ x c ^ 𝒰.card := fun x => by simp [aux_sym_138, Finset.prod_div_distrib]
  obtain ⟨r1, -, -, r2, -⟩ := aux_sym_298.aux_lem_18627 _ _ D a
  rcases o with _ | k
  exacts [by simpa only [e, inv_div, aux_sym_8103, Option.elim] using r2 _ (r1 _ _ (∏ k ∈ 𝒰, .X k) h) fun v u => (e v).trans_ne (div_ne_zero (n v u)
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.1 (n v u) c m))), h k]
variable {g r L M : ℕ} {B : AuxNs6218 g} (G : AuxNs4042 B r L M)
theorem aux_lem_10371 {v} (h : v ∈ G.aux_sym_3431.X) : G.aux_sym_283 v ∈ B.X r := ⟨h.1, (G.c.bij.1 _ h.2).1⟩
theorem aux_eq_lem_5078 {z} (h : z ∈ B.X r) : ∃ v ∈ G.aux_sym_3431.X, G.aux_sym_283 v = z :=
  have e := aux_sym_9078.aux_sym_5475.aux_eq_lem_13595 h.1.1
  ⟨Sum.elim (aux_sym_1184 z.1) (G.c.cd z.2), ⟨(congrArg (· ∈ aux_sym_2832.aux_sym_10858 g r) e).mpr h.1, (G.c.bij.2 _ h.2).1⟩, Prod.ext e (G.c.bij.2 _ h.2).2.1⟩
theorem complex_analytic_lem_95 {v} (h : v ∈ G.aux_sym_3431.X) : AnalyticAt ℂ (fun v => aux_decl_368 (G.aux_sym_283 v)) v :=
  complex_analytic_of_norm_lem_2 (.pi fun p => aux_sym_9078.aux_sym_5475.complex_analytic_lem_51 (complex_analytic_lem_27 _ v) p.1 p.2) (of_complex_lem_155 (f := fun v => B.D.co B.D.y₀ (G.c.pt v)) _
    (((LinearMap.toContinuousLinearMap G.c.B.mulVecLin).analyticAt _).congr
      (mem_of_superset (G.c.op.1.mem_nhds h.2) fun _ u => (G.c.co u).symm)))
instance {m : Type} [Finite m] : Countable (Matrix m m ℤ) := inferInstanceAs (Countable (m → m → ℤ))
instance {n : ℕ} : Countable (aux_sym_5527 n) := Units.val_injective.countable

theorem aux_lem_4004 (a : AuxStruct182) (x : AuxStruct44) (j : aux_sym_10635) (aux_sym_8424 : auxDef_6380) (aux_sym_2187 : complexEventuallyNhdsDef_6) {c h_step_4764} (aux_sym_1573 : aux_sym_2832.aux_sym_8606 g M c h_step_4764) (G : AuxNs4042 B r M M) {κ : Type} [Fintype κ]
    {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {𝒯 h_step_53088} (hM : 0 < M) (h3 : 3 ∣ M) (hB : B.D.Base M θ 𝒯) {Θ} (h_step_49177 : Θ = aux_sym_2838 (aux_sym_2832.co M) θ) (aux_sym_1403 : aux_sym_9078.F.AuxNs400 (B.X r) Θ h_step_53088)
    {W W' c₀ l y} (hW : aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_4243 Θ) W) (hW' : aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 Θ) W') (aux_sym_1793 : ¬ W ⊆ W')
    (h0 : ∀ x ∈ B.X r, x ∉ W' → Θ x c₀ ≠ 0) (aux_sym_9307 : aux_sym_5787 l y) (aux_sym_5928 : W ⊆ aux_sym_1032 M (aux_sym_179 l y)) : ∃ l' y', aux_sym_5787 l' y' ∧ aux_sym_5355 l' y' = aux_sym_5355 l y ∧
      aux_sym_179 l' y' ⊆ aux_sym_1032 M (aux_sym_179 l y) ∧ ∃ (i : Fin (aux_sym_9078.F.dim (B.X r) (aux_sym_4243 Θ) W) → _) (s : (Fin (aux_sym_9078.F.dim (B.X r) (aux_sym_4243 Θ) W) → ℂ) → aux_sym_298.complexDef_360 G.aux_sym_3431),
      AnalyticAt ℂ s 0 ∧ G.aux_sym_283 (s 0) ∉ W' ∧ ∀ᶠ τ in 𝓝 0, (s τ ∈ G.aux_sym_3431.X ∧ G.aux_sym_283 (s τ) ∈ W ∩ aux_sym_179 l' y') ∧
        ∀ k, aux_sym_138 Θ c₀ (G.aux_sym_283 (s τ)) (i k) = aux_sym_138 Θ c₀ (G.aux_sym_283 (s 0)) (i k) + τ k := by
  obtain ⟨aux_sym_2778, hy1, ny⟩ := Set.not_subset.1 aux_sym_1793
  obtain ⟨𝓕, f1, f2⟩ := hW.1
  have x1 := (f2.le hy1).1
  have n0 := mul_ne_zero_iff.1 (h_step_49177 ▸ h0 aux_sym_2778 x1 ny :)
  obtain ⟨h_step_2485, s0, s1⟩ := aux_sym_2832.aux_sym_5475.finset_iff_of_complex_lem ((a.b.aux_sym_9596 g r M c _ aux_sym_1573).off _ x1.1)
  obtain ⟨T, hT, h_step_1661, s2, aux_sym_7098, aux_sym_9858⟩ := aux_sym_298.aux_decl_429 hB.model x1.2 n0.2
  obtain ⟨U₁, ⟨h_step_29188, h_step_29818, hx₁⟩, mu, z₁⟩ := (aux_sym_2832.aux_sym_5475.aux_lem_9623 a.G.f.fld_1768 a.l.fld_164 a.l.fld_558 a.l.aux_sym_8447 a.l.fld_1691 j.aux_sym_4079 a.b.aux_sym_9596 a.b.aux_sym_7773 aux_sym_2832.aux_sym_5475.P.aux_sym_7554
    aux_sym_2832.aux_sym_5475.aux_lem_31745 a.aux_sym_4537 g r M c _ aux_sym_1573).2 _ s0 _ ((s1 _).2 n0.1)
  obtain ⟨a₂, ρ₂, aux_sym_4952, aux_sym_2464, aux_sym_6690, h₁, h₂⟩ := aux_sym_522 G.c M
  obtain ⟨U₂, h_step_55465, h_step_6900, hx₂, -, cn, z₂, -⟩ := x.ub B.D G.c M a₂ ρ₂ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690 κ θ 𝒯 hM hB T hT h_step_1661 s2 _ aux_sym_7098
  have aux_sym_9003 : ∀ z, z ∈ complexFinsetProdDef_5 (B.X r) Θ (h_step_2485 ×ˢ h_step_1661) ↔ z.1 ∈ complexFinsetProdDef_5 (aux_sym_2832.aux_sym_10858 g r) (aux_sym_2832.co M) h_step_2485 ∧ z.2 ∈ complexFinsetProdDef_5 B.D.X θ h_step_1661 := fun z => by
    simp only [complexFinsetProdDef_5, Set.mem_setOf_eq, Finset.prod_ne_zero_iff, h_step_49177, aux_sym_2838, Finset.mem_product, mul_ne_zero_iff]
    exact ⟨fun h => ⟨⟨h.1.1, fun k u => (h.2 (k, _) ⟨u, aux_sym_7098⟩).1⟩, h.1.2, fun k u => (h.2 (_, k) ⟨(s1 _).2 n0.1, u⟩).2⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, fun k u => ⟨h.1.2 _ u.1, h.2.2 _ u.2⟩⟩⟩
  obtain ⟨V, aux_sym_6212, hx, P₀, -, hP⟩ : ∃ V : aux_sym_298.AuxNs2909 G.aux_sym_3431 _, (∀ v, v ∈ V.Ω ↔ v ∈ G.aux_sym_3431.X ∧ G.aux_sym_283 v ∈ complexFinsetProdDef_5 (B.X r) Θ (h_step_2485 ×ˢ h_step_1661)) ∧
      (∀ v, V.x v = Sum.elim (aux_sym_8103 (aux_sym_2832.co M) c₀.1 h_step_2485 (G.aux_sym_283 v).1) (aux_sym_8103 θ c₀.2 h_step_1661 (G.aux_sym_283 v).2)) ∧ ∃ P, aux_sym_298.mvpolyIdealComplexDef_7 V P := by
    obtain ⟨v, m, rfl⟩ := aux_eq_lem_5078 G x1
    have m1 := h_step_29818.ge (show v ∘ .inl ∈ _ from ⟨x1.1, Finset.prod_ne_zero_iff.2 fun k => (s1 k).1⟩)
    have aux_sym_1112 := h_step_6900.ge (show v ∘ .inr ∈ _ from ⟨m.2, aux_sym_9858⟩)
    exact ⟨aux_decl_220 mu h_step_29188 aux_sym_6690 h_step_55465, fun v => ⟨fun h => ⟨⟨mu.mem _ h.1, (h_step_6900.le h.2).1⟩, (aux_sym_9003 _).2 ⟨h_step_29818.le h.1, (h_step_6900.le h.2).2⟩⟩,
      fun h => ⟨h_step_29818.ge ((aux_sym_9003 _).1 h.2).1, h_step_6900.ge ⟨h.1.2, ((aux_sym_9003 _).1 h.2).2⟩⟩⟩, fun v => congrArg₂ Sum.elim (congrFun hx₁ _) (congrFun hx₂ _),
      (z₁ ⟨_, m1⟩).elim fun _ p => (z₂ ⟨_, aux_sym_1112⟩).elim fun _ q => aux_exists_lem_93 mu h_step_29188 aux_sym_6690 h_step_55465 p q cn ⟨v, m1, aux_sym_1112⟩⟩
  clear h_step_29188 h_step_29818 hx₁ mu z₁ h_step_55465 h_step_6900 hx₂ cn z₂ U₁ U₂ aux_sym_6690 h₁ h₂
  have e1 : ∀ v, aux_sym_138 Θ c₀ (G.aux_sym_283 v) = fun k => V.x v (.inl (some k.1)) * V.x v (.inr (some k.2)) := fun v => funext fun k => by
    rw [hx, h_step_49177]; exact (div_mul_div_comm _ _ _ _).symm
  let V' : aux_sym_298.AuxNs2909 G.aux_sym_3431 (_ ⊕ _) := ⟨V.Γ, V.Ω, fun v => Sum.elim (V.x v) (aux_sym_138 Θ c₀ (G.aux_sym_283 v)), V.isOpen, V.aux_sym_8917, fun γ c v m =>
    ⟨(V.aux_sym_940 γ c v m).1, by simp only [e1, (V.aux_sym_940 γ c v m).2]⟩, fun v m => complex_analytic_of_norm_lem_2 (V.aux_sym_5420 v m) (by
      simp only [e1]; exact AnalyticAt.pi fun k => (analyticAt_pi_iff.1 (V.aux_sym_5420 v m) _).mul (analyticAt_pi_iff.1 (V.aux_sym_5420 v m) _)),
    fun v m => (V.aux_sym_8220 v m).elim fun f h => ⟨.inl ∘ f, h⟩, fun K c => (V.proper _ (c.image (aux_sym_3178 .inl).continuous)).imp fun _ a =>
      ⟨a.1, a.2.1, fun v m k => a.2.2 v m ⟨_, k, rfl⟩⟩⟩
  have m0 : c₀ ∈ h_step_2485 ×ˢ h_step_1661 := Finset.mem_product.2 ⟨(s1 _).2 n0.1, aux_sym_7098⟩
  have nz : ∀ v ∈ V.Ω, Θ (G.aux_sym_283 v) c₀ ≠ 0 := fun v m => Finset.prod_ne_zero_iff.1 ((aux_sym_6212 v).1 m).2.2 _ m0
  have aux_sym_4620 : ∀ v ∈ V.Ω, V'.x v ∈ zeroLocus ℂ (vanishingIdeal ℂ (V'.x '' {v ∈ V.Ω | G.aux_sym_283 v ∈ W})) → G.aux_sym_283 v ∈ W := fun v m h =>
    f2.ge ⟨((aux_sym_6212 v).1 m).2.1, fun f u => by
      obtain ⟨k, F, b, -, rfl⟩ := f1 u
      have e : ∀ v, aeval (V'.x v) (rename .inr F) = (Θ (G.aux_sym_283 v) c₀)⁻¹ ^ k * eval (Θ (G.aux_sym_283 v)) F := fun v =>
        (aux_sym_6671.G.of_complex_lem_270 _ _ F).trans ((congrArg (eval · F) (aux_sym_6671.G.aux_eq_lem_8349 _ _ _)).trans (aux_sym_6671.G.hom b _ _))
      exact (mul_eq_zero.1 ((e v).symm.trans (h _ (Set.forall_mem_image.2 fun v' m' => (e v').trans
        (mul_eq_zero_of_right _ ((f2.le m'.2).2 _ u)))))).resolve_left (pow_ne_zero _ (inv_ne_zero (nz v m)))⟩
  have aux_sym_5944 : zeroLocus ℂ (vanishingIdeal ℂ (V'.x '' {v ∈ V.Ω | G.aux_sym_283 v ∈ W})) ⊆ V'.x '' V.Ω := fun z h => by
    obtain ⟨v, m, e⟩ := hP.le (show z ∘ .inl ∈ _ from fun p u => (aeval_rename _ _ _).symm.trans (h _
      (Set.forall_mem_image.2 fun v' m' => (aeval_rename _ _ _).trans (hP.ge ⟨_, m'.1, rfl⟩ p u))))
    refine ⟨v, m, funext fun o => o.rec (congrFun e) fun k => ?_⟩
    simpa [V', e1, e, sub_eq_zero] using h (.X (.inl (.inl (some k.1))) * .X (.inl (.inr (some k.2))) - .X (.inr k))
      (Set.forall_mem_image.2 fun _ _ => by simp [V', e1])
  obtain ⟨i, t1, t2, R, aux_sym_7579, hR⟩ := aux_sym_298.eval_ne_zero_of_complex_finset_lem a.G.f.fld_917 a.G.f.fld_710 a.G.f.fld_1818 aux_sym_298.aux_lem_8461 aux_sym_1403 hW hW' m0
    ⟨hy1, (aux_sym_9003 _).2 ⟨⟨x1.1, Finset.prod_ne_zero_iff.2 fun k => (s1 k).1⟩, aux_sym_9858⟩⟩ ny
  generalize aux_sym_9078.F.dim (B.X r) (aux_sym_4243 Θ) W = d at i t1 t2 R aux_sym_7579 hR ⊢
  have aux_sym_9222 : ∀ o, AuxNs1017 {v ∈ V.Ω | G.aux_sym_283 v ∈ W} (fun v => aux_sym_138 Θ c₀ (G.aux_sym_283 v) ∘ i) (V'.x · o) := by
    have t := fun k φ (e : ∀ v ∈ V.Ω, aux_sym_138 Θ c₀ (G.aux_sym_283 v) k = φ v) => (show AuxNs1017 {v ∈ V.Ω | G.aux_sym_283 v ∈ W} (fun v => aux_sym_138 Θ c₀ (G.aux_sym_283 v) ∘ i) φ from
      (t2 (some k)).imp fun _ h => ⟨h.1, fun v m => e v m.1 ▸ h.2 _ ⟨m.2, ((aux_sym_6212 v).1 m.1).2⟩⟩)
    simp only [V', hx]
    subst h_step_49177
    rintro ((o | o) | k)
    exacts [of_complex_finset_lem_9 (θ := fun v => aux_sym_2832.co M (G.aux_sym_283 v).1) ((s1 _).2 n0.1) (fun k => t (k, c₀.2) _ fun v m =>
      mul_div_mul_right _ _ (right_ne_zero_of_mul (nz v m))) (fun v m => ((aux_sym_9003 _).1 ((aux_sym_6212 v).1 m.1).2).1.2) o,
      of_complex_finset_lem_9 (θ := fun v => θ (G.aux_sym_283 v).2) aux_sym_7098 (fun k => t (c₀.1, k) _ fun v m => mul_div_mul_left _ _ (left_ne_zero_of_mul (nz v m)))
        (fun v m => ((aux_sym_9003 _).1 ((aux_sym_6212 v).1 m.1).2).2.2) o, t k _ fun _ _ => rfl]
  obtain ⟨aux_sym_6643, σ, b⟩ := aux_sym_298.complex_analytic_eq_of_mvpoly_lem_2 aux_sym_298.aux_lem_2800 aux_sym_298.aux_lem_29764 aux_sym_298.aux_lem_29218 V' aux_sym_5944 (.inr ∘ i) (fun R h => t1 R fun z u => by
    obtain ⟨v, m, rfl⟩ := aux_eq_lem_5078 G u.2.1
    exact h (V'.x v) fun p q => q _ ⟨v, ⟨(aux_sym_6212 v).2 ⟨m, u.2⟩, u.1⟩, rfl⟩) fun o => (aux_sym_9222 o).imp fun _ h => ⟨h.1, fun z u => by
      obtain ⟨v, m, rfl⟩ := aux_sym_5944 u
      exact h.2 v ⟨m, aux_sym_4620 v m u⟩⟩
  obtain ⟨ρ, aux_sym_9724, b⟩ := Metric.eventually_nhds_iff_ball.1 b
  have aux_sym_8407 := fun w u => (aux_sym_6212 _).1 (b w u).2.1
  have aux_sym_6691 := fun w u => aux_sym_4620 _ (b w u).2.1 (b w u).2.2.1
  have tr := fun p : aux_sym_2832.aux_sym_5353 g r M × B.D.aux_sym_5807 M => ((aux_sym_8424 g r B).1 p.1 (aux_sym_2832.aux_sym_9218 a.l p.1.2) p.2 (aux_sym_10111 x.lv _ h3 p.2.2)).elim
    fun _ h => (h.2.2.2 l).imp fun _ h => h.2.2.2 y aux_sym_9307
  obtain ⟨_, ⟨p, rfl⟩, c⟩ := aux_sym_2187 g r B _ (ball aux_sym_6643 ρ) (fun w => G.aux_sym_283 (σ w)) (Set.range fun p : aux_sym_2832.aux_sym_5353 g r M × B.D.aux_sym_5807 M =>
    aux_sym_192 p.1.1 p.2.1 '' aux_sym_179 l y) isOpen_ball ((convex_ball _ _).isConnected ⟨_, mem_ball_self aux_sym_9724⟩)
    (fun w u => (complex_analytic_lem_95 G (aux_sym_8407 w u).1).comp (b w u).1) (Set.image_subset_iff.2 fun w u => (aux_sym_8407 w u).2.1) (Set.countable_range _)
    (Set.forall_mem_range.2 fun p => (tr p).imp fun _ h => ⟨_, h.1, h.2.2.1⟩) ⟨aux_sym_6643, mem_ball_self aux_sym_9724, mem_of_superset (ball_mem_nhds _ aux_sym_9724)
      fun w u => (aux_sym_5928 (aux_sym_6691 w u)).elim fun γ ⟨c1, δ, c2, z, aux_sym_10146, aux_sym_10046⟩ => ⟨_, ⟨(⟨γ, c1⟩, ⟨δ, c2⟩), rfl⟩, z, aux_sym_10146, aux_sym_10046.symm⟩⟩
  obtain ⟨l', c1, -, c2, aux_sym_10146, -⟩ := tr p
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := _root_.mem_closure_iff.1 (aux_sym_6671.aux_sym_10665.AuxNs317.aux_ne_zero_lem_375 aux_sym_7579 aux_sym_6643) _ isOpen_ball (mem_ball_self aux_sym_9724)
  refine ⟨l', _, c1, aux_sym_10146, c2.ge.trans (Set.image_subset_iff.2 fun z u => ⟨_, p.1.2, _, p.2.2, z, u, rfl⟩), i, fun τ => σ (w + τ),
    AnalyticAt.comp_of_eq (f := (w + ·)) (b w aux_sym_3055).1 (analyticAt_const.add analyticAt_id) (add_zero w), ?_⟩
  simp only [add_zero]
  exact ⟨fun k => aux_sym_2416 ((congrArg (eval · R) (b w aux_sym_3055).2.2.2.symm).trans (hR _ ⟨aux_sym_6691 w aux_sym_3055, (aux_sym_8407 w aux_sym_3055).2⟩ k)),
    (((continuous_const.add continuous_id).tendsto' _ _ (add_zero w)).eventually (isOpen_ball.mem_nhds aux_sym_3055)).mono fun τ u =>
      ⟨⟨(aux_sym_8407 _ u).1, aux_sym_6691 _ u, c2.le (c ⟨_, u, rfl⟩)⟩, fun k => (congrFun (b _ u).2.2.2 k).trans
        (congrArg (· + τ k) (congrFun (b w aux_sym_3055).2.2.2 k).symm)⟩⟩
end AuxNs1671.G
