import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero16
import Proofs.MvPolynomial.MvpolyMatrixLinearMap23
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleIff7

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.G
open Matrix MvPolynomial Filter Topology Metric aux_sym_6671 AuxNs1671.A AuxNs6218
open aux_sym_9078.F (aux_sym_138 aux_sym_4243 aux_sym_223 auxDef_14139)
open aux_sym_2832 (AuxNs1460.mono AuxNs1460.aux_decl_400)
open aux_sym_6671.G (auxDef_12943 hom aux_eq_lem_8349 complex_aeval_of_mvpoly_lem_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_16464 (aux_sym_7426 : aux_sym_6671.G.AuxNs2885) {D : AuxStruct54} {M : ℕ} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (m0 : 0 < M) (aux_sym_9946 : 3 ∣ M) (b : D.Base M θ 𝒯)
    (c : aux_sym_298.AuxStruct68 D) {y₁} (hy : y₁ ∈ D.X) : ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
      (∀ i, AnalyticOnNhd ℂ (fun v => θ (c.pt v) i) c.Ω) ∧ (∀ y ∈ D.X, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0) ∧
      AuxStruct76 {v ∈ c.Ω | eval (θ (c.pt v)) h ≠ 0} (fun v => aux_sym_138 θ c₀ (c.pt v)) (fun v => D.aux_sym_68 (c.pt v)) (D.aux_sym_68 D.y₀) 1 := by
  obtain ⟨c₀, k, h, H, aux_sym_10491, a, B, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ := aux_sym_7426 D M κ θ 𝒯 m0 aux_sym_9946 b c y₁ hy
  refine ⟨c₀, k, h, g1, g2, aux_sym_8244, fun y u v => ?_, isOpen_iff_mem_nhds.2 fun v u => Eventually.and (c.op.1.mem_nhds u.1)
    ((complex_aeval_of_mvpoly_lem_2 (γ := fun v => θ (c.pt v)) (fun i => aux_sym_8244 i v u.1) h).continuousAt.eventually_ne u.2), _, inferInstance, some,
    fun v => auxDef_12943 θ c₀ h (c.pt v), H, aux_sym_10491, a, B, fun z u => ?_, fun v u => ?_⟩
  · have := aux_sym_1654 _ (c.bij.2 y u).1
    rw [(c.bij.2 y u).2.1] at this
    exact (this v).1
  · obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := aux_sym_10718 z fun f x => u f fun v m => x _ (c.bij.1 v m.1).1 m.2
    rw [← (c.bij.2 y aux_sym_2778).2.1] at y2 h_step_28263
    exact ⟨_, ⟨(c.bij.2 y aux_sym_2778).1, y2⟩, h_step_28263⟩
  obtain ⟨x0, x1, aux_sym_9368, aux_sym_9616, aux_sym_647, aux_sym_3929⟩ := aux_sym_1654 v u.1 u.2
  have r := fun i => (aux_sym_8244 i v u.1).div (aux_sym_8244 c₀ v u.1) x0
  exact ⟨⟨rfl, aux_sym_9616, aux_sym_647, (one_mul _).trans (mul_one _).symm⟩, fun o => o.rec ((complex_aeval_of_mvpoly_lem_2 (γ := fun v => aux_sym_138 θ c₀ (c.pt v)) r h).inv
    (show eval _ h ≠ 0 by rw [aux_eq_lem_8349, hom g1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero x0)) u.2)) r, x1, aux_sym_9368, aux_sym_3929⟩
theorem submodule_lem_13 {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Function.Surjective.countable (f := fun s : Finset V => Submodule.span ℚ (s : Set V)) fun U => IsNoetherian.noetherian U

theorem aux_lem_27734 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (j : aux_sym_10635) (aux_sym_3798 : auxDef_4049) (atlas : aux_sym_2832.aux_sym_5475.auxDef_7488) (aux_sym_11031 : aux_sym_6671.G.auxDef_10212) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (aux_sym_1247 : convexMvpolyDetDef)
    (aux_sym_2187 : complexEventuallyNhdsDef_6) (aux_sym_10135 : finrankSubfieldComplexDef) (al : auxDef_11638) (aux_sym_6643 : iUnionDef_5) (rel : subfieldComplexDef_15) (as : complexDistDef_27) : auxDef_12761 := fun g =>
  AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (aux_sym_10135 g) (aux_sym_1285 a aux_sym_3798 aux_sym_10135 al g)) (AuxNs1460.aux_decl_400 (aux_sym_6643 g) (aux_sym_2024 a y rel g))) (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (as g) (atlas g))
    (AuxNs1460.aux_decl_400 (a.b.fld_134 g) (a.b.fld_2600 g)))) fun M m0 ⟨⟨⟨aux_sym_10135, al⟩, aux_sym_6643, rel⟩, ⟨as, atlas⟩, ⟨c, h_step_4764, aux_sym_1573⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b V hV => by
  obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
  obtain ⟨⟨h_step_53088, aux_sym_1403⟩, q, -⟩ := aux_sym_10135 r _ 𝒟 h3 B κ θ 𝒯 b
  have aux_sym_9191 : ∀ p ∈ B.X r, ∀ z ∈ aux_sym_179 (aux_sym_2832.aux_decl_215 g ⊥, ⊥) p, z = p := fun p hp z v => by
    obtain ⟨v1, v2⟩ := (aux_lem_8873 a aux_sym_3798 𝒟.symm hp).1 v
    obtain ⟨S, s1, s2⟩ := (((a.l.fld_1691 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
    exact Prod.ext (by rw [s2, show S = 0 by simpa [aux_sym_2832.aux_sym_9204] using s1]; simp [aux_sym_2832.aux_sym_161]) v2
  have e : aux_sym_223 (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) = aux_sym_223 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) := funext fun W => propext
    (((q ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => (aux_sym_9191 p (aux_sym_2832.N.aux_sym_4359 c u) z v).symm ▸ u))
  have e1 : auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) = auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) := by unfold aux_sym_9078.F.auxDef_14139; rw [e]
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := aux_sym_6643 r _ 𝒟 h3 B κ θ 𝒯 b
  rw [aux_sym_9078.F.auxDef_10868, e1] at aux_sym_3055
  rw [e, e1] at aux_sym_2416
  obtain ⟨G, -⟩ := aux_lem_4839 a x j g r M M B 1
  have : ∀ l : B.L r, ∃ m, ∀ z, aux_sym_5787 l z → aux_sym_5355 l z = m := fun l => (em (∃ z, aux_sym_5787 l z)).elim
    (fun ⟨z, n⟩ => ⟨_, fun _ n' => aux_sym_3328 a aux_sym_3798 n' n⟩) fun n => ⟨0, fun z u => (n ⟨z, u⟩).elim⟩
  choose mU hU using this
  have : Countable (aux_sym_9078.AuxNs196 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := @submodule_lem_13
  have : Countable (aux_sym_9078.Lie (g + r)) := (LieSubalgebra.toSubmodule_injective).countable
  obtain ⟨-, -, 𝓗, hH, -, -, co, -⟩ := a.aux_sym_4537 g r
  refine mem_of_mvpoly_matrix_lem_4 a.G.f.fld_917 a.G.f.fld_710 a.G.f.fld_1818 a.G.f.fld_1254 a.G.f.fld_1842 aux_sym_11031 (pl := aux_sym_861) (π := aux_sym_861 (0, B.D.y₀)) (ε := fromBlocks 1 0 0 0) (mU := mU)
    (aux_sym_10315 := aux_sym_10315 M ⊥) (aux_sym_5787 := aux_sym_5787) (ws := aux_sym_179) (aux_sym_1032 := aux_sym_1032 M) (Ω := G.aux_sym_3431.X) (pt := G.aux_sym_283) aux_sym_1403
    (fun S => exists₂_congr fun l z => and_congr_right fun _ => and_iff_right (aux_le_lem_1857 a _)) aux_sym_3055 aux_sym_2416
    (fun l z n => hU l z n ▸ al r _ 𝒟 h3 B κ θ 𝒯 b l z n) (rel r _ 𝒟 h3 B κ θ 𝒯 b)
    ⟨_, fun p hp => ⟨((l1 g r B).1 ⊥ 𝒟.symm p hp).2.1, ?_⟩⟩ (fun _ _ => aux_mem_lem_2483) (fun l p => (Set.countable_range
      fun t : aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n => aux_sym_192 t.1 t.2 p).mono fun z u => ?_) G.op (fun _ => aux_lem_10371 G)
    (fun i v u => (of_complex_lem_155 _ (((hH _).1 (co M i.1)).1 _ u.1)).mul (of_complex_lem_155 _ ((aux_lem_16464 x.aux_sym_7426 m0 h3 b G.c aux_sym_298.aux_sym_9507.aux_mem_lem_1004).elim
      fun _ ⟨_, _, h⟩ => h.2.2.1 i.2 _ u.2))) (fun y₁ hy => ?_) (fun W W' c₀ l z hW hW' aux_sym_1793 h0 n aux_sym_5928 => ?_)
    (fun c₀ β Q n hβ hQ rk cl ne => ?_) hV
  · rintro _ ⟨γ, c1, δ, c2, z, aux_sym_10146, rfl⟩
    obtain rfl := aux_sym_9191 p hp z aux_sym_10146
    obtain ⟨_, -, -, m, -⟩ := (aux_sym_8424 g r B).1 γ (aux_sym_2832.aux_sym_9218 a.l c1) δ (aux_sym_10111 x.lv _ h3 c2)
    obtain ⟨s, s0, d1⟩ := (((a.b.aux_sym_9596 g r M c _ aux_sym_1573).mem γ).1 c1).2 _ hp.1
    obtain ⟨s', s1, d2⟩ := (b.sep _ hp.2 _ (m z hp).1.2).2 ⟨δ, c2, rfl⟩
    exact ⟨(m z hp).1, s * s', mul_ne_zero s0 s1, funext fun i =>
      (congrArg₂ (· * ·) (congrFun d1 i.1) (congrFun d2 i.2)).trans (mul_mul_mul_comm _ _ _ _)⟩
  · obtain ⟨_, rfl, ⟨γ, -, δ, -, _, rfl, e⟩, -⟩ := aux_mem_lem_1600 a (Set.singleton_subset_iff.2 (L.aux_mem_lem_1638 u.1.1.1 u.1.2.1)) u.2
    exact ⟨(γ, δ), e.symm⟩
  · obtain ⟨⟨c₁, _⟩, n₁⟩ := Function.ne_iff.1 (aux_sym_1403.ne _ hy)
    replace n₁ := left_ne_zero_of_mul n₁
    obtain ⟨c₂, k, h, g1, g2, -, aux_sym_8244, aux_sym_10718⟩ := aux_lem_16464 x.aux_sym_7426 m0 h3 b G.c hy.2
    obtain ⟨L, -, -, 𝒞, f, aux_sym_5928⟩ := atlas r c₁
    have aux_sym_8600 : ∀ z : B.P r, eval (aux_sym_2838 (aux_sym_2832.co M) θ z) (.X (c₁, c₂) * rename (c₁, ·) h) =
        aux_sym_2832.co M z.1 c₁ * θ z.2 c₂ * (aux_sym_2832.co M z.1 c₁ ^ k * eval (θ z.2) h) := fun z => by
      rw [map_mul, eval_X, eval_rename, ← hom g1]; rfl
    refine ⟨(c₁, c₂), _, _, (isHomogeneous_X ℂ (c₁, c₂)).mul (g1.rename_isHomogeneous (f := (c₁, ·))), (aux_sym_8600 _).trans_ne
      (mul_ne_zero (mul_ne_zero n₁ (aux_sym_8244 _ hy.2 g2)) (mul_ne_zero (pow_ne_zero _ n₁) g2)), fun z _ n => left_ne_zero_of_mul (aux_sym_8600 z ▸ n), _,
      f.image fun Y => {v : aux_sym_298.complexDef_360 G.aux_sym_3431 | v ∘ .inl ∈ Y.U.Ω ∧ v ∘ .inr ∈ {v ∈ G.c.Ω | eval (θ (G.c.pt v)) h ≠ 0}}, fun v u n => ?_,
      Set.forall_mem_image.2 fun Y _ => ⟨fun v u => ⟨⟨Y.mu.mem _ u.1, u.2.1⟩, mul_ne_zero (Y.rat _ u.1).1
        (aux_sym_8244 _ (G.c.bij.1 _ u.2.1).1 u.2.2)⟩, ?_⟩⟩
    · rw [aux_sym_8600] at n
      obtain ⟨Y, c1, c2⟩ := aux_sym_5928 _ u.1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
      exact ⟨_, ⟨Y, c1, rfl⟩, c2, u.2, right_ne_zero_of_mul (right_ne_zero_of_mul n)⟩
    · exact (congrArg (AuxStruct76 _ · _ _ _) (funext fun v => funext fun k => div_mul_div_comm _ _ _ _)).mp ((aux_sym_8515 a j Y).aux_decl_100 aux_sym_10718)
  · obtain ⟨l', z', c1, c2, aux_sym_10146, i, s, aux_sym_10046, aux_sym_4544, aux_sym_6327⟩ := aux_lem_4004 a x j aux_sym_8424 aux_sym_2187 aux_sym_1573 G m0 h3 b rfl aux_sym_1403 hW hW' aux_sym_1793 h0 n aux_sym_5928
    rw [← hU l z n, ← c2]
    obtain ⟨q, η, R, d1, d2, d3⟩ := aux_sym_3953 a x aux_sym_1247 G c1
    have aux_sym_6317 := aux_sym_6327.self_of_nhds.1
    have aux_sym_5663 := (d3 _ aux_sym_6317.1 aux_sym_6317.2.2).1
    exact ⟨q, i, s, η ∘ s, R ∘ s, fun p hp w u => aux_sym_10146 (d2 p hp w u.1.1), ⟨aux_sym_10046, aux_sym_5663.1.comp aux_sym_10046, fun p p' => (aux_sym_5663.2 p p').comp aux_sym_10046⟩, aux_sym_6317.1, aux_sym_4544,
      aux_sym_6327.mono fun τ u => ⟨⟨u.1.2.1, (d3 _ u.1.1 u.1.2.2).2, d1 _⟩, u.2⟩⟩
  · have m := fun t u => aux_lem_10371 G (cl t u).1.1
    have aux_sym_5811 : aux_sym_9078.aux_sym_8435 fun t => aux_decl_368 (G.aux_sym_283 (β t)) := differentiableOn_pi.1 fun t u =>
      (complex_analytic_lem_95 G (cl t u).1.1).differentiableAt.comp_differentiableWithinAt t (differentiableOn_pi.2 hβ t u)
    obtain ⟨l, c1, c2, aux_sym_10146⟩ := as h3 r B κ θ 𝒯 b (fun t => G.aux_sym_283 (β t)) c₀ ⟨⟨fun i => aux_sym_5811 (.inl i), fun t u => (m t u).1⟩,
      fun i => aux_sym_5811 (.inr i), fun t u => (m t u).2, ne⟩ fun t u => (cl t u).1.2
    exact ⟨l, c1, c2, fun b' h => hU l _ c1 ▸ aux_sym_10146 n b' (of_complex_dist_lem_9 a x (fun t u => (m t u).2) aux_sym_5811 hQ (fun t u => (cl t u).2) rk) h⟩
theorem aux_lem_6380 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (j : aux_sym_10635) (aux_sym_3798 : auxDef_4049) (atlas : aux_sym_2832.aux_sym_5475.auxDef_7488) : auxDef_8797 :=
  fun aux_sym_11031 aux_sym_8424 l1 aux_sym_1247 aux_sym_2187 aux_sym_10135 al aux_sym_6643 rel _ as _ => aux_lem_27734 a x y j aux_sym_3798 atlas aux_sym_11031 aux_sym_8424 l1 aux_sym_1247 aux_sym_2187 aux_sym_10135 al aux_sym_6643 rel as
end AuxNs1671.G
