import Proofs.Convex.ConvexMatrixDetDefs

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.aux_sym_1764
open Matrix Complex aux_sym_6671 Filter Topology AuxNs6218 AuxNs1671.L
open aux_sym_9078 (aux_sym_3628 aux_sym_5591 aux_sym_822)
open aux_sym_9078.aux_sym_5475 (sym aux_sym_1184 linearMapDef_78 aux_eq_lem_13595 aux_eq_lem_569 AuxNs14 aux_sym_10288)
open aux_sym_2832 (co aux_sym_267 aux_sym_358 aux_sym_4028 aux_sym_5578 aux_sym_9323 aux_sym_10858)
open aux_sym_2832.aux_sym_5475 (complexFinsetProdDef_5 aux_sym_8103 prod_ne_zero_of_complex_finset_lem)
variable {g r M : ℕ} {B : AuxNs6218 g} {κ : Type} [Fintype κ] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {W : Set (B.P r)} {G : aux_sym_298.AuxStruct92} {Φ : aux_sym_298.complexDef_360 G → B.P r}

theorem aux_lem_14757 (a : AuxStruct182) {A : Set ℂ} {T : ℂ → aux_sym_3628 (g + r)} (m : ∀ u ∈ AuxNs14, T u ∈ aux_sym_10858 g r) (h : aux_sym_9292 (ex A) T)
    (j : aux_sym_9292 (ex A) fun u => aux_sym_267 (aux_sym_822 (aux_sym_358 (T u)))) : aux_sym_9292 (ex A) fun u => aux_sym_2832.aux_sym_8744 (T u) := by
  have mu : ∀ {a b c : Type} [Fintype b] (P : Matrix a b ℝ) (Q : Matrix b c ℝ), aux_sym_267 (P * Q) = aux_sym_267 P * aux_sym_267 Q :=
    fun _ _ => Matrix.map_mul (f := ofRealHom)
  have aux_sym_6786 : ∀ {a b : Type} (P Q : Matrix a b ℝ), aux_sym_267 (P - Q) = aux_sym_267 P - aux_sym_267 Q := fun _ _ => Matrix.ext fun _ _ => ofReal_sub _ _
  have z : aux_sym_9292 (ex A) fun u => aux_sym_5578 (T u) := .aux_decl_68 fun i j => h.aux_sym_6188 _ _
  have z' : ∀ f : ℂ → ℝ, (∀ t, |f t| ≤ ‖t‖) → aux_sym_9292 (ex A) fun u => aux_sym_267 (fromRows ((aux_sym_5578 (T u)).map f) (0 : Matrix (Fin g) _ ℝ)) := fun f b =>
    .aux_decl_68 (Sum.rec (fun i j => aux_lem_7908 (z.aux_sym_6188 i j) fun u _ _ => (norm_real _).trans_le (b _)) fun i j => (ex A).zero_mem)
  have v : aux_sym_9292 (ex A) fun u => aux_sym_267 (aux_sym_4028 (T u)) := ((z' re abs_re_le_norm).aux_sym_60 (j.mul (z' im abs_im_le_norm))).aux_sym_3986 fun u _ => by
    rw [← mu, ← aux_sym_6786, aux_sym_822, fromBlocks_mul_fromRows]
    congr 1
    ext (i | i) k <;> simp [aux_sym_4028, Matrix.mul_assoc]
  have v2 : aux_sym_9292 (ex A) fun u => aux_sym_267 (aux_sym_4028 (T u)).toRows₂ := .aux_decl_68 fun i j => v.aux_sym_6188 (Sum.inr i) j
  have s : aux_sym_9292 (ex A) fun u => aux_sym_9323 (T u) := (aux_sym_9292.aux_decl_68 fun i j => h.aux_sym_6188 _ _).add (((v2.aux_sym_79.mul z).add (z.aux_sym_79.mul v2)).smul _)
  have w : aux_sym_9292 (ex A) fun u => aux_sym_267 (aux_sym_822 (aux_sym_358 (T u)) * aux_sym_4028 (T u)) := (j.mul v).aux_sym_3986 fun u _ => mu _ _
  have b : aux_sym_9292 (ex A) fun u => aux_sym_267 (aux_sym_2832.aux_sym_6869 (aux_sym_4028 (T u)) (aux_sym_822 (aux_sym_358 (T u)) * aux_sym_4028 (T u))) :=
    (((w.aux_sym_79.mul (.const (aux_sym_267 (J (Fin g) ℝ)))).mul v).aux_sym_60 ((v.aux_sym_79.mul (.const (aux_sym_267 (J (Fin g) ℝ)))).mul w)).aux_sym_3986 fun u _ => by
      rw [aux_sym_2832.aux_sym_6869, aux_sym_6786, mu _ (aux_sym_4028 _), mu _ (J _ _), mu _ (_ * _), mu _ (J _ _)]; rfl
  have p := (v.smul I).aux_sym_60 w
  refine aux_sym_9292.aux_sym_3986 (.aux_decl_68 fun i k => ?_) fun u h => (a.l.aux_sym_8447 g r _ (m u h)).2.2.1
  obtain ⟨i, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective i
  obtain ⟨k, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective k
  simp only [aux_sym_2832.aux_sym_241, aux_sym_2832.aux_sym_7739, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  have c := (ex A).algebraMap_mem
  rcases i with i | i | i <;> rcases k with k | k | k
  exacts [j.aux_sym_6188 i k, c _, p.aux_sym_6188 i k, neg_mem ((p.aux_sym_79.mul (.const _)).aux_sym_6188 i k), c _, ((s.smul _).aux_sym_60 (b.smul _)).aux_sym_6188 i k, c _, c _, c _]

variable (θ Φ) in
structure Loc (c₀ : aux_sym_2832.aux_sym_3063 g r M × κ) (𝒰 : Finset (aux_sym_2832.aux_sym_3063 g r M × κ)) (U : aux_sym_298.AuxNs2909 G (Option (aux_sym_2832.aux_sym_3063 g r M × κ))) : Prop where
  top : U.Γ = ⊤
  om : U.Ω = G.X ∩ Φ ⁻¹' complexFinsetProdDef_5 (B.X r) (aux_sym_2838 (co M) θ) 𝒰
  x : U.x = fun v => aux_sym_8103 (aux_sym_2838 (co M) θ) c₀ 𝒰 (Φ v)
  aux_sym_5420 : ∀ v ∈ G.X, (∀ k, AnalyticAt ℂ (fun v => co M (Φ v).1 k) v) ∧ ∀ i, AnalyticAt ℂ (fun v => θ (Φ v).2 i) v
  aux_sym_1794 : U.Ω.Nonempty → ∃ P, aux_sym_298.mvpolyIdealComplexDef_7 U P
  conn : IsPreconnected U.Ω
  sep : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → Φ v' ∈ aux_sym_1032 M {Φ v}
  aux_sym_9921 : ∀ β, aux_sym_298.aux_sym_9390 U β → (aux_sym_9292 (ex aux_sym_212) fun u => (aux_sym_2832.aux_sym_8744 (Φ (β u)).1, aux_sym_135 (Φ (β u)).2)) ∧
    (∀ i j, (fun u => (Real.exp |(aux_sym_9323 (Φ (β u)).1 i j).im| : ℂ)) ∈ ex aux_sym_212) ∧
    (fun u => (co M (Φ (β u)).1 c₀.1)⁻¹) ∈ ex aux_sym_212 ∧ (fun u => (θ (Φ (β u)).2 c₀.2)⁻¹) ∈ ex aux_sym_212
theorem aux_lem_12755 {𝒯 h_step_53088} (y : AuxStruct44) (aux_sym_9404 : aux_sym_2832.DetComplexDerivStruct g r M 𝒯) (b : B.D.Base M θ h_step_53088) {z z' : B.P r} (m : z ∈ B.X r) (h : z' ∈ aux_sym_1032 M {z}) :
    aux_sym_5591 (aux_sym_2838 (co M) θ z) (aux_sym_2838 (co M) θ z') ∧ aux_sym_5591 (aux_sym_2838 (co M) θ z') (aux_sym_2838 (co M) θ z) := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  obtain ⟨s, s0, e⟩ := ((aux_sym_9404.mem γ).1 u).2 _ m.1
  obtain ⟨t, t0, e'⟩ := (b.sep _ m.2 _ ((((y.lv _ M).1 δ).1 v).1.2.le ⟨_, m.2, rfl⟩)).2 ⟨δ, v, rfl⟩
  refine ⟨⟨s * t, mul_ne_zero s0 t0, funext fun i => ?_⟩, s⁻¹ * t⁻¹, by simp [s0, t0], funext fun i => ?_⟩ <;>
    simp only [aux_sym_2838, e, e', Pi.smul_apply, smul_eq_mul] <;> field_simp
theorem aux_sym_4795 (a : AuxStruct182) (y : AuxStruct44) (aux_sym_10669 : aux_sym_924) (M0 : 0 < M) {c h_step_4764 h_step_6179 𝒯} (aux_sym_1573 : aux_sym_2832.aux_sym_8606 g M c h_step_4764) (b : B.D.Base M θ h_step_6179)
    (aux_sym_1403 : aux_sym_9078.F.AuxNs400 (B.X r) (aux_sym_2838 (co M) θ) 𝒯) {p} (aux_sym_861 : p ∈ B.X r) : ∃ c₀ 𝒰, c₀ ∈ 𝒰 ∧ p ∈ complexFinsetProdDef_5 (B.X r) (aux_sym_2838 (co M) θ) 𝒰 ∧
      ∀ W G Φ π, aux_sym_1905 M W G Φ π → aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_9078.F.aux_sym_4243 (aux_sym_2838 (co M) θ)) (aux_sym_1032 M W) → ∃ U, Loc θ Φ c₀ 𝒰 U := by
  classical
  have aux_sym_9404 := a.b.aux_sym_9596 g r M c h_step_4764 aux_sym_1573
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (aux_sym_1403.ne p aux_sym_861)
  obtain ⟨h_step_2485, u₁⟩ : ∃ 𝒰 : Finset _, ∀ k, k ∈ 𝒰 ↔ co M p.1 k ≠ 0 := ⟨Finset.univ.filter _, fun k => Finset.mem_filter_univ k⟩
  obtain ⟨h_step_1661, aux_sym_2424⟩ : ∃ 𝒰 : Finset _, ∀ k, k ∈ 𝒰 ↔ θ p.2 k ≠ 0 := ⟨Finset.univ.filter _, fun k => Finset.mem_filter_univ k⟩
  have u : ∀ k, k ∈ h_step_2485 ×ˢ h_step_1661 ↔ aux_sym_2838 (co M) θ p k ≠ 0 := fun k => by rw [Finset.mem_product, u₁, aux_sym_2424, aux_sym_2838, mul_ne_zero_iff]
  have c0 := (u c₀).2 n₀
  obtain ⟨c1, c2⟩ := Finset.mem_product.1 c0
  refine ⟨c₀, _, c0, ⟨aux_sym_861, Finset.prod_ne_zero_iff.2 fun k => (u k).1⟩, fun W G Φ π h aux_sym_8367 => ?_⟩
  have X : ∀ v ∈ G.X, Φ v ∈ B.X r := fun v m => h.im.2 (h.im.1.le ⟨v, m, rfl⟩)
  have om : ∀ z, z ∈ complexFinsetProdDef_5 (B.X r) (aux_sym_2838 (co M) θ) (h_step_2485 ×ˢ h_step_1661) ↔ z.1 ∈ complexFinsetProdDef_5 (aux_sym_10858 g r) (co M) h_step_2485 ∧ z.2 ∈ complexFinsetProdDef_5 B.D.X θ h_step_1661 := fun z => by
    simp only [complexFinsetProdDef_5, Set.mem_ofPred, Finset.prod_ne_zero_iff, Finset.mem_product, aux_sym_2838, mul_ne_zero_iff]
    exact ⟨fun m => ⟨⟨m.1.1, fun k i => (m.2 (k, c₀.2) ⟨i, c2⟩).1⟩, m.1.2, fun k i => (m.2 (c₀.1, k) ⟨c1, i⟩).2⟩,
      fun m => ⟨⟨m.1.1, m.2.1⟩, fun k i => ⟨m.1.2 _ i.1, m.2.2 _ i.2⟩⟩⟩
  have aux_sym_7269 : aux_sym_2832.aux_sym_5475.aux_sym_6058 h_step_4764 h_step_2485 := ⟨(aux_sym_9404.off _ aux_sym_861.1).1.imp fun T i => ⟨i.1, fun k j => (u₁ _).2 (Finset.prod_ne_zero_iff.1 i.2 k j)⟩,
    fun o => ((aux_sym_9404.off _ aux_sym_861.1).2 o).imp fun k => (u₁ _).2⟩
  obtain ⟨U₁, i₁, mu, -⟩ := (aux_sym_10669.aux_sym_2578 g r M c h_step_4764 aux_sym_1573).2 _ aux_sym_7269 _ c1
  obtain ⟨C, hC⟩ := y.aux_sym_6753 B.D
  obtain ⟨a', ρ, aux_sym_4952, aux_sym_2464, aux_sym_6690, h₁, h₂⟩ := hC M
  obtain ⟨T, t1, t2⟩ := b.model.aux_sym_4076 _ aux_sym_861.2
  obtain ⟨U₂, -, aux_sym_7167, aux_sym_4350, -⟩ := y.ub B.D C M a' ρ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690 κ θ h_step_6179 M0 b T t1 h_step_1661
    (fun k j => (aux_sym_2424 _).2 (Finset.prod_ne_zero_iff.1 t2 k j)) _ c2
  obtain ⟨Q₁, q₁⟩ := mvpoly_complex_ne_zero_of_finset_lem_2 (.sectL _ c₀.2) (𝒰 := h_step_2485 ×ˢ h_step_1661) (𝒰' := h_step_2485) (Finset.map_subset_iff_subset_preimage.2 fun k i => by simpa [c2])
  obtain ⟨Q₂, q₂⟩ := mvpoly_complex_ne_zero_of_finset_lem_2 (.sectR c₀.1 _) (𝒰 := h_step_2485 ×ˢ h_step_1661) (𝒰' := h_step_1661) (Finset.map_subset_iff_subset_preimage.2 fun k i => by simpa [c1])
  obtain ⟨L₁, L₂, R, s⟩ := split (r := r) C
  have e1 := fun v m => aux_eq_lem_13595 (X v m).1.1
  have e2 := fun v m => C.bij.2 _ (X v m).2
  have a1 : ∀ v ∈ G.X, AnalyticAt ℂ (fun v => aux_sym_1184 (Φ v).1) v ∧ AnalyticAt ℂ (fun v => C.cd (Φ v).2) v := fun v m =>
    ⟨((L₁.analyticAt _).comp (h.aux_sym_5420 v m).1).congr ((G.op.eventually_mem m).mono fun v m => (s _ (X v m)).1),
      ((L₂.analyticAt _).comp (h.aux_sym_5420 v m).1).congr ((G.op.eventually_mem m).mono fun v m => (s _ (X v m)).2.1)⟩
  have aux_sym_5420 : ∀ v ∈ G.X, (∀ k, AnalyticAt ℂ (fun v => co M (Φ v).1 k) v) ∧ ∀ i, AnalyticAt ℂ (fun v => θ (Φ v).2 i) v := fun v m => by
    obtain ⟨-, -, 𝓗, H, -, -, H', -⟩ := a.aux_sym_4537 g r
    obtain ⟨h_step_25272, -, -, -, H''⟩ := y.mod B.D C
    exact ⟨fun k => ((((H _).1 (H' M k)).1 _ ((e1 v m).symm.subst (motive := (· ∈ aux_sym_10858 g r)) (X v m).1)).comp
      (f := fun v => aux_sym_1184 (Φ v).1) (a1 v m).1).congr ((G.op.eventually_mem m).mono fun v m => congrArg (co M · k) (e1 v m)), fun i =>
      (((H'' _).1 (b.aux_sym_5811 i).1 _ (e2 v m).1).comp (f := fun v => C.cd (Φ v).2) (a1 v m).2).congr
        ((G.op.eventually_mem m).mono fun v m => congrArg (θ · i) (e2 v m).2.1)⟩
  have a2 : ∀ k, ∀ v ∈ G.X, AnalyticAt ℂ (fun v => aux_sym_2838 (co M) θ (Φ v) k) v := fun k v m => ((aux_sym_5420 v m).1 k.1).mul ((aux_sym_5420 v m).2 k.2)
  have a3 : AnalyticOnNhd ℂ (fun v => ∏ k ∈ h_step_2485 ×ˢ h_step_1661, aux_sym_2838 (co M) θ (Φ v) k) G.X := fun v m =>
    Finset.analyticAt_fun_prod _ fun k _ => a2 k v m
  generalize h_step_2485 ×ˢ h_step_1661 = 𝒰 at *
  set Ω := G.X ∩ Φ ⁻¹' complexFinsetProdDef_5 (B.X r) (aux_sym_2838 (co M) θ) 𝒰
  have o : IsOpen Ω := isOpen_iff_mem_nhds.2 fun v m => ((G.op.eventually_mem m.1).and
    ((a3 v m.1).continuousAt.eventually_ne m.2.2)).mono fun v m => ⟨m.1, X v m.1, m.2⟩
  have n := fun v (m : v ∈ Ω) => Finset.prod_ne_zero_iff.1 m.2.2 _ c0
  have aux_sym_6438 : AnalyticOnNhd ℂ (fun v => aux_sym_8103 (aux_sym_2838 (co M) θ) c₀ 𝒰 (Φ v)) Ω := fun v m => analyticAt_pi_iff.2 (Option.rec
    (((a2 _ v m.1).pow _).div (a3 v m.1) m.2.2) fun k => (a2 k v m.1).div (a2 _ v m.1) (n v m))
  have f1 : ∀ v ∈ Ω, aux_sym_1184 (Φ v).1 ∈ U₁.Ω ∧ U₁.x (aux_sym_1184 (Φ v).1) = fun o => MvPolynomial.eval (aux_sym_8103 (aux_sym_2838 (co M) θ) c₀ 𝒰 (Φ v)) (Q₁ o) :=
    fun v m => by
      simp only [i₁.2.1, i₁.2.2, Set.mem_preimage, e1 v m.1]
      exact ⟨((om _).1 m.2).1, q₁ _ _ _ _ _ _ _ (θ (Φ v).2 c₀.2) c1 (fun _ => rfl) m.2.2⟩
  have f2 : ∀ v ∈ Ω, C.cd (Φ v).2 ∈ U₂.Ω ∧ U₂.x (C.cd (Φ v).2) = fun o => MvPolynomial.eval (aux_sym_8103 (aux_sym_2838 (co M) θ) c₀ 𝒰 (Φ v)) (Q₂ o) :=
    fun v m => by
      simp only [aux_sym_7167, aux_sym_4350, Set.mem_inter_iff, Set.mem_preimage, (e2 v m.1).2.1]
      exact ⟨⟨(e2 v m.1).1, ((om _).1 m.2).2⟩, q₂ _ _ _ _ _ _ _ _ c2 (fun k => mul_comm (co M (Φ v).1 c₀.1) (θ (Φ v).2 k)) m.2.2⟩
  have pa := fun z m z' i => prod_ne_zero_of_complex_finset_lem c₀ 𝒰 (aux_lem_12755 y aux_sym_9404 b (z := z) (z' := z') m i).1
  refine ⟨⟨⊤, Ω, _, o, fun _ _ _ m => m.1, fun γ _ v m => ?g1, aux_sym_6438, fun v m => ?g2, fun K k => ?aux_sym_8244⟩,
    rfl, rfl, rfl, aux_sym_5420, fun ne => ?aux_sym_10718, ?aux_sym_1654, fun v m v' m' e => ?aux_sym_4651, fun β xl => ?aux_sym_421⟩
  case g1 =>
    have i := (((aux_sym_298.aux_sym_4079 G v).2 γ m.1).2.2.2 1).1
    have j := ((h.aux_sym_4391 _).1 ⟨γ, rfl⟩).1
    have := pa _ m.2.1 _ ⟨_, j.1, _, j.2, _, rfl, (h.aux_sym_5420 v m.1).2.2 γ⟩
    exact ⟨⟨i, X _ i, this.1 m.2.2⟩, this.2⟩
  case g2 =>
    have d := fun k => (analyticAt_pi_iff.1 (aux_sym_6438 v m) k).differentiableAt
    obtain ⟨f, hf⟩ := aux_sym_2832.aux_sym_5475.complex_eq_zero_lem_53 (fun k => (fderiv ℂ (fun v => aux_sym_8103 (aux_sym_2838 (co M) θ) c₀ 𝒰 (Φ v) k) v).toLinearMap)
      fun z e => (h.aux_sym_5420 v m.1).2.1 (by
        replace e : fderiv ℂ (fun v => aux_sym_8103 (aux_sym_2838 (co M) θ) c₀ 𝒰 (Φ v)) v z = 0 := by rw [fderiv_pi d]; exact funext e
        rw [((R.hasFDerivAt.comp v ((a1 v m.1).1.differentiableAt.hasFDerivAt.prodMk (a1 v m.1).2.differentiableAt.hasFDerivAt)
          ).congr_of_eventuallyEq ((G.op.eventually_mem m.1).mono fun v m => (s _ (X v m)).2.2.symm)).fderiv, map_zero]
        exact (congrArg R (Prod.ext (aux_sym_9322 (aux_sym_6438 v m) (a1 v m.1).1 (U₁.aux_sym_5420 _ (f1 v m).1) ((o.eventually_mem m).mono fun v m => (f1 v m).2)
          (U₁.aux_sym_8220 _ (f1 v m).1) e) (aux_sym_9322 (aux_sym_6438 v m) (a1 v m.1).2 (U₂.aux_sym_5420 _ (f2 v m).1) ((o.eventually_mem m).mono fun v m => (f2 v m).2)
            (U₂.aux_sym_8220 _ (f2 v m).1) e))).trans R.map_zero)
    refine ⟨f, ?_⟩
    rw [fderiv_pi fun p => d (f p)]
    exact (injective_iff_map_eq_zero _).2 fun z e => hf z (congrFun e)
  case aux_sym_8244 =>
    obtain ⟨K₁, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := U₁.proper _ (k.image (continuous_pi fun o => MvPolynomial.continuous_eval (Q₁ o)))
    obtain ⟨K₂, l1, aux_sym_1247, aux_sym_2187⟩ := U₂.proper _ (k.image (continuous_pi fun o => MvPolynomial.continuous_eval (Q₂ o)))
    have i : (sym '' K₁) ×ˢ (C.pt '' K₂) ⊆ complexFinsetProdDef_5 (B.X r) (aux_sym_2838 (co M) θ) 𝒰 := fun z ⟨⟨_, i, e⟩, _, j, e'⟩ =>
      (om z).2 ⟨e ▸ i₁.2.1.le (aux_sym_5336 i), e' ▸ (aux_sym_7167.le (l1 j)).2⟩
    obtain ⟨K', m1, aux_sym_1112, aux_sym_9946⟩ := h.aux_sym_8427 _ (fun z m => (i m).1) ((aux_sym_5555.image linearMapDef_78.continuous_of_finiteDimensional).prod
      (aux_sym_1247.image_of_continuousOn (C.aux_sym_5420.1.continuousOn.mono fun v m => (aux_sym_7167.le (l1 m)).1)))
    refine ⟨K', fun v m => ?_, aux_sym_1112, fun v m e => ?_⟩
    · obtain ⟨m, γ, u, δ, w, z, j, e⟩ := m1 m
      exact ⟨m, X v m, (pa z (i j).1 _ ⟨γ, u, δ, w, z, rfl, e⟩).1 (i j).2⟩
    · obtain ⟨γ, u, j⟩ := aux_sym_3657 _ (f1 v m).1 ⟨_, e, (f1 v m).2.symm⟩
      obtain ⟨δ, -, j'⟩ := aux_sym_2187 _ (f2 v m).1 ⟨_, e, (f2 v m).2.symm⟩
      refine (aux_sym_9946 v m.1 γ (i₁.1.le u) δ.1 δ.2 ⟨⟨_, j, ?_⟩, _, j', ?_⟩).imp fun _ i => ⟨trivial, i⟩
      · exact ((aux_sym_10669.aux_sym_4350 _ _).2 γ (U₁.aux_sym_8917 γ u _ (f1 v m).1)).2.1.trans (congrArg _ (e1 v m.1))
      · exact ((congrArg _ (aux_sym_298.aux_eq_lem_5262 δ (e2 v m.1).1)).trans (aux_sym_6690.aux_sym_283 δ (e2 v m.1).1)).trans (congrArg _ (e2 v m.1).2.1)
  case aux_sym_10718 =>
    obtain ⟨v₀, m₀⟩ := ne
    obtain ⟨T, t1, t2⟩ := aux_sym_1403.aux_sym_4076 p aux_sym_861
    obtain ⟨P, p1, p2, aux_sym_838⟩ := (aux_sym_2832.aux_sym_5475.aux_lem_31745 _ _ (B.X r) (aux_sym_2838 (co M) θ) 𝒰 c₀ c0).2 (fun x e => aux_sym_1403.image x
      (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 e _ c0⟩) ⟨T, t1, Finset.prod_ne_zero_iff.2 fun k i =>
        Finset.prod_ne_zero_iff.1 e _ ((u k).2 (Finset.prod_ne_zero_iff.1 t2 k i))⟩) _ aux_sym_8367
      ⟨_, aux_mem_lem_2483 (h.im.1.le ⟨v₀, m₀.1, rfl⟩), m₀.2⟩
    refine ⟨P, p1, Set.ext fun x => ⟨fun i => ?_, fun ⟨v, m, e⟩ => e ▸ (aux_sym_838 _ m.2).2 (aux_mem_lem_2483 (h.im.1.le ⟨v, m.1, rfl⟩))⟩⟩
    obtain ⟨z, m, rfl⟩ := p2 i
    obtain ⟨γ, u, δ, w, z', j, e⟩ := (aux_sym_838 z m).1 i
    obtain ⟨v, j', rfl⟩ := h.im.1.ge j
    have := prod_ne_zero_of_complex_finset_lem c₀ 𝒰 (aux_lem_12755 y aux_sym_9404 b (X v j') ⟨γ, u, δ, w, _, rfl, e⟩).2
    exact ⟨v, ⟨j', X v j', this.1 m.2⟩, this.2⟩
  case aux_sym_1654 =>
    convert aux_sym_2832.aux_sym_5475.P.aux_sym_7554 _ _ _ G.op h.aux_sym_680 a3 using 1
    exact Set.ext fun v => and_congr_right fun m => and_iff_right (X v m)
  case aux_sym_4651 =>
    have i := fun k => (div_eq_div_iff (n v m) (n v' m')).1 (congrFun e (some k))
    obtain ⟨n1, aux_sym_6544⟩ := mul_ne_zero_iff.1 (n v m)
    obtain ⟨aux_sym_1186, aux_sym_9071⟩ := mul_ne_zero_iff.1 (n v' m')
    obtain ⟨γ, u, e⟩ := aux_sym_9404.sep _ m.2.1.1 _ m'.2.1.1 ⟨_, div_ne_zero aux_sym_1186 n1, funext fun k => by
      have := i (k, c₀.2); simp only [aux_sym_2838, Pi.smul_apply, smul_eq_mul] at this ⊢; field_simp at this ⊢; linear_combination -this⟩
    obtain ⟨δ, w, e'⟩ := (b.sep _ m.2.1.2 _ m'.2.1.2).1 ⟨_, div_ne_zero aux_sym_9071 aux_sym_6544, funext fun k => by
      have := i (c₀.1, k); simp only [aux_sym_2838, Pi.smul_apply, smul_eq_mul] at this ⊢; field_simp at this ⊢; linear_combination -this⟩
    exact ⟨γ, u, δ, w, _, rfl, Prod.ext e e'⟩
  case aux_sym_421 =>
    obtain ⟨aux_sym_8407, aux_sym_6691, t, aux_sym_5404⟩ := xl
    have d1 : AnalyticOnNhd ℂ (fun u => aux_sym_1184 (Φ (β u)).1) AuxNs14 := fun u m => (a1 _ (aux_sym_6691 m).1).1.comp (aux_sym_8407 u m)
    obtain ⟨t', -, aux_sym_9087⟩ := complex_norm_iff_lem_2.2 fun o => eval_lem_7 (complex_norm_iff_lem_2.1 (aux_mem_lem_1857 (A := AuxNs14) fun u m _ =>
      ((norm_real _).trans (norm_norm _)).trans_le (aux_sym_5404 u m))) (Q₁ o)
    have xl : aux_sym_2832.aux_sym_5475.aux_sym_9390 U₁ fun u => aux_sym_1184 (Φ (β u)).1 := ⟨d1, fun u m => (f1 _ (aux_sym_6691 m)).1, t', fun u m =>
      (f1 _ (aux_sym_6691 m)).2 ▸ ((norm_real _).trans (norm_norm _)).symm.trans_le (aux_sym_9087 u m m)⟩
    obtain ⟨t1, -, s1⟩ := aux_sym_10669.aux_sym_9921 g r _ U₁ mu _ xl
    obtain ⟨𝓜, -, s2, aux_sym_7098, -⟩ := aux_sym_10669.aux_sym_6905 g r M c h_step_4764 aux_sym_1573 _ aux_sym_7269 _ c1 U₁ i₁ mu
    have aux_sym_7858 := fun u (m : u ∈ AuxNs14) => aux_eq_lem_13595 (A := aux_sym_358 (Φ (β u)).1) (aux_sym_6691 m).2.1.1.2.1
    obtain ⟨t2, aux_sym_9858⟩ := aux_sym_10669.h_step_30325 g (fun u => aux_sym_1184 (aux_sym_358 (Φ (β u)).1)) (fun u m => analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1
      ((h.aux_sym_5420 _ (aux_sym_6691 m).1).1.comp (aux_sym_8407 u m)) (Sum.inl (_, _))) fun u m => (aux_sym_7858 u m).symm.subst (motive := (· ∈ aux_sym_9078.aux_sym_5808 g)) (aux_sym_6691 m).2.1.1.2
    obtain ⟨aux_sym_9222, k, aux_sym_4813⟩ := y.aux_sym_5608 B.D (fun u => (Φ (β u)).2) (fun u m => (aux_sym_6691 m).2.1.2) fun u m => analyticAt_pi_iff.2 fun i =>
      analyticAt_pi_iff.1 ((h.aux_sym_5420 _ (aux_sym_6691 m).1).1.comp (aux_sym_8407 u m)) (Sum.inr i)
    have aux_sym_5702 : ∀ (t : ℝ) (k : ℕ), (fun u => ((t * aux_sym_10288 u ^ k : ℝ) : ℂ)) ∈ ex aux_sym_212 := fun t k => by
      simp only [ofReal_mul, ofReal_pow]; exact (ex aux_sym_212).smul_mem (pow_mem complex_mem_lem_29 k) (t : ℂ)
    obtain ⟨-, aux_sym_8421, k', aux_sym_2697⟩ := b.aux_sym_5811 c₀.2
    refine ⟨(((aux_lem_14757 a (fun u m => (aux_sym_6691 m).2.1.1) (((aux_sym_9292.aux_decl_151 fun p => .aux_decl_157 (aux_iff_lem_1872.2 ⟨t1, fun u i j => (s1 u i j).2.1 p⟩)).aux_sym_378 linearMapDef_78).aux_sym_3986
      fun u m => (e1 _ (aux_sym_6691 m).1).symm) (.aux_decl_68 fun i j => mem_of_complex_norm_lem_6 (aux_sym_5702 t2 1) fun u _ m => (norm_real _).trans_le ?_)).aux_sym_378 (.inl ℂ _ _)).add
        ((aux_sym_9292.aux_decl_151 fun i => .aux_decl_157 (mem_of_complex_norm_lem_6 (aux_sym_5702 aux_sym_9222 k) fun u _ m => (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (aux_sym_4813 u m)))).aux_sym_378
          (.inr ℂ _ _))).aux_sym_3986 fun u _ => Prod.ext (add_zero _).symm (zero_add _).symm, fun i j => aux_mem_lem_1857 (C := t1) fun u m m' => ?_,
      aux_lem_7908 (aux_iff_lem_1872.2 ((aux_sym_7098 _ (s2 _ c1)).1 _ xl)) fun u _ m => by simp only [e1 _ (aux_sym_6691 m).1, le_refl], mem_of_complex_deriv_lem aux_sym_10669.aux_sym_3657 (C := |aux_sym_8421| * (1 + |aux_sym_9222|) ^ k') (c := k * k')
        (fun u m => (((aux_sym_5420 _ (aux_sym_6691 m).1).2 _).comp (aux_sym_8407 u m)).differentiableAt.differentiableWithinAt)
        (fun u m => right_ne_zero_of_mul (n _ (aux_sym_6691 m))) fun u m => (aux_sym_2697 _ (aux_sym_6691 m).2.1.2).trans ?_⟩
    · rw [pow_one, ← aux_sym_7858 u m]; exact (aux_sym_9858 u m).2 i j
    · rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← e1 _ (aux_sym_6691 m').1]; exact (s1 u m.1 m.2).2.2 i j
    · have i : 1 ≤ aux_sym_10288 u ^ k := one_le_pow₀ (by
        rw [aux_sym_10288, le_div_iff₀ m, Complex.sq_norm, normSq_apply]; simp; nlinarith [mul_self_nonneg u.re, show 0 < u.im from m])
      rw [pow_mul, mul_assoc, ← mul_pow, add_mul, one_mul]
      exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) (add_le_add i ((aux_sym_4813 u m).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans i)))) _) (by positivity) (abs_nonneg _)
end AuxNs1671.aux_sym_1764
