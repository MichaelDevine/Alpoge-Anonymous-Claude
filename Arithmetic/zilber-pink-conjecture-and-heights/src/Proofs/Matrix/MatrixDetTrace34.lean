import Proofs.Submodule.SubmoduleLinearMapComplexEq5
import Proofs.Matrix.MatrixDetComplexEq40
import Proofs.Matrix.MatrixDetSubalgebra2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.aux_sym_8064
open Matrix Filter Topology Metric
open aux_sym_6671.N.MatrixDetNs5 (aux_eq_lem_10830 aux_sym_8728)
open aux_sym_6671.aux_sym_10665.P (aux_sym_4150)
variable {D : AuxStruct54} (K : AuxStruct76 D) {y : aux_sym_3583 D.n ℝ} {f : aux_sym_6710 D} {k : ℕ}

abbrev aux_sym_7040 (y : aux_sym_3583 D.n ℝ) (k : ℕ) := aux_sym_6047 (fun x z : ℂ × aux_sym_3583 D.n ℂ => (0, ad D.L ℂ x.2 *ᵥ z.2))
  {x | D.pm y *ᵥ x.2 = 0 ∧ x.1 = (D.aux_sym_68 y * ad D.L ℂ x.2).trace} (1, 0) k
abbrev aux_decl_274 (l : Fin D.n) : ℂ × aux_sym_3583 D.n ℂ := (0, Pi.single l 1)
abbrev aux_sym_246 (i : Fin K.N) : ℂ × aux_sym_3583 D.n ℂ := (0, K.B *ᵥ Pi.single i 1)
theorem of_complex_lem_721 (aux_sym_4658 : complexDef_624) (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) (h : complexEventuallyNhdsDef_25 D f y) :
    aux_sym_7040 y k fun w => aux_sym_7230 K.V w (K.hat k f) (s, K.cd y) := by
  obtain ⟨aux_sym_5420, li, cm, -, r⟩ := aux_sym_4658 D K
  obtain ⟨i, e⟩ := (r y hy).2 s
  have v := fun x => aux_sym_5420 x (s, K.cd y)
  have a := complex_analytic_of_list_lem_2 v (((e k f).1 s0).1 h)
  have c : ∀ x w F, aux_sym_7230 K.V (x :: w) F = aux_sym_3308 K.V x (aux_sym_7230 K.V w F) := fun _ _ _ => rfl
  refine ⟨fun u w => ⟨fun x z => ?_, fun t x => ?_⟩, fun u x z w => ?_, fun x m w => ?_, fun w => ?_⟩
  · simp only [eq_of_list_lem_102]
    refine Eq.trans (congrArg (aux_sym_7230 K.V u · _) (funext fun q => ?_)) (nhds_of_complex_analytic_lem v (a (x :: w)) (a (z :: w)) u).eq_of_nhds
    rw [c, aux_sym_3308, (li q).1.map_add, map_add]; rfl
  · simp only [eq_of_list_lem_102]
    refine Eq.trans (congrArg (aux_sym_7230 K.V u · _) (funext fun q => ?_)) (congrFun (of_complex_lem_500 t u) _)
    rw [c, aux_sym_3308, (li q).1.map_smul, map_smul]; rfl
  · simp only [eq_of_list_lem_102]
    exact sub_eq_iff_eq_add'.2 (eq_add_neg_of_add_eq ((nhds_of_complex_analytic_lem v (a _) (a _) u).symm.trans (aux_lem_29521
      ((a w).eventually_analyticAt.mono fun q b => add_eq_of_eq_add_neg (sub_eq_iff_eq_add'.1 (cm x z q _ b))) u)).eq_of_nhds)
  · beta_reduce
    rw [c, aux_sym_3308, show x = (x.1, 0) + (0, x.2) by simp, (li _).1.map_add, i _ m.1, ← (li _).1.map_add, m.2, Prod.mk_add_mk,
      add_neg_cancel, add_zero, Prod.mk_zero_zero, (li _).1.map_zero, map_zero]
  · rw [eq_of_list_lem_102]
    refine (aux_lem_29521 ((e k f).2 h _) w).eq_of_nhds.trans
      (Eq.trans (congrArg (aux_sym_7230 K.V w · _) (funext fun q => ?_)) (congrFun (of_complex_lem_500 (k : ℂ) w) _))
    simp only [AuxStruct76.hat, AuxStruct76.aux_sym_6987, aux_sym_3308, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.mk_zero_zero, (li _).1.map_zero, map_zero]
    ring
theorem aux_eq_lem_1058 (σ : ℂ ≃+* ℂ) (G : aux_sym_5046 D.n ℂ) (v : aux_sym_3583 D.n ℂ) : G.map σ *ᵥ (σ ∘ v) = σ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec (σ : ℂ →+* ℂ) G v j).symm
include K in
theorem aux_lem_26606 (aux_sym_7353 : mvpolyTraceRingHomDef) (d : aux_sym_8668 D) {ν} (h : aux_sym_7040 d.y' k ν) : aux_sym_7040 d.y k fun w => d.σ.symm (ν (w.map d.τ)) := by
  refine ⟨fun u w => ⟨fun x z => ?_, fun t x => ?_⟩, fun u x z w => ?_, fun x m w => ?_, fun w => ?_⟩ <;>
    simp only [List.map_append, List.map_cons]
  · rw [show d.τ (x + z) = d.τ x + d.τ z from Prod.ext (map_add d.σ _ _)
      ((congrArg d.h.mulVec (funext fun _ => map_add d.σ _ _)).trans (mulVec_add d.h (d.σ ∘ x.2) (d.σ ∘ z.2))), (h.lin _ _).map_add, map_add]
  · rw [show d.τ (t • x) = d.σ t • d.τ x from Prod.ext (map_mul d.σ _ _)
      ((congrArg d.h.mulVec (funext fun _ => map_mul d.σ _ _)).trans (mulVec_smul d.h (d.σ t) (d.σ ∘ x.2))), (h.lin _ _).map_smul, smul_eq_mul, map_mul, d.σ.symm_apply_apply, smul_eq_mul]
  · rw [← map_sub, h.aux_sym_2220, map_neg]
    simp only [aux_sym_8668.τ, map_zero]
    rw [mulVec_mulVec, ← d.ok.2.2.1.2, ← mulVec_mulVec, ← aux_eq_lem_1058, show ad D.L ℂ (d.σ ∘ x.2) = (ad D.L ℂ x.2).map d.σ by
      ext i j; simp [ad, Matrix.sum_apply]]
  · obtain ⟨a, b⟩ := (aux_sym_7353 D K d).2.2.1 x.2
    rw [h.iso (d.τ x) ⟨a.1 m.1, (congrArg _ m.2).trans (b m.1)⟩, map_zero]
  · rw [show d.τ (1, 0) = (1, 0) from Prod.ext (map_one d.σ)
      ((congrArg d.h.mulVec (funext fun _ => map_zero d.σ)).trans (mulVec_zero _)), List.map_nil, h.aux_sym_538, map_mul, map_natCast]
theorem sum_eq_of_complex_lem_56 (v : Fin K.N → ℂ) : ∑ i, v i • aux_sym_246 K i = (0, K.B *ᵥ v) := by
  conv_rhs => rw [pi_eq_sum_univ' v, mulVec_sum]
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_zero, Finset.sum_const_zero, mulVec_smul, and_self]
theorem aux_sym_4680 (ch : N.aux_sym_8136) (hy : y ∈ D.X) (x : ℂ × aux_sym_3583 D.n ℂ) : x ∈ Submodule.span ℂ (insert (1, 0)
    ({x | D.pm y *ᵥ x.2 = 0 ∧ x.1 = (D.aux_sym_68 y * ad D.L ℂ x.2).trace} ∪ Set.range (aux_sym_246 K))) := by
  have d := (((ch D).1 _ aux_sym_4150).2 y hy).2.2.1
  have q : D.pm y * D.pm y = D.pm y := aux_eq_lem_10830 (aux_sym_8728 hy)
  obtain ⟨η, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) x.2
  obtain ⟨z, hz⟩ : ∃ z, z = x.2 - K.B *ᵥ K.A *ᵥ η := ⟨_, rfl⟩
  rw [show x = (x.1 - (D.aux_sym_68 y * ad D.L ℂ z).trace) • (1, 0) + (((D.aux_sym_68 y * ad D.L ℂ z).trace, z) + ∑ i, (K.A *ᵥ η) i • aux_sym_246 K i) by
    rw [sum_eq_of_complex_lem_56]; simp [hz]]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl))) (add_mem (Submodule.subset_span
    (.inr (.inl ⟨?_, rfl⟩))) (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (.inr (.inr ⟨i, rfl⟩)))))
  rw [hz, ← e, mulVec_mulVec, K.aux_sym_1303.2, ← sub_mulVec, mulVec_mulVec, mul_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_sub _ 1 (D.pm y), q,
    mul_one, sub_self, zero_mul, add_zero, sub_self, zero_mulVec]
variable (k f y) in
def aux_sym_56 (h : aux_sym_5046 D.n ℂ) (σ : ℂ ≃+* ℂ) (w : List (Fin K.N)) : ℂ :=
  aux_sym_8248 (fun l i => (h⁻¹ * K.B) l i) w fun u => σ (aux_sym_7230 K.V (u.map aux_decl_274) (K.hat k f) (1, K.cd y))
theorem slice (aux_sym_4658 : complexDef_624) {F : ℂ × (Fin K.N → ℂ) → ℂ} {s v} (a : AnalyticAt ℂ F (s, v)) (w : List (Fin K.N)) :
    aux_sym_7230 aux_decl_138 w (fun v => F (s, v)) v = aux_sym_7230 K.V (w.map (aux_sym_246 K)) F (s, v) := (pull (W := aux_decl_138) (β := aux_sym_246 K)
  (fun x => (aux_sym_4658 D K).1 x _) rfl _ (hasFDerivAt_prodMk_right s) (fun _ _ => (((aux_sym_4658 D K).2.1 _).2 _).symm) a w).eq_of_nhds
theorem aux_eq_lem_12254 {h : aux_sym_5046 D.n ℂ} (u : IsUnit h.det) (i : Fin K.N) :
    aux_sym_246 K i = ∑ l, (h⁻¹ * K.B) l i • ((0, h *ᵥ Pi.single l 1) : ℂ × aux_sym_3583 D.n ℂ) := by
  refine Prod.ext (by simp [Prod.fst_sum]) (funext fun j => ?_)
  have := congrFun (congrFun (mul_nonsing_inv_cancel_left h K.B u) j) i
  simpa [Prod.snd_sum, mul_apply (M := h), mul_comm] using this.symm
theorem aux_sym_110 (ch : N.aux_sym_8136) (aux_sym_4658 : complexDef_624) (aux_sym_7353 : mvpolyTraceRingHomDef) (c : aux_sym_8668 D) (h : complexEventuallyNhdsDef_25 D f c.y) :
    (∀ l l', l.Perm l' → aux_sym_56 K c.y f k c.h c.σ l = aux_sym_56 K c.y f k c.h c.σ l') ∧ ∀ f', complexEventuallyNhdsDef_25 D f' c.y' →
      (∀ w, aux_sym_7230 K.V (w.map (aux_sym_246 K)) (K.hat k f') (c.s, K.cd c.y') = aux_sym_56 K c.y f k c.h c.σ w) → K.J c k f f' := by
  obtain ⟨d, d1, d2, d3, aux_sym_5663, -⟩ := (aux_sym_7353 D K c).2.2.2.2.2.2.1
  have i : ∀ w : List (ℂ × aux_sym_3583 D.n ℂ), (w.map c.τ).map d.τ = w := fun w => List.map_map.trans (List.map_id'' (fun x => by
    simp only [Function.comp_apply, aux_sym_8668.τ, d1, aux_sym_5663]
    rw [aux_eq_lem_1058, mulVec_mulVec, nonsing_inv_mul _ c.ok.2.2.1.1, one_mulVec]
    exact Prod.ext (c.σ.symm_apply_apply _) (funext fun _ => c.σ.symm_apply_apply _)) w)
  have F := aux_lem_26606 K aux_sym_7353 d (d3 ▸ of_complex_lem_721 (k := k) K aux_sym_4658 c.ok.1 one_ne_zero h :)
  rw [d1, d2, d3, RingEquiv.symm_symm] at F
  have e := fun w => (aux_eq_lem_5002 (a := c.τ ∘ aux_decl_274) (fun i => (aux_eq_lem_12254 K c.ok.2.2.1.1 i).trans (Finset.sum_congr rfl fun l _ => by
    simp only [Function.comp_apply, aux_sym_8668.τ, map_zero]
    congr 3; ext j; simp [Pi.single_apply, apply_ite c.σ])) w F.lin).trans
      (show _ = aux_sym_56 K c.y f k c.h c.σ w by simp only [← List.map_map, i]; rfl)
  have b : ∀ v, D.pm D.y₀ *ᵥ K.B *ᵥ v = K.B *ᵥ v := fun v => by rw [mulVec_mulVec, K.op.2.2.2.2]
  have o := fun y m s f n => (((((aux_sym_4658 D K).2.2.2.2 y m).2 s).2 k f).1 n).1
  refine ⟨fun l l' p => (e l).symm.trans ((F.sym (fun i j => Prod.ext rfl ?_) p).trans (e l')), fun f' h' z =>
    ⟨o _ c.ok.1 _ _ one_ne_zero h, o _ c.ok.2.1 _ _ c.ok.2.2.2.1 h', fun w => ?_⟩⟩
  · exact ((congrArg _ (b _).symm).trans (mulVec_mulVec _ _ _)).trans
      ((congrArg (· *ᵥ _) (N.MatrixDetNs5.complex_eq_zero_lem_38 (aux_sym_8728 aux_sym_4150) (b _))).trans (zero_mulVec _))
  · have := F.ext (of_complex_lem_721 K aux_sym_4658 c.ok.2.1 c.ok.2.2.2.1 h') (aux_sym_4680 K ch c.ok.2.1) (fun w => (e w).trans (z w).symm) (w.map c.τ)
    rwa [i] at this
theorem of_complex_analytic_lem_3 (hy : y ∈ D.X) {S : (Fin K.N → ℂ) → ℂ} (a : AnalyticAt ℂ S (K.cd y)) : complexEventuallyNhdsDef_25 D (fun x => S (K.cd x)) y :=
  have e : ∀ x ∈ D.X, K.A *ᵥ D.co D.y₀ x = K.cd x := fun x m => by
    rw [← (K.bij.2 x m).2.2, mulVec_mulVec, K.aux_sym_1303.1, one_mulVec]
  ⟨_, a.comp_of_eq ((LinearMap.toContinuousLinearMap K.A.mulVecLin).analyticAt _) (e y hy),
    eventually_mem_nhdsWithin.mono fun x m => congrArg S (e x m).symm⟩
theorem aux_sym_6196 (ch : N.aux_sym_8136) (aux_sym_4658 : complexDef_624) (aux_sym_7353 : mvpolyTraceRingHomDef) (c : aux_sym_8668 D) (h : complexEventuallyNhdsDef_25 D f c.y) {S : (Fin K.N → ℂ) → ℂ}
    (a : AnalyticAt ℂ S (K.cd c.y')) (z : (∀ l l', l.Perm l' → aux_sym_56 K c.y f k c.h c.σ l = aux_sym_56 K c.y f k c.h c.σ l') →
      ∀ w, aux_sym_7230 aux_decl_138 w S (K.cd c.y') = aux_sym_56 K c.y f k c.h c.σ w) : K.J c k f fun x => (c.s ^ k)⁻¹ * S (K.cd x) := by
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_110 (k := k) K ch aux_sym_4658 aux_sym_7353 c h
  have h' := of_complex_analytic_lem_3 K c.ok.2.1 (S := fun v => (c.s ^ k)⁻¹ * S v) (analyticAt_const.mul a)
  refine aux_sym_5555 _ h' fun w => ?_
  rw [← slice K aux_sym_4658 ((((((aux_sym_4658 D K).2.2.2.2 _ c.ok.2.1).2 _).2 k _).1 c.ok.2.2.2.1).1 h'), ← z aux_sym_5336]
  refine (aux_lem_29521 (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ c.ok.2.1).1) fun v m => ?_) w).eq_of_nhds
  change c.s ^ k * (_ * S (K.cd (K.pt v))) = S v
  rw [(K.bij.1 v m).2, mul_inv_cancel_left₀ (pow_ne_zero _ c.ok.2.2.2.1)]

theorem aux_lem_1013 (ch : N.aux_sym_8136) (aux_sym_4182 : auxDef_8225) (aux_sym_4658 : complexDef_624) (aux_sym_7353 : mvpolyTraceRingHomDef) : auxDef_11151 := by
  intro D K k f y hy pf
  classical
  have h : complexEventuallyNhdsDef_25 D f y := (((((aux_sym_4658 D K).2.2.2.2 y hy).2 1).2 k f).1 one_ne_zero).2
    (let ⟨_, _, i, e, a⟩ := pf; (a i).1.congr e.symm)
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_4182 _ _ K.V (aux_sym_4658 D K).1 _ _ pf (Finset.univ.image aux_decl_274)
  have m : ∀ u : List (Fin D.n), ∀ x ∈ u.map aux_decl_274, x ∈ Finset.univ.image aux_decl_274 := fun u =>
    List.forall_mem_map.2 fun l _ => Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have aux_sym_2926 : ∀ R : ℝ, ∃ C, 0 ≤ C ∧ ∀ g σ, ∑ i, ∑ l, ‖(g⁻¹ * K.B) l i‖ + ∑ z ∈ b, ‖σ z‖ ≤ R → aux_sym_5701 C (aux_sym_56 K y f k g σ) := fun R => by
    obtain ⟨C, hC⟩ := aux_sym_6691 R
    refine ⟨(|R| + 1) * |C|, by positivity, fun g σ r w => ?_⟩
    have r1 := fun i => Finset.single_le_sum (f := fun i => ∑ l, ‖(g⁻¹ * K.B) l i‖) (fun _ _ => by positivity) (Finset.mem_univ i)
    have r2 : 0 ≤ ∑ z ∈ b, ‖σ z‖ := by positivity
    refine (aux_le_lem_3308 (M := |R| + 1) (R := |C| ^ (w.length + 1) * w.length.factorial) (fun i => by linarith [r1 i, le_abs_self R])
      (by positivity) (by positivity) w fun u e => (hC σ (fun z n => ((Finset.single_le_sum (f := fun z => ‖σ z‖)
        (fun _ _ => norm_nonneg _) n).trans (le_add_of_nonneg_left (by positivity))).trans r) _ (m u)).trans ?_).trans ?_
    · rw [List.length_map, e, ← abs_pow]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
    · rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (Nat.le_succ _)) (by positivity)
  have fx : ∀ c : aux_sym_8668 D, c.y = y → c.y' = y → c.h = 1 → c.s = 1 → (∀ z ∈ b, c.σ z = z) → K.J c k f f := fun c e1 e2 aux_sym_7858 aux_sym_755 z => by
    refine (aux_sym_110 K ch aux_sym_4658 aux_sym_7353 c (e1 ▸ h)).2 f (e2 ▸ h) fun w => ?_
    rw [e1, e2, aux_sym_7858, aux_sym_755]
    refine (aux_eq_lem_5002 (aux_eq_lem_12254 K (h := 1) (by simp)) w (of_complex_lem_721 K aux_sym_4658 hy one_ne_zero h).lin).trans (congrArg _ (funext fun u => ?_))
    simp only [one_mulVec]
    exact (RingHom.eqOn_set_closure (f := (c.σ : ℂ →+* ℂ)) (g := .id ℂ) z (aux_sym_8407 _ (m u))).symm
  refine ⟨?_, ⟨b, fx⟩, fun c e t => ?_⟩
  · rintro c rfl
    obtain ⟨C, C0, hC⟩ := aux_sym_2926 _
    obtain ⟨r, aux_sym_6612, S, s1, -⟩ := complex_tendsto_eq_lem C0 (K.cd c.y')
    obtain ⟨a, j⟩ := s1 _ (hC c.h c.σ le_rfl)
    exact ⟨_, aux_sym_6196 K ch aux_sym_4658 aux_sym_7353 c h (a _ (mem_ball_self aux_sym_6612)) j⟩
  obtain ⟨C, C0, hC⟩ := aux_sym_2926 (∑ i, ∑ l, ‖((1 : aux_sym_5046 D.n ℂ)⁻¹ * K.B) l i‖ + ∑ z ∈ b, ‖z‖ + 1)
  obtain ⟨r, aux_sym_6612, S, s1, s2⟩ := complex_tendsto_eq_lem C0 (K.cd y)
  have t1 : ∀ z, Tendsto (fun σ : ℂ ≃+* ℂ => σ z) aux_sym_10648 (𝓝 z) := fun z => tendsto_iff_comap.2 (inf_le_right.trans (iInf_le _ z))
  have t2 : ∀ l i, Tendsto (fun σ => ((c σ).h⁻¹ * K.B) l i) aux_sym_10648 (𝓝 (((1 : aux_sym_5046 D.n ℂ)⁻¹ * K.B) l i)) := fun l i =>
    (((continuous_id.matrix_mul continuous_const).matrix_elem l i).tendsto _).comp (((continuousAt_matrix_inv _
      (by rw [det_one]; exact NormedRing.inverse_continuousAt 1)).tendsto).comp t)
  have B := (((tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun l _ => (t2 l i).norm).add
    (tendsto_finset_sum b fun z _ => (t1 z).norm)).eventually_le_const (lt_add_one _)).mono fun σ => hC _ σ
  have B₀ := hC 1 (.refl ℂ) (lt_add_one _).le
  let c₁ : aux_sym_8668 D := ⟨.refl ℂ, y, y, 1, 1, hy, hy, N.MatrixDetNs5.aux_lem_2885, one_ne_zero, by
    rw [mul_one, one_mul]; exact aux_sym_10665.P.aux_eq_lem_9013 hy⟩
  have u := (((aux_sym_7353 D K c₁).2.2.2.1 k f f (fx c₁ rfl rfl rfl rfl fun _ _ => rfl)).2.2.2.1 _).1
    (aux_sym_6196 K ch aux_sym_4658 aux_sym_7353 c₁ h ((s1 _ B₀).1 _ (mem_ball_self aux_sym_6612)) (s1 _ B₀).2)
  refine ⟨_, (u.and eventually_mem_nhdsWithin).and ((K.aux_sym_5420.2 y hy).tendsto.eventually (ball_mem_nhds _ aux_sym_6612)),
    fun σ => S (aux_sym_56 K y f k (c σ).h σ) ∘ K.cd, (e.and B).mono fun σ ⟨⟨e1, e2, aux_sym_7858, aux_sym_755⟩, a⟩ =>
      ⟨?_, fun x n => of_complex_analytic_lem_3 K n.1.2 ((s1 _ a).1 _ n.2)⟩, (((s2 _ _ _ _ B B₀ fun w => tendsto_nhds_of_complex_lem t2 w fun u => t1 _).comp
        K.cd).mono fun x n => n.2).congr_right fun x n => (n.1.1.trans (by simp [c₁])).symm⟩
  have := aux_sym_6196 (k := k) K ch aux_sym_4658 aux_sym_7353 (c σ) (e2 ▸ h) (S := S (aux_sym_56 K y f k (c σ).h σ)) (aux_sym_7858 ▸ (s1 _ a).1 _ (mem_ball_self aux_sym_6612))
    (by rw [e1, e2, aux_sym_7858]; exact (s1 _ a).2)
  simpa only [aux_sym_755, one_pow, inv_one, one_mul, Function.comp_def] using this

end aux_sym_6671.aux_sym_2962.aux_sym_8064
