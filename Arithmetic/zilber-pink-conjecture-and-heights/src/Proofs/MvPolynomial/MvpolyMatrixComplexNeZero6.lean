import Proofs.MvPolynomial.MvpolyMatrixRingHom40
import Proofs.NumberField.NumberFieldMvpolyMatrix124
import Proofs.Matrix.MatrixComplexAnalytic15

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs5188
open aux_sym_6671 Matrix Complex Filter Topology Metric aux_sym_6671.aux_sym_2962.Ab
open MvPolynomial (eval)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_138)

theorem inj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {G : ℂ × E → F}
    {Λ : F → ℂ × E} {v : E} {k : ℕ} (aux_sym_5270 : 0 < k) (g : DifferentiableAt ℂ G (1, v)) (l : DifferentiableAt ℂ Λ (G (1, v)))
    (e : ∀ᶠ p in 𝓝 (1, v), Λ (G p) = (p.1 ^ k, p.2)) : Function.Injective (fderiv ℂ G (1, v)) :=
  (injective_iff_map_eq_zero _).2 fun w z => by
    have := DFunLike.congr_fun ((l.hasFDerivAt.comp _ g.hasFDerivAt).unique
      (((hasFDerivAt_fst.pow k).prodMk hasFDerivAt_snd).congr_of_eventuallyEq e)) w
    rw [ContinuousLinearMap.comp_apply, z, map_zero] at this
    exact Prod.ext (by simpa [aux_sym_5270.ne'] using congrArg Prod.fst this) (congrArg Prod.snd this).symm
theorem aux_sym_196 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : E → ℂ} {v : E} {k : ℕ} (aux_sym_5270 : 0 < k) (a : AnalyticAt ℂ S v)
    (n : S v ≠ 0) : ∃ J : ℂ → ℂ, AnalyticAt ℂ (fun x => J (S x)) v ∧ ∀ s ≠ 0, J s ^ k = s := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (S v) aux_sym_5270
  refine ⟨fun s => b * exp (log (s / S v) / k), analyticAt_const.fun_mul (a.div_const.clog (by
    rw [div_self n]; exact one_mem_slitPlane)).div_const.cexp, fun s s0 => ?_⟩
  rw [mul_pow, hb, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 aux_sym_5270.ne'), exp_log (div_ne_zero s0 n), mul_div_cancel₀ _ n]
theorem aux_sym_10829 {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ] {g : E → κ → ℂ} {v : E} (a : AnalyticAt ℂ g v) :
    ∀ᶠ x in 𝓝 v, ∀ P : MvPolynomial κ ℂ, (∀ᶠ x in 𝓝 v, eval (g x) P = 0) → eval (g x) P = 0 := by
  obtain ⟨r, aux_sym_6612, h⟩ := eventually_nhds_iff_ball.1 a.eventually_analyticAt
  exact mem_of_superset (ball_mem_nhds v aux_sym_6612) fun x m P e => AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (f := fun x => eval (g x) P) (fun y b => (AnalyticOnNhd.eval_mvPolynomial P _ trivial).comp (h y b))
    (convex_ball v r).isPreconnected (mem_ball_self aux_sym_6612) e m
variable {D : AuxStruct54} {M : ℕ} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {x : aux_sym_3583 D.n ℝ}
theorem aux_sym_5420 (aux_sym_1403 : aux_sym_298.auxDef_229) (c : aux_sym_298.AuxStruct68 D) (b : D.Base M θ 𝒯) (m : x ∈ D.X) : AnalyticAt ℂ (fun v => θ (c.pt v)) (c.cd x) :=
  analyticAt_pi_iff.2 fun i => ((aux_sym_1403 D c).choose_spec.2.2.2 _).1 (b.aux_sym_5811 i).1 _ (c.bij.2 x m).1
theorem aux_decl_130 (aux_sym_1403 : aux_sym_298.auxDef_229) (aux_sym_4565 : Z.AuxNs3713) (c : aux_sym_298.AuxStruct68 D) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (b : D.Base M θ 𝒯) (m : x ∈ D.X) :
    ∃ (S : (κ → ℂ) → ℂ) (Ψ : (κ → ℂ) → Fin c.N → ℂ), (∀ᶠ v in 𝓝 (c.cd x), ∀ s ≠ 0, S (s • θ (c.pt v)) = s ∧ Ψ (s • θ (c.pt v)) = v) ∧
      ∀ p₀, aux_sym_5591 (θ x) p₀ → AnalyticAt ℂ S p₀ ∧ AnalyticAt ℂ Ψ p₀ ∧ S p₀ ≠ 0 ∧ Ψ p₀ = c.cd x ∧ ∀ᶠ p in 𝓝 p₀,
        (∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ x ∈ D.X, eval (θ x) P = 0) → eval p P = 0) → p = S p • θ (c.pt (Ψ p)) := by
  obtain ⟨x1, aux_sym_9368, -⟩ := c.bij.2 x m
  obtain ⟨i, n⟩ := Function.ne_iff.1 (b.model.ne x m)
  obtain ⟨T, t, n'⟩ := b.model.aux_sym_4076 x m
  have n0 : θ (c.pt (c.cd x)) i ≠ 0 := aux_sym_9368.symm ▸ n
  obtain ⟨ψ, a1, a2, a3⟩ := aux_sym_4565 D M κ θ 𝒯 M0 aux_sym_7414 b c i _ x1 n0
  have r : ∀ (s : ℂ) y, s ≠ 0 → (fun j => (s • θ y) j / (s • θ y) i) = aux_sym_138 θ i y := fun s y s0 =>
    funext fun j => mul_div_mul_left _ _ s0
  have a := analyticAt_pi_iff.1 (aux_sym_5420 aux_sym_1403 c b m) i
  have e : ∀ᶠ v in 𝓝 (c.cd x), ∀ s : ℂ, s ≠ 0 → (s • θ (c.pt v)) i / θ (c.pt (ψ fun j => (s • θ (c.pt v)) j / (s • θ (c.pt v)) i)) i = s ∧
      (ψ fun j => (s • θ (c.pt v)) j / (s • θ (c.pt v)) i) = v := (a2.and (a.continuousAt.eventually_ne n0)).mono fun v h s s0 => by
    rw [r s _ s0, h.1]; exact ⟨mul_div_cancel_right₀ _ h.2, rfl⟩
  refine ⟨fun p => p i / θ (c.pt (ψ fun j => p j / p i)) i, fun p => ψ fun j => p j / p i, e, ?_⟩
  rintro _ ⟨s, s0, rfl⟩
  have e0 := e.self_of_nhds s s0
  rw [aux_sym_9368] at e0 a1 a3
  have q := analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := s • θ x))
  have n1 : (s • θ x) i ≠ 0 := mul_ne_zero s0 n
  have ρ : AnalyticAt ℂ (fun (p : κ → ℂ) j => p j / p i) (s • θ x) := analyticAt_pi_iff.2 fun j => (q j).fun_div (q i) n1
  have Ψ := a1.comp_of_eq ρ (r s x s0)
  refine ⟨(q i).fun_div (a.comp_of_eq Ψ e0.2) (by exact (congrArg (fun v => θ (c.pt v) i) e0.2).trans_ne n0), Ψ, e0.1.trans_ne s0, e0.2, ?_⟩
  filter_upwards [(ρ.continuousAt.tendsto.mono_right (congrArg 𝓝 (r s x s0)).le).eventually a3, (q i).continuousAt.eventually_ne n1,
    (eventually_all_finset T).2 fun j u => (q j).continuousAt.eventually_ne (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 n' j u))]
    with p h1 h2 h3 z
  obtain ⟨y, aux_sym_2778, u, u0, hp⟩ := b.model.image p (fun o => h2 (congrFun o i)) ⟨T, t, Finset.prod_ne_zero_iff.2 h3⟩ z
  have := h1 ⟨y, aux_sym_2778, right_ne_zero_of_mul ((congrFun hp i).symm.trans_ne h2), hp ▸ (r u y u0).symm⟩
  exact funext fun j => (mul_div_cancel₀ _ h2).symm.trans ((congrArg (p i * ·) (congrFun this j).symm).trans
    ((mul_div_assoc _ _ _).symm.trans (mul_div_right_comm _ _ _)))

theorem aux_decl_367 (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_1403 : aux_sym_298.auxDef_229) (aux_sym_4565 : Z.AuxNs3713) : aux_sym_672 := fun D M k r θ M0 aux_sym_7414 ⟨⟨𝒯, b, _⟩, _⟩ y m O o => by
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨S, Ψ, -, h⟩ := aux_decl_130 aux_sym_1403 aux_sym_4565 c M0 aux_sym_7414 b m
  obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := h _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  filter_upwards [aux_sym_6135, a1.continuousAt.eventually_ne a3,
    ((tendsto_nhds_lem_177 c m).comp (a2.continuousAt.tendsto.mono_right (congrArg 𝓝 aux_sym_6438).le)).eventually o] with p h1 h2 h3 z
  exact ⟨_, h3, _, h2, h1 z⟩

theorem aux_sym_18 (aux_sym_1403 : aux_sym_298.auxDef_229) (aux_sym_4565 : Z.AuxNs3713) : auxDef_8735 := fun D K M k r θ M0 aux_sym_7414 ⟨⟨𝒯, b, _⟩, aux_sym_5270, _⟩ x m => by
  obtain ⟨S, Ψ, e, h⟩ := aux_decl_130 aux_sym_1403 aux_sym_4565 K.toAuxStruct68 M0 aux_sym_7414 b m
  refine ⟨?_, ⟨_, ((K.aux_sym_5420.2 x m).tendsto.eventually e).and self_mem_nhdsWithin, fun y u y' u' ⟨s, s0, p⟩ => ?_⟩,
    fun x' m' θ' a p z => ?_⟩
  · obtain ⟨a1, a2, -⟩ := h ((1 : ℂ) ^ k • θ (K.pt (K.cd x))) ⟨_, pow_ne_zero k one_ne_zero, by rw [(K.bij.2 x m).2.1]⟩
    exact inj (G := fun p => p.1 ^ k • θ (K.pt p.2)) (Λ := fun u => (S u, Ψ u)) aux_sym_5270 ((analyticAt_fst.pow k).smul
      ((aux_sym_5420 aux_sym_1403 K.toAuxStruct68 b m).comp_of_eq analyticAt_snd rfl)).differentiableAt (a1.prod a2).differentiableAt
      (((continuousAt_snd.eventually e).and (continuousAt_fst.eventually_ne one_ne_zero)).mono fun p u =>
        Prod.ext_iff.2 (u.1 _ (pow_ne_zero k u.2)))
  · have a1 := (u.1 s s0).2
    have a2 := (u'.1 1 one_ne_zero).2
    rw [(K.bij.2 y u.2).2.1] at a1
    rw [(K.bij.2 y' u'.2).2.1, one_smul, p, a1] at a2
    rw [← (K.bij.2 y u.2).2.1, a2, (K.bij.2 y' u'.2).2.1]
  obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := h _ p
  have g : AnalyticAt ℂ (fun v => θ' (K.pt v)) (K.cd x') := analyticAt_pi_iff.2 fun i => (aux_sym_9192 K.toAuxStruct68 m').1 (a i)
  have aux_sym_6713 : θ' (K.pt (K.cd x')) = θ' x' := congrArg θ' (K.bij.2 x' m').2.1
  have t := g.continuousAt.tendsto.mono_right (congrArg 𝓝 aux_sym_6713).le
  have o := t.eventually (a2.continuousAt.eventually (K.op.1.mem_nhds (aux_sym_6438 ▸ (K.bij.2 x m).1)))
  obtain ⟨J, aux_sym_7167, aux_sym_4350⟩ := aux_sym_196 aux_sym_5270 a1 a3
  refine ⟨fun y => K.pt (Ψ (θ' y)), fun y => J (S (θ' y)), (congrArg K.pt aux_sym_6438).trans (K.bij.2 x m).2.1,
    (aux_sym_9192 K.toAuxStruct68 m').2 (aux_sym_7167.comp_of_eq g aux_sym_6713), fun i => (aux_sym_9192 K.toAuxStruct68 m').2
      ((analyticAt_pi_iff.1 (a2.comp_of_eq g aux_sym_6713) i).congr (o.mono fun v u => (congrFun (K.bij.1 _ u).2 i).symm)),
    (aux_lem_29810 K.toAuxStruct68 m').2 ?_⟩
  filter_upwards [o, aux_sym_10829 g, t.eventually aux_sym_6135, t.eventually (a1.continuousAt.eventually_ne a3)] with v h1 h2 h3 h4
  exact ⟨(K.bij.1 _ h1).1, (aux_sym_4350 _ h4).symm ▸ h3 fun j P q w => h2 P ((aux_lem_29810 K.toAuxStruct68 m').1 (z j P q w))⟩

end aux_sym_4729.aux_sym_6445.AuxNs5188
