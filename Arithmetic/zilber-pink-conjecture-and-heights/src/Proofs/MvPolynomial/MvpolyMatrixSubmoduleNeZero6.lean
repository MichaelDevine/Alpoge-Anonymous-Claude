import Proofs.Matrix.MatrixDetSubmoduleEq33

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxStruct4
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2962 aux_sym_6671.aux_sym_2962.AuxNs2466 Matrix Complex Filter Topology
open aux_sym_9078 (aux_sym_5591)
open aux_sym_10665 (aux_sym_364 aux_sym_4497)
open aux_sym_10665.P (aux_sym_4150)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)

section
variable {D : AuxStruct54} {K : AuxStruct76 D} (H : aux_sym_10496) {k w r M : ℕ} {θ θ' θ₂ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : aux_sym_3583 D.n ℝ → aux_sym_3583 D.n ℝ} {J J₂ f f' : aux_sym_6710 D}
  {x y : aux_sym_3583 D.n ℝ} {z z' : ℂ × aux_sym_3583 D.n ℂ} {ξ : aux_sym_3583 D.n ℂ} {d d₂ : aux_sym_8668 D} {g e : aux_sym_5046 D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : aux_sym_5527 D.n}
theorem aux_sym_10785 (li : aux_sym_556) (Λ : aux_sym_5046 r ℂ) {O : ValuationSubring ℂ} {π : ℂ} (p0 : π ≠ 0) (p1 : O.valuation π < 1)
    (s : ⊤ ≤ Submodule.span ℂ {v | ∃ l, O.valuation l = O.valuation π ∧ Λ *ᵥ v = l • v}) :
    (∀ (f : _ → ℂ) a, AnalyticAt ℂ f 0 → f 0 ≠ 0 → (∀ᶠ v in 𝓝 0, f (Λ *ᵥ v) = a * f v) → ∀ᶠ v in 𝓝 0, f v = f 0) ∧
      ∀ Φ, AnalyticAt ℂ Φ 0 → (∀ᶠ v in 𝓝 0, Φ (Λ *ᵥ v) = Λ *ᵥ Φ v) → ∃ L : aux_sym_3583 r ℂ →L[ℂ] aux_sym_3583 r ℂ, Φ =ᶠ[𝓝 0] L := by
  obtain ⟨t, t1, t2, aux_sym_9222⟩ := exists_linearIndependent ℂ {v | ∃ l, O.valuation l = O.valuation π ∧ Λ *ᵥ v = l • v}
  let b₀ := Module.Basis.mk aux_sym_9222 (by rwa [Subtype.range_coe, t2])
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin r) ℂ (aux_sym_3583 r ℂ), ∀ i, b i ∈ t := ⟨b₀.reindex (b₀.indexEquiv (Pi.basisFun ℂ _)), by simp [b₀]⟩
  choose l l1 aux_sym_1247 using fun i => t1 (hb i)
  let T := b.equivFunL
  have e : ∀ v, T.symm (l * v) = Λ *ᵥ T.symm v := fun v => by
    refine (b.equivFun_symm_apply _).trans (.trans ?_ (congrArg _ (b.equivFun_symm_apply v).symm))
    simp [mulVec_sum, mulVec_smul, aux_sym_1247, smul_smul, mul_comm]
  have z : Tendsto T (𝓝 0) (𝓝 0) := T.continuous.tendsto' _ _ (map_zero _)
  have k := fun (f : _ → ℂ) a (u : AnalyticAt ℂ f 0) (v : ∀ᶠ v in 𝓝 0, f (Λ *ᵥ v) = a * f v) => li r l (f ∘ T.symm) O π a p0 p1 l1
    (u.comp_of_eq (T.symm.analyticAt 0) (map_zero _)) (((T.symm.continuous.tendsto' _ _ (map_zero _)).eventually v).mono fun v m =>
      (congrArg f (e v)).trans m)
  refine ⟨fun f a u n v => (z.eventually ((k f a u v).1 ?_)).mono fun v m => by simpa using m, fun Φ u v => ⟨T.symm.toContinuousLinearMap ∘L
    .pi (fun i => fderiv ℂ ((fun v => T (Φ v) i) ∘ T.symm) 0) ∘L T.toContinuousLinearMap, (z.eventually (eventually_all.2 fun i =>
      (k (fun v => T (Φ v) i) (l i) (analyticAt_pi_iff.1 ((T.analyticAt _).comp u) i) (v.mono fun v m => ?_)).2 (l1 i))).mono fun v m =>
        T.eq_symm_apply.2 (funext fun i => by simpa using m i)⟩⟩
  · simpa [n] using v.self_of_nhds.symm
  · rw [m, ← T.symm_apply_apply (Φ v), ← e, T.apply_symm_apply, T.apply_symm_apply]; rfl
theorem aux_decl_329 (a : aux_sym_4497 D g) : g.map ofReal * g⁻¹.map ofReal = 1 := by rw [← aux_decl_411, mul_nonsing_inv g a.1.1]; simp
theorem of_complex_lem_591 {κ : Type} {j a : ℕ} {u : _ → κ → ℂ} (a0 : 0 < a) (p : aux_sym_3715 D (fun z => σ z = z) j θ (aux_sym_7313 D a u)) (hx : x ∈ D.X) (hy : y ∈ D.X)
    (n : u x ≠ 0) : aux_sym_5591 (σ ∘ θ y) (θ x) → aux_sym_5591 (σ ∘ u y) (u x) := fun ⟨s, _, e⟩ => by
  obtain ⟨t, P, t0, p⟩ := p
  refine of_complex_prod_lem (t := t * s ^ j / σ t) a0 n fun I => ((p I).2.2 x hx).trans ?_
  have := (map_prod σ _ _).symm.trans ((congrArg σ ((p I).2.2 y hy)).trans ((map_mul _ _ _).trans
    (congrArg _ (MvPolynomial.map_eval (σ : ℂ →+* ℂ) _ _))))
  rw [show MvPolynomial.map _ (P I) = P I from MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ m).trans ((p I).2.1 m)] at this
  erw [this, e, ← hom (p I).1, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero σ).2 t0)]
  rfl
theorem of_complex_lem_368 {κ : Type} {a : ℕ} {u u' : _ → κ → ℂ} (j : K.aux_sym_733 d k u u') : K.aux_sym_733 d (k * a) (aux_sym_7313 D a u) (aux_sym_7313 D a u') := fun I => by
  simpa [aux_sym_7313] using mvpoly_ring_hom_lem_18 K d j (MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun l _ => MvPolynomial.isHomogeneous_X ℂ (I l))
include H
theorem aux_sym_6453 {κ : Type} {j : ℕ} {u : _ → κ → ℂ} (h : K.aux_sym_733 d k θ θ') (e : ∀ᶠ y in 𝓝[D.X] d.y', ψ y ∈ D.X ∧ θ' y = J y • θ (ψ y))
    (p : aux_sym_3715 D (fun z => d.σ z = z) j θ u) : ∃ t : ℂ, t ≠ 0 ∧ K.aux_sym_733 d (k * j) u fun y i => t * J y ^ j * u (ψ y) i := by
  obtain ⟨t, P, t0, p⟩ := p
  refine ⟨d.σ t / t, div_ne_zero ((map_ne_zero _).2 t0) t0, fun i => ((aux_sym_10603 H (MvpolyMatrixNs20.aux_lem_11087 H.aux_sym_7353 (MvpolyMatrixNs20.of_complex_lem_678 H.aux_sym_7353 (mvpoly_ring_hom_lem_18 K d h (p i).1) t)
    (fun x m => ((p i).2.2 x m).symm) fun _ _ => rfl)).2.2 _).2 (e.mono fun y m => ?_)⟩
  rw [show MvPolynomial.map _ (P i) = P i from MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ m).trans ((p i).2.1 m)]
  simp only [Pi.smul_apply, smul_eq_mul, m.2, (p i).2.2 _ m.1]
  erw [← hom (p i).1]
  field_simp
theorem aux_sym_1626 (a : d₂.σ = d.σ) (b : d₂.y = d.y) (c : d₂.y' = d.y') (e : d₂.h = d.h) (j : K.J d₂ k f f') : K.J d k f ((d₂.s / d.s) ^ k • f') := by
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198, h_step_16111⟩ := (H.aux_sym_7353 D K d).2.2.2.2.2.1 _ (div_ne_zero d₂.ok.2.2.2.1 d.ok.2.2.2.1)
  rw [mul_div_cancel₀ _ d.ok.2.2.2.1] at h_step_45198
  obtain rfl : d₂ = u := by cases d₂; cases u; simp_all
  exact (h_step_16111 _ _ _).1 j
theorem complex_ne_zero_lem_4 {a : ℕ} {t : ℂ} (a0 : 0 < a) (t0 : t ≠ 0) (j : K.aux_sym_733 d k θ θ') (u : K.aux_sym_733 d (k * a) (aux_sym_7313 D a θ) fun y I => t * aux_sym_7313 D a θ y I)
    (h : ∀ i, complexEventuallyNhdsDef_25 D (θ · i) d.y') (n : θ d.y' ≠ 0) : ∃ s : ℂ, s ≠ 0 ∧ K.aux_sym_733 d k θ fun y => s • θ y := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have c := fun f o => ((H.it D f).2.1 _ d.ok.2.1 o).1.tendsto
  have v := ((eventually_all.2 fun I => ((aux_sym_10603 H (of_complex_lem_368 j I)).2.2 _).1 (u I)).and ((c _ (h i)).eventually_ne n)).mono fun y m =>
    And.intro m (show (θ' y i / θ y i) ^ a = t by simpa [aux_sym_7313, div_pow, div_eq_iff (pow_ne_zero a m.2)] using m.1 fun _ => i)
  have z : ∀ {y}, (θ' y i / θ y i) ^ a = t → θ' y i / θ y i ≠ 0 := fun e o => t0 (by rw [← e, o, zero_pow a0.ne'])
  refine ⟨_, z (v.self_of_nhdsWithin d.ok.2.1).2, fun l => ((aux_sym_10603 H (j l)).2.2 _).2 ((v.and (aux_sym_196 a0 ((c _ (aux_sym_10603 H (j i)).2.1).div (c _ (h i)) n)
    (v.mono fun _ m => m.2))).mono fun y m => ?_)⟩
  obtain ⟨s, -, e⟩ := of_complex_prod_lem a0 (fun o => z m.1.2 (by rw [o]; simp)) m.1.1.1
  simp only [← m.2, Pi.div_apply, e, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ m.1.1.2]
theorem aux_lem_33222 (d : aux_sym_8668 D) (K : AuxStruct76 D) (a : aux_sym_4497 D g) (hy : y ∈ D.X) (h : complexEventuallyNhdsDef_25 D f (g *ᵥ y)) : complexEventuallyNhdsDef_25 D (aux_sym_120 D g k f) y :=
  let ⟨_, _, e, _, _, j⟩ := complex_eq_lem_410 (K := K) H d a hy; e ▸ (aux_sym_10603 H (j k f h)).1
theorem aux_sym_9593.aux_sym_192 (l : aux_sym_9593 K k θ θ' ψ J x) (d : aux_sym_8668 D) (a : aux_sym_4497 D g) : ∃ J', aux_sym_9593 K k (fun y i => aux_sym_120 D g k (θ · i) y) θ' (g⁻¹ *ᵥ ψ ·) J' x ∧
    ∀ᶠ y in 𝓝[D.X] x, ∀ w f, aux_decl_220 w ψ J f y = aux_decl_220 w (g⁻¹ *ᵥ ψ ·) J' (aux_sym_120 D g w f) y := by
  have b := ((H.cn D).2.1 g a).1
  have m := b.2 _ l.aux_sym_208
  have e : ∀ᶠ y in 𝓝[D.X] x, ∀ w f, aux_decl_220 w ψ J f y = aux_decl_220 w (g⁻¹ *ᵥ ψ ·) (aux_decl_220 1 ψ J (aux_sym_120 D g⁻¹ 1 1)) (aux_sym_120 D g w f) y := l.e.mono fun y u w f => by
    rw [aux_decl_220, ← aux_sym_2962.K.aux_lem_31686 H.cn (k := w) (f := f) u.1, ← mul_nonsing_inv g a.1.1, ← aux_sym_2962.K.aux_eq_lem_12420 H.cn g b u.1]
    simp only [aux_decl_220, aux_sym_120, Pi.one_apply]
    ring
  refine ⟨_, ⟨l.m, l.aux_sym_5811 (aux_lem_33222 H d K b l.aux_sym_208 ⟨1, analyticAt_const, .of_forall fun _ => rfl⟩), fun i => ?_, (l.e.and e).mono fun y u =>
    ⟨b.2 _ u.1.1, funext fun i => (congrFun u.1.2 i).trans (u.2 k (θ · i))⟩, mul_ne_zero (pow_ne_zero _ l.n)
      (one_div_ne_zero (pow_ne_zero _ (aux_sym_2962.K.aux_sym_7843 H.cn b l.aux_sym_208).1))⟩, e⟩
  convert l.aux_sym_5811 (w := 0) (aux_lem_33222 (k := 0) (f := (K.cd · i)) H d K b l.aux_sym_208 ((complex_analytic_iff_lem K m).2 ((analyticAt_pi_iff.1 analyticAt_id i).congr
    (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ m).1) fun v o => (congrFun (K.bij.1 v o).2 i).symm)))) using 2
  simp [aux_decl_220, aux_sym_120]
theorem aux_decl_272 (K : AuxStruct76 D) {α} (hx : x ∈ D.X) (n : aux_sym_7106 D x α) : ∃ g β, aux_sym_4497 D g ∧ aux_sym_4497 D β ∧ g *ᵥ D.y₀ = x ∧ β *ᵥ D.y₀ = D.y₀ ∧ aux_sym_4062 α * g = g * β ∧
    (∀ u a, complexEventuallyNhdsDef_25 D u D.y₀ → u D.y₀ ≠ 0 → (∀ᶠ y in 𝓝[D.X] D.y₀, u (β *ᵥ y) = a * u y) → ∀ᶠ y in 𝓝[D.X] D.y₀, u y = u D.y₀) ∧
    ∀ φ : _ → aux_sym_3583 D.n ℝ, (∀ i, complexEventuallyNhdsDef_25 D (fun y => K.cd (φ y) i) D.y₀) → (∀ᶠ y in 𝓝[D.X] D.y₀, φ y ∈ D.X ∧ φ (β *ᵥ y) = β *ᵥ φ y) →
      ∃ L : aux_sym_3583 K.N ℂ →L[ℂ] aux_sym_3583 K.N ℂ, ∀ᶠ y in 𝓝[D.X] D.y₀, K.cd (φ y) = L (K.cd y) := by
  obtain ⟨v, -, e, -⟩ := ((H.gp D).2.2.2.2 _ aux_sym_4150).2.2.1 x hx
  obtain ⟨g, a, rfl⟩ : ∃ g, aux_sym_4497 D g ∧ x = g *ᵥ D.y₀ := ⟨_, L.exp_mem_lem_10 D v, e⟩
  obtain ⟨q, -, f, O, π, p0, p1, s⟩ := n
  have m : ∀ {g h}, aux_sym_4497 D g → aux_sym_4497 D h → aux_sym_4497 D (g * h) := fun u v =>
    ⟨⟨by rw [det_mul]; exact u.1.1.mul v.1.1, L.aux_sym_10576.mul u.1.2 v.1.2⟩, fun y o => by rw [← mulVec_mulVec]; exact u.2 _ (v.2 y o)⟩
  have b := m ((H.cn D).2.1 g a).1 (m (aux_sym_2962.K.aux_lem_963 q.1) a)
  have aux_sym_8407 : (g⁻¹ * (aux_sym_4062 α * g)) *ᵥ D.y₀ = D.y₀ := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, show aux_sym_4062 α *ᵥ _ = _ from f, mulVec_mulVec, nonsing_inv_mul g a.1.1, one_mulVec]
  have aux_sym_6691 : g⁻¹ * (aux_sym_4062 α * g) * g⁻¹ = g⁻¹ * aux_sym_4062 α := by rw [← mul_assoc, mul_nonsing_inv_cancel_right _ _ a.1.1]
  refine ⟨g, _, a, b, rfl, aux_sym_8407, (mul_nonsing_inv_cancel_left _ _ a.1.1).symm, ?_⟩
  generalize g⁻¹ * (aux_sym_4062 α * g) = β at *
  have aux_sym_5404 := (L.eq_of_matrix_lem_759 β _).symm.trans (congrArg aux_sym_135 aux_sym_8407)
  have c : ∀ y ∈ D.X, K.cd (β *ᵥ y) = (K.A * β.map ofReal * K.B) *ᵥ K.cd y := fun y o => by
    rw [← eq_of_complex_lem_655 K (K.cd _), (K.bij.2 _ (b.2 y o)).2.2, AuxNs64.aux_sym_7638.aux_eq_lem_15060 (aux_lem_29022 b.1).2 (aux_decl_329 b) aux_sym_5404 (L.eq_of_matrix_lem_759 β y).symm, ← mulVec_mulVec,
      ← mulVec_mulVec, (K.bij.2 y o).2.2]; rfl
  have z : K.cd D.y₀ = 0 := K.op.2.2.2.1 (((K.bij.2 _ aux_sym_4150).2.2.trans aux_sym_6847).trans (mulVec_zero _).symm)
  have z' : K.pt 0 = D.y₀ := z ▸ (K.bij.2 _ aux_sym_4150).2.1
  have o : ∀ᶠ v in 𝓝 0, K.cd (K.pt v) = v ∧ K.pt ((K.A * β.map ofReal * K.B) *ᵥ v) = β *ᵥ K.pt v :=
    mem_of_superset (K.op.1.mem_nhds (z ▸ (K.bij.2 _ aux_sym_4150).1)) fun v o => let ⟨p, q⟩ := K.bij.1 v o
      ⟨q, (congrArg K.pt ((c _ p).trans (congrArg _ q)).symm).trans (K.bij.2 _ (b.2 _ p)).2.1⟩
  obtain ⟨l1, aux_sym_1247⟩ := aux_sym_10785 H.li (K.A * β.map ofReal * K.B) p0 p1 fun w _ => by
    have := (s.trans (iSup₂_le fun l u v o => (Submodule.mem_comap (f := (K.A * g⁻¹.map ofReal).mulVecLin)).2 (Submodule.subset_span
      (s := {v | ∃ l, O.valuation l = O.valuation π ∧ (K.A * β.map ofReal * K.B) *ᵥ v = l • v}) ⟨l, u, by
        rw [mulVecLin_apply, ← mulVec_smul, ← show aux_decl_38 D α *ᵥ v = _ from Module.End.mem_eigenspace_iff.1 o, mulVec_mulVec, mulVec_mulVec,
          Matrix.mul_assoc _ K.B, ← Matrix.mul_assoc K.B, K.aux_sym_1303.2, Matrix.mul_assoc, ← mul_assoc, (AuxNs64.aux_sym_7638.aux_eq_lem_7336 (aux_lem_29022 b.1).2 aux_sym_5404).1, ← K.aux_sym_1303.2,
          mul_assoc, ← aux_decl_411, aux_sym_6691, aux_decl_411, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, K.aux_sym_1303.1, Matrix.one_mul, aux_decl_38]⟩)))
      ⟨g.map ofReal *ᵥ K.B *ᵥ w, rfl⟩
    rwa [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec _ (D.pm _), ← (AuxNs64.aux_sym_7638.aux_eq_lem_7336 (aux_lem_29022 a.1).2 (L.eq_of_matrix_lem_759 g _).symm).1,
      ← mulVec_mulVec _ _ (D.pm _), eq_of_complex_lem_8, mulVec_mulVec, Matrix.mul_assoc _ _ (g.map ofReal), mul_eq_one_comm.1 (aux_decl_329 a), Matrix.mul_one, mulVec_mulVec, K.aux_sym_1303.1,
      one_mulVec] at this
  simp only [Ab.aux_lem_29810 K.toAuxStruct68 aux_sym_4150, complex_analytic_iff_lem K aux_sym_4150, z]
  refine ⟨fun u t p n q => z' ▸ l1 _ t p (z'.symm ▸ n :) ((q.and o).mono fun v m => (congrArg u m.2.2).trans m.1), fun φ p q =>
    (aux_sym_1247 _ (analyticAt_pi_iff.2 p) ((q.and o).mono fun v m => ?_)).imp fun L u => (u.and o).mono fun v m => m.2.1.symm ▸ m.1⟩
  rw [m.2.2, m.1.2, c _ m.1.1]
theorem aux_lem_32112 (c2 : auxDef_8715) : eventuallyNhdsDef_10 := fun D α u a c hc n h n0 e => by
  obtain ⟨K⟩ := c2 D
  obtain ⟨g, β, p, q, rfl, -, s, l, -⟩ := aux_decl_272 H K hc n
  have b := ((H.cn D).2.1 g p).1
  have i : ∀ v, g *ᵥ g⁻¹ *ᵥ v = v := fun v => by rw [mulVec_mulVec, mul_nonsing_inv g p.1.1, one_mulVec]
  have t := tendsto_nhds_lem_196 b hc
  rw [mulVec_mulVec, nonsing_inv_mul g p.1.1, one_mulVec] at t
  simpa [aux_sym_120, i] using t.eventually (l (aux_sym_120 D g 0 u) a (aux_lem_33222 H ⟨.refl ℂ, _, _, 1, 1, hc, hc, ⟨by simp, by simp⟩, one_ne_zero, by
    simpa using aux_sym_298.aux_sym_9507.aux_eq_lem_1629 (aux_sym_10665.P.aux_sym_283 hc)⟩ K p aux_sym_4150 h) (by simpa [aux_sym_120] using n0) (((tendsto_nhds_lem_196 p aux_sym_4150).eventually e).mono fun y m => by
      simpa [aux_sym_120, ← s] using (congrArg u (mulVec_mulVec y (aux_sym_4062 α) g)).symm.trans m))
end

end aux_sym_4729.aux_sym_6445.AuxStruct4
