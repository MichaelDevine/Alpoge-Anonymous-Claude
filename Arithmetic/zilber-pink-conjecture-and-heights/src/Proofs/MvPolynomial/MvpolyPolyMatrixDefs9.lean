import Proofs.MvPolynomial.MvpolyMatrixRingHom40
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe11
import Proofs.MvPolynomial.MvpolyMatrixDetEqZero12
import Proofs.Matrix.MatrixTraceSubmoduleEqZero4
import Proofs.Matrix.MatrixSubmoduleLinearMap66
import Proofs.Matrix.MatrixDetSubmoduleEq41

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxStruct4
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2962 aux_sym_6671.aux_sym_2962.AuxNs2466 Matrix Complex Filter Topology
open aux_sym_9078 (aux_sym_5591)
open aux_sym_10665 (aux_sym_364 aux_sym_4497)
open aux_sym_10665.P (aux_sym_4150)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)

structure aux_sym_10496 : Prop where
  cn : aux_sym_10665.auxDef_10560
  ch : aux_sym_6671.N.aux_sym_8136
  aux_sym_1524 : aux_sym_6671.N.auxDef_11238
  aux_sym_822 : aux_sym_2962.aux_sym_7375
  aux_sym_7353 : mvpolyTraceRingHomDef
  aux_sym_4658 : complexDef_624
  it : auxDef_4442
  aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3
  aux_sym_9982 : AuxStruct23.auxDef_13616
  aux_sym_4960 : auxDef_11178
  pf : aux_sym_7729
  aux_sym_3724 : auxDef_11151
  sp : auxDef_11956
  aux_sym_4565 : auxDef_10205
  aux_sym_10261 : matrixNhdsIUnionDef
  aux_sym_6691 : matrixCompactNormDef
  aux_sym_2926 : MatrixSubmoduleNs20.aux_sym_10117
  gp : aux_sym_10278.auxDef_144
  aux_sym_6886 : auxDef_8735
  li : aux_sym_556
section
variable {κ : Type} {a b c : κ → ℂ}
theorem aux_lem_630 : aux_sym_5591 a b → aux_sym_5591 b a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem aux_lem_5831 : aux_sym_5591 a b → aux_sym_5591 b c → aux_sym_5591 a c := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem of_complex_lem_587 {s : ℂ} (n : b ≠ 0) (e : b = s • a) : aux_sym_5591 a b := ⟨s, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem of_ring_hom_complex_lem_53 (σ : ℂ ≃+* ℂ) : aux_sym_5591 (σ ∘ a) (σ ∘ b) → aux_sym_5591 a b := fun ⟨s, h, e⟩ =>
  ⟨σ.symm s, (map_ne_zero _).2 h, funext fun i => σ.injective ((congrFun e i).trans (by simp))⟩
theorem of_complex_prod_lem {n : ℕ} {t : ℂ} (n0 : 0 < n) (z : b ≠ 0) (h : ∀ I : Fin n → κ, ∏ l, b (I l) = t * ∏ l, a (I l)) : aux_sym_5591 a b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
  refine of_complex_lem_587 (s := t * a i ^ n / b i ^ n) z (funext fun j => ?_)
  have := h (Fin.cons j fun _ => i)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_const] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hi), this]
  ring
theorem aux_sym_196 {𝓕 : Filter κ} {n : ℕ} {t u : ℂ} (n0 : 0 < n) (l : Tendsto a 𝓕 (𝓝 u)) (h : ∀ᶠ x in 𝓕, a x ^ n = t) : ∀ᶠ x in 𝓕, a x = u := by
  have := (((Polynomial.nthRoots n t).toFinset.finite_toSet.sdiff (t := {u})).isClosed.isOpen_compl.mem_nhds fun m => m.2 rfl)
  filter_upwards [l this, h] with x p q
  exact by_contra fun z => p ⟨by simpa [Polynomial.mem_nthRoots n0] using q, z⟩
end
section
variable {D : AuxStruct54} {K : AuxStruct76 D} (H : aux_sym_10496) {k w r M : ℕ} {θ θ' : aux_sym_3583 D.n ℝ → Fin r → ℂ} {ψ : aux_sym_3583 D.n ℝ → aux_sym_3583 D.n ℝ} {J f f' : aux_sym_6710 D}
  {x y : aux_sym_3583 D.n ℝ} {z z' : ℂ × aux_sym_3583 D.n ℂ} {ξ : aux_sym_3583 D.n ℂ} {s s' : ℂ} {d : aux_sym_8668 D} {g : aux_sym_5046 D.n ℝ}
variable (K k z f) in
def aux_sym_9604 : aux_sym_6710 D := fun y => aux_sym_3308 K.V z (K.hat k f) (1, K.cd y)
theorem aux_sym_3487 (hy : y ∈ D.X) : K.hat k f (s, K.cd y) = s ^ k * f y := congrArg (s ^ k * f ·) (K.bij.2 y hy).2.1
theorem nhds_lem_13 (e : f =ᶠ[𝓝[D.X] y] f') : aux_sym_9604 K k f z =ᶠ[𝓝[D.X] y] aux_sym_9604 K k f' z :=
  ((eventually_eventually_nhdsWithin.2 e).and self_mem_nhdsWithin).mono fun _ m => (LinearMapRingHomNs2.nhds_lem (nhds_of_complex_lem_10 K m.2 m.1 1)).eq_of_nhds
theorem aux_sym_8597 (hy : y ∈ D.X) (s : ℂ) : Tendsto (fun p : ℂ × _ => K.pt p.2) (𝓝 (s, K.cd y)) (𝓝[D.X] y) :=
  (tendsto_nhds_lem_60 K hy).comp (continuous_snd.tendsto (s, K.cd y))
theorem tendsto_nhds_lem_196 (a : aux_sym_4497 D g) (hy : y ∈ D.X) : Tendsto (g *ᵥ ·) (𝓝[D.X] y) (𝓝[D.X] (g *ᵥ y)) :=
  have := hy; (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin a.2
variable (K k θ s y) in
def aux_sym_1926 : Prop := ∀ u, (∀ i, fderiv ℂ (K.hat k (θ · i)) (s, K.cd y) u = 0) → u = 0
variable (K k θ θ' ψ J x) in
structure aux_sym_9593 : Prop where
  m : x ∈ D.X
  j : complexEventuallyNhdsDef_25 D J x
  p : ∀ i, complexEventuallyNhdsDef_25 D (fun y => K.cd (ψ y) i) x
  e : ∀ᶠ y in 𝓝[D.X] x, ψ y ∈ D.X ∧ θ' y = J y ^ k • θ (ψ y)
  n : J x ≠ 0
variable (K ψ J) in
def AuxNs30 (p : ℂ × (Fin K.N → ℂ)) : ℂ × (Fin K.N → ℂ) := (p.1 * J (K.pt p.2), K.cd (ψ (K.pt p.2)))
variable (w ψ J f) in
def aux_decl_220 : aux_sym_6710 D := fun y => J y ^ w * f (ψ y)
namespace aux_sym_9593
variable (l : aux_sym_9593 K k θ θ' ψ J x)
include l
theorem aux_sym_5420 (s : ℂ) : AnalyticAt ℂ (AuxNs30 K ψ J) (s, K.cd x) := (analyticAt_fst.mul (((complex_analytic_iff_lem K l.m).1 l.j).comp_of_eq analyticAt_snd rfl)).prod
  ((analyticAt_pi_iff.2 fun i => (complex_analytic_iff_lem K l.m).1 (l.p i)).comp_of_eq analyticAt_snd rfl)
theorem val (s : ℂ) : AuxNs30 K ψ J (s, K.cd x) = (s * J x, K.cd (ψ x)) := by rw [AuxNs30, (K.bij.2 x l.m).2.1]
theorem aux_sym_208 : ψ x ∈ D.X := (l.e.self_of_nhdsWithin l.m).1
theorem hat (s : ℂ) : K.hat w (aux_decl_220 w ψ J f) =ᶠ[𝓝 (s, K.cd x)] K.hat w f ∘ AuxNs30 K ψ J :=
  ((aux_sym_8597 l.m s).eventually l.e).mono fun p m => ((aux_sym_3487 m.1).trans (by rw [mul_pow, mul_assoc]; rfl)).symm
theorem aux_sym_5811 (h : complexEventuallyNhdsDef_25 D f (ψ x)) : complexEventuallyNhdsDef_25 D (aux_decl_220 w ψ J f) x :=
  of_complex_analytic_lem_10 K l.m one_ne_zero (((complex_analytic_lem_29 K l.aux_sym_208 h _).comp_of_eq (l.aux_sym_5420 1) (l.val 1)).congr (l.hat 1).symm)
theorem aux_sym_5344 (i : Fin r) : (θ' · i) =ᶠ[𝓝[D.X] x] aux_decl_220 k ψ J (θ · i) := l.e.mono fun _ m => congrFun m.2 i
theorem aux_sym_187 : aux_sym_5591 (θ (ψ x)) (θ' x) := ⟨_, pow_ne_zero k l.n, (l.e.self_of_nhdsWithin l.m).2⟩
theorem inj (h : ∀ i, complexEventuallyNhdsDef_25 D (θ · i) (ψ x)) (i : aux_sym_1926 K k θ' x 1) : Function.Injective (fderiv ℂ (AuxNs30 K ψ J) (1, K.cd x)) :=
  (injective_iff_map_eq_zero _).2 fun u e => i u fun j => by
    rw [((nhds_of_complex_lem_10 K l.m (l.aux_sym_5344 j) 1).trans (l.hat 1)).fderiv_eq, fderiv_comp _ (l.val 1 ▸ (complex_analytic_lem_29 K l.aux_sym_208 (h j) _).differentiableAt)
      (l.aux_sym_5420 1).differentiableAt, ContinuousLinearMap.comp_apply, e, map_zero]
theorem aux_sym_10587 (i : Function.Injective (fderiv ℂ (AuxNs30 K ψ J) (1, K.cd x))) {P : ℂ × (Fin K.N → ℂ) → Prop}
    (h : ∀ᶠ p in 𝓝 (1, K.cd x), P (AuxNs30 K ψ J p)) : ∀ᶠ y in 𝓝[D.X] ψ x, P (J x, K.cd y) := by
  have := (l.aux_sym_5420 1).hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 i))
  rw [← eventually_map (P := P), this, l.val, one_mul] at h
  exact (tendsto_const_nhds.prodMk_nhds (K.aux_sym_5420.2 _ l.aux_sym_208)).eventually h
include H
theorem aux_decl_25 : Tendsto ψ (𝓝[D.X] x) (𝓝[D.X] ψ x) := ((tendsto_nhds_lem_60 K l.aux_sym_208).comp (tendsto_pi_nhds.2 fun i =>
  ((H.it D _).2.1 x l.m (l.p i)).1)).congr' (l.e.mono fun _ m => (K.bij.2 _ m.1).2.1)
theorem aux_sym_3679 : ∀ᶠ y in 𝓝[D.X] x, aux_sym_9593 K k θ θ' ψ J y := by
  have := (H.it D _).2.1 x l.m l.j
  filter_upwards [self_mem_nhdsWithin, this.2.1, eventually_all.2 fun i => ((H.it D _).2.1 x l.m (l.p i)).2.1,
    eventually_eventually_nhdsWithin.2 l.e, this.1.tendsto.eventually_ne l.n] with y a b c d e using ⟨a, b, c, d, e⟩
end aux_sym_9593
include H
def aux_sym_5849 (p : ℂ × (Fin K.N → ℂ)) : (ℂ × aux_sym_3583 D.n ℂ) →ₗ[ℂ] ℂ × (Fin K.N → ℂ) := IsLinearMap.mk' _ ((H.aux_sym_4658 D K).2.1 p).1
theorem eq_of_complex_lem_557 (a : ℂ) : aux_sym_9604 K k f (a • z + z') y = a * aux_sym_9604 K k f z y + aux_sym_9604 K k f z' y :=
  (congrArg _ (((aux_sym_5849 H _).map_add _ _).trans (congrArg (· + _) ((aux_sym_5849 H _).map_smul _ _)))).trans (by rw [map_add, map_smul]; rfl)
theorem nhds_of_complex_lem_5 (hy : y ∈ D.X) (h : complexEventuallyNhdsDef_25 D f y) (s : ℂ) : aux_sym_3308 K.V z (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k (aux_sym_9604 K k f z) :=
  (nhds_of_complex_lem_9 K hy h s z).trans (nhds_of_complex_lem_10 K hy ((((H.it D f).2.1 y hy h).2.1.and self_mem_nhdsWithin).mono fun _ m =>
    ((nhds_of_complex_lem_9 K m.2 m.1 1 z).eq_of_nhds.trans ((aux_sym_3487 m.2).trans (by rw [one_pow, one_mul]))).symm) s)
theorem aux_lem_740 (hy : y ∈ D.X) (h : complexEventuallyNhdsDef_25 D f y) : complexEventuallyNhdsDef_25 D (aux_sym_9604 K k f z) y :=
  of_complex_analytic_lem_10 K hy one_ne_zero ((LinearMapRingHomNs2.complex_analytic_lem_36 (complex_analytic_lem_74 K) (complex_analytic_lem_29 K hy h 1)).congr (nhds_of_complex_lem_5 H hy h 1))
theorem aux_sym_10603 (j : K.J d k f f') : complexEventuallyNhdsDef_25 D f d.y ∧ complexEventuallyNhdsDef_25 D f' d.y' ∧ ∀ f'', K.J d k f f'' ↔ f' =ᶠ[𝓝[D.X] d.y'] f'' :=
  let a := (H.aux_sym_7353 D K d).2.2.2.1 _ _ _ j; ⟨a.1, a.2.1, a.2.2.2.1⟩
theorem aux_lem_26324 (j : K.J d k f f') : K.J d k (aux_sym_9604 K k f z) (aux_sym_9604 K k f' (d.τ z)) :=
  LinearMapRingHomNs2.AuxNs4520.congr (LinearMapRingHomNs2.AuxNs4520.aux_sym_3308 (complex_analytic_lem_74 K) j z) (nhds_of_complex_lem_5 H d.ok.1 (aux_sym_10603 H j).1 1) (nhds_of_complex_lem_5 H d.ok.2.1 (aux_sym_10603 H j).2.1 _)
theorem aux_sym_5811 (m : f ∈ D.aux_sym_4913) (hx : x ∈ D.X) : complexEventuallyNhdsDef_25 D f x := (H.it D f).1.1 m.1 x hx
theorem aux_eq_lem_12881 (K : AuxStruct76 D) (a : aux_sym_4497 D g) (hx : x ∈ D.X) : aux_decl_659 D (g.map ofReal) k f x = aux_sym_120 D g k f x :=
  congrArg (f · / _) (H.aux_sym_822 D K _ (aux_lem_29022 a.1) x hx _ (aux_lem_2154 (a.2 x hx))).1
theorem aux_eq_lem_9731 (a : aux_sym_4497 D g) (hy : y ∈ D.X) (h : complexEventuallyNhdsDef_25 D f (g *ᵥ y)) :
    aux_sym_9604 K k (aux_sym_120 D g k f) (0, ξ) y = aux_sym_120 D g k (aux_sym_9604 K k f (0, g.map ofReal *ᵥ ξ)) y :=
  ((nhds_lem_13 (eventually_mem_nhdsWithin.mono fun _ => aux_eq_lem_12881 H K a)).self_of_nhdsWithin hy).symm.trans
    ((((H.aux_sym_822 D K _ (aux_lem_29022 a.1) y hy _ (aux_lem_2154 (a.2 y hy))).2.2.2 k f h).2 ξ).trans (aux_eq_lem_12881 H K a hy))
theorem complex_eq_lem_410 (d : aux_sym_8668 D) (a : aux_sym_4497 D g) (hy : y ∈ D.X) : ∃ m : aux_sym_8668 D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = g *ᵥ y ∧ m.h = g.map ofReal ∧
    ∀ k f, complexEventuallyNhdsDef_25 D f (g *ᵥ y) → K.J m k (aux_sym_120 D g k f) f := by
  obtain ⟨t, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739⟩ := (H.aux_sym_7353 D K d).2.2.2.2.2.2.2.2.2 _ (aux_lem_29022 a.1) _ hy _ (aux_lem_2154 (a.2 y hy))
  exact ⟨t, t1, t2, aux_sym_9222, aux_sym_8421, fun k f o => (((H.aux_sym_7353 D K t).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨aux_sym_9222 ▸ o,
    eventually_mem_nhdsWithin.mono fun x hx => by rw [aux_sym_9739, one_pow, one_smul, aux_sym_8421, aux_eq_lem_12881 H K a hx]⟩⟩
theorem aux_sym_1926.aux_sym_43 (i : aux_sym_1926 K k θ y s) (hy : y ∈ D.X) (h : ∀ i, complexEventuallyNhdsDef_25 D (θ · i) y) (n : s ≠ 0) (n' : s' ≠ 0) : aux_sym_1926 K k θ y s' := fun u e => by
  have a := fun s j => (nhds_of_complex_lem_5 (K := K) (k := k) (z := (u.1 / s', K.B *ᵥ u.2)) H hy (h j) s).eq_of_nhds.trans (aux_sym_3487 hy)
  simp only [aux_sym_3308, eq_of_complex_lem_698] at a
  have := i _ fun j => (a s j).trans (by
    rw [(mul_eq_zero.1 ((a s' j).symm.trans (by rw [mul_div_cancel₀ _ n']; exact e j))).resolve_left (pow_ne_zero _ n'), mul_zero])
  simpa [Prod.ext_iff, n, n'] using this
theorem aux_sym_7531 (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (B : AuxStruct50 M k θ) (hy : y ∈ D.X) : aux_sym_1926 K k θ y 1 := fun u e =>
  (injective_iff_map_eq_zero _).1 (H.aux_sym_6886 D K M k r θ M0 aux_sym_7414 B y hy).1 u (by
    rw [fderiv_pi fun i => (complex_analytic_lem_29 K hy (aux_sym_5811 H (B.2.2.1 i).1 hy) 1).differentiableAt]; exact funext e)
theorem aux_sym_1926.aux_sym_4629 (i : aux_sym_1926 K k θ d.y 1) (j : K.aux_sym_733 d k θ θ') : aux_sym_1926 K k θ' d.y' 1 := by
  refine aux_sym_1926.aux_sym_43 H (fun u e => ?_) d.ok.2.1 (fun i => (aux_sym_10603 H (j i)).2.1) d.ok.2.2.2.1 one_ne_zero
  let L := aux_sym_5849 H (d.s, K.cd d.y') ∘ₗ LinearMap.prodMap .id (d.h * K.B.map d.σ).mulVecLin
  have a : ∀ u, (∀ i, fderiv ℂ (K.hat k (θ' · i)) (d.s, K.cd d.y') (L u) = 0) → u = 0 := fun u e => by
    have t : d.τ (d.σ.symm u.1, K.B *ᵥ (d.σ.symm ∘ u.2)) = (u.1, (d.h * K.B.map d.σ) *ᵥ u.2) := Prod.ext (d.σ.apply_symm_apply _) (by
      rw [← mulVec_mulVec]; exact congrArg (d.h *ᵥ ·) (funext fun i => by simp [mulVec, dotProduct]))
    have := i _ fun l => (map_eq_zero d.σ).1 ((LinearMapRingHomNs2.AuxNs4520.val (LinearMapRingHomNs2.AuxNs4520.aux_sym_3308 (complex_analytic_lem_74 K) (j l) _)).trans ((congrArg (aux_sym_3308 K.V · _ _) t).trans (e l)))
    simpa [eq_of_complex_lem_698, Prod.ext_iff, funext_iff] using this
  obtain ⟨u, rfl⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L).2 fun u e => a u fun _ => by rw [e, map_zero]) u
  rw [a u e, map_zero]
theorem aux_sym_5 {U : Set (aux_sym_3583 D.n ℝ)} (hy : y ∈ D.X) (u : U ∈ 𝓝[D.X] y) : ∃ S ⊆ U, AuxNs231 D S ∧ IsPreconnected S ∧ y ∈ S :=
  let ⟨ρ, _, a, _, b, _⟩ := (H.aux_sym_10261 D y hy).2.2.2 U u
  ⟨_, b, (H.aux_sym_6691 D y hy ρ).1, Set.inter_self (aux_sym_3452 D y ρ) ▸ (H.aux_sym_10261 D y hy).2.2.1 y hy ρ, ((H.aux_sym_6691 D y hy ρ).2.1 a).1⟩
theorem aux_sym_3986 {k' r' a : ℕ} {aux_sym_10320 : _ → Fin r' → ℂ} (B₀ : AuxStruct50 (D := D) 3 k' aux_sym_10320) (e : k = k' * a) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (B : AuxStruct50 M k θ)
    (S : ringHomComplexDef_48 d.σ θ) (hx : x ∈ D.X) (p : aux_sym_5591 (d.σ ∘ θ d.y) (θ x)) : ∃ θ' ψ J, K.aux_sym_733 d k θ θ' ∧ aux_sym_9593 K k θ θ' ψ J d.y' ∧ ψ d.y' = x := by
  subst e
  choose f j using fun i => (H.aux_sym_3724 D K _ _ _ d.ok.1 ((H.pf D K _ _ _ B₀ _ d.ok.1 a).1 _
    (MvpolyMatrixNs20.aux_sym_332 H.cn H.aux_sym_6198 H.aux_sym_9982 M0 (B.2.2.1 i) (one_mem _)).2)).1 d rfl
  replace j : K.aux_sym_733 d (k' * a) θ fun y i => f i y := j
  have q := aux_lem_630 (aux_lem_5831 (MvpolyMatrixNs20.of_complex_lem_712 H.aux_sym_7353 j) p)
  obtain ⟨ψ, J, a, b, c, l⟩ := (H.aux_sym_6886 D K M _ r θ M0 aux_sym_7414 B x hx).2.2 _ d.ok.2.1 _ (fun i => (aux_sym_10603 H (j i)).2.1) q fun n P u v => by
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (d.σ : ℂ →+* ℂ) d.σ.surjective P
    have t := mvpoly_ring_hom_lem_18 K d j (u.of_map d.σ.injective)
    refine (((aux_sym_10603 H t).2.2 _).1 (MvpolyMatrixNs20.aux_lem_11087 H.aux_sym_7353 (MvpolyMatrixNs20.of_complex_lem_678 H.aux_sym_7353 t 0) (fun y m => ?_) fun _ _ => rfl)).mono fun y m => m.trans (by simp)
    obtain ⟨x, o, s, s0, e⟩ := (S y m).1
    have := (hom u s _).trans ((congrArg (MvPolynomial.eval · _) e).symm.trans (v x o))
    rw [mul_eq_zero_iff_left (pow_ne_zero _ s0)] at this
    rw [zero_smul, eq_comm]
    exact (map_eq_zero (d.σ : ℂ →+* ℂ)).1 ((MvPolynomial.map_eval _ _ _).trans this)
  refine ⟨_, ψ, J, j, ⟨d.ok.2.1, b, c, l, fun z => ?_⟩, a⟩
  obtain ⟨s, s0, e⟩ := q
  obtain ⟨_, o, -⟩ := B.1
  exact smul_ne_zero s0 (o.model.ne x hx) (e.symm.trans ((l.self_of_nhdsWithin d.ok.2.1).2.trans (by rw [z, zero_pow B.2.1.ne', zero_smul])))
end

end aux_sym_4729.aux_sym_6445.AuxStruct4
