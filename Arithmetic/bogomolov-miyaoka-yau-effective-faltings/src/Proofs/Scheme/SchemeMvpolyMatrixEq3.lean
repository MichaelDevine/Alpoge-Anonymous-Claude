import Proofs.Scheme.SchemeRingHomAlgHom7
import Proofs.NumberField.NumberFieldMvpolyMatrixEq26
import Proofs.NumberField.NumberFieldMvpolyPoly62
import Proofs.MvPolynomial.MvpolyMatrixFinrank19

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace aux_sym_4781.AuxNs6036.AuxNs4048

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem eq_of_ring_hom_lem_211 {K : intermediateFieldDef_80} {A : AuxNs4790 K} {R R' R'' : Type} [CommRing R]
    [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'')
      (P : AuxNs5425 A i) :
    AuxNs5425.ringHomDef_94 A ψ' h' (AuxNs5425.ringHomDef_94 A ψ h P) = AuxNs5425.ringHomDef_94 A χ h'' P := by
  subst w
  apply AuxNs5425.ext
  show CategoryTheory.CategoryStruct.comp (schemeRingHomDef_28 ψ')
    (CategoryTheory.CategoryStruct.comp (schemeRingHomDef_28 ψ) P.schemeRingHomDef) = _
  rw [← CategoryTheory.Category.assoc, eq_of_ring_hom_lem_136]
  rfl

variable {K : intermediateFieldDef_80} {A : AuxNs4790 K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits aux_sym_4781.AuxNs6036.Complex TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem matrix_ring_hom_eq_lem {F : intermediateFieldDef_80} {B : AuxNs4790 F}
    {φ : auxDef_4766 A →+ auxDef_4766 B} (h : AuxNs3622 φ) (a : RingHomComplexExpStruct A)
    (b : RingHomComplexExpStruct B) :
    ∃ J : Matrix (Fin (auxDef_14242 B)) (Fin (auxDef_14242 A)) auxDef_6726,
      ∀ (e : auxDef_6726 →+* ℂ) σ σ' (p : e.comp (algebraMap K auxDef_6726) = σ)
      (p' : e.comp (algebraMap F auxDef_6726) = σ') (u : _ →+ AuxNs5425 A σ)
        (v : _ →+ AuxNs5425 B σ'), complex_deriv_aux a.t u → complex_deriv_aux b.t v →
        ∀ z, aux_decl_859 h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := aux_nonempty_lem_96 A
  have : Algebra.IsAlgebraic ℚ auxDef_6726 := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : auxDef_6726 →+* ℂ := (IsAlgClosed.lift : auxDef_6726 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, h_step_22970⟩ := a.exp (e₀.comp (algebraMap K auxDef_6726))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F auxDef_6726))
  obtain ⟨c, hc⟩ := C.complex_deriv_lem_59 (C.complex_iff_lem_54.1 (u₀.map_zero ▸ h_step_22970.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] auxDef_6726)) ⟶ schemeAlgHomDef_10 A := pullback.lift
    (Affine.schemeRingHomDef_7 (includeLeft (R := K) (S := K) (B := auxDef_6726)).toRingHom ≫
      Complex.schemeDef_245 C.θ)
    (Affine.schemeRingHomDef_7 (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show Complex.schemeDef_245 C.θ ≫ A.X.hom = Affine.schemeRingHomDef_7
        (algebraMap K C.S) from Over.w C.θ,
        ← Affine.eq_of_ring_hom_lem_353, ← Affine.eq_of_ring_hom_lem_353]
      exact congrArg Affine.schemeRingHomDef_7 (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : auxDef_6726 →+* Ω)
    (P : AuxNs5425 A (e.comp (algebraMap K auxDef_6726)))
      (w : C.S ⊗[K] auxDef_6726 →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) →
        (∀ q, w (1 ⊗ₜ q) = e q) →
      P.schemeRingHomDef = Affine.schemeRingHomDef_7 z ≫ Complex.schemeDef_245 C.θ →
        (aux_decl_859 h e rfl rfl P).schemeRingHomDef = Affine.schemeRingHomDef_7 w ≫ j ≫ auxDef_8077 h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ auxDef_8077 h) (pullback.hom_ext ?_ ?_)
    · rw [eq_of_ring_hom_alg_hom_lem_10, Category.assoc, pullback.lift_fst, ← Category.assoc,
        ← Affine.eq_of_ring_hom_lem_353, h3]
      exact congrArg (Affine.schemeRingHomDef_7 · ≫ _) (RingHom.ext h1).symm
    · rw [eq_of_ring_hom_alg_hom_lem_18, Category.assoc, pullback.lift_snd, ← Affine.eq_of_ring_hom_lem_353]
      exact congrArg Affine.schemeRingHomDef_7 (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (Affine.schemeRingHomDef_7 (productMap ((Algebra.ofId K auxDef_6726).comp C.o)
    (AlgHom.id K auxDef_6726)).toRingHom ≫
      j ≫ auxDef_8077 h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id auxDef_6726) 0 _ ((Algebra.ofId K auxDef_6726).comp C.o).toRingHom (by
      simp) (by simp)
      (congrArg Complex.schemeDef_245 C.aux_eq_lem_117), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (AuxNs5425.ringHomDef_94 B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (Affine.schemeRingHomDef_7 e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    ring_hom_complex_eq_of_scheme_lem (alg_hom_lem_165 C.o fun a =>
      mvpoly_alg_hom_of_ring_hom_lem_3 (n := auxDef_14242 A) C.o.toRingHom a 0) _ h0
        (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K auxDef_6726), ?_⟩
  rintro e _ _ rfl rfl u v hu aux_sym_6589 z
  obtain ⟨L, M, l1, aux_sym_1247, aux_sym_2187⟩ := hc _ _ u (of_complex_lem_622 hu)
  obtain rfl := hu.deriv.unique aux_sym_1247
  obtain ⟨-, c2⟩ := det_eq_of_matrix_complex_lem_14 aux_sym_2187
  obtain ⟨Z, z0, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := C.aux_lem_477 (of_complex_lem_622 hu)
  obtain ⟨Y, aux_sym_2778, y2⟩ : ∃ Y : _ → C.S ⊗[K] auxDef_6726 →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K auxDef_6726)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, aux_sym_7014 x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have h_step_28263 : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← aux_sym_2778, ← y2 x, ← map_mul]
    simp
  have aux_sym_9215 : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [h_step_28263] using (aux_sym_619 a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have aux_sym_3129 : Y 0 = e.comp (productMap ((Algebra.ofId K auxDef_6726).comp C.o)
    (AlgHom.id K auxDef_6726)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [h_step_28263, z0]
      | add a b h k => simp only [map_add, h, k]
  have h_step_20990 : ∀ᶠ x in 𝓝 0, (((aux_decl_859 h e rfl rfl).comp u) x).schemeRingHomDef = Affine.schemeRingHomDef_7
    (Y x) ≫ j ≫ auxDef_8077 h :=
    aux_sym_2634.mono fun x hx => key e _ _ _ (aux_sym_2778 x) (y2 x) hx
  have hw : AuxNs5584 ((aux_decl_859 h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := complex_deriv_le_of_scheme_lem _ aux_sym_9215 (h_step_20990.self_of_nhds ▸ hs) s
    exact ⟨(aux_sym_5336.and h_step_20990).mono fun x hx => hx.2 ▸ hx.1,
      aux_sym_5555.congr_of_eventuallyEq (h_step_20990.mono fun x hx => congrArg (aux_sym_3936 · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.aux_sym_5811 _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact aux_sym_6589.mem)).2.hasFDerivAt
  refine ((submodule_ring_hom_eq_lem aux_sym_6589).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i =>
    ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.aux_sym_167 l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (aux_sym_2634.mono fun x hx => by simp only [hx, C.complex_eq_of_ring_hom_lem_23])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (h_step_20990.mono fun x hx => congrArg (aux_sym_3936 · b.U (b.t i)) hx), hc' i e _ Y aux_sym_3129 y2 aux_sym_9215,
      Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, aux_sym_2778, ← k, AuxNs4495.aux_sym_167]

theorem eq_zero_of_submodule_linear_map_lem {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H]
    [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤)
      (d : AuxNs43.complexEventuallyNhdsDef_5 u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ,
      smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ :=
    Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end aux_sym_4781.AuxNs6036.AuxNs4048

end

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5192
namespace aux_sym_4781.AuxNs6036.AuxNs4048

open Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : intermediateFieldDef_80} {A : AuxNs4790 K} {σ : K →+* ℂ} {V : A.X.left.Opens}

theorem complex_analytic_ne_zero_lem_2 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ AuxNs5425 A σ} (k : complex_deriv_aux t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).schemeRingHomDef ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).schemeRingHomDef ⁻¹ᵁ V ∧
          p z = q z * aux_sym_3936 (u z).schemeRingHomDef V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).schemeRingHomDef (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := le_of_scheme_lem_69 (S := R) θ
  obtain ⟨r, aux_sym_6612, hr⟩ := Metric.isOpen_iff.1 (k.aux_sym_5811 U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) :=
    ⟨(Affine.ring_hom_eq_of_scheme_lem_10 (R := R) θ (u a).schemeRingHomDef (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self aux_sym_6612) (Set.mem_univ x)))).choose⟩
  choose! Z aux_sym_5944 using fun z (m : z ∈ Metric.ball a r) =>
    Affine.ring_hom_eq_of_scheme_lem_10 (R := R) θ (u z).schemeRingHomDef (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have aux_sym_5420 : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((complex_of_deriv_lem_2 (k.aux_sym_5811 U s').1 (k.aux_sym_5811 U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [aux_sym_5944 z m]
        exact (le_of_scheme_ring_hom_lem_2 h₁ _).2 s'
  refine ⟨r, aux_sym_6612, fun b m v => ?_⟩
  obtain ⟨f, g, aux_sym_1305, e⟩ := ring_hom_ne_zero_of_scheme_lem_2 (S := R) θ (z₀ := Z b) (aux_sym_5944 b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨aux_sym_5420 g z n, aux_sym_5420 f z n, fun q => aux_sym_1305
    ((aux_sym_5420 f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [aux_sym_5944 z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem of_complex_lem_246 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ AuxNs5425 A σ} (k : complex_deriv_aux t u)
    (s : Γ(A.X.left, V)) :
      AuxNs5210.AuxNs271.complexAnalyticEventuallyDef_4 fun z => aux_sym_3936 (u z).schemeRingHomDef V s := by
  choose r aux_sym_6612 h using complex_analytic_ne_zero_lem_2 k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).schemeRingHomDef ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a),
    ⊤ ≤ (u b).schemeRingHomDef ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (aux_sym_6612 a))
  have c : closure {z | ⊤ ≤ (u z).schemeRingHomDef ⁻¹ᵁ V} = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_closure,
    Metric.isOpen_iff.2 fun a m => ⟨r a, aux_sym_6612 a, fun z q => by
      obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := n a m
      obtain ⟨f, g, e⟩ := h a b aux_sym_8407 aux_sym_6691
      refine mem_closure_iff_frequently.2 (((e z q).2.2.1.and_eventually
        (Metric.isOpen_ball.mem_nhds q)).mono fun w v => ((e w v.2).2.2.2 v.1).1)⟩⟩
    ⟨0, subset_closure k.mem⟩
  intro a
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := n a (c.ge trivial)
  obtain ⟨f, g, e⟩ := h a b aux_sym_8407 aux_sym_6691
  have := e a (Metric.mem_ball_self (aux_sym_6612 a))
  exact ⟨f, g, this.1, this.2.1, this.2.2.1, mem_of_superset (Metric.ball_mem_nhds a (aux_sym_6612 a))
    fun w v q => ((e w v).2.2.2 q).2⟩

theorem compact_mem_of_submodule_norm_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end aux_sym_4781.AuxNs6036.AuxNs4048

end

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5192 aux_sym_4781.AuxNs5210
namespace aux_sym_4781.AuxNs6036.AuxNs4048

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

variable {K : intermediateFieldDef_80} {A : AuxNs4790 K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type}
    [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ AuxNs5425 A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : AuxNs5425 A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem eq_of_complex_lem_47 {x y : ι → ℂ} (h : AuxNs43.complexDef_224 x y) (i j : ι) :
    x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem iff_of_complex_lem_66 {x y : ι → ℂ} (h : AuxNs43.complexDef_224 x y) (j : ι) :
    x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem mvpoly_complex_ne_zero_of_submodule_lem (k : complex_deriv_aux t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : AuxNs43.AuxNs1149 π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : AuxNs5425 A σ, ⊤ ≤ Q.schemeRingHomDef ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r =>
          aux_sym_3936 Q.schemeRingHomDef V (t r)) P = 0 := by
  classical
  have aux_sym_3558 : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have aux_sym_3724 : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp aux_sym_3558) i
  have aux_sym_5420 : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    complex_of_deriv_lem_2 isOpen_univ (aux_sym_3724 i).differentiableOn a trivial
  obtain ⟨C, hC, aux_sym_5201⟩ := compact_mem_of_submodule_norm_lem s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          aux_sym_3936 (u z).schemeRingHomDef V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          aux_sym_3936 (u z).schemeRingHomDef V (t r)) P = 0 := fun p => by
    refine AuxNs5210.AuxNs271.mvpoly_complex_ne_zero_of_finrank_lem_4 (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact AuxNs5210.AuxNs271.of_complex_analytic_lem_19 (aux_sym_5420 p.1) (aux_sym_5420 p.2)
      | some r => exact of_complex_lem_246 k (t r)
    · obtain ⟨y, hy, m⟩ := aux_sym_5201 z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, eq_of_complex_lem_47 b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, eq_of_complex_lem_47 b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none =>
    exact (aux_sym_5420 i z).continuousAt.div (aux_sym_5420 j z).continuousAt ((iff_of_complex_lem_66 b j).1 n)
  | some r =>
    exact ((k.aux_sym_5811 V (t r)).2.differentiableAt ((k.aux_sym_5811 V (t r)).1.mem_nhds hQ)).continuousAt

theorem matrix_complex_eq_of_submodule_lem_3 (k : complex_deriv_aux t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : AuxNs43.AuxNs1149 π f)
    (e' : AuxNs43.AuxNs1149 π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ}
      (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → AuxNs43.complexDef_224 (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, AuxNs5425.ringHomDef_94 A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := mvpoly_complex_ne_zero_of_submodule_lem k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ :=
    AuxNs5210.AuxNs271.matrix_complex_eq_of_mvpoly_lem_5 e'
    (m.comp (κ.comp ((AuxNs5425.ringHomDef_94 A _ c').comp u)))
    (τ := fun z r => aux_sym_3936 (u z).schemeRingHomDef V (t r)) (analyticAt_pi_iff.2 fun j =>
      complex_of_deriv_lem_2 (k.aux_sym_5811 V (t j)).1 (k.aux_sym_5811 V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.aux_sym_5811 V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := le_of_scheme_ring_hom_lem_2 hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.aux_sym_1139 (κ (AuxNs5425.ringHomDef_94 A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (iff_of_complex_lem_66 p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (AuxNs5425.ringHomDef_94 A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (eq_of_complex_lem_47 p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : AuxNs5425.ringHomDef_94 A _ c' (u x) = Q := by
    rw [← hx, eq_of_ring_hom_lem_211 (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply AuxNs5425.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.schemeRingHomDef = _
    simp
  rw [← this]
  rfl

end aux_sym_4781.AuxNs6036.AuxNs4048

end
