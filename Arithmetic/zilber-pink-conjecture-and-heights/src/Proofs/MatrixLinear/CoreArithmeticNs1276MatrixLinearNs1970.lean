import Proofs.PolynomialRings.CoreArithmeticNs1276MvpolyPolyEq
import Proofs.ArtinGalois.CombinatoricsGraphNs618InjEq352

set_option autoImplicit false

noncomputable section
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs1276
open Polynomial PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618

variable {T : CombinatoricsGraphNs618}
structure MatrixLinearNs1970 (m : T.MatrixLinearNs1644) where
  H : Type
  [ring : CommRing H]
  [dom : IsDomain H]
  [alg : Algebra ℂ H]
  [norm_integral_eq_of_measurable_lem : IsIntegrallyClosed H]
  ev : T.X → H →ₐ[ℂ] ℂ
  inj : ∀ f g, (∀ x, ev x f = ev x g) → f = g
  matrixLinearDef_1292 : ∀ f, ∃ (N : ℕ) (g : ℕ → H), (∀ j, MatrixLinearNs2814 j (ev · (g j))) ∧ f = ∑ j ∈ Finset.range N, g j
  inc : ∀ f, ∃ F, ∀ x, ev x F = T.ev x f
  polynomial_rings_eq_lem_5700 : ∀ (g : T.G) f, ∃ F, ∀ x, ev x F = ev (g⁻¹ • x) f
  full : ∀ j f, MatrixLinearNs2814 j (ev · f) → (∀ g ∈ m.Γ, ∀ x, ev (g • x) f = ev x f) →
    ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R), ∀ x, ev x f = ∑ i, c i * T.ev x (b i)
  mvpolyPolyIdealDef_138 : ∀ A ≤ m.Γ, ∀ x, ∀ g ∈ m.Γ, g ∉ A → ∃ f, (∀ a ∈ A, ∀ y, ev (a • y) f = ev y f) ∧ ev (g • x) f ≠ ev x f
attribute [instance] MatrixLinearNs1970.ring MatrixLinearNs1970.dom MatrixLinearNs1970.alg MatrixLinearNs1970.norm_integral_eq_of_measurable_lem
namespace MatrixLinearNs1970
variable {m : T.MatrixLinearNs1644} (h : MatrixLinearNs1970 m)

theorem matrix_linear_exists_lem_1170 : ∃ i : T.R →+* h.H, ∀ f x, h.ev x (i f) = T.ev x f := by
  choose i e using h.inc
  exact ⟨⟨⟨⟨i, h.inj _ _ (by simp [e])⟩, fun a b => h.inj _ _ (by simp [e])⟩, h.inj _ _ (by simp [e]),
    fun a b => h.inj _ _ (by simp [e])⟩, e⟩

theorem matrix_linear_eq_lem_4024 : ∃ _ : MulSemiringAction T.G h.H, ∀ (g : T.G) f x, h.ev x (g • f) = h.ev (g⁻¹ • x) f := by
  choose i e using h.polynomial_rings_eq_lem_5700
  let _ : SMul T.G h.H := ⟨i⟩
  replace e : ∀ (g : T.G) f x, h.ev x (g • f) = h.ev (g⁻¹ • x) f := e
  exact ⟨{ one_smul f := h.inj _ _ (by simp [e]), mul_smul a b f := h.inj _ _ (by simp [e, mul_smul])
           smul_zero g := h.inj _ _ (by simp [e]), smul_add g a b := h.inj _ _ (by simp [e])
           smul_one g := h.inj _ _ (by simp [e]), smul_mul g a b := h.inj _ _ (by simp [e]) }, e⟩

instance : Algebra T.R h.H := h.matrix_linear_exists_lem_1170.choose.toAlgebra
instance : MulSemiringAction T.G h.H := h.matrix_linear_eq_lem_4024.choose

theorem matrix_linear_eq_lem_9092 (f : T.R) (x : T.X) : h.ev x (algebraMap T.R h.H f) = T.ev x f :=
  h.matrix_linear_exists_lem_1170.choose_spec f x

theorem schemes_curves_eq_lem_1672 (g : T.G) (f : h.H) (x : T.X) : h.ev x (g • f) = h.ev (g⁻¹ • x) f :=
  h.matrix_linear_eq_lem_4024.choose_spec g f x

instance : IsScalarTower AlgebraicNumbers T.R h.H := .of_algebraMap_eq fun c => h.inj _ _ fun x =>
  ((h.ev x).commutes c.1).trans (((T.ev x).commutes c).symm.trans (h.matrix_linear_eq_lem_9092 _ x).symm)
instance : SMulCommClass T.G ℂ h.H := ⟨fun g c f => h.inj _ _ fun x => by simp [schemes_curves_eq_lem_1672]⟩
instance : FaithfulSMul T.R h.H := (faithfulSMul_iff_algebraMap_injective ..).2 fun a b e => polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by
  rw [← h.matrix_linear_eq_lem_9092, e, h.matrix_linear_eq_lem_9092]

theorem matrix_linear_eq_lem_6256 (g : T.G) (f : T.R) : g • algebraMap T.R h.H f = algebraMap T.R h.H (T.ρ g f) :=
  h.inj _ _ fun x => by rw [schemes_curves_eq_lem_1672, matrix_linear_eq_lem_9092, matrix_linear_eq_lem_9092, artin_galois_eq_lem_146]

theorem schemes_curves_eq_lem_290 {P Q : h.H[X]} (e : ∀ x (s : ℂˣ), P.eval₂ (h.ev x : h.H →+* ℂ) s.1 = Q.eval₂ (h.ev x : h.H →+* ℂ) s.1) : P = Q :=
  Polynomial.ext fun n => h.inj _ _ fun x => by
    have := eq_of_infinite_eval_eq (P.map (h.ev x : h.H →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans ((e x (.mk0 s z)).trans (eval_map _ _).symm))
    simpa using congrArg (coeff · n) this

theorem artinGaloisDef_1432 : ∃ γ : h.H →+* h.H[X], (∀ j f, MatrixLinearNs2814 j (h.ev · f) → γ f = monomial j f) ∧ (∀ f, γ (algebraMap T.R _ f) =
    (T.artinGaloisDef_1432 f).map (algebraMap T.R _)) ∧ ∀ f, (∀ g : T.G, γ (g • f) = g • γ f) ∧ (∀ j, MatrixLinearNs2814 j (h.ev · ((γ f).coeff j))) ∧
      f = ∑ j ∈ Finset.range ((γ f).natDegree + 1), (γ f).coeff j := by
  have : ∀ f, ∃ P : h.H[X], (∀ x (s : ℂˣ), P.eval₂ (h.ev x : h.H →+* ℂ) s.1 = h.ev (s • x) f) ∧ ∀ j, MatrixLinearNs2814 j (h.ev · (P.coeff j)) :=
    fun f => by
      obtain ⟨N, g, a, rfl⟩ := h.matrixLinearDef_1292 f
      refine ⟨∑ j ∈ Finset.range N, monomial j (g j), fun x s => ?_, fun j => ?_⟩
      · simp only [eval₂_finset_sum, eval₂_monomial, map_sum, fun j => a j s x, mul_comm]; rfl
      · simp only [finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']
        split_ifs
        exacts [a j, fun _ _ => by simp]
  choose γ e d using this
  refine ⟨⟨⟨⟨γ, h.schemes_curves_eq_lem_290 fun x s => by simp [e]⟩, fun a b => h.schemes_curves_eq_lem_290 fun x s => by simp [e]⟩, h.schemes_curves_eq_lem_290 fun x s => by simp [e],
    fun a b => h.schemes_curves_eq_lem_290 fun x s => by simp [e]⟩, fun j f k => h.schemes_curves_eq_lem_290 fun x s => (e f x s).trans ?_,
    fun f => h.schemes_curves_eq_lem_290 fun x s => (e _ x s).trans ?_, fun f => ⟨fun g => h.schemes_curves_eq_lem_290 fun x s => (e _ x s).trans ?_, d f, h.inj _ _ fun x => ?_⟩⟩
  · rw [eval₂_monomial, mul_comm]; exact k s x
  · rw [matrix_linear_eq_lem_9092, eval₂_map, ← artin_galois_eq_lem_920, show (h.ev x : h.H →+* ℂ).comp (algebraMap T.R h.H) = T.ev x from RingHom.ext (h.matrix_linear_eq_lem_9092 · x)]
  · rw [schemes_curves_eq_lem_1672, T.polynomialRingsDef_124, ← e, smul_eq_map, eval₂_map, show (h.ev x : h.H →+* ℂ).comp (MulSemiringAction.toRingHom T.G h.H g) =
      h.ev (g⁻¹ • x) from RingHom.ext (h.schemes_curves_eq_lem_1672 g · x)]
    rfl
  · simpa [eval₂_eq_sum_range] using (e f x 1).symm

theorem submodule_mem_lem_268 {f : h.H} (k : ∀ g : m.Γ, g • f = f) : f ∈ Submodule.span ℂ (Set.range (algebraMap T.R h.H)) := by
  obtain ⟨γ, -, -, e⟩ := h.artinGaloisDef_1432
  rw [(e f).2.2]
  refine sum_mem fun j _ => ?_
  obtain ⟨l, c, b, q⟩ := h.full j _ ((e f).2.1 j) fun g a x => by
    rw [← inv_inv g, ← schemes_curves_eq_lem_1672, ← coeff_smul, ← (e f).1, show g⁻¹ • f = f from k ⟨_, inv_mem a⟩]
  rw [h.inj ((γ f).coeff j) (∑ i, c i • algebraMap T.R h.H (b i)) fun x => by simp [q, matrix_linear_eq_lem_9092]]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

abbrev CoreArithmeticNs3162 := integralClosure T.R h.H
instance : MulSemiringAction T.G h.CoreArithmeticNs3162 where
  smul g f := ⟨g • f.1, IsIntegral.map_of_comp_eq (T.ρ g : T.R →+* T.R) (MulSemiringAction.toRingHom T.G h.H g)
    (RingHom.ext fun a => (h.matrix_linear_eq_lem_6256 g a).symm) f.2⟩
  one_smul f := Subtype.ext (one_smul T.G f.1)
  mul_smul a b f := Subtype.ext (mul_smul a b f.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g a b := Subtype.ext (smul_add g a.1 b.1)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g a b := Subtype.ext (smul_mul' g a.1 b.1)
instance : SMulCommClass T.G AlgebraicNumbers h.CoreArithmeticNs3162 := ⟨fun g c f => Subtype.ext (smul_comm g c.1 f.1)⟩
instance : IsIntegrallyClosed h.CoreArithmeticNs3162 := .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ h.H
def coreArithmeticDef_96 : h.CoreArithmeticNs3162 →ₐ[AlgebraicNumbers] h.H := h.CoreArithmeticNs3162.val.restrictScalars AlgebraicNumbers
def witt_subspace_eq_of_mvpoly_poly_lem_484 (x : T.X) : h.CoreArithmeticNs3162 →ₐ[AlgebraicNumbers] ℂ := ((h.ev x).restrictScalars AlgebraicNumbers).comp h.coreArithmeticDef_96

theorem matrix_linear_eq_of_mvpoly_poly_lem_206 (f : h.CoreArithmeticNs3162) : IsIntegral (m.A ⊤ ⊤) f.1 :=
  have : Algebra.IsIntegral (m.A ⊤ ⊤) T.R := ⟨m.artin_galois_mem_lem_254⟩
  isIntegral_trans _ f.2

theorem abelian_heights_le_lem_94 (f : h.CoreArithmeticNs3162) : (MulAction.orbit m.Γ f.1).Finite := by
  obtain ⟨P, p1, p2⟩ := h.matrix_linear_eq_of_mvpoly_poly_lem_206 f
  refine (P.rootSet_finite h.H).subset fun _ ⟨g, e⟩ => e ▸ p1.mem_rootSet.2 ?_
  have := hom_eval₂ P (algebraMap _ _) (MulSemiringAction.toRingHom T.G h.H g.1) f.1
  rw [p2, map_zero, show RingHom.comp _ _ = algebraMap (m.A ⊤ ⊤) h.H from RingHom.ext fun a =>
    (h.matrix_linear_eq_lem_6256 g.1 a.1).trans (congrArg _ (m.artin_galois_mem_lem_1256 a.2 _ g.2))] at this
  exact this.symm

theorem polynomial_rings_eq_lem_3212 (T : CombinatoricsGraphNs618) : Nonempty T.X :=
  by_contra fun n => T.val_fld_3136.1 (finrank_inj_card_eq_lem fun x => (n ⟨x⟩).elim)

theorem den {f : h.CoreArithmeticNs3162} (k : ∀ x, m.WittSubspaceNs42 AlgebraicNumbers x → h.witt_subspace_eq_of_mvpoly_poly_lem_484 x f = 0) : f = 0 := by_contra fun n => by
  obtain ⟨a, a0, b, e⟩ := (h.matrix_linear_eq_of_mvpoly_poly_lem_206 f).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero fun z => n (Subtype.ext z))
  obtain ⟨P, p⟩ := (Algebra.adjoin_range_eq_range_aeval AlgebraicNumbers m.z).le ((m.full _).1 (m.artin_galois_mem_lem_1256 a.2))
  obtain ⟨x₀⟩ := polynomial_rings_eq_lem_3212 T
  obtain ⟨c, hc, u⟩ := ((m.matrix_linear_nonempty_lem_12 _).1 ⟨x₀, rfl⟩).1
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := mvpoly_poly_eq_zero_lem_82 m.z (P := P * ∏ i ∈ c.support, .X i) (by
    rw [map_mul, map_prod]
    exact mul_ne_zero (fun z => a0 (Subtype.ext (p.symm.trans z))) (Finset.prod_ne_zero_iff.2 fun i hi z => u i hi (by
      rw [MvPolynomial.aeval_X] at z; simp [z])))
  have matrix_deriv_coeff_eq_lem : ∀ Q : MvPolynomial m.κ AlgebraicNumbers, MvPolynomial.aeval (fun i => (w i : ℂ)) Q = algebraMap AlgebraicNumbers ℂ (MvPolynomial.aeval w Q) :=
    MvPolynomial.aeval_algebraMap_apply ℂ w
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at abelianHeightsDef_260
  obtain ⟨x, hx⟩ := (m.matrix_linear_nonempty_lem_12 fun i => (w i : ℂ)).2 ⟨⟨c, hc, fun i hi => by simpa using abelianHeightsDef_260.2 i hi⟩, fun Q q => by rw [matrix_deriv_coeff_eq_lem, complexAnalyticDef_38 Q q, map_zero]⟩
  have z : h.ev x f.1 = 0 := k x fun i => congrFun hx i ▸ (w i).2
  refine abelianHeightsDef_260.1 ((map_eq_zero (algebraMap AlgebraicNumbers ℂ)).1 ?_)
  rw [← matrix_deriv_coeff_eq_lem, hx, ← MvPolynomial.comp_aeval_apply, show MvPolynomial.aeval m.z P = a.1 from p, ← h.matrix_linear_eq_lem_9092,
    show algebraMap T.R h.H a.1 = _ from e, map_mul, z, zero_mul]

theorem IsSumLtPred (ι : Type) (s : Finset ι) (c : ι → ℂ) (y : ι → h.CoreArithmeticNs3162) (e : ∑ i ∈ s, c i • h.coreArithmeticDef_96 (y i) = 0) (Λ : ℂ →ₗ[AlgebraicNumbers] AlgebraicNumbers) :
    ∑ i ∈ s, Λ (c i) • y i = 0 := h.den fun x k => by
  have l : m.A ⊤ ⊤ ≤ AlgebraicNumbers.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ) :=
    m.core_arithmetic_le_lem_2526 (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ AlgebraicNumbers)) c.2) k
  have v : ∀ f, ∃ a : AlgebraicNumbers, h.witt_subspace_eq_of_mvpoly_poly_lem_484 x f = a := fun f => ⟨⟨_, mem_algebraicClosure_iff.2 ((IsIntegral.map_of_comp_eq (T := AlgebraicNumbers)
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgebraicNumbers fun a => l a.2) (h.ev x : h.H →+* ℂ)
    (RingHom.ext fun a => (h.matrix_linear_eq_lem_9092 a.1 x).symm) (h.matrix_linear_eq_of_mvpoly_poly_lem_206 f)).isAlgebraic.restrictScalars ℚ)⟩, rfl⟩
  choose v core_arithmetic_eq_lem_15176 using v
  have z : ∑ i ∈ s, v (y i) • c i = 0 := by
    have := congrArg (h.ev x) e
    rw [map_sum, map_zero] at this
    exact (Finset.sum_congr rfl fun i _ => by rw [map_smul, show h.ev x (h.coreArithmeticDef_96 _) = _ from core_arithmetic_eq_lem_15176 _]; exact mul_comm _ _).trans this
  rw [map_sum, ← show algebraMap AlgebraicNumbers ℂ (Λ (∑ i ∈ s, v (y i) • c i)) = 0 by rw [z, map_zero, map_zero], map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, core_arithmetic_eq_lem_15176, smul_eq_mul, map_mul, mul_comm]; rfl

theorem matrix_linear_mem_lem_822 {f : h.CoreArithmeticNs3162} (k : ∀ g : m.Γ, g • f = f) : f ∈ Set.range (algebraMap T.R h.CoreArithmeticNs3162) := by
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h.submodule_mem_lem_268 (f := f.1) fun g => congrArg Subtype.val (k g))
  obtain ⟨Λ, l⟩ := (Algebra.linearMap AlgebraicNumbers ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := h.IsSumLtPred _ c.support.insertNone (·.elim 1 c) (·.elim (-f) (algebraMap T.R h.CoreArithmeticNs3162)) (by
    rw [Finset.sum_insertNone]; exact (congrArg₂ (· + ·) (one_smul _ _) e).trans (neg_add_cancel _)) Λ
  rw [Finset.sum_insertNone, Option.elim_none, show Λ 1 = 1 from LinearMap.congr_fun l 1, one_smul, Option.elim_none,
    neg_add_eq_zero] at this
  exact ⟨∑ a ∈ c.support, Λ (c a) • a, ((map_sum (IsScalarTower.toAlgHom AlgebraicNumbers T.R h.CoreArithmeticNs3162) _ _).trans
    (Finset.sum_congr rfl fun a _ => map_smul _ _ _)).trans this.symm⟩

def CoreArithmeticNs112 : Set (Subgroup T.G) := {A | ∃ B ∈ T.Op, ∃ E : Finset h.CoreArithmeticNs3162, B ⊓ ⨅ f : E, MulAction.stabilizer T.G f.1 ≤ A}
variable {A : Subgroup T.G}

theorem IsArtinGaloisLtPred2 (o : A ∈ h.CoreArithmeticNs112) : A.relIndex m.Γ ≠ 0 := fun z => by
  obtain ⟨B, b, E, l⟩ := o
  refine Subgroup.relIndex_inf_ne_zero (m.op.2 B b) (Subgroup.relIndex_iInf_ne_zero fun f : E => ?_)
    (Subgroup.relIndex_eq_zero_of_le_left l z)
  rw [Subgroup.relIndex, show (MulAction.stabilizer T.G f.1).subgroupOf m.Γ = MulAction.stabilizer m.Γ f.1.1 from
    Subgroup.ext fun g => Subtype.ext_iff (a1 := g.1 • f.1) (a2 := f.1), MulAction.index_stabilizer]
  exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) (h.abelian_heights_le_lem_94 _)

theorem gen (o : A ∈ h.CoreArithmeticNs112) {W : Type} [AddCommGroup W] [Module AlgebraicNumbers W] (e : h.CoreArithmeticNs3162 →ₗ[AlgebraicNumbers] W) (k : ∀ g ∈ m.Γ, g ∉ A →
    ∃ v, (∀ a ∈ A ⊓ m.Γ, a • v = v) ∧ e (g • v) ≠ e v) : ∃ v : h.CoreArithmeticNs3162, (∀ g : m.Γ, g.1 ∈ A → g • v = v) ∧
      ∀ g : m.Γ, e (g • v) = e v → g.1 ∈ A :=
  have : (A.subgroupOf m.Γ).FiniteIndex := ⟨h.IsArtinGaloisLtPred2 o⟩
  polynomial_rings_exists_lem_792 ((DistribMulAction.toModuleEnd AlgebraicNumbers h.CoreArithmeticNs3162).comp m.Γ.subtype) (A.subgroupOf m.Γ) e fun g n =>
    (k g g.2 n).imp fun _ t => ⟨fun a b => t.1 a ⟨b, a.2⟩, t.2⟩

theorem deriv_val_exists_of_mvpoly_poly_lem (o : A ∈ h.CoreArithmeticNs112) : ∃ v : h.CoreArithmeticNs3162, ∀ g : m.Γ, g • v = v → g.1 ∈ A := by
  obtain ⟨B, b, E, l⟩ := o
  refine (h.gen ⟨B, b, E, le_rfl⟩ .id fun g a n => by_contra fun k => n ?_).imp fun v t g e => l (t.2 g e)
  push Not at k
  obtain ⟨x⟩ := polynomial_rings_eq_lem_3212 T
  refine Subgroup.mem_inf.2 ⟨B.inv_mem_iff.1 (m.core_arithmetic_eq_lem_24706 ((T.up B b).2.1 _ m.op.1) inf_le_right (inv_mem a) (x := x) fun f q => ?_).1,
    Subgroup.mem_iInf.2 fun f => k _ fun a t => Subgroup.mem_iInf.1 t.1.2 f⟩
  rw [← h.matrix_linear_eq_lem_9092, ← h.matrix_linear_eq_lem_9092, ← schemes_curves_eq_lem_1672]
  exact congrArg (h.witt_subspace_eq_of_mvpoly_poly_lem_484 x) (k (algebraMap T.R h.CoreArithmeticNs3162 f) fun a t => Subtype.ext ((h.matrix_linear_eq_lem_6256 a f).trans (congrArg _ (q a ⟨t.1.1, t.2⟩))))

theorem SumStruct24 (o : A ∈ h.CoreArithmeticNs112) {f : h.H} (k : ∀ a ∈ A, a • f = f) : ∃ (ι : Type) (s : Finset ι) (c : ι → ℂ) (y : ι → h.CoreArithmeticNs3162),
    f = ∑ i ∈ s, c i • h.coreArithmeticDef_96 (y i) := by
  obtain ⟨θ, t⟩ := h.deriv_val_exists_of_mvpoly_poly_lem o
  obtain ⟨P, -, -, -, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := norm_le_lem_1096 (h.abelian_heights_le_lem_94 θ)
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := core_arithmetic_ne_zero_lem_70 f fun g e => k _ (t g (Subtype.ext e))
  have fin : (MulAction.orbit m.Γ f).Finite := Set.finite_of_ncard_ne_zero (by
    rw [← MulAction.index_stabilizer]
    exact fun z => h.IsArtinGaloisLtPred2 o (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun g a => k _ a)))
  obtain ⟨M, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, -⟩ := norm_le_lem_1096 fin
  have sp : ∀ (N : h.H[X]), (∀ g : m.Γ, g • N = N) → ∀ i (b : h.CoreArithmeticNs3162), N.coeff i * b.1 ∈ Submodule.span ℂ (Set.range h.coreArithmeticDef_96) :=
    fun N n i b => (Submodule.span_le (p := (Submodule.span ℂ (Set.range h.coreArithmeticDef_96)).comap (LinearMap.mulRight ℂ b.1))).2
      (by rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨algebraMap T.R h.CoreArithmeticNs3162 a * b, rfl⟩)
      (h.submodule_mem_lem_268 fun g => congrArg (coeff · i) (n g))
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (spec h.coreArithmeticDef_96 h.IsSumLtPred
    (D := ⟨_, (p2 h.CoreArithmeticNs3162.toSubring fun g => (g • θ).2).1⟩) (p1 _ (RingHom.id _) fun _ => id)
    (((mul_comm _ _).trans core_arithmetic_exists_lem_182.symm).symm.subst (motive := (· ∈ Submodule.span ℂ (Set.range h.coreArithmeticDef_96))) (by
      rw [eval_eq_sum_range]; exact sum_mem fun i _ => sp Q witt_subspace_eq_lem_336 i (θ ^ i))) m1 (fun i => mul_one (M.coeff i) ▸ sp M log_sum_prod_exists_lem i 1) abelian_heights_eq_lem_2914)
  exact ⟨_, _, _, id, e.symm⟩

theorem submodule_abs_mem_lem_50 (o : A ∈ h.CoreArithmeticNs112) {f : h.H} (k : ∀ a ∈ A, a • f = f) : f ∈ Submodule.span ℂ (h.coreArithmeticDef_96 '' {y | ∀ (L : h.H →ₗ[ℂ] h.H)
    (L' : h.CoreArithmeticNs3162 →ₗ[AlgebraicNumbers] h.CoreArithmeticNs3162), (∀ b, h.coreArithmeticDef_96 (L' b) = L (h.coreArithmeticDef_96 b)) → L f = f → L' y = y}) := by
  obtain ⟨ι, s, c, y, e⟩ := h.SumStruct24 o k
  refine Submodule.span_mono ?_ (e.symm.subst (motive := (· ∈ Submodule.span ℂ _)) (PolynomialRingsNs2190.sum_eq_of_has_deriv_lem (k := AlgebraicNumbers) s c fun i => h.coreArithmeticDef_96 (y i)))
  rintro _ ⟨Λ, rfl⟩
  refine ⟨∑ i ∈ s, Λ (c i) • y i, fun L L' l q => ?_, by simp only [map_sum, map_smul, algebraMap_smul]⟩
  have := h.IsSumLtPred ι s c (fun i => L' (y i) - y i) (by
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, l, ← map_smul L, ← map_sum L, ← e, q, sub_self]) Λ
  simpa only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, map_sum, map_smul] using this

theorem sum_exists_lem_6 (o : A ∈ h.CoreArithmeticNs112) (l : A ≤ m.Γ) {g : T.G} (a : g ∈ m.Γ) (x : T.X)
    (k : ∀ v : h.CoreArithmeticNs3162, (∀ a ∈ A, a • v = v) → h.witt_subspace_eq_of_mvpoly_poly_lem_484 (g • x) v = h.witt_subspace_eq_of_mvpoly_poly_lem_484 x v) : g ∈ A := by_contra fun n => by
  obtain ⟨f, f1, f2⟩ := h.mvpolyPolyIdealDef_138 A l x g a n
  have q : ∀ a ∈ A, a • f = f := fun a b => h.inj _ _ fun y => (h.schemes_curves_eq_lem_1672 ..).trans (f1 _ (inv_mem b) y)
  refine f2 ((Submodule.span_le (p := LinearMap.eqLocus (h.ev (g • x)).toLinearMap (h.ev x).toLinearMap)).2 ?_ (h.submodule_abs_mem_lem_50 o q))
  rintro _ ⟨y, t, rfl⟩
  exact k y fun a b => t (DistribMulAction.toModuleEnd ℂ h.H a) (DistribMulAction.toModuleEnd AlgebraicNumbers h.CoreArithmeticNs3162 a) (fun _ => rfl) (q a b)

theorem core_arithmetic_eq_lem_236 (x : T.X) (a b : h.CoreArithmeticNs3162) : ∃ θ : h.CoreArithmeticNs3162, (∃ P : T.R[X], aeval θ P = 0 ∧ (h.witt_subspace_eq_of_mvpoly_poly_lem_484 x : h.CoreArithmeticNs3162 →+* ℂ) (aeval θ P.derivative) ≠ 0) ∧
    a ∈ CoreArithmeticNs3500 (R := T.R) (h.witt_subspace_eq_of_mvpoly_poly_lem_484 x : h.CoreArithmeticNs3162 →+* ℂ) θ ∧ b ∈ CoreArithmeticNs3500 (R := T.R) (h.witt_subspace_eq_of_mvpoly_poly_lem_484 x : h.CoreArithmeticNs3162 →+* ℂ) θ := by
  classical
  have o : _ ∈ h.CoreArithmeticNs112 := ⟨m.Γ, m.op.1, {a, b}, le_rfl⟩
  obtain ⟨θ, t1, t2⟩ := h.gen o (h.witt_subspace_eq_of_mvpoly_poly_lem_484 x).toLinearMap fun g c n => by_contra fun k => n (inv_mem_iff.1
    (h.sum_exists_lem_6 o inf_le_left (inv_mem c) x fun v q => (h.schemes_curves_eq_lem_1672 g v.1 x).symm.trans (by_contra fun z => k ⟨v, fun a t => q a t.1, z⟩)))
  obtain ⟨P, -, p1, p2, core_arithmetic_ne_zero_lem_70, -, matrix_linear_le_lem_512⟩ := norm_le_lem_1096 (G := m.Γ) (θ := θ) (((h.abelian_heights_le_lem_94 θ).preimage Subtype.val_injective.injOn).subset
    fun _ ⟨g, e⟩ => ⟨g, congrArg Subtype.val e⟩)
  have mvpoly_poly_le_of_submodule_lem : ∀ N : h.CoreArithmeticNs3162[X], (∀ g : m.Γ, g • N = N) → ∃ N₀ : T.R[X], N₀.map (algebraMap _ _) = N := fun N n =>
    (lifts_iff_coeff_lifts _).2 fun i => h.matrix_linear_mem_lem_822 fun g => congrArg (coeff · i) (n g)
  obtain ⟨P, rfl⟩ := mvpoly_poly_le_of_submodule_lem P p1
  simp only [derivative_map, eval_map_algebraMap] at p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512
  have u := core_arithmetic_ne_zero_lem_70 ℂ (h.witt_subspace_eq_of_mvpoly_poly_lem_484 x : h.CoreArithmeticNs3162 →+* ℂ) fun g e => t1 g (t2 g e)
  have k : ∀ f ∈ ({a, b} : Finset h.CoreArithmeticNs3162), f ∈ CoreArithmeticNs3500 (R := T.R) (h.witt_subspace_eq_of_mvpoly_poly_lem_484 x : h.CoreArithmeticNs3162 →+* ℂ) θ := fun f c => by
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := matrix_linear_le_lem_512 f fun g e => Subgroup.mem_iInf.1 (t2 g (congrArg _ e)).2 ⟨f, c⟩
    obtain ⟨Q, rfl⟩ := mvpoly_poly_le_of_submodule_lem Q witt_subspace_eq_lem_336
    exact ⟨_, Q, u, core_arithmetic_exists_lem_182.symm.trans (eval_map_algebraMap _ _)⟩
  exact ⟨θ, ⟨P, p2, u⟩, k a (by simp), k b (by simp)⟩

end MatrixLinearNs1970
end PureShimura.MatrixLinearNs832.CoreArithmeticNs1276
