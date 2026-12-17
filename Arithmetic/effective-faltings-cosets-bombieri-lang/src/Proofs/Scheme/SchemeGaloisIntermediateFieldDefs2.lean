import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq6
import Proofs.Scheme.SchemeGaloisIntermediateFieldEq2
import Proofs.Scheme.SchemeMvpolyIdealEq5
import Proofs.MvPolynomial.MvpolyMatrixRingHom27

section

open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210.AuxNs446

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediateFieldDef_80}
  {e : auxDef_6726 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (auxDef_5114 (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × auxDef_5114 (Fin g))}

structure AuxNs1818 (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g →
    ℂ))
    (K : AddSubgroup (auxDef_5114 (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × auxDef_5114 (Fin g))) :
      Prop where
  sg : AuxNs628 Ω
  aux_sym_5846 : submoduleComplexDef_20 Λ
  le : K ≤ auxDef_12532 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ auxDef_12532 g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  aux_sym_5811 : ∀ x, ∃ q : (Fin g → ℂ) → auxDef_246 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (auxDef_6720 4 Ω a b)) = c • q z

def matrixComplexDerivDef_3 (Ω : Matrix (Fin g) (Fin g) ℂ) (j : auxDef_5114 (Fin g) →+ A)
    (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → auxDef_246 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → matrixComplexDef_131 Ω a' = z → ∃ c : ℂ,
      (fun b => σ (auxDef_6720 4 Ω a b)) = c • q z

structure AuxNs3308 (Ω : Matrix (Fin g) (Fin g) ℂ) (j : auxDef_5114 (Fin g) →+ A)
    (φ : ringHomSubgroupDef_2 (e '' M) →* Module.End ℤ A) : Prop where
  sg : AuxNs628 Ω
  ker : j.ker ≤ auxDef_12532 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ auxDef_12532 g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset auxDef_6726, ∀ σ : ringHomSubgroupDef_2 (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  aux_sym_5811 : ∀ σ, matrixComplexDerivDef_3 Ω j σ.1 (φ σ)

structure FinsetStruct6 {n : Type} [Fintype n] [DecidableEq n] (E : ℚ →
    auxDef_6726) (θ : auxDef_12653 n → auxDef_6726)
    (Φ : auxDef_8156 M →* AddMonoid.End (auxDef_12653 n ⧸ auxDef_6338 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, linearMapDef_105 E θ g.1 N U ∧ ∀ a : auxDef_12653 n,
    N • a ∈ auxDef_6338 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset auxDef_6726, ∀ g : auxDef_8156 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end aux_sym_4781.AuxNs5210.AuxNs446

end

section

section
open aux_sym_4781.AuxNs6036
namespace aux_sym_4781.AuxNs5210.AuxNs446

open Filter Topology CategoryTheory AlgebraicGeometry aux_sym_4781.AuxNs6036.Complex MonObj Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem submodule_complex_le_of_ring_hom_lem {F : Type} [Field F] {n : ℕ} {A : AuxNs4790 F}
    (C : AuxNs4495 A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ AuxNs5425 A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left,
        W)),
        ⊤ ≤ (u z).schemeRingHomDef ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).schemeRingHomDef ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => aux_sym_3936 (u x).schemeRingHomDef W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, aux_sym_5086⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = AuxNs6036.Complex.algHomDef_170 o ≫ C.θ := by
    rw [aux_sym_5086, AuxNs6036.Complex.eq_of_alg_hom_lem_6, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := mvpoly_alg_hom_eq_lem_49 (n := n) o
  have aux_sym_3389 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have aux_sym_8407 : e₀.symm 0 = o := by rw [← aux_sym_3389, e₀.left_inv a1]
  obtain ⟨e, e1, e2, aux_sym_7858⟩ :
    ∃ e : OpenPartialHomeomorph (AuxNs6036.Complex.schemeDef_53 F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (AuxNs6036.Complex.algHomDef_170 w ≫ C.θ) = e₀ w) ∧ ∀ x,
        e.symm x = AuxNs6036.Complex.algHomDef_170 (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (AuxNs6036.Complex.alg_hom_complex_of_scheme_lem C.θ),
      ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (AuxNs6036.Complex.alg_hom_complex_of_scheme_lem
        C.θ), fun _ => rfl⟩
  have aux_sym_5420 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : AuxNs6036.Complex.schemeDef_53 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ),
        (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      AuxNs6036.Complex.algHomDef_170 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x =>
        e (AuxNs6036.Complex.algHomDef_170 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z aux_sym_5944 h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      AuxNs6036.Complex.alg_hom_complex_ne_zero_of_scheme_lem C.θ h
      (congrArg AuxNs6036.Complex.schemeDef_245 (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l =>
      ((((aux_sym_5944 (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div
        ((aux_sym_5944 f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S
        (.X l))))).congr ?_
    filter_upwards [(aux_sym_5944 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : ComplexAnalyticStruct e := ⟨e1, by rw [ho, e2, aux_sym_3389], by
    simp only [aux_sym_7858, AuxNs6036.Complex.of_alg_hom_complex_lem_16]
    refine aux_sym_5420 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← AuxNs6036.Complex.of_alg_hom_complex_lem_16, Prod.fst_zero, Prod.snd_zero, aux_sym_8407, ← ho,
          _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := AuxNs6036.Complex.complex_compact_lem_2 (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := AuxNs6036.Complex.complex_deriv_ne_zero_lem_2 A
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, ⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩, -⟩ := submodule_complex_eq_zero_of_compact_lem_2 hc hd
  have aux_sym_6987 : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [aux_sym_5555]; exact (a3 a).differentiableAt)
      aux_sym_3657.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ AuxNs6036.Complex.schemeDef_245 (u z).toMul ⁻¹ᵁ W →
        (∀ᶠ x in 𝓝 z, ⊤ ≤ AuxNs6036.Complex.schemeDef_245 (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x =>
          aux_sym_3936 (AuxNs6036.Complex.schemeDef_245 (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := AuxNs6036.Complex.scheme_alg_hom_eq_lem_4 (u z).toMul
    have aux_sym_5830 : ∀ᶠ x in 𝓝 0, AuxNs6036.Complex.schemeDef_245 (u (z + x)).toMul = Affine.schemeRingHomDef_7
      (productMap w (e₀.symm (k x))).toRingHom ≫
        AuxNs6036.Complex.schemeDef_245 ((AuxNs6036.Complex.algHomDef_170 includeLeft ≫ κ) *
          (AuxNs6036.Complex.algHomDef_170 includeRight ≫ C.θ)) := aux_sym_5336.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, aux_sym_7858, AuxNs6036.Complex.of_alg_hom_complex_lem_16]; rfl
    obtain ⟨aux_sym_1323, aux_sym_1492⟩ :=
      complex_deriv_le_of_scheme_lem (V := W) (Z := fun x =>
      (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (aux_sym_6987 b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← aux_sym_5830.self_of_nhds, add_zero]; exact hz) s
    have aux_sym_3795 : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(aux_sym_3795.eventually (aux_sym_5830.and aux_sym_1323)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ aux_sym_1492)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((aux_sym_3795.eventually aux_sym_5830).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (aux_sym_3936 · W s) hx
  exact ⟨u, u1, aux_sym_8753, aux_sym_10939, key⟩

end aux_sym_4781.AuxNs5210.AuxNs446

end

section
open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5197
namespace aux_sym_4781.AuxNs5210.AuxNs446

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediateFieldDef_80}
  {e : auxDef_6726 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (auxDef_5114 (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × auxDef_5114 (Fin g))}

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj in
theorem exists_of_ring_hom_lem_2 {F k G J : Type} [Field F] [Field k] [IsAlgClosed k]
    [CharZero k] (i : F →+* k)
    (hi : ∀ z : k, IsAlgebraic i.fieldRange z) [Finite J] [AddCommGroup G] {x : G → J → k}
    (h : MvpolyEvalStruct3 x) (ρ : ringHomSubgroupDef_2 (Set.range i) → G →+ G)
    (hρ : ∀ g a, ∃ c : k, (fun j => g.1 (x a j)) = c • x (ρ g a)) (law : ringHomDef_39
      (RingHom.id k) x) :
    ∃ (A : AuxNs4790 F) (c : AuxNs1505 A.X J) (Θ : AuxNs5425 A i ≃+ G), ∀ P,
      c.AuxNs3792 P.schemeRingHomDef (x (Θ P)) := by
  let _ := i.toAlgebra
  have : CharZero F := i.charZero
  have : Algebra.IsAlgebraic F k := ⟨fun z => (hi z).ringHom_of_comp_eq
    i.rangeRestrictFieldEquiv.symm (RingHom.id k) (RingEquiv.injective _) (RingHom.ext fun y =>
      congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply y))⟩
  have : IsAlgClosure F k := ⟨inferInstance, this⟩
  have : IsGalois F k := IsAlgClosure.isGalois F k
  let f : (k ≃ₐ[F] k) → ringHomSubgroupDef_2 (Set.range i) := fun g => ⟨g.toRingEquiv, by
    rintro _ ⟨y, rfl⟩
    exact g.commutes y⟩
  have aux_sym_10448 : ∀ g a, ∃ u : k, u ≠ 0 ∧ (fun j => g.1 (x a j)) = u • x (ρ g a) :=
    fun g a => (hρ g a).imp fun u hu => ⟨fun z => h.ne a (funext fun j => by
      simpa [z] using congrFun hu j), hu⟩
  have aux_sym_1850 : ∀ (g : k ≃ₐ[F] k) a, ρ (f g) (ρ (f g.symm) a) = a := fun g a => by
    obtain ⟨u, -, hu⟩ := aux_sym_10448 (f g.symm) a
    obtain ⟨v, -, aux_sym_6589⟩ := aux_sym_10448 (f g) (ρ (f g.symm) a)
    refine (h.inj _ _ (g u * v) (funext fun j => ?_)).symm
    have := congrArg g (congrFun hu j)
    rw [Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [mul_smul, ← aux_sym_6589]
    exact (g.apply_symm_apply _).symm.trans this
  have aux_sym_8367 : ∀ (g : k ≃ₐ[F] k) a, ∃ u : k, u ≠ 0 ∧ (fun j => g (x (ρ (f g.symm) a) j)) = u • x a :=
    fun g a => by
      have := aux_sym_10448 (f g) (ρ (f g.symm) a)
      rwa [aux_sym_1850] at this
  obtain ⟨X, _, _, c, θ, h₁, -⟩ :=
    scheme_mvpoly_iff_lem (k := F) h fun g a => ⟨_, hρ (f g) a⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := of_scheme_lem_383 X X
  obtain ⟨_, _⟩ := of_scheme_lem_383 (X ⊗ X) X
  have aux_sym_6281 : ∀ (T : Over (Spec (.of F))) [LocallyOfFiniteType T.hom],
      schemeDef_22 ((·.left) '' (Set.univ : Set (schemeRingHomDef_17 i ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact of_scheme_ring_hom_lem_5 _ T
  have aux_sym_11000 := alg_hom_of_galois_ring_hom_lem_2 (k := F) law fun g a =>
    ⟨(ρ (f g.symm) a.1, ρ (f g.symm) a.2), fun j => by
    fin_cases j
    · exact aux_sym_8367 g a.1
    · exact aux_sym_8367 g a.2, by
    simpa only [← map_sub] using (aux_sym_8367 g (a.1 - a.2)).imp fun _ h => h.2⟩
  obtain ⟨s, hs⟩ := aux_eq_lem_8893 c (aux_sym_6281 (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (le_of_scheme_lem_74 h₁ ![fst X X, snd X X] aux_sym_11000 P.1).imp fun _ a => a.imp fun _ b =>
        ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝟙_ (Over (Spec (.of F))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
    choose y hy using fun l =>
      IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F)
      (x 0 l / x 0 j)).2 fun g => by
        obtain ⟨u, u0, hu⟩ := aux_sym_10448 (f g) 0
        rw [map_div₀]
        rw [map_zero] at hu
        exact (congrArg₂ (· / ·) (congrFun hu l) (congrFun hu j)).trans (mul_div_mul_left _ _ u0))
    have a := h₁ (θ.symm 0)
    rw [Equiv.apply_symm_apply] at a
    obtain ⟨Q, -, hQ⟩ :=
      AuxNs1505.AuxNs3792.aux_sym_188 c (RingHom.id F) (algebraMap F k) (P := θ.symm 0)
      (x := y) (a.iff_of_scheme_lem_14.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
        simp [hy, div_eq_inv_mul, Units.smul_def]⟩)
    have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
    refine ⟨Over.homMk Q.left w, ?_⟩
    rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
      Equiv.apply_symm_apply]
  obtain ⟨grp, hg⟩ := aux_eq_lem_4241 θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => aux_eq_lem_5402 (aux_sym_6281 X) fun P _ => e P) fun f g e =>
      aux_eq_lem_5402 (aux_sym_6281 _) fun P _ => e P
  exact ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨Additive.toMul.trans θ, hg⟩, h₁⟩

open MvPolynomial in
theorem ring_hom_complex_eq_of_norm_lem_2 {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    [Fintype J] {Λ : AddSubgroup E} {X : E → J → ℂ} (h : AuxNs6490 (RingHom.id ℂ) Λ X) :
    ∃ (A : AuxNs4790 ℂ) (c : AuxNs1505 A.X J) (u : E →+ AuxNs5425 A (RingHom.id ℂ)),
      Function.Surjective u ∧
      u.ker = Λ ∧ ∀ z, c.AuxNs3792 (u z).schemeRingHomDef (X z) := by
  have o : ∀ z : E, ∃ c : ℂ, c ≠ 0 ∧ X z = c • X (z : E ⧸ Λ).out := fun z =>
    ((h.inj _ _).2 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm)).imp
      fun c e => ⟨fun k => h.ne z (by simp [e, k]), e⟩
  have v : ∀ p : MvPolynomial J ℂ, (∀ (a : E ⧸ Λ) (c : ℂ), eval (c • X a.out) p = 0) →
      ∀ z (c : ℂ), eval (c • X z) p = 0 := fun p k z c => by
    obtain ⟨d, -, e⟩ := o z
    rw [e, smul_smul, k]
  obtain ⟨A, c, Θ, k⟩ :=
    exists_of_ring_hom_lem_2 (G := E ⧸ Λ) (x := fun a => X a.out) (RingHom.id ℂ)
    (fun z => isAlgebraic_algebraMap (⟨z, z, rfl⟩ : (RingHom.id ℂ).fieldRange))
    ⟨fun _ => h.ne _, fun a b c e => by
      rw [← a.out_eq', ← b.out_eq']
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨c, e⟩), fun y hy H => by
      obtain ⟨z, c, e⟩ := h.complex_eq_of_mvpoly_eval_lem_5 hy fun p d hp k => H p fun a c =>
        (eval_eq_of_mvpoly_ring_hom_lem_36 hp (RingHom.id ℂ) c _).trans (by rw [k, mul_zero])
      obtain ⟨d, -, e'⟩ := o z
      exact ⟨z, c * d, by rw [e, mul_smul, ← e']⟩, fun p q H => by
      by_contra! k
      obtain ⟨⟨a, c, aux_sym_5336⟩, b, d, aux_sym_5555⟩ := k
      obtain ⟨z, -, c, -, -, e⟩ := h.complex_eval_ne_zero_of_mvpoly_lem_4 ⟨_, c, aux_sym_5336⟩ ⟨_, d, aux_sym_5555⟩
      exact e (v _ H z c)⟩ (fun _ => AddMonoidHom.id _)
    (fun g a => ⟨1, funext fun j => (g.2 _ ⟨_, rfl⟩).trans (one_mul _).symm⟩) fun a₀ => by
      obtain ⟨p, d, p1, p2, aux_sym_838⟩ := h.aux_sym_8186 (J := Fin 2) (.proj 0 - .proj 1)
        (fun z k => sub_mem (k 0) (k 1)) fun j => (![a₀.1, a₀.2] j).out
      refine ⟨p, d, p1, p2, fun a => ?_⟩
      obtain ⟨c, e⟩ := aux_sym_838 fun j => (![a.1, a.2] j).out
      obtain ⟨c', -, e'⟩ := o (a.1.out - a.2.out)
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at e'
      exact ⟨c * c', e.trans (by rw [mul_smul, ← e']; rfl)⟩
  refine ⟨A, c, Θ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' Λ),
    Θ.symm.surjective.comp (QuotientAddGroup.mk'_surjective Λ), AddSubgroup.ext fun z =>
      Θ.symm.map_eq_zero_iff.trans (QuotientAddGroup.eq_zero_iff z), fun z => ?_⟩
  obtain ⟨d, d0, e⟩ := o z
  have := k (Θ.symm z)
  rw [Θ.apply_symm_apply] at this
  exact this.iff_of_scheme_lem_14.2 ⟨Units.mk0 d d0, e⟩

theorem aux_lem_2152 (h : AuxNs628 Ω) (k : ∀ a, matrixComplexDef_131 Ω a ∈ Λ ↔
    a ∈ auxDef_12532 g) : submoduleComplexDef_20 Λ := by
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  rw [← hP] at k
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, top_unique ?_⟩
  · refine isOpen_induced_iff.2 ⟨{z | ‖P.symm z‖ < 1}, isOpen_lt (by fun_prop) continuous_const,
      Set.ext fun ⟨z, hz⟩ => ⟨fun e => ?_, fun e => by
        simp [show z = 0 from congrArg Subtype.val e]⟩⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨l, rfl⟩ := aux_sym_10967.1 ((k a).1 hz)
    have e' : ‖aux_sym_1429 l‖ < 1 := by simpa using e
    have z : ∀ n : ℤ, ‖(n : ℝ)‖ < 1 → (n : ℝ) = 0 := fun n c => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at c
      simp [c]
    exact Subtype.ext (P.map_eq_zero_iff.2 (Prod.ext
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e'))
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e'))))
  · rw [← (((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).map P.toLinearEquiv).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i | i, rfl⟩ <;> refine (k _).2 (aux_sym_10967.2 ?_)
    · exact ⟨(Pi.single i 1, 0), by ext j <;> simp [aux_sym_1429, Pi.single_apply]⟩
    · exact ⟨(0, Pi.single i 1), by ext j <;> simp [aux_sym_1429, Pi.single_apply]⟩

open CategoryTheory in
theorem exists_of_complex_lem_29 (h : AuxNs628 Ω) (σ : RingAut ℂ) :
    ∃ Λ G, AuxNs1818 Ω σ Λ (auxDef_12532 g) G := by
  obtain ⟨Λ, k, aux_sym_4982⟩ := ring_hom_complex_iff_lem_11 h
  obtain ⟨A, c, u₀, u1, rfl, aux_sym_10939⟩ := ring_hom_complex_eq_of_norm_lem_2 aux_sym_4982
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  obtain ⟨n, ⟨C⟩⟩ := aux_lem_10964 A
  obtain ⟨u, hu, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := submodule_complex_le_of_ring_hom_lem C (σ : ℂ →+* ℂ)
  let m := AuxNs5425.ringHomDef_94 A (i := RingHom.id ℂ) (σ : ℂ →+* ℂ) rfl
  have m1 : Function.Injective m := injective_of_ring_hom_lem_10 A _ rfl
  have aux_sym_1112 : Function.Surjective m := fun Q =>
    ⟨AuxNs5425.ringHomDef_94 A (σ.symm : ℂ →+* ℂ) (RingHom.ext σ.symm_apply_apply) Q,
      AuxNs5425.ext (by
      change schemeRingHomDef_28 _ ≫ schemeRingHomDef_28 _ ≫ Q.schemeRingHomDef = Q.schemeRingHomDef
      rw [← CategoryTheory.Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
        ← CommRingCat.ofHom_comp, RingEquiv.comp_symm, CommRingCat.ofHom_id,
        AlgebraicGeometry.Spec.map_id, CategoryTheory.Category.id_comp])⟩
  have km : (m.comp u₀).ker = u₀.ker := AddSubgroup.ext fun z => map_eq_zero_iff m m1
  obtain rfl : n = g := by
    have a := (card_eq_of_submodule_complex_lem_3 hu aux_sym_5336 aux_sym_5555 two_ne_zero).2
    have b := (card_eq_of_submodule_complex_lem_3 (u := m.comp u₀) (aux_sym_1112.comp u1)
      (km ▸ (aux_lem_2152 h k).1)
      (km ▸ (aux_lem_2152 h k).2) two_ne_zero).2
    have := Nat.pow_right_injective le_rfl (a.symm.trans b)
    simpa using this
  let ψ := (m.comp u₀).comp (P : auxDef_5114 (Fin n) →+ Fin n → ℂ)
  refine ⟨u.ker, (u.comp (.fst _ _)).eqLocus (ψ.comp (.snd _ _)), h, ⟨aux_sym_5336, aux_sym_5555⟩,
    ⟨le_rfl, 1, one_ne_zero, fun l hl => by rwa [one_smul]⟩,
    fun z => (((aux_sym_1112.comp u1).comp P.surjective) (u z)).imp fun _ => Eq.symm, fun a => hu (ψ a),
    fun z => ?_, fun a => ?_, fun x => ?_⟩
  · exact ⟨fun e => Eq.trans e ψ.map_zero, fun e => Eq.trans e ψ.map_zero.symm⟩
  · rw [← k, ← km, ← hP]
    exact ⟨fun e => Eq.trans (Eq.symm e) u.map_zero, fun e => u.map_zero.trans (Eq.symm e)⟩
  obtain ⟨y, j, hj, -⟩ := c.aux_lem_29750 (u x).schemeRingHomDef
  refine ⟨fun z b => aux_sym_3936 (u z).schemeRingHomDef (c.U j) (c.t j b), ?_⟩
  filter_upwards [(aux_sym_3657 x _ (c.t j j) hj).1] with z hz
  refine ⟨differentiableAt_pi.2 fun b => (aux_sym_3657 z _ (c.t j b) hz).2, fun a e => ?_⟩
  have e' : (u z).schemeRingHomDef = schemeRingHomDef_28 (σ : ℂ →+* ℂ) ≫ (u₀ (P a)).schemeRingHomDef :=
    congrArg AuxNs5425.schemeRingHomDef e
  have := (e' ▸ (aux_sym_10939 (P a)).map c (σ : ℂ →+* ℂ)).aux_sym_7565 c j
  rw [h.aux_eq_lem_5758, ← hP]
  generalize complexExpDef_7 _ = t
  refine ⟨σ t * σ (matrixComplexDef_132 4 Ω (P a) j), funext fun b => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (this.2 (this.1.1 hz) b)

end aux_sym_4781.AuxNs5210.AuxNs446

end

end
