import Proofs.PolynomialRings.CombinatoricsGraphNs30AlgebraPolynomialRingsEqPart2
import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWittPart2
import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleLe70
import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubspaceEqPart3
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

noncomputable section
namespace Arithmetic2.WittSubspaceNs64
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V

def wittDef_102 {p : ℕ} {ι ζ φ S : Type} [CommRing S] (x : ArtinGaloisNs1088 p ι S) (Z : φ → ArtinGaloisNs1088 p ζ S)
    (β : φ → WittVector p S) : ArtinGaloisNs1088 p (ι ⊕ (φ × ζ ⊕ φ)) S :=
  Sum.elim x (Sum.elim (fun q => Z q.1 q.2) β)

variable {p : ℕ} [Fact p.Prime]

private theorem witt_coeff_iff_lem_8 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2

private theorem deriv_sum_eq_of_mvpoly_poly_lem_70 {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (abelianHeightsDef_36 c x P) =
      abelianHeightsDef_36 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (abelianHeightsDef_36 c x) =
      abelianHeightsDef_36 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [abelianHeightsDef_36]
    · intro v
      cases v <;> simp [abelianHeightsDef_36]
  exact RingHom.congr_fun h P

private theorem witt_eq_of_mvpoly_lem_48 {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (abelianHeightsDef_36 c x P) = WittVector.truncate n (abelianHeightsDef_36 c x' P) := by
  have e : (WittVector.truncate n).comp (abelianHeightsDef_36 c x) =
      (WittVector.truncate n).comp (abelianHeightsDef_36 c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [abelianHeightsDef_36]
    · intro v
      cases v <;> simp [abelianHeightsDef_36, h]
  exact RingHom.congr_fun e P

private theorem witt_eq_of_coeff_lem_24 {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (h_diff_on_diff_hyp_6 : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, h_diff_on_diff_hyp_6]

private theorem witt_mvpoly_poly_prop_lem {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]

private theorem witt_eq_of_mvpoly_lem_26 {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (c : γ → WittVector p K)
    (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (abelianHeightsDef_36 (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      abelianHeightsDef_36 (fun g => WittVector.map (algebraMap K C) (c g))
        (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [deriv_sum_eq_of_mvpoly_poly_lem_70]
  simp only [witt_mvpoly_poly_prop_lem]

private theorem coeff_eq_of_mvpoly_poly_lem_34 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : mvpolyPolyDef_1352 c x 0 a = abelianHeightsDef_36 c x (a.coeff 0) := by
  rw [mvpolyPolyDef_1352, Polynomial.eval₂_at_zero]

omit [Fact p.Prime] in
private theorem combinatorics_graph_eq_of_supp_zmod_lem_2 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    {z z' : ArtinGaloisNs1088 p ι S} (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : CoreArithmeticNs16 K dep) :
    ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : ConvexMeasureNs106 dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem witt_subspace_eq_lem_746 {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B]
    [Algebra K C] (dep : ι → ℕ) (f : B →ₐ[K] C) (z : ArtinGaloisNs1088 p ι B) (Q : CoreArithmeticNs16 K dep) :
    ev K dep (ArtinGaloisNs1088.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, ArtinGaloisNs1088.map, WittVector.map_coeff]

omit [Fact p.Prime] in
private theorem ideal_eq_lem_354 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    (z : ArtinGaloisNs1088 p ι S) (v : ConvexMeasureNs106 dep) : ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_1172 {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : CoreArithmeticNs16 K dep) :
    ev K dep (threeSiteGhzOrWittVar p dep K) Q = Q := by
  have h : (fun v : ConvexMeasureNs106 dep => (threeSiteGhzOrWittVar p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, v.2, ↓reduceDIte, Prod.mk.eta]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem witt_eq_of_mvpoly_lem_14 {γ ι : Type} (n : ℕ) (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    {S : Type} [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p ι S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (abelianHeightsDef_36 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) x : _ →+* S)
        (abelianHeightsDef_36
          (fun g => WittVector.map
            (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n)) (c g))
          (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) P)) := by
  rw [witt_eq_of_mvpoly_lem_26]
  apply witt_eq_of_mvpoly_lem_48
  intro l
  rw [witt_coeff_iff_lem_8]
  intro j hj
  simp only [threeSiteGhzOrWittVar, WittVector.map_coeff, WittVector.coeff_mk, hj, ↓reduceDIte,
    RingHom.coe_coe]
  exact (ideal_eq_lem_354 (K := MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

private theorem witt_eq_lem_138 {ι ζ φ A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (x : ArtinGaloisNs1088 p ι A) (Z : φ → ArtinGaloisNs1088 p ζ A) (β : φ → WittVector p A) :
    ArtinGaloisNs1088.map g (wittDef_102 x Z β) =
      wittDef_102 (ArtinGaloisNs1088.map g x) (fun f => ArtinGaloisNs1088.map g (Z f)) (fun f => WittVector.map g (β f)) := by
  funext l
  rcases l with l | (⟨f, i⟩ | f) <;> rfl

theorem WittCoeffWittStruct {γ σ ν ζ φ : Type} (ℬ : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (hW : ℬ.W = Polynomial.X)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S),
      (abelianHeightsDef_36 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g)) x ℬ.D).coeff 0 = 0) ∨
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra (MatrixLinearNs370.AlgClosureLoc6 p) Ω)
      (x₀ : ArtinGaloisNs1088 p (σ ⊕ ν) Ω) (Z₀ : φ → ArtinGaloisNs1088 p ζ Ω) (β₀ : φ → WittVector p Ω),
      Function.Injective (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) x₀) ∧
      (abelianHeightsDef_36 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω) (c g)) x₀ ℬ.D).coeff 0 ≠
        0 ∧
      (∀ f i, abelianHeightsDef_36 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω) (c g)) x₀ ℬ.D *
          Z₀ f i =
        mvpolyPolyDef_1352 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω) (c g)) x₀ 0
          (ℬ.z f i)) ∧
      (∀ f, abelianHeightsDef_36 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω) (c g)) x₀ ℬ.D *
          β₀ f =
        mvpolyPolyDef_1352 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω) (c g)) x₀ 0 (ℬ.β f)) ∧
      ∀ G : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : (σ ⊕ ν) ⊕ (φ × ζ ⊕ φ) => n),
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_102 x₀ Z₀ β₀) G = 0 →
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S]
          (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (Θ : WittVector p S) (Z : φ → ArtinGaloisNs1088 p ζ S) (β : φ → WittVector p S),
          let c' := fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g)
          (abelianHeightsDef_36 c' x ℬ.D).coeff 0 ≠ 0 → mvpolyPolyDef_1352 c' x Θ ℬ.W = 0 →
          (∀ f i, abelianHeightsDef_36 c' x ℬ.D * Z f i = mvpolyPolyDef_1352 c' x Θ (ℬ.z f i)) →
          (∀ f, abelianHeightsDef_36 c' x ℬ.D * β f = mvpolyPolyDef_1352 c' x Θ (ℬ.β f)) →
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_102 x Z β) G = 0 := by
  classical
  obtain ⟨matrix_linear_eq_lem_1834, hdU⟩ : ∃ d : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n),
      (abelianHeightsDef_36
        (fun g => WittVector.map
          (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ ⊕ ν => n)) (c g))
        (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (MatrixLinearNs370.AlgClosureLoc6 p)) ℬ.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S),
      (abelianHeightsDef_36 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g)) x ℬ.D).coeff 0 =
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) x matrix_linear_eq_lem_1834 := by
    intro S _ _ x
    rw [witt_coeff_iff_lem_8.1 (witt_eq_of_mvpoly_lem_14 n c x ℬ.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : matrix_linear_eq_lem_1834 = 0
  · left
    intro S _ _ _ x
    rw [hD0 S x, h0, map_zero]
  right
  have deriv_coeff_nat_deg_le_lem_6 := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away matrix_linear_eq_lem_1834) := IsLocalization.isDomain_localization deriv_coeff_nat_deg_le_lem_6
  have : CharP (Localization.Away matrix_linear_eq_lem_1834) p :=
    charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (Localization.Away matrix_linear_eq_lem_1834)).injective p
  let i₀ := IsScalarTower.toAlgHom (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ ⊕ ν => n)
    (Localization.Away matrix_linear_eq_lem_1834)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using
      IsLocalization.injective (Localization.Away matrix_linear_eq_lem_1834) deriv_coeff_nat_deg_le_lem_6
  let x₀ : ArtinGaloisNs1088 p (σ ⊕ ν) (Localization.Away matrix_linear_eq_lem_1834) :=
    ArtinGaloisNs1088.map (i₀ : _ →+* _) (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (MatrixLinearNs370.AlgClosureLoc6 p))
  let c₀ := fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (Localization.Away matrix_linear_eq_lem_1834)) (c g)
  have h_coeff_eq_hyp_26 : (abelianHeightsDef_36 c₀ x₀ ℬ.D).coeff 0 = i₀ matrix_linear_eq_lem_1834 := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (witt_eq_of_mvpoly_lem_26 i₀ c (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (MatrixLinearNs370.AlgClosureLoc6 p)) ℬ.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ matrix_linear_eq_lem_1834) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away matrix_linear_eq_lem_1834) matrix_linear_eq_lem_1834
  let u := WittVector.mkUnit (a := hu.unit) (A := abelianHeightsDef_36 c₀ x₀ ℬ.D)
    (by rw [h_coeff_eq_hyp_26, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away matrix_linear_eq_lem_1834)) = abelianHeightsDef_36 c₀ x₀ ℬ.D :=
    WittVector.coe_mkUnit _
  let Z₀ : φ → ArtinGaloisNs1088 p ζ (Localization.Away matrix_linear_eq_lem_1834) := fun f i =>
    ↑u⁻¹ * abelianHeightsDef_36 c₀ x₀ ((ℬ.z f i).coeff 0)
  let β₀ : φ → WittVector p (Localization.Away matrix_linear_eq_lem_1834) := fun f =>
    ↑u⁻¹ * abelianHeightsDef_36 c₀ x₀ ((ℬ.β f).coeff 0)
  have h_le_hyp_14048 : ∀ f i, abelianHeightsDef_36 c₀ x₀ ℬ.D * Z₀ f i = abelianHeightsDef_36 c₀ x₀ ((ℬ.z f i).coeff 0) := fun f i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : ∀ f, abelianHeightsDef_36 c₀ x₀ ℬ.D * β₀ f = abelianHeightsDef_36 c₀ x₀ ((ℬ.β f).coeff 0) := fun f => by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away matrix_linear_eq_lem_1834))
  let ι₀ : Localization.Away matrix_linear_eq_lem_1834 →+* Ω₀ := (algebraMap (FractionRing (Localization.Away matrix_linear_eq_lem_1834)) Ω₀).comp
    (algebraMap (Localization.Away matrix_linear_eq_lem_1834) (FractionRing (Localization.Away matrix_linear_eq_lem_1834)))
  have h_inj_hyp_350 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away matrix_linear_eq_lem_1834)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away matrix_linear_eq_lem_1834) (FractionRing (Localization.Away matrix_linear_eq_lem_1834)))
  let alg : Algebra (MatrixLinearNs370.AlgClosureLoc6 p) Ω₀ :=
    (ι₀.comp (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (Localization.Away matrix_linear_eq_lem_1834))).toAlgebra
  let j₀ : Localization.Away matrix_linear_eq_lem_1834 →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have prop_fld_236 : Function.Injective j₀ := h_inj_hyp_350
  have h_step_hyp_21550 : ∀ P, abelianHeightsDef_36 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω₀) (c g))
      (ArtinGaloisNs1088.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (abelianHeightsDef_36 c₀ x₀ P) :=
    fun P => (witt_eq_of_mvpoly_lem_26 j₀ c x₀ P).symm
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ Q, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) (ArtinGaloisNs1088.map (j₀ : _ →+* Ω₀) x₀) Q =
      j₀ (i₀ Q) := by
    intro Q
    rw [witt_subspace_eq_lem_746]
    change j₀ (ev _ _ (ArtinGaloisNs1088.map (i₀ : _ →+* _) (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (MatrixLinearNs370.AlgClosureLoc6 p))) Q) = _
    rw [witt_subspace_eq_lem_746, witt_subspace_eq_lem_1172]
  refine ⟨Ω₀, inferInstance, inferInstance, alg, ArtinGaloisNs1088.map (j₀ : _ →+* Ω₀) x₀,
    fun f => ArtinGaloisNs1088.map (j₀ : _ →+* Ω₀) (Z₀ f), fun f => WittVector.map (j₀ : _ →+* Ω₀) (β₀ f),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b hab => hi₀ (prop_fld_236 ((matrix_linear_eq_of_mvpoly_poly_lem_12 a).symm.trans (hab.trans (matrix_linear_eq_of_mvpoly_poly_lem_12 b))))
  · rw [h_step_hyp_21550, WittVector.map_coeff, h_coeff_eq_hyp_26]
    intro h
    exact hu.ne_zero (prop_fld_236 (h.trans (map_zero j₀).symm))
  · intro f i
    rw [coeff_eq_of_mvpoly_poly_lem_34, h_step_hyp_21550, h_step_hyp_21550, ← h_le_hyp_14048 f i, map_mul]
    rfl
  · intro f
    rw [coeff_eq_of_mvpoly_poly_lem_34, h_step_hyp_21550, h_step_hyp_21550, ← hβ₀ f, map_mul]
  intro G hG
  have hE : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_102 x₀ Z₀ β₀) G = 0 := by
    apply prop_fld_236
    rw [map_zero, ← witt_subspace_eq_lem_746, witt_eq_lem_138]
    exact hG
  intro S _ _ _ x Θ Z β
  dsimp only
  intro hD h_step_hyp_62342 IsConvexMeasureExistsPred82 hβ
  have hΘ : Θ = 0 := by rwa [hW, mvpolyPolyDef_1352, Polynomial.eval₂_X] at h_step_hyp_62342
  subst hΘ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
  let h_step_hyp_7158 := ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) x
  have hφ : h_step_hyp_7158 matrix_linear_eq_lem_1834 ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away matrix_linear_eq_lem_1834 →+* S :=
    IsLocalization.lift (M := Submonoid.powers matrix_linear_eq_lem_1834) (g := (h_step_hyp_7158 : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away matrix_linear_eq_lem_1834) a) = h_step_hyp_7158 a := fun a =>
    IsLocalization.lift_eq _ a
  have h_step_hyp_23174 : ∀ r, ψ (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (Localization.Away matrix_linear_eq_lem_1834) r) =
      algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ ⊕ ν => n),
      hψ]
    exact h_step_hyp_7158.commutes r
  let h_step_hyp_42402 : Localization.Away matrix_linear_eq_lem_1834 →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] S := { ψ with commutes' := h_step_hyp_23174 }
  have hx : ∀ l,
      WittVector.truncate n (x l) = WittVector.truncate n (ArtinGaloisNs1088.map (h_step_hyp_42402 : _ →+* S) x₀ l) := by
    intro l
    rw [witt_coeff_iff_lem_8]
    intro j hj
    have hu : (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [threeSiteGhzOrWittVar, hj]
    change _ = h_step_hyp_42402 (i₀ ((threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (ideal_eq_lem_354 (K := MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have h_mem_hyp_1764 : ∀ P, abelianHeightsDef_36 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g))
      (ArtinGaloisNs1088.map (h_step_hyp_42402 : _ →+* S) x₀) P = WittVector.map (h_step_hyp_42402 : _ →+* S) (abelianHeightsDef_36 c₀ x₀ P) :=
    fun P => (witt_eq_of_mvpoly_lem_26 h_step_hyp_42402 c x₀ P).symm
  have matrix_linear_mem_lem_1702 : ∀ P, WittVector.truncate n
      (abelianHeightsDef_36 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (h_step_hyp_42402 : _ →+* S) (abelianHeightsDef_36 c₀ x₀ P)) := by
    intro P
    rw [← h_mem_hyp_1764]
    exact witt_eq_of_mvpoly_lem_48 n _ hx P
  have hZS : ∀ f i, WittVector.truncate n (Z f i) =
      WittVector.truncate n (WittVector.map (h_step_hyp_42402 : _ →+* S) (Z₀ f i)) := by
    intro f i
    have h' : WittVector.map (h_step_hyp_42402 : _ →+* S) (abelianHeightsDef_36 c₀ x₀ ℬ.D) *
        WittVector.map (h_step_hyp_42402 : _ →+* S) (Z₀ f i) =
        WittVector.map (h_step_hyp_42402 : _ →+* S) (abelianHeightsDef_36 c₀ x₀ ((ℬ.z f i).coeff 0)) := by
      rw [← map_mul, h_le_hyp_14048 f i]
    exact witt_eq_of_coeff_lem_24 n hD (matrix_linear_mem_lem_1702 ℬ.D) (matrix_linear_mem_lem_1702 _) ((IsConvexMeasureExistsPred82 f i).trans (coeff_eq_of_mvpoly_poly_lem_34 _ _ _)) h'
  have h_eq_hyp_2298 : ∀ f, WittVector.truncate n (β f) =
      WittVector.truncate n (WittVector.map (h_step_hyp_42402 : _ →+* S) (β₀ f)) := by
    intro f
    have h' : WittVector.map (h_step_hyp_42402 : _ →+* S) (abelianHeightsDef_36 c₀ x₀ ℬ.D) *
        WittVector.map (h_step_hyp_42402 : _ →+* S) (β₀ f) =
        WittVector.map (h_step_hyp_42402 : _ →+* S) (abelianHeightsDef_36 c₀ x₀ ((ℬ.β f).coeff 0)) := by
      rw [← map_mul, hβ₀ f]
    exact witt_eq_of_coeff_lem_24 n hD (matrix_linear_mem_lem_1702 ℬ.D) (matrix_linear_mem_lem_1702 _) ((hβ f).trans (coeff_eq_of_mvpoly_poly_lem_34 _ _ _)) h'
  have e := congrArg h_step_hyp_42402 hE
  rw [map_zero, ← witt_subspace_eq_lem_746, witt_eq_lem_138] at e
  rw [← e]
  refine combinatorics_graph_eq_of_supp_zmod_lem_2 (K := MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l j hj => ?_) G
  rcases l with l | (⟨f, i⟩ | f)
  · exact witt_coeff_iff_lem_8.1 (hx l) j hj
  · exact witt_coeff_iff_lem_8.1 (hZS f i) j hj
  · exact witt_coeff_iff_lem_8.1 (h_eq_hyp_2298 f) j hj

end Arithmetic2.WittSubspaceNs64
