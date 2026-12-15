import Proofs.AbelianHeights.FieldCaseSmooth2
import Proofs.CoreArithmetic.DCoreArithmeticStruct316

noncomputable section

open MvPolynomial NumberField SmoothHypersurfaces ProjectiveVarieties.SmoothCase ProjectiveVarieties.FieldCase

namespace ProjectiveVarieties.F

def Hom {N : ℕ} {A : Type} [CommRing A] (I : Ideal (CombinatoricsGraphNs8 N A)) : Prop := ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I

def ArtinGaloisSpreadNs4 {N : ℕ} {A : Type} [CommRing A] (I P : Ideal (CombinatoricsGraphNs8 N A)) : Prop := P.IsPrime ∧ Hom P ∧ I ≤ P ∧ (∃ l, X l ∉ P) ∧
  ∃ (e : ℕ) (a : Fin N → CombinatoricsGraphNs8 N A), ∀ l, (a l).IsHomogeneous e ∧ X l ^ e - a l ∈ P ∧ ∀ f ∈ P, IsSaturated I (a l * f)

def IsIdealPropPred12 (Q : ∀ (N _n : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : O) (_ : Ideal (CombinatoricsGraphNs8 N K))
    (_ : Ideal (CombinatoricsGraphNs8 N O)), Prop) : Prop := ∀ (N n : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (π : O)
  (I : Ideal (CombinatoricsGraphNs8 N K)), IsDiscreteValuationRing O → Irreducible π → IsSmooth n I → IsAbsExistsPred10 I = I → Hom I →
    FieldCase.Smooth2 n (I.comap (map O.subtype)) → Q N n K O π I (I.comap (map O.subtype))

def IsIdealExistsPred64 : Prop := ∀ (N : ℕ) (k : Type) [Field k] (I : Ideal (CombinatoricsGraphNs8 N k)), Hom I → ∃ e, IsIdealExistsPred80 e I

def IsPolynomialRingsEqPred1696 : Prop := IsIdealPropPred12 fun N n _ _ O _ _ J => ∀ (q : ℕ) (G : Fin q → CombinatoricsGraphNs8 N O), gen G = J →
  IdealStruct78 (N - (n + 1)) G

def MatrixLinearNs30 : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [IsAlgClosed k] [Fintype J] (G : J → CombinatoricsGraphNs8 N k) (x : Fin N → k),
  Hom (gen G) → IdealStruct78 c G → ArtinGaloisNs2186 (gen G) (RingHom.id k) x → ∃ P, ArtinGaloisSpreadNs4 (gen G) P

def IsMvpolyPolyIdealExistsPred178 : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → CombinatoricsGraphNs8 N k) (κ : Fin c → Fin N) (P : Ideal (CombinatoricsGraphNs8 N k)),
  P.IsPrime → gen G ≤ P → mvpolyPolyMvpolyDef G id κ ∉ P → (∀ f ∈ P, ∃ h ∉ P, h * f ∈ gen G) →
    ∀ f : MvPolynomial {i // i ∉ Set.range κ} k, rename Subtype.val f ∈ P → f = 0

def IsIdealExistsPred82 : Prop := IsIdealPropPred12 fun N _ _ _ O π _ J => ∀ P, ArtinGaloisSpreadNs4 (J ⊔ Ideal.span {C π}) P → ∀ m, ∃ j₀, ∀ (f h : CombinatoricsGraphNs8 N O) (j : ℕ),
  f.IsHomogeneous m → f ∉ J ⊔ Ideal.span {C π} → h ∉ P → h * f ∈ J ⊔ Ideal.span {C π ^ j} → j ≤ j₀

def FixedDegree : Prop := IsIdealPropPred12 fun _ _ _ _ _ π _ J => ∀ P, ArtinGaloisSpreadNs4 (J ⊔ Ideal.span {C π}) P → P = IsAbsExistsPred10 (J ⊔ Ideal.span {C π})

def IsIdealPrimeEqPred2 : Prop := ∀ (N : ℕ) (k k₀ k₁ : Type) [Field k] [Field k₀] [IsAlgClosed k₀] [Field k₁] (φ₀ : k →+* k₀)
  (φ₁ : k →+* k₁) (I : Ideal (CombinatoricsGraphNs8 N k)), (I.map (map φ₀)).IsPrime → (I.map (map φ₁)).IsPrime

def IsMvpolyPolyAbsNeZeroPred : Prop := IsIdealPropPred12 fun _ _ K _ O _ _ J => ∀ [NumberField K] (k : Type) [Field k] (φ : O →+* k),
  (IsAbsExistsPred10 (J.map (map φ))).IsPrime

def IsSumIdealExistsPred {N : ℕ} {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (CombinatoricsGraphNs8 N K)) (g : GL (Fin N) K) : Prop :=
  (∀ i j, g.val i j ∈ O) ∧ ∀ i l, ∃ (e : ℕ) (f : CombinatoricsGraphNs8 N O), f.IsHomogeneous (e + 1) ∧
    X l ^ e * ∑ j, C ((g⁻¹).val i j) * X j - map O.subtype f ∈ I

def HeightTransfer : Prop := IsIdealPropPred12 fun _ n _ _ O _ I _ => ∀ g, IsSumIdealExistsPred O I g → FieldCase.Smooth2 n ((move g I).comap (map O.subtype))

def IsArtinGaloisLePred : Prop := IsIdealPropPred12 fun N _ _ _ O π I J => (IsAbsExistsPred10 (J ⊔ Ideal.span {C π})).IsPrime → ∃ g, IsSumIdealExistsPred O I g ∧
  ∀ l : Fin N → O, IsSaturated ((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}) (∑ i, C (l i) * X i) → ∀ i, π ∣ l i

def PolynomialRingsNs1922 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S) (I : Ideal (CombinatoricsGraphNs8 N K)), IsSmooth n I →
  (∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) → GoodOutside n S I →
    ∀ v ∉ S, IsMvpolyPolyExistsPred292 n (v.valuation K).valuationSubring I

structure PolynomialRingsStruct168 : Prop extends CoreArithmeticNs14 where
  witt_subspace_eq_of_mvpoly_poly_lem_350 : W.CoreArithmeticNs134
  val_fld_2120 : W.IsIdealPrimeIffPred
  proper : D.IsPolynomialRingsPropPred2
  summand : D.IsIdealSubmoduleCardIffPred

structure PolynomialRingsStruct462 : Prop where
  val_fld_3142 : PolynomialRingsStruct168 → IsIdealExistsPred64
  val_fld_2366 : PolynomialRingsStruct168 → IsPolynomialRingsEqPred1696
  split : PolynomialRingsStruct168 → MatrixLinearNs30
  val_fld_4886 : PolynomialRingsStruct168 → IsMvpolyPolyIdealExistsPred178
  val_fld_2622 : PolynomialRingsStruct168 → IsPolynomialRingsEqPred1696 → IsMvpolyPolyIdealExistsPred178 → IsIdealExistsPred82
  tac_step_30 : PolynomialRingsStruct168 → IsIdealExistsPred64 → IsIdealExistsPred82 → FixedDegree
  val_fld_910 : PolynomialRingsStruct168 → IsIdealPrimeEqPred2
  connected : PolynomialRingsStruct168 → IsPolynomialRingsEqPred1696 → MatrixLinearNs30 → FixedDegree → IsIdealPrimeEqPred2 → IsMvpolyPolyAbsNeZeroPred
  transfer : PolynomialRingsStruct168 → HeightTransfer
  maximal : PolynomialRingsStruct168 → IsIdealExistsPred82 → IsArtinGaloisLePred
  natural : PolynomialRingsStruct168 → IsMvpolyPolyAbsNeZeroPred → HeightTransfer → IsArtinGaloisLePred → PolynomialRingsNs1922

theorem polynomial_rings_eq_lem_2064 (o : PolynomialRingsStruct168) (q : PolynomialRingsStruct462) : PolynomialRingsNs1922 :=
  have h_eq_hyp_588 := q.val_fld_3142 o
  have h_eq_hyp_6788 := q.val_fld_2366 o
  have h_eq_hyp_244 := q.split o
  have h_eq_hyp_1264 := q.val_fld_4886 o
  have h_eq_hyp_6622 := q.val_fld_2622 o h_eq_hyp_6788 h_eq_hyp_1264
  have h_eq_hyp_544 := q.tac_step_30 o h_eq_hyp_588 h_eq_hyp_6622
  have h_eq_hyp_5958 := q.val_fld_910 o
  have h_eq_hyp_2882 := q.connected o h_eq_hyp_6788 h_eq_hyp_244 h_eq_hyp_544 h_eq_hyp_5958
  have h_step_hyp_35382 := q.transfer o
  have h_eq_hyp_6130 := q.maximal o h_eq_hyp_6622
  have h_eq_hyp_7548 := q.natural o h_eq_hyp_2882 h_step_hyp_35382 h_eq_hyp_6130
  h_eq_hyp_7548

theorem polynomial_rings_prop_lem_1880 (l : W.CoreArithmeticNs134) (h : PolynomialRingsNs1922) {a b : ℕ} {c : ℕ → ℕ → ℕ → ℕ} (w : SmoothCase.ConvexMeasureNs78 a b c) :
    FieldCase.ConvexMeasureNs78 a b c := fun N n d K _ _ S =>
  (w N n d K S).imp fun _ t => ⟨t.1, t.2.1, fun I m ln g => t.2.2 I m ln (h N n d K S I ((l N n K I).1 d a b m).1 m.cut g)⟩

theorem matrix_linear_prop_lem_2180 (l : W.CoreArithmeticNs134) (h : PolynomialRingsNs1922) : (SmoothCase.Torsion2 → FieldCase.Torsion2) ∧ (SmoothCase.IsMvpolyPolyIdealLtPred16 → FieldCase.IsMvpolyPolyIdealLtPred16) ∧
    (AbelianHeightsNs558.PolynomialRingsNs966 → FieldCase.General) :=
  ⟨Exists.imp fun _ t => ⟨t.1, fun a ha => polynomial_rings_prop_lem_1880 l h (t.2 a ha)⟩,
    Exists.imp fun _ t => ⟨t.1, fun a b ha hb => polynomial_rings_prop_lem_1880 l h (t.2 a b ha hb)⟩,
    Exists.imp fun _ t => ⟨t.1, fun N n d K _ _ S κ e =>
      ⟨fun I i g => (t.2 N n d K S κ e).1 I ⟨i.1, i.2.1, i.2.2, h N n d K S I i.1 i.2.1 g⟩, (t.2 N n d K S κ e).2.imp
        fun _ u => ⟨u.1, fun I i g => u.2 I ⟨i.1, i.2.1, i.2.2, h N n d K S I i.1 i.2.1 g⟩⟩⟩⟩⟩

end ProjectiveVarieties.F
