module
public import Proofs.MatrixLinear.CoreArithmeticNs758ConvexMeasureNs1584

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MvPolynomial Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : MatrixLinearNs1642 R K g}
  {B T B' T' : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']

def IsPolynomialRingsPropPred (π : ConvexMeasureNs1584 F B) (π' : ConvexMeasureNs1584 F B') {𝒟 : MatrixLinearStruct340 F B T}
    {h_step_hyp_48896 : MatrixLinearStruct340 F B' T'} (φ : 𝒟.SchemesCurvesNs412 h_step_hyp_48896) : Prop :=
  (∀ v : convexMeasureDef_208 B F.coord, (φ.val_fld_3996 v : K) = v) ∧
    (∀ t (v : convexMeasureDef_208 B F.coord), φ.onFun (t ⊗ₜ v) = φ.mvpolyPolySuppDef_80 t ⊗ₜ φ.val_fld_3996 v) ∧ ∀ b i,
      algebraMap B' T' (π'.mvpolyPolyIdealDef b * φ.onBase (π.prop_fld_930.minor π.base)) * φ.matrix b i =
        algebraMap B' T' (φ.onBase (π.mvpoly_poly_tot_deg_exists_lem π'.base b i))

def PolynomialRingsStruct88 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : ConvexMeasureNs1584 F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : ConvexMeasureNs1584 F B') (𝒟 : MatrixLinearStruct340 F B T) (h_step_hyp_48896 : MatrixLinearStruct340 F B' T')
    (β : B →ₐ[R] B') (j : T →+* T'), (∀ b, algebraMap B' K (β b) = algebraMap B K b) →
    (∀ b, j (algebraMap B T b) = algebraMap B' T' (β b)) → π.CombinatoricsGraphNs192 𝒟 → π'.CombinatoricsGraphNs192 h_step_hyp_48896 →
      ∃ φ : 𝒟.SchemesCurvesNs412 h_step_hyp_48896, φ.onBase = β ∧ φ.mvpolyPolySuppDef_80 = j ∧ IsPolynomialRingsPropPred π π' φ

def IsPolynomialRingsEqPred1398 : Prop := IsInjSumEqPred → IsSchemesCurvesExistsPred84 → IsSchemesCurvesIffPred48 → PolynomialRingsStruct88

def PolynomialRingsStruct230 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : ConvexMeasureNs1584 F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : ConvexMeasureNs1584 F B') (𝒟 : MatrixLinearStruct340 F B T) (h_step_hyp_48896 : MatrixLinearStruct340 F B' T')
    (μ : MatrixLinearStruct138 𝒟) (μ' : MatrixLinearStruct138 h_step_hyp_48896) (φ : 𝒟.SchemesCurvesNs412 h_step_hyp_48896), IsMatrixLinearEqPred966 F B T →
    π.CombinatoricsGraphNs192 𝒟 → π'.CombinatoricsGraphNs192 h_step_hyp_48896 → π.IsSumProdEqPred μ → π'.IsSumProdEqPred μ' →
    (∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) → IsPolynomialRingsPropPred π π' φ →
      μ.PolynomialRingsValuesNs μ' φ.toSchemesCurvesNs576 1 1

def IsPolynomialRingsEqPred954 : Prop := IsInjSumEqPred → PolynomialRingsStruct230

def PolynomialRingsStruct98 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : ConvexMeasureNs1584 F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : ConvexMeasureNs1584 F B') (𝒟 : MatrixLinearStruct340 F B T) (h_step_hyp_48896 : MatrixLinearStruct340 F B' T')
    (φ : 𝒟.SchemesCurvesNs412 h_step_hyp_48896), 0 < g → (∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) →
    IsPolynomialRingsPropPred π π' φ → φ.matrix.det = 1

def IsPolynomialRingsEqPred272 : Prop := IsInjSumEqPred → PolynomialRingsStruct98

def PolynomialRingsStruct76 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (B : Type) [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] (π : ConvexMeasureNs1584 F B),
    (∀ E, F.scale (algebraMap R K (F.minor E)) =
      2 ^ (F.val_fld_3212 + g * F.val_fld_4926) * algebraMap R K (F.minor E)) ∧
    ∀ E j f, F.scale (π.prop_fld_930.field E j f) =
      2 ^ (F.val_fld_3212 + (g - 1) * F.val_fld_4926) * π.prop_fld_930.field E j (F.scale f)

def AbsStruct118 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : MatrixLinearNs1642 R K g) (B : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (h : R) [IsLocalization.Away h B] (e : ℕ),
    F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h →
    AddSubgroup.closure
      (⋃ d : ℤ, {b : B | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b}) = ⊤ ∧
    AddSubgroup.closure (⋃ d : ℤ, {v : convexMeasureDef_208 B F.coord | F.scale v = 2 ^ d * (v : K)}) = ⊤ ∧
    ∀ c (v : convexMeasureDef_208 B F.coord), (v : K) ∈ artin_galois_eq_lem_7100 B F.coord c → v ∈ AddSubgroup.closure
      ((⋃ d : ℤ, {v : convexMeasureDef_208 B F.coord | F.scale v = 2 ^ d * (v : K)}) ∩
        {v | (v : K) ∈ artin_galois_eq_lem_7100 B F.coord c})

def PolynomialRingsStruct52 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : MatrixLinearNs1642 R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : ConvexMeasureNs1584 F B) (𝒟 : MatrixLinearStruct340 F B T)
    (h : R) [IsLocalization.Away h B] (e : ℕ),
    F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h → π.CombinatoricsGraphNs192 𝒟 →
      ∃ Γ : 𝒟.DegDegStruct, IsDegIffPred4 Γ

theorem polynomial_rings_prop_lem_1888 (h₁ : AbsStruct118) (h₂ : ConvexMeasureNs) (h₃ : IsSchemesCurvesIffPred48) :
    PolynomialRingsStruct52 := by
  intro R K _ _ _ _ g F B T _ _ _ _ _ _ π 𝒟 h _ e he hs
  obtain ⟨g₁, g₂, g₃⟩ := h₁ R K g F B h e he
  have hc := (h₃ B K _ F.coord F.witt_subspace_ne_zero_lem_272 F.origin).1
  refine ⟨⟨fun d => {b | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b},
    fun d => {v | F.scale v = 2 ^ d * (v : K)}, fun _ _ hb => hb, g₁, g₂, fun c v core_arithmetic_eq_lem_15176 => ?_,
    h₂ _ K (convexMeasureDef_208 B F.coord).val.toRingHom F.scale Subtype.val_injective g₂⟩,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  rw [hs.2.2.1] at core_arithmetic_eq_lem_15176 ⊢
  exact AddSubgroup.closure_mono (Set.inter_subset_inter_right _ fun w hw => (hc c w).2 hw)
    (g₃ c v ((hc c v).1 core_arithmetic_eq_lem_15176))

def IsMatrixEqPred4 {𝒟 : MatrixLinearStruct340 F B T} (t : Tˣ) (φ : 𝒟.SchemesCurvesNs576 𝒟) : Prop :=
  (∀ (d : ℤ) (r : T) (v : convexMeasureDef_208 B F.coord), F.scale v = 2 ^ d * (v : K) →
    φ.onFun (r ⊗ₜ v) = (((t ^ d : Tˣ) : T) * φ.mvpolyPolySuppDef_80 r) ⊗ₜ v) ∧
    φ.matrix = Matrix.diagonal fun i => ((t ^ (-matrixLinearDef_1494 F i) : Tˣ) : T)

def PolynomialRingsStruct238 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : MatrixLinearNs1642 R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : ConvexMeasureNs1584 F B) (𝒟 : MatrixLinearStruct340 F B T)
    (h : R) [IsLocalization.Away h B] (Γ : 𝒟.DegDegStruct) (t : Tˣ) (σ : T →+* T),
    π.CombinatoricsGraphNs192 𝒟 → IsDegIffPred4 Γ →
    (∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      σ (algebraMap B T (algebraMap R B r)) = (t : T) ^ d * algebraMap B T (algebraMap R B r)) →
      ∃ φ : 𝒟.SchemesCurvesNs576 𝒟, φ.mvpolyPolySuppDef_80 = σ ∧ IsMatrixEqPred4 t φ

def IsPolynomialRingsEqPred1516 : Prop := PolynomialRingsStruct76 → IsSchemesCurvesExistsPred84 → PolynomialRingsStruct238

def PolynomialRingsStruct106 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] [CommRing T]
    [Algebra B T] (π : ConvexMeasureNs1584 F B) (𝒟 : MatrixLinearStruct340 F B T) (μ : MatrixLinearStruct138 𝒟) (t : Tˣ)
    (φ : 𝒟.SchemesCurvesNs576 𝒟), 0 < g → IsMatrixLinearEqPred966 F B T → π.CombinatoricsGraphNs192 𝒟 → π.IsSumProdEqPred μ →
    (∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      φ.mvpolyPolySuppDef_80 (algebraMap B T (algebraMap R B r)) =
        (t : T) ^ d * algebraMap B T (algebraMap R B r)) → IsMatrixEqPred4 t φ →
      μ.PolynomialRingsValuesNs μ φ 1 ((t ^ (F.coreArithmeticDef_1082 + F.val_fld_3212 + (g - 1 : ℤ) * F.val_fld_4926) :
        Tˣ) : T) ∧ φ.matrix.det = ((t ^ (-F.val_fld_3212 : ℤ) : Tˣ) : T)

def IsPolynomialRingsEqPred1006 : Prop := PolynomialRingsStruct76 → PolynomialRingsStruct106

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
