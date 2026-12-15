module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinearNs1432

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype
open scoped Nat

section
variable {K ι : Type} [Field K] [CharZero K]

abbrev matrixLinearDef_1596 (w : ι → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range w)

def mvpolyPolyIdealDef_44 (N : ℕ) (w : ι → K) : Subring K := Subring.closure (insert (N : K)⁻¹ (Set.range w))

abbrev primePrimeDef (w : ι → K) : Ideal (MvPolynomial ι ℤ) := RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K)

def abs_le_lem_6 (w : ι → K) (u : MvPolynomial ι ℤ) {k : Type} [Field k] (ω : k) : Ideal (MvPolynomial ι k) :=
  (primePrimeDef w).map (mvpolyPolyIdealDef_42 k) ⊔ Ideal.span {mvpolyPolyIdealDef_42 k u - C ω}

structure ArtinGaloisNs80 (g : ℕ) (w : ι → K) where
  dim : ℕ
  base : Fin dim → MvPolynomial ι ℤ
  prim : MvPolynomial ι ℤ
  lead : ℕ
  eqn : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  minimal : Polynomial (MvPolynomial (Fin dim) ℤ)
  den : MvPolynomial (Fin dim) ℤ
  num : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  size : dim ≤ g ∧ lead ≤ g ∧ (∀ k, Bounded2 g (base k)) ∧ Bounded2 g prim ∧
    (∀ l, PolynomialRingsNs1488 g (eqn l) ∧ PolynomialRingsNs1488 g (num l)) ∧ PolynomialRingsNs1488 g minimal ∧ Bounded2 g den
  indep : AlgebraicIndependent ℚ fun k => aeval w (base k)
  val_fld_2552 : 0 < lead
  prop_fld_388 : ∀ l, (eqn l).Monic
  mvpoly_poly_mem_fld : ∀ l, (eqn l).eval₂ (aeval base).toRingHom (lead • (X l : MvPolynomial ι ℤ)) ∈ primePrimeDef w
  val_fld_4892 : minimal.Monic
  mvpoly_poly_fld_12 : ∀ q : Polynomial (MvPolynomial (Fin dim) ℤ),
    q.eval₂ (aeval base).toRingHom prim ∈ primePrimeDef w ↔ minimal ∣ q
  den_ne_zero : den ≠ 0
  den_mul : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom prim ∈ primePrimeDef w
end

def ArtinGaloisNs2364 (g : ℕ) {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) : Prop := ∃ f : Fin g → MvPolynomial σ ℤ,
  (∀ j, f j ∈ I ∧ Bounded2 g (f j)) ∧ ∀ F ∈ I, ∃ a : ℕ, g ! ^ a • F ∈ Ideal.span (Set.range f)

variable (G : ℕ → ℕ)

def IsConvexMeasureExistsPred10 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.ConvexMeasureNs1988 g w →
  Nonempty (ArtinGaloisNs80 (G g) w)

def CoreArithmeticNs58 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.ConvexMeasureNs1988 g w →
  ArtinGaloisNs2364 (G g) (primePrimeDef w)

def SchemesCurvesNs798 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.ConvexMeasureNs1988 g w → E.ConvexMeasureNs1988 g v → card κ ≤ g → ∃ (m : ℕ) (A : Matrix (Fin m) κ (MvPolynomial ι ℤ)),
    ConvexMeasurePermNs (G g) A ∧ ∀ a : κ → E.K, (∀ j, a j ∈ gen w) →
      ((∀ s, ∑ j, a j * v (j, s) = 0) ↔ ∀ i, ∑ j, aeval w (A i j) * a j = 0)

def ConvexMeasureNs34 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K) (x : μ → E.K), E.ConvexMeasureNs1988 g w → E.ConvexMeasureNs1988 g v → E.ConvexMeasureNs1988 g x → card κ ≤ g →
  (∃ a : κ → matrixLinearDef_1596 w, ∀ s, x s = ∑ j, a j * v (j, s)) → ∃ (N : ℕ) (a : κ → MvPolynomial ι ℤ), 0 < N ∧ N ≤ G g ∧
    (∀ j, Bounded2 (G g) (a j)) ∧ ∀ s, N * x s = ∑ j, aeval w (a j) * v (j, s)

def IsMvpolyPolySumExistsPred2 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.ConvexMeasureNs1988 g w → E.ConvexMeasureNs1988 g v → card κ ≤ g → ∃ b : Fin (G g) → κ → MvPolynomial ι ℤ,
    (∀ i j, Bounded2 (G g) (b i j)) ∧ (∀ i s, ∑ j, aeval w (b i j) * v (j, s) = 0) ∧
    ∀ N, N ≠ 0 → (G g)! ∣ N → ∀ a : κ → mvpolyPolyIdealDef_44 N w, (∀ s, ∑ j, a j * v (j, s) = 0) →
      ∃ z : Fin (G g) → mvpolyPolyIdealDef_44 N w, ∀ j, (a j : E.K) = ∑ i, z i * aeval w (b i j)

def IsMatrixLinearNeZeroPred40 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (w : ι → E.K) (z : κ → E.K),
  E.ConvexMeasureNs1988 g w → E.ConvexMeasureNs1988 g z → Algebra.FormallySmooth (matrixLinearDef_1596 w) (Algebra.adjoin (matrixLinearDef_1596 w) (Set.range z)) →
    ∀ N, N ≠ 0 → (G g)! ∣ N → Algebra.Smooth (mvpolyPolyIdealDef_44 N w) (Algebra.adjoin (mvpolyPolyIdealDef_44 N w) (Set.range z))

def IsMvpolyPolyIrredNeZeroPred2 : Prop := ∀ (g : ℕ) (σ : Type) [Fintype σ] (Φ : Polynomial ℤ)
  (W : Polynomial (MvPolynomial (Option σ) ℤ)), card σ ≤ g → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  W.Monic → PolynomialRingsNs1488 g W → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ ℂ)).toRingHom)) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom)

def IsMvpolyPolyPrimeNeZeroPred4 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ)
  (Φ : Polynomial ℤ), E.ConvexMeasureNs1988 g w → Bounded2 g u → Φ.Monic → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  Polynomial.aeval u Φ ∈ primePrimeDef w → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (abs_le_lem_6 w u ω).IsPrime) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 → (abs_le_lem_6 w u ω).IsPrime ∧
    ∀ h, Bounded2 g h → h ∉ primePrimeDef w → mvpolyPolyIdealDef_42 k h ∉ abs_le_lem_6 w u ω ∧ ∀ h', Bounded2 g h' →
      (∀ x ∈ matrixLinearDef_1596 w, aeval w h' * x / aeval w h ∈ matrixLinearDef_1596 w → x / aeval w h ∈ matrixLinearDef_1596 w) →
        ∀ x, mvpolyPolyIdealDef_42 k h' * x ∈ abs_le_lem_6 w u ω ⊔ Ideal.span {mvpolyPolyIdealDef_42 k h} → x ∈ abs_le_lem_6 w u ω ⊔ Ideal.span {mvpolyPolyIdealDef_42 k h}

def ArtinGaloisNs8 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.ConvexMeasureNs1988 g w →
  ∃ z : Fin (G g) → E.K, E.ConvexMeasureNs1988 (G g) z ∧ (∀ i, z i ∈ gen w ∧ IsIntegral (matrixLinearDef_1596 w) (z i)) ∧
    ∀ x ∈ gen w, IsIntegral (matrixLinearDef_1596 w) x → x ∈ Submodule.span (matrixLinearDef_1596 w) (Set.range z)

section WittSubspaceNs1140
variable {τ L : Type} [Field L] [Algebra (MvPolynomial τ ℚ) L]

def DivisorialModels (M : Submodule (MvPolynomial τ ℚ) L) : Prop :=
  ∀ x : L, (∀ π : MvPolynomial τ ℚ, Prime π → ∃ a, ¬π ∣ a ∧ a • x ∈ M) → x ∈ M

def IsAbsMvpolyPolyExistsPred (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ) : Set L :=
  {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = D • y}

def convexMeasureDef_76 (J : Set L) : Set L := {y | ∀ x ∈ J, y * x ∈ J}
end WittSubspaceNs1140

def IsMvpolyPolyPropPred172 (P : ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
    [Algebra (FractionRing (MvPolynomial τ ℚ)) L], Subalgebra (MvPolynomial τ ℚ) L → MvPolynomial τ ℚ → Prop) : Prop :=
  ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] [Algebra (FractionRing (MvPolynomial τ ℚ)) L]
    [IsScalarTower (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    [FiniteDimensional (FractionRing (MvPolynomial τ ℚ)) L] (O : Subalgebra (MvPolynomial τ ℚ) L)
    (D : MvPolynomial τ ℚ), O.toSubmodule.FG → D ≠ 0 → (∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) → P τ L O D

def IsMvpolyPolyDerivIffPred6 : Prop := IsMvpolyPolyPropPred172 fun τ L _ _ _ _ O D => ∀ x ∈ O, x ∈ IsAbsMvpolyPolyExistsPred O D ↔ ∀ z ∈ O, ∀ i,
  ∃ c : MvPolynomial τ ℚ, Algebra.trace (FractionRing (MvPolynomial τ ℚ)) L (x * z) * algebraMap _ _ (pderiv i D) =
    algebraMap _ _ (D * c)

def IsMvpolyPolySubmoduleExistsPred16 : Prop := IsMvpolyPolyPropPred172 fun τ L _ _ _ _ O D => ∃ O' : Subalgebra (MvPolynomial τ ℚ) L,
  (O' : Set L) = convexMeasureDef_76 (IsAbsMvpolyPolyExistsPred O D) ∧ O ≤ O' ∧ O'.toSubmodule.FG ∧
    (DivisorialModels O.toSubmodule → DivisorialModels O'.toSubmodule) ∧
    (O' ≤ O → ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O)

def MvpolyPolyLinIndepStruct4 : Prop := ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] (δ : ℕ) (e : Fin δ → L)
  (D : MvPolynomial τ ℚ) (M : ℕ → Submodule (MvPolynomial τ ℚ) L), Function.Injective (algebraMap (MvPolynomial τ ℚ) L) →
  LinearIndependent (MvPolynomial τ ℚ) e → D ≠ 0 → Monotone M → (∀ i, e i ∈ M 0) → (∀ j, DivisorialModels (M j)) →
  (∀ j, ∀ x ∈ M j, D • x ∈ Submodule.span (MvPolynomial τ ℚ) (Set.range e)) → ∃ j ≤ δ * D.totalDegree, M (j + 1) ≤ M j

def IsMvpolyPolySubmoduleExistsPred2 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (z : Fin g → E.K) (D : MvPolynomial E.τ ℤ) (O : Subring E.K),
  E.ConvexMeasureNs1988 g z → Bounded2 g D → D ≠ 0 → (O : Set E.K) = Submodule.span (matrixLinearDef_1596 E.y) (Set.range z) →
  (∀ x ∈ gen (Sum.elim E.y z), IsIntegral (matrixLinearDef_1596 E.y) x → aeval E.y D * x ∈ O) →
  ∃ z' : Fin (G g) → E.K, E.ConvexMeasureNs1988 (G g) z' ∧ (Submodule.span (matrixLinearDef_1596 E.y) (Set.range z') : Set E.K) =
    convexMeasureDef_76 {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = aeval E.y D * y}

def SchemesCurvesNs112 : Prop := CoreArithmeticNs58 G ∧ ConvexMeasureNs34 G ∧ IsMvpolyPolySumExistsPred2 G ∧ IsMatrixLinearNeZeroPred40 G ∧ IsMvpolyPolyPrimeNeZeroPred4 G ∧ ArtinGaloisNs8 G

def ConvexMeasureNs2232 : Prop := PolynomialRingsNs10.CoreArithmeticNs134 G ∧ PolynomialRingsNs10.PolynomialRingsNs292 G

def IsSumExistsPred100 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K), E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), (∀ k i, (ℓ k i).natAbs ≤ G g) ∧
    E.ConvexMeasureNs1988 (G g) (fun k => ∑ i, ℓ k i * z i) ∧ AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def IsSumExistsPred88 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (w : ι → E.K), E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ n : ι → ℤ,
    (∀ l, (n l).natAbs ≤ G g) ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {∑ i, (n i : E.K) * w i}

def IsMvpolyPolyLePred6 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (q : MvPolynomial E.τ ℤ), card E.τ ≤ g →
  AlgOfSize g E.y (aeval E.y q) → Bounded2 (G g) q

def IsMatrixLinearEqPred2006 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs10.CoreArithmeticNs1630 G → PolynomialRingsNs10.ArtinGaloisNs148 G → IsSumExistsPred100 G'
def IsMatrixLinearEqPred1744 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.WittSubspaceNs60 G → PolynomialRingsNs10.ArtinGaloisNs148 G → IsSumExistsPred88 G'
def IsMatrixLinearEqPred384 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyLePred6 G'
def ArtinGaloisNs198 : Prop := ∀ G G', Lift G G' → ConvexMeasureNs2232 G → IsSumExistsPred100 G → IsSumExistsPred88 G → IsMvpolyPolyLePred6 G →
  IsConvexMeasureExistsPred10 G'
def IsMatrixLinearEqPred670 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs100 G → IsConvexMeasureExistsPred10 G → CoreArithmeticNs58 G'
def IsMatrixLinearEqPred1808 : Prop := ∀ G G', Lift G G' → ConvexMeasureNs2232 G → SchemesCurvesNs798 G'
def IsMatrixLinearEqPred2012 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs100 G → CoreArithmeticNs58 G → SchemesCurvesNs798 G → ConvexMeasureNs34 G'
def ArtinGaloisNs1072 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs100 G → CoreArithmeticNs58 G → SchemesCurvesNs798 G → IsMvpolyPolySumExistsPred2 G'
def IsMatrixLinearEqPred24 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs100 G → CoreArithmeticNs58 G → IsMatrixLinearNeZeroPred40 G'
def IsMatrixLinearEqPred640 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyIdealExistsPred64 G → IsMvpolyPolyIrredNeZeroPred2 G'
def IsMatrixLinearEqPred1624 : Prop := ∀ G G', Lift G G' → ConvexMeasureNs2232 G → PolynomialRingsNs100 G → IsConvexMeasureExistsPred10 G → CoreArithmeticNs58 G → ConvexMeasureNs34 G →
  IsMvpolyPolyIrredNeZeroPred2 G → IsMvpolyPolyPrimeNeZeroPred4 G'
def IsMatrixLinearEqPred196 : Prop := IsMvpolyPolyDerivIffPred6 → ∀ G G', Lift G G' → ConvexMeasureNs2232 G → IsMvpolyPolySumExistsPred2 G → IsMvpolyPolySubmoduleExistsPred2 G'
def IsMatrixLinearEqPred890 : Prop := IsMvpolyPolySubmoduleExistsPred16 → MvpolyPolyLinIndepStruct4 → ∀ G G', CoreArithmeticNs78 1 G G' → ConvexMeasureNs2232 G → IsConvexMeasureExistsPred10 G → IsMvpolyPolySubmoduleExistsPred2 G →
  ArtinGaloisNs8 G'

def matrixLinearDef_1368 : ℕ → ℕ := jump^[6] fun b => (b + 2) ^ (b + 2)

def PolynomialRingsNs54 : Prop := IsMvpolyPolyMatrixLePred2 ∧ CoreArithmeticNs3170 matrixLinearDef_1368 ∧ Computable matrixLinearDef_1368 ∧ (∀ g, matrixLinearDef_1368 g ≤ ack 11 (g + 5)) ∧
  CoreArithmeticNs3494 matrixLinearDef_1368 fun G => ConvexMeasureNs2232 G ∧ PolynomialRingsNs100 G ∧ SchemesCurvesNs112 G

end Arithmetic2.ArtinGaloisNs1256
