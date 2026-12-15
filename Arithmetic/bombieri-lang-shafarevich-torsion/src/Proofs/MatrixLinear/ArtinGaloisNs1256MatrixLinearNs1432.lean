module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype Matrix
open scoped Nat

def MatrixLinearNs1432 {k σ μ ι : Type} [Field k] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ k)) (β : ℕ) : Prop :=
  (∀ x, A *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β}) ∧
    ∀ (x : ι → MvPolynomial σ k) (e : ℕ), (∀ m, ((A *ᵥ x) m).totalDegree ≤ e) →
      ∃ x', A *ᵥ x' = A *ᵥ x ∧ ∀ i, (x' i).totalDegree ≤ e + β

def IsMvpolyPolyMatrixLePred8 (n : ℕ) (β : ℕ → ℕ) : Prop := ∀ (g : ℕ) (k μ ι : Type) [Field k] [Infinite k] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial (Fin n) k)), card μ + card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) → MatrixLinearNs1432 A (β g)

def degreeBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, g => degreeBound n (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3

def MvpolyPolyCoeffStruct34 : Prop := ∀ (k : Type) [Field k] [Infinite k] (n : ℕ) (P : MvPolynomial (Fin (n + 1)) k), P ≠ 0 →
  ∃ ψ : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k, (∀ Q, (ψ Q).totalDegree = Q.totalDegree) ∧
    (ψ P).coeff (Finsupp.single 0 P.totalDegree) ≠ 0

def PolynomialRingsNs2084 : Prop := ∀ (k : Type) [Field k] (n : ℕ) (P Q : MvPolynomial (Fin (n + 1)) k),
  P.coeff (Finsupp.single 0 P.totalDegree) ≠ 0 → ∃ q r, Q = P * q + r ∧ q.totalDegree ≤ Q.totalDegree ∧
    r.totalDegree ≤ Q.totalDegree ∧ (r = 0 ∨ r.degreeOf 0 < P.totalDegree)

def IsMvpolyPolyMatrixExistsPred72 : Prop := ∀ (k σ μ ι : Type) [Field k] [Fintype μ] [Fintype ι] [DecidableEq ι] (g : ℕ)
  (A : Matrix μ ι (MvPolynomial σ k)), card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) →
  ∃ (T : Finset ι) (Δ : MvPolynomial σ k) (a : Matrix T μ (MvPolynomial σ k)), Δ ≠ 0 ∧ Δ.totalDegree ≤ g ^ 2 ∧
    (∀ i m, (a i m).totalDegree ≤ g ^ 2) ∧ (∀ i j, ((a * A) i j).totalDegree ≤ g ^ 2) ∧
    (∀ i j : T, (a * A) i j = if i = j then Δ else 0) ∧ ∀ x, (a * A) *ᵥ x = 0 → A *ᵥ x = 0

def IsMatrixLinearEqPred1586 : Prop := ∀ n β, IsMvpolyPolyMatrixLePred8 n β → IsMvpolyPolyMatrixLePred8 (n + 1) fun g => β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3

def IsMvpolyPolyMatrixLePred2 : Prop := ∀ (g : ℕ) (k σ μ ι : Type) [Field k] [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ k)), card μ + card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) →
    MatrixLinearNs1432 A (degreeBound (card σ) g)

def ConvexMeasurePermNs (g : ℕ) {σ μ ι : Type} [Fintype σ] [Fintype μ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)) : Prop :=
  card σ + card μ + card ι ≤ g ∧ ∀ m i, Bounded2 g (A m i)

abbrev mvpolyPolyIdealDef_42 (Λ : Type) [CommRing Λ] {σ : Type} : MvPolynomial σ ℤ →+* MvPolynomial σ Λ := map (Int.castRingHom Λ)

abbrev mvpolyPolyIdealDef_16 (Λ : Type) [CommRing Λ] {σ κ : Type} (f : κ → MvPolynomial σ ℤ) : Ideal (MvPolynomial σ Λ) :=
  Ideal.span (Set.range fun j => mvpolyPolyIdealDef_42 Λ (f j))

variable (G : ℕ → ℕ)

def CombinatoricsGraphDegreesNs : Prop := ∀ n g, n ≤ g → degreeBound n g ≤ G g

def IsMvpolyPolyMatrixExistsPred90 (P : ∀ (Λ : Type) [CommRing Λ], Prop) : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ]
  [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)), ConvexMeasurePermNs g A → ∃ (m : ℕ) (B : Matrix ι (Fin m) (MvPolynomial σ ℤ)),
    ConvexMeasurePermNs (G g) B ∧ A * B = 0 ∧ ∀ (Λ : Type) [CommRing Λ], P Λ → IsUnit ((G g)! : Λ) →
      ∀ x, A.map (mvpolyPolyIdealDef_42 Λ) *ᵥ x = 0 → ∃ z, B.map (mvpolyPolyIdealDef_42 Λ) *ᵥ z = x

def IsMatrixLinearEqPred294 : Prop := IsMvpolyPolyMatrixExistsPred90 G fun _ _ => True

def IsMvpolyPolyMatrixExistsPred2 : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ ℤ)), ConvexMeasurePermNs g A → ∀ (n : ℕ) (b : μ → MvPolynomial σ ℤ), n ≠ 0 →
    (∃ x, A *ᵥ x = n • b) → ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = (G g)! ^ a • b

def IsMvpolyPolyMatrixExistsPred : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ ℤ)) (b : μ → MvPolynomial σ ℤ), ConvexMeasurePermNs g A → (∀ m, Bounded2 g (b m)) →
  (∃ x, A.map (mvpolyPolyIdealDef_42 ℚ) *ᵥ x = mvpolyPolyIdealDef_42 ℚ ∘ b) →
    ∃ (N : ℕ) (x : ι → MvPolynomial σ ℤ), 0 < N ∧ N ≤ G g ∧ (∀ i, Bounded2 (G g) (x i)) ∧ A *ᵥ x = N • b

def IsMvpolyPolyIdealExistsPred64 : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ),
  card σ + card κ ≤ g → (∀ j, Bounded2 g (f j)) → (∀ x : σ → ℂ, ∃ j, aeval x (f j) ≠ 0) →
    (((G g)! : ℕ) : MvPolynomial σ ℤ) ∈ Ideal.span (Set.range f)

def MvpolyPolyCardStruct : Prop := ∀ (g : ℕ) (k σ κ : Type) [Field k] [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ k)
  (h F : MvPolynomial σ k), card σ + card κ ≤ g → (∀ j, (f j).totalDegree ≤ g) → h.totalDegree ≤ g →
  (∃ a, h ^ a * F ∈ Ideal.span (Set.range f)) → ∃ a ≤ F.totalDegree + G g, ∃ c : κ → MvPolynomial σ k,
    h ^ a * F = ∑ j, c j * f j ∧ ∀ j, (c j).totalDegree ≤ G g * (F.totalDegree + 1)

def IsMvpolyPolyIdealExistsPred10 : Prop := ∀ (g : ℕ) (σ μ ι κ : Type) [Fintype σ] [Fintype μ] [Fintype ι] [Fintype κ]
  (A : Matrix μ ι (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ), ConvexMeasurePermNs g A → card κ ≤ g → (∀ j, Bounded2 g (f j)) →
  ∃ (m : ℕ) (B : Matrix ι (Fin m) (MvPolynomial σ ℤ)), ConvexMeasurePermNs (G g) B ∧
    (∀ i j, (A * B) i j ∈ Ideal.span (Set.range f)) ∧ ∀ (Λ : Type) [CommRing Λ], IsUnit ((G g)! : Λ) →
      ∀ x, (∀ i, (A.map (mvpolyPolyIdealDef_42 Λ) *ᵥ x) i ∈ mvpolyPolyIdealDef_16 Λ f) → ∃ z, B.map (mvpolyPolyIdealDef_42 Λ) *ᵥ z = x

def Regular2 : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ)
  (h : MvPolynomial σ ℤ), card σ + card κ ≤ g → (∀ j, Bounded2 g (f j)) → Bounded2 g h →
  (∀ x, mvpolyPolyIdealDef_42 ℚ h * x ∈ mvpolyPolyIdealDef_16 ℚ f → x ∈ mvpolyPolyIdealDef_16 ℚ f) →
    ∀ (Λ : Type) [CommRing Λ], IsUnit ((G g)! : Λ) → ∀ x, mvpolyPolyIdealDef_42 Λ h * x ∈ mvpolyPolyIdealDef_16 Λ f → x ∈ mvpolyPolyIdealDef_16 Λ f

def IsMvpolyPolyIdealExistsPred18 : Prop := ∀ (g : ℕ) (σ κ ν : Type) [Fintype σ] [Fintype κ] [Fintype ν]
  (f : κ → MvPolynomial σ ℚ) (h : ν → MvPolynomial σ ℚ) (n : ν → ℤ), card σ + card κ + card ν ≤ g →
  (∀ j, (f j).totalDegree ≤ g) → (∀ i, (h i).totalDegree ≤ g) →
  (∀ x, (∑ i, n i • h i) * x ∈ Ideal.span (Set.range f) → x ∈ Ideal.span (Set.range f)) → ∃ n' : ν → ℤ,
    (∀ i, (n' i).natAbs ≤ G g) ∧ ∀ x, (∑ i, n' i • h i) * x ∈ Ideal.span (Set.range f) → x ∈ Ideal.span (Set.range f)

def IsMvpolyPolyPropPred138 {σ : Type} [DecidableEq σ] (I : Ideal (MvPolynomial σ ℤ)) (T : Finset σ) (e : T → MvPolynomial σ ℤ)
    (h : MvPolynomial σ ℤ) (x : σ → ℂ) : Prop := (∀ i, e i ∈ I) ∧ (∀ F ∈ I, h * F ∈ Ideal.span (Set.range e)) ∧
  aeval x (h * (Matrix.of fun i j : T => pderiv (j : σ) (e i)).det) ≠ 0

def WittSubspaceNs1084 : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [DecidableEq σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ)
  (T : Finset σ) (x : σ → ℂ), card σ + card κ ≤ g → (∀ j, Bounded2 g (f j)) → (∀ j, aeval x (f j) = 0) →
  (∃ e h, IsMvpolyPolyPropPred138 (Ideal.span (Set.range f)) T e h x) →
    ∃ (s : T → κ) (h : MvPolynomial σ ℤ), Bounded2 (G g) h ∧ IsMvpolyPolyPropPred138 (Ideal.span (Set.range f)) T (f ∘ s) h x

def PolynomialRingsNs100 : Prop := IsMatrixLinearEqPred294 G ∧ IsMvpolyPolyMatrixExistsPred2 G ∧ IsMvpolyPolyMatrixExistsPred G ∧ IsMvpolyPolyIdealExistsPred64 G ∧ MvpolyPolyCardStruct G ∧ IsMvpolyPolyIdealExistsPred10 G ∧
  Regular2 G ∧ IsMvpolyPolyIdealExistsPred18 G ∧ WittSubspaceNs1084 G

def IsMatrixLinearEqPred712 : Prop := MvpolyPolyCoeffStruct34 → PolynomialRingsNs2084 → IsMvpolyPolyMatrixExistsPred72 → IsMatrixLinearEqPred1586
def IsMatrixLinearEqPred1420 : Prop := IsMatrixLinearEqPred1586 → IsMvpolyPolyMatrixLePred2
def IsMatrixLinearEqPred1172 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → CombinatoricsGraphDegreesNs G'
def IsMatrixLinearEqPred696 : Prop := IsMvpolyPolyMatrixLePred2 → ∀ G G', Lift G G' → CombinatoricsGraphDegreesNs G → IsMvpolyPolyMatrixExistsPred90 G' fun Λ _ => IsField Λ
def IsMatrixLinearEqPred2002 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyMatrixExistsPred90 G (fun Λ _ => IsField Λ) → IsMvpolyPolyMatrixExistsPred2 G'
def IsMatrixLinearEqPred688 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyMatrixExistsPred90 G (fun Λ _ => IsField Λ) → IsMvpolyPolyMatrixExistsPred2 G → IsMatrixLinearEqPred294 G'
def IsMatrixLinearEqPred1786 : Prop := IsMvpolyPolyMatrixLePred2 → ∀ G G', Lift G G' → CombinatoricsGraphDegreesNs G → IsMvpolyPolyMatrixExistsPred G'
def IsMatrixLinearEqPred1302 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyMatrixExistsPred G → IsMvpolyPolyIdealExistsPred64 G'
def PolynomialRingsNs1178 : Prop := IsMvpolyPolyMatrixLePred2 → ∀ G G', Lift G G' → CombinatoricsGraphDegreesNs G → MvpolyPolyCardStruct G'
def IsMatrixLinearEqPred2008 : Prop := ∀ G G', Lift G G' → IsMatrixLinearEqPred294 G → IsMvpolyPolyIdealExistsPred10 G'
def IsMatrixLinearEqPred570 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyIdealExistsPred10 G → IsMvpolyPolyMatrixExistsPred G → Regular2 G'
def IsMatrixLinearEqPred324 : Prop := IsMvpolyPolyMatrixLePred2 → ∀ G G', Lift G G' → CombinatoricsGraphDegreesNs G → IsMvpolyPolyIdealExistsPred18 G'
def IsMatrixLinearEqPred1614 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyIdealExistsPred10 G → WittSubspaceNs1084 G'

end Arithmetic2.ArtinGaloisNs1256
