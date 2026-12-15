import Proofs.CoreArithmetic.MatrixLinearNs2160Uniform2
import Proofs.MatrixLinear.ArtinGaloisNs3042ArtinGaloisNs3144
import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyExists
set_option autoImplicit false

namespace MatrixLinearNs2160
open MvPolynomial IntermediateField Filter ArtinGaloisNs3042 PolynomialRingsNs ENNReal Matrix
noncomputable section
abbrev ArtinGaloisNs1316 (M : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin (M + 1)) R
def matrix_linear_exists_lem_20 {M : ℕ} {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (F : Fin (M + 1) → ArtinGaloisNs1316 M R) (x : Fin (M + 1) → L) :
    Fin (M + 1) → L := fun j => aeval x (F j)

section
variable (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
def ArtinGaloisNs1114 (O : ValuationSubring L) (u : Fin (n + 1) → L) : Prop := Over k O ∧ u 0 ≠ 0 ∧ O.valuation (u 0) < 1 ∧
  ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → O.valuation (aeval (fun i => u i.succ) P) = 1
structure SchemesCurvesNs954 (D : Fin n → Derivation k L L) (y : Fin n → L) : Prop where
  tb : IsTranscendenceBasis k y
  dual : ∀ a b, D a (y b) = if a = b then 1 else 0
variable {k}
def MatrixLinearNs2330 (D : Fin (n + 1) → Derivation k L L) (g : L) (A : ℕ) (w : ∀ O : ValuationSubring L, O.ValueGroup) : Prop :=
  ∀ O u, ArtinGaloisNs1114 k O u → O.valuation g ^ A < O.valuation (IsInfPlaceFinPlaceExistsPred4 D u) ^ A * w O
end
def IsConvexMeasureNeZeroPred (P : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (n : ℕ), (Fin (n + 1) → Derivation k L L) → (Fin (n + 1) → L) → Prop) :
    Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] n D y, SchemesCurvesNs954 k D y → P k L n D y
def IsValProdExistsPred2 : Prop := IsConvexMeasureNeZeroPred fun k L _ _ _ n D y => ∀ (g : L) (A l : ℕ) (s : Fin l → L), 0 < A → MatrixLinearNs2330 D g A (valDef_34 · s) →
  ∀ O : ValuationSubring L, Over k O → O ≠ ⊤ → ∃ z : Fin (n + 1) → L,
    (∀ j, z j ≠ 0 ∧ IsAlgebraic (adjoin k (y '' Set.Iio j)) (y j - z j)) ∧ O.valuation (g * ∏ j, z j) ^ A < valDef_34 O s
def IsCompactNormExistsPred : Prop := IsConvexMeasureNeZeroPred fun k L _ _ _ n D y => ∀ (E : IntermediateField k L) (A r l l' l'' : ℕ) (g : Fin r → L) (s : Fin l → L)
  (s' : Fin l' → L) (b : Fin l'' → L), (∀ i, y i ∈ E) → (∀ i, g i ∈ E) → (∀ i, s i ∈ E) → (∀ i, s' i ∈ E) → (∀ i, b i ∈ E) → 0 < A →
  s ≠ 0 → (∀ i, MatrixLinearNs2330 D (g i) A (valDef_34 · s)) → (∀ O : ValuationSubring L, Over k O → (∀ i, b i ∈ O) → valDef_34 O s = valDef_34 O s' ^ A) →
  ∃ U : Finset (Fin (n + 1) → L), (∀ u ∈ U, IsInfPlaceFinPlaceExistsPred4 D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring L, Over k O → ∃ u ∈ U, (∀ i, O.valuation (u i) = 1) ∧
      valDef_34 O g ^ A ≤ O.valuation (IsInfPlaceFinPlaceExistsPred4 D u) ^ A * (valDef_34 O s * max 1 (valDef_34 O b) ^ A)

structure ConvexMeasureNs1988 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  reg : ∀ a : Ω, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k Ω)
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (ArtinGaloisNs1316 M Ω)
  hom : Hom I
  polynomial_rings_eq_lem_2166 : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (ArtinGaloisNs1316 M Ω ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → ArtinGaloisNs1316 M Ω
  artin_galois_eq_lem_1890 : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  matrix_linear_eq_of_mvpoly_poly_lem_274 : ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L) (x : Fin (M + 1) → L), (∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) →
    (∀ i, algebraMap Ω L (b i) ∈ O) → I ≤ polyIdealPrimeDef Ω x → valDef_34 O (matrix_linear_exists_lem_20 F x) = valDef_34 O x ^ δ
structure MatrixLinearNs42 {M : ℕ} {Ω : Type} [Field Ω] (I : Ideal (ArtinGaloisNs1316 M Ω)) where
  e : ℕ
  r : Fin 2 → ℕ
  P : ∀ a, Fin (r a) → ArtinGaloisNs1316 M Ω
  hom : ∀ a j, (P a j).IsHomogeneous (e + 1 + a)
  ind : ∀ a, LinearIndependent Ω fun j => Ideal.Quotient.mk I (P a j)
  mul : Submodule.span Ω (Set.range fun j => Ideal.Quotient.mk I (P 1 j)) =
    Submodule.span Ω (Set.range fun p : Fin (M + 1) × Fin (r 0) => Ideal.Quotient.mk I (X p.1 * P 0 p.2))
  ne : 0 < r 0
def sum_iff_lem_44 {M m r : ℕ} {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (P : Fin r → ArtinGaloisNs1316 M Ω) (x : Fin m → Fin (M + 1) → L)
    (J : Fin m → Fin r) : L := ∏ i, aeval (x i) (P (J i))
def CoreArithmeticNs146 {M : ℕ} {Ω L ι : Type} [Field Ω] [Field L] [Algebra Ω L] (I : Ideal (ArtinGaloisNs1316 M Ω)) (κ : ℕ) (x : ι → Fin (M + 1) → L) : Prop :=
  (∀ i, I ≤ polyIdealPrimeDef Ω (x i) ∧ ∃ j, x i j = 1) ∧ ∀ s : Finset ι, mvpoly_poly_eq_lem_4 Ω {a | ∃ i ∈ s, ∃ j, a = x i j} = (s.card * κ : ℕ)
def MatrixDetSumStruct18 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : ConvexMeasureNs1988 ℚ Ω), ∃ (A : MatrixLinearNs42 Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), SchemesCurvesNs954 ℚ D y → CoreArithmeticNs146 Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      MatrixLinearNs2330 D (η * (C.map (algebraMap Ω L) *ᵥ sum_iff_lem_44 (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (valDef_34 O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, valDef_34 O ((matrix_linear_exists_lem_20 Φ.F)^[ν] (x i)) ^ w a

instance (σ : CoreArithmeticNs3364) : CharZero σ.Q := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 σ.Q).injective
structure CoreArithmeticNs228 (σ : CoreArithmeticNs3364) where
  (M δ : ℕ)
  two : 2 ≤ δ
  f : σ.I → Fin (M + 1) → ArtinGaloisNs1316 M ArtinGaloisStruct462
  prop_fld_1646 : ∀ i j, (f i j).IsHomogeneous δ
  F : Fin (M + 1) → ArtinGaloisNs1316 M σ.Q
  lim : ∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α
  I : Ideal (ArtinGaloisNs1316 M σ.Q)
  prime : I.IsPrime
  hom : Hom I
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : Fin (M + 1) → σ.Q, I ≤ polyIdealPrimeDef σ.Q x → matrix_linear_exists_lem_20 F x = 0 → x = 0
variable {σ : CoreArithmeticNs3364}
def ArtinGaloisNs2632 (a : σ.Q) : Prop := ∀ᶠ i in σ.U, ∃ q : ℚ, σ.rep a i = q
def CoreArithmeticNs228.P (D : CoreArithmeticNs228 σ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ polyIdealPrimeDef σ.Q x ∧ (∀ j, ArtinGaloisNs2632 (x j)) ∧
  ∀ᶠ i in σ.U, ∃ (m n : ℕ) (c : ArtinGaloisStruct462), m < n ∧ (matrix_linear_exists_lem_20 (D.f i))^[n] (fun j => σ.rep (x j) i) = c • (matrix_linear_exists_lem_20 (D.f i))^[m] (fun j => σ.rep (x j) i)}
structure ArtinGaloisNs2300 (σ : CoreArithmeticNs3364) extends CoreArithmeticNs228 σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (ArtinGaloisNs1316 M σ.Q ⧸ I) = (κ + 1 : ℕ)
  artin_galois_exists_of_submodule_lem : ∀ x ∈ toCoreArithmeticNs228.P, ∃ c : σ.Q, c • matrix_linear_exists_lem_20 F x ∈ toCoreArithmeticNs228.P
  dense : ∀ (G : ArtinGaloisNs1316 M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toCoreArithmeticNs228.P, eval x G ≠ 0
def ArtinGaloisNs2300.IsMatrixLinearExistsPred170 (D : ArtinGaloisNs2300 σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  polyIdealPrimeDef σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ valDef_34 O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
def CoreArithmeticNs2824 {M : ℕ} {k Q : Type} [Field k] [Field Q] [Algebra k Q] (E : IntermediateField k Q) (I : Ideal (ArtinGaloisNs1316 M Q)) (F : Fin (M + 1) → ArtinGaloisNs1316 M Q) :
    Prop := (∀ j α, (F j).coeff α ∈ E) ∧ (I.comap (MvPolynomial.map (algebraMap E Q))).map (MvPolynomial.map (algebraMap E Q)) = I
structure ArtinGaloisNs636 (σ : CoreArithmeticNs3364) extends ArtinGaloisNs2300 σ where
  tendsto_eq_lem_400 : toArtinGaloisNs2300.IsMatrixLinearExistsPred170
  frame : 1 ∈ toCoreArithmeticNs228.P ∧ ∀ j, Pi.single j 1 ∈ toCoreArithmeticNs228.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toCoreArithmeticNs228.P ∧ y i 0 = 1
  one : σ.artinGaloisDef_1432 y.uncurry = 1
  polynomial_rings_prop_lem_664 : CoreArithmeticNs2824 (adjoin ℚ (Set.range y.uncurry)) I F
abbrev ArtinGaloisNs636.E (D : ArtinGaloisNs636 σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev ArtinGaloisNs636.J (D : ArtinGaloisNs636 σ) : Ideal (ArtinGaloisNs1316 D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def IsArtinGaloisExistsPred504 : Prop := ¬ Uniform2 → ∃ σ, Nonempty (ArtinGaloisNs2300 σ)
def MatrixLinearNs2598 : Prop := ∀ σ, ArtinGaloisNs2300 σ → ∃ D : ArtinGaloisNs2300 σ, D.IsMatrixLinearExistsPred170
def MatrixLinearStruct122 : Prop := ∀ σ (D : CoreArithmeticNs228 σ), (∀ x ∈ D.P, ∀ c : σ.Q, c ≠ 0 → ArtinGaloisNs2632 c → c • x ∈ D.P) ∧ (∀ j, (D.F j).IsHomogeneous D.δ) ∧
  ∀ E : IntermediateField ℚ σ.Q, CoreArithmeticNs2824 E D.I D.F → ∃ (t : ℕ) (G : Fin (D.M + 1) → Fin (D.M + 1) → ArtinGaloisNs1316 D.M σ.Q), ∀ i,
    X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E
def IsMatrixLinearEventuallyPred20 : Prop := ∀ (σ : CoreArithmeticNs3364) (T : Type) (c : ℕ → σ.I → T → Prop), (∀ n, ∀ᶠ i in σ.U, ∃ t, ∀ m ≤ n, c m i t) →
  ∃ t : σ.I → T, ∀ n, ∀ᶠ i in σ.U, c n i (t i)
def IsCardExistsPred114 : Prop := ∀ (k Q : Type) [Field k] [Field Q] [IsAlgClosed Q] [Algebra k Q] (E : IntermediateField k Q) M δ (I : Ideal (ArtinGaloisNs1316 M Q))
  (F : Fin (M + 1) → ArtinGaloisNs1316 M Q) (Y : Set (Fin (M + 1) → Q)), I.IsPrime → Hom I → (∀ j, (F j).IsHomogeneous δ) →
  (∀ x : Fin (M + 1) → Q, I ≤ polyIdealPrimeDef Q x → matrix_linear_exists_lem_20 F x = 0 → x = 0) → (∀ (G : ArtinGaloisNs1316 M Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ Y, eval x G ≠ 0) →
  (∀ x ∈ Y, I ≤ polyIdealPrimeDef Q x ∧ (∀ j, x j ∈ E) ∧ ∃ c : Q, c ≠ 0 ∧ ∀ j, c * matrix_linear_exists_lem_20 F x j ∈ E) →
  ∃ (c : Q) (F' : Fin (M + 1) → ArtinGaloisNs1316 M Q), c ≠ 0 ∧ (∀ j, (F' j).IsHomogeneous δ ∧ F' j - C c * F j ∈ I) ∧ CoreArithmeticNs2824 E I F'
def MvpolyPolyCoeffStruct60 : Prop := ∀ σ (D : ArtinGaloisNs2300 σ), D.IsMatrixLinearExistsPred170 → ∃ σ', Nonempty (ArtinGaloisNs636 σ')
def MatrixLinearNs796 : Prop := ∀ σ (D : ArtinGaloisNs636 σ), ∃ C ≠ ⊤, ∀ x ∈ D.P, σ.artinGaloisDef_1432 x ≤ C
def IsMatrixLinearNeZeroPred50 : Prop := ∀ (σ : CoreArithmeticNs3364) (T : Set σ.Q), (∀ a ∈ T, ArtinGaloisNs2632 a ∧ σ.artinGaloisDef_1432 ![1, a] ≠ ⊤) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L]
  (e : L →+* σ.Q) n (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), SchemesCurvesNs954 ℚ D y → (∀ i, e (y i) ∈ T) →
  (∀ u ∈ U, IsInfPlaceFinPlaceExistsPred4 D u ≠ 0 ∧ ∀ i, e (u i) ∈ T) → σ.IsArtinGaloisEventuallyPred4 (fun u : U => e (IsInfPlaceFinPlaceExistsPred4 D u.1)) (fun u i => e (u.1 i)) 0
def MatrixLinearNs1854 : Prop := ∀ σ (D : ArtinGaloisNs636 σ), ∃ (A : MatrixLinearNs42 D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.P) → CoreArithmeticNs146 D.J D.κ x → σ.artinGaloisDef_1432 (C *ᵥ sum_iff_lem_44 (A.P a) x) ≤ C₀
def matrix_linear_le_lem_1954 : Prop := MatrixLinearStruct122 → MatrixLinearNs796 → IsMatrixLinearNeZeroPred50 → IsCompactNormExistsPred → MatrixDetSumStruct18 → MatrixLinearNs1854
def IsFinrankEqPred8 : Prop := ∀ (σ : CoreArithmeticNs3364) (r m : ℕ) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) σ.Q) (w : Fin m → Fin 2 × Fin r → Fin r → σ.Q)
  (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ≥0∞), C.det ≠ 0 → (∀ l h, (of fun i => w l (h, i)).det ≠ 0 ∧ (of fun i => w l (π l (h, i))).det ≠ 0) →
  (∀ i : Fin m → Fin 2 × Fin r, σ.artinGaloisDef_1432 (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) →
  ∑ l, σ.artinGaloisDef_1432 ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * Θ
def CoreArithmeticNs3844 : Prop := ∀ σ (D : ArtinGaloisNs636 σ), ∃ (A : MatrixLinearNs42 D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : ArtinGaloisNs1316 D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.P ∧
    ∀ a, ∀ z ∈ ({x, matrix_linear_exists_lem_20 D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.artinGaloisDef_1432 (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def IsArtinGaloisEqPred320 : Prop := MatrixLinearStruct122 → IsMatrixLinearEventuallyPred20 → IsFinrankEqPred8 → MatrixLinearNs1854 → CoreArithmeticNs3844
def IsPolynomialRingsEqPred1350 : Prop := MatrixLinearStruct122 → IsCardExistsPred114 → MatrixLinearNs796 → CoreArithmeticNs3844 → ∀ σ, IsEmpty (ArtinGaloisNs636 σ)

theorem core_arithmetic_prop_lem_1362 (red : IsArtinGaloisExistsPred504) (norm_integral_eq_of_measurable_lem : MatrixLinearNs2598) (artin_galois_eq_lem_4852 : MatrixLinearStruct122) (sat : IsMatrixLinearEventuallyPred20) (polynomial_rings_prop_lem_664 : IsCardExistsPred114) (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (hb : MatrixLinearNs796) (integralDef_28 : IsMatrixLinearNeZeroPred50) (loc : IsCompactNormExistsPred) (core_arithmetic_eq_lem_8186 : MatrixDetSumStruct18)
    (core_arithmetic_ne_zero_lem_70 : matrix_linear_le_lem_1954) (det : IsFinrankEqPred8) (cr : IsArtinGaloisEqPred320) (en : IsPolynomialRingsEqPred1350) : Uniform2 := by_contra fun h => by
  obtain ⟨σ, ⟨D⟩⟩ := red h
  obtain ⟨D, c⟩ := norm_integral_eq_of_measurable_lem σ D
  obtain ⟨σ, ⟨G⟩⟩ := matrixLinearDef_1116 σ D c
  exact (en artin_galois_eq_lem_4852 polynomial_rings_prop_lem_664 hb (cr artin_galois_eq_lem_4852 sat det (core_arithmetic_ne_zero_lem_70 artin_galois_eq_lem_4852 hb integralDef_28 loc core_arithmetic_eq_lem_8186)) σ).false G

end
end MatrixLinearNs2160
