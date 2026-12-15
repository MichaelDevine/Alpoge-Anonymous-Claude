import Proofs.WittSubspace.MatrixLinearNs2554ComplexAnalyticNs58
import Proofs.ArtinGalois.SConvexMeasureNs1988
import Proofs.ArtinGalois.ArtinGaloisNs2846MvpolyPolyCoeff
set_option autoImplicit false

namespace CoreArithmeticNs1970
open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs Matrix MatrixLinearNs2160 PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm NumberField MatrixLinearNs2554
open Fintype (card)
open Module (finrank)
noncomputable section
theorem polynomial_rings_exists_lem_350 {M δ : ℕ} {g : MatrixLinearStruct196 M → MatrixLinearStruct196 M} {z : MatrixLinearStruct196 M} (d : 2 ≤ δ) (h : MatrixLinearStruct196 M → ℝ) (a : ∃ c : ℝ, ∀ n, h (g^[n] z) ≤ δ ^ n + c) :
    ∃ n, h z ≤ 2 ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 := AbelianHeightsNs384.CoreArithmeticNs3798.abelian_heights_le_lem_94 d (a.imp fun c a n => by have := a n; push_cast; linarith)
abbrev IsFinrankEqPred8 : Prop := MatrixLinearNs2554.IsFinrankEqPred8
abbrev IsCompactNormExistsPred : Prop := MatrixLinearNs2554.IsCompactNormExistsPred
class MatrixLinearNs16 where
  K : WittSubspaceNs70
  ω : ℝ
  one : 1 ≤ ω
abbrev PolynomialRingsStruct12 [π : MatrixLinearNs16] : Type := π.K.F
def IsTotDegExistsPred4 : Prop := ∀ (E₀ : Type) [Field E₀] [NumberField E₀] (j : E₀ →+* ArtinGaloisStruct462) (K : WittSubspaceNs70) (g : ℕ) (Δ : ℝ), finrank ℚ E₀ ≤ g → ArtinGaloisNs2890.discrLogAbsDef_2 E₀ ≤ g →
  finrank ℚ K.F + ArtinGaloisNs2890.discrLogAbsDef_2 K.F ≤ Δ → ∃ E : WittSubspaceNs70, (∀ a, j a ∈ E.F) ∧ K.F ≤ E.F ∧ finrank ℚ E.F + ArtinGaloisNs2890.discrLogAbsDef_2 E.F ≤ (T 2 g : ℕ) * Δ
def MvpolyPolyInfPlaceStruct : Prop := ∀ (E Λ B : Type) [Field E] [NumberField E] [Fintype Λ] [Fintype B] (n g : ℕ) (mu : Λ → E) (y : Fin n → E)
  (u : B → Fin n → MvPolynomial (Fin n ⊕ Λ) ℤ) (H Δ : ℝ) (N : ℕ), n + card Λ + card B ≤ g → finrank ℚ E + ArtinGaloisNs2890.discrLogAbsDef_2 E ≤ Δ →
  (∀ l, (minpoly ℚ (mu l)).natDegree ≤ g) → 0 < N → N ≤ g → (∀ l, IsIntegral ℤ (N * mu l) ∧ ∀ v : InfinitePlace E, v (mu l) ≤ N) → (∀ β i, Bounded2 g (u β i)) → 0 ≤ H →
  (∀ i, ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, y i] ≤ H) → ¬ Exceptional (T 20 g) y → ∀ (v : B → Fin n → E) (j : B → E), (∀ β i, v β i = aeval (Sum.elim y mu) (u β i)) →
  (∀ β, j β ≠ 0 ∧ j β = (of fun a i => aeval (Sum.elim y mu) (pderiv (.inl a) (u β i)) / v β i).det) →
    ∀ α β, artin_galois_lt_of_sum_lem (fun p => Real.log (norm_integral_eq_of_measurable_lem p)) j v α β ≤ finrank ℚ E * (H + (T 30 g : ℕ) * Δ)
def ComplexAnalyticNs108 : Prop := ∀ (L κ Λ ι 𝒜 : Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype Λ] [Finite ι] [Fintype 𝒜] (n g e : ℕ) D
  (w : κ → L) (S : Fin (n + 1) → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (r l : 𝒜 → ℕ)
  (p : ∀ a, Fin (r a) → MvPolynomial (κ ⊕ Λ) ℤ) (q : MvPolynomial (κ ⊕ Λ) ℤ) (s : ∀ a, Fin (l a) → MvPolynomial κ ℤ),
  SchemesCurvesNs954 ℚ D (w ∘ S) → B.ConvexMeasureNs1988 g (w ∘ S) w → card Λ + e + ∑ a, (r a + l a) ≤ g → 0 < e → (∀ a, Bounded2 g (F a)) → Bounded2 g q →
  (∀ a, (∀ i, Bounded2 g (p a i)) ∧ ∀ i, Bounded2 g (s a i)) → (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) →
  aeval (Sum.elim w fun l => (lam l : L)) q ≠ 0 → (∀ a i, MatrixLinearNs2330 D (aeval (Sum.elim w fun l => (lam l : L)) (p a i) /
    aeval (Sum.elim w fun l => (lam l : L)) q) e (valDef_34 · fun k => aeval w (s a k))) →
  ∃ mu : Λ → ArtinGaloisStruct462, (∀ x : κ → ArtinGaloisStruct462, Specialises w x → ∀ a, aeval (Sum.elim x mu) (F (some a)) = 0) ∧
    ∀ (K : WittSubspaceNs70) (x : κ → K.F) (H Δ : ℝ), finrank ℚ K.F + ArtinGaloisNs2890.discrLogAbsDef_2 K.F ≤ Δ → 1 ≤ H → Specialises w x → ¬ Exceptional (W g) (x ∘ S) → (∀ l, ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, x l] ≤ H) →
      aeval (Sum.elim (fun l => (x l : ArtinGaloisStruct462)) mu) (F none) ≠ 0 ∧ ∀ a (β : Finset κ), (∀ O : ValuationSubring K.F, (∀ l ∈ β, x l ∈ O) →
        ∃ ξ : MvPolynomial κ ℤ, valDef_34 O (fun k => aeval x (s a k)) = O.valuation (aeval x ξ) ^ e) → e * affineHeight (fun i => aeval (Sum.elim (fun l => (x l : ArtinGaloisStruct462)) mu) (p a i)) ≤
          ArtinGaloisNs2890.logHeightFinrankDef_2 (fun k => aeval x (s a k)) + e * ((β.card + 1) * H + (W g : ℕ) * Δ)

def MatrixDetSumStruct18 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : S.ConvexMeasureNs1988 ℚ Ω) (t : ℕ) (G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → ArtinGaloisNs1316 Φ.M Ω),
  (∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) → ∃ (A : MatrixLinearNs42 Φ.I) (w : Fin 2 → ℕ),
  (∀ a, w a ≤ (Φ.M + 1) * (t + Φ.δ + 3)) ∧ ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧
    ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L] [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), SchemesCurvesNs954 ℚ D y →
    CoreArithmeticNs146 Φ.I Φ.κ x → (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      MatrixLinearNs2330 D (η * (C.map (algebraMap Ω L) *ᵥ sum_iff_lem_44 (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (valDef_34 O (algebraMap Ω L ∘ Φ.b)) ^ ((Φ.s + 1) * Φ.δ ^ ν) * ∏ i, valDef_34 O ((matrix_linear_exists_lem_20 Φ.F)^[ν] (x i)) ^ w a
variable [MatrixLinearNs16]
def PolynomialRingsNs1906 {M : ℕ} (g : MatrixLinearStruct196 M → MatrixLinearStruct196 M) (δ l : ℕ) (z : MatrixLinearStruct196 M) : Prop := ∃ c : ℝ, ∀ n, l * affineHeight (g^[n] z) ≤ MatrixLinearNs16.ω * δ ^ n + c
namespace PolynomialRingsNs1906
variable {M M' δ l l' : ℕ} {g : MatrixLinearStruct196 M → MatrixLinearStruct196 M} {g' : MatrixLinearStruct196 M' → MatrixLinearStruct196 M'} {z : MatrixLinearStruct196 M}
theorem mvpoly_poly_eq_lem_20 : PolynomialRingsNs1906 g δ 0 z := ⟨0, fun n => by simpa using mul_nonneg (zero_le_one.trans MatrixLinearNs16.one) (by positivity)⟩
theorem mono (q : l' ≤ l) : PolynomialRingsNs1906 g δ l z → PolynomialRingsNs1906 g δ l' z := fun ⟨c, a⟩ => ⟨c, fun n =>
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q) (witt_subspace_le_lem_930 _)).trans (a n)⟩
theorem abs_le_lem_10 (m : ℕ) : PolynomialRingsNs1906 g δ l z → PolynomialRingsNs1906 g^[m] (δ ^ m) l z := fun ⟨c, a⟩ => ⟨c, fun n => by
  rw [← Function.iterate_mul, Nat.cast_pow, ← pow_mul]; exact a _⟩
theorem next (d : 0 < δ) : PolynomialRingsNs1906 g δ (δ * l) z → PolynomialRingsNs1906 g δ l (g z) := fun ⟨c, a⟩ => ⟨c / δ, fun n => by
  have a := a (n + 1)
  rw [Function.iterate_succ_apply, pow_succ, Nat.cast_mul] at a
  rw [← sub_le_iff_le_add', le_div_iff₀ (Nat.cast_pos.2 d)]
  linarith⟩
theorem map {Z : MatrixLinearStruct196 M → MatrixLinearStruct196 M' → Prop} (st : ∀ v w, Z v w → Z (g v) (g' w)) {C : ℝ} (b : ∀ v w, Z v w → affineHeight w ≤ affineHeight v + C) {w : MatrixLinearStruct196 M'}
    (m : Z z w) : PolynomialRingsNs1906 g δ l z → PolynomialRingsNs1906 g' δ l w := fun ⟨c, a⟩ => ⟨c + l * C, fun n => by
  have : Z (g^[n] z) (g'^[n] w) := n.rec m fun n i => by simp only [Function.iterate_succ_apply']; exact st _ _ i
  linarith [mul_le_mul_of_nonneg_left (b _ _ this) l.cast_nonneg, a n]⟩
theorem abelian_heights_le_lem_94 (d : 2 ≤ δ) (h : MatrixLinearStruct196 M → ℝ) {C : ℝ} (b : ∀ v, h v ≤ affineHeight v + C) :
    PolynomialRingsNs1906 g δ 1 z → ∃ n, h z ≤ 2 * MatrixLinearNs16.ω ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 * MatrixLinearNs16.ω := fun ⟨c, a⟩ => by
  have p : 0 < MatrixLinearNs16.ω := one_pos.trans_le MatrixLinearNs16.one
  refine (CoreArithmeticNs1970.polynomial_rings_exists_lem_350 (g := g) d (fun v => h v / MatrixLinearNs16.ω) ⟨(c + C) / MatrixLinearNs16.ω, fun n => ?_⟩).imp fun n t => t.imp (div_le_iff₀ p).1 fun t => ?_
  · have := a n
    rw [add_div' _ _ _ p.ne']
    exact div_le_div_of_nonneg_right (by push_cast at this; linarith [b (g^[n] z)]) p.le
  rwa [← add_div, ← mul_div_assoc, div_add' _ _ _ p.ne', div_le_div_iff_of_pos_right p] at t
end PolynomialRingsNs1906
structure PolynomialRingsNs2078 (M κ δ : ℕ) where
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (ArtinGaloisNs1316 M ArtinGaloisStruct462)
  prime : I.IsPrime
  hom : Hom I
  dim : Algebra.trdeg ArtinGaloisStruct462 (ArtinGaloisNs1316 M ArtinGaloisStruct462 ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → ArtinGaloisNs1316 M ArtinGaloisStruct462
  artin_galois_eq_lem_1890 : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : MatrixLinearStruct196 M, I ≤ polyIdealPrimeDef ArtinGaloisStruct462 x → matrix_linear_exists_lem_20 F x = 0 → x = 0
namespace PolynomialRingsNs2078
variable {M κ δ : ℕ} (D : PolynomialRingsNs2078 M κ δ)
def P (l : ℕ) : Set (MatrixLinearStruct196 M) := {x | x ≠ 0 ∧ D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 x ∧ (∀ j, ∃ q : PolynomialRingsStruct12, x j = q) ∧ PolynomialRingsNs1906 (matrix_linear_exists_lem_20 D.F) δ l x}
theorem norm_sum_le_lem {l l' : ℕ} (h : l' ≤ l) : D.P l ⊆ D.P l' := fun _ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.mono h⟩
theorem polynomial_rings_eq_lem_1114 {l : ℕ} {x : MatrixLinearStruct196 M} {c : ArtinGaloisStruct462} (h : c ≠ 0) : PolynomialRingsNs1906 (matrix_linear_exists_lem_20 D.F) δ l x → PolynomialRingsNs1906 (matrix_linear_exists_lem_20 D.F) δ l (c • x) :=
  PolynomialRingsNs1906.map (Z := fun v w => ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, a, b⟩ => ⟨c ^ δ, pow_ne_zero _ a, b ▸ PolynomialRingsNs6.artin_galois_eq_of_mvpoly_poly_lem_38 D.artin_galois_eq_lem_1890 c v⟩)
    (fun v _ ⟨c, a, b⟩ => by rw [b, witt_subspace_eq_lem_554 _ a, add_zero]) ⟨c, h, rfl⟩
def MatrixLinearNs2764 (G : ℕ) (H : ArtinGaloisNs1316 M ArtinGaloisStruct462) : Prop := H ∉ D.I ∧ ∃ e ≤ G, H.IsHomogeneous e
def CoreArithmeticNs3878 (G : ℕ) (Y : Set (MatrixLinearStruct196 M)) : Prop := ∀ H, D.MatrixLinearNs2764 G H → ∃ x ∈ Y, eval x H ≠ 0
structure ConvexMeasureSitesNs2 (k G : ℕ) : Prop where
  le : M + δ ≤ k
  cut : ∀ x : MatrixLinearStruct196 M, (∀ P ∈ D.I, P.totalDegree ≤ k → eval x P = 0) → D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 x
  artin_galois_exists_of_submodule_lem : ∀ x ∈ D.P 0, ∃ c : ArtinGaloisStruct462, c • matrix_linear_exists_lem_20 D.F x ∈ D.P 0
  dense : D.CoreArithmeticNs3878 G (D.P G)
  deg : finrank ℚ PolynomialRingsStruct12 + ArtinGaloisNs2890.discrLogAbsDef_2 PolynomialRingsStruct12 ≤ MatrixLinearNs16.ω
theorem ConvexMeasureSitesNs2.next {D : PolynomialRingsNs2078 M κ δ} {k G l : ℕ} (o : D.ConvexMeasureSitesNs2 k G) {x : MatrixLinearStruct196 M} (h : x ∈ D.P (δ * l)) : ∃ c : ArtinGaloisStruct462, c • matrix_linear_exists_lem_20 D.F x ∈ D.P l :=
  (o.artin_galois_exists_of_submodule_lem x (D.norm_sum_le_lem (Nat.zero_le _) h)).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1,
    D.polynomial_rings_eq_lem_1114 (left_ne_zero_of_smul a.1) (h.2.2.2.next (two_pos.trans_le D.two))⟩
def CombinatoricsGraphNs978 : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra ArtinGaloisStruct462 L] (x : Fin (M + 1) → L) (φ : L →ₐ[ArtinGaloisStruct462] L)
  (V : Submodule ArtinGaloisStruct462 L), polyIdealPrimeDef ArtinGaloisStruct462 x = D.I → adjoin ArtinGaloisStruct462 (Set.range x) = ⊤ → φ ∘ x = matrix_linear_exists_lem_20 D.F x →
  (∀ a ∈ V, ∀ O : ValuationSubring L, Over ArtinGaloisStruct462 O → O.valuation a ≤ valDef_34 O x) → V.map φ.toLinearMap ≤ V ^ δ →
    V ≤ Submodule.span ArtinGaloisStruct462 (Set.range x)
def AbelianHeightsNs112 (g : Matrix (Fin (M + 1)) (Fin (M + 1)) ArtinGaloisStruct462) (U : ℝ) : Prop := ∀ x ∈ D.P 1, affineHeight (g *ᵥ x) ≤ U
end PolynomialRingsNs2078
def IsMatrixLinearEqPred320 (P : ∀ {M κ δ : ℕ}, PolynomialRingsNs2078 M κ δ → ℕ → ℕ → Prop) : Prop := ∀ M κ δ (D : PolynomialRingsNs2078 M κ δ) k G, D.ConvexMeasureSitesNs2 k G → P D k G
def IsSubmoduleExistsPred104 : Prop := IsMatrixLinearEqPred320 fun {M _ δ} D k _ => ∃ t ≤ T 6 k, ∃ G : Fin (M + 1) → Fin (M + 1) → ArtinGaloisNs1316 M ArtinGaloisStruct462, ∀ i,
  X i ^ (t + δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t
structure MvpolyPolyIdealStruct146 {M κ δ : ℕ} (D : PolynomialRingsNs2078 M κ δ) (k j G : ℕ) (U : ℝ) where
  (s t q : ℕ)
  le : s + t ≤ k
  b : Fin s → PolynomialRingsStruct12
  low : ∀ i, ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, b i] ≤ k * U
  S : Fin q ↪ Fin s
  gen : ¬ Exceptional G (b ∘ S)
  Ω : Type
  [polynomialRingsDef_528 : Field Ω]
  [matrix_linear_eventually_lem_106 : CharZero Ω]
  β : Fin s → Ω
  top : adjoin ℚ (Set.range β) = ⊤
  lin_indep_exists_lem : B.ConvexMeasureNs1988 j (β ∘ S) β
  I : Ideal (ArtinGaloisNs1316 M Ω)
  hom : Hom I
  polynomial_rings_eq_lem_2166 : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (ArtinGaloisNs1316 M Ω ⧸ I) = (κ + 1 : ℕ)
  f : Fin (M + 1) → (Fin (M + 1) → Fin (δ + 1)) → Fin s
  c : Fin (M + 1) → Fin (M + 1) → (Fin (M + 1) → Fin (t + 1)) → Fin s
  maps : ∀ P ∈ I, bind₁ (fun i => C.matrixLinearDef_1116 (β ∘ f i)) P ∈ I
  matrix_linear_eq_lem_3490 : ∀ i, X i ^ (t + δ) - ∑ l, C.matrixLinearDef_1116 (β ∘ c i l) * C.matrixLinearDef_1116 (β ∘ f l) ∈ I
  sp : ∃ a : ArtinGaloisStruct462, a ≠ 0 ∧ ∀ i, C.matrixLinearDef_1116 (fun μ => (b (f i μ) : ArtinGaloisStruct462)) - MvPolynomial.C a * D.F i ∈ D.I ∧
    X i ^ (t + δ) - ∑ l, C.matrixLinearDef_1116 (fun μ => (b (c i l μ) : ArtinGaloisStruct462)) * C.matrixLinearDef_1116 (fun μ => (b (f l μ) : ArtinGaloisStruct462)) ∈ D.I
  e : Fin (κ + 1) ↪ Fin (M + 1)
  ind : ∀ P : ArtinGaloisNs1316 κ ArtinGaloisStruct462, rename e P ∈ D.I → P = 0
  Δ : ArtinGaloisNs1316 M ArtinGaloisStruct462
  off : D.MatrixLinearNs2764 k Δ
  matrix_linear_nonempty_lem_12 : ∀ m, ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), CoreArithmeticNs146 I κ x ∧
    (∀ i, x i (e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (e p.2.succ)) ∧
    (∀ i l, AlgOfSize j (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (e p.succ)) (x i l)) ∧
    ∀ z : Fin m → MatrixLinearStruct196 M, (∀ i, D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 (z i) ∧ z i (e 0) = 1 ∧ eval (z i) Δ ≠ 0) →
      Specialises (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim (fun i => (b i : ArtinGaloisStruct462)) z.uncurry)
attribute [instance] MvpolyPolyIdealStruct146.polynomialRingsDef_528 MvpolyPolyIdealStruct146.matrix_linear_eventually_lem_106
def IsArtinGaloisExistsPred554 : Prop := IsMatrixLinearEqPred320 fun D k G => T 40 k ≤ G → ∀ (U : ℝ) (G₀ : ℕ → ℕ), 1 ≤ U → D.AbelianHeightsNs112 1 U → Monotone G₀ → (∀ x, T 60 x ≤ G₀ x) →
  ∃ j, T 40 k ≤ j ∧ j ≤ G₀^[T 42 k] k ∧ Nonempty (MvpolyPolyIdealStruct146 D (T 40 k) j (G₀ j) U)
structure CoreArithmeticNs1482 {M κ δ : ℕ} (D : PolynomialRingsNs2078 M κ δ) (j m G : ℕ) (Θ : ℝ) where
  A : MatrixLinearNs42 D.I
  le : A.e + A.r 0 + A.r 1 ≤ j
  C : ∀ a, Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) ArtinGaloisStruct462
  det : ∀ a, (C a).det ≠ 0
  ArtinGaloisNs636 : ∀ l, (Fin l → MatrixLinearStruct196 M) → Prop
  nil : ArtinGaloisNs636 0 Fin.elim0
  smul : ∀ l x (c : Fin l → ArtinGaloisStruct462), (∀ i, c i ≠ 0) → ArtinGaloisNs636 l x → ArtinGaloisNs636 l fun i => c i • x i
  snoc : ∀ l < m, ∀ x, ArtinGaloisNs636 l x → ∃ H, D.MatrixLinearNs2764 G H ∧ ∀ z ∈ D.P G, eval z H ≠ 0 → ArtinGaloisNs636 (l + 1) (Fin.snoc x z)
  ht : ∀ x, ArtinGaloisNs636 m x → ∀ a, affineHeight (C a *ᵥ sum_iff_lem_44 (A.P a) x) ≤ Θ
def MatrixLinearNs1854 : Prop := IsMatrixLinearEqPred320 fun D k G => ∀ (k' j m G₀ : ℕ) (U : ℝ), k ≤ k' → k' ≤ j → T 50 j ≤ m → W (W m) ≤ G₀ → W (W (W m)) ≤ G → 1 ≤ U → D.AbelianHeightsNs112 1 U →
  MvpolyPolyIdealStruct146 D k' j G₀ U → Nonempty (CoreArithmeticNs1482 D (T 50 j) m (W (W (W m))) ((T 7 k' : ℕ) * U + (W (W m) : ℕ) * MatrixLinearNs16.ω))
def ArtinGaloisNs842 {M κ δ : ℕ} (D : PolynomialRingsNs2078 M κ δ) (j : ℕ) (ε : ℝ) : Prop := ∃ (A : MatrixLinearNs42 D.I) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) ArtinGaloisStruct462)
  (Y : Finset (MatrixLinearStruct196 M)), A.e + A.r 0 + A.r 1 ≤ j ∧ Y.card ≤ T 14 j ∧ (∀ a, (B a).det ≠ 0) ∧ D.CoreArithmeticNs3878 (T 10 j) Y ∧ ∀ x ∈ Y, D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 x ∧
    ∀ a, ∀ z ∈ ({x, matrix_linear_exists_lem_20 D.F x} : Set (MatrixLinearStruct196 M)), affineHeight (B a *ᵥ fun i => eval z (A.P a i)) ≤ ε
def CoreArithmeticNs3844 : Prop := IsMatrixLinearEqPred320 fun D k G => ∀ j m G' (Θ : ℝ), k ≤ j → 0 < m → T 30 (j + m + G') ≤ G → 0 ≤ Θ → CoreArithmeticNs1482 D j m G' Θ →
  ArtinGaloisNs842 D j ((T 20 j : ℕ) * (Θ / m + 1))
def IsPolynomialRingsEqPred1350 : Prop := IsMatrixLinearEqPred320 fun D k _ => ∀ j (ε : ℝ), k ≤ j → MatrixLinearNs16.ω ≤ ε → D.CombinatoricsGraphNs978 → ArtinGaloisNs842 D j ε → ∃ g, g.det ≠ 0 ∧ D.AbelianHeightsNs112 g ((T 40 j : ℕ) * ε)
end
def IsDetExistsPred32 : Prop := ∀ [MatrixLinearNs16] M κ δ k (D : PolynomialRingsNs2078 M κ δ), 2 ≤ k → D.ConvexMeasureSitesNs2 k (ack 7 k) → D.CombinatoricsGraphNs978 → D.AbelianHeightsNs112 1 (k * ((ack 7 k : ℕ) * MatrixLinearNs16.ω)) →
  ∃ g, g.det ≠ 0 ∧ D.AbelianHeightsNs112 g ((ack 7 k : ℕ) * MatrixLinearNs16.ω / k)

end CoreArithmeticNs1970
