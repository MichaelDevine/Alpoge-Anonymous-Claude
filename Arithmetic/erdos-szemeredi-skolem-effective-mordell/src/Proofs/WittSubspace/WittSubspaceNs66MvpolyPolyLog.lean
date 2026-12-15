module
public import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsNs1506
public import Proofs.WittSubspace.WittSubspaceNs66MvpolyPolyInf
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.MatrixLinear.PolynomialRingsNs86MatrixLinear144

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open AbcStatement NumberField Height MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310 Arithmetic2.V.WittSubspaceNs1084
open Fintype (card)

def IsMvpolyPolyLogHeightLePred (E : ℕ → ℕ) (q : ∀ P : Pair, (Fin P.n → Fin (P.M + 1)) → Prop) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (z : P.K), q P T → IsWittSubspaceLePred70 g P T → IsWittSubspaceLePred178 g 𝒞 →
    (∀ i, Bounded2 g (p i)) → (∀ i, z * f i = aeval P.x (p i)) → ∀ y : Fin (P.M + 1) → ℚ, Specialises P.x y →
      Exceptional (E g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y + (k + 1 / (g + 1) : ℝ) * logHeight y + E g

def IsWittSubspaceEqPred396 : Prop :=
  IsMvpolyPolyLogHeightLePred (fun g => tower 3 (10 ^ 23 * (g + 1) ^ 60)) fun P T => AlgebraicIndependent ℚ (P.x ∘ T)

def IsMvpolyPolyDerivExistsPred34 : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → Bounded2 g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
        Bounded2 (tower 3 (10 ^ 26 * (g + 1) ^ 30)) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ (tower 3 (10 ^ 26 * (g + 1) ^ 30) : ℕ)

variable (E : ℕ → ℕ)

def IsMvpolyPolyNeZeroPred54 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded2 (2 ^ 2 ^ g) (ρ i)) → (∀ k, Bounded2 g (p k) ∧ Bounded2 g (q k)) →
    ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (u : κ → ℚ) (v' : σ → κ → ℚ),
      Tangent2 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → κ) (b : FinitePlace ℚ → σ → κ),
        (∀ w, matrixDetDef_4 u v' (a w) ≠ 0) → (∀ w, matrixDetDef_4 u v' (b w) ≠ 0) →
        infPlaceFinPlaceDef_4 (matrixDetDef_4 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def IsMvpolyPolyLogHeightExistsPred48 : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  Bounded2 g Φ → ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded2 (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + E g

def IsWittSubspaceMemPred16 (e : ℕ) (P : Pair) {F : Type} [Field F] (z : CoreArithmeticNs62 P.K F) : Prop :=
  ∀ f, QuotOfSize e P.x f → f ∈ z.A

variable (a : ℕ) (G : ℕ → ℕ)

def IsWittSubspaceExistsPred260 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), P.M + 1 ≤ a → IsWittSubspaceLePred70 g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
    ∃ z : CoreArithmeticNs62 P.K F, IsWittSubspaceMemPred16 g P z ∧ ∀ b, P.x b ∈ z.A ∧ z.val (P.x b) = y b

def IsMvpolyPolyDerivExistsPred30 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), IsWittSubspaceLePred70 g P T →
  (∀ b, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, Bounded2 ((g + 1) ^ 2) R ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) R = 0 ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (pderiv none R) ≠ 0) ∧
  (IsWittSubspaceEqPred632 P T → (∀ u j, QuotOfSize g P.x u → QuotOfSize (G g) P.x (P.deriv_sum_eq_of_coeff_lem j u)) ∧
    ∀ u, (∀ i, QuotOfSize g P.x (u i)) → QuotOfSize (G g) P.x (P.matrixDetDef_90 u))

def IsWittSubspaceExistsPred70 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f), f ≠ 0 → IsWittSubspaceLePred70 g P T → IsWittSubspaceEqPred632 P T → IsWittSubspaceLePred178 g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K), n ≤ g ^ 3 ∧ R ≤ 2 ^ G g ∧ (∀ i, QuotOfSize (G g) P.x (f i)) ∧
    0 < R ∧ (∀ a i, QuotOfSize g P.x (u a i)) ∧ (∀ a, P.matrixDetDef_90 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F), IsWittSubspaceMemPred16 (G g) P z →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.matrixDetDef_90 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (IsArtinGaloisLePred110 : Fin m → InfinitePlace F → Fin n) (h_fin_place_finite_hyp_6 : Fin m → FinitePlace F → Fin n),
        InfPlaceFinPlaceStruct12 k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.matrixDetDef_90 (u a)))
          (fun a i => z.val (u a i)) (IsInfPlaceFinPlaceFinPlaceExistsPred P fun b => z.val (P.x b)) IsArtinGaloisLePred110 h_fin_place_finite_hyp_6

def IsLogHeightNeZeroPred2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), IsWittSubspaceLePred70 g P T → IsWittSubspaceEqPred632 P T → card B ≤ g ^ 3 → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.matrixDetDef_90 (u β) ≠ 0) → ∀ z : CoreArithmeticNs62 P.K ℚ, IsWittSubspaceMemPred16 (G g) P z →
    (Exceptional (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + E g

def IsWittSubspaceEqPred754 : Prop := ∀ E, IsMvpolyPolyInfPlaceNeZeroPred2 E → IsMvpolyPolyNeZeroPred54 fun g => E ((g + 1) ^ 3) + 1
def IsMonoEqPred : Prop := ∀ E G, Monotone G → IsInfPlaceFinPlaceLogHeightExistsPred G → IsMvpolyPolyNeZeroPred54 E →
  IsMvpolyPolyLogHeightExistsPred48 fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def IsWittSubspaceEqPred38 : Prop := PolynomialRingsNs86.IsMvpolyPolyIdealEqZeroPred → AbelianHeightsNs480 fun g => 2 ^ (10 * (g + 2) ^ 3)
def IsWittSubspaceEqPred690 : Prop := IsCoreArithmeticLePred296 → MatrixLinearNs1300 IsInfPlaceFinPlaceLogHeightExistsPred → IsWittSubspaceEqPred754 → IsMonoEqPred →
  (AbelianHeightsNs480 fun g => 2 ^ (10 * (g + 2) ^ 3)) → IsWittSubspaceEqPred1190 → IsMvpolyPolyDerivExistsPred34
def IsWittSubspaceEqPred556 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → IsMvpolyPolyDerivExistsPred30 G → PolynomialRingsNs1758 a G → IsWittSubspaceExistsPred260 a G'
def IsWittSubspaceEqPred1510 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → IsMvpolyPolyDerivExistsPred30 G → IsWittSubspaceExistsPred70 G'
def IsWittSubspaceEqPred124 : Prop := ∀ E a G G', CoreArithmeticNs24 a G G' → IsMvpolyPolyDerivExistsPred30 G → IsMvpolyPolyNeZeroPred54 E →
  IsLogHeightNeZeroPred2 (fun g => E (2 * (g + 1) ^ 4)) G'
def IsWittSubspaceEqPred424 : Prop := IsCoreArithmeticLePred296 → CombinatoricsGraphNs824 → IsFinrankAbsSumExistsPred2 → MatrixLinearNs1300 IsMvpolyPolyDerivExistsPred30 → MatrixLinearNs1300 PolynomialRingsNs1506 →
  IsPolynomialRingsEqPred690 → IsWittSubspaceEqPred556 → IsWittSubspaceEqPred1510 → IsWittSubspaceEqPred124 → IsWittSubspaceEqPred754 → IsWittSubspaceEqPred1190 →
  IsMvpolyPolyLogHeightLePred (fun g => tower 3 (10 ^ 23 * (g + 1) ^ 60)) IsWittSubspaceEqPred632
def IsWittSubspaceEqPred1324 : Prop := AbelianHeightsStruct214 → MatrixLinearNs2526.PolynomialRingsStruct226 → ∀ E q, IsMvpolyPolyLogHeightLePred E IsWittSubspaceEqPred632 → IsMvpolyPolyLogHeightLePred E q

end Arithmetic2.V.WittSubspaceNs66
