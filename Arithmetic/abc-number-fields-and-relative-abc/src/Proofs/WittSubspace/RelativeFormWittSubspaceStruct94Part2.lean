import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticEqPart8
import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyPred164Part2
import Proofs.PolynomialRings.CoreArithmeticNs6PolynomialRings530Part2

noncomputable section
namespace Arithmetic2.RelativeForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open AbcStatement (ht)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Arithmetic2.V.WittSubspaceNs60 (specialize WittSubspaceNs468 AbelianHeightsStateNs CoreArithmeticNs596)
open Arithmetic2.V.EffectiveForm (Bounded2 IsSumLePred28 CoreArithmeticNs3494)
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def WittSubspaceStruct94 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ) (J : ℝ),
  card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → (k + 2) ^ G y * mvpolyPolyIdealDef_30 (G y) F ≤ J →
    IsWittSubspaceNeZeroPred20 F ι κ n s k ((k + 2) ^ G y) J

def MvpolyPolyCoeffStruct18 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), mvpolyPolyIdealDef_30 (G (card ι + card κ + n + s)) F ≤ ρ * J →
    (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logHeightFinrankDef_2 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) → M ≠ 0 → logNorm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittSubspaceNs46 p), IsUnit (σ M) ∧ k < p ∧
      IsMvpolyPolyPropPred136 p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def IsMvpolyPolyExistsPred18 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k b a' κ E g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → n + k + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded2 g den →
  (∀ l, Bounded2 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    MvpolyPolyStruct200 den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ b * logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittSubspaceNs46 p), k < p → IsUnit (s M) →
      coeffDef_64 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      WittSubspaceNs468 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    CoreArithmeticNs596 κ (r * J) fun i => z (.inl (e i))

def IsMvpolyPolyExistsPred320 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → Bounded2 g den →
  (∀ l, Bounded2 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    MvpolyPolyStruct200 den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittSubspaceNs46 p), k < p → IsUnit (s M) →
      AbelianHeightsStateNs p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    CoreArithmeticNs596 κ (r * J) fun i => z (.inl (e i))

def IsMvpolyPolyIdealLePred20 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ ≤ a →
    𝒜.ArtinGaloisNs90 I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, MatrixLinearNs402 I c → IsWittPrimePropPred2 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → EffectiveForm.PolynomialRingsNs52.PolynomialRingsNs1084 g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ ExplicitInequalities.IsMvpolyPolyPropPred164 𝒜 I e (G g) δ C r ρ

def IsInfPlaceFinPlaceFinrankLePred12 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : ArtinGaloisNs80 γ s Φ Unit) I (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) (n g Q : ℕ), CoreArithmeticModelNs g 𝓜 I → 𝒞.PolynomialRingsNs10 g → 0 < s → 0 < n → n + s ≤ a →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, MatrixLinearNs402 I c → WittInjStruct 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * mvpolyPolyIdealDef_30 (G g) F ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) → MatrixLinearNs402 I c →
    WittSubspaceNs48.IsWittSubspacePropPred52 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g * J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.wittSubspaceDef_20 v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.wittSubspaceDef_20 v u (f₁ w) i) ≤ 1) →
    finrank ℚ F * J ≤ g * infPlaceFinPlaceDef_2 (𝒞.wittSubspaceDef_534 v u) f₀ f₁ → IsMvpolyPolyExistsPred246 (G g) (J / (Q + 1)) t

def IsWittSubspaceLePred44 : Prop := ∀ n b : ℕ, 0 < n → n ≤ b →
  CoreArithmeticNs6.IsPolynomialRingsPropPred16 (fun F _ _ ι κ _ _ => IsWittSubspaceNeZeroPred20 F ι κ) (CoreArithmeticNs6.polynomialRingsDef_530 n) n b (CoreArithmeticNs6.polynomialRingsDef_786 n b)

def IsWittSubspaceEqPred136 : Prop := IsWittSubspaceLePred44 → MatrixLinearNs1300 WittSubspaceStruct94
def CoreArithmeticNs3514 : Prop := MatrixLinearNs1300 ExplicitInequalities.MatrixDetLogStruct2 ∧ MatrixLinearNs1300 ExplicitInequalities.IsMvpolyPolyPrimeExistsPred60 ∧ MatrixLinearNs1300 ExplicitInequalities.InfPlaceFinPlaceStruct8
def IsWittSubspaceEqPred780 : Prop := WittSubspaceStruct50 → ∀ a G G', CoreArithmeticNs24 a G G' → WittSubspaceStruct94 G → MvpolyPolyCoeffStruct18 G'
def IsWittSubspaceLePred122 : Prop := WittSubspaceStruct50 → WittSubspaceStruct234 → ∀ a G G', CoreArithmeticNs24 a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) →
  MvpolyPolyCoeffStruct18 G → ExplicitInequalities.IsMvpolyPolyPrimeExistsPred60 G → ExplicitInequalities.MatrixDetLogStruct2 G → EffectiveForm.PolynomialRingsNs52.MvpolyPolyCoeffStruct52 G → IsMvpolyPolyExistsPred18 a G'
def PolynomialRingsNs1112 : Prop := WittSubspaceStruct50 → ∀ a G G', CoreArithmeticNs24 a G G' → EffectiveForm.PolynomialRingsNs52.IsWittMvpolyPolyExistsPred24 G →
  EffectiveForm.PolynomialRingsNs52.MvpolyPolyCoeffStruct52 G → IsMvpolyPolyExistsPred18 a G → IsMvpolyPolyExistsPred320 a G'
def IsWittSubspaceEqPred180 : Prop := WittSubspaceStruct50 → WittSubspaceNs136 → ∀ a G G', CoreArithmeticNs24 a G G' → IsMvpolyPolyExistsPred320 a G →
  ExplicitInequalities.InfPlaceFinPlaceStruct8 G → EffectiveForm.PolynomialRingsNs52.IsNatDegExistsPred10 G → IsWittPrimeNatDegLePred G → EffectiveForm.PolynomialRingsNs52.MvpolyPolyCoeffStruct52 G → IsSumLePred28 G →
  IsMvpolyPolyIdealLePred20 a G' (· = 1)
def IsWittSubspaceEqPred794 : Prop := WittSubspaceStruct50 → ExplicitInequalities.IsMvpolyPolyIdealLtPred4 → ∀ a G G', CoreArithmeticNs24 a G G' → EffectiveForm.PolynomialRingsNs52.IsMvpolyPolyExistsPred22 G →
  EffectiveForm.PolynomialRingsNs52.IsMvpolyPolyNatDegExistsPred16 G → IsWittMvpolyPolyExistsPred4 a G → IsMvpolyPolyIdealLePred20 a G (· = 1) → IsMvpolyPolyIdealLePred20 a G' fun _ => True
def IsWittSubspaceEqPred558 : Prop := WittSubspaceStruct50 → CoreArithmeticNs174.InfPlaceFinPlaceLogHeightStruct → ∀ a G G', CoreArithmeticNs24 a G G' → IsWittPrimeExistsPred8 a G →
  IsWittPrimeExistsPred G → (IsMvpolyPolyIdealLePred20 a G fun _ => True) → IsInfPlaceFinPlaceFinrankLePred12 a G'

structure WittSubspaceStruct28 : Prop where
  abelian_heights_prop_lem_146 : IsWittSubspaceEqPred136
  field : CoreArithmeticNs3514
  wide : IsWittSubspaceEqPred780
  core_arithmetic_prop_lem_2590 : IsWittSubspaceLePred122
  computable_eq_lem_998 : PolynomialRingsNs1112
  nat_deg_ne_zero_of_coeff_lem : IsWittSubspaceEqPred180
  cover : IsWittSubspaceEqPred794
  formula : IsWittSubspaceEqPred558

variable {a} in
theorem witt_subspace_prop_lem_432 (s : WittSubspaceStruct28) (abelian_heights_prop_lem_146 : IsWittSubspaceLePred44) (IsLogPrimeEqPred : WittSubspaceStruct50) (cancel : WittSubspaceStruct234)
    (denominator : WittSubspaceNs136) (lifts : ExplicitInequalities.IsMvpolyPolyIdealLtPred4) (sizes : CoreArithmeticNs174.InfPlaceFinPlaceLogHeightStruct) (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296)
    (abelian_heights_le_lem_190 : IsWittSubspaceLePred74) (height : MatrixLinearNs1300 IsSumLePred28) (mvpolyPolyDef_276 : MatrixLinearNs1300 EffectiveForm.PolynomialRingsNs52.MvpolyPolyCoeffStruct52)
    (witt_mvpoly_poly_le_lem_6 : MatrixLinearNs1300 EffectiveForm.PolynomialRingsNs52.IsWittMvpolyPolyExistsPred24) (mvpolyPolyDef_368 : MatrixLinearNs1300 EffectiveForm.PolynomialRingsNs52.IsNatDegExistsPred10) (input : MatrixLinearNs1300 IsWittPrimeNatDegLePred)
    (weights : MatrixLinearNs1300 EffectiveForm.PolynomialRingsNs52.IsMvpolyPolyExistsPred22) (base : MatrixLinearNs1300 EffectiveForm.PolynomialRingsNs52.IsMvpolyPolyNatDegExistsPred16) (cover : MatrixLinearNs1300 IsWittPrimeExistsPred)
    (core_arithmetic_eq_lem_21702 : IsWittMvpolyPolyExistsPred4 a (artinGaloisDef_40 a 5)) (family : IsWittPrimeExistsPred8 a (artinGaloisDef_40 a 6)) :
    CoreArithmeticNs3494 (artinGaloisDef_40 a 7) (IsInfPlaceFinPlaceFinrankLePred12 a) := by
  have up : ∀ i, CoreArithmeticNs24 a (artinGaloisDef_40 a i) (artinGaloisDef_40 a (i + 1)) := fun _ => core_arithmetic_eq_lem_17012 witt_subspace_eq_of_mvpoly_poly_lem_350 (Nat.lt_succ_self _)
  have leaf : ∀ {P}, MatrixLinearNs1300 P → ∀ j, P (artinGaloisDef_40 a (j + 1)) := fun h j => h a _ _ (core_arithmetic_eq_lem_17012 witt_subspace_eq_of_mvpoly_poly_lem_350 j.succ_pos)
  have submodule_mem_lem_284 : ∀ b Q, artinGaloisDef_40 a 2 (b + Q) ≤ (Q + 2) ^ artinGaloisDef_40 a 2 b := fun b Q => by
    have := abelian_heights_le_lem_190 a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have st := s.core_arithmetic_prop_lem_2590 IsLogPrimeEqPred cancel a _ _ (up 2) submodule_mem_lem_284
    (s.wide IsLogPrimeEqPred a _ _ (up 1) (leaf (s.abelian_heights_prop_lem_146 abelian_heights_prop_lem_146) 0)) (leaf s.field.2.1 1) (leaf s.field.1 1) (leaf mvpolyPolyDef_276 1)
  have mvpoly_poly_tot_deg_exists_lem_18 := s.nat_deg_ne_zero_of_coeff_lem IsLogPrimeEqPred denominator a _ _ (up 4) (s.computable_eq_lem_998 IsLogPrimeEqPred a _ _ (up 3) (leaf witt_mvpoly_poly_le_lem_6 2) (leaf mvpolyPolyDef_276 2) st)
    (leaf s.field.2.2 3) (leaf mvpolyPolyDef_368 3) (leaf input 3) (leaf mvpolyPolyDef_276 3) (leaf height 3)
  exact fun _ h => s.formula IsLogPrimeEqPred sizes a _ _ (convex_measure_le_lem_3640 witt_subspace_eq_of_mvpoly_poly_lem_350 h) family (leaf cover 5)
    (s.cover IsLogPrimeEqPred lifts a _ _ (up 5) (leaf weights 4) (leaf base 4) core_arithmetic_eq_lem_21702 mvpoly_poly_tot_deg_exists_lem_18)

end Arithmetic2.RelativeForm
