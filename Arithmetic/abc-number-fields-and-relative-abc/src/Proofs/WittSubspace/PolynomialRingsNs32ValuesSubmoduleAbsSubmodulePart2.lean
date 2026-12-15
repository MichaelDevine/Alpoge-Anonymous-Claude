import Proofs.WittSubspace.AllDegreesFormCalculusWittSubspaceNs46Part3
import Proofs.MatrixLinear.ConstantTupleSubmodulePrime4
import Proofs.PolynomialRings.ConstantTuplePolynomialRings454
import Proofs.MatrixLinear.ConstantTupleFinrankLeSubmodule

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section h_step_hyp_43036
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → WittSubspaceNs46 p)

def submoduleAbsSubmoduleDef_4 : CoreArithmeticNs2806 ι V → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N)
  | .t z T θ => (submoduleDef_36 dep _ (y z) (wittSubspaceDef_564 T) (θ * N)).comap (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype
  | .c ω γ => (IsSubmoduleAbsLtPred2 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype

def submoduleAbsDef_22 : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N)
  | .atom a => submoduleAbsSubmoduleDef_4 p dep N y a
  | .sup x x' => submoduleAbsDef_22 x ⊓ submoduleAbsDef_22 x'
  | .inf x x' => submoduleAbsDef_22 x ⊔ submoduleAbsDef_22 x'

def finrankSubmoduleDef_10 (x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) : ℝ :=
  ((Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (submoduleAbsDef_22 p dep N y x') : ℝ) -
    Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (submoduleAbsDef_22 p dep N y x ⊓ submoduleAbsDef_22 p dep N y x' : Submodule _ _)) /
    Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N)

def IsMvpolyPolyPrimeExistsPred58 (w : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) : Prop :=
  ∃ h : Q ∈ submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N, (⟨Q, h⟩ : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) ∈ submoduleAbsDef_22 p dep N y w
end h_step_hyp_43036

def mvpolyPolyDef_534 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) :
    ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def IsAbsMvpolyPolyLePred4 (n : ℕ) (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) :
    CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ Unit s → WittSubspaceNs46 p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : WittSubspaceNs46 p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : WittSubspaceNs46 p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : WittSubspaceNs46 p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : WittSubspaceNs46 p) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def mvpolyPolyDef_328 (n : ℕ) (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι)
    (v : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)) : CombinatoricsGraphNs618 ι κ Unit s → WittSubspaceNs46 p :=
  ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - absDef_140 ι κ Unit n s l) (IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl v)
end values

section val_fld_4702
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def IsAbsMvpolyPolyLePred6 (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0

open Classical in
def IsAbsLePred42 (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end val_fld_4702

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

def MatrixLinearLinNs2 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittSubspaceNs46 p) (x x' x'' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)),
  x.eval (submoduleAbsDef_4 p dep N y) = (submoduleAbsDef_22 p dep N y x).dualAnnihilator ∧
  finrankDef_26 p dep N y x x' = finrankSubmoduleDef_10 p dep N y x x' ∧
  0 ≤ finrankDef_26 p dep N y x x' ∧ finrankDef_26 p dep N y x x' ≤ 1 ∧
  (submoduleAbsDef_22 p dep N y x' ≤ submoduleAbsDef_22 p dep N y x → finrankDef_26 p dep N y x x' = 0) ∧
  finrankDef_26 p dep N y x x'' ≤ finrankDef_26 p dep N y x x' + finrankDef_26 p dep N y x' x'' ∧
  finrankDef_26 p dep N y x (x' ⊓ x'') ≤ finrankDef_26 p dep N y x x' + finrankDef_26 p dep N y x x'' ∧
  finrankDef_26 p dep N y (x ⊔ x') x'' ≤ finrankDef_26 p dep N y x x'' + finrankDef_26 p dep N y x' x''

def MatrixLinearNs2278 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittSubspaceNs46 p) (v : V) (θ : ℝ) (x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep),
  ev (MatrixLinearNs370.AlgClosureLoc6 p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ IsSubmoduleAbsLtPred2 p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 (θ * N), ∃ h : F * G ∈ submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N,
      (⟨F * G, h⟩ : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) ∈ submoduleAbsDef_22 p dep N y x') →
  (Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (IsSubmoduleAbsLtPred2 p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 (θ * N)) : ℝ) /
      Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) ≤
    finrankDef_26 p dep N y (.atom (.t v Finset.univ θ)) x'

def PolynomialRingsNs1518 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ)
    (y y' : ι → WittSubspaceNs46 p) (T T' : Finset ι) (θ : ℝ),
        (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) y (wittSubspaceDef_564 T) θ ≤ submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) y' (wittSubspaceDef_564 T') θ

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

def WittSubspaceNs736 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n (IsPolynomialRingsExistsPred102 p _ _ (X (pl j))) ∈
      IsSubmoduleAbsLePred p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k) ∧
  ∀ B : CombinatoricsGraphNs4 (fun _ : κ => n), IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (mvpolyPolyDef_534 p n ρ) (monomial B 1)) ∈
    IsSubmoduleAbsLePred p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k * deg_ne_lem p 1 B)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

def IsMvpolyPolyPrimeLePred12 (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittSubspaceNs46 p))
        (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ IsSubmoduleAbsLePred p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p)
          (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : WittSubspaceNs46 p)) (Ξ l))
              (wittSubspaceDef_564 T) (θ' + θ)) →
      ∀ z : Fin d → WittSubspaceNs46 p,
        Q ∈ submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => eval z (Ξ l))
            (wittSubspaceDef_564 T) θ'

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)
open WittSubspaceNs70

def PolynomialRingsNs1564 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) →
        IsMvpolyPolySubmoduleLePred6 k Q J ρ →
  logHeightFinrankDef_2 (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def WittSubspaceNs598 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittSubspaceNs46 p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → WittSubspaceNs46 p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : WittSubspaceNs46 p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : WittSubspaceNs46 p) ^ IsAbsLePred42 (s := s) (k := k) n e pl v l *
      mvpolyPolyDef_328 (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)))^[n - absDef_140 ι κ Unit n s l]
        (σ (IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

namespace MatrixLinearLinNs2

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem finrank_eq_of_submodule_lem_6 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem finrank_le_of_submodule_lem_34 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem matrix_linear_le_of_submodule_lem_30 (A B : Submodule K W) : 0 ≤ finrankSubmoduleDef_6 A B := by
  have := finrank_le_of_submodule_lem_34 (le_sup_right : B ≤ A ⊔ B)
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

theorem finrank_le_of_submodule_lem_44 (A B : Submodule K W) : finrankSubmoduleDef_6 A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

omit [FiniteDimensional K W] in
theorem submodule_eq_zero_lem_32 {A B : Submodule K W} (h : A ≤ B) : finrankSubmoduleDef_6 A B = 0 := by
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; rw [sup_eq_right.2 h, sub_self]

theorem matrix_linear_le_of_submodule_lem_42 (A B C : Submodule K W) : finrankSubmoduleDef_6 A C ≤ finrankSubmoduleDef_6 A B + finrankSubmoduleDef_6 B C := by
  have h1 := finrank_eq_of_submodule_lem_6 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    finrank_le_of_submodule_lem_34 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    finrank_le_of_submodule_lem_34 (le_inf le_sup_right le_sup_left)
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

theorem matrix_linear_le_of_submodule_lem_18 (A B C : Submodule K W) : finrankSubmoduleDef_6 A (B ⊓ C) ≤ finrankSubmoduleDef_6 A B + finrankSubmoduleDef_6 A C := by
  have h1 := finrank_eq_of_submodule_lem_6 (A ⊔ B) (A ⊔ C)
  have h2 := finrank_eq_of_submodule_lem_6 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    finrank_le_of_submodule_lem_34 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    finrank_le_of_submodule_lem_34 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

theorem matrix_linear_le_of_submodule_lem_76 (A A' C : Submodule K W) : finrankSubmoduleDef_6 (A ⊔ A') C ≤ finrankSubmoduleDef_6 A C + finrankSubmoduleDef_6 A' C := by
  have h1 := finrank_eq_of_submodule_lem_6 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    finrank_le_of_submodule_lem_34 (sup_le (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    finrank_le_of_submodule_lem_34 (le_inf le_sup_right le_sup_right)
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

theorem finrank_eq_of_submodule_lem_22 (A A' : Submodule K W) :
    finrankSubmoduleDef_6 A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have h_step_hyp_50370 : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have h_finrank_eq_hyp_16 : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem matrix_linear_le_lem_2310 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem prime_abs_le_lem {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

theorem matrix_linear_eq_of_prime_lem_24 {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittSubspaceNs46 p) (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    x.eval (submoduleAbsDef_4 p dep N y) = (submoduleAbsDef_22 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (submoduleAbsDef_4 p dep N y) ⊔ x'.eval (submoduleAbsDef_4 p dep N y) =
      (submoduleAbsDef_22 p dep N y x ⊓ submoduleAbsDef_22 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (submoduleAbsDef_4 p dep N y) ⊓ x'.eval (submoduleAbsDef_4 p dep N y) =
      (submoduleAbsDef_22 p dep N y x ⊔ submoduleAbsDef_22 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

end MatrixLinearLinNs2

open MatrixLinearLinNs2 in
theorem finrank_le_lem_128 : MatrixLinearLinNs2 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) :=
      Nat.cast_nonneg _
  have he : ∀ w : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V), w.eval (submoduleAbsDef_4 p dep N y) =
      (submoduleAbsDef_22 p dep N y w).dualAnnihilator :=
    matrix_linear_eq_of_prime_lem_24 p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold finrankDef_26 finrankSubmoduleDef_10; rw [he, he, finrank_eq_of_submodule_lem_22]
  · exact div_nonneg (matrix_linear_le_of_submodule_lem_30 _ _) hd
  · exact prime_abs_le_lem (finrank_le_of_submodule_lem_44 _ _) hd
  · intro h
    unfold finrankDef_26
    rw [he, he, submodule_eq_zero_lem_32 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold finrankDef_26; exact matrix_linear_le_lem_2310 (matrix_linear_le_of_submodule_lem_42 _ _ _) hd
  · unfold finrankDef_26
    exact matrix_linear_le_lem_2310 (by
      show finrankSubmoduleDef_6 _ (x'.eval (submoduleAbsDef_4 p dep N y) ⊓ x''.eval (submoduleAbsDef_4 p dep N y)) ≤ _
      exact matrix_linear_le_of_submodule_lem_18 _ _ _) hd
  · unfold finrankDef_26
    exact matrix_linear_le_lem_2310 (by
      show finrankSubmoduleDef_6 (x.eval (submoduleAbsDef_4 p dep N y) ⊔ x'.eval (submoduleAbsDef_4 p dep N y)) _ ≤ _
      exact matrix_linear_le_of_submodule_lem_76 _ _ _) hd

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

namespace MatrixLinearNs2278
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → WittSubspaceNs46 p}

omit [Fintype ι] in
theorem matrix_linear_le_lem_682 (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    x.eval (submoduleAbsDef_4 p dep N y) ≤ (submoduleAbsDef_22 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (submoduleAbsDef_4 p dep N y) ⊔ x'.eval (submoduleAbsDef_4 p dep N y) ≤
      (submoduleAbsDef_22 p dep N y x ⊓ submoduleAbsDef_22 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (submoduleAbsDef_4 p dep N y) ⊓ x'.eval (submoduleAbsDef_4 p dep N y) ≤
      (submoduleAbsDef_22 p dep N y x ⊔ submoduleAbsDef_22 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem matrix_linear_le_lem_492 (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    (submoduleAbsDef_22 p dep N y x).map (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype ≤
      matrix_linear_prop_lem_1924 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N (x.eval (submoduleAbsDef_4 p dep N y)) := by
  have h := submodule_iff_lem_162.1 (matrix_linear_le_lem_682 (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (submoduleAbsDef_22 p dep N y x).dualAnnihilator =
      poly_deriv_ne_zero_of_inf_place_finrank_lem p dep (MatrixLinearNs370.AlgClosureLoc6 p) N ((submoduleAbsDef_22 p dep N y x).map
              (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype) := by
    rw [poly_deriv_ne_zero_of_inf_place_finrank_lem, Submodule.comap_map_eq_of_injective (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).injective_subtype]
  rw [e, submodule_eq_lem_38]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem matrix_linear_eq_lem_7126 (v : V) (θ : ℝ) :
    (ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t v Finset.univ θ) : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)).eval (submoduleAbsDef_4 p dep N y) =
      poly_deriv_ne_zero_of_inf_place_finrank_lem p dep (MatrixLinearNs370.AlgClosureLoc6 p) N (submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) (y v) (wittSubspaceDef_564 Finset.univ) (θ * N)) :=
  rfl

end MatrixLinearNs2278

open MatrixLinearNs2278 in
theorem matrix_linear_mem_lem_778 : MatrixLinearNs2278 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ IsSubmoduleAbsLtPred2 p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 (θ * N),
      F * Q ∈ matrix_linear_prop_lem_1924 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N (x'.eval (submoduleAbsDef_4 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype) hA
    exact matrix_linear_le_lem_492 x' hm
  have key := finrank_le_of_submodule_lem_42 (N := N) (b := x'.eval (submoduleAbsDef_4 p dep N y)) (θ := θ * N) hF hb
  rw [← matrix_linear_eq_lem_7126 (N := N) (y := y) v θ] at key
  rw [finrankDef_26]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32

end

end
