module
public import Proofs.CoreArithmetic.CoreCoreArithmeticEq
public import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField IsDedekindDomain Filter
open Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

def Bounded2 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def PolynomialRingsNs1488 (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, Bounded2 g (q.coeff k)
def IsWittSubspaceEqPred650 (g : ℕ) {γ ι η ζ φ : Type} (𝒜 : WittSubspaceNs1056 γ ι η ζ φ) : Prop :=
  Bounded2 g 𝒜.D ∧ PolynomialRingsNs1488 g 𝒜.W ∧ (∀ f, PolynomialRingsNs1488 g (𝒜.be f)) ∧ (∀ f i, PolynomialRingsNs1488 g (𝒜.y f i)) ∧
    (∀ f i, PolynomialRingsNs1488 g (𝒜.mvpolyPolyDef_720 f i)) ∧ (∀ f i, PolynomialRingsNs1488 g (𝒜.witt_subspace_eq_lem_2366 f i)) ∧ ∀ f i, PolynomialRingsNs1488 g (𝒜.submoduleDef_176 f i)
def PolynomialRingsNs1628 (g : ℕ) {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) : Prop :=
  Bounded2 g 𝓜.dl ∧ PolynomialRingsNs1488 g 𝓜.W ∧ (∀ f, PolynomialRingsNs1488 g (𝓜.el f)) ∧ (∀ f, PolynomialRingsNs1488 g (𝓜.mp f)) ∧
    ∀ β, Bounded2 g (𝓜.P β)

theorem mvpoly_poly_supp_eventually_lem_6 {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, Bounded2 g P := by
  filter_upwards [eventually_ge_atTop P.totalDegree, eventually_ge_atTop (∑ a ∈ P.support, (P.coeff a).natAbs)]
    with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem poly_supp_eventually_of_mvpoly_lem {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : ∀ᶠ g in atTop, PolynomialRingsNs1488 g q := by
  filter_upwards [eventually_ge_atTop q.natDegree,
    (Filter.eventually_all_finset q.support).2 fun k _ => mvpoly_poly_supp_eventually_lem_6 (q.coeff k)] with g h₁ h₂
  refine ⟨h₁, fun k => ?_⟩
  by_cases hk : q.coeff k = 0
  · rw [hk]
    exact ⟨by simp, by simp⟩
  · exact h₂ k (Polynomial.mem_support_iff.2 hk)

theorem witt_subspace_eventually_lem_2 {γ ι η ζ φ : Type} [Finite η] [Finite ζ] [Finite φ] (𝒜 : WittSubspaceNs1056 γ ι η ζ φ) :
    ∀ᶠ g in atTop, IsWittSubspaceEqPred650 g 𝒜 :=
  (mvpoly_poly_supp_eventually_lem_6 _).and <| (poly_supp_eventually_of_mvpoly_lem _).and <|
    (eventually_all.2 fun _ => poly_supp_eventually_of_mvpoly_lem _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => poly_supp_eventually_of_mvpoly_lem _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => poly_supp_eventually_of_mvpoly_lem _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => poly_supp_eventually_of_mvpoly_lem _).and
    (eventually_all.2 fun _ => eventually_all.2 fun _ => poly_supp_eventually_of_mvpoly_lem _)

theorem witt_subspace_eventually_lem_18 {γ Φ B : Type} [Finite Φ] [Finite B] {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) :
    ∀ᶠ g in atTop, PolynomialRingsNs1628 g 𝓜 :=
  (mvpoly_poly_supp_eventually_lem_6 _).and <| (poly_supp_eventually_of_mvpoly_lem _).and <|
    (eventually_all.2 fun _ => poly_supp_eventually_of_mvpoly_lem _).and <|
    (eventually_all.2 fun _ => poly_supp_eventually_of_mvpoly_lem _).and (eventually_all.2 fun _ => mvpoly_poly_supp_eventually_lem_6 _)

def IsWittMvpolyPolyLePred26 (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : MatrixLinearNs166 K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    coeffDef_64 p K n (β := β) den ≠ 0 → WittSubspaceStruct4 p K n den num e u k P → ∃ 𝒳, SubmoduleStruct80 p K n den num e u a t κ E k' P 𝒳
def IsMvpolyPolyInjNeZeroPred (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, artinGaloisDef (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → ArtinGaloisNs60 k Q J den → (∀ l, ArtinGaloisNs60 k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, artinGaloisDef (z (.inl (u f))) / J → M ≠ 0 → artinGaloisDef M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) τ γ,
        WittSubspaceStruct4 p (MatrixLinearNs370.AlgClosureLoc6 p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ ArtinGaloisNs60 κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0
def IsLogHeightGaloisPrimeNeZeroPred2 {γ σ ν η ζ φ : Type} (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ) (δ n C inf_place_fld_8 k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * artinGaloisDef (c g) ≤ J) → 𝒜.MatrixLinearNs622 c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → mvpolyPolyDef_454 c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.witt_subspace_eq_lem_2366 f i).map (mvpolyPolyDef_454 c t)).Separable) →
      M ≠ 0 → artinGaloisDef M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → CoreArithmeticInjNs2 L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (mvpolyPolyDef_454 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L))).Splits →
        (∀ f i, ((𝒜.witt_subspace_eq_lem_2366 f i).map (mvpolyPolyDef_454 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L))).Splits) → zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.wittSubspaceDef_30 c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.artinGaloisDef_864 c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.artinGaloisDef_98 c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.schemes_curves_eq_lem_2522 (cls q) = false → δ < (q : ℕ) ∧ ∀ i, ArtinGaloisNs1938 (w q) (𝒜.convexMeasureDef_152 c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.artinGaloisDef_864 c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.artinGaloisDef_98 c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (matrix_linear_eventually_lem_124 (w q) q (𝒜.wittSubspaceDef_30 c t ϑ (cls q)) - 1 - if 𝒜.schemes_curves_eq_lem_2522 (cls q) then (C * (inf_place_fld_8 + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.wittSubspaceDef_30 c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n) (R : φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ ∀ f, R f ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧
              R f ∈ IsSubmoduleAbsLePred p _ _ (Sum.elim 0 1) inf_place_fld_8 ∧ 𝒜.PolynomialRingsNs232 c p n f Q₀ (R f)) →
        MatrixLinearNs100 κ m J fun l => t (.inl l)
def IsLogHeightGaloisPrimeNeZeroPred {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * artinGaloisDef (c g) ≤ J) → 𝓜.MatrixLinearNs622 c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → mvpolyPolyDef_454 c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (mvpolyPolyDef_454 c t)).Separable) →
      E ≠ 0 → Q * artinGaloisDef E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → CoreArithmeticInjNs2 L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (mvpolyPolyDef_454 c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (mvpolyPolyDef_454 c fun i => (t i : L))).Splits) → zmodDef_250 c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, ArtinGaloisNs1938 (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (matrix_linear_eventually_lem_124 (w q) q (𝓜.val c t ϑ (𝓜.absDef_232 (β q))) - 𝓜.expDef_4 c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.absDef_232 βi))‖ →
        MatrixLinearNs100 κ m J t

def WittSubspaceNs152 (ackermannBound : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card α + Fintype.card β + Fintype.card σ + Fintype.card φ ≤ g →
    IsMvpolyPolyInjNeZeroPred α β σ φ n k (ackermannBound g) m (monoAbsDef g m) (monoAbsDef g m)
def WittSubspaceNs192 (ackermannBound : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ) : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ ≤ g →
    IsMvpolyPolyLogHeightNeZeroPred8 σ ν ζ φ n k (ackermannBound g) m (monoAbsDef g m) (monoAbsDef g m)
def WittSubspaceNs108 (IsLogPrimeEqPred : ℕ → ℕ → ℕ) (ackermannBound : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ) : Prop :=
  ∀ (δ n : ℕ) (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ) (inf_place_fld_8 k g m : ℕ), 0 < n → 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.witt_subspace_eq_lem_2366 f i).natDegree ≤ δ) →
    δ + n + inf_place_fld_8 + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ +
      Fintype.card φ ≤ g → IsWittSubspaceEqPred650 g 𝒜 → IsLogHeightGaloisPrimeNeZeroPred2 𝒜 δ n (IsLogPrimeEqPred δ n) inf_place_fld_8 k (ackermannBound g) m (monoAbsDef g m) (monoAbsDef g m)
def WittSubspaceNs666 (ackermannBound : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (k g m : ℕ), 0 < s → 0 < k →
    s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g → PolynomialRingsNs1628 g 𝓜 →
    IsLogHeightGaloisPrimeNeZeroPred 𝓜 k (ackermannBound g) m (monoAbsDef g m) (monoAbsDef g m)

theorem witt_subspace_eq_lem_2888 : IsWittMvpolyPolyExistsPred ↔ ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, IsWittMvpolyPolyLePred26 s n k t a κ E k' :=
  Iff.rfl

variable {IsLogPrimeEqPred : ℕ → ℕ → ℕ} {ackermannBound : ℕ → ℕ} {monoAbsDef : ℕ → ℕ → ℕ}

theorem WittSubspaceNs152.computable_eq_lem_998 (h : WittSubspaceNs152 ackermannBound monoAbsDef) : WittSubspaceNs344 :=
  fun α β σ φ _ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h α β σ φ n k _ m hn hk le_rfl⟩⟩

theorem WittSubspaceNs192.IsPolynomialRingsExistsPred10 (h : WittSubspaceNs192 ackermannBound monoAbsDef) : MatrixLinearNs1980 :=
  fun σ ν ζ φ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h σ ν ζ φ n k _ m hn hk le_rfl⟩⟩

theorem WittSubspaceNs108.witt_subspace_eq_lem_2512 (h : WittSubspaceNs108 IsLogPrimeEqPred ackermannBound monoAbsDef) : IsLogHeightNatDegExistsPred2 := by
  intro δ n hn
  refine ⟨IsLogPrimeEqPred δ n, fun γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 inf_place_fld_8 k hk hW hm => ?_⟩
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (δ + n + inf_place_fld_8 + k + Fintype.card γ + Fintype.card σ + Fintype.card ν +
    Fintype.card η + Fintype.card ζ + Fintype.card φ)).and (witt_subspace_eventually_lem_2 𝒜)).exists
  exact ⟨_, fun m => ⟨_, _, h δ n γ σ ν η ζ φ 𝒜 inf_place_fld_8 k g m hn hk hW hm hg hb⟩⟩

theorem WittSubspaceNs666.val_le_lem_110 (h : WittSubspaceNs666 ackermannBound monoAbsDef) : IsLogHeightSeparableExistsPred := by
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B)).and
    (witt_subspace_eventually_lem_18 𝓜)).exists
  exact ⟨_, fun m => ⟨_, _, h γ Φ B s 𝓜 k g m hs hk hg hb⟩⟩

def wittSubspaceDef_570 (size : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := (monoAbsDef (size g) m + 1) * size g
def PolynomialRingsNs270 (ackermannBound : ℕ → ℕ) (size : ℕ → ℕ → ℕ) : Prop :=
  ∀ B : ℕ → ℕ, IsCardLePred14 B → WittSubspaceNs152 ackermannBound fun g m => (B (size g m) + 1) * size g m
def IsWittSubspaceEqPred234 (size : ℕ → ℕ) : Prop :=
  ∀ (ackermannBound : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ), WittSubspaceNs152 ackermannBound monoAbsDef → WittSubspaceNs192 (ackermannBound ∘ size) (wittSubspaceDef_570 size monoAbsDef)
def IsWittSubspaceEqPred376 (IsLogPrimeEqPred : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (ackermannBound : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ), WittSubspaceNs192 ackermannBound monoAbsDef → WittSubspaceNs108 IsLogPrimeEqPred (ackermannBound ∘ size) (wittSubspaceDef_570 size monoAbsDef)
def IsWittSubspaceEqPred708 (IsLogPrimeEqPred : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (ackermannBound : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ), WittSubspaceNs108 IsLogPrimeEqPred ackermannBound monoAbsDef → WittSubspaceNs666 (ackermannBound ∘ size) (wittSubspaceDef_570 size monoAbsDef)

theorem witt_subspace_eq_lem_2170 {B : ℕ → ℕ} {h_step_hyp_35044 : ℕ → ℕ → ℕ} {size₁ size₂ h_step_hyp_63460 : ℕ → ℕ} (hB : IsCardLePred14 B)
    (h₀ : PolynomialRingsNs270 ackermannBound h_step_hyp_35044) (h₁ : IsWittSubspaceEqPred234 size₁) (h₂ : IsWittSubspaceEqPred376 IsLogPrimeEqPred size₂) (h₃ : IsWittSubspaceEqPred708 IsLogPrimeEqPred h_step_hyp_63460) :
    WittSubspaceNs666 (((ackermannBound ∘ size₁) ∘ size₂) ∘ h_step_hyp_63460) (wittSubspaceDef_570 h_step_hyp_63460 (wittSubspaceDef_570 size₂ (wittSubspaceDef_570 size₁
      fun g m => (B (h_step_hyp_35044 g m) + 1) * h_step_hyp_35044 g m))) :=
  h₃ _ _ (h₂ _ _ (h₁ _ _ (h₀ B hB)))

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
