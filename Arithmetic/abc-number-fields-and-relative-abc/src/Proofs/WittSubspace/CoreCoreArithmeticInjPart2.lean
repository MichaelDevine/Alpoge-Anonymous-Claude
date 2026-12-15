import Proofs.CoreArithmetic.Arithmetic2CardLePred122Part2
import Proofs.CoreArithmetic.AbcStatementSharpInequalityAtPart3
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart3
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Core
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField IsDedekindDomain

abbrev CoreArithmeticInjNs2 (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def nat_deg_exists_lem (w : CoreArithmeticInjNs2 L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : CoreArithmeticInjNs2 L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def matrix_linear_eventually_lem_124 (w : CoreArithmeticInjNs2 L) (q : ℕ) (y : L) : ℝ := (nat_deg_exists_lem w y : ℝ) / (nat_deg_exists_lem w (q : L) : ℝ)
def IsCoreArithmeticLePred428 (w : CoreArithmeticInjNs2 L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def ArtinGaloisNs1938 (w : CoreArithmeticInjNs2 L) (y : L) : Prop := ∀ g, IsCoreArithmeticLePred428 w g → g y = y
end

def mvpolyPolyDef_454 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def zmodDef_250 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (mvpolyPolyDef_454 c x) Θ
def PolynomialRingsNs1582 {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def MatrixLinearNs100 {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ ArtinGaloisNs60 κ m J H ∧ aeval t H = 0

structure WittSubspaceNs1056 (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  mvpolyPolyDef_720 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  witt_subspace_eq_lem_2366 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  submoduleDef_176 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  schemes_curves_eq_lem_2522 : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (witt_subspace_eq_lem_2366 f i).Monic
namespace WittSubspaceNs1056
variable {γ σ ν η ζ φ : Type} (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def MatrixLinearNs622 : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (mvpolyPolyDef_454 c x 𝒜.D) →
    zmodDef_250 c x Θ 𝒜.W = 0 →
  IsUnit (zmodDef_250 c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i,
      zmodDef_250 c x (zmodDef_250 c x Θ (𝒜.mvpolyPolyDef_720 f i)) (𝒜.witt_subspace_eq_lem_2366 f i) = 0
def PolynomialRingsNs232 (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n)
    (R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (Θ : WittVector p S)
      (Y : η → S)
    (Z : ArtinGaloisNs1088 p ζ S) (β : S), IsUnit ((mvpolyPolyDef_454 c x 𝒜.D).coeff 0) → PolynomialRingsNs1582 n (zmodDef_250 c x Θ 𝒜.W) 0 →
    (∀ i, (mvpolyPolyDef_454 c x 𝒜.D).coeff 0 * Y i = (zmodDef_250 c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, PolynomialRingsNs1582 n (mvpolyPolyDef_454 c x 𝒜.D * Z i) (zmodDef_250 c x (zmodDef_250 c x Θ (𝒜.mvpolyPolyDef_720 f i)) (𝒜.submoduleDef_176 f i))) →
    (mvpolyPolyDef_454 c x 𝒜.D).coeff 0 * β = (zmodDef_250 c x Θ (𝒜.be f)).coeff 0 →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _
          (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
end WittSubspaceNs1056
structure ArtinGaloisNs80 (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  absDef_232 : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  finrank_le_lem_280 : ∀ β, rk β ≤ s
  nat_deg_prop_of_poly_coeff_lem_2 : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace ArtinGaloisNs80
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def MatrixLinearNs622 : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S),
    IsUnit (mvpolyPolyDef_454 c T 𝓜.dl) →
  zmodDef_250 c T Θ 𝓜.W = 0 → (∀ f, mvpolyPolyDef_454 c T 𝓜.dl * v f = zmodDef_250 c T Θ (𝓜.el f)) →
  IsUnit (zmodDef_250 c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ zmodDef_250 c T (zmodDef_250 c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.absDef_232 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, mvpolyPolyDef_454 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * mvpolyPolyDef_454 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * mvpolyPolyDef_454 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.absDef_232 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.absDef_232 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  zmodDef_250 c (fun i => (t i : L)) ϑ (𝓜.el f) / mvpolyPolyDef_454 c (fun i => (t i : L)) 𝓜.dl
open Classical in
def expDef_4 (t : Fin s → ℚ) (ϑ : L) (w : CoreArithmeticInjNs2 L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end ArtinGaloisNs80
end Arithmetic2.WittSubspaceWeightNs10.Core

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Core
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem matrix_linear_le_of_prime_lem_30 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k')
    {c : ℝ} (hc : 0 < c) (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n)
    (j : ℕ) : null p K n k r τ γ U j ≤ null p K n k' r (fun l => τ l / c)
        (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k ≤ IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k' := by
    intro ν Q h
    exact supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ, IsSubmoduleAbsLePred p (fun _ : ι => n) K τ x ≤
      IsSubmoduleAbsLePred p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine supp_iff_lem_50.2 fun a ha => ?_
    have e : deg_ne_lem p (fun l => τ l / c) a = deg_ne_lem p τ a / c := by
      simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (supp_iff_lem_50.1 h a ha) hc.le
  have rel : submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r := Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left rel _) ih) one))

end Arithmetic2.WittSubspaceWeightNs10.Core

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev MatrixLinearNs166 (ι : Type) : Type := CoreArithmeticNs16 K fun _ : ι => n
def wittMvpolyPolyDef_6 {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
        eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : MatrixLinearNs166 K n σ →ₐ[K] MatrixLinearNs166 K n ι := ev K _ fun s => threeSiteGhzOrWittVar p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : ArtinGaloisNs1088 p β (MatrixLinearNs166 K n (α ⊕ β)) := fun l =>
  wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) den * threeSiteGhzOrWittVar p _ K (.inr l) - wittMvpolyPolyDef_6 p K
      (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) (num l)
def coeffDef_64 : MatrixLinearNs166 K n (α ⊕ β) := (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) den).coeff
    0 ^ p ^ (n - 1)
def IsMvpolyPolyNeZeroPred8 (A : MatrixLinearNs166 K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : ArtinGaloisNs1088 p (α ⊕ β) S),
  (wittMvpolyPolyDef_6 p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, wittMvpolyPolyDef_6 p K (x ∘ .inl) den * x (.inr l) = wittMvpolyPolyDef_6 p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def IsConvexMeasureLePred100 {ι κ : Type} (t : ℝ) (k : ℕ) (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) : Submodule K (MatrixLinearNs166 K n ι) :=
  (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 t ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 k).map
      (ev K (fun _ : κ => n) r).toLinearMap

def ArtinGaloisStruct92 [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  coeffDef_64 p K n (β := β) den ≠ 0 → ∃ T : MatrixLinearNs166 K n (α ⊕ β) →ₗ[K] MatrixLinearNs166 K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 =
        coeffDef_64 p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ IsSubmoduleAbsLePred p _ K τ γ →
      T A ∈ IsSubmoduleAbsLePred p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ IsSubmoduleAbsLePred p _ K 1 b → IsMvpolyPolyNeZeroPred8 p K n den num A →
      coeffDef_64 p K n den ^ (n * (b - t)) * T A ∈ IsConvexMeasureLePred100 p K n t b (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1
          (b + n * c * b : ℕ)
def WittMvpolyPolyStruct14 : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : CombinatoricsGraphNs4 fun _ : ι => n) (A : MatrixLinearNs166 K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ IsConvexMeasureLePred100 p K n t k (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p _ K) (F i)) * IsSubmoduleAbsLePred p _ K 1 b →
  D p K I A ∈ IsConvexMeasureLePred100 p K n (t - deg_ne_lem p 1 I) k (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p _ K) (F i)) * IsSubmoduleAbsLePred p _ K 1
      (b + c * k)
def WittMvpolyPolyStruct20 : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ)
    (A : MatrixLinearNs166 K n ι)
  (I : CombinatoricsGraphNs4 fun _ : ι => n), 0 < n → F.totalDegree ≤ c → deg_ne_lem p 1 I < e →
  let g := (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', deg_ne_lem p 1 I' ≤ deg_ne_lem p 1 I ∧ x = D p K I' (g * A)} *
      IsSubmoduleAbsLePred p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ IsSubmoduleAbsLePred p _ K 1 b →
      D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * IsSubmoduleAbsLePred p _ K 1 (b + c * e)
def InjStruct36 : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ IsSubmoduleAbsLePred p _ K (τ ∘ e) γ → pull p K n e A ∈ IsSubmoduleAbsLePred p _ K τ γ) ∧
  (∀ I, ∃ I', deg_ne_lem p 1 I' = deg_ne_lem p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p ι S) A, ev K _ x (pull p K n e A) =
      ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (IsPolynomialRingsExistsPred102 p _ K h) = IsPolynomialRingsExistsPred102 p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n σ)) (r' : ArtinGaloisNs1088 p κ' (MatrixLinearNs166 K n ι)) (k : ℕ),
      Function.Injective e' →
    (∀ i, PolynomialRingsNs1582 n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (submoduleAbsDef_20 p K n k r).map (pull p K n e).toLinearMap ≤ submoduleAbsDef_20 p K n k r'
def IsMvpolyPolyLogHeightExistsPred : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : MatrixLinearNs166 K n ζ), 0 < n → R ∈ IsSubmoduleAbsLePred p _ K 1 k →
  ∃ R' : MatrixLinearNs166 K n (Option ζ), R' ∈ submoduleAbsDef_16 p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : ArtinGaloisNs1088 p (Option ζ) S) (y : ArtinGaloisNs1088 p ζ S),
        (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' =
          ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def coeffDef_60 (a : α) : MatrixLinearNs166 K n (α ⊕ β) := (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
end

def PolynomialRingsNs54 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)),
    ArtinGaloisStruct92 p K n den num) ∧ WittMvpolyPolyStruct14 p K n ∧ WittMvpolyPolyStruct20 p K n ∧ InjStruct36 p K n ∧ IsMvpolyPolyLogHeightExistsPred p K n
end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

end

end
