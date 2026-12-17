import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix46
import Proofs.LinearMap.LinearMapComplexAnalytic2
import Proofs.MvPolynomial.MvpolyMatrixDet53
import Proofs.MvPolynomial.MvpolyMatrixDet14
import Proofs.Scheme.SchemeMvpolyMatrixDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.AuxNs667

noncomputable section

open Filter Topology aux_sym_2662.F

def aux_sym_6010 {ι : Type} (d : ι → ℤ) : ι → ℂ := fun e => ((d e : ℤ) : ℂ)

structure AuxNs400 where
  K : ℕ
  ι : Type
  [fin : Fintype ι]
  [aux_sym_3261 : DecidableEq ι]
  L : Type
  aux_sym_3505 : ℕ → (ι → ℂ) → (Fin K → ℂ) → Prop
  AuxStruct77 : ℕ → (ι → ℤ) → (Fin K → ℂ) → Prop
  R : L → ℕ → (Fin K → ℂ) → MvPolynomial ι ℂ

attribute [instance] AuxNs400.fin AuxNs400.aux_sym_3261

structure AuxNs400.AuxNs149 (M : AuxNs400) : Prop where
  mvpoly_complex_fld : ∀ (l : M.L) (m : ℕ) (ζ : Fin M.K → ℂ), (M.R l m ζ).totalDegree ≤ 1
  aux_sym_8734 : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.aux_sym_3505 m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.AuxStruct77 m d ζ → M.AuxStruct77 m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (aux_sym_6010 d') (M.R l m ζ) = 0) → M.AuxStruct77 m d' ζ

def complexDef_275 (M : AuxNs400) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ (d : ℂ → M.ι → ℂ) (ζ : ℂ → Fin M.K → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), M.aux_sym_3505 m (d s) (ζ s)) ∧
    ∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

abbrev AuxNs2351 (M : AuxNs400) : Type := ℕ → X M.K 0 → (M.ι → ℤ)

def AuxNs1625 (M : AuxNs400) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) : Prop :=
  aux_sym_7508 S (fun m x => M.AuxStruct77 m (g m x) x.1 ∧ ¬ complexDef_275 M m x.1)

def eventuallyDef_9 {M : AuxNs400} (S : AuxNs274 M.K 0) (g : AuxNs2351 M) : Prop :=
  ∀ᶠ m in aux_sym_10496, ∃ g₀ : M.ι → ℤ, ∀ x ∈ S m, g m x = g₀

def mvpolyComplexEventuallyDef_16 {M : AuxNs400} (δ : ℕ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (J : Finset M.ι) : Prop :=
  ∀ᶠ m in aux_sym_10496, ∃ G : MvPolynomial M.ι ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (aux_sym_6010 (g m x)) G = 0

def auxDef_7677 {M : AuxNs400} (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (J : Finset M.ι) : Prop :=
  ∃ δ : ℕ, mvpolyComplexEventuallyDef_16 δ S g J

def finsetCardDef_87 {M : AuxNs400} (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset M.ι, J.card = k + 1 → mvpolyComplexEventuallyDef_16 δ S g J

def mvpolyComplexCoeffDef_15 {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

theorem eq_of_mvpoly_complex_lem_49 {n : ℕ} (j : aux_sym_2662.GL.aux_sym_10343 n) (G : MvPolynomial (aux_sym_2662.GL.aux_sym_10343 n) ℂ) :
    aux_sym_2662.GL.mvpolyComplexCoeffDef_15 j G = mvpolyComplexCoeffDef_15 j G := rfl

def mvpolyComplexEventuallyDef_7 {M : AuxNs400} (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ)
    (aux_sym_9461 : Finset M.ι) : Prop :=
  ∀ j, j ∉ aux_sym_9461 → ∀ᶠ m in aux_sym_10496, (Pm j m).vars ⊆ insert j aux_sym_9461 ∧
    ∀ x ∈ S m, MvPolynomial.eval (aux_sym_6010 (g m x)) (mvpolyComplexCoeffDef_15 j (Pm j m)) ≠ 0

structure AuxNs223 (M : AuxNs400) where
  aux_sym_4937 : ℕ
  ℓ : ℕ
  aux_sym_4054 : ℕ
  aux_sym_2268 : ℕ
  emb : ℕ → X M.K 0 → X aux_sym_4937 ℓ
  aux_sym_3966 : ℕ → X aux_sym_4937 ℓ → M.ι → ℂ
  zeta : ℕ → X aux_sym_4937 ℓ → Fin M.K → ℂ
  f : Fin aux_sym_2268 → ℕ → X aux_sym_4937 ℓ → ℂ
  h : ℕ → X aux_sym_4937 ℓ →ₗ[ℂ] (Fin aux_sym_4054 → ℂ)
  eg : M.ι → Fin aux_sym_4937
  aux_sym_6713 : ℕ → M.ι → ℤ
  aux_sym_3340 : Fin ℓ → Fin M.K → ℚ

open Classical in
def AuxNs223.aux_sym_8053 {M : AuxNs400} (aux_sym_2504 : AuxNs223 M) (S : AuxNs274 M.K 0) : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ :=
  fun m => (S m).image (aux_sym_2504.emb m)

open Classical in
def AuxNs223.pull {M : AuxNs400} (aux_sym_2504 : AuxNs223 M) (S : AuxNs274 M.K 0) (S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ) : AuxNs274 M.K 0 :=
  fun m => (S m).filter (fun x => aux_sym_2504.emb m x ∈ S' m)

structure AuxNs223.Spec {M : AuxNs400} (aux_sym_2504 : AuxNs223 M) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) : Prop where
  inj : ∀ m, Set.InjOn (aux_sym_2504.emb m) (S m : Set (X M.K 0))
  base : Base T (aux_sym_2504.aux_sym_8053 S)
  fld_811 : ∀ i, complexDef_440 T (aux_sym_2504.aux_sym_8053 S) (aux_sym_2504.f i)
  fld_662 : ∀ i, aux_sym_7508 (aux_sym_2504.aux_sym_8053 S) (fun m x => aux_sym_2504.f i m x = 0)
  mvpoly_eval_fld_2 : ∀ e, ∃ i, ∀ m x, aux_sym_2504.f i m x = MvPolynomial.eval (aux_sym_2504.aux_sym_3966 m x) (Pm e m)
  fld_887 : ∀ m, ∀ x ∈ S m, aux_sym_2504.aux_sym_3966 m (aux_sym_2504.emb m x) = aux_sym_6010 (g m x)
  fld_2360 : ∀ m, ∀ x ∈ S m, aux_sym_2504.zeta m (aux_sym_2504.emb m x) = x.1
  fld_936 : Function.Injective aux_sym_2504.eg
  fld_787 : ∀ m x (e : M.ι), aux_sym_2504.aux_sym_3966 m x e = (aux_sym_2504.aux_sym_6713 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (aux_sym_2504.eg e)
  linear_map_complex_fld : ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ (h_step_3633 : Fin M.K → ℂ) (aux_sym_1056 : X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
    (∀ x, aux_sym_2504.zeta m x = h_step_3633 + aux_sym_1056 x) ∧ ∀ x, ‖aux_sym_1056 x‖ ≤ T m ^ C * ‖x‖
  aux_sym_7816 : ∀ m x, x.2 = fun i => ∑ j, ((aux_sym_2504.aux_sym_3340 i j : ℚ) : ℂ) * aux_sym_2504.zeta m x j
  aux_sym_9886 : aux_sym_2504.ℓ + Module.finrank ℚ Λ = M.K
  sum_fld_8 : ∀ κ : Fin aux_sym_2504.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • aux_sym_2504.aux_sym_3340 i) ∉ Λ
  fld_2504 : aux_sym_2504.aux_sym_4054 ≤ aux_sym_2504.ℓ
  eventually_fld_2 : ∀ᶠ m in aux_sym_10496, ∀ x ∈ aux_sym_2504.aux_sym_8053 S m, ∀ x' ∈ aux_sym_2504.aux_sym_8053 S m, aux_sym_2504.h m x = aux_sym_2504.h m x'
  h_bound : aux_sym_2504.aux_sym_4054 = aux_sym_2504.ℓ → ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∀ x x' : X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖aux_sym_2504.h m x - aux_sym_2504.h m x'‖)
  encode : ∀ᶠ m in aux_sym_10496, ∀ x₀ ∈ aux_sym_2504.aux_sym_8053 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, aux_sym_2504.f i m x = 0) →
    aux_sym_2504.h m x = aux_sym_2504.h m x₀ → M.aux_sym_3505 m (aux_sym_2504.aux_sym_3966 m x) (aux_sym_2504.zeta m x)
  aux_sym_2534 : ∀ᶠ m in aux_sym_10496, ∀ x₀ ∈ aux_sym_2504.aux_sym_8053 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, aux_sym_2504.f i m x = 0) →
    aux_sym_2504.h m x = aux_sym_2504.h m x₀ → aux_sym_2504.aux_sym_3966 m x = aux_sym_2504.aux_sym_3966 m x₀ → aux_sym_2504.zeta m x = aux_sym_2504.zeta m x₀ → x = x₀

def auxDef_9597 (M : AuxNs400) (T : ℕ → ℝ) : Prop :=
  ∀ (S : AuxNs274 M.K 0) (g : AuxNs2351 M), aux_sym_2662.GL.aux_sym_4230 T → AuxNs1625 M S g → aux_sym_6058 T S → aux_sym_2662.GL.auxDef_7164 T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, aux_sym_7508 S (fun m x => MvPolynomial.eval (aux_sym_6010 (g m x)) (Pm e m) = 0)) →
    ∃ (S' : AuxNs274 M.K 0) (aux_sym_2504 : AuxNs223 M), AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ aux_sym_2504.Spec T S' g (aux_sym_2662.GL.Loc T S) Pm

def mvpolySubmoduleComplexDef_7 : Prop :=
  ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (aux_sym_2504 : AuxNs223 M),
    aux_sym_2662.GL.aux_sym_4230 T → aux_sym_2504.Spec T S g Λ Pm →
    (aux_sym_6058 T S → aux_sym_6058 T (aux_sym_2504.aux_sym_8053 S)) ∧
    (∀ (k : ℕ) (h_step_42819 : Fin k → M.ι), aux_sym_7508 (aux_sym_2504.aux_sym_8053 S) (complexDef_378 T (aux_sym_2504.eg ∘ h_step_42819))) ∧
    ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) → aux_sym_6058 T S' →
      AuxNs3941 (aux_sym_2504.pull S S') S ∧ aux_sym_6058 T (aux_sym_2504.pull S S')

def mvpolySubmoduleComplexDef_4 : Prop :=
  ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (aux_sym_2504 : AuxNs223 M),
    aux_sym_2662.GL.aux_sym_4230 T → aux_sym_2504.Spec T S g Λ Pm → ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) → auxDef_2642 T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ aux_sym_2662.GL.Loc T (aux_sym_2504.pull S S')

def schemeMvpolySubmoduleDef : Prop :=
  ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (aux_sym_2504 : AuxNs223 M),
    aux_sym_2662.GL.aux_sym_4230 T → aux_sym_2504.Spec T S g Λ Pm → aux_sym_2504.aux_sym_4054 = aux_sym_2504.ℓ → 0 < aux_sym_2504.ℓ →
    ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) →
    (∀ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ t0 : Fin aux_sym_2504.aux_sym_4937 → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ aux_sym_2662.GL.Loc T (aux_sym_2504.pull S S')

def aux_sym_9010 : Prop :=
  ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (aux_sym_2504 : AuxNs223 M),
    aux_sym_2662.GL.aux_sym_4230 T → aux_sym_2504.Spec T S g Λ Pm → ∀ (k : ℕ) (h_step_42819 : Fin k → M.ι), Function.Injective h_step_42819 →
    ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) →
    (∃ Dg : ℕ, ∀ᶠ m in aux_sym_10496, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (aux_sym_2504.eg (h_step_42819 i))) G = 0) →
    auxDef_7677 (aux_sym_2504.pull S S') g (Finset.univ.image h_step_42819)

def aux_sym_2249 : Prop :=
  ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (aux_sym_2504 : AuxNs223 M), aux_sym_2504.Spec T S g Λ Pm →
    ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, ∀ y : ℂ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AnalyticAt ℂ y 0 → y 0 = aux_sym_2504.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, aux_sym_2504.f i m (y s) = 0) ∧ aux_sym_2504.h m (y s) = aux_sym_2504.h m (aux_sym_2504.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_2504.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![aux_sym_2504.aux_sym_3966 m (y s) e, aux_sym_2504.aux_sym_3966 m (y s) e'] H = 0) →
      complexDef_275 M m x.1

def aux_sym_10071 : Prop :=
  aux_sym_2249 → ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (aux_sym_2504 : AuxNs223 M) (k : ℕ) (h_step_42819 : Fin k → M.ι),
    aux_sym_2662.GL.aux_sym_4230 T → AuxNs1625 M S g → aux_sym_2504.Spec T S g Λ Pm → mvpolyComplexEventuallyDef_7 S g Pm (Finset.univ.image h_step_42819) →
    ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) → aux_sym_6058 T S' →
      aux_sym_7508 S' (aux_sym_2662.GL.linearMapComplexAnalyticDef_2 aux_sym_2504.f aux_sym_2504.h (aux_sym_2504.eg ∘ h_step_42819)) → False

def aux_sym_1732 : Prop :=
  aux_sym_2662.B.mvpolyComplexFinsetDef_10 → aux_sym_2249 → tendstoEventuallyFilterDef → ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (aux_sym_2504 : AuxNs223 M) (k : ℕ)
    (h_step_42819 : Fin k → M.ι) (δ : ℕ), M.AuxNs149 → 1 ≤ k → Function.Injective h_step_42819 → aux_sym_2662.GL.aux_sym_4230 T →
    AuxNs1625 M S g → aux_sym_2504.Spec T S g Λ Pm → mvpolyComplexEventuallyDef_7 S g Pm (Finset.univ.image h_step_42819) → 1 ≤ δ →
    (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) → aux_sym_6058 T S' →
      aux_sym_7508 S' (aux_sym_2662.GL.linearMapComplexAnalyticDef_5 aux_sym_2504.f aux_sym_2504.h (aux_sym_2504.eg ∘ h_step_42819)) →
      ∃ (S'' : AuxNs274 M.K 0) (g' : AuxNs2351 M), AuxNs3941 S'' (aux_sym_2504.pull S S') ∧ aux_sym_6058 T S'' ∧
        AuxNs1625 M S'' g' ∧ eventuallyDef_9 S'' g'

def mvpolyComplexFinsetDef_7 : Prop :=
  tendstoEventuallyFilterDef → ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (k : ℕ) (aux_sym_9461 : Finset M.ι),
    aux_sym_2662.GL.aux_sym_4230 T → AuxNs1625 M S g → aux_sym_6058 T S → finsetCardDef_87 S g k → aux_sym_9461.card = k →
    ∃ S' : AuxNs274 M.K 0, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ (auxDef_7677 S' g aux_sym_9461 ∨
      ∃ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, aux_sym_7508 S' (fun m x => MvPolynomial.eval (aux_sym_6010 (g m x)) (Pm e m) = 0)) ∧
        mvpolyComplexEventuallyDef_7 S' g Pm aux_sym_9461)

def finsetCardDef_11 (M : AuxNs400) (T : ℕ → ℝ) : Prop :=
  ∀ (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (k : ℕ) (aux_sym_9461 : Finset M.ι), aux_sym_2662.GL.aux_sym_4230 T → AuxNs1625 M S g → aux_sym_6058 T S →
    finsetCardDef_87 S g k → aux_sym_9461.card = k →
    ∃ S' : AuxNs274 M.K 0, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ 1 ≤ k ∧
      (auxDef_7677 S' g aux_sym_9461 ∨ ∃ g' : AuxNs2351 M, AuxNs1625 M S' g' ∧ eventuallyDef_9 S' g')

def auxDef_12412 : Prop :=
  aux_sym_2662.F.mvpolyComplexDerivDef_5 → aux_sym_2662.B.mvpolyComplexFinsetDef_10 → tendstoEventuallyFilterDef → tendstoEventuallyFilterDef_2 → aux_sym_2662.GL.auxDef_11854 → mvpolySubmoduleComplexDef_7 → mvpolySubmoduleComplexDef_4 → aux_sym_2249 → aux_sym_10071 → aux_sym_1732 →
    mvpolyComplexFinsetDef_7 → aux_sym_9010 → schemeMvpolySubmoduleDef → ∀ (M : AuxNs400) (T : ℕ → ℝ), M.AuxNs149 → auxDef_9597 M T → finsetCardDef_11 M T

theorem aux_lem_32891 {M : AuxNs400} (S : AuxNs274 M.K 0) (g : AuxNs2351 M) : finsetCardDef_87 S g (Fintype.card M.ι) := by
  refine ⟨1, le_rfl, fun J aux_sym_5952 => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  omega

theorem aux_lem_10973 {M : AuxNs400} (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (hc : eventuallyDef_9 S g) :
    finsetCardDef_87 S g 0 := by
  refine ⟨1, le_rfl, fun J aux_sym_5952 => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using aux_sym_5952)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (aux_sym_6010 g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => aux_sym_6010 g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (aux_sym_6010 g₀ e) : MvPolynomial M.ι ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial M.ι ℂ).totalDegree
            (MvPolynomial.C (aux_sym_6010 g₀ e) : MvPolynomial M.ι ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def aux_sym_1764 : Prop :=
  ∀ (M : AuxNs400) (T : ℕ → ℝ), finsetCardDef_11 M T → ∀ (S : AuxNs274 M.K 0) (g : AuxNs2351 M),
    aux_sym_2662.GL.aux_sym_4230 T → AuxNs1625 M S g → aux_sym_6058 T S → False

def auxDef_5558 : Prop :=
  ∀ (M : AuxNs400) (T : ℕ → ℝ), M.AuxNs149 → aux_sym_2662.F.mvpolyComplexDerivDef_5 → aux_sym_2662.B.mvpolyComplexFinsetDef_10 → tendstoEventuallyFilterDef → tendstoEventuallyFilterDef_2 → auxDef_9597 M T →
    ∀ (S : AuxNs274 M.K 0) (g : AuxNs2351 M), aux_sym_2662.GL.aux_sym_4230 T → AuxNs1625 M S g → aux_sym_6058 T S → False

theorem aux_decl_906 (n1 : aux_sym_2662.GL.auxDef_11854) (h_step_44090 : mvpolySubmoduleComplexDef_7) (h_step_31526 : mvpolySubmoduleComplexDef_4) (aux_sym_10718 : aux_sym_2249) (h_step_9181 : aux_sym_10071) (h_step_45034 : aux_sym_1732)
    (h_step_8500 : mvpolyComplexFinsetDef_7) (h_step_39213 : aux_sym_9010) (h_step_40377 : schemeMvpolySubmoduleDef) (li : auxDef_12412) (aux_sym_3490 : aux_sym_1764) : auxDef_5558 := by
  intro M T hM aux_sym_8248 aux_sym_1126 pf pc fr S g hT hR hB
  exact aux_sym_3490 M T (li aux_sym_8248 aux_sym_1126 pf pc n1 h_step_44090 h_step_31526 aux_sym_10718 h_step_9181 h_step_45034 h_step_8500 h_step_39213 h_step_40377 M T hM fr) S g hT hR hB

abbrev AuxNs3910 (n k : ℕ) : Type := Fin n ⊕ Fin k

abbrev auxDef_11160 (c c' : ℕ) : Type := (Fin c × Fin 2 × Fin 2) ⊕ Fin c'

def aux_decl_215 {n k : ℕ} (ζ : AuxNs3910 n k → ℂ) : AuxNs3910 n k → ℂ :=
  Sum.elim (fun i => aux_sym_2662.aux_sym_5590 (ζ (Sum.inl i))) (fun j => aux_sym_2758 (ζ (Sum.inr j)))

def aux_sym_3303 {c c' : ℕ} (d : auxDef_11160 c c' → ℂ) (e : Fin c) (r s : Fin 2) : ℂ := d (Sum.inl (e, r, s))

def mvpolyComplexFinsetDef_21 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : auxDef_11160 c c' → ℂ) (ζ : AuxNs3910 n k → ℂ) : Prop :=
  (∀ F ∈ aux_sym_4881, MvPolynomial.eval (aux_decl_215 ζ) F = 0) ∧ (∀ i : Fin n, 0 < (ζ (Sum.inl i)).im) ∧
    (∀ e : Fin c, aux_sym_3303 d e 0 0 * aux_sym_3303 d e 1 1 - aux_sym_3303 d e 0 1 * aux_sym_3303 d e 1 0 ≠ 0 ∧
      aux_sym_3303 d e 0 0 * ζ (Sum.inl (pr e).1) + aux_sym_3303 d e 0 1 =
        ζ (Sum.inl (pr e).2) * (aux_sym_3303 d e 1 0 * ζ (Sum.inl (pr e).1) + aux_sym_3303 d e 1 1) ∧
      ((pr e).1 = (pr e).2 → aux_sym_3303 d e 1 0 ≠ 0)) ∧
    ∀ l : Fin c', ∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j) = d (Sum.inr l)

def mvpolyComplexNormDef_3 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d : auxDef_11160 c c' → ℤ) (ζ : AuxNs3910 n k → ℂ) : Prop :=
  mvpolyComplexFinsetDef_21 pr aux_sym_4881 a (aux_sym_6010 d) ζ ∧ (∀ e, |((d e : ℤ) : ℝ)| ≤ T) ∧ (∀ v, ‖ζ v‖ ≤ T) ∧
    (∀ v, |(ζ v).re| ≤ 1) ∧ ∀ i : Fin n, 1 / 2 ≤ (ζ (Sum.inl i)).im

def mvpolyComplexAnalyticDef_2 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (p : AuxNs3910 n k → ℂ) : Prop :=
  ∃ (d : ℂ → auxDef_11160 c c' → ℂ) (ζ : ℂ → AuxNs3910 n k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
    ζ 0 = p ∧ ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), mvpolyComplexFinsetDef_21 pr aux_sym_4881 a (d s) (ζ s)) ∧
    ∀ e e' : auxDef_11160 c c', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

def mvpolyComplexFinsetDef_3 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ))
    (ε : ℝ), 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (a : Fin c' → Fin k → ℤ)
      (aux_sym_4990 : Finset (AuxNs3910 n k → ℂ)), (∀ ζ ∈ aux_sym_4990, ∃ d : auxDef_11160 c c' → ℤ, mvpolyComplexNormDef_3 pr aux_sym_4881 T a d ζ) →
      c0 * T ^ ε < (aux_sym_4990.card : ℝ) → ∃ p ∈ aux_sym_4990, mvpolyComplexAnalyticDef_2 pr aux_sym_4881 a p

def aux_sym_4636 {n k : ℕ} (x : Fin (n + k) → ℂ) : AuxNs3910 n k → ℂ := fun v => x (finSumFinEquiv v)

def aux_sym_8754 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ)
    (ζ : AuxNs3910 n k → ℂ) : Fin c ⊕ Fin c' → MvPolynomial (auxDef_11160 c c') ℂ :=
  Sum.elim
    (fun e => MvPolynomial.X (Sum.inl (e, 0, 0) : auxDef_11160 c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
      MvPolynomial.X (Sum.inl (e, 0, 1) : auxDef_11160 c c') - MvPolynomial.C (ζ (Sum.inl (pr e).2)) *
        (MvPolynomial.X (Sum.inl (e, 1, 0) : auxDef_11160 c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
          MvPolynomial.X (Sum.inl (e, 1, 1) : auxDef_11160 c c')))
    (fun l => MvPolynomial.C (∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j)) -
      MvPolynomial.X (Sum.inr l : auxDef_11160 c c'))

def complex_aux_7 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) : AuxNs400 where
  K := n + k
  ι := auxDef_11160 c c'
  L := Fin c ⊕ Fin c'
  aux_sym_3505 m d x := mvpolyComplexFinsetDef_21 pr aux_sym_4881 (a m) d (aux_sym_4636 x)
  AuxStruct77 m d x := mvpolyComplexNormDef_3 pr aux_sym_4881 (T m) (a m) d (aux_sym_4636 x)
  R l m x := aux_sym_8754 pr (a m) (aux_sym_4636 x) l

def mvpolyComplexDef_7 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ) (ζ : AuxNs3910 n k → ℂ)
    (l : Fin c ⊕ Fin c'), (aux_sym_8754 pr a ζ l).totalDegree ≤ 1

def mvpolyComplexFinsetDef_14 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : auxDef_11160 c c' → ℂ) (ζ : AuxNs3910 n k → ℂ), mvpolyComplexFinsetDef_21 pr aux_sym_4881 a d ζ →
    ∀ l, MvPolynomial.eval d (aux_sym_8754 pr a ζ l) = 0

def complexDef_23 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d d' : auxDef_11160 c c' → ℤ) (ζ ζ' : AuxNs3910 n k → ℂ),
    mvpolyComplexNormDef_3 pr aux_sym_4881 T a d ζ → mvpolyComplexNormDef_3 pr aux_sym_4881 T a d' ζ' → (∀ l, MvPolynomial.eval (aux_sym_6010 d') (aux_sym_8754 pr a ζ l) = 0) →
    mvpolyComplexNormDef_3 pr aux_sym_4881 T a d' ζ

theorem of_mvpoly_complex_lem_45 (h1 : mvpolyComplexDef_7) (h2 : mvpolyComplexFinsetDef_14) (h3 : complexDef_23) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : (complex_aux_7 pr aux_sym_4881 T a).AuxNs149 :=
  ⟨fun l m x => h1 n k c c' pr (a m) (aux_sym_4636 x) l,
    fun m d x hR l => h2 n k c c' pr aux_sym_4881 (a m) d (aux_sym_4636 x) hR l,
    fun m d d' x x' h h' hr => h3 n k c c' pr aux_sym_4881 (T m) (a m) d d' (aux_sym_4636 x) (aux_sym_4636 x') h h' hr⟩

def mvpolyComplexFinsetDef_4 : Prop :=
  (∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : AuxNs274 (n + k) 0) (g : AuxNs2351 (complex_aux_7 pr aux_sym_4881 T a)),
    aux_sym_2662.GL.aux_sym_4230 T → AuxNs1625 (complex_aux_7 pr aux_sym_4881 T a) S g → aux_sym_6058 T S → False) → mvpolyComplexFinsetDef_3

def mvpolyComplexFinsetDef_22 : Prop :=
  tendstoEventuallyFilterDef → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : AuxNs274 (n + k) 0) (g : AuxNs2351 (complex_aux_7 pr aux_sym_4881 T a)),
    aux_sym_2662.GL.aux_sym_4230 T → AuxNs1625 (complex_aux_7 pr aux_sym_4881 T a) S g → aux_sym_6058 T S → aux_sym_2662.GL.auxDef_7164 T S →
    ∃ (S' : AuxNs274 (n + k) 0) (σ : Fin (n + k) → ℝ), AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧
      (∀ j, σ j = 1 ∨ σ j = -1) ∧ (∀ i : Fin n, σ (Fin.castAdd k i) = 1) ∧
      ∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ aux_sym_2662.GL.Loc T S →
        aux_sym_7508 S' (fun m x => aux_sym_5128 T m < σ j * (x.1 j).im)

def AuxNs223.aux_decl_878 {M : AuxNs400} (aux_sym_2504 : AuxNs223 M) (T : ℕ → ℝ) : Prop :=
  ∃ (hl : aux_sym_2504.aux_sym_4054 = aux_sym_2504.ℓ) (h_step_13270 : Fin aux_sym_2504.ℓ → Fin aux_sym_2504.aux_sym_4937), ∀ (m : ℕ) (x : X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ) (l : Fin aux_sym_2504.ℓ),
    aux_sym_2504.h m x (Fin.cast hl.symm l) = x.2 l - ((T m : ℝ) : ℂ) * x.1 (h_step_13270 l)

def schemeMvpolyComplexDef : Prop :=
  tendstoEventuallyFilterDef → tendstoEventuallyFilterDef_2 → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n)
    (aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ)) (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ)
    (S : AuxNs274 (n + k) 0) (g : AuxNs2351 (complex_aux_7 pr aux_sym_4881 T a)) (σ : Fin (n + k) → ℝ),
    aux_sym_2662.GL.aux_sym_4230 T → AuxNs1625 (complex_aux_7 pr aux_sym_4881 T a) S g → aux_sym_6058 T S →
    (∀ j, σ j = 1 ∨ σ j = -1) → (∀ i : Fin n, σ (Fin.castAdd k i) = 1) →
    (∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ aux_sym_2662.GL.Loc T S →
      aux_sym_7508 S (fun m x => aux_sym_5128 T m < σ j * (x.1 j).im)) →
    ∀ (Pm : auxDef_11160 c c' → ℕ → MvPolynomial (auxDef_11160 c c') ℂ) (δ : ℕ),
      (∀ e m, (Pm e m).totalDegree ≤ δ) →
      (∀ e, aux_sym_7508 S (fun m x => MvPolynomial.eval (aux_sym_6010 (g m x)) (Pm e m) = 0)) →
      ∃ (S' : AuxNs274 (n + k) 0) (aux_sym_2504 : AuxNs223 (complex_aux_7 pr aux_sym_4881 T a)), AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧
        aux_sym_2504.Spec T S' g (aux_sym_2662.GL.Loc T S) Pm ∧ aux_sym_2504.aux_decl_878 T

def auxDef_8449 : Prop :=
  aux_sym_2662.GL.complexEventuallyNormDef_2 → aux_sym_2662.GL.linearMapComplexEventuallyDef → aux_sym_2662.GL.submoduleLinIndepComplexDef → aux_sym_2662.F.auxDef_5500 → aux_sym_2662.F.auxDef_3733 → aux_sym_2662.F.complexTendstoFilterDef_2 → aux_sym_2662.F.tendstoFilterDef_2 →
    aux_sym_2662.F.complexDef_75 → schemeMvpolyComplexDef

theorem of_mvpoly_complex_lem_77 (aux_sym_1186 : mvpolyComplexFinsetDef_22) (aux_sym_8244 : schemeMvpolyComplexDef) (pf : tendstoEventuallyFilterDef) (pc : tendstoEventuallyFilterDef_2) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (aux_sym_4881 : Finset (MvPolynomial (AuxNs3910 n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : auxDef_9597 (complex_aux_7 pr aux_sym_4881 T a) T := by
  intro S g hT hR hB hM Pm δ aux_sym_8921 h_step_17180
  obtain ⟨S1, σ, hs1, hB1, hσ, h_step_22632, hL⟩ := aux_sym_1186 pf n k c c' pr aux_sym_4881 T a S g hT hR hB hM
  have h_step_12015 : aux_sym_2662.GL.Loc T S1 = aux_sym_2662.GL.Loc T S := hM S1 hs1 hB1
  obtain ⟨aux_sym_7370, aux_sym_2504, aux_sym_4074, aux_sym_4104, hF, -⟩ := aux_sym_8244 pf pc n k c c' pr aux_sym_4881 T a S1 g σ hT (aux_lem_25635 hR hs1) hB1
    hσ h_step_22632 (fun j hj => hL j (by rwa [h_step_12015] at hj)) Pm δ aux_sym_8921 (fun e => aux_lem_25635 (h_step_17180 e) hs1)
  refine ⟨aux_sym_7370, aux_sym_2504, fun m => (aux_sym_4074 m).trans (hs1 m), aux_sym_4104, ?_⟩
  rw [← h_step_12015]
  exact hF

theorem aux_lem_12821 (aux_sym_8248 : aux_sym_2662.F.mvpolyComplexDerivDef_5) (aux_sym_1126 : aux_sym_2662.B.mvpolyComplexFinsetDef_10) (pf : tendstoEventuallyFilterDef) (pc : tendstoEventuallyFilterDef_2) (desc : auxDef_5558)
    (st : mvpolyComplexFinsetDef_4) (h1 : mvpolyComplexDef_7) (h2 : mvpolyComplexFinsetDef_14) (h3 : complexDef_23) (aux_sym_1186 : mvpolyComplexFinsetDef_22) (aux_sym_8244 : schemeMvpolyComplexDef) : mvpolyComplexFinsetDef_3 :=
  st fun _ _ _ _ pr aux_sym_4881 T a S g hT hR hB =>
    desc (complex_aux_7 pr aux_sym_4881 T a) T (of_mvpoly_complex_lem_45 h1 h2 h3 pr aux_sym_4881 T a) aux_sym_8248 aux_sym_1126 pf pc
      (of_mvpoly_complex_lem_77 aux_sym_1186 aux_sym_8244 pf pc pr aux_sym_4881 T a) S g hT hR hB

def auxDef_13849 : Prop :=
  aux_sym_2662.F.mvpolyComplexDerivDef_5 → aux_sym_2662.B.mvpolyComplexFinsetDef_10 → tendstoEventuallyFilterDef → tendstoEventuallyFilterDef_2 → aux_sym_2662.GL.auxDef_11854 → mvpolySubmoduleComplexDef_7 → mvpolySubmoduleComplexDef_4 → aux_sym_2249 → aux_sym_10071 → aux_sym_1732 →
    mvpolyComplexFinsetDef_7 → aux_sym_9010 → schemeMvpolySubmoduleDef → auxDef_12412 → aux_sym_1764 → mvpolyComplexFinsetDef_4 → mvpolyComplexDef_7 → mvpolyComplexFinsetDef_14 → complexDef_23 → mvpolyComplexFinsetDef_22 → schemeMvpolyComplexDef → mvpolyComplexFinsetDef_3

theorem aux_lem_2789 : auxDef_13849 := by
  intro aux_sym_8248 aux_sym_1126 pf pc n1 h_step_44090 h_step_31526 aux_sym_10718 h_step_9181 h_step_45034 h_step_8500 h_step_39213 h_step_40377 li aux_sym_3490 st h1 h2 h3 aux_sym_1186 aux_sym_8244
  exact aux_lem_12821 aux_sym_8248 aux_sym_1126 pf pc (aux_decl_906 n1 h_step_44090 h_step_31526 aux_sym_10718 h_step_9181 h_step_45034 h_step_8500 h_step_39213 h_step_40377 li aux_sym_3490) st h1 h2 h3 aux_sym_1186 aux_sym_8244

end

end aux_sym_2662.AuxNs667
