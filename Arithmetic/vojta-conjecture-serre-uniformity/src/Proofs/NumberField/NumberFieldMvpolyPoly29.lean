import Proofs.NumberField.NumberFieldPlaceMvpoly37
import Proofs.NumberField.NumberFieldMvpolyAlgHom6

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs391.AuxNs4013
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.AuxNs108 (aux_sym_6738 aux_decl_136)
open Fintype (card)

def AuxNs4162 : Prop := ∀ (F γ ι K S : Type) [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
  (c : γ → F) (T : ι → K) (Θ : K) (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), AlgebraicIndependent F T →
  W.Monic → AuxNs6735.mvpolyPolyCoeffDef (algebraMap F K ∘ c) T Θ W → mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) T Θ W = 0 →
  mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) T Θ P = 0 → ∀ (t : ι → S) (θ : S), mvpolyPolyEvalDef_14 (algebraMap F S ∘ c) t θ W = 0 →
    mvpolyPolyEvalDef_14 (algebraMap F S ∘ c) t θ P = 0

def AuxNs4848 : Prop := ∀ (F γ ι K : Type) [Field F] [Fintype ι] [DecidableEq ι] [Field K] [Algebra F K]
  (A : Subring K) (φ : A →+* F) (c : γ → F) (aux_sym_10311 : γ → A), (∀ k, (aux_sym_10311 k : K) = algebraMap F K (c k)) →
  (∀ k, φ (aux_sym_10311 k) = c k) → ∀ (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → F),
  (∀ l, φ (xA l) = x l) → (∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0) →
  mvpolyFinsetAevalDef_14 T (fun i => subst c (ρ i)) x → mvpolyFinsetAevalDef_14 T (fun i => subst c (ρ i)) fun l => (xA l : K)

def AuxNs6174 (G : ℕ → ℕ) : Prop := ∀ (F γ K : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s N : ℕ) (c : γ → F) (T : Fin s → K) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F),
  aux_sym_388 N q → aux_sym_636 (algebraMap F K ∘ c) T q ≠ 0 → aux_sym_636 c t q = 0 →
    mvpolyDef_257 N (G N * (1 + ∑ k, ht (c k))) t

def mvpolyAlgHomAevalDef_31 : Prop := ∀ (F γ σ K : Type) [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  [Field K] [Algebra F K] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F)
  (e : Fin s ↪ σ) (x' : σ ⊕ Fin r → K) (h_step_43419 : K), AlgebraicIndependent F (fun j => x' (.inl (e j))) →
  AuxNs6735.mvpolyPolyCoeffDef (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 𝒮.W →
  mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 𝒮.W = 0 →
  mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 𝒮.B ≠ 0 →
  (∀ l, mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 𝒮.B * x' l =
    mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_43419 (𝒮.A l)) →
  (∀ i, aeval x' (ρ i) = 0) → 𝒮.AuxNs91 ρ c e

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
