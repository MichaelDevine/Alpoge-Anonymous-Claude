import Proofs.WittVector.WittNumberFieldPlace21
import Proofs.WittVector.WittMvpolyPoly73
import Proofs.WittVector.WittNumberFieldPlace24

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module aux_sym_4157 aux_sym_5167.V.aux_sym_280 aux_sym_5167.V.aux_sym_286
  aux_sym_5167.V.AuxNs272
open aux_sym_5167.aux_sym_10678.Core (AuxNs400 AuxNs4661)
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 AuxNs210)
open aux_sym_5167.aux_sym_10678.AuxNs5246 (AuxNs6115)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def mvpolyDef_20 : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, aux_sym_388 (G (N + E)) τ ∧
    mvpolyCoeffAevalDef_4 E τ

def mvpolyPolyCardDef_8 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ)
    (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → AuxNs3237 g 𝒜 → aux_sym_388 g τ →
    ∃ ℬ, AuxNs3237 (G g) ℬ ∧ AuxNs311 𝒜 M τ ℬ

def mvpolyIdealDef_8 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.AuxNs454 I → mvpolyCoeffAevalDef_4 E τ → AuxNs311 𝒜 M τ ℬ →
    numberFieldPlaceMvpolyDef_31 ℬ I d e δ C r ρ → numberFieldPlaceMvpolyDef_31 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def wittMvpolyIdealDef_2 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : AuxNs400 γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → AuxNs4843 g 𝓜 →
      ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → AuxNs1139 I c → ∃ ρ :
        aux_sym_3628 p Φ (AuxStruct4 (AuxNs536 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J,
          ((ρ f).coeff j).coeff J ∈ submoduleDef_45 p _ K 1 (N * aux_sym_377 p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : aux_sym_3628 p (Fin s) A) (Θ : WittVector p A)
          (v : aux_sym_3628 p Φ A),
        aux_decl_954 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : aux_sym_87 fun _ : Fin s => n, t ≤ aux_sym_377 p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (aux_sym_2771 : WittVector p A) (v' : aux_sym_3628 p Φ A),
          aux_decl_954 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) aux_sym_2771 v' ∧ ∀ f,
              AuxNs4661 n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x =>
                (ε x.1.1).coeff x.1.2) (ρ f)))

end aux_sym_5167.V.aux_sym_7037.AuxNs207
