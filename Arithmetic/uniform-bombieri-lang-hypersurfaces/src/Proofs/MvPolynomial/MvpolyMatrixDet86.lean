module
public import Proofs.Derivation.DerivationMvpolyMatrix54

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

def aux_sym_2482.aux_sym_5061.AuxNs506 {g n n' : ℕ} {ι B S R K J L : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] {𝒟 : aux_sym_2482 g n n' ι B S R K}
    (μ : 𝒟.aux_sym_5061 J L) (r : ℕ) : Prop :=
  ∀ (z : Fin (r + 1) → 𝒟.aux_decl_58 n) (γ : Fin (r + 1) → L),
    (Matrix.of fun i j => μ.form (γ i) (𝒟.linearMapDef_2 (z j))).det = 0

def matrixDetDef_21 : Prop :=
  ∀ (A κ η : Type) [CommRing A] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (j : η ↪ κ) (M : Matrix κ κ A),
    (∀ ρ : η → κ, (M.submatrix ρ j).det = 0) → M.det = 0

def submoduleRingHomDef_2 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : aux_sym_2482 g n n' ι B S R K)
    (μ : 𝒟.aux_sym_5061 J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), μ.AuxNs506 r →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.aux_sym_77 y (𝒟.linearMapDef_2 z))) →
      μ.auxDef_11137 y β γ u = μ.auxDef_11137 y β γ u'

def auxDef_10680 : Prop := matrixDetDef_21 → submoduleRingHomDef_2

def auxDef_3066 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] (𝒟 : aux_sym_2482 g n n' ι B S R K) (μ : 𝒟.aux_sym_5061 J L),
    Module.rank R (𝒟.aux_decl_58 n) ≤ r + 1 → μ.AuxNs506 r

def auxDef_196 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : aux_sym_2482 g n n' ι B S R K)
    (h_step_43268 : aux_sym_2482 g n n' ι B' S' R' K') (φ : 𝒟.AuxStruct202 h_step_43268) (μ : 𝒟.aux_sym_5061 J L)
    (μ' : h_step_43268.aux_sym_5061 J L) (u v : R') (f : σ → B) (W : B) (F : AuxNs1260 ℤ f W) (δ : B → R)
    (h_step_16134 : Fin g → 𝒟.aux_sym_4531) (ϖ : σ → Fin g → 𝒟.aux_sym_4531) (δ' : B → R') (h_step_43885 : Fin g → h_step_43268.aux_sym_4531)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ'.AuxNs506 r →
    μ.AuxNs178 μ' φ u v → AuxNs1965 p 𝒟.base 1 δ → 𝒟.auxDef_13043 p F δ h_step_16134 ϖ →
    AuxNs1965 p (φ.aux_sym_9295.comp 𝒟.base) 1 δ' → φ.AuxNs664 p 1 δ' h_step_43885 →
      eval₂ φ.aux_sym_9295 (fun i => δ' (f i)) (μ.polynomial β γ h_step_16134 ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.aux_sym_9295 (𝒟.base W) ^ (p * g) *
          μ'.auxDef_11137 (RingHom.id R') β γ fun a => μ'.aux_sym_77 (RingHom.id R') (h_step_43885 a)

def auxDef_9771 : Prop := ringHomPrimeSumDef → auxDef_181 → matrixDetRingHomDef_4 → submoduleRingHomDef_2 → auxDef_196

def ringHomPrimeEvalDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : aux_sym_2482 g n n' ι B S R K) (μ : 𝒟.aux_sym_5061 J L)
    (f f' : σ → B) (W W' : B) (F : AuxNs1260 ℤ f W) (F' : AuxNs1260 ℤ f' W') (δ : B → R)
    (h_step_16134 h_step_12683 : Fin g → 𝒟.aux_sym_4531) (ϖ h_step_43885 : σ → Fin g → 𝒟.aux_sym_4531) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ.AuxNs506 r →
    AuxNs1965 p 𝒟.base 1 δ → 𝒟.auxDef_13043 p F δ h_step_16134 ϖ → 𝒟.auxDef_13043 p F' δ h_step_12683 h_step_43885 →
    AuxNs1965 p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * eval₂ y (fun i => η (f i)) (μ.polynomial β γ h_step_16134 ϖ) =
        y (𝒟.base W) ^ (p * g) * eval₂ y (fun i => η (f' i)) (μ.polynomial β γ h_step_12683 h_step_43885)

def auxDef_8076 : Prop :=
  ringHomPrimeSumDef → auxDef_181 → matrixDetRingHomDef_4 → submoduleRingHomDef_2 → ringHomPrimeEvalDef

def mvpolyAlgHomEvalDef : Prop :=
  ∀ (k G σ : Type) [Field k] [Infinite k] [CommRing G] [Algebra k G] (P Q : MvPolynomial σ G),
    (∀ t : σ → k, eval (fun i => algebraMap k G (t i)) P = eval (fun i => algebraMap k G (t i)) Q)
      → P = Q

def auxDef_13974 : Prop :=
  ∀ (k T σ : Type) [Field k] [Infinite k] [CommRing T] [Algebra k T] (P : MvPolynomial σ T)
    (a : σ → T), (∀ z : k, aeval (fun i => X i + C (z • a i)) P = P) →
      ∀ (S : Type) [CommRing S] (x : T →+* S) (t : σ → S) (z : S),
        eval₂ x (fun i => t i + z * x (a i)) P = eval₂ x t P

def AuxNs3688 : Prop := mvpolyAlgHomEvalDef → auxDef_13974

end aux_sym_5167.aux_sym_6953.AuxNs60
