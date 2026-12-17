module
public import Proofs.WittVector.WittDerivationKaehler
public import Proofs.Derivation.DerivationKaehlerMvpolyDefs

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

def auxDef_12666 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : aux_sym_2482 g n n' ι B S R K) (ε : R)
    (δ : B → R), AuxNs1965 p 𝒟.base ε δ → ∀ c, ∃ δ' : S → K, AuxNs1965 p 𝒟.red (algebraMap R K ε) δ' ∧
      (∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) ∧
      ∀ v ∈ 𝒟.aux_sym_4269 c, δ' v ∈ 𝒟.aux_sym_7565 c

def auxDef_7218 : Prop := ringHomAlgHomPrimeDef_6 → auxDef_12666

def ringHomAlgHomPrimeDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] [CharP A p]
    (𝒟 : aux_sym_2482 g n n' ι B S R K) (π : S →+* A) (h : S → A), AuxNs1965 p π 0 h →
    (∀ b, h (algebraMap B S b) = 0) → ∃ γ : Fin g → A,
      (∀ v, h v = ∑ a, π (𝒟.derivation_fld a v) ^ p * γ a) ∧
      ∀ a (m : ℕ) (u v : Fin m → S),
        (∀ b, ∑ i, u i * 𝒟.derivation_fld b (v i) = if a = b then 1 else 0) →
          γ a = ∑ i, π (u i) ^ p * h (v i)

def auxDef_3048 : Prop := kaehlerRingHomAlgHomDef → ringHomAlgHomPrimeDef

def primeDef_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : aux_sym_2482 g n n' ι B S R K) (ε : R)
    (δ : B → R), AuxNs1965 p 𝒟.base ε δ → ∃ δ' : S → K, 𝒟.AuxNs1031 p ε δ δ'

def auxDef_2950 : Prop := auxDef_12666 → ringHomAlgHomPrimeDef → primeDef_15

def primeDef_148 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : aux_sym_2482 g n n' ι B S R K) (ε : R)
    (δ : B → R) (δ' : S → K), 𝒟.AuxNs1031 p ε δ δ' → ∃ ϖ : Fin g → 𝒟.aux_sym_4531, 𝒟.AuxNs664 p ε δ ϖ

def auxDef_3526 : Prop := derivationPrimeDef_5 → ringHomAlgHomPrimeDef → primeDef_148

def auxDef_181 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K B' S' R' K' I : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP K' p] [Fintype I]
    (𝒟 : aux_sym_2482 g n n' ι B S R K) (h_step_43268 : aux_sym_2482 g n n' ι B' S' R' K') (φ : 𝒟.AuxStruct202 h_step_43268)
    (ε : I → R) (δ : I → B → R) (ϖ : I → Fin g → 𝒟.aux_sym_4531) (ε' : R') (δ' : B → R')
    (h_step_43885 : Fin g → h_step_43268.aux_sym_4531) (t : I → R') (w : R'),
    (∀ i, 𝒟.AuxNs664 p (ε i) (δ i) (ϖ i)) → φ.AuxNs664 p ε' δ' h_step_43885 →
    w * ε' = ∑ i, t i * φ.aux_sym_9295 (ε i) →
    (∀ b, w * δ' b = ∑ i, t i * φ.aux_sym_9295 (δ i b)) →
      ∀ a, ∃ z : h_step_43268.aux_decl_58 n, w • ∑ c, φ.matrix c a ^ p • h_step_43885 c =
        ∑ i, t i • φ.push (ϖ i a) + h_step_43268.linearMapDef_2 z

def auxDef_13376 : Prop := ringHomAlgHomPrimeDef → auxDef_181

def derivationSumDef_5 : Prop :=
  ∀ (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] (𝒟 : aux_sym_2482 g n n' ι B S R K) (E : Derivation R K K) (c : ι),
    (∀ z ∈ 𝒟.aux_sym_7565 c, E z ∈ 𝒟.aux_sym_7565 c) →
      ∃ l : Fin g → K, (∀ a, l a ∈ 𝒟.aux_sym_7565 c) ∧ ∀ z, E z = ∑ a, l a * 𝒟.field a z

def linearMapAlgHomPrimeDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : aux_sym_2482 g n n' ι B S R K),
    ∃ Ψ : Fin g → 𝒟.aux_sym_4531 →ₗ[R] 𝒟.aux_sym_7565 𝒟.origin, (∀ b z, Ψ b (𝒟.linearMapDef_2 z) = 0) ∧
      ∀ ε δ ϖ, 𝒟.AuxNs664 p ε δ ϖ → ∀ a b,
        Ψ b (ϖ a) = algebraMap R _ (if a = b then ε else 0)

def auxDef_679 : Prop := derivationPrimeDef_3 → derivationPrimeDef_2 → derivationSumDef_5 → linearMapAlgHomPrimeDef

def matrixDetRingHomDef_4 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : aux_sym_2482 g n n' ι B S R K) (μ : 𝒟.aux_sym_5061 J L)
    (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A)
    (N : Matrix (Fin g) (Fin g) A),
    μ.auxDef_11137 y β γ (fun a => ∑ c, N c a • u c) = N.det * μ.auxDef_11137 y β γ u

def submoduleRingHomDef_6 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : aux_sym_2482 g n n' ι B S R K)
    (μ : 𝒟.aux_sym_5061 J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), Module.rank R (𝒟.aux_decl_58 n) ≤ r + 1 →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.aux_sym_77 y (𝒟.linearMapDef_2 z))) →
      μ.auxDef_11137 y β γ u = μ.auxDef_11137 y β γ u'

def auxDef_8178 : Prop := matrixDetLinIndepDef_4 → submoduleRingHomDef_6

def mvpolyLinIndepRingHomDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] [Fintype L] [Fintype σ]
    [Field A] (𝒟 : aux_sym_2482 g n n' ι B S R K) (μ : 𝒟.aux_sym_5061 J L) (ε : R) (δ₀ : B → R)
    (δ : σ → B → R) (h_step_16134 : Fin g → 𝒟.aux_sym_4531) (ϖ : σ → Fin g → 𝒟.aux_sym_4531) (y : R →+* A) (t : σ → A)
    (e : 𝒟.aux_sym_7565 𝒟.origin →+* A) (β : Fin r → J), μ.AuxStruct11 → 𝒟.AuxNs664 p ε δ₀ h_step_16134 →
    (∀ s, 𝒟.AuxNs664 p 0 (δ s) (ϖ s)) → y ε ≠ 0 → (∀ a, e (algebraMap R _ a) = y a) →
    LinearIndependent A (fun b => μ.aux_sym_77 y (𝒟.linearMapDef_2 (μ.func (β b)))) →
      ∃ γ, MvPolynomial.eval₂ y t (μ.polynomial β γ h_step_16134 ϖ) ≠ 0

def auxDef_6239 : Prop := linearMapAlgHomPrimeDef → matrixDetLinIndepDef_5 → mvpolyLinIndepRingHomDef

def ringHomPrimeSumDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B R σ : Type) [CommRing B] [CommRing R] [CharP R p] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) (F : AuxNs1260 ℤ f W) (π : B →+* R) (δ : B → R),
    AuxNs1965 p π 1 δ →
      AuxNs1965 p π (π W ^ p) (F.ringHomSumDef_5 p π δ) ∧ (∀ i, AuxNs1965 p π 0 (F.ringHomDef_48 p π i)) ∧
      (∀ j, F.ringHomSumDef_5 p π δ (f j) = 0) ∧
      (∀ i j, F.ringHomDef_48 p π i (f j) = if i = j then π W ^ p else 0) ∧
      ∀ (A : Type) [CommRing A] [CharP A p] (x : R →+* A) (ε : A) (δ' : B → A),
        AuxNs1965 p (x.comp π) ε δ' → ∀ b, x (π W) ^ p * δ' b =
          ε * x (F.ringHomSumDef_5 p π δ b) + ∑ i, δ' (f i) * x (F.ringHomDef_48 p π i b)

def auxDef_14183 : Prop := kaehlerRingHomAlgHomDef → ringHomPrimeSumDef

def primeDef_185 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : aux_sym_2482 g n n' ι B S R K)
    (Γ : 𝒟.RingHomAlgHomIUnionStruct) (φ : 𝒟.AuxStruct202 𝒟) (t : Rˣ) (z : R) (δ : B → R) (ϖ : Fin g → 𝒟.aux_sym_4531),
    (∀ d, ∀ v ∈ Γ.degree d, φ.onFun (𝒟.red v) = ((t ^ d : Rˣ) : R) • 𝒟.red v) →
    𝒟.AuxNs664 p 1 δ ϖ → ∃ δ' : B → R, AuxNs1965 p (φ.aux_sym_9295.comp 𝒟.base) 1 δ' ∧
      (∀ b ∈ Γ.fld_600 1, δ' b = (t : R) ^ p * δ b + z * 𝒟.base b ^ p) ∧ φ.AuxNs664 p 1 δ' ϖ

def auxDef_6067 : Prop := auxDef_642 → derivationPrimeDef_5 → primeDef_185

def AuxNs352 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [IsDomain R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : aux_sym_2482 g n n' ι B S R K)
    (h_step_43268 : aux_sym_2482 g n n' ι B' S' R' K') (φ : 𝒟.AuxStruct202 h_step_43268) (μ : 𝒟.aux_sym_5061 J L)
    (μ' : h_step_43268.aux_sym_5061 J L) (u v : R') (f : σ → B) (W : B) (F : AuxNs1260 ℤ f W) (δ : B → R)
    (h_step_16134 : Fin g → 𝒟.aux_sym_4531) (ϖ : σ → Fin g → 𝒟.aux_sym_4531) (δ' : B → R') (h_step_43885 : Fin g → h_step_43268.aux_sym_4531)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R' (h_step_43268.aux_decl_58 n) ≤ r + 1 →
    μ.AuxNs178 μ' φ u v → AuxNs1965 p 𝒟.base 1 δ → 𝒟.auxDef_13043 p F δ h_step_16134 ϖ →
    AuxNs1965 p (φ.aux_sym_9295.comp 𝒟.base) 1 δ' → φ.AuxNs664 p 1 δ' h_step_43885 →
      MvPolynomial.eval₂ φ.aux_sym_9295 (fun i => δ' (f i)) (μ.polynomial β γ h_step_16134 ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.aux_sym_9295 (𝒟.base W) ^ (p * g) *
          μ'.auxDef_11137 (RingHom.id R') β γ fun a => μ'.aux_sym_77 (RingHom.id R') (h_step_43885 a)

def auxDef_10566 : Prop := ringHomPrimeSumDef → auxDef_181 → matrixDetRingHomDef_4 → submoduleRingHomDef_6 → AuxNs352

def mvpolyRingHomPrimeDef_10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [IsDomain R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : aux_sym_2482 g n n' ι B S R K) (μ : 𝒟.aux_sym_5061 J L)
    (f f' : σ → B) (W W' : B) (F : AuxNs1260 ℤ f W) (F' : AuxNs1260 ℤ f' W') (δ : B → R)
    (h_step_16134 h_step_12683 : Fin g → 𝒟.aux_sym_4531) (ϖ h_step_43885 : σ → Fin g → 𝒟.aux_sym_4531) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R (𝒟.aux_decl_58 n) ≤ r + 1 →
    AuxNs1965 p 𝒟.base 1 δ → 𝒟.auxDef_13043 p F δ h_step_16134 ϖ → 𝒟.auxDef_13043 p F' δ h_step_12683 h_step_43885 →
    AuxNs1965 p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * MvPolynomial.eval₂ y (fun i => η (f i)) (μ.polynomial β γ h_step_16134 ϖ) =
        y (𝒟.base W) ^ (p * g) *
          MvPolynomial.eval₂ y (fun i => η (f' i)) (μ.polynomial β γ h_step_12683 h_step_43885)

def auxDef_13644 : Prop := ringHomPrimeSumDef → auxDef_181 → matrixDetRingHomDef_4 → submoduleRingHomDef_6 → mvpolyRingHomPrimeDef_10

end aux_sym_5167.aux_sym_6953.AuxNs60
