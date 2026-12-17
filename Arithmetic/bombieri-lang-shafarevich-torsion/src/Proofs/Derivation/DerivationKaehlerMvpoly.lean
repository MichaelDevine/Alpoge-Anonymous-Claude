module
public import Proofs.Derivation.DerivationKaehlerMvpoly5

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

def kaehlerMvpolyIdealDef : Prop :=
  ∀ (B S R K C : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K] [Algebra B S]
    [Algebra B R] [Algebra B K] [Algebra R K] [Algebra S K] [IsScalarTower B R K]
    [IsScalarTower B S K] [Algebra.IsPushout B R S K] [Fintype C] [LinearOrder C] (g n n' : ℕ)
    (𝔞 : Ideal (MvPolynomial C R)) (x : C → Sˣ) (y : C → Kˣ) (o : C)
    (e : Module.Basis (Fin g) S Ω[S⁄B]), n < n' → x o = 1 →
    (∀ a, (y a : K) = algebraMap S K (x a)) →
    Algebra.adjoin B (Set.range (fun a => (x a : S)) ∪ Set.range fun a => (((x a)⁻¹ : Sˣ) : S))
      = ⊤ →
    (∀ c, Algebra.FormallySmooth B (subalgebraDef_21 B x c)) →
    (∀ c a b, e.repr (KaehlerDifferential.D B S ((x a * (x c)⁻¹ : Sˣ) : S)) b ∈ subalgebraDef_21 B x c) →
    (∀ c a, ∃ (m : ℕ) (u v : Fin m → S), (∀ i, u i ∈ subalgebraDef_21 B x c ∧ v i ∈ subalgebraDef_21 B x c) ∧
      e a = ∑ i, u i • KaehlerDifferential.D B S (v i)) →
    Function.Injective (algebraMap R K) → aux_decl_704 𝔞 y → mvpolyLinearMapIdealDef_2 𝔞 2 n →
      ∃ 𝒟 : aux_sym_2482 g n n' C B S R K, 𝒟.base = algebraMap B R ∧ 𝒟.red = algebraMap S K ∧
        𝒟.aux_sym_4269 = subalgebraDef_21 B x ∧ 𝒟.aux_sym_7565 = subalgebraDef_21 R y ∧
        (∀ c, 𝒟.pole c = ((y c)⁻¹ : Kˣ)) ∧ 𝒟.origin = o ∧ 𝒟.coframe = e ∧
        ∀ a v, 𝒟.derivation_fld a v = e.repr (KaehlerDifferential.D B S v) a

def auxDef_2273 : Prop :=
  mvpolyIdealDef_11 → auxDef_10320 → derivationAlgHomDef_12 → derivationKaehlerSumDef →
    kaehlerMvpolyIdealDef

def derivationRingHomAlgHomDef_8 : Prop :=
  ∀ (R K R' K' C : Type) [CommRing R] [CommRing K] [CommRing R'] [CommRing K'] [Algebra R K]
    [Algebra R' K'] (g : ℕ) (D : Fin g → Derivation R K K) (D' : Derivation R' K' K')
    (φ : R →+* R') (ψ : K →+* K') (N : Fin g → R') (y : C → Kˣ),
    (∀ r, ψ (algebraMap R K r) = algebraMap R' K' (φ r)) →
    Algebra.adjoin R (Set.range (fun a => (y a : K)) ∪ Set.range fun a => (((y a)⁻¹ : Kˣ) : K))
      = ⊤ →
    (∀ c, D' (ψ (y c)) = ∑ a, N a • ψ (D a (y c))) → ∀ z, D' (ψ z) = ∑ a, N a • ψ (D a z)

def matrixDetSubmoduleDef_2 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L : Type) [CommRing B] [CommRing S] [CommRing R] [IsReduced R]
    [CommRing K] [Algebra B S] [Algebra R K] (𝒟 : aux_sym_2482 g n n' ι B S R K) (μ : 𝒟.aux_sym_5061 J L),
    (∀ (A : Type) [Field A] (y : R →+* A), Module.rank A (Submodule.span A
      (Set.range fun z => μ.aux_sym_77 y (𝒟.linearMapDef_2 z))) ≤ r) →
    ∀ (z : Fin (r + 1) → 𝒟.aux_decl_58 n) (γ : Fin (r + 1) → L),
      (Matrix.of fun i j => μ.form (γ i) (𝒟.linearMapDef_2 (z j))).det = 0

end aux_sym_5167.aux_sym_6953.AuxNs60
