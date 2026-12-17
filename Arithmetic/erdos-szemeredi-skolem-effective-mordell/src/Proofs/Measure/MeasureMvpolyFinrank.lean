module
public import Proofs.MvPolynomial.MvpolyLinearMapIdeal2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct AuxNs60

def localizationAlgHomDef_4 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K], Function.Injective (algebraMap R K) →
    ∀ h : R, h ≠ 0 → IsLocalization.Away h (aux_decl_45 K h) ∧ ∀ h', h' ∣ h → aux_decl_45 K h' ≤ aux_decl_45 K h

def localizationAlgHomSubmonoidDef_3 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (c : ι),
    ∃ e : B ⊗[A] aux_sym_7565 A y c ≃ₐ[B] aux_sym_7565 B y c, ∀ t : aux_sym_7565 A y c, (e ((1 : B) ⊗ₜ[A] t) : K) = t

def auxDef_5440 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K),
    (∀ c, Algebra.Smooth A (aux_sym_7565 A y c) → Algebra.Smooth B (aux_sym_7565 B y c)) ∧
    (∀ (L : Type) [CommRing L] [Algebra A L] [Algebra B L] [IsScalarTower A B L],
      auxDef_12144 A L y → auxDef_12144 B L y) ∧
    ∀ (L : Type) [CommRing L] (c : ι) (x : B →+* L) (e : aux_sym_7565 A y c →+* L),
      (∀ a, e (algebraMap A _ a) = x (algebraMap A B a)) →
        ∃ e' : aux_sym_7565 B y c →+* L, ∀ b, e' (algebraMap B _ b) = x b

def auxDef_8947 : Prop := localizationAlgHomSubmonoidDef_3 → auxDef_5440

def measureLocalizationAlgHomDef : Prop :=
  ∀ (A B K ι ν : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (g : ℕ) (y : ι → K)
    (P : AuxNs1344 A ν g y), ∃ P' : AuxNs1344 B ν g y,
      (∀ j f, P'.deriv j f = P.deriv j f) ∧ P'.fld_1612 = P.fld_1612 ∧ P'.volume = P.volume ∧
      (∀ E, P'.minor E = algebraMap A B (P.minor E)) ∧ ∀ c, P.kaehlerDerivSumDef c → P'.kaehlerDerivSumDef c

def localizationSubmonoidDef : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K),
    aux_decl_31 B y = mvpolyIdealAlgHomDef_19 A B y ∧ (mvpolyAevalDef_39 A y → mvpolyAevalDef_39 B y)

def linearMapLocalizationAlgHomDef : Prop :=
  ∀ (A B K ι J : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [Fintype J] (M : Submonoid A) [IsLocalization M B]
    (y : ι → K) (m : ℕ) (l : J → aux_sym_2433 A y m →ₗ[A] A),
    (∃ s : J → aux_sym_2433 A y m, ∀ t, t = ∑ j, l j t • s j) →
      ∃ l' : J → aux_sym_2433 B y m →ₗ[B] B,
        (∀ j (t : K) (ht : t ∈ aux_sym_2433 A y m), ∃ ht' : t ∈ aux_sym_2433 B y m,
          l' j ⟨t, ht'⟩ = algebraMap A B (l j ⟨t, ht⟩)) ∧
        ∃ s : J → aux_sym_2433 B y m, ∀ t, t = ∑ j, l' j t • s j

def finrankLocalizationAlgHomDef : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [Finite ι] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (m r : ℕ),
    Function.Injective (algebraMap A K) → Function.Injective (algebraMap B K) →
    Module.finrank A (aux_sym_2433 A y m) = r → Module.rank B (aux_sym_2433 B y m) ≤ r

def localizationAlgHomSubmonoidDef_5 : Prop :=
  ∀ (A B σ : Type) [CommRing A] [CommRing B] [Algebra A B] [Fintype σ] [DecidableEq σ]
    (M : Submonoid A) [IsLocalization M B] (f : σ → A) (W : A), AuxNs1260 ℤ f W →
      Nonempty (AuxNs1260 ℤ (fun i => algebraMap A B (f i)) (algebraMap A B W))

end aux_sym_5167.aux_sym_6953.AuxNs1443
