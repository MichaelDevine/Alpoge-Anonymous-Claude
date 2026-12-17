import Proofs.WittVector.WittDerivationMvpoly11

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial aux_sym_4249.AuxNs4096.aux_sym_9450

def auxDef_3504 : Fin 3 → Fin 5 := ![0, 1, 2]

def auxDef_1419 (l : Fin 5) (j : Fin 2) : aux_sym_384 auxDef_7375 := ⟨(l, (j : ℕ)), j.isLt⟩

def mvpolyAlgHomDef_9 (K : Type) [CommRing K] : mvpolyDef_105 K →ₐ[K] AuxStruct4 K auxDef_7375 :=
  MvPolynomial.rename fun v => auxDef_1419 (auxDef_3504 v.1) v.2

def wittCoeffDef_6 {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K :=
  fun v => (ζ (auxDef_3504 v.1)).coeff v.2

def wittMvpolyPrimeDef_4 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (AuxStruct4 K auxDef_7375) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_3790 p auxDef_7375 K)
    (mvpolyDef_220 G m0 q)

def wittMvpolyPrimeDef_53 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) : mvpolyDef_105 K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyDef_11 p K)
    (mvpolyEvalDef_25 G)).coeff i

end aux_sym_4781.AuxNs6255
