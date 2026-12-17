import Proofs.MvPolynomial.MvpolyPrimeEqZero2

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

variable (p) in
def wittDef_14 {S : Type} [CommRing S] (i : ℕ) (ξ : WittVector p S) : WittVector p S :=
  (⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ

variable (dep : ι → ℕ) (c : ℕ → ℕ) (K : Type) [CommRing K] in
def auxDef_253 (y : aux_sym_3628 p ι K) : AuxStruct4 K dep :=
  ∏ β : aux_sym_384 dep, wittFinsetCoeffDef_4 c (dep β.1.1)
    (WittVector.map (C : K →+* AuxStruct4 K dep) (wittDef_14 p (dep β.1.1 - 1 - β.1.2) (y β.1.1))) (X β)

variable {dep : ι → ℕ} (c : ℕ → ℕ) {K A : Type} [CommRing K] [CommRing A] [Algebra K A] in
def wittAlgHomFinsetDef (D : ℕ) (n : aux_sym_384 dep → ℕ → A) (β : aux_sym_384 dep) (ξ : WittVector p K) : A :=
  ∏ i ∈ Finset.range D, wittFinsetCoeffDef_4 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (-wittDef_14 p i ξ)) (n β i)

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
