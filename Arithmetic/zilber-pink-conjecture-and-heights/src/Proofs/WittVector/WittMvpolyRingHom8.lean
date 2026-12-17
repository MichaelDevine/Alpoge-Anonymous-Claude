module
public import Proofs.WittVector.WittMvpolyMatrix33
public import Proofs.WittVector.WittMvpolyPolyEq46

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def AuxNs3732 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    aux_sym_3628.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* S) (auxDef_10120 p K m θ e) =
      aux_sym_6310.aux_sym_47 (matrixDef_263 θ)
        ![aux_sym_3628.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* S) (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K) 1 ^ e *
            aux_sym_3628.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* S) (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K) 2,
          aux_sym_3628.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* S) (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K) 0]

def AuxNs2121 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : AuxStruct4 K (auxDef_2553 2 (m + 1))),
    aux_sym_6310.AuxNs27 (fun v => matrixDef_263 (θ v)) m μ₁ μ₂ T (rename (fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : aux_sym_87 (auxDef_2553 2 (m + 1))) (a : aux_sym_87 (auxDef_2553 3 (m + 1))),
      a ∈ (ev K _ (auxDef_10120 p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * AuxNs2445.wt p I ≤ a (aux_decl_227 m)

def primeFinsuppDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : aux_sym_87 (auxDef_2553 2 (m + 1))),
    aux_sym_377 p 1 a = (Finsupp.weight (aux_sym_6310.auxDef_11020 p) (a.mapDomain fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m

def auxDef_2336 : Prop := ∀ q c m l : ℕ, wittMatrixPrimeDef_2 2 q c m l → primeDef_120 q (c + 2) m l

end aux_sym_5167.AuxNs477.AuxNs306
