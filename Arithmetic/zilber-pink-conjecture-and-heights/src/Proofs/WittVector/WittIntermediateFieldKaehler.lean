module
public import Proofs.WittVector.WittIntermediateFieldKaehler2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial KaehlerDifferential

def intermediateFieldPrimeDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ → Function.Bijective (sumProdDef_17 p x)

def algHomPrimeDef_8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E L : Type) [Field E] [Field L] [Algebra E L] [CharP E p]
    [Algebra.IsSeparable E L] (g : ℕ) (x : Fin g → E),
    Function.Bijective (sumProdDef_17 p x) →
    Function.Bijective (sumProdDef_17 p fun j => algebraMap E L (x j))

def primeDef_37 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), intermediateFieldDef_77 k x →
    Function.Bijective (sumProdDef_17 p x)

def auxDef_4135 : Prop := intermediateFieldPrimeDef → algHomPrimeDef_8 → primeDef_37

def intermediateFieldSubmoduleLinIndepDef : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    AlgebraicIndependent k x → IntermediateField.adjoin k (Set.range x) = ⊤ →
    LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def submoduleLinIndepAlgHomDef_2 : Prop :=
  ∀ (k E L : Type) [Field k] [Field E] [Field L] [Algebra k E] [Algebra E L] [Algebra k L]
    [IsScalarTower k E L] [Algebra.IsSeparable E L] (g : ℕ) (y : Fin g → E),
    LinearIndependent E (fun j => D k E (y j)) →
    Submodule.span E (Set.range fun j => D k E (y j)) = ⊤ →
    LinearIndependent L (fun j => D k L (algebraMap E L (y j))) ∧
      Submodule.span L (Set.range fun j => D k L (algebraMap E L (y j))) = ⊤

def submoduleLinIndepDef_4 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    intermediateFieldDef_77 k x → LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def auxDef_4825 : Prop := intermediateFieldSubmoduleLinIndepDef → submoduleLinIndepAlgHomDef_2 → submoduleLinIndepDef_4

def primeFinsetSumDef_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [CommRing k] [CommRing K] [Algebra k K] (f g : K), (f + g) ^ (p - 1) • D k K (f + g) =
      f ^ (p - 1) • D k K f + g ^ (p - 1) • D k K g +
        D k K (∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : K) * f ^ i * g ^ (p - i))

def primeDef_158 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), intermediateFieldDef_77 k x →
    ∀ f : K, D k K f = 0 ↔ ∃ h : K, h ^ p = f

def auxDef_7193 : Prop := primeDef_37 → submoduleLinIndepDef_4 → primeDef_158

def primeProdDef_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), intermediateFieldDef_77 k x →
    ∃ C : Ω[K⁄k] →+ Ω[K⁄k], KaehlerStruct k K p C ∧
      ∀ (j : Fin g) (a : Fin g → ℕ), (∀ i, a i < p) → ∀ c : K,
        C ((c ^ p * ∏ i, x i ^ a i) • D k K (x j)) =
          if a = Pi.single j (p - 1) then c • D k K (x j) else 0

def auxDef_954 : Prop :=
  primeDef_37 → submoduleLinIndepDef_4 → primeFinsetSumDef_6 → primeProdDef_9

def wittMvpolyPrimeDef_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] (F : MvPolynomial σ (WittVector p k)),
    wittMvpolyRingHomDef_6 p k F 0 = aux_decl_236 k (aux_decl_260 p k F)

def wittMvpolyPrimeDef_34 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    pderiv (j, 1) (wittMvpolyRingHomDef_6 p k F 1) = aux_decl_236 k (pderiv j (aux_decl_260 p k F)) ^ p

def wittMvpolyPrimeDef_36 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    mvpolyDef_234 p k j (wittMvpolyRingHomDef_6 p k F 1) =
      -(wittMvpolyRingHomDef_6 p k F 0) ^ (p - 1) * pderiv (j, 0) (wittMvpolyRingHomDef_6 p k F 0)

def wittMvpolyFinrankDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    WittIntermediateFieldKaehlerStruct p k ξ G →
    Function.Injective (wittMvpolyLinearMapDef_4 p k ξ G) ∧
    LinearMap.range (wittMvpolyLinearMapDef_4 p k ξ G) = LinearMap.ker (wittMvpolySubmoduleDef_16 p k ξ G) ∧
    Function.Surjective (wittMvpolySubmoduleDef_16 p k ξ G) ∧
    Module.finrank K (wittMvpolyLinearMapDef_2 p k ξ G) = Module.finrank K Ω[K⁄k] ∧
    ∃ φ : Ω[K⁄k] →+ wittMvpolyLinearMapDef_2 p k ξ G, Function.Injective φ ∧
      (∀ (f : K) (ω : Ω[K⁄k]), φ (f • ω) = f ^ p • φ ω) ∧
      Submodule.span K (Set.range φ) = ⊤ ∧
      ∀ F : MvPolynomial σ (WittVector p k),
        wittMvpolySubmoduleDef_16 p k ξ G (aux_decl_988 p k ξ G F) = φ (D k K (auxDef_7241 p k ξ F))

def auxDef_10528 : Prop := wittMvpolyPrimeDef_34 → wittMvpolyFinrankDef

def wittPrimeSumDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    WittIntermediateFieldKaehlerStruct p k ξ G → ∀ (g : ℕ) (F' : Fin g → MvPolynomial σ (WittVector p k)),
    LinearIndependent K (fun j => D k K (auxDef_7241 p k ξ (F' j))) →
    Submodule.span K (Set.range fun j => D k K (auxDef_7241 p k ξ (F' j))) = ⊤ →
    LinearIndependent K
        (Fin.cons (wittMvpolyLinearMapDef_4 p k ξ G 1) (fun j => aux_decl_988 p k ξ G (F' j)) : Fin (g + 1) → _) ∧
      Submodule.span K (Set.range
        (Fin.cons (wittMvpolyLinearMapDef_4 p k ξ G 1) (fun j => aux_decl_988 p k ξ G (F' j)) : Fin (g + 1) → _)) = ⊤ ∧
      ∀ (F : MvPolynomial σ (WittVector p k)) (c : Fin g → K),
        D k K (auxDef_7241 p k ξ F) = ∑ j, c j • D k K (auxDef_7241 p k ξ (F' j)) →
        aux_decl_988 p k ξ G F - ∑ j, c j ^ p • aux_decl_988 p k ξ G (F' j) ∈ LinearMap.range (wittMvpolyLinearMapDef_4 p k ξ G)

def AuxNs2726 : Prop := wittMvpolyFinrankDef → wittPrimeSumDef

def wittMvpolyPrimeDef_13 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)),
    kaehlerSumDef_2 p k ξ (wittMvpolyDef_2 p k ξ F) =
      (-(auxDef_7241 p k ξ F ^ (p - 1) • D k K (auxDef_7241 p k ξ F)), 0)

def auxDef_5407 : Prop :=
  wittMvpolyPrimeDef_25 → wittMvpolyPrimeDef_34 → wittMvpolyPrimeDef_36 → wittMvpolyPrimeDef_13

def wittMvpolyPrimeDef_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (C : Ω[K⁄k] →+ Ω[K⁄k]), KaehlerStruct k K p C →
    ∀ (ξ : σ → K) (n : ℕ) (u : Fin n → K) (V : Fin n → MvPolynomial σ (WittVector p k)),
      (kaehlerSumDef_2 p k ξ (∑ i, u i ^ p • wittMvpolyDef_2 p k ξ (V i))).2 = 0 ∧
      C (kaehlerSumDef_2 p k ξ (∑ i, u i ^ p • wittMvpolyDef_2 p k ξ (V i))).1 =
        -∑ i, u i • D k K (auxDef_7241 p k ξ (V i))

def auxDef_2148 : Prop := wittMvpolyPrimeDef_13 → wittMvpolyPrimeDef_9

def auxDef_11826 : Prop :=
  primeDef_158 ∧ primeProdDef_9 ∧ wittMvpolyPrimeDef_25 ∧ wittMvpolyPrimeDef_34 ∧
    wittMvpolyPrimeDef_36 ∧ wittMvpolyFinrankDef ∧ wittPrimeSumDef ∧ wittMvpolyPrimeDef_13 ∧ wittMvpolyPrimeDef_9

end aux_sym_5167.aux_sym_6953
