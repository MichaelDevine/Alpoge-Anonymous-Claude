module

public import Proofs.ZMod.ZmodPrimeNnrealDefs4
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

def auxDef_7036 : Prop := (primeDef_58 fun X => Nonempty (WittStruct X)) →
  primeNnrealDef_2 fun S U lam m => Nonempty (NnrealStruct S U lam m)

def zmodPrimeDef_20 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A] [DecidableEq A]
  (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1))), AuxNs2909 (fun ω α => Z α ω) →
    ∀ k, aux_decl_574 (aux_decl_333 m Z) (aux_sym_4243 (Function.Embedding.refl ℕ) (aux_sym_253 (aux_sym_6703 A k) : aux_sym_7019 p m)) = Z k

def auxDef_6969 : Prop := primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : NnrealStruct S U lam m) (h h' : aux_sym_4202) (g : aux_sym_2902 p m) (v : AuxNs5926 p) (j : ℕ), v 0 = 0 → v.auxDef_149 → j ≤ m + 1 →
    g.1 (aux_sym_253 0) = aux_sym_253 0 → aux_sym_192 g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → aux_decl_574 h' (aux_sym_4243 (Function.Embedding.refl ℕ) (aux_sym_253 l : aux_sym_7019 p m)) =
      aux_decl_574 h (aux_sym_4243 (Function.Embedding.refl ℕ) (g.1 (aux_sym_253 l)))) →
    h' • aux_sym_2222 R.hφ (R.Λ.line v j) = h • aux_sym_2222 R.hφ (R.Λ.line (sumDef_236 g v) j)

def AuxNs3770 : Prop := auxDef_7597 → auxDef_6969

def AuxNs889 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] (Z : A' → aux_sym_1797 → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), AuxNs2909 (fun ω α => Z α ω) →
    AuxNs2909 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : aux_sym_2902 p m, g.1 (aux_sym_253 0) = aux_sym_253 0 ∧ aux_sym_192 g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (aux_sym_253 (aux_sym_6703 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (aux_sym_253 (aux_sym_6703 A' β) : aux_sym_7019 p m)

def AuxNs2972 : Prop := primeNnrealDef_2 fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → AuxNs2909 (fun ω α => E α ω) →
    (∀ k, aux_sym_5807 (fun j => a (α, j)) (k + i) ≤ aux_sym_5807 (fun j => a (γ, j)) k) →
    S.aux_sym_113 (aux_sym_9676 U) (m + 1) (Function.update E α fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.aux_sym_113 (aux_sym_9676 U) (m + 1) E a

end aux_sym_10207.AuxNs2450.AuxNs4129
