module

public import Proofs.Matrix.MatrixZmodPrime37
public import Proofs.Matrix.MatrixZmodPrime39
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasurableMeasureAlgHomDefs2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

def auxDef_1091 {S : aux_sym_10109 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : NnrealStruct S U lam m) (h : aux_sym_4202) (g : aux_sym_2902 p m) (a : ℕ) :
    AuxNs5727 W.M :=
  AuxNs5727.map (R.hφ.comp (W.fld_1840 h)) (AuxNs5727.map (R.X.act.aux_lem_29522 g) (R.X.aux_sym_1545 a))

def AuxNs3798 : Prop := primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m => ∀ R : NnrealStruct S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1))) (h : aux_sym_4202) (g : aux_sym_2902 p m) (l : A),
    AuxNs2909 (fun ω α => Z α ω) → g.1 (aux_sym_253 0) = aux_sym_253 0 → aux_sym_192 g (hyp 1 0) = hyp 1 0 →
    (∀ k, aux_decl_574 h (aux_sym_4243 (Function.Embedding.refl ℕ) (g.1 (aux_sym_253 (aux_sym_6703 A k)))) = Z k) →
    ∀ a, (auxDef_1091 R h g (aux_sym_6703 A l)).AuxNs5301 (S.aux_sym_113 (aux_sym_9676 U) (m + 1) Z a)

def AuxNs1186 : Prop := zmodPrimeDef_20 → auxDef_6969 → primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m => ∀ R : NnrealStruct S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1))) (h : aux_sym_4202) (g : aux_sym_2902 p m) (l : A),
    AuxNs2909 (fun ω α => Z α ω) → g.1 (aux_sym_253 0) = aux_sym_253 0 → aux_sym_192 g (hyp 1 0) = hyp 1 0 →
    (∀ k, aux_decl_574 h (aux_sym_4243 (Function.Embedding.refl ℕ) (g.1 (aux_sym_253 (aux_sym_6703 A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (AuxNs265 p)) a (t : (aux_sym_7932 p)ˣ), AuxNs564 w →
      eventuallyFilterDef_6 p (fun D => auxDef_4375 ((auxDef_1091 R h g (aux_sym_6703 A l)).tor p D (auxDef_10369 D t)) • nnrealFinsetDef_5 R Z w a)
        (nnrealFinsetDef_5 R Z (aux_sym_4969 l t w) a)

def AuxNs2264 : Prop := zmodPrimeDef_20 → auxDef_6969 → AuxNs3798 → AuxNs1186 → AuxNs2258 → matrixZmodPrimeDef_2 →
  primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m => ∀ R : NnrealStruct S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → aux_sym_1797 → ZMod (p ^ (m + 1))),
    AuxNs2909 (fun ω α => Z α ω) → AuxNs2909 (fun ω α => Z' α ω) → ∃ V : B → aux_sym_1797 → ZMod (p ^ (m + 1)),
      AuxNs2909 (fun ω α => Sum.elim Z V α ω) ∧ AuxNs2909 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) (nnrealFinsetDef_5 R) (Sum.elim Z V) (.inr b) N ∧
        matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) (nnrealFinsetDef_5 R) (Sum.elim Z' V) (.inr b) N

def AuxNs898 : Prop := zmodPrimeDef_20 → auxDef_6969 → AuxNs3798 → AuxNs1186 → AuxNs2258 → matrixZmodPrimeDef_2 →
  primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m => ∀ R : NnrealStruct S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A) (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) (nnrealFinsetDef_5 R)
        (Function.update (fun k => aux_sym_4243 ι (aux_sym_253 (i k) : aux_sym_7019 p m)) l (aux_sym_4243 ι (∑ k, c k • aux_sym_253 (i k) : aux_sym_7019 p m))) l N ∧
      N.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (∑ k, c k • aux_sym_253 (i k) : aux_sym_7019 p m)) ∧
      N.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) (i l))

end aux_sym_10207.AuxNs2450.AuxNs4129
