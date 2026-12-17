module

public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasurableMeasureAlgHomDefs2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

structure NnrealStruct (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : aux_sym_3844.{0} (aux_sym_7932 p)
  X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))
  φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26
  hφ : aux_sym_3844.AuxNs2400 φ
  val : ∀ N, AuxNs3625 N → aux_sym_2222 hφ (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam (Function.Embedding.refl ℕ) N
  Λ : WittStruct X

def aux_sym_6703 (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def finsuppSumDef_2 {A : Type} [Fintype A] (r : A → AuxNs265 p) : AuxNs5926 p := ∑ k, Finsupp.single (aux_sym_6703 A k) (r k)

open Classical in
def aux_decl_333 {A : Type} [Fintype A] (m : ℕ) (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1))) : aux_sym_4202 :=
  if h : ∃ g : aux_sym_4202, ∀ k, aux_decl_574 g (aux_sym_4243 (Function.Embedding.refl ℕ) (aux_sym_253 (aux_sym_6703 A k) : aux_sym_7019 p m)) = Z k then h.choose else 1

def nnrealFinsetDef_5 {S : aux_sym_10109 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : NnrealStruct S U lam m) : matrixZmodNnrealDef_2 W (m + 1) :=
  fun {_ _} _ _ Z w a => aux_decl_333 m Z • aux_sym_1256.aux_sym_4518 Finset.univ fun α => aux_sym_1256.aux_sym_4518 Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • aux_sym_2222 R.hφ (R.Λ.line (finsuppSumDef_2 (w α)) ((j : ℕ) + 1))

def nnrealDef_106 {S : aux_sym_10109 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : NnrealStruct S U lam m) (h : aux_sym_4202) (a : ℕ) : AuxNs5727 W.M :=
  AuxNs5727.map (R.hφ.comp (W.fld_1840 h)) (R.X.aux_sym_1545 a)

end aux_sym_10207.AuxNs2450.AuxNs4129
