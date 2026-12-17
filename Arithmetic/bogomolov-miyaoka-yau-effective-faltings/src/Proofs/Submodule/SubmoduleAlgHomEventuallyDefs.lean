import Proofs.Galois.GaloisIntermediateFieldDerivation3
import Proofs.Valuation.ValuationAlgHomSubring2

noncomputable section

namespace aux_sym_5167.AuxNs6291

open Module
open scoped NNReal Classical

structure aux_decl_563 : Prop where
  aux_sym_5632 : AuxNs2638
  fld_761 : ValuationNormNnrealStruct
  aux_sym_3533 : valuationDerivationSubmoduleDef

namespace aux_sym_141

def auxDef_11296 : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L),
  (∀ i, S.d i = 2 * aux_sym_2928 L (S.K i) - 2 + S.val i) ∧ (∀ i P, S.aux_sym_5043 i P = if ⟨i, P⟩ ∈ S.aux_decl_114 then 1 else 0) ∧
  (∀ β, S.gen β ≠ 0 ∧ β.2.aux_sym_61 (S.gen β) = (S.X β.1).K β.2 + S.aux_sym_5043 β.1 β.2) ∧
  ∀ n E q, (∀ β ∈ S.aux_decl_114, E β.1 β.2 = 0) → (q ∈ S.aux_sym_4509 n E ↔
    (∀ i, q i ∈ (S.X i).R n (n • S.aux_sym_5043 i + E i)) ∧ ∀ β ∈ S.aux_decl_114,
      β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.aux_sym_2786 β).2.val (q (S.aux_sym_2786 β).1 * S.gen (S.aux_sym_2786 β) ^ n))

def algHomDef_133 : Prop := valuationNnrealDef_13 fun L _ F _ _ _ _ _ _ X b =>
  (∀ w z, AuxNs4021 b w z → X.D z ≠ 0 ∧ ∀ f, w (X.D f / X.D z) ≤ w f) ∧
  ∀ (S : AuxNs5357 L) (V : AuxStruct285 F S), AuxStruct159 b V → ∀ i, AuxNs4021 b (V.v i) (V.z i) ∧ (∀ f, ∃ c, V.v i f = b c) ∧
    ∀ f, V.v i f ≤ 1 → (∀ c, V.red i f ≠ algebraMap L (S.K i) c) → AuxNs4021 b (V.v i) f

def auxDef_13262 : Prop := valuationNnrealDef_15 fun _ _ _ _ _ _ _ _ _ X _ S M =>
  ∀ i f, M.v i f ≤ 1 → M.aux_sym_8801 X 1 (X.D f) i = (S.X i).D (M.red i f)

def AuxNs6677 : Prop := valuationNnrealDef_15 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 →
  Module.Finite Ω W → AuxNs420 b (fun q => Finset.univ.sup fun i => M.v i (q * s i)) W

def auxDef_132 : Prop := valuationNnrealDef_15 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β,
  (∀ ξ, M.aux_sym_7899 b β ξ → M.v β.1 (M.par β - algebraMap Ω F ξ) = 1 ∧
    M.red β.1 (M.par β - algebraMap Ω F ξ) = M.red β.1 (M.par β) ∧
    (β ∈ S.aux_decl_114 → M.v (S.aux_sym_2786 β).1 (M.par β - algebraMap Ω F ξ) = b ξ)) ∧
  (β ∈ S.aux_decl_114 → ∀ x, M.Over x β → x.aux_sym_61 (M.par β) = 0) ∧
  ∀ a, a ≠ 0 → ∃ m : Ω →₀ ℤ, (∀ ξ ∈ m.support, M.aux_sym_7899 b β ξ) ∧ ∀ x, M.Over x β → x.aux_sym_61 a = m (x.val (M.par β)) ∧
    x.aux_sym_61 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = x.aux_sym_61 a

def AuxNs127 : Prop := valuationNnrealDef_15 fun _ _ _ _ _ _ _ _ _ _ b _ M => ∀ β u, (∀ x, M.Over x β → x.aux_sym_61 u = 0) →
  M.v β.1 u = 1 → β.2.aux_decl_218 1 (M.red β.1 u - 1) → M.One b β u

def aux_decl_304 : Prop := valuationNnrealDef_15 fun _ Ω _ _ _ _ _ _ _ _ b S M => ∀ β, ∀ a ∈ M.AuxStruct4 β,
  ∃ (n : ℕ) (e : Ω) (c c' : ℕ → Ω) (u : _), b e ≤ 1 ∧ (∀ k, b (c k) ≤ 1 ∧ b (c' k) ≤ 1) ∧ M.One b β u ∧
    a = (e • 1 + ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.aux_sym_2786 β) ^ (k + 1))) * u

def algHomDef_4 : Prop := valuationNnrealDef_15 fun L Ω _ _ _ _ _ _ _ _ b _ M => ∀ β, (∃ x, M.Over x β) ∧ ∀ a ∈ M.AuxStruct4 β,
  β.2.aux_decl_218 0 (M.red β.1 a) ∧ ∀ x, M.Over x β → b (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) < 1

def Lift : Prop := valuationNnrealDef_15 fun L _ _ _ _ _ _ _ _ _ _ S M => ∀ (β : S.aux_sym_10325) y, β.2.aux_decl_218 0 y →
  ∃ a ∈ M.AuxStruct4 β, M.red β.1 a = y ∧ (β ∈ S.aux_decl_114 → M.red (S.aux_sym_2786 β).1 a = algebraMap L _ (β.2.val y))

def AuxNs183 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ β c, c ≠ 0 → M.aux_sym_7899 b β c →
  ∃ P : L → aux_sym_9762 Ω F, (∀ l, l ≠ 0 → M.Over (P l) β ∧ (P l).val (M.par β) = algebraMap L Ω l * c) ∧
    ∀ a, a ≠ 0 → ∃ s ≠ 0, ∀ᶠ l in Filter.cofinite, (P l).aux_sym_61 a = 0 ∧ b ((P l).val a) = s

def AuxNs6542 : Prop := valuationNnrealDef_15 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β, (∀ x, M.Over x β → x.aux_sym_61 (M.gen X β) = X.K x) ∧
  M.aux_sym_4658 X (-1) β.1 (M.gen X β) = 1 ∧ M.aux_sym_4658 X (-1) (S.aux_sym_2786 β).1 (M.gen X β) = 1 ∧
    β.2.aux_sym_61 (M.aux_sym_8801 X (-1) (M.gen X β) β.1 / S.gen β) = 0

def auxDef_1400 : Prop := AuxNs2638 → auxDef_11296
def auxDef_4736 : Prop := AuxNs2638 → auxDef_11296 → auxDef_11286
def auxDef_4852 : Prop := valuationNnrealFinsetDef
def auxDef_10534 : Prop := aux_decl_563 → algHomDef_133
def auxDef_11362 : Prop := aux_decl_563 → algHomDef_133 → auxDef_13262 ∧ auxDef_58
def auxDef_11395 : Prop := aux_decl_563 → algHomDef_133 → AuxNs6677
def auxDef_8969 : Prop := aux_decl_563 → AuxStruct9
def AuxNs2592 : Prop := aux_decl_563 → AuxStruct9 → auxDef_132
def AuxNs3209 : Prop := aux_decl_563 → algHomDef_133 → AuxStruct9 → auxDef_132 → AuxNs127
def auxDef_7710 : Prop := aux_decl_563 → algHomDef_133 → AuxStruct9 → auxDef_132 → AuxNs127 → auxDef_4178
def auxDef_10416 : Prop := aux_decl_563 → valuationNnrealFinsetDef → algHomDef_133 → AuxStruct9 → auxDef_4178 → aux_decl_304
def auxDef_5997 : Prop := aux_decl_563 → AuxStruct9 → aux_decl_304 → algHomDef_4
def AuxNs3760 : Prop := aux_decl_563 → AuxStruct9 → auxDef_132 → auxDef_4178 → Lift
def auxDef_12652 : Prop := aux_decl_563 → AuxStruct9 → aux_decl_304 → algHomDef_4 → AuxStruct11
def auxDef_12469 : Prop := aux_decl_563 → AuxStruct9 → auxDef_132 → auxDef_4178 → AuxNs2684
def auxDef_4752 : Prop := aux_decl_563 → AuxStruct9 → auxDef_4178 → AuxNs183
def auxDef_7387 : Prop := aux_decl_563 → AuxStruct9 → auxDef_4178 → algHomDef_4 → AuxNs183 → auxDef_7751
def auxDef_1685 : Prop := aux_decl_563 → AuxStruct9 → auxDef_132 → auxDef_4178 → auxDef_2571
def auxDef_13572 : Prop := aux_decl_563 → auxDef_11286 → AuxStruct9 → auxDef_132 → auxDef_13262 → auxDef_58 → AuxNs6542 ∧ auxDef_5834
def auxDef_5283 : Prop := aux_decl_563 → auxDef_11286 → algHomDef_133 → AuxNs6542 → auxDef_5834 → AuxNs273
def auxDef_4740 : Prop := aux_decl_563 → auxDef_11286 → algHomDef_133 → AuxNs6677 → algHomDef_4 → Lift → AuxNs273 → auxDef_198
def auxDef_3031 : Prop := AuxNs2638 → AuxNs4456

end aux_sym_141

structure AuxNs3464 : Prop where
  skel : auxDef_11286
  gaussSum : valuationNnrealFinsetDef
  vertex : auxDef_58
  coord : AuxStruct9
  factor : auxDef_4178
  split : AuxStruct11
  inside : AuxNs2684
  middle : auxDef_7751
  aux_sym_766 : auxDef_2571
  degree : AuxNs273
  fill : auxDef_198
  move : AuxNs4456
  fld_450 : auxDef_5834
  fld_2024 : aux_sym_141.algHomDef_133
  fld_2277 : aux_sym_141.auxDef_13262
  clear : aux_sym_141.auxDef_132
  unit : aux_sym_141.AuxNs127
  aux_sym_1281 : aux_sym_141.AuxNs6542

end aux_sym_5167.AuxNs6291
