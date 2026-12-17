import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs

noncomputable section

namespace aux_sym_5167.AuxNs6291

open Module
open scoped NNReal Classical

def AuxNs5357.AuxNs6868 {L : Type} [Field L] (S : AuxNs5357 L) (ε : L) (E : ∀ i, AuxNs84 L (S.K i)) (γ : ∀ β : S.aux_sym_10325, S.K β.1) :
    Set (∀ i, S.K i) := {q | (∀ i, q i ∈ aux_sym_2217 L (E i)) ∧ ∀ β ∈ S.aux_decl_114,
      β.2.val (q β.1 * γ β) = ε * (S.aux_sym_2786 β).2.val (q (S.aux_sym_2786 β).1 * γ (S.aux_sym_2786 β))}

def AuxNs5357.AuxNs2807 {L : Type} [Field L] (S : AuxNs5357 L) (T : Set S.ι) : Prop := ∀ β ∈ S.aux_decl_114, β.1 ∈ T → (S.aux_sym_2786 β).1 ∉ T

def AuxStruct121.aux_sym_2528 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : AuxNs5357 L} (M : AuxStruct121 Ω F S)
    (s : S.ι → Ω) (G : S.aux_sym_10325 → F) (β : S.aux_sym_10325) : S.K β.1 := M.red β.1 ((s β.1)⁻¹ • G β)

namespace AuxNs6143

def AuxNs240 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (E : AuxNs84 k F)
  (Z : Finset (aux_sym_9762 k F)) (γ : aux_sym_9762 k F → F) (c : aux_sym_9762 k F → k), (∀ P ∈ Z, γ P ≠ 0 ∧ P.aux_sym_61 (γ P) = E P) →
    2 * (aux_sym_2928 k F : ℤ) - 2 + Z.card < E.aux_sym_377 → ∃ q ∈ aux_sym_2217 k E, ∀ P ∈ Z, P.val (q * γ P) = c P

def finrankSubmoduleSumDef : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L) (ε : L) (E : ∀ i, AuxNs84 L (S.K i))
  (γ : ∀ β : S.aux_sym_10325, S.K β.1) (T : Set S.ι), ε * ε = 1 → (∀ β ∈ S.aux_decl_114, γ β ≠ 0 ∧ β.2.aux_sym_61 (γ β) = E β.1 β.2) →
    S.AuxNs2807 T → (∀ i ∈ T, 2 * (aux_sym_2928 L (S.K i) : ℤ) - 2 < (E i).aux_sym_377) → (∀ i ∉ T, S.d i < (E i).aux_sym_377) →
      2 * (finrank L (Submodule.span L (S.AuxNs6868 ε E γ)) : ℤ) = ∑ i, (2 * (E i).aux_sym_377 - S.d i)

def AuxNs428 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ _ S M => ∀ (s : S.ι → F) (W : Submodule Ω F)
  (U : Submodule L (∀ i, S.K i)), s ≠ 0 → Module.Finite Ω W → Module.Finite L U →
  (∀ q ∈ W, (∀ i, M.v i (q * s i) ≤ 1) → (fun i => M.red i (q * s i)) ∈ U) → finrank Ω W ≤ finrank L U ∧
    (finrank L U ≤ finrank Ω W → ∀ y ∈ U, ∃ q ∈ W, ∀ i, M.v i (q * s i) ≤ 1 ∧ M.red i (q * s i) = y i)

def AuxNs4592 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → Ω) (G : S.aux_sym_10325 → F)
  (E : ∀ i, AuxNs84 L (S.K i)), (∀ i, s i ≠ 0) →
  (∀ β ∈ S.aux_decl_114, G (S.aux_sym_2786 β) = G β ∧ M.v β.1 (G β) = b (s β.1) ∧ β.2.aux_sym_61 (M.aux_sym_2528 s G β) = E β.1 β.2) →
    ∃ D : AuxNs84 Ω F, D.aux_sym_377 = ∑ i, (E i).aux_sym_377 ∧ (∀ β ∈ S.aux_decl_114, ∀ x, M.Over x β → D x = x.aux_sym_61 (G β)) ∧
      (∀ x, M.sp x ∉ S.aux_decl_114 → E (M.sp x).1 (M.sp x).2 = 0 → D x = 0) ∧
      ∀ a ∈ aux_sym_2217 Ω D, (∀ i, M.v i (s i • a) ≤ 1) → (fun i => M.red i (s i • a)) ∈ S.AuxNs6868 1 E (M.aux_sym_2528 s G)

def AuxNs3 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → Ω) (G : S.aux_sym_10325 → F) (T : Set S.ι)
  (Z : Finset S.aux_sym_10325) (y : ∀ i, S.K i), (∀ i, s i ≠ 0) → (∀ β ∈ S.aux_decl_114, G (S.aux_sym_2786 β) = G β ∧ M.v β.1 (G β) = b (s β.1)) →
  S.AuxNs2807 T → (∀ i ∈ T, 2 * (aux_sym_2928 L (S.K i) : ℤ) - 2 < ∑ β ∈ S.aux_decl_114 with β.1 = i, β.2.aux_sym_61 (M.aux_sym_2528 s G β)) →
  (∀ β ∈ S.aux_decl_114, β.2.aux_decl_218 0 (y β.1 * M.aux_sym_2528 s G β) ∧
    β.2.val (y β.1 * M.aux_sym_2528 s G β) = (S.aux_sym_2786 β).2.val (y (S.aux_sym_2786 β).1 * M.aux_sym_2528 s G (S.aux_sym_2786 β))) →
  (∀ β ∉ S.aux_decl_114, β.1 ∈ T ∨ β ∈ Z → β.2.aux_decl_218 0 (y β.1)) →
    ∃ a : F, (∀ i, M.v i (s i • a) ≤ 1 ∧ M.red i (s i • a) = y i) ∧
      (∀ β ∈ S.aux_decl_114, ∀ x, M.Over x β → x.aux_decl_218 0 (a * G β)) ∧
      ∀ β ∉ S.aux_decl_114, β.1 ∈ T ∨ β ∈ Z → ∀ x, M.Over x β → x.aux_decl_218 0 a

def finsetDef_262 : Prop := valuationNnrealDef_15 fun _ _ _ _ _ _ _ _ _ X b _ M => ∀ n ≥ (0 : ℤ), ∀ q ∈ X.R n 0,
  (∀ w z, AuxNs4021 b w z → w (q / X.D z ^ n) ≤ aux_sym_5384 X n b q) ∧ aux_sym_5384 X n b q = Finset.univ.sup fun i => M.aux_sym_4658 X n i q

def auxDef_12154 : Prop := valuationNnrealDef_15 fun _ Ω F _ _ _ _ _ _ X _ S M => ∀ (n : ℤ) (E : AuxNs84 Ω F),
  (∀ x, E x ≠ 0 → M.sp x ∉ S.aux_decl_114) → ∀ q ∈ X.R n E, (∀ i, M.aux_sym_4658 X n i q ≤ 1) → M.aux_sym_8801 X n q ∈ S.aux_sym_4509 n (M.push E)

def auxDef_12778 : Prop := valuationNnrealDef_15 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β (n : ℤ) q,
  M.v β.1 (q * M.gen X β ^ n) = M.aux_sym_4658 X n β.1 q ∧ M.v (S.aux_sym_2786 β).1 (q * M.gen X β ^ n) = M.aux_sym_4658 X n (S.aux_sym_2786 β).1 q ∧
  (q ≠ 0 → ∀ x, M.Over x β → x.aux_sym_61 (q * M.gen X β ^ n) = x.aux_sym_61 q + n * X.K x) ∧
  ∃ u, u ≠ 0 ∧ β.2.aux_sym_61 u = 0 ∧ (β ∈ S.aux_decl_114 → β.2.val u = 1) ∧
    (M.aux_sym_4658 X n β.1 q ≤ 1 → M.red β.1 (q * M.gen X β ^ n) = M.aux_sym_8801 X n q β.1 * S.gen β ^ n * u)

def valuationNnrealDef_14 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] (X : Frame Ω F)
  (j : AuxNs1877 Ω F F), j.σ X.x = X.x → (∀ f, X.D (j.σ f) = j.σ (X.D f)) ∧ (∀ n, ∀ q ∈ X.R n 0, j.σ q ∈ X.R n 0) ∧
    ∀ n (b b' : Valuation Ω ℝ≥0), (∀ c, b' c = b (j.τ c)) → ∀ q, aux_sym_5384 X n b' q = aux_sym_5384 X n b (j.σ q)

def AuxNs279 : Prop := auxDef_6787 fun _ Ω F _ _ _ _ _ _ _ C => ∀ W : Submodule Ω F, Module.Finite Ω W →
  (∀ γ, ∀ q ∈ W, C.ρ γ q ∈ W) → ∃ (r : ℕ) (e : Fin r → F), Submodule.span Ω (Set.range e) = W ∧
    LinearIndependent Ω e ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧
    ∀ a : Fin r → Ω, (∀ γ, C.ρ γ (∑ i, a i • e i) = ∑ i, a i • e i) ↔ ∀ i, a i ∈ C.N.1

def AuxNs1902 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] (X : Frame Ω F) (r : ℕ)
  (e : Fin r → F), LinearIndependent Ω e → (Matrix.of fun i j : Fin r => X.D^[i] (e j)).det ≠ 0

def auxDef_3211 : Prop := auxDef_6787 fun L _ F _ _ _ _ _ _ t C => ∀ f : F, f ≠ 0 →
  AuxNs1717 fun b : aux_sym_3292 L t => ∀ w, AuxNs4021 b.1 w C.X.x → w f = 1

def linIndepDef_2 : Prop := auxDef_6787 fun _ Ω F _ _ _ _ _ _ _ C => ∀ n ≥ (0 : ℤ), ∀ (r : ℕ) (e : Fin r → F),
  LinearIndependent Ω e → (∀ i, e i ∈ C.X.R n 0) → AuxNs1717 fun b => AuxNs3290 b.1 (C.ν n b) e

def auxDef_9191 : Prop := auxDef_6787 fun _ _ _ _ _ _ _ _ _ _ C => ∀ b, ∀ n ≥ (0 : ℤ), AuxNs420 b.1 (C.ν n b) (C.X.R n 0) ∧
  ∀ n' ≥ (0 : ℤ), ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R n' 0, q * q' ∈ C.X.R (n + n') 0 ∧
    C.ν (n + n') b (q * q') ≤ C.ν n b q * C.ν n' b q'

def AuxStruct2 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (A : Set V) (r : ℕ)
  (e : Fin r → V), LinearIndependent Ω e → (∀ i, e i ∈ A) →
    (∀ q ∈ A, ∃ a : Fin r → Ω, (∀ i, b (a i) ≤ 1) ∧ q = ∑ i, a i • e i) → AuxNs3290 b (aux_sym_156 b A) e

def submoduleSumDef_2 : Prop := auxDef_6787 fun _ Ω F _ _ _ _ _ _ _ C => ∀ b, ∀ n ≥ (0 : ℤ), ∃ (r : ℕ) (e : Fin r → F),
  Submodule.span Ω (Set.range e) = C.X.R n 0 ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧ (∀ i, C.ν n b (e i) ≤ 1) ∧
    AuxNs3290 b.1 (C.hat n b) e ∧ ∀ a : Fin r → Ω, (∀ γ, C.ρ γ (∑ i, a i • e i) = ∑ i, a i • e i) → ∀ i, a i ∈ C.N.1

def algHomDef_100 : Prop := auxDef_6787 fun _ Ω _ _ _ _ _ _ _ _ C => ∀ n ≥ (0 : ℤ), ∀ b, ∀ q ∈ C.X.R n 0,
  C.ν n b q ≤ C.hat n b q ∧ ((∀ γ, C.ρ γ q = q) → ∃ c ∈ C.N.1, C.hat n b q = b.1 c) ∧
  (∀ (γ : Ω ≃ₐ[C.N.1] Ω) b', b.AuxNs3684 γ b' → C.ν n b' q = C.ν n b (C.ρ γ q) ∧ C.hat n b' q = C.hat n b (C.ρ γ q)) ∧
  ∀ n' ≥ (0 : ℤ), ∀ q' ∈ C.X.R n' 0, C.hat (n + n') b (q * q') ≤ C.hat n b q * C.hat n' b q'

def auxDef_3126 : Prop := AuxNs2638 → AuxNs240
def auxDef_4614 : Prop := AuxNs2638 → auxDef_11286 → AuxNs240 → finrankSubmoduleSumDef
def auxDef_5622 : Prop := AuxNs2638 → auxDef_11286 → finrankSubmoduleSumDef → finrankSumDef_3
def auxDef_3645 : Prop := aux_decl_563 → AuxNs3464 → AuxNs428
def auxDef_10226 : Prop := aux_decl_563 → AuxNs3464 → AuxNs4592
def auxDef_2981 : Prop := aux_decl_563 → AuxNs3464 → finrankSubmoduleSumDef → AuxNs428 → AuxNs4592 → AuxNs3
def auxDef_6800 : Prop := aux_decl_563 → AuxNs3464 → auxDef_12778
def auxDef_12671 : Prop := aux_decl_563 → AuxNs3464 → auxDef_12778 → finsetDef_262
def auxDef_7848 : Prop := aux_decl_563 → AuxNs3464 → auxDef_12778 → auxDef_12154
def auxDef_11298 : Prop := aux_decl_563 → AuxNs3464 → AuxNs428 → finsetDef_262 → auxDef_12154 → finrankSumDef_3 → AuxNs5246 ∧ AuxNs3403
def auxDef_1850 : Prop := aux_decl_563 → AuxNs3464 → auxDef_12778 → finsetDef_262 → AuxNs4147
def auxDef_869 : Prop := AuxNs2638 → valuationNnrealDef_14
def AuxNs4548 : Prop := ValuationNormNnrealStruct → AuxNs279
def auxDef_12754 : Prop := AuxNs2638 → AuxNs1902
def auxDef_2865 : Prop := aux_decl_563 → valuationNnrealFinsetDef → auxDef_3211
def auxDef_1279 : Prop := aux_decl_563 → AuxNs3464 → auxDef_4424 → finsetDef_262 → AuxNs1902 → auxDef_3211 → linIndepDef_2
def auxDef_732 : Prop := aux_decl_563 → AuxNs3464 → auxDef_4424 → finsetDef_262 → auxDef_9191
def auxDef_3941 : Prop := AuxStruct2
def auxDef_13435 : Prop := aux_decl_563 → valuationNnrealDef_14 → AuxNs279 → auxDef_9191 → AuxStruct2 → submoduleSumDef_2
def auxDef_603 : Prop := aux_decl_563 → valuationNnrealDef_14 → auxDef_9191 → submoduleSumDef_2 → algHomDef_100
def auxDef_4470 : Prop := aux_decl_563 → valuationNnrealDef_14 → AuxNs279 → linIndepDef_2 → auxDef_9191 → AuxStruct2 → submoduleSumDef_2 → algHomDef_100 → submoduleLinIndepDef_2

end AuxNs6143

structure aux_decl_748 : Prop where
  aux_sym_4531 : AuxNs5246
  fld_842 : finrankSumDef_3
  aux_sym_1139 : AuxNs3403
  chains : AuxNs4147
  eval : AuxNs6143.AuxNs240
  fld_2011 : AuxNs6143.finrankSubmoduleSumDef
  reduce : AuxNs6143.AuxNs428
  twist : AuxNs6143.AuxNs3
  fld_2117 : AuxNs6143.auxDef_12778
  aux_sym_5384 : AuxNs6143.finsetDef_262
  fld_695 : AuxNs6143.valuationNnrealDef_14

end aux_sym_5167.AuxNs6291
