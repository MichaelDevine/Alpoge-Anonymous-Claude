import Proofs.Valuation.ValuationAlgHomNnrealDefs

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

def auxDef_2983 : Prop := valuationNnrealDef_15 fun _ _ F _ _ _ _ _ _ _ _ S M => ∀ (β γ : S.aux_sym_10325) (Z : Finset S.aux_sym_10325), γ ≠ β →
  γ ≠ S.aux_sym_2786 β → ∃ a : F, (∀ i, M.v i a ≤ 1) ∧ (∀ δ, δ ∈ S.aux_decl_114 ∨ δ ∈ Z ∨ δ = β ∨ δ = γ → a ∈ M.AuxStruct4 δ) ∧
    β.2.val (M.red β.1 a) = 0 ∧ γ.2.val (M.red γ.1 a) = 1

def auxDef_7883 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S'), AuxNs4937 b M' →
  ∀ π : S.ι ≃ S'.ι, (∀ i, M'.v (π i) = M.v i) → ∃ I : S.AuxNs199 S', I.π = π ∧
    (∀ i f, M.v i f ≤ 1 → M'.red (I.π i) f = I.φ i (M.red i f)) ∧ ∃ e : S.aux_sym_10325 ≃ S'.aux_sym_10325, ⇑e = I.aux_sym_1028 ∧ M.AuxNs394 M' e

def AuxNs3089 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S'), AuxNs4937 b M' →
  ∀ e, M.AuxNs394 M' e → ∀ x, ∃ γ, M.Over x γ ∧ M'.Over x (e γ)

def AuxNs324 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S'), AuxNs4937 b M' →
  ∀ e, M.AuxNs394 M' e → ∀ β, (∀ x, M'.Over x (e β) ↔ M.Over x β) ∧ e (S.aux_sym_2786 β) = S'.aux_sym_2786 (e β) ∧ M'.aux_sym_272 (e β) = M.aux_sym_272 β

def AuxNs36 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [AuxNs699 L K] (T : K),
  IntermediateField.adjoin L {T} = ⊤ → ∃ pt : Option L → aux_sym_9762 L K, aux_decl_869 T pt

def algHomDef_117 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β c m, c ≠ 0 → M.aux_sym_7899 b β c → M.valuationAlgHomNnrealDef_18 b β c m →
  (∀ a ∈ M.AuxStruct4 β, m (a - algebraMap Ω F (algebraMap L Ω (β.2.val (M.red β.1 a)))) < 1) ∧ (∀ i, m ≠ M.v i) ∧
  (∀ γ c', c' ≠ 0 → M.aux_sym_7899 b γ c' → M.valuationAlgHomNnrealDef_18 b γ c' m → γ = β ∨ γ = S.aux_sym_2786 β) ∧
  (β ∈ S.aux_decl_114 → aux_sym_6360 (m (M.par (S.aux_sym_2786 β))) = M.aux_sym_272 β - aux_sym_6360 (b c))

def auxDef_13465 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.aux_decl_114, ∀ c, M.aux_sym_7899 b β c →
  ∃ C : AuxNs200 L Ω F, AuxNs435 b M β c C

def sumDef_85 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.aux_decl_114, ∀ c (C : AuxNs200 L Ω F),
  AuxNs435 b M β c C → ∀ l a (e e₁ e₂ : Ω), C.m (e • a) = 1 → M.v β.1 (e₁ • a) = 1 → M.v (S.aux_sym_2786 β).1 (e₂ • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β ∧ C.τ x = l), x.aux_sym_61 a = (C.pt l).aux_sym_61 (C.red (e • a)) +
      (if l = none then β.2.aux_sym_61 (M.red β.1 (e₁ • a)) else 0) +
      if l = some 0 then (S.aux_sym_2786 β).2.aux_sym_61 (M.red (S.aux_sym_2786 β).1 (e₂ • a)) else 0

def valuationAlgHomNnrealDef_5 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.aux_decl_114, ∀ c (C : AuxNs200 L Ω F),
  AuxNs435 b M β c C → ∀ w : Valuation F ℝ≥0, (∀ e, w (algebraMap Ω F e) = b e) → (∀ a ∈ M.AuxStruct4 β, w a ≤ 1) →
    ∃ l, ∀ a, (∀ x, M.Over x β → C.τ x = l → x.aux_decl_218 0 a) → C.m a ≤ 1 → (l = none → M.v β.1 a ≤ 1) →
      (l = some 0 → M.v (S.aux_sym_2786 β).1 a ≤ 1) → w a ≤ 1

def valuationAlgHomNnrealDef_9 : Prop := valuationNnrealDef_15 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.aux_decl_114, ∀ c m, M.aux_sym_7899 b β c → M.valuationAlgHomNnrealDef_18 b β c m →
  ∀ w : Valuation F ℝ≥0, (∀ e, w (algebraMap Ω F e) = b e) → (∀ a ∈ M.AuxStruct4 β, w a ≤ 1) → b c < w (M.par β) →
    ∀ a, (∀ x, M.Over x β → b c < b (x.val (M.par β)) → x.aux_decl_218 0 a) → m a ≤ 1 → M.v β.1 a ≤ 1 → w a ≤ 1

def finsetDef_174 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S : AuxNs5357 L)
  (E : Finset S.aux_sym_10325) (C : E → AuxNs200 L Ω F), S.finsetDef_220 E → Nonempty (S.AuxNs2423 C)

def finsetDef_368 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (S : AuxNs5357 L)
  (E : Finset S.aux_sym_10325) (C : E → AuxNs200 L Ω F), S.finsetDef_220 E → ∀ (I : S.AuxNs2423 C) (M : AuxStruct121 Ω F S), ∃ sp p, AlgHomFinsetStruct2 M I sp p

def valuationNnrealFinsetDef_5 (r : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    (_ : Valuation Ω ℝ≥0) (S : AuxNs5357 L), AuxStruct121 Ω F S → Prop) : Prop :=
  valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (E : Finset S.aux_sym_10325) (c : S.aux_sym_10325 → Ω) (C : E → AuxNs200 L Ω F) (I : S.AuxNs2423 C) sp p,
    S.finsetDef_220 E → (∀ e : E, AuxNs435 b M e.1 (c e.1) (C e)) → AlgHomFinsetStruct2 M I sp p → r L Ω F b I.auxDef_223 (M.aux_sym_374 I sp p)

def auxDef_10011 : Prop := valuationNnrealFinsetDef_5 fun _ _ _ _ _ _ _ _ b _ M => AuxStruct159 b M.toAuxStruct285 ∧ M.AuxNs4442 b
def auxDef_2427 : Prop := valuationNnrealFinsetDef_5 fun _ _ _ _ _ _ _ _ _ _ M => M.AuxNs215
def auxDef_7138 : Prop := valuationNnrealFinsetDef_5 fun _ _ _ _ _ _ _ _ b _ M => M.aux_sym_5591 b

def finsetDef_5 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (E : Finset S.aux_sym_10325) (c : S.aux_sym_10325 → Ω), S.finsetDef_220 E →
  (∀ β ∈ E, M.aux_sym_7899 b β (c β)) → ∃ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S') (e : M.AuxNs79 M') (new : S.aux_sym_10325 → S'.ι),
    AuxNs4937 b M' ∧ FinsetStruct4 e E new ∧ ∀ β ∈ E, M.valuationAlgHomNnrealDef_18 b β (c β) (M'.v (new β))

def cardDef_80 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : AuxNs5357 L)
  (M : AuxStruct121 Ω F S) (M' : AuxStruct121 Ω F S') (e : M.AuxNs79 M') E new, S.finsetDef_220 E → FinsetStruct4 e E new →
    (∀ i, S'.d (e.ι i) = S.d i) ∧ S'.n = S.n + E.card ∧ ∀ β ∈ E, S'.d (new β) = 0 ∧
      ∀ γ ∈ S'.aux_decl_114, γ.1 = new β ↔ γ = S'.aux_sym_2786 (e.up β) ∨ γ = S'.aux_sym_2786 (e.up (S.aux_sym_2786 β))

def sumDef_74 : Prop := valuationNnrealDef_15 fun _ Ω _ _ _ _ _ _ _ _ _ S M => ∀ β ∈ S.aux_decl_114, S.val (S.aux_sym_2786 β).1 ≤ 2 →
  ∀ a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.aux_sym_3399 β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.aux_sym_348 (S.aux_sym_2786 β).1 x), x.aux_sym_61 a = β.2.aux_sym_61 (M.red β.1 (c • a)) +
      if S.aux_sym_3399 β ≠ β then (S.aux_sym_3399 β).2.aux_sym_61 (M.red (S.aux_sym_3399 β).1 (c' • a)) else 0

def auxDef_11744 : Prop := valuationNnrealDef_15 fun _ _ _ _ _ _ _ _ _ _ _ S M => ∀ β ∈ S.aux_decl_114, S.val (S.aux_sym_2786 β).1 ≤ 2 → ∀ a,
  (∀ x, M.aux_sym_348 (S.aux_sym_2786 β).1 x → x.aux_decl_218 0 a) → M.v β.1 a ≤ 1 → M.v (S.aux_sym_3399 β).1 a ≤ 1 →
    ∀ γ : S.aux_sym_10325, γ.1 = (S.aux_sym_2786 β).1 → a ∈ M.AuxStruct4 γ

def auxDef_6275 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.aux_decl_114,
  (aux_sym_2928 L (S.K (S.aux_sym_2786 β).1) = 0 → ∃ p, M.AuxNs4866 β p) ∧
    ∀ s s' : Ω, s ≠ 0 → s' ≠ 0 → ∃ G : F, M.v β.1 G = b s ∧ M.v (S.aux_sym_2786 β).1 G = b s'

def auxDef_2108 : Prop := valuationNnrealDef_15 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.aux_decl_114, S.val (S.aux_sym_2786 β).1 = 2 →
  (S.aux_sym_3399 β).1 ≠ β.1 → ∃ (s : S.ι → Ω) (G : S.aux_sym_10325 → F), (∀ i, s i ≠ 0) ∧ s β.1 = 1 ∧
    aux_sym_6360 (b (s (S.aux_sym_3399 β).1)) = -M.aux_decl_49 β ∧ (∀ γ ∈ S.aux_decl_114, G (S.aux_sym_2786 γ) = G γ ∧ M.v γ.1 (G γ) = b (s γ.1)) ∧
    (∀ x, (M.Over x β → x.aux_sym_61 (G β) = 0) ∧ (M.Over x (S.aux_sym_3399 β) → x.aux_sym_61 (G (S.aux_sym_3399 β)) = 0)) ∧
    β.2.aux_sym_61 (M.aux_sym_2528 s G β) = -1 ∧ (S.aux_sym_2786 β).2.aux_sym_61 (M.aux_sym_2528 s G (S.aux_sym_2786 β)) = 1 ∧
    (S.aux_sym_2786 (S.aux_sym_3399 β)).2.aux_sym_61 (M.aux_sym_2528 s G (S.aux_sym_2786 (S.aux_sym_3399 β))) = -1 ∧ (S.aux_sym_3399 β).2.aux_sym_61 (M.aux_sym_2528 s G (S.aux_sym_3399 β)) = 1

def algHomDef_174 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.aux_decl_114, S.val (S.aux_sym_2786 β).1 = 2 →
  aux_sym_2928 L (S.K (S.aux_sym_2786 β).1) = 0 → (S.aux_sym_3399 β).1 ≠ β.1 → ∃ (p p' : F) (c : Ω), M.AuxNs4866 β p ∧ M.AuxNs4866 (S.aux_sym_3399 β) p' ∧
    c ≠ 0 ∧ aux_sym_6360 (b c) = M.aux_decl_49 β ∧ p * p' = algebraMap Ω F c

def algHomDef_83 : Prop := valuationNnrealDef_15 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ T, S.AuxStruct234 T → ∃ p : S.aux_sym_10325 → F,
  ∀ β ∈ S.aux_decl_114, (S.aux_sym_2786 β).1 ∈ T → M.AuxNs4866 β (p β) ∧ (S.aux_sym_3399 β ≠ β → ∃ c, c ≠ 0 ∧ b c < 1 ∧ aux_sym_6360 (b c) = M.aux_decl_49 β ∧
    p β * p (S.aux_sym_3399 β) = algebraMap Ω F c)

def auxDef_12459 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S : AuxNs5357 L) (T : Set S.ι),
  S.AuxStruct234 T → ∃ D : S.AuxNs4597 T, (∀ i ∈ T, ∃ β, (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 = i) ∧ ∀ M : AuxStruct121 Ω F S, ∃ sp, ∀ p β x,
    (M.aux_sym_310 D sp p).Over x β ↔
      if (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 ∈ T then M.aux_sym_348 (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 x else M.Over x (S.aux_sym_4038 T β)

def auxDef_1487 : Prop := valuationNnrealDef_15 fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ T (D : S.AuxNs4597 T) sp p, S.AuxStruct234 T →
  (∀ i ∈ T, ∃ β, (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 = i) → (∀ β x, (M.aux_sym_310 D sp p).Over x β ↔
    if (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 ∈ T then M.aux_sym_348 (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 x else M.Over x (S.aux_sym_4038 T β)) →
      (M.aux_sym_310 D sp p).AuxNs215 ∧ (M.aux_sym_310 D sp p).AuxNs4442 b

def AuxNs319 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ T, S.AuxStruct234 T →
  ∃ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S') (e : M'.AuxNs79 M), AuxNs4937 b M' ∧ (∀ i, i ∉ T ↔ ∃ i', e.ι i' = i) ∧
    S'.n + T.ncard = S.n ∧ (∀ β, e.up (S'.aux_sym_2786 β) = S.next T (e.up β)) ∧
    ∀ β ∈ S'.aux_decl_114, M'.aux_sym_272 β = if (S.aux_sym_2786 (e.up β)).1 ∈ T then M.aux_decl_49 (e.up β) else M.aux_sym_272 (e.up β)

def AuxNs6656 : Prop := valuationNnrealDef_15 fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ β ∈ S.aux_decl_114,
  (∃ c, c ≠ 0 ∧ 2 * aux_sym_6360 (b c) = M.aux_sym_272 β) ∧ (∀ c, c ≠ 0 → 2 * aux_sym_6360 (b c) = M.aux_sym_272 β → M.aux_sym_7899 b β c) ∧
  (∀ m m', M.auxDef_9103 b β m → M.auxDef_9103 b β m' → m = m') ∧ ∀ m, M.auxDef_9103 b β m → M.auxDef_9103 b (S.aux_sym_2786 β) m

def auxDef_200 : Prop := valuationNnrealDef_15 fun L _ _ _ _ _ _ _ _ _ b S M => ∀ j, aux_sym_7570 L b j → M.AuxNs262 j →
  ∃ (π : Equiv.Perm S.ι) (ρ : Equiv.Perm S.aux_sym_10325), (∀ i, S.d (π i) = S.d i ∧ ∀ f, M.v (π i) (j.σ f) = M.v i f) ∧
    ∀ β, (ρ β).1 = π β.1 ∧ ρ (S.aux_sym_2786 β) = S.aux_sym_2786 (ρ β) ∧
      (β ∈ S.aux_decl_114 → ∀ m m', M.auxDef_9103 b β m → M.auxDef_9103 b (ρ β) m' → ∀ f, m' (j.σ f) = m f)

def finsetDef_390 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ q : ℤ → Prop,
  ∃ (E : Finset S.aux_sym_10325) (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S') (e : M.AuxNs79 M') (new : S.aux_sym_10325 → S'.ι), S.finsetDef_220 E ∧
    (∀ β ∈ S.aux_decl_114, β ∈ E ∨ S.aux_sym_2786 β ∈ E ↔ q (S.d β.1) ∧ q (S.d (S.aux_sym_2786 β).1)) ∧ AuxNs4937 b M' ∧ FinsetStruct4 e E new ∧
      ∀ j, aux_sym_7570 L b j → M.AuxNs262 j → M'.AuxNs262 j

def AuxNs20 : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L) (E : Finset S.aux_sym_10325), S.AuxNs4271 → S.auxDef_162 → 0 < ∑ i, S.d i →
  S.finsetDef_220 E → E.Nonempty → (∀ β ∈ E, S.d β.1 = 0 ∧ S.d (S.aux_sym_2786 β).1 = 0) →
    E.card < {i | ∃ β : S.aux_sym_10325, β.1 = i ∧ (β ∈ E ∨ S.aux_sym_2786 β ∈ E)}.ncard

def AuxNs329 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : AuxNs5357 L)
  (M : AuxStruct121 Ω F S) (M' : AuxStruct121 Ω F S') (e : M.AuxNs79 M') E new, S.finsetDef_220 E → FinsetStruct4 e E new → S.auxDef_162 →
    (∀ β ∈ S.aux_decl_114, β ∈ E ∨ S.aux_sym_2786 β ∈ E ↔ S.d β.1 = 0 ∧ S.d (S.aux_sym_2786 β).1 = 0) →
      S'.AuxStruct234 (e.ι '' {i | ∃ β : S.aux_sym_10325, β.1 = i ∧ (β ∈ E ∨ S.aux_sym_2786 β ∈ E)})

def auxDef_10056 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ _ b S M => ¬S.auxDef_162 →
  ∃ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S'), AuxNs4937 b M' ∧ S'.n < S.n ∧ ∀ j, aux_sym_7570 L b j → M.AuxNs262 j → M'.AuxNs262 j

def auxDef_9630 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ _ b S M => S.auxDef_162 →
  (∃ β ∈ S.aux_decl_114, S.d β.1 = 0 ∧ S.d (S.aux_sym_2786 β).1 = 0) →
  ∃ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S'), AuxNs4937 b M' ∧ S'.n < S.n ∧ ∀ j, aux_sym_7570 L b j → M.AuxNs262 j → M'.AuxNs262 j

def AuxNs5337 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => S.auxDef_3918 → ∀ β ∈ S.aux_sym_1207, ∀ η > 0,
  ∃ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S'), AuxNs4937 b M' ∧ ∃ β' ∈ S'.aux_decl_114, M'.v β'.1 = M.v β.1 ∧
    (∀ a, β'.2.aux_sym_61 (M'.red β'.1 a) = β.2.aux_sym_61 (M.red β.1 a)) ∧ M.aux_decl_49 β - η ≤ M'.aux_sym_272 β' ∧ M'.aux_sym_272 β' ≤ M.aux_decl_49 β

def AuxNs5005 : Prop := aux_decl_563 → AuxNs3464 → aux_decl_748 → auxDef_2983
def auxDef_2761 : Prop := aux_decl_563 → AuxNs3464 → auxDef_7883
def auxDef_13674 : Prop := aux_decl_563 → AuxNs3464 → aux_decl_748 → AuxNs3089
def auxDef_403 : Prop := aux_decl_563 → AuxNs3464 → auxDef_2983 → AuxNs3089 → AuxNs324
def auxDef_11531 : Prop := aux_decl_563 → AuxNs3464 → auxDef_7883 → AuxNs324 → algHomDef_3
def AuxNs3396 : Prop := AuxNs2638 → AuxNs36
def auxDef_10825 : Prop := aux_decl_563 → AuxNs3464 → auxDef_2983 → algHomDef_117
def auxDef_10875 : Prop := aux_decl_563 → AuxNs3464 → AuxNs36 → algHomDef_117 → auxDef_13465
def auxDef_8219 : Prop := aux_decl_563 → AuxNs3464 → algHomDef_117 → sumDef_85
def auxDef_6875 : Prop := aux_decl_563 → AuxNs3464 → valuationAlgHomNnrealDef_9
def auxDef_4528 : Prop := aux_decl_563 → AuxNs3464 → valuationAlgHomNnrealDef_9 → valuationAlgHomNnrealDef_5
def auxDef_7026 : Prop := finsetDef_174
def auxDef_3209 : Prop := finsetDef_368
def auxDef_11571 : Prop := aux_decl_563 → AuxNs3464 → algHomDef_117 → valuationAlgHomNnrealDef_5 → auxDef_10011
def auxDef_13319 : Prop := aux_decl_563 → AuxNs3464 → sumDef_85 → auxDef_2427
def auxDef_1859 : Prop := aux_decl_563 → AuxNs3464 → auxDef_7138
def auxDef_9157 : Prop := auxDef_13465 → finsetDef_174 → finsetDef_368 → auxDef_10011 → auxDef_2427 → auxDef_7138 → finsetDef_5
def auxDef_9627 : Prop := auxDef_11286 → cardDef_80
def auxDef_2376 : Prop := aux_decl_563 → AuxNs3464 → sumDef_74
def auxDef_9405 : Prop := aux_decl_563 → AuxNs3464 → auxDef_11744
def auxDef_3597 : Prop := aux_decl_563 → AuxNs3464 → aux_decl_748 → auxDef_6275
def auxDef_2465 : Prop := aux_decl_563 → AuxNs3464 → auxDef_6275 → auxDef_2108
def auxDef_12088 : Prop := aux_decl_563 → AuxNs3464 → aux_decl_748 → sumDef_74 → auxDef_2108 → algHomDef_174
def auxDef_11280 : Prop := aux_decl_563 → AuxNs3464 → auxDef_6275 → algHomDef_174 → algHomDef_83
def auxDef_1907 : Prop := auxDef_11286 → auxDef_12459
def auxDef_13124 : Prop := aux_decl_563 → AuxNs3464 → sumDef_74 → auxDef_11744 → auxDef_1487
def auxDef_13622 : Prop := aux_decl_563 → AuxNs3464 → algHomDef_83 → auxDef_12459 → auxDef_1487 → AuxNs319
def auxDef_5124 : Prop := aux_decl_563 → AuxNs3464 → AuxNs6656
def auxDef_8566 : Prop := aux_decl_563 → AuxNs3464 → algHomDef_3 → algHomDef_117 → AuxNs6656 → auxDef_200
def auxDef_2797 : Prop := finsetDef_5 → AuxNs6656 → auxDef_200 → finsetDef_390
def auxDef_9069 : Prop := auxDef_11286 → AuxNs20
def auxDef_2160 : Prop := auxDef_11286 → AuxNs329
def auxDef_11367 : Prop := AuxNs3464 → auxDef_107 → AuxNs319 → auxDef_200 → auxDef_10056
def auxDef_6325 : Prop := AuxNs3464 → auxDef_107 → cardDef_80 → AuxNs319 → auxDef_200 → finsetDef_390 → AuxNs20 → AuxNs329 → auxDef_9630
def AuxNs6145 : Prop := AuxNs3464 → auxDef_4424 → cardDef_80 → finsetDef_390 → auxDef_10056 → auxDef_9630 → auxDef_483
def auxDef_12409 : Prop := aux_decl_563 → AuxNs3464 → algHomDef_117 → finsetDef_5 → cardDef_80 → AuxNs319 → AuxNs5337
def auxDef_3443 : Prop := aux_decl_563 → AuxNs3464 → aux_decl_748 → AuxNs5337 → auxDef_8276

end aux_sym_5167.AuxNs6291.AuxNs2339
