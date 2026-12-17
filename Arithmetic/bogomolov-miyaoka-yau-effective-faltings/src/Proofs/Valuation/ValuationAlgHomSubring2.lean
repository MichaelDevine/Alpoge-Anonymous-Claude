import Proofs.IntermediateField.IntermediateFieldValuationDerivation30

noncomputable section

namespace aux_sym_5167.AuxNs6291

open Module
open scoped NNReal Classical

def valuationNnrealDef_13 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0), Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] (t : Ω),
    AuxNs311 L t → ∀ (X : Frame Ω F) (b : aux_sym_3292 L t), p L Ω F X b.1

structure AuxNs5357.AuxNs199 {L : Type} [Field L] (S S' : AuxNs5357 L) where
  π : S.ι ≃ S'.ι
  φ : ∀ i, S.K i ≃ₐ[L] S'.K (π i)

def AuxNs5357.AuxNs199.aux_sym_1028 {L : Type} [Field L] {S S' : AuxNs5357 L} (I : S.AuxNs199 S') (β : S.aux_sym_10325) : S'.aux_sym_10325 :=
  ⟨I.π β.1, β.2.aux_sym_166 ⟨(I.φ β.1).toRingEquiv, .refl L, (I.φ β.1).commutes⟩⟩

def AuxNs5357.val {L : Type} [Field L] (S : AuxNs5357 L) (i : S.ι) : ℕ := (S.aux_decl_114.filter fun β => β.1 = i).card

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

namespace AuxStruct121
variable {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (b : Valuation Ω ℝ≥0)

def aux_sym_7899 (β : S.aux_sym_10325) (ξ : Ω) : Prop := b ξ < 1 ∧ (β ∈ S.aux_decl_114 → M.v (S.aux_sym_2786 β).1 (M.par β) < b ξ)

def One (β : S.aux_sym_10325) (u : F) : Prop := (∀ x, M.Over x β → x.aux_sym_61 u = 0 ∧ b (x.val u - 1) < 1) ∧
  ∀ β' ∈ ({β, S.aux_sym_2786 β} : Set S.aux_sym_10325), M.v β'.1 u = 1 ∧ β'.2.aux_decl_218 1 (M.red β'.1 u - 1)

def valuationAlgHomNnrealDef_18 (β : S.aux_sym_10325) (c : Ω) (m : Valuation F ℝ≥0) : Prop :=
  AuxNs4021 b m (M.par β / algebraMap Ω F c) ∧ ∀ a ∈ M.AuxStruct4 β, m a ≤ 1

def move {F' : Type} [Field F'] [Algebra Ω F'] (j : AuxNs1877 Ω F' F) : AuxStruct121 Ω F' S where
  v i := (M.v i).comap j.σ.toRingHom
  red i f := M.red i (j.σ f)
  z i := j.σ.symm (M.z i)
  sp x := M.sp (x.aux_sym_166 j)
  par β := j.σ.symm (M.par β)

end AuxStruct121

structure AuxNs4937 (b : Valuation Ω ℝ≥0) {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) : Prop extends AuxStruct159 b M.toAuxStruct285 where
  slope : ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.aux_sym_2786 β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β), x.aux_sym_61 a = β.2.aux_sym_61 (M.red β.1 (c • a)) +
      if β ∈ S.aux_decl_114 then (S.aux_sym_2786 β).2.aux_sym_61 (M.red (S.aux_sym_2786 β).1 (c' • a)) else 0
  par : ∀ β, M.par β ∈ M.AuxStruct4 β ∧ β.2.aux_sym_61 (M.red β.1 (M.par β)) = 1 ∧
    (β ∈ S.aux_decl_114 → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F c)
  centre : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.AuxStruct4 β, w a ≤ 1

theorem AuxNs6188.pre {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} (h : AuxNs6188 X b M) :
    AuxNs4937 b M :=
  ⟨h.toAuxStruct159, h.slope, h.par, h.centre⟩

def valuationNnrealDef_15 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : AuxNs5357 L), AuxStruct121 Ω F S → Prop) : Prop :=
  valuationNnrealDef_13 fun L Ω F _ _ _ _ _ _ X b => ∀ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs4937 b M → p L Ω F X b S M

def auxDef_11286 : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L),
  (∀ i, S.d i = 2 * aux_sym_2928 L (S.K i) - 2 + S.val i) ∧ (∀ i P, S.aux_sym_5043 i P = if ⟨i, P⟩ ∈ S.aux_decl_114 then 1 else 0) ∧
  (∀ β, S.gen β ≠ 0 ∧ β.2.aux_sym_61 (S.gen β) = (S.X β.1).K β.2 + S.aux_sym_5043 β.1 β.2) ∧
  (∀ β ∈ S.aux_decl_114, S.val (S.aux_sym_2786 β).1 = 2 → S.aux_sym_3399 β ∈ S.aux_decl_114 ∧ S.aux_sym_3399 β ≠ β ∧ S.aux_sym_3399 (S.aux_sym_3399 β) = β ∧
    ∀ γ ∈ S.aux_decl_114, γ.1 = (S.aux_sym_2786 β).1 ↔ γ = S.aux_sym_2786 β ∨ γ = S.aux_sym_2786 (S.aux_sym_3399 β)) ∧
  (S.auxDef_3918 → ∀ β ∈ S.aux_decl_114, (β ∈ S.aux_sym_1207 ↔ S.aux_sym_2786 β ∉ S.aux_sym_1207) ∧
    (β ∈ S.aux_sym_1207 → S.val (S.aux_sym_2786 β).1 = 2 ∧ S.aux_sym_3399 β ∈ S.aux_sym_1207)) ∧
  (∀ n E q, (∀ β ∈ S.aux_decl_114, E β.1 β.2 = 0) → (q ∈ S.aux_sym_4509 n E ↔
    (∀ i, q i ∈ (S.X i).R n (n • S.aux_sym_5043 i + E i)) ∧ ∀ β ∈ S.aux_decl_114,
      β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.aux_sym_2786 β).2.val (q (S.aux_sym_2786 β).1 * S.gen (S.aux_sym_2786 β) ^ n))) ∧
  ∀ (S' : AuxNs5357 L) (I : S.AuxNs199 S'), Function.Bijective I.aux_sym_1028 ∧ ((∀ β, I.aux_sym_1028 (S.aux_sym_2786 β) = S'.aux_sym_2786 (I.aux_sym_1028 β)) →
    (∀ β, I.aux_sym_1028 β ∈ S'.aux_decl_114 ↔ β ∈ S.aux_decl_114) ∧ ∀ i, S'.d (I.π i) = S.d i ∧ S'.val (I.π i) = S.val i ∧
      aux_sym_2928 L (S'.K (I.π i)) = aux_sym_2928 L (S.K i))

def valuationNnrealFinsetDef : Prop := valuationNnrealDef_13 fun _ Ω F _ _ _ _ _ _ _ b => ∀ (w : Valuation F ℝ≥0) (z : F), AuxNs4021 b w z →
  ∀ (s : Finset ℤ) (c : ℤ → Ω), w (∑ k ∈ s, c k • z ^ k) = s.sup fun k => b (c k)

def auxDef_58 : Prop := valuationNnrealDef_15 fun L _ _ _ _ _ _ _ _ X b S M => ∀ i,
  (∀ f, M.v i f ≤ 1 → (∀ c, M.red i f ≠ algebraMap L (S.K i) c) →
    AuxNs4021 b (M.v i) f ∧ M.v i (X.D f) = M.v i (X.D (M.z i))) ∧ AuxNs4021 b (M.v i) (M.z i) ∧ X.D (M.z i) ≠ 0

def AuxStruct9 : Prop := valuationNnrealDef_15 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β,
  (∀ x, M.Over x β → M.aux_sym_7899 b β (x.val (M.par β)) ∧ x.aux_sym_61 (M.par β - algebraMap Ω F (x.val (M.par β))) = 1) ∧
  (∀ ξ, M.aux_sym_7899 b β ξ → ∃! x, M.Over x β ∧ x.val (M.par β) = ξ) ∧ M.v β.1 (M.par β) = 1 ∧
  (β ∈ S.aux_decl_114 → 0 < M.aux_sym_272 β ∧ M.aux_sym_272 (S.aux_sym_2786 β) = M.aux_sym_272 β)

def auxDef_4178 : Prop := valuationNnrealDef_15 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β a, a ≠ 0 →
  ∃ (e : Ω) (k : ℤ) (m : Ω →₀ ℤ) (u : F), e ≠ 0 ∧ (β ∉ S.aux_decl_114 → k = 0) ∧ (∀ ξ ∈ m.support, M.aux_sym_7899 b β ξ) ∧
    M.One b β u ∧ a = e • (M.par β ^ k * m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u) ∧
      ∀ x, M.Over x β → x.aux_sym_61 a = m (x.val (M.par β))

def AuxStruct11 : Prop := valuationNnrealDef_15 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β, (∃ A : Subring F, (A : Set F) = M.AuxStruct4 β) ∧
  ∀ a ∈ M.AuxStruct4 β, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ M.AuxStruct4 β, ∃ a'' ∈ M.AuxStruct4 β,
    a = algebraMap Ω F e + M.par β * a' + M.par (S.aux_sym_2786 β) * a''

def AuxNs2684 : Prop := valuationNnrealDef_15 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β (w : Valuation F ℝ≥0),
  (∀ c, w (algebraMap Ω F c) = b c) → (∀ a ∈ M.AuxStruct4 β, w a ≤ 1) →
    w = M.v β.1 ∨ w = M.v (S.aux_sym_2786 β).1 ∨ (w (M.par β) < 1 ∧ w (M.par (S.aux_sym_2786 β)) < 1)

def auxDef_7751 : Prop := valuationNnrealDef_15 fun _ _ _ _ _ _ _ _ _ _ b _ M => ∀ β c, c ≠ 0 → M.aux_sym_7899 b β c →
  ∃ m, M.valuationAlgHomNnrealDef_18 b β c m ∧ ∀ c' m', b c' = b c → M.valuationAlgHomNnrealDef_18 b β c' m' → m' = m

def auxDef_2571 : Prop := valuationNnrealDef_15 fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ β ∈ S.aux_decl_114, ∀ a, (∀ x, M.Over x β → x.aux_decl_218 0 a) →
  M.v β.1 a = 1 → aux_sym_6360 (M.v (S.aux_sym_2786 β).1 a) ≤ β.2.aux_sym_61 (M.red β.1 a) * M.aux_sym_272 β ∧
    ∀ c m, M.aux_sym_7899 b β c → M.valuationAlgHomNnrealDef_18 b β c m → aux_sym_6360 (m a) ≤ β.2.aux_sym_61 (M.red β.1 a) * aux_sym_6360 (b c)

def AuxNs273 : Prop := valuationNnrealDef_15 fun _ Ω F _ _ _ _ _ _ _ _ S _ => ∑ i, S.d i = 2 * aux_sym_2928 Ω F - 2

def auxDef_198 : Prop := valuationNnrealDef_15 fun _ _ _ _ _ _ _ _ _ X b _ M => AuxNs6188 X b M

def AuxNs4456 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ (F' : Type) [Field F'] [Algebra Ω F'] [AuxNs699 Ω F']
  (j : AuxNs1877 Ω F' F), (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) → AuxNs4937 (b.comap j.τ.toRingHom) (M.move j)

def algHomDef_3 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S'), AuxNs4937 b M' →
  ∀ (j : AuxNs1877 Ω F F), (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) → (∀ c, b (j.τ c) = b c) →
  ∀ π : S.ι ≃ S'.ι, (∀ i f, M'.v (π i) (j.σ f) = M.v i f) → ∃ I : S.AuxNs199 S', I.π = π ∧
    (∀ i f, M.v i f ≤ 1 → M'.red (I.π i) (j.σ f) = I.φ i (M.red i f)) ∧ (∀ β, I.aux_sym_1028 (S.aux_sym_2786 β) = S'.aux_sym_2786 (I.aux_sym_1028 β)) ∧
    (∀ x β, M'.Over (x.aux_sym_166 j) (I.aux_sym_1028 β) ↔ M.Over x β) ∧ (∀ β, M'.aux_sym_272 (I.aux_sym_1028 β) = M.aux_sym_272 β) ∧
    Function.Bijective I.aux_sym_1028 ∧
    ∀ β f, M.v β.1 f ≤ 1 → (I.aux_sym_1028 β).2.aux_sym_61 (M'.red (I.aux_sym_1028 β).1 (j.σ f)) = β.2.aux_sym_61 (M.red β.1 f)

def auxDef_5834 : Prop := valuationNnrealDef_15 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β ∈ S.aux_decl_114, M.gen X (S.aux_sym_2786 β) = -M.gen X β ∧
  β.2.aux_decl_218 1 (M.aux_sym_8801 X (-1) (M.gen X β) β.1 / S.gen β - 1)

def AuxNs3403 : Prop := valuationNnrealDef_11 fun _ _ _ _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ n ≥ (2 : ℤ), ∀ y ∈ S.aux_sym_4509 n 0,
  ∃ q ∈ X.R n 0, aux_sym_5384 X n b q ≤ 1 ∧ M.aux_sym_8801 X n q = y

def AuxNs4147 : Prop := valuationNnrealDef_11 fun L _ _ _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ β ∈ S.aux_sym_1207, 0 < M.aux_decl_49 β ∧
  ∀ n ≥ (1 : ℤ), ∀ q ∈ X.R n 0, M.aux_sym_4658 X n β.1 q = 1 →
    (∀ P : aux_sym_9762 L (S.K β.1), ⟨β.1, P⟩ ∉ S.aux_decl_114 → P.aux_decl_218 (-(n * (S.X β.1).K P)) (M.aux_sym_8801 X n q β.1)) ∧
    aux_sym_6360 (M.aux_sym_4658 X n (S.aux_sym_3399 β).1 q) ≤ β.2.aux_sym_61 (M.aux_sym_8801 X n q β.1 * S.gen β ^ n) * M.aux_decl_49 β ∧
    aux_sym_6360 (aux_sym_5384 X n b q) ≤ β.2.aux_sym_61 (M.aux_sym_8801 X n q β.1 * S.gen β ^ n) * M.aux_decl_49 β

structure AuxNs5595 : Prop where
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
  action : algHomDef_3
  fld_450 : auxDef_5834
  aux_sym_1139 : AuxNs3403
  chains : AuxNs4147

end aux_sym_5167.AuxNs6291
