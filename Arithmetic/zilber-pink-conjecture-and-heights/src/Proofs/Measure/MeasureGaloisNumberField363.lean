module
public import Proofs.Measure.MeasureIntegralGalois19

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355

def Ext.aux_decl_33 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (τ : L ≃ₐ[ℚ] L) :
    Module.Basis h.D ℤ (𝓞 L) :=
  h.ω.map (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) τ).toLinearEquiv

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L) (aux_sym_9065 : ℝ) (m0 : ℕ)

def nnrealDef_145 : Prop := ∀ (x : aux_sym_1917 aux_sym_247) (δ θ : ℝ) (hδ : 0 < δ) (a : ℝ≥0), x.AuxNs392 →
  h.AuxNs1526 (((h.W.F x).aux_decl_82 δ θ hδ).aux_decl_133 a) ∧
    h.aux_decl_136 (((h.W.F x).aux_decl_82 δ θ hδ).aux_decl_133 a) ≤ aux_sym_9065 * (aux_sym_2804 (h.W.F x) + δ)

def distLogFinsetDef : Prop := ∀ {k : ℕ} (E : h.AuxNs4061 k), ∃ aux_sym_3986 : aux_sym_360 L → ℝ, (∀ p, 0 ≤ aux_sym_3986 p) ∧
  (∀ s : Finset (aux_sym_360 L), ∑ p ∈ s, aux_sym_3986 p * h.logCardDef_9 p ≤
    2 * E.aux_sym_5734 * (∑ v, h.aux_decl_136 (E.z v) + aux_sym_9065 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734))) ∧
  ∀ (p : aux_sym_360 L) (E' : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k), E.AuxNs3959 p E' →
    (∀ (q : L × L) (q' : aux_sym_7243 p.1.P × aux_sym_7243 p.1.P), q ≠ 0 → q' ≠ 0 →
      aux_sym_2804 ((E'.h (h.A.res p.1.P).mass).aux_sym_347 q') ^ 2 = aux_sym_2804 ((E.h h.W.mass).aux_sym_347 q) ^ 2 + 2 * aux_sym_3986 p) ∧
    ∀ q : 𝓞 L × 𝓞 L, E'.aux_sym_10349 (p.1.ι q.1, p.1.ι q.2) →
      dist (h.auxDef_6224 p (E.aux_sym_347 ((q.1 : L), (q.2 : L)))) (E'.aux_sym_347 (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤ 4 * E.aux_sym_5734 * aux_sym_3986 p

def idealAlgHomCardDef_4 : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (𝔞 : Ideal (𝓞 L)), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L, ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
  ∀ j, (|(h.aux_decl_33 τ).repr y j| : ℝ) ≤ aux_sym_9065 * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D)

def numberFieldAlgHomSumDef : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L),
  (∀ j, (|(h.aux_decl_33 τ).repr a j| : ℝ) ≤ aux_sym_9065 * NumberField.house (a : L)) ∧
    NumberField.house (a : L) ≤ aux_sym_9065 * ∑ j, (|(h.aux_decl_33 τ).repr a j| : ℝ)

def idealRingHomComplexDef : Prop := ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ π ∈ 𝔞, ∃ 𝔪 : Ideal (𝓞 L),
  Ideal.span {π} = 𝔞 * 𝔪 ∧ Ideal.span {((m0 : ℕ) : 𝓞 L)} ≤ 𝔪 ∧ ∀ φ : L →+* ℂ,
    ‖φ π‖ ≤ aux_sym_9065 * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ∧
      (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ≤ aux_sym_9065 * ‖φ π‖

end AuxStruct6

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

def auxDef_958 (p : aux_sym_360 L) (y z : h.W.M.F) (R : ℝ) : ℝ :=
  (aux_sym_2804 (h.auxDef_6224 p y ⊞₂ h.auxDef_6224 p z).aux_sym_2728 ^ 2 -
    aux_sym_6129 (h.auxDef_6224 p (y ⊞₂ z)).aux_sym_2728 (h.auxDef_6224 p y ⊞₂ h.auxDef_6224 p z).aux_sym_2728) / (4 * R)

def logDef_47 (aux_sym_9065 : ℝ) : Prop :=
  ∀ (y z : h.W.M.F) (δ R : ℝ), 0 < δ → δ ≤ R → h.AuxNs1526 y → h.AuxNs1526 z → AuxNs3783 y δ R → AuxNs3783 z δ R →
    ∀ (ν : h.AuxNs3) (s : Finset (aux_sym_360 L)), (∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) →
      h.aux_sym_7532 ν (y ⊞₂ z) + ∑ p ∈ s, h.logCardDef_9 p * h.auxDef_958 p y z R ≤
        h.aux_sym_7532 ν y + h.aux_sym_7532 ν z + aux_sym_9065 * R * Real.log (2 * R / δ)

def numberFieldLogSumDef_5 (aux_sym_9065 : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.AuxNs4061 k),
    (∀ s : 𝓞 L, E.aux_sym_10349 ((s : L), 1) → h.AuxNs1526 (E.aux_sym_347 ((s : L), 1)) ∧
      h.aux_decl_136 (E.aux_sym_347 ((s : L), 1)) ≤ ∑ v, h.aux_decl_136 (E.z v) +
        aux_sym_9065 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * (E.H + NumberField.house (s : L)) * (E.aux_sym_5734 + 1))) ∧
    ∀ p : ℤ × ℤ, IsCoprime p.1 p.2 → E.aux_sym_10349 ((p.1 : L), (p.2 : L)) →
      h.AuxNs1526 (E.aux_sym_347 ((p.1 : L), (p.2 : L))) ∧
      h.aux_decl_136 (E.aux_sym_347 ((p.1 : L), (p.2 : L))) ≤ ∑ v, h.aux_decl_136 (E.z v) +
        aux_sym_9065 * (E.aux_sym_5734 : ℝ) ^ 2 * (Real.log (2 * E.H * (E.aux_sym_5734 + 1)) + ht p)

structure AuxStruct61 {k : ℕ} (E : h.AuxNs4061 k) (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit) : Prop where
  anti : Antitone W
  word : ∀ j, h.W.AuxNs457 (W j)
  pos : ∀ v, 1 ≤ s v
  le : ∀ v (j : ℤ), W (j + 1) ≤ (E.z v).step ((j : ℝ) * s v)
  ge : ∀ v (j : ℤ), (E.z v).step ((j : ℝ) * s v) ≤ W (j - 1)

def logSumDef_2 (aux_sym_9065 : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.AuxNs4061 k), 1 ≤ k → E.aux_sym_10349 (0, 1) → ∀ (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit),
    h.AuxStruct61 E s W → ∀ m : ℕ, (∀ v, aux_sym_10033.AuxNs2652 (E.z v) (m * s v)) →
      h.aux_decl_136 (E.aux_sym_347 (0, 1)) ≤ ∑ v, h.aux_decl_136 (E.z v) + aux_sym_9065 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) +
        aux_sym_9065 * (m + 2) * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ))

def logCardSumDef_3 (aux_sym_9065 : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.AuxNs4061 k) {R Q : ℕ}, 1 ≤ k → 1 ≤ R → 1 ≤ Q → (∀ v, E.R v = R) → E.H = k →
    (∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) →
    h.aux_decl_136 (E.aux_sym_347 ((Q : L), 1)) ≤ ∑ v, h.aux_decl_136 (E.z v) +
      Real.log Q * (∑ v, aux_sym_6129 (E.z v) (E.aux_sym_228.aux_sym_347 (-((v : ℕ) : L), 1)) - aux_sym_2804 (E.aux_sym_347 ((Q : L), 1)) ^ 2) +
      aux_sym_9065 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * Fintype.card h.D * (k : ℝ) ^ 2 * R)

def logSumDef_4 (aux_sym_9065 : ℝ) {k : ℕ} (E : h.AuxNs4061 k) (Hp : ℕ) : ℝ :=
  aux_sym_9065 * ((E.aux_sym_5734 : ℝ) + 1) ^ 2 * (∑ v, h.aux_decl_136 (E.z v) +
    ((E.aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)) + ((E.aux_sym_5734 : ℝ) + 1) * Real.log Hp)

def numberFieldDistFinsetDef (aux_sym_9065 : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.AuxNs4061 k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    h.AuxNs1526 (E.aux_sym_228.aux_sym_347 ((p.1 : L), (p.2 : L))) ∧
    h.aux_decl_136 (E.aux_sym_228.aux_sym_347 ((p.1 : L), (p.2 : L))) ≤ h.logSumDef_4 aux_sym_9065 E Hp ∧
    ∃ err : aux_sym_360 L → ℝ, (∀ q, 0 ≤ err q) ∧ (∀ s : Finset (aux_sym_360 L), ∑ q ∈ s, err q * h.logCardDef_9 q ≤ h.logSumDef_4 aux_sym_9065 E Hp) ∧
      ∀ (q : aux_sym_360 L) (E' : aux_sym_10033.AuxStruct29 (h.A.res q.1.P).M k), E.AuxNs3959 q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        dist (h.auxDef_6224 q (E.aux_sym_228.aux_sym_347 ((p.1 : L), (p.2 : L)))) (E'.aux_sym_228.aux_sym_347 (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
          4 * E.aux_sym_5734 * err q

end AuxStruct6


namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

def distSumDef (ν : h.AuxNs3) : ℝ := ∑ p ∈ ν.supp, h.logCardDef_9 p * dist (ν.n p) AuxNs423.o

def distLogFinsetDef_5 (aux_sym_9065 : ℝ) : Prop :=
  ∀ (y : h.W.M.F) (R B δ : ℝ) (I I₀ : Finset aux_sym_247), h.IsRat y R B → aux_sym_1256.AuxNs6681 I y → 1 ≤ R → 0 < δ →
    δ ≤ 1 → ∃ (y' : h.W.M.F) (J : Finset aux_sym_247), Disjoint J I₀ ∧ aux_sym_1256.AuxNs6681 (I ∪ J) y' ∧
      h.IsRat y' (aux_sym_9065 * R) (B + aux_sym_9065 * R * Real.log (2 * R / δ)) ∧
      dist y' y ≤ aux_sym_9065 * aux_sym_2804 (aux_sym_1256.aux_sym_10645 y) + δ ∧ aux_sym_2804 (aux_sym_1256.aux_sym_10645 y') ≤ δ ∧
      ∀ ν : h.AuxNs3, h.aux_sym_7532 ν y' ≤ h.aux_sym_7532 ν y + aux_sym_9065 * R * Real.log (2 * R / δ) + dist y' y * h.distSumDef ν

def distLogFinsetDef_3 (aux_sym_9065 : ℝ) : Prop :=
  ∀ (S₀ : h.W.M.F) (R B κ δ : ℝ) (J I' : Finset aux_sym_247), h.AuxNs1526 S₀ → AuxNs3783 S₀ δ R → aux_sym_1256.AuxNs6681 J S₀ →
    h.aux_decl_136 S₀ ≤ B → Disjoint I' J → 1 ≤ R → 0 ≤ B → 0 < κ → κ ≤ 1 → 0 < δ → δ ≤ κ / (B + 3) →
    ∃ aux_sym_4990 : h.W.M.F, h.AuxNs1526 aux_sym_4990 ∧ AuxNs3783 aux_sym_4990 δ (R + 1) ∧ (∃ J' : Finset aux_sym_247, aux_sym_1256.AuxNs6681 J' aux_sym_4990 ∧ Disjoint J' I') ∧
      dist aux_sym_4990 S₀ ≤ κ ∧ h.aux_decl_136 aux_sym_4990 ≤ B + 1 ∧
      ∀ x : h.W.M.F, h.AuxNs1526 x → AuxNs3783 x δ R → aux_sym_1256.AuxNs6681 I' x → aux_sym_2804 (aux_sym_1256.aux_sym_10645 x) ≤ κ / (B + 3) →
        h.aux_decl_136 aux_sym_4990 - aux_sym_9065 - aux_sym_9065 * R * Real.log (2 * R / δ) ^ 2 ≤ h.aux_decl_136 (aux_sym_4990 ⊞₂ x)

end AuxStruct6

structure AuxNs263 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L) (aux_sym_9065 : ℝ) (m0 : ℕ) :
    Prop where
  hundred : 100 ≤ aux_sym_9065
  aux_sym_2988 : (Fintype.card h.D : ℝ) ≤ aux_sym_9065
  fld_2322 : 0 < m0
  fld_754 : (m0 : ℝ) ≤ aux_sym_9065
  aux_sym_8746 : h.nnrealDef_145 aux_sym_9065
  box : h.logDef_47 aux_sym_9065
  aux_sym_6848 : h.numberFieldLogSumDef_5 aux_sym_9065
  aux_sym_8456 : h.logSumDef_2 aux_sym_9065
  fld_784 : h.logCardSumDef_3 aux_sym_9065
  node : h.numberFieldDistFinsetDef aux_sym_9065
  fld_834 : h.distLogFinsetDef_5 aux_sym_9065
  fld_1012 : h.distLogFinsetDef_3 aux_sym_9065
  goodReduction : h.distLogFinsetDef aux_sym_9065
  cover : h.idealAlgHomCardDef_4 aux_sym_9065
  house : h.numberFieldAlgHomSumDef aux_sym_9065
  short : h.idealRingHomComplexDef aux_sym_9065 m0

end aux_sym_9833.Field
