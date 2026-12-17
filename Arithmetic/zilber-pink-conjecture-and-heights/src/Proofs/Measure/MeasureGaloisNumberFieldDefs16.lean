module
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasureGaloisNumberFieldExists25
public import Proofs.Measure.MeasureGaloisNumberField298

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure AlgHomNnrealCardStruct {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) {ν : Type} [Fintype ν] [DecidableEq ν]
    (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172)
    (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) : Prop where
  fld_2660 : aux_sym_3172 ≤ (sc.T ^ 5)⁻¹
  ok : K.algHomNnrealDef_10 aux_sym_4014 a
  card : (Fintype.card ν : ℝ) ≤ aux_sym_5427 ^ 4
  aux_sym_4795 : AuxNs2909 (fun o γ => X γ o)
  aux_sym_3047 : aux_sym_2804 (Λ.aux_sym_283 X) ^ 2 ≤ aux_sym_5427 ^ 6
  hxy : x ≠ y
  hσ : σ ≠ 1
  aux_sym_4805 : g.β ≤ lo
  lo_le : lo ≤ hi
  aux_sym_6003 : hi ≤ g.β * aux_sym_5427 ^ 2
  fld_646 : K.AuxNs421 (aux_sym_4014 x)
  fld_1929 : K.AuxNs421 (aux_sym_4014 y)
  ratio : (aux_sym_4014 y : ℝ) * K.Γ ≤ aux_sym_4014 x
  aux_sym_6711 : Function.Injective pos
  fld_2778 : ∀ α, K.AuxNs421 (aux_sym_4014 (pos α))
  fld_1122 : pos α₀ = x
  fld_915 : y ∉ Set.range pos
  fld_2575 : ∀ m μ, (nnrealDef_131 g (K.iA α₀) (aux_sym_11017 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi'

abbrev algHomNnrealDef_3 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) : κ → ℕ → ℝ → ℝ≥0 :=
  fun α => nnrealDef_131 g (K.iA α) (aux_sym_11017 p)

structure AuxNs634 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
    {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ} {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172}
    {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
    (I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi') (h_step_44466 : L ≃ₐ[ℚ] L) where
  C : Type
  [aux_sym_5426 : Fintype C]
  [aux_sym_9486 : DecidableEq C]
  card_fld_11 : Fintype.card C = aux_sym_1974 p ^ ringHomDef_152 p
  D : aux_sym_2505 w sc g c (aux_sym_1782 x y) (auxDef_5664 w aux_sym_4014 x y) (aux_sym_8728 w.D (aux_sym_4014 y)) (aux_sym_4014 x) (auxDef_7490 aux_sym_4014 x y) C p
  hD : algHomNnrealDef_12 x y I.hxy X a h_step_44466 g.β D.aux_sym_7877
  E : aux_sym_2505 w sc g c (aux_sym_1782 x y) (auxDef_5664 w aux_sym_4014 x y) (aux_sym_8728 w.D (aux_sym_4014 y)) (aux_sym_4014 x) (auxDef_7490 aux_sym_4014 x y) C p
  hE : algHomNnrealDef_12 x y I.hxy X (AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K)) σ lo E.aux_sym_7877
  fld_2551 : E.c₀ = D.c₀
  aux_sym_7830 : E.ul = D.ul
  aux_sym_10096 : w.AuxStruct302 sc ν aux_sym_4014 (AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K)) (sc.T ^ 5)⁻¹
  fld_109 : ∀ X' : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ), AuxNs2909 (fun t α => X' (pos α) t) →
    aux_sym_10096.aux_sym_283 X' = K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) (K.aux_lem_28808 fun α => I.ok.2 (pos α)) fun α => X' (pos α)
  fld_1660 : ∀ γ, γ ∉ Set.range pos → aux_sym_10096.part γ = 0
  aux_sym_5352 : w.AuxStruct302 sc ν aux_sym_4014 (AuxNs1686.algHomNnrealDef_2 (Function.update pos α₀ y) σ (algHomNnrealDef_3 K)) (sc.T ^ 5)⁻¹
  fld_778 : ∀ X' : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ), AuxNs2909 (fun t α => X' (Function.update pos α₀ y α) t) →
    aux_sym_5352.aux_sym_283 X' = K.U.aux_sym_10815 (fun α => aux_sym_4014 (Function.update pos α₀ y α)) (K.aux_lem_28808 fun α => I.ok.2 _)
      fun α => X' (Function.update pos α₀ y α)
  fld_1730 : ∀ γ, γ ∉ Set.range (Function.update pos α₀ y) → aux_sym_5352.part γ = 0

attribute [instance] AuxNs634.aux_sym_5426 AuxNs634.aux_sym_9486

namespace AuxNs634

variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ} {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172}
  {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi'} {h_step_44466 : L ≃ₐ[ℚ] L} (aux_sym_5701 : AuxNs634 I h_step_44466)

def aux_decl_342 (v : aux_sym_5701.C) : w.W.M.F := Λ.aux_sym_283 (Function.update X x (aux_sym_5701.D.aux_sym_3073 v))

def aux_decl_79 (v : aux_sym_5701.C) : w.W.M.F := aux_sym_5701.aux_sym_10096.aux_sym_283 (Function.update X x (aux_sym_5701.D.aux_sym_3073 v))

def u' : w.W.M.F := aux_sym_5701.aux_sym_5352.aux_sym_283 X

end AuxNs634

end aux_sym_9833.Field.AuxNs305.AuxNs6869
