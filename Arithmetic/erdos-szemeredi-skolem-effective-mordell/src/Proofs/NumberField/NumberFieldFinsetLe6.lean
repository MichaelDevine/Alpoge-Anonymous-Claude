module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88
public import Proofs.NumberField.NumberFieldValuationFinsetEqZero
public import Proofs.Finset.FinsetSumEq10
public import Proofs.NumberField.NumberFieldFinset6
public import Proofs.NumberField.NumberFieldFinset5
public import Proofs.Finset.FinsetMod23
public import Proofs.Finset.FinsetEq7
public import Proofs.NumberField.NumberFieldFinsetIff

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.NumberFieldFinsetNs
open Finset Real NumberField IsDedekindDomain NumberFieldFinsetNs7
open scoped Classical

variable {Ω α β γ δ : Type}

private lemma aux_le_lem_379 (hE : logDef_2) {μ : aux_sym_4778 Ω} (hμ : μ.sumDef_69) (X : Ω → α) (Z : Ω → γ)
    (Y : Ω → β) : μ.auxDef_13926 (fun ω => (X ω, Z ω)) Y ≤ μ.auxDef_13926 X Y + μ.auxDef_13926 Z Y := by
  have h1 := (hE μ X Y Z hμ).2.2.2.2.2
  have h2 := (hE μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 fun ω _ ω' _ h => congrArg Prod.fst h
  linarith

private lemma aux_le_lem_7214 (hE : logDef_2) {μ : aux_sym_4778 Ω} (hμ : μ.sumDef_69) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.auxDef_4843 (fun ω => (W ω, Y ω)) X) : μ.auxDef_13926 X W ≤ μ.auxDef_13926 Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := FinsetNs5.aux_eq_lem_1209 μ X Y W
  linarith

private lemma aux_le_lem_8478 (hE : logDef_2) {μ : aux_sym_4778 Ω} (hμ : μ.sumDef_69) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (h : μ.auxDef_4843 Z Y) : μ.auxDef_13926 X Z ≤ μ.auxDef_13926 X Y :=
  (hE μ X Y Z hμ).2.2.2.1 h

private lemma aux_lem_10114 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (W : Ω → γ) : (μ.aux_decl_2 W).sumDef_69 := by
  refine ⟨NumberFieldFinsetNs4.aux_le_lem_2722 μ hμ W, ?_⟩
  have h := FinsetSumNs2.aux_eq_lem_10979 μ W hμ fun _ => True
  simp only [aux_sym_4778.aux_sym_10912, filter_true] at h
  rw [h]
  exact hμ.2

variable {K : Type} [Field K] [NumberField K]

theorem le_of_finset_lem_45 (hE : logDef_2) {ε κ aux_sym_2985 h_step_28539 : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : AuxNs343 K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.auxDef_8551 P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} {Δ : ℕ} (m : K → ℤ)
    (hy : (σ.aux_decl_3 B C).auxDef_13926 (fun ω => auxDef_1106 q (σ.n q + lift Δ) ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) ≤ aux_sym_2985)
    (hξ : (σ.aux_decl_3 B C).auxDef_13926
      (fun ω => (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ h_step_28539) :
    ((σ.aux_decl_3 B C).aux_decl_2 fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)).auxDef_13926
      (fun x => (aux_sym_217 q m Δ x.1.2.2, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        auxDef_1106 q (σ.n q + lift Δ) x.1.2.1, auxDef_1106 q (σ.n q + lift Δ) x.2.2.1))
      (fun x => (Quotient.mk σ.F (x.1.1, x.1.2.2), aux_sym_269 P σ.n x.1.2.1)) ≤ 2 * aux_sym_2985 + 2 * h_step_28539 := by
  have aux_sym_6589 := hst.1
  set μ := σ.aux_decl_3 B C with h_step_44800
  have hμ : μ.sumDef_69 := NumberFieldFinsetNs4.aux_lem_19987 aux_sym_6589.2.1 hB hC
  set ν := μ.aux_decl_2 fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1) with h_step_7405
  have hν : ν.sumDef_69 := aux_lem_10114 μ hμ _
  have hsupp : ∀ x ∈ ν.supp, (x.1.1 ∈ σ.A' ∧ x.1.2.1 ∈ B ∧ x.1.2.2 ∈ C) ∧ (x.2.1 ∈ σ.A' ∧ x.2.2.1 ∈ B ∧ x.2.2.2 ∈ C) ∧
      x.1.1 + x.1.2.1 = x.2.1 + x.2.2.1 ∧ aux_sym_269 P σ.n x.1.1 = aux_sym_269 P σ.n x.2.1 := by
    intro x hx
    simp only [h_step_7405, h_step_44800, aux_sym_4778.aux_decl_2, AuxNs343.aux_decl_3, aux_sym_4778.aux_sym_250, mem_filter, mem_product, Prod.mk.injEq] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
  set e : K → ℤ := aux_sym_217 q m Δ
  set k : ℤ := σ.n q + lift Δ
  set aux_sym_6941 : K × K × K → Quotient σ.F := fun ω => Quotient.mk σ.F (ω.1, ω.2.2)
  set V : (K × K × K) × (K × K × K) → Quotient σ.F × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun x => (aux_sym_6941 x.1, aux_sym_269 P σ.n x.1.2.1)
  set X₁ : (K × K × K) × (K × K × K) → ℤ × Set K := fun x => (e x.1.2.2, auxDef_1106 q (k + e x.1.2.2) (x.1.1 * x.1.2.2))
  set X₂ : (K × K × K) × (K × K × K) → Set K := fun x => auxDef_1106 q (k + e x.1.2.2) (x.2.1 * x.1.2.2)
  set X₃ : (K × K × K) × (K × K × K) → Set K := fun x => auxDef_1106 q k x.1.2.1
  set X₄ : (K × K × K) × (K × K × K) → Set K := fun x => auxDef_1106 q k x.2.2.1
  have h_step_41446 : ν.auxDef_13926 (fun x => (e x.1.2.2, auxDef_1106 q (k + e x.1.2.2) (x.1.1 * x.1.2.2), X₂ x, X₃ x, X₄ x)) V ≤
      ν.auxDef_13926 (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V :=
    aux_le_lem_7214 hE hν _ _ V fun x _ x' _ h => by
      simp only [Prod.mk.injEq, X₁] at h ⊢
      exact ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hsplit : ν.auxDef_13926 (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V ≤
      ν.auxDef_13926 X₁ V + ν.auxDef_13926 X₂ V + ν.auxDef_13926 X₃ V + ν.auxDef_13926 X₄ V := by
    have a1 := aux_le_lem_379 hE hν X₁ (fun x => (X₂ x, X₃ x, X₄ x)) V
    have a2 := aux_le_lem_379 hE hν X₂ (fun x => (X₃ x, X₄ x)) V
    have a3 := aux_le_lem_379 hE hν X₃ X₄ V
    linarith
  have h₁ : ν.auxDef_13926 X₁ V ≤ h_step_28539 := by
    have s1 := aux_le_lem_8478 hE hν X₁ (fun x => aux_sym_6941 x.1) V fun x _ x' _ h => congrArg Prod.fst h
    have s2 : ν.auxDef_13926 X₁ (fun x => aux_sym_6941 x.1) = μ.auxDef_13926
        (fun ω => (e ω.2.2, auxDef_1106 q (k + e ω.2.2) (ω.1 * ω.2.2))) aux_sym_6941 :=
      FinsetSumNs2.aux_eq_lem_4977 ν μ _ _ _ _ fun E =>
        FinsetSumNs2.aux_eq_lem_10979 μ _ hμ fun ω => E ((e ω.2.2, auxDef_1106 q (k + e ω.2.2) (ω.1 * ω.2.2)), aux_sym_6941 ω)
    linarith
  have h₂ : ν.auxDef_13926 X₂ V ≤ h_step_28539 := by
    have s0 := aux_le_lem_7214 hE hν X₂
      (fun x => (e x.1.2.2, auxDef_1106 q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) V fun x _ x' _ h => by
        simp only [Prod.mk.injEq] at h
        exact h.2.2
    have aux_sym_6395 : ν.auxDef_4843 V (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) := by
      intro x hx x' hx' h
      simp only [V, aux_sym_6941, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := hsupp x hx
      obtain ⟨h_step_48525, h2', h_step_54981, h_step_6129⟩ := hsupp x' hx'
      have e1 : Quotient.mk σ.F (x.2.1, x.1.2.2) = Quotient.mk σ.F (x.1.1, x.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (aux_sym_6589.2.2.2.2 _ h1.1 _ h2.1 _ h1.2.2 h4))
      have e2 : Quotient.mk σ.F (x'.2.1, x'.1.2.2) = Quotient.mk σ.F (x'.1.1, x'.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (aux_sym_6589.2.2.2.2 _ h_step_48525.1 _ h2'.1 _ h_step_48525.2.2 h_step_6129))
      dsimp only
      rw [e1, e2]
      exact h.1
    have s1 := aux_le_lem_8478 hE hν
      (fun x => (e x.1.2.2, auxDef_1106 q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) _ V aux_sym_6395
    have s2 : ν.auxDef_13926 (fun x => (e x.1.2.2, auxDef_1106 q (k + e x.1.2.2) (x.2.1 * x.1.2.2)))
        (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) =
        μ.auxDef_13926 (fun ω => (e ω.2.2, auxDef_1106 q (k + e ω.2.2) (ω.1 * ω.2.2))) aux_sym_6941 := by
      refine FinsetSumNs2.aux_eq_lem_4977 ν μ _ _ _ _ fun E => ?_
      have hx := FinsetNs2.of_finset_lem_108 σ.A' B C (fun p => (p.1 + p.2, aux_sym_269 P σ.n p.1))
        fun x => E ((e x.1.2.2, auxDef_1106 q (k + e x.1.2.2) (x.1.1 * x.1.2.2)), aux_sym_6941 x.1)
      rw [← FinsetSumNs2.aux_eq_lem_10979 μ _ hμ fun ω => E ((e ω.2.2, auxDef_1106 q (k + e ω.2.2) (ω.1 * ω.2.2)), aux_sym_6941 ω)]
      exact hx
    linarith
  have h₃ : ν.auxDef_13926 X₃ V ≤ aux_sym_2985 := by
    have s1 := aux_le_lem_8478 hE hν X₃ (fun x => aux_sym_269 P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have s2 : ν.auxDef_13926 X₃ (fun x => aux_sym_269 P σ.n x.1.2.1) =
        μ.auxDef_13926 (fun ω => auxDef_1106 q k ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) :=
      FinsetSumNs2.aux_eq_lem_4977 ν μ _ _ _ _ fun E =>
        FinsetSumNs2.aux_eq_lem_10979 μ _ hμ fun ω => E (auxDef_1106 q k ω.2.1, aux_sym_269 P σ.n ω.2.1)
    linarith
  have h₄ : ν.auxDef_13926 X₄ V ≤ aux_sym_2985 := by
    have s1 := aux_le_lem_8478 hE hν X₄ (fun x => aux_sym_269 P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have hb : ∀ x ∈ ν.supp, aux_sym_269 P σ.n x.1.2.1 = aux_sym_269 P σ.n x.2.2.1 := by
      intro x hx
      obtain ⟨-, -, h3, h4⟩ := hsupp x hx
      have aux_sym_8738 : x.1.2.1 = (x.1.1 + x.1.2.1) - x.1.1 := by ring
      have eb' : x.2.2.1 = (x.1.1 + x.1.2.1) - x.2.1 := by rw [h3]; ring
      rw [aux_sym_8738, eb']
      exact NumberFieldFinsetNs3.aux_eq_lem_15977 P σ.n _ h4
    have s2 : ν.auxDef_13926 X₄ (fun x => aux_sym_269 P σ.n x.1.2.1) = ν.auxDef_13926 X₄ (fun x => aux_sym_269 P σ.n x.2.2.1) :=
      FinsetNs5.aux_eq_lem_11052 hE hν _ _ _
        (fun x hx x' hx' h => by rw [← hb x hx, ← hb x' hx']; exact h)
        (fun x hx x' hx' h => by rw [hb x hx, hb x' hx']; exact h)
    have aux_sym_7098 : ν.auxDef_13926 X₄ (fun x => aux_sym_269 P σ.n x.2.2.1) =
        μ.auxDef_13926 (fun ω => auxDef_1106 q k ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) :=
      FinsetSumNs2.aux_eq_lem_4977 ν μ _ _ _ _ fun E =>
        FinsetSumNs2.aux_eq_lem_7922 μ _ hμ fun ω => E (auxDef_1106 q k ω.2.1, aux_sym_269 P σ.n ω.2.1)
    linarith
  have := h_step_41446.trans hsplit
  linarith

end AuxNs3019.AuxNs6261.NumberFieldFinsetNs
