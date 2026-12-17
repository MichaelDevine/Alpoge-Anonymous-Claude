module
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureRingHomZmod3
public import Proofs.Measure.MeasurableMeasureZmod72

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs4253
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_eq_lem_4181 {w : AuxNs1686 L} {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n : ℕ) (a : 𝓞 L) :
    w.aux_sym_3555 P n a = w.ring_hom_zmod_fld P hP n a := by
  unfold AuxNs1686.aux_sym_3555
  rw [dif_pos hP]
  rfl

theorem of_alg_hom_nnreal_lem_31 {σ : Type} [Fintype σ] [DecidableEq σ] {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hab : ∀ P ∈ ω.S, a P = b P) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {B B' e e' : ℝ} (hB : B ≤ B') (he : e ≤ e') (h : w.AuxNs346 ω S n a β q B e) :
    w.AuxNs346 ω S n b β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, aux_sym_706, hfe, hf⟩ := h X hX
  refine ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, aux_sym_706, hfe.trans he, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem aux_exists_lem_75 (w : AuxNs1686 L) (q₁ aux_sym_1177 : ℕ) [NeZero q₁] [NeZero aux_sym_1177] :
    ∃ (X : aux_sym_1797 → aux_sym_8728 w.D q₁) (Y : aux_sym_1797 → aux_sym_8728 w.D aux_sym_1177), AuxNs2909 (aux_sym_352 X Y) ∧ Loc (aux_sym_352 X Y) := by
  exact aux_exists_lem_219 (D := w.D) q₁ aux_sym_1177

theorem aux_lem_14401 {w : AuxNs1686 L} {β : L ≃ₐ[ℚ] L} {q₁ aux_sym_1177 : ℕ} [NeZero q₁] [NeZero aux_sym_1177] {X : aux_sym_1797 → aux_sym_8728 w.D q₁}
    {Y : aux_sym_1797 → aux_sym_8728 w.D aux_sym_1177} (h : AuxNs2909 (aux_sym_352 X Y)) (k : ℤ) :
    AuxNs2909 (w.auxDef_6287 β X fun o => (k : 𝓞 L) * w.algHomDef_175 β Y o) := by
  exact aux_lem_11775 (w.aux_decl_33 β) h (k : 𝓞 L)

theorem aux_lem_23063 {w : AuxNs1686 L} {β : L ≃ₐ[ℚ] L} {q₁ aux_sym_1177 : ℕ} {X : aux_sym_1797 → aux_sym_8728 w.D q₁} {Y : aux_sym_1797 → aux_sym_8728 w.D aux_sym_1177}
    (h : Loc (aux_sym_352 X Y)) (k : ℤ) : Loc (w.algHomDef_175 β (w.auxDef_6287 β X fun o => (k : 𝓞 L) * w.algHomDef_175 β Y o)) := by
  exact aux_lem_9733 (w.aux_decl_33 β) h (k : 𝓞 L)

theorem zmod_lem_136 {w : AuxNs1686 L} {β : L ≃ₐ[ℚ] L} {q₁ aux_sym_1177 : ℕ} [NeZero q₁] [NeZero aux_sym_1177] {X : aux_sym_1797 → aux_sym_8728 w.D q₁}
    {Y : aux_sym_1797 → aux_sym_8728 w.D aux_sym_1177} (hXY : AuxNs2909 (aux_sym_352 X Y)) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {E₆ E' : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 (aux_sym_352 E₆ E')) {τ : ℝ}
    (hτ : aux_sym_297 (fun ω => E₆ ω ≠ w.aux_sym_3555 P n (w.algHomDef_175 β (w.auxDef_6287 β X fun o => 6 * w.algHomDef_175 β Y o) ω)) +
      aux_sym_297 (fun ω => E' ω ≠ w.aux_sym_3555 P n (w.algHomDef_175 β Y ω)) + 12 * Fintype.card w.D * (aux_sym_1177 : ℝ) / q₁ ≤ τ)
    (v : ℕ) (aux_sym_6589 : v ≤ 6) :
    w.AuxNs1163 P n τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod ((P : ℕ) ^ n)) * E' ω)
      (fun _ => w.algHomDef_175 β (w.auxDef_6287 β X fun o => ((v : ℤ) : 𝓞 L) * w.algHomDef_175 β Y o)) := by
  have hrd := aux_eq_lem_4181 hP n
  have h := zmod_of_ring_hom_card_lem (w.aux_decl_33 β) hXY (w.ring_hom_zmod_fld P hP n) hE (τ := τ) (by simpa only [hrd] using hτ) v aux_sym_6589
  unfold AuxNs1686.AuxNs1163
  simp only [hrd]
  exact h

theorem of_zmod_lem_121 {w : AuxNs1686 L} {β : L ≃ₐ[ℚ] L} {q₁ aux_sym_1177 : ℕ} [NeZero q₁] [NeZero aux_sym_1177] {X : aux_sym_1797 → aux_sym_8728 w.D q₁}
    {Y : aux_sym_1797 → aux_sym_8728 w.D aux_sym_1177} (hXY : AuxNs2909 (aux_sym_352 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) (hSp : P ∈ w.aux_sym_5458)
    {E₆ E' : aux_sym_1797 → ZMod ((P : ℕ) ^ 1)} (hE : AuxNs2909 (aux_sym_352 E₆ E'))
    (hind : Indep E' (aux_sym_352 (w.algHomDef_175 β (w.auxDef_6287 β X fun o => 6 * w.algHomDef_175 β Y o)) E₆)) {τ : ℝ}
    (hτ : aux_sym_297 (fun ω => E₆ ω ≠ w.aux_sym_3555 P 1 (w.algHomDef_175 β (w.auxDef_6287 β X fun o => 6 * w.algHomDef_175 β Y o) ω)) +
      aux_sym_297 (fun ω => E' ω ≠ w.aux_sym_3555 P 1 (w.algHomDef_175 β Y ω)) + 12 * Fintype.card w.D * (aux_sym_1177 : ℝ) / q₁ ≤ τ) :
    w.AuxNs1163 P 1 τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) => w.algHomDef_175 β (w.auxDef_6287 β X fun o => 6 * w.algHomDef_175 β Y o))
          (fun (_ : Unit) => w.algHomDef_175 β (w.auxDef_6287 β X fun o => (((2 : ℕ) : ℤ) : 𝓞 L) * w.algHomDef_175 β Y o))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (aux_sym_352 (fun o (_ : Unit) => w.algHomDef_175 β (w.auxDef_6287 β X fun o => 6 * w.algHomDef_175 β Y o) o)
          (fun o (_ : Unit) => E₆ o)) := by
  have hrd := aux_eq_lem_4181 hSp 1
  have h := of_ring_hom_zmod_lem_3 (w.aux_decl_33 β) hXY hP (w.ring_hom_zmod_fld P hSp 1) hE hind (τ := τ) (by simpa only [hrd] using hτ)
  refine ⟨?_, h.2⟩
  unfold AuxNs1686.AuxNs1163
  simp only [hrd]
  exact h.1

theorem of_zmod_lem_75 {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : AuxNs1686 L}
    {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ} {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    {E' : σ' → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : σ → aux_sym_1797 → 𝓞 L} {V' : σ' → aux_sym_1797 → 𝓞 L}
    (h : w.AuxNs1163 P n τ (Sum.elim E E') (Sum.elim V V')) : w.AuxNs1163 P n τ E V := by
  exact of_zmod_lem_161 (f := fun a => w.aux_sym_3555 P n a) h

theorem of_zmod_nnreal_lem_98 {σ : Type} [Fintype σ] [DecidableEq σ] {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : AuxNs2219 ω S n a) {V : σ → aux_sym_1797 → 𝓞 L} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs1163 P n (aux_sym_358 S) E V) : w.AuxNs5212 ω S n a V := by
  exact ⟨hV, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

end AuxNs4253

end aux_sym_9833.Field.AuxNs305
