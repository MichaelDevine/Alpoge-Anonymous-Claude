module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasurableMeasureGaloisNe2
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureZmodDistLe80

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) {sc : AuxStruct286}

theorem AuxNs1686.le_of_zmod_nnreal_lem_20 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) :
    0 ≤ aux_sym_6129 (w.aux_sym_345.aux_decl_194 P n a E) (aux_sym_9505 (w.A.res P) Z) := by
  exact w.aux_sym_345.le_of_zmod_nnreal_lem_20 P ha hE aux_sym_5944

theorem AuxNs1686.AuxNs3805.zmod_exists_of_nnreal_lem_3 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc β q a)
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.AuxNs4512 P sc.n sc.τ E (w.algHomDef_175 β X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := w.aux_lem_4050 (J.aux_sym_1790 hP) (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_step_43576 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_step_43370 _
  have aux_sym_903 := J.hat
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  rw [div_le_iff₀ hq]
  have h_step_33655 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_step_43576
  push_cast at h_step_43576 ⊢
  nlinarith

theorem AuxNs1686.le_of_dist_lem_6 {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.aux_sym_49 x R B e)
    (hx' : w.aux_sym_49 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : AuxNs26) (hω : w.AuxStruct101 ω) (h : ω.AuxNs6603 ε fun P => dist (w.aux_sym_27 P x) (w.aux_sym_27 P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.aux_sym_9065 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (aux_sym_2804 x ^ 2 + aux_sym_2804 x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ aux_sym_6129 x x' := by
  have hd := w.dist_sqrt_le_lem_4 hx hx' hδ hS hS' hK ω hω h hε
  have hsq : dist x x' ^ 2 ≤ (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  show _ ≤ (aux_sym_2804 x ^ 2 + aux_sym_2804 x' ^ 2 - dist x x' ^ 2) / 2
  linarith

theorem AuxNs1686.AuxNs3805.dist_le_lem_81 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc β q a) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) :
    sc.ω.AuxNs6603 sc.e fun P => dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_27 P (aux_sym_9505 w.W Z)) ≤
      sc.e + √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + H Z) := by
  have hN : sc.ω.AuxNs6603 sc.e _ := J.names X hX
  refine AuxNs26.AuxNs6603.mono _ hN le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.aux_sym_5458 := J.aux_sym_1790 hP
  obtain ⟨E, hE⟩ := J.zmod_exists_of_nnreal_lem_3 w hX hP
  obtain ⟨c, h1, hpos⟩ : ∃ c : (w.A.res P).M.F,
      dist (w.aux_sym_27 P (J.Y X)) c ≤ sc.e ∧ 0 ≤ aux_sym_6129 c (aux_sym_9505 (w.A.res P) Z) :=
    ⟨w.aux_sym_345.aux_decl_194 P sc.n a E, hQ E hE, w.le_of_zmod_nnreal_lem_20 P J.aux_sym_3831 hE.aux_sym_4795 aux_sym_5944⟩
  rw [w.aux_eq_lem_15641 hSp aux_sym_5944]
  have h_step_27243 : aux_sym_2804 (aux_sym_9505 (w.A.res P) Z) ^ 2 = H Z := aux_eq_lem_12804 aux_sym_5944
  have hr : aux_sym_2804 (w.aux_sym_27 P (J.Y X)) = aux_sym_2804 (J.Y X) := (w.aux_eq_lem_16468 hSp (J.Y X)).2
  have hnc : aux_sym_2804 c ≤ aux_sym_2804 (J.Y X) + sc.e := by
    have h_step_35581 := dist_triangle c (w.aux_sym_27 P (J.Y X)) 0
    have h_step_48525 : dist c (w.aux_sym_27 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : aux_sym_2804 c = dist c 0 := rfl
    have hr0 : aux_sym_2804 (w.aux_sym_27 P (J.Y X)) = dist (w.aux_sym_27 P (J.Y X)) 0 := rfl
    linarith
  have hdc : dist c (aux_sym_9505 (w.A.res P) Z) ≤ √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_lem]
    have h0 := aux_sym_6881 c
    nlinarith
  calc dist (w.aux_sym_27 P (J.Y X)) (aux_sym_9505 (w.A.res P) Z)
      ≤ dist (w.aux_sym_27 P (J.Y X)) c + dist c (aux_sym_9505 (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((aux_sym_2804 (J.Y X) + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end aux_sym_9833.Field.AuxNs305
