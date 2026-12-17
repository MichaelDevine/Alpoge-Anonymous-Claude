module
public import Proofs.Measure.MeasureZmodPrimeLe40
public import Proofs.Measure.MeasureZmodFilter23
import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs3728
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.aux_sym_142

theorem of_zmod_lem_147 {m N : ℕ} [NeZero N] {E : aux_sym_1797 → Unit × Fin (m + 1) → ZMod N} (hE : AuxNs2909 E) :
    AuxNs2909 fun o (i : Fin (m + 1)) => E o ((), i) := by
  have h := aux_sym_1069.aux_lem_17925 hE ((Equiv.uniqueProd (Fin (m + 1)) Unit).arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o i
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem aux_lem_24598 {m N : ℕ} [NeZero N] {E : aux_sym_1797 → Fin (m + 1) → ZMod N} (hE : AuxNs2909 E) :
    AuxNs2909 fun o (α : Unit × Fin (m + 1)) => E o α.2 := by
  have h := aux_sym_1069.aux_lem_17925 hE
    ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o α
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem of_zmod_lem_59 {m N : ℕ} [NeZero N] {E E' : aux_sym_1797 → Fin (m + 1) → ZMod N} (hE : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs2909 (aux_sym_352 (fun o (α : Unit × Fin (m + 1)) => E o α.2) fun o (α : Unit × Fin (m + 1)) => E' o α.2) := by
  have h := aux_sym_1069.aux_lem_17925 hE
    (((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N))).prodCongr
      ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N))))
  convert h using 1
  funext o
  simp only [aux_sym_352, Equiv.prodCongr_apply, Prod.map]
  refine Prod.ext ?_ ?_ <;> funext α <;> simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem dist_log_le_of_zmod_lem_13 {w : aux_sym_9833.AuxNs1686} {n r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (g : aux_sym_6503)
    (f : ℕ → ℕ) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (h_step_29253 : r < (P : ℕ)) (h_step_44527 : aux_sym_305.AuxNs3906 (P : ℕ) n ϖ (finsetSumDef_115 g f))
    {δ : ℝ} (aux_sym_6035 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h_step_13890 : ∀ k ≤ r, distDef_23 δ (zmodDef_54 (w := w) n (aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f))) P)
      (aux_sym_10693 n ϖ r 0 g f P))
    (h0 : ∀ E : aux_sym_1797 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n), AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (aux_sym_10693 (w := w) n ϖ r 0 g f P E)) ≤ δ)
    {E : aux_sym_1797 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    dist (aux_sym_10693 n ϖ r 0 g f P E) (zmodDef_54 (w := w) n (aux_sym_305.aux_sym_2849 r (finsetSumDef_115 g f)) P E) ≤
      100 * (r + 1) * (δ + √(δ * (r * √((r + 1) * n * Real.log (P : ℕ)) +
        r * √((r + 1) * n * Real.log (P : ℕ)) + r + 1))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set E' : aux_sym_1797 → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun o i => E o ((), i) with h_step_7065
  have h_step_42058 : AuxNs2909 E' := of_zmod_lem_147 hE
  have h_step_53019 : ∀ k ≤ r, distDef_23 δ (aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) n (aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f))))
      (aux_sym_305.aux_decl_212 (w.sys P h7) n ϖ r 0 (finsetSumDef_115 g f)) := by
    intro k hk E₁ E₂ h12
    have h := h_step_13890 k hk (fun o α => E₁ o α.2) (fun o α => E₂ o α.2) (of_zmod_lem_59 h12)
    simp only [zmodDef_54, aux_sym_10693, dif_pos h7] at h
    exact h
  have h_step_51736 : ∀ F : aux_sym_1797 → Fin (r + 1) → ZMod ((P : ℕ) ^ n), AuxNs2909 F →
      aux_sym_2804 (aux_sym_10645 (aux_sym_305.aux_decl_212 (w.sys P h7) n ϖ r 0 (finsetSumDef_115 g f) F)) ≤ δ := by
    intro F hF
    have h := h0 (fun o α => F o α.2) (aux_lem_24598 hF)
    simp only [aux_sym_10693, dif_pos h7] at h
    exact h
  have hres := aux_sym_10207.aux_sym_142.AuxNs1394.dist_log_le_of_zmod_lem_14 (w.sys P h7) w.aux_sym_545 h7 hr h_step_29253 hn hϖ h_step_44527 aux_sym_6035 hδ1 h_step_53019 h_step_51736 h_step_42058
  have hF : aux_sym_2804 (aux_sym_9505 (w.core P).W' E') ^ 2 = (r + 1) * n * Real.log (P : ℕ) := by
    rw [aux_eq_lem_12804 h_step_42058.1, h_step_42058.H, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hF' : aux_sym_2804 (aux_sym_9505 (w.core P).W' E') = √((r + 1) * n * Real.log (P : ℕ)) := by
    rw [← hF, Real.sqrt_sq (aux_sym_6881 _)]
  simp only [aux_sym_10693, zmodDef_54, dif_pos h7]
  rw [hF'] at hres
  exact hres

end aux_sym_10207.aux_sym_142.AuxNs3728
