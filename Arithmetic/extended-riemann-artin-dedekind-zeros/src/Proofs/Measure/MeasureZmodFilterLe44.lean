module
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureFilterDistLe12
public import Proofs.Measure.MeasureZmodDistLe23
public import Proofs.Measure.MeasureZmodNnreal27
public import Proofs.Measure.MeasureSubgroupZmodEq
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureZmodPrimeEq26

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem zmod_le_of_log_card_lem_2 (hT : aux_sym_7357.auxDef_12108 sc) (hΛ : (sc.G * sc.T) ^ 280 ≤ sc.ω.Λ) {τ' : ℝ} (hτ : 0 < τ') (h_step_52148 : τ' ≤ sc.τ)
    (h_step_34771 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {y : AuxStruct302 w (∀ α, ZMod (q α))} {ε o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hyR : AuxNs207.AuxNs243 y sc.G sc.G o)
    {yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (h_step_40408 : ∀ P, Eqv (yp P))
    (hy : auxDef_258 sc τ' y yp ε) :
    sc.ω.AuxNs6603 (ε + aux_sym_7357.aux_decl_302 sc 1) fun P =>
      ∀ E : aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (yp P E)) ≤ ε + 4 * o + aux_sym_7357.aux_decl_302 sc 1 := by
  classical
  obtain ⟨Z, aux_sym_5944, -⟩ := aux_lem_9289 ((∀ α, ZMod (q α)) × (∀ α, ZMod (q α))) (Z := fun _ : aux_sym_1797 => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A : aux_sym_1797 → ∀ α, ZMod (q α) := fun o => (Z o).1 with aux_sym_1012
  set X : aux_sym_1797 → ∀ α, ZMod (q α) := fun o => (Z o).2 with h_step_37235
  have h_step_34477 : AuxNs2909 fun o => (A o, X o) := aux_sym_5944
  have hX : AuxNs2909 X := aux_sym_10511 h_step_34477
  have hM := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (MeasureZmodNs36.zmod_dist_le_lem_44 h_step_40408 hy)
    (MeasureFilterNs29.aux_le_lem_4589 hT hΛ hX (y.mean X hX) (y.fix X hX) ho (hyR X hX))
  refine AuxNs26.AuxNs6603.mono sc.ω hM le_rfl ?_
  rintro P h_step_32314 ⟨hg, hr⟩ E hE
  obtain ⟨-, aux_sym_9478, aux_sym_9697, h_step_266, -, h_step_37732, -⟩ := MeasureZmodNs26.zmod_le_lem_26 ((P : ℕ) ^ sc.n) h_step_34477
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P h_step_32314).2
  have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 _
  have h_step_33655 : (0 : ℝ) ≤ sc.Y ^ sc.n := (Nat.cast_nonneg _).trans hm
  have aux_sym_1714 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ τ' := fun α => by
    have aux_sym_2439 : (0 : ℝ) < q α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [div_le_iff₀ aux_sym_2439]
    nlinarith [hq α]
  have h_step_21399 : AuxNs2909 aux_sym_9697 := aux_sym_10511 h_step_266
  have hd := hg X hX aux_sym_9697 h_step_21399 fun α => (h_step_37732 α).trans (aux_sym_1714 α)
  rw [AuxNs1721.aux_eq_lem_15024 (h_step_40408 P) hE h_step_21399]
  have h0 : (w.core P).aux_decl_62 0 = 0 := by
    simpa [aux_sym_4518] using aux_sym_9833.eq_of_finset_lem_235 (w.core P) (∅ : Finset Unit) fun _ => 0
  have hn : aux_sym_2804 (aux_sym_10645 (yp P aux_sym_9697)) = aux_sym_2804 (aux_sym_10645 ((w.core P).aux_decl_62 (yp P aux_sym_9697))) := by
    rw [← aux_sym_9833.aux_eq_lem_5036]
    unfold aux_sym_2804
    rw [← h0, (w.core P).aux_lem_6748.dist_eq]
  rw [hn]
  have hl := AuxNs5947.aux_le_lem_2125 ((w.core P).aux_decl_62 (yp P aux_sym_9697)) (w.A.auxDef_6224 P (y.Y X))
  rw [dist_comm] at hd
  linarith

end aux_sym_10207.aux_sym_142
