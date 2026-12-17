module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureDistSqrt3
public import Proofs.Finset.NnrealFinsetListMem
public import Proofs.Measure.MeasureZmodNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

variable {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ}

theorem aux_eq_lem_11172 {Γ : Fin N × σ → Type} [∀ p, Fintype (Γ p)] (G : ∀ p, AuxStruct302 w (Γ p))
    (Z : aux_sym_1797 → ∀ p, Γ p) (aux_sym_5944 : AuxNs2909 Z) :
    (AuxStruct302.aux_decl_151 G).Y Z = (AuxStruct302.aux_decl_151 fun i : Fin N => AuxStruct302.aux_decl_151 fun α : σ => G (i, α)).Y fun o i α => Z o (i, α) := by
  obtain ⟨hU, hI⟩ := (aux_iff_lem_1763 (E := fun p o => Z o p)).mp aux_sym_5944
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 hI (x := fun p => (G p).Y fun o => Z o p)
    fun p => ⟨aux_lem_25551 w.A.prod ((G p).mean _ (hU p)), (G p).fix _ (hU p)⟩
  show aux_sym_4518 Finset.univ (fun p => (G p).Y fun o => Z o p) =
    aux_sym_4518 Finset.univ fun i => aux_sym_4518 Finset.univ fun α => (G (i, α)).Y fun o => Z o (i, α)
  have hswap := finset_eq_lem_154 hK (fun p => (G p).Y fun o => Z o p) hmem
    (Prod.swap : σ × Fin N → Fin N × σ) Finset.univ fun i _ j _ h => Prod.swap_injective h
  rw [Finset.image_univ_of_surjective Prod.swap_surjective] at hswap
  exact hswap.symm.trans (finset_eq_lem_45 hK (fun k : σ × Fin N => (G k.swap).Y fun o => Z o k.swap)
    fun k => hmem _)

theorem sqrt_sum_eq_lem_3 (N c : ℕ) {e : ℝ} (h0 : 0 ≤ e * Real.sqrt c) :
    Real.sqrt (∑ _i : Fin N, (e * Real.sqrt c) ^ 2) = e * Real.sqrt ((N * c : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq h0, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

theorem of_nnreal_lem_45 {sc : AuxStruct286} {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : AuxStruct302 w (Box q)}
    {lo U δ : ℝ} (hN1 : 1 ≤ N) (hA : aux_sym_7357.AuxNs6750 sc p y lo U δ) :
    aux_sym_7357.AuxNs6750 sc (fun r : Fin N × σ => p r.2) (auxDef_7160 N y) lo U δ := by
  intro Q _ hQ h_step_42729 J
  have h_step_32987 : (Fintype.card (Fin N × σ) : ℝ) = ((N * Fintype.card σ : ℕ) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hi : ∀ i : Fin N, Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J (i, α)).toAuxStruct96.toAuxStruct302) y
      (δ * Real.sqrt (Fintype.card σ)) := fun i =>
    hA (fun α => Q (i, α)) (fun α => hQ (i, α)) (fun α => h_step_42729 (i, α)) fun α => J (i, α)
  have hpi := MeasureDistNs16.sqrt_sum_lem_2 hi
  refine ⟨fun d => (Equiv.addRight fun r => ((d r).val : ZMod (Q r))).bijective, ?_⟩
  intro A X h_step_34477
  let e : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      ((∀ i : Fin N, ∀ α : σ, ZMod (Q (i, α))) × (Fin N → Box q)) :=
    { toFun := fun V => (fun i α => V.1 (i, α), fun i α => V.2 (i, α))
      invFun := fun W => (fun r => W.1 r.1 r.2, fun r => W.2 r.1 r.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      (∀ i : Fin N, (∀ α : σ, ZMod (Q (i, α))) × Box q) :=
    { toFun := fun V i => (fun α => V.1 (i, α), fun α => V.2 (i, α))
      invFun := fun W => (fun r => (W r.1).1 r.2, fun r => (W r.1).2 r.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) :=
    { toFun := fun V => (V.1 + fun r => ((V.2 r).val : ZMod (Q r)), V.2)
      invFun := fun V => (V.1 - fun r => ((V.2 r).val : ZMod (Q r)), V.2)
      left_inv := fun V => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun V => Prod.ext (sub_add_cancel _ _) rfl }
  have h_step_1139 : AuxNs2909 A := aux_sym_9113 (E := A) (E' := X) h_step_34477
  have hact : AuxNs2909 fun o => zmodDef_292 (A o) (X o) := aux_sym_9113 (E' := X) (aux_lem_17925 h_step_34477 g)
  have h_step_21305 := ((aux_iff_lem_1763 (E := fun i o => ((fun α => A o (i, α)), fun α => X o (i, α)))).mp
    (aux_lem_17925 h_step_34477 e₂)).1 ⟨0, hN1⟩
  have h0 : 0 ≤ δ * Real.sqrt (Fintype.card σ) := dist_nonneg.trans ((hi ⟨0, hN1⟩).2 _ _ h_step_21305)
  have key := hpi.2 (fun o i α => A o (i, α)) (fun o => auxDef_2077 N (X o)) (aux_lem_17925 h_step_34477 e)
  rw [aux_eq_lem_11172 _ A h_step_1139, aux_eq_lem_11172 _ (fun o => zmodDef_292 (A o) (X o)) hact]
  exact key.trans_eq ((sqrt_sum_eq_lem_3 N _ h0).trans (by rw [h_step_32987]))

end aux_sym_10207.AuxNs200.AuxNs5531
