module

public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasureGaloisNumberField8
public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Finset.NnrealFinsetListMem
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs4504
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def optionDef_112 {M : ℕ} (aux_sym_4 aux_sym_6050 : ℕ) : Option (Fin M) → ℕ
  | none => aux_sym_4
  | some _ => aux_sym_6050

instance h_step_50372 {M aux_sym_4 aux_sym_6050 : ℕ} [NeZero aux_sym_4] [NeZero aux_sym_6050] :
    ∀ i : Option (Fin M), NeZero (optionDef_112 (M := M) aux_sym_4 aux_sym_6050 i)
  | none => ‹_›
  | some _ => ‹_›

def optionDef_48 {D : Type} {M aux_sym_4 aux_sym_6050 : ℕ} (U : aux_sym_1797 → aux_sym_8728 D aux_sym_4) (T : Fin M → aux_sym_1797 → aux_sym_8728 D aux_sym_6050) :
    ∀ i : Option (Fin M), aux_sym_1797 → aux_sym_8728 D (optionDef_112 aux_sym_4 aux_sym_6050 i)
  | none => U
  | some k => T k

def optionDef_58 (D : Type) (M aux_sym_4 aux_sym_6050 : ℕ) :
    (aux_sym_8728 D aux_sym_4 × (Fin M → aux_sym_8728 D aux_sym_6050)) ≃ ∀ i : Option (Fin M), aux_sym_8728 D (optionDef_112 aux_sym_4 aux_sym_6050 i) where
  toFun p i := match i with
    | none => p.1
    | some k => p.2 k
  invFun c := (c none, fun k => c (some k))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ <;> rfl

def optionDef_103 {M : ℕ} (a b : aux_sym_4209 L) : Option (Fin M) → aux_sym_4209 L
  | none => a
  | some _ => b

theorem dist_le_lem_105 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : aux_sym_1797 → aux_sym_8728 E.w.D F.q,
      AuxNs2909 (fun ω => (X₀ ω, fun k => F.aux_sym_2741 k ω)) →
      aux_sym_270 E.w.toExt E.sc.T F.aux_sym_7479 ∧ aux_sym_270 E.w.toExt E.sc.T (finsetDef_124 F) ∧
        dist (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q X₀ ⊞₂ finsetDef_124 F)) AuxNs423.o ≤ E.A * E.sc.T := by
  intro κ
  obtain ⟨c₁, h₁⟩ := aux_sym_10207.AuxNs1799.log_nnreal_le_lem_2 (L := L) (κ + 1)
  obtain ⟨c₂, h₂⟩ := aux_sym_10207.AuxNs3964.aux_le_lem_6974 (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM X₀ hU => ?_⟩
  classical
  haveI := F.hq
  haveI := F.hq₁
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  obtain ⟨h_step_34073, -⟩ := h₂ E (hE.mono (le_max_right _ _)) F
  have aux_sym_10730 : E.AuxNs2627 F.m F.y F.q₁ := h_step_34073 F.y (by simp) F.q₁ (by simp)
  have fs : E.AuxNs2627 F.m F.s F.q₁ := h_step_34073 F.s (by simp) F.q₁ (by simp)
  have aux_sym_403 : E.AuxNs2627 F.m F.aux_decl_54 F.q := h_step_34073 F.aux_decl_54 (by simp) F.q (by simp)
  let aux_sym_7814 : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (optionDef_112 F.q F.q₁ i) := optionDef_48 X₀ F.aux_sym_2741
  have aux_sym_5952 : AuxNs2909 fun ω i => aux_sym_7814 i ω := by
    have h' := aux_lem_17925 hU (optionDef_58 E.w.D F.M F.q F.q₁)
    convert h' using 2 with ω
    funext i
    rcases i with _ | _ <;> rfl
  have hX' := aux_iff_lem_1763.1 aux_sym_5952
  have h_step_34391 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have hp : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ aux_sym_1266
  have h_step_26855 : (F.M : ℝ) ≤ E.Z ^ (κ + 1) := by rw [pow_succ]; nlinarith
  have hM1 : (F.M : ℝ) + 1 ≤ E.Z ^ (κ + 1) := by rw [pow_succ]; nlinarith
  have h_step_50144 : (Fintype.card Empty : ℝ) ≤ E.Z ^ (κ + 1) := by
    simp only [Fintype.card_empty, Nat.cast_zero]; positivity
  have h0 : ∀ u : Empty → E.w.W.M.F, aux_sym_4518 Finset.univ u = 0 := fun u => by
    rw [Finset.univ_eq_empty]; exact aux_sym_9833.finset_eq_zero_lem_4 u
  have aux_sym_2695 : ∀ a : aux_sym_4209 L, E.AuxNs2627 F.m a F.q₁ →
      aux_sym_270 E.w.toExt E.sc.T (aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 a F.q₁ (F.aux_sym_2741 k)) := by
    intro a ha
    have ht := h₁ E h_step_20940 (ν := Fin F.M) (μ := Empty) F.m (fun _ => a) (fun _ => F.q₁) F.aux_sym_2741 (fun _ => Unit)
      (fun _ _ => ()) (fun _ => 1) (fun _ => 0) (by rw [Fintype.card_fin]; exact h_step_26855) h_step_50144 (fun _ => ha)
      (fun k => hX'.1 (some k)) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    simpa only [one_smul, h0, aux_sym_4274] using ht.1
  have hfo : ∀ i, E.AuxNs2627 F.m (optionDef_103 (M := F.M) F.aux_decl_54 F.s i) (optionDef_112 F.q F.q₁ i) := by
    intro i
    rcases i with _ | _
    · exact aux_sym_403
    · exact fs
  have aux_sym_393 := h₁ E h_step_20940 (ν := Option (Fin F.M)) (μ := Empty) F.m (optionDef_103 F.aux_decl_54 F.s) (optionDef_112 F.q F.q₁) aux_sym_7814
    (fun _ => Unit) (fun _ _ => ()) (fun _ => 1) (fun _ => 0)
    (by rw [Fintype.card_option, Fintype.card_fin]; push_cast; exact hM1) h_step_50144 hfo hX'.1
    (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
  have hx : ∀ i, AuxNs3846 (E.ℛ.aux_sym_3555 (optionDef_103 F.aux_decl_54 F.s i) (optionDef_112 F.q F.q₁ i) (aux_sym_7814 i)) ∧
      aux_sym_34 (aux_sym_7814 i) (E.ℛ.aux_sym_3555 (optionDef_103 F.aux_decl_54 F.s i) (optionDef_112 F.q F.q₁ i) (aux_sym_7814 i)) := by
    intro i
    have hTm : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (optionDef_103 F.aux_decl_54 F.s i) :=
      ⟨(hfo i).1, (hfo i).2.1, E.g, E.aux_sym_7415, E.fld_2971, (hfo i).2.2.2.1⟩
    exact ⟨E.ℛ.aux_sym_3123 (aux_sym_7814 i) hTm (hfo i).2.2.2.2 (hX'.1 i), E.ℛ.fix (aux_sym_7814 i) hTm (hfo i).2.2.2.2 (hX'.1 i)⟩
  haveI : E.w.W.IsDense := E.w.toAuxStruct6.aux_lem_6289
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 hX'.2 hx
  have huniv : (Finset.univ : Finset (Option (Fin F.M))) =
      insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; rcases i with _ | _ <;> simp
  have hsum : aux_sym_4518 Finset.univ (fun i => E.ℛ.aux_sym_3555 (optionDef_103 F.aux_decl_54 F.s i) (optionDef_112 F.q F.q₁ i) (aux_sym_7814 i)) =
      E.ℛ.aux_sym_3555 F.aux_decl_54 F.q X₀ ⊞₂ finsetDef_124 F := by
    rw [huniv, eq_of_finset_lem_289 h_step_11735 (by simp) (fun i _ => hmem i),
      aux_sym_9833.eq_of_finset_lem_402 h_step_11735 _ _ (fun i _ => hmem i)]
    rfl
  have aux_sym_6639 : aux_sym_270 E.w.toExt E.sc.T (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q X₀ ⊞₂ finsetDef_124 F) := by
    rw [← hsum]
    simpa only [one_smul, h0, aux_sym_4274] using aux_sym_393.1
  refine ⟨aux_sym_2695 F.y aux_sym_10730, aux_sym_2695 F.s fs, ?_⟩
  refine le_trans (le_of_eq (E.S.aux_sym_195.dist_eq_lem_21 _)) ?_
  refine (aux_sym_6440.aux_le_lem_2853 E.S.aux_sym_195.aux_sym_1852 _).trans ?_
  rw [aux_eq_lem_14871]
  exact mul_le_mul_of_nonneg_left aux_sym_6639.2 (NNReal.coe_nonneg _)

end aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs4504

end
