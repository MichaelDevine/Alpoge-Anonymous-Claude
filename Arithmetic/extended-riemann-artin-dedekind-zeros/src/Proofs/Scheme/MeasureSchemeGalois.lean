module

public import Proofs.Measure.MeasureGaloisNumberField218
public import Proofs.Scheme.MeasureSchemeGaloisEq
public import Proofs.Measure.MeasureGaloisNumberField40
public import Proofs.Measure.MeasurableMeasureGalois7
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Measure.MeasureGaloisNumberField42

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs5206
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_lem_30372 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {Γ : Type} (Z : aux_sym_1797 → Γ) : aux_sym_34 Z (0 : w.W.M.F) :=
  fun g _ => aux_sym_9332 g

private theorem aux_lem_29749 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) : AuxNs3846 (0 : w.W.M.F) :=
  aux_sym_9833.Field.AuxNs305.MeasureGaloisNs192.aux_sym_610 w

private theorem aux_eq_zero_lem_80 {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} (x : w.W.M.F) : aux_sym_6129 (0 : w.W.M.F) x = 0 := by
  simp [aux_sym_6129, aux_sym_2804, dist_comm]

theorem aux_le_lem_496 (hH : AuxNs305.expNnrealDef_4 L) : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    |aux_sym_6129 F.B (aux_sym_4646 F 0) - aux_sym_10827 F.m' (E.aux_sym_8338 F.v) (F.e 0)| ≤ E.sc.e * E.sc.T ^ 2 := by
  classical
  refine ⟨2, fun E h_step_1921 F => ?_⟩
  have aux_sym_514 : 2 ≤ E.aux_sym_2847 := h_step_1921.1
  have hc : 1 ≤ E.aux_sym_2847 := le_trans (by norm_num) aux_sym_514
  have hm' : 1 ≤ F.m' := le_trans F.fld_1701 F.aux_sym_2600
  have h_step_23016 : aux_sym_4209.aux_sym_7508 E.g F.m' (E.aux_sym_8338 F.v) := fun τ => by
    obtain ⟨h1, h2, h3⟩ := F.aux_sym_10919.2.2.2.1 τ
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun k hk => h1.2.2.2 k (le_trans F.aux_sym_2600 hk)⟩, h2, h3⟩
  have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m' (E.aux_sym_8338 F.v) :=
    ⟨hm', F.fld_2649, E.g, E.aux_sym_7415, E.fld_2971, h_step_23016⟩
  have hte : ∀ j, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m' (F.e j) := fun j =>
    ⟨hm', F.fld_2649, E.g, E.aux_sym_7415, E.fld_2971, AuxNs1879.aux_lem_20776 F j⟩
  have aux_sym_2439 : aux_sym_7570 E.w E.sc F.m' (F.S.N 0) := F.adm 0 (Nat.zero_le _)
  have h_step_54353 : AuxNs2909 (F.X.X 0) := by
    have h := F.X.aux_lem_18355 0 (Nat.zero_le _)
    have h1 := ((aux_sym_3104.1 h).2.1)
    have h2 := (aux_sym_3104.1 h1).1
    exact (aux_iff_lem_1763 (E := fun (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)))).1 h2 |>.1 ⟨0, by omega⟩
  have key : aux_sym_6129 F.B (aux_sym_4646 F 0) = aux_sym_6129 F.B (E.ℛ.aux_sym_3555 (F.e 0) (F.S.N 0) (F.X.X 0)) := by
    rcases Nat.eq_zero_or_pos F.r with hr | hr
    · have hS : F.S.r = 0 := F.r_eq.trans hr
      have h_step_14397 : aux_sym_4646 F 0 = 0 := by
        have : IsEmpty (Fin F.S.r) := by rw [hS]; infer_instance
        simp [aux_sym_4646, AuxNs3964.finsetDef_88, Finset.univ_eq_empty, aux_sym_4518]
      have he : F.e 0 = 0 := AuxNs1879.aux_eq_zero_lem_27 F (by omega)
      rw [h_step_14397, he, E.ℛ.zero]
    · rw [AuxNs1879.aux_lem_23003 F (k := 0) (aux_sym_2730 := 0) hr (Or.inl rfl)]
      set aux_sym_10491 : ∀ α : Option (AuxNs1879.Spec 0 F.S.r ⊕ Unit), aux_sym_1797 → aux_sym_8728 E.w.D (F.S.N (AuxNs1879.aux_sym_233 0 F.S.r α)) :=
        fun α => AuxNs1879.aux_sym_5721 F 0 (AuxNs1879.aux_sym_233 0 F.S.r α) with h_step_35875
      have aux_sym_5952 : AuxNs2909 (fun o α => aux_sym_10491 α o) := by
        have h3 := AuxNs1879.aux_lem_2022 F hr
        have hp := aux_sym_3104.1 h3
        have hN := AuxNs1879.aux_lem_33406 F hr
        have hind := hp.2.2.mono (Y' := fun ω (γ : AuxNs1879.Spec 0 F.S.r ⊕ Unit) => AuxNs1879.aux_sym_5124 F 0 γ ω)
          (aux_sym_1069.aux_lem_22342 _) (by
          intro ω ω' h
          have h1 : AuxNs1879.T₀ F 0 ω = AuxNs1879.T₀ F 0 ω' := congrArg Prod.fst h
          have h2 : F.X.X (0 + 1) ω = F.X.X (0 + 1) ω' := congrArg Prod.snd h
          funext γ
          beta_reduce
          rcases γ with (i | i) | ⟨⟩
          · exact i.elim0
          · rw [AuxNs1879.aux_eq_lem_8209]
            exact congrFun (congrArg Prod.snd h1) i
          · rw [AuxNs1879.aux_eq_lem_3636]
            exact h2)
        have h_step_16059 := aux_sym_3104.2 ⟨hp.1, hN, hind⟩
        have h := aux_sym_1069.aux_lem_17925 h_step_16059
          (Equiv.piOptionEquivProd (β := fun α => aux_sym_8728 E.w.D (F.S.N (AuxNs1879.aux_sym_233 0 F.S.r α)))).symm
        convert h using 2 with ω
        funext α
        cases α with
        | none =>
          simp only [h_step_35875, AuxNs1879.aux_sym_5721, AuxNs1879.aux_sym_233]
          rfl
        | some γ => rfl
      have hU : ∀ α, AuxNs2909 (aux_sym_10491 α) := fun α => ((aux_iff_lem_1763 (E := aux_sym_10491)).1 aux_sym_5952).1 α
      have hadm : ∀ α, aux_sym_7570 E.w E.sc F.m' (F.S.N (AuxNs1879.aux_sym_233 0 F.S.r α)) := fun α =>
        F.adm _ (AuxNs1879.aux_le_lem_6615 F hr α)
      set y : ∀ α : Option (AuxNs1879.Spec 0 F.S.r ⊕ Unit), E.w.W.M.F := fun α =>
        E.ℛ.aux_sym_3555 (F.e (AuxNs1879.aux_sym_233 0 F.S.r α)) (F.S.N (AuxNs1879.aux_sym_233 0 F.S.r α)) (aux_sym_10491 α) with hy
      set y' : ∀ α : Option (AuxNs1879.Spec 0 F.S.r ⊕ Unit), E.w.W.M.F := fun α =>
        if α = none then F.B else 0 with hy'
      have h_step_42855 : aux_sym_10491 none = F.X.X 0 := by simp [h_step_35875, AuxNs1879.aux_sym_5721, AuxNs1879.aux_sym_233]
      have hB : F.B = aux_sym_4518 Finset.univ y' := by
        rw [aux_sym_9833.eq_of_finset_lem_228 Finset.univ y' (j := none) (Finset.mem_univ _)]
        · simp [hy']
        · intro i _ hi; simp [hy', hi]
      have h_step_18367 : ∀ α, AuxNs3846 (y α) := fun α => E.ℛ.aux_sym_3123 (aux_sym_10491 α) (hte _) (hadm α) (hU α)
      have aux_sym_8175 : ∀ α, aux_sym_34 (aux_sym_10491 α) (y α) := fun α => E.ℛ.fix (aux_sym_10491 α) (hte _) (hadm α) (hU α)
      have hBN : AuxNs3846 F.B := E.ℛ.aux_sym_3123 (F.X.X 0) aux_sym_7163 aux_sym_2439 h_step_54353
      have aux_sym_9408 : aux_sym_34 (aux_sym_10491 none) F.B := by rw [h_step_42855]; exact E.ℛ.fix (F.X.X 0) aux_sym_7163 aux_sym_2439 h_step_54353
      have h_step_2600 : ∀ α, AuxNs3846 (y' α) := fun α => by
        by_cases h : α = none
        · simp only [hy', h, if_true]; exact hBN
        · simp only [hy', h, if_false]; exact aux_lem_29749 E.w
      have h_step_48462 : ∀ α, aux_sym_34 (aux_sym_10491 α) (y' α) := fun α => by
        by_cases h : α = none
        · subst h; simp only [hy', if_true]; exact aux_sym_9408
        · simp only [hy', h, if_false]; exact aux_lem_30372 E.w _
      have hsum := aux_sym_10207.AuxNs205.sum_eq_lem_800 aux_sym_5952 y' y h_step_2600 h_step_18367 h_step_48462 aux_sym_8175
      have h_step_9604 : (aux_sym_4518 Finset.univ fun α : Option (AuxNs1879.Spec 0 F.S.r ⊕ Unit) =>
          E.ℛ.aux_sym_3555 (F.e (AuxNs1879.aux_sym_233 0 F.S.r α)) (F.S.N (AuxNs1879.aux_sym_233 0 F.S.r α))
            (AuxNs1879.aux_sym_5721 F 0 (AuxNs1879.aux_sym_233 0 F.S.r α))) = aux_sym_4518 Finset.univ y := rfl
      rw [h_step_9604]
      conv_lhs => rw [hB]
      rw [hsum, Fintype.sum_option]
      have h_step_12352 : ∑ a : AuxNs1879.Spec 0 F.S.r ⊕ Unit, aux_sym_6129 (y' (some a)) (y (some a)) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        simp only [hy', Option.some_ne_none, if_false]
        exact aux_eq_zero_lem_80 _
      rw [h_step_12352, add_zero]
      simp only [hy', if_true, hy]
      rw [h_step_42855]
      rfl
  rw [key]
  exact aux_sym_10207.AuxNs205.aux_le_lem_1925 (R := E.ℛ) hc aux_sym_514 aux_sym_7163 (hte 0) aux_sym_2439 h_step_54353

end aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs5206

end
