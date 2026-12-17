import Proofs.Matrix.MatrixZmodPrime10
import Proofs.WittVector.WittMvpolyPrime22
import Proofs.Measure.MeasurableMeasurePrimeEq9

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_5167.aux_sym_10058 aux_sym_10020
open aux_sym_3844 AuxStruct26 aux_sym_4249.aux_sym_1256

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem eq_of_finset_lem_17 {β : σ} {T : Finset σ} (h : β ∉ T) : aux_sym_4076 (insert β T) = Pi.single β 1 + aux_sym_4076 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [aux_sym_4076, e, h]
  · simp [aux_sym_4076, e]

private theorem eq_of_finset_lem_106 (d : AuxStruct249 ζ κ j E) (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    aux_sym_7006 ζ j E z (aux_sym_4076 (insert β T)) 0 = (d.aux_decl_299 β (z β)).up ⊞₂ aux_sym_7006 ζ j E z (aux_sym_4076 T) 0 := by
  rw [← d.aux_eq_lem_10583, ← d.eq_of_nnreal_lem_356, eq_of_finset_lem_17 h, add_zero]

private theorem eq_of_finset_lem_428 (d : AuxStruct249 ζ κ j E) {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    aux_sym_7006 ζ j E z (aux_sym_4076 T) 0 = aux_sym_7006 ζ j E z' (aux_sym_4076 T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.aux_sym_35 z fun _ => le_rfl).trans (d.aux_sym_35 z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [eq_of_finset_lem_106 d z hβ, eq_of_finset_lem_106 d z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem aux_lem_6480 (d : AuxStruct249 ζ κ j E) (β β' : σ) (h : β ≠ β') (w w') :
    (d.aux_decl_299 β w).AuxNs5301 (d.aux_decl_299 β' w').up ∧ (d.aux_decl_299 β w).AuxNs5301 (d.aux_decl_299 β' w').aux_sym_9054 := d.aux_lem_31114 h w w'

section Product
variable {d : AuxStruct249 ζ κ j E} {D : ℕ} {c : ℝ} (u : ∀ β, AuxNs6210 (d.aux_decl_299 β) D c)

private def auxDef_11390 (ξ : aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) : (aux_sym_340 W.M)ˣ :=
  auxDef_10978 (aux_lem_6480 d) (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem aux_eq_lem_7381 (ξ : aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) :
    (auxDef_11390 u ξ).1 = finsetProdDef_26 fun β => ((u β).U (ξ β)).1 := rfl

private theorem aux_eq_lem_8195 (ξ : aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) :
    (auxDef_11390 u ξ)⁻¹.1 = finsetProdDef_26 fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem aux_eq_lem_16366 : auxDef_11390 u 0 = 1 :=
  Units.ext (by simp only [aux_eq_lem_7381, Pi.zero_apply, AuxNs6210.U_zero]; exact aux_eq_lem_4355)

private theorem of_witt_lem_15 {f : σ → WittVector p (aux_sym_7328 p) → aux_sym_340 W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → aux_sym_340 W.M}
    (hf : ∀ β ξ, Over (d.aux_decl_299 β) (f β ξ)) (aux_sym_8744 : ∀ β, AuxNs427 (d.aux_decl_299 β 0) D (f β) (co β)) :
    d.aux_sym_3431.auxDef_4079 D fun ξ => finsetProdDef_26 fun β => f β (ξ β) := fun k k' => by
  have cell := d.aux_sym_3431.aux_eq_lem_315 d.aux_lem_23672.fld_1700 d.aux_lem_23672.fld_417 D
  have pr : ∀ (k : σ → ℤ) β, Over (d.aux_decl_299 β) ((d.aux_decl_299 β 0).aux_sym_297 p D (k β)) := fun _ _ => .aux_sym_262 0 _
  obtain ⟨x, wt, val⟩ := sum_prod_mem_of_list_lem (fun β => (aux_sym_8744 β).mem_of_witt_lem_7 (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, aux_eq_lem_572 (aux_lem_6480 d) (pr k') fun β => hf β _,
      aux_eq_lem_572 (aux_lem_6480 d) (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem aux_lem_16793 {S : W.M.Sub Unit} (h : ∀ β w, (d.aux_decl_299 β w).AuxNs6352 S)
    (ξ : aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) : Stab (auxDef_11390 u ξ).1 S :=
  prod_of_list_lem_6 (fun β => (u β).of_witt_lem_50 _ (h β)) _

private theorem of_measurable_lem_6 (ξ : aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (auxDef_11390 u ξ).1 (d.aux_sym_3431.e (aux_sym_4028 ⁻¹' F)) :=
  d.aux_sym_3431.of_measurable_lem_22 (measurable_lem_27 hF) (aux_lem_16793 u (fun β w => d.of_measurable_zmod_lem_9 β w hF) ξ)
    (aux_lem_16793 u (fun β w => d.of_measurable_zmod_lem_9 β w hF.compl) ξ)

private theorem aux_le_lem_6967 (ξ : aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).linearMapDef_4 (auxDef_11390 u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.aux_lem_23672.fld_1129, ← d.aux_eq_lem_9261 0]
  exact aux_eq_lem_8229 (aux_lem_16793 u (fun β' w => d.aux_lem_1993 β' w 0 rfl a) ξ) (aux_eq_lem_3998 _ _).ge

variable (hc : 0 ≤ c)
include hc

private theorem card_lem_53 (ξ ε : aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) (β : σ) :
    AuxNs4561 ((auxDef_11390 u ε)⁻¹ * (auxDef_11390 u ξ)⁻¹ * auxDef_11390 u (ξ + ε)).1 (d.aux_decl_299 β 0).up (d.aux_decl_299 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) β, Over (d.aux_decl_299 β) ((u β).U (ξ β))⁻¹.1 :=
    fun ξ β => ((u β).over _).aux_decl_130
  rw [Units.val_mul, Units.val_mul, aux_eq_lem_8195, aux_eq_lem_8195, aux_eq_lem_7381,
    aux_eq_lem_572 (aux_lem_6480 d) (inv ε) (inv ξ),
    aux_eq_lem_572 (aux_lem_6480 d) (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine prod_of_list_lem_8 (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (aux_iff_lem_300.1 ((u β').aux_sym_7843 (ξ β') (ε β'))).1
  · have aux_sym_4773 := fun a w => (d.aux_lem_31114 h w 0).1 a
    refine (AuxNs4561.aux_lem_16479 fun a => ?_).mono (by positivity)
    exact (((u β').aux_lem_29574 _ (aux_sym_4773 a)).mul ((u β').aux_lem_29574 _ (aux_sym_4773 a))).mul ((u β').of_witt_lem_50 _ (aux_sym_4773 a))

private theorem of_finset_lem_198 {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : AuxNs4561 ((u β).U (z' β)).1 (aux_sym_7006 ζ j E z (aux_sym_4076 T) 0) (aux_sym_7006 ζ j E z' (aux_sym_4076 T) 0) (c / (p : ℝ) ^ D) := by
  have aux_sym_5108 : ∀ T : Finset σ, β ∉ T → AuxNs4561 ((u β).U (z' β)).1 (aux_sym_7006 ζ j E z (aux_sym_4076 T) 0) (aux_sym_7006 ζ j E z' (aux_sym_4076 T) 0) 0 :=
    fun T hT => by
    rw [eq_of_finset_lem_428 d (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .aux_lem_16479 fun a => (u β).of_witt_lem_50 _ fun w => d.aux_lem_1993 β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, eq_of_finset_lem_106 d z (T.notMem_erase β), eq_of_finset_lem_106 d z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (aux_iff_lem_300.1 ((u β).pt (z' β))).1.box (aux_sym_5108 _ (T.notMem_erase β))
  · exact (aux_sym_5108 T hβ).mono (by positivity)

private theorem prod_mem_of_finset_list_lem (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    AuxNs4561 (l.map fun β => ((u β).U (z β)).1).prod (aux_sym_7006 ζ j E 0 (aux_sym_4076 T) 0)
      (aux_sym_7006 ζ j E (fun β => if β ∈ l then z β else 0) (aux_sym_4076 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using AuxNs4561.aux_lem_16479 fun a => Stab.aux_sym_62 ((aux_sym_7006 ζ j E 0 (aux_sym_4076 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := of_finset_lem_198 u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem card_of_finset_lem (z : σ → ℤ) (T : Finset σ) :
    AuxNs4561 (auxDef_11390 u (aux_sym_9450.wittDef_21 p (aux_sym_7328 p) z)).1 (aux_sym_7006 ζ j E 0 (aux_sym_4076 T) 0)
      (aux_sym_7006 ζ j E z (aux_sym_4076 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := prod_mem_of_finset_list_lem u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all

end Product

theorem aux_lem_10025 : zmodPrimeCardDef := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have const : ((Fintype.card σ * c : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * ((c : ℝ) / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := auxDef_11390 u
            zero := aux_eq_lem_16366 u
            poly := of_witt_lem_15 (fun β => (u β).over) fun β => (u β).aux_sym_6678
            fld_1833 := of_witt_lem_15 (fun β ξ => ((u β).over ξ).aux_decl_130) fun β => (u β).fld_840
            measurable_fld := fun ξ _ => of_measurable_lem_6 u ξ
            fld_968 := aux_le_lem_6967 u
            aux_sym_7843 := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ card_of_finset_lem u hc z T a }, fun ξ => aux_eq_lem_7381 u ξ⟩
  rw [const]
  exact (congrArg _ (d.aux_lem_23672.fld_1700 β a)).trans_le
    ((card_lem_53 u hc ξ ε β a).trans_eq (d.aux_lem_23672.fld_1700 β _).symm)

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
