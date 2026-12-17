module

public import Proofs.Measure.MeasurableMeasureSubmodule7
public import Proofs.Measure.MeasurableMeasureSubalgebra
public import Proofs.Measure.MeasureZmodPrimeNonempty7
import Proofs.WittVector.WittMvpolyPrime22
import Proofs.Measure.MeasurableMeasurePrimeEq9

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem eq_of_finset_lem_17 {β : σ} {T : Finset σ} (h : β ∉ T) :
    aux_sym_4076 (insert β T) = Pi.single β 1 + aux_sym_4076 T := by
  funext x
  by_cases e : x = β <;> simp [aux_sym_4076, e, h]
namespace AuxStruct249
variable (d : AuxStruct249 ζ κ j E)

private theorem eq_of_finset_lem_106 (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    aux_sym_7006 ζ j E z (aux_sym_4076 (insert β T)) 0 = (d.aux_decl_299 β (z β)).up ⊞₂ aux_sym_7006 ζ j E z (aux_sym_4076 T) 0 := by
  rw [eq_of_finset_lem_17 h, ← d.aux_eq_lem_10583 z β, ← d.eq_of_nnreal_lem_356, add_zero]
include d in
private theorem eq_of_finset_lem_428 {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    aux_sym_7006 ζ j E z (aux_sym_4076 T) 0 = aux_sym_7006 ζ j E z' (aux_sym_4076 T) 0 := by
  induction T using Finset.induction_on with
  | empty =>
    rw [d.aux_sym_35 z, d.aux_sym_35 z'] <;> intro <;> simp [aux_sym_4076]
  | @insert β T hβ ih =>
    rw [d.eq_of_finset_lem_106 z hβ, d.eq_of_finset_lem_106 z' hβ, h β (Finset.mem_insert_self β T),
      ih fun γ hγ => h γ (Finset.mem_insert_of_mem hγ)]
private theorem aux_decl_445 (β β' : σ) (h : β ≠ β') (w w') :
    (d.aux_decl_299 β w).AuxNs5301 (d.aux_decl_299 β' w').up ∧ (d.aux_decl_299 β w).AuxNs5301 (d.aux_decl_299 β' w').aux_sym_9054 :=
  d.aux_lem_31114 h w w'
variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, AuxNs6210 (d.aux_decl_299 β) D c)

private def aux_sym_5440 (ξ : AuxNs4096.aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) : (aux_sym_340 W.M)ˣ :=
  auxDef_10978 d.aux_decl_445 (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem aux_eq_lem_11647 (ξ : AuxNs4096.aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) :
    (aux_sym_5440 u ξ).1 = finsetProdDef_26 fun β => ((u β).U (ξ β)).1 := rfl
private theorem aux_eq_lem_9161 (ξ : AuxNs4096.aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) :
    (aux_sym_5440 u ξ)⁻¹.1 = finsetProdDef_26 fun β => ((u β).U (ξ β))⁻¹.1 := rfl
private theorem aux_eq_lem_4987 : aux_sym_5440 u 0 = 1 :=
  Units.ext (by simp [aux_eq_lem_11647, AuxNs6210.U_zero, aux_eq_lem_4355])
private theorem of_witt_lem_15 {f : σ → WittVector p (aux_sym_7328 p) → aux_sym_340 W.M}
    {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → aux_sym_340 W.M}
    (hf : ∀ β ξ, Over (d.aux_decl_299 β) (f β ξ)) (aux_sym_8744 : ∀ β, AuxNs427 (d.aux_decl_299 β 0) D (f β) (co β)) :
    d.aux_sym_3431.auxDef_4079 D fun ξ => finsetProdDef_26 fun β => f β (ξ β) := by
  intro k k'
  obtain ⟨co, hw, hF⟩ := sum_prod_mem_of_list_lem
    (fun β => (aux_sym_8744 β).mem_of_witt_lem_7 (k' β) (k β)) Finset.univ.toList
  refine ⟨co, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [hw I hI β, Finset.sum_map_toList]
    simp [Finset.univ_sum_single]
  have aux_sym_7136 : ∀ β (i : ℤ), Over (d.aux_decl_299 β) ((d.aux_decl_299 β 0).aux_sym_297 p D i) := fun _ _ => Over.aux_sym_262 0 _
  have el := d.aux_sym_3431.aux_eq_lem_315 d.aux_lem_23672.fld_1700 d.aux_lem_23672.fld_417 D
  rw [el, el,
    aux_eq_lem_572 d.aux_decl_445 (fun β => aux_sym_7136 β (k' β)) (fun β => hf β (ξ β)),
    aux_eq_lem_572 d.aux_decl_445 (fun β => (aux_sym_7136 β (k' β)).mul (hf β (ξ β))) (fun β => aux_sym_7136 β (k β))]
  exact hF ξ
private theorem aux_lem_17619 {S : W.M.Sub Unit} (h : ∀ β w, (d.aux_decl_299 β w).AuxNs6352 S)
    (ξ : AuxNs4096.aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) : Stab (aux_sym_5440 u ξ).1 S :=
  prod_of_list_lem_6 (fun β => (u β).of_witt_lem_50 (ξ β) (h β)) _
private theorem of_measurable_lem_10 (ξ : AuxNs4096.aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) {F : Set (σ → ℝ)}
    (hF : MeasurableSet F) : Commute (aux_sym_5440 u ξ).1 (d.aux_sym_3431.e (aux_sym_4028 ⁻¹' F)) :=
  d.aux_sym_3431.of_measurable_lem_22 (measurable_lem_27 hF) (aux_lem_17619 u (fun β w => d.of_measurable_zmod_lem_9 β w hF) ξ)
    (aux_lem_17619 u (fun β w => d.of_measurable_zmod_lem_9 β w hF.compl) ξ)
private theorem aux_le_lem_6040 (ξ : AuxNs4096.aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).linearMapDef_4 (aux_sym_5440 u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  have k : ∀ β' w, (d.aux_decl_299 β' w).AuxNs5301 (d.aux_decl_272 β).up := fun β' w =>
    d.aux_eq_lem_9261 0 β ▸ d.aux_lem_1993 β' w 0 (s := 0) rfl
  rw [d.aux_lem_23672.fld_1129]
  exact congrArg (·.step a) (aux_eq_lem_16080 (u := aux_sym_5440 u ξ) (x := (d.aux_decl_272 β).up) fun a' =>
    aux_lem_17619 u (fun β' w => k β' w a') ξ)
variable (hc : 0 ≤ c)
include hc

private theorem card_lem_93 (ξ ε : AuxNs4096.aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) (β : σ) :
    AuxNs4561 ((aux_sym_5440 u ε)⁻¹ * (aux_sym_5440 u ξ)⁻¹ * aux_sym_5440 u (ξ + ε)).1 (d.aux_decl_299 β 0).up (d.aux_decl_299 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have aux_sym_7136 := fun β ξ => (u β).over ξ
  rw [Units.val_mul, Units.val_mul, aux_eq_lem_9161, aux_eq_lem_9161, aux_eq_lem_11647,
    aux_eq_lem_572 d.aux_decl_445 (fun β => (aux_sym_7136 β _).aux_decl_130) (fun β => (aux_sym_7136 β _).aux_decl_130),
    aux_eq_lem_572 d.aux_decl_445 (fun β => ((aux_sym_7136 β _).aux_decl_130).mul (aux_sym_7136 β _).aux_decl_130) (fun β => aux_sym_7136 β _)]
  refine (prod_of_list_lem_8 (c := c / (p : ℝ) ^ D) (fun β' => ?_) Finset.univ.toList).mono (by simp)
  by_cases hb : β' = β
  · subst hb
    exact (aux_iff_lem_300.1 ((u β').aux_sym_7843 (ξ β') (ε β'))).1
  refine (AuxNs4561.aux_lem_16479 fun a => ?_).mono (div_nonneg hc (by positivity))
  have s := ((u β').aux_sym_472 _ fun z => (d.aux_decl_445 β' β hb z 0).1 a).1
  exact ((s _).2.mul (s _).2).mul (s _).1
private theorem of_finset_lem_198 {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0)
    (off : ∀ β', β' ≠ β → z' β' = z β') (T : Finset σ) :
    AuxNs4561 ((u β).U (z' β)).1 (aux_sym_7006 ζ j E z (aux_sym_4076 T) 0) (aux_sym_7006 ζ j E z' (aux_sym_4076 T) 0)
      (c / (p : ℝ) ^ D) := by
  have fix := fun T (hT : β ∉ T) => AuxNs4561.aux_lem_16479 fun a =>
    (u β).of_witt_lem_50 (z' β) fun w => d.aux_lem_1993 β w z (s := aux_sym_4076 T) (t := 0) (if_neg hT) a
  by_cases hT : β ∈ T
  · rw [← Finset.insert_erase hT, d.eq_of_finset_lem_106 z (Finset.notMem_erase β T),
      d.eq_of_finset_lem_106 z' (Finset.notMem_erase β T),
      eq_of_finset_lem_428 d (T := T.erase β) fun γ hγ => off γ (Finset.ne_of_mem_erase hγ), h₀, Int.cast_zero]
    exact ((aux_iff_lem_300.1 ((u β).pt (z' β))).1.box (fix _ (Finset.notMem_erase β T))).mono
      (add_zero _).le
  rw [← eq_of_finset_lem_428 d fun γ hγ => (off γ fun e => hT (e ▸ hγ)).symm]
  exact (fix T hT).mono (div_nonneg hc (by positivity))
private theorem prod_mem_of_finset_list_lem (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    AuxNs4561 (l.map fun β => ((u β).U (z β)).1).prod (aux_sym_7006 ζ j E 0 (aux_sym_4076 T) 0)
      (aux_sym_7006 ζ j E (fun β => if β ∈ l then z β else 0) (aux_sym_4076 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil =>
    rw [show (fun β : σ => if β ∈ ([] : List σ) then z β else 0) = 0 by funext; simp]
    simpa using AuxNs4561.aux_lem_16479 fun a => Stab.aux_sym_62 ((aux_sym_7006 ζ j E 0 (aux_sym_4076 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have := (of_finset_lem_198 u hc (z := fun γ => if γ ∈ l then z γ else 0)
      (z' := fun γ => if γ ∈ β :: l then z γ else 0) (if_neg hβ)
      (fun γ hγ => by simp [hγ]) T).mul (ih hl)
    simpa [add_one_mul, add_comm] using this
private theorem card_of_finset_lem_9 (z : σ → ℤ) (T : Finset σ) :
    AuxNs4561 (aux_sym_5440 u (AuxNs4096.aux_sym_9450.wittDef_21 p (aux_sym_7328 p) z)).1 (aux_sym_7006 ζ j E 0 (aux_sym_4076 T) 0)
      (aux_sym_7006 ζ j E z (aux_sym_4076 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have := prod_mem_of_finset_list_lem u hc z T (Finset.nodup_toList Finset.univ)
  simp at this
  exact this
end AuxStruct249

theorem AuxStruct249.eventually_filter_exists_lem_4 (d : AuxStruct249 ζ κ j E) (hp : p ≠ 2) :
    ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (AuxNs4275 d.aux_sym_3431 D c) := by
  choose c hc using fun β => eventually_filter_exists_lem_5 hp (d.b.X β) (d.b.aux_sym_6360 β)
  obtain ⟨C, hC⟩ := Finite.exists_le fun β => ⌈c β⌉₊
  refine ⟨Fintype.card σ * C, ?_⟩
  filter_upwards [Filter.eventually_all.2 hc] with D hD
  let u β : AuxNs6210 (d.aux_decl_299 β) D C := (hD β).some.mono ((Nat.le_ceil _).trans (Nat.cast_le.2 (hC β)))
  exact ⟨{
    U := AuxStruct249.aux_sym_5440 u
    zero := AuxStruct249.aux_eq_lem_4987 u
    poly := AuxStruct249.of_witt_lem_15 (fun β => (u β).over)
      fun β => (u β).aux_sym_6678
    fld_1833 := AuxStruct249.of_witt_lem_15 (fun β ξ => ((u β).over ξ).aux_decl_130) fun β => (u β).fld_840
    measurable_fld := fun ξ _ hF => AuxStruct249.of_measurable_lem_10 u ξ hF
    fld_968 := AuxStruct249.aux_le_lem_6040 u
    aux_sym_7843 := fun ξ ε β a => by
      rw [show d.aux_sym_3431.C = d.C from rfl, d.aux_lem_23672.fld_1700, d.aux_lem_23672.fld_1700]
      exact (AuxStruct249.card_lem_93 u C.cast_nonneg ξ ε β).mono (by rw [Nat.cast_mul, mul_div_assoc]) a
    pt := fun z T a => (AuxStruct249.card_of_finset_lem_9 u C.cast_nonneg z T).mono
      (by rw [Nat.cast_mul, mul_div_assoc]) a }⟩
end aux_sym_4249.AuxNs4096.AuxNs5507
