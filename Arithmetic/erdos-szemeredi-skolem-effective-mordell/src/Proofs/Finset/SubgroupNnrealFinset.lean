module

public import Proofs.Measure.MeasureFilterDistEqZero

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6234
open aux_sym_10020 AuxNs355
variable {Γ Δ Θ : Type}

theorem aux_lem_22342 (Z : aux_sym_1797 → Γ) : auxDef_10189 Z Z := fun _ _ e => e
theorem aux_sym_10186 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z (aux_sym_352 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem aux_sym_2975 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z' (aux_sym_352 Z Z') := fun _ _ e => congrArg Prod.snd e
theorem aux_lem_24822 (f : Γ → Δ) (Z : aux_sym_1797 → Γ) : auxDef_10189 (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem aux_lem_16236 {Z : aux_sym_1797 → Γ} {Y : aux_sym_1797 → Δ} {Y' : aux_sym_1797 → Θ} (h : Indep Z (aux_sym_352 Y Y')) : Indep Z Y :=
  h.mono (aux_lem_22342 Z) (aux_sym_10186 Y Y')
theorem aux_lem_2828 {Z : aux_sym_1797 → Γ} {Y : aux_sym_1797 → Δ} {Y' : aux_sym_1797 → Θ} (h : Indep Z (aux_sym_352 Y Y')) : Indep Z Y' :=
  h.mono (aux_lem_22342 Z) (aux_sym_2975 Y Y')

theorem aux_lem_24768 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') : ∃ (g : auxDef_4947) (I I' : Finset aux_sym_247),
    Disjoint I I' ∧ DependsOn (aux_decl_574 g Z) (I : Set aux_sym_247) ∧ DependsOn (aux_decl_574 g Z') (I' : Set aux_sym_247) := by
  obtain ⟨B, hB, hB'⟩ := h.aux_lem_17258
  have back : ∀ {Θ : Type} {Y : aux_sym_384 aux_sym_247} {V : aux_sym_1797 → Θ}, Y.move B.g.1 ≤ Setoid.ker V →
      Y ≤ Setoid.ker (aux_decl_574 B.g⁻¹ V) := fun {_ Y V} e => by
    rw [← aux_sym_384.aux_iff_lem_1183 B.g.1, aux_eq_lem_11065, ← aux_sym_384.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact e
  obtain ⟨A, hA⟩ := (hB'.1.aux_decl_574 B.g⁻¹).aux_lem_3492
  exact ⟨B.g⁻¹, B.I, A \ B.I, Finset.disjoint_sdiff, iff_of_finset_lem_54.2 (back hB),
    iff_of_finset_lem_54.2 ((eq_of_finset_lem_90 A B.I).le.trans (sup_le hA (back hB'.2)))⟩

theorem aux_lem_20517 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {I : Set aux_sym_247} (h : DependsOn Z I) (h' : auxDef_10189 Z' Z) :
    DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem aux_lem_9686 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : auxDef_10189 Z' Z) (g : auxDef_4947) : auxDef_10189 (aux_decl_574 g Z') (aux_decl_574 g Z) :=
  fun _ _ e => h _ _ e

variable [Fintype Γ]
theorem aux_lem_28708 {E E' : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E') (h : Indep E Z) (h' : Indep E' Z) :
    ∃ g : auxDef_4947, aux_decl_574 g E = E' ∧ aux_decl_574 g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (hE.1.aux_sym_352 h.2.1) (h_step_42058.1.aux_sym_352 h.2.1) fun c => by
    simp only [Prod.ext_iff]
    rw [h.2.2, h'.2.2, hE.2, h_step_42058.2]
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

theorem aux_eq_lem_16245 {K : Type} [Field K] {W : AuxStruct53 K} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {E E' : aux_sym_1797 → Γ}
    (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E') : aux_sym_2804 (x E) = aux_sym_2804 (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 h_step_42058.1 fun c => by rw [hE.2, h_step_42058.2]
  rw [← hx g E hE, aux_sym_2804, aux_sym_2804, ← dist_smul g, aux_sym_9332]

variable [AddCommGroup Γ]
theorem shift {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h : Indep E Z) (κ : Δ → Γ) :
    AuxNs2909 (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.aux_sym_4519 hE fun z => Equiv.addRight (κ z)

structure aux_sym_311 (A D : aux_sym_1797 → Γ) (Z : aux_sym_1797 → Δ) : Prop where
  fld_1142 : AuxNs2909 A
  fld_2846 : AuxNs2909 D
  indA : Indep A (aux_sym_352 D Z)
  aux_sym_2109 : Indep D Z

theorem aux_lem_15347 {A : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hA : AuxNs2909 A) (h : Indep A Z) : ∃ D, aux_sym_311 A D Z := by
  obtain ⟨D, hD, ind⟩ := aux_lem_9289 Γ (hA.1.aux_sym_352 h.2.1)
  exact ⟨D, hA, hD, (ind.aux_lem_58 h).2, aux_lem_2828 ind⟩

namespace aux_sym_311
variable {A D : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h : aux_sym_311 A D Z)
include h
omit [AddCommGroup Γ] in
theorem aux_lem_21756 : Indep D (aux_sym_352 A Z) := (h.indA.aux_lem_58 h.aux_sym_2109).2
omit [AddCommGroup Γ] in
theorem aux_lem_14897 : Indep A Z := aux_lem_2828 h.indA
omit [AddCommGroup Γ] in
theorem aux_sym_4795 : AuxNs2909 (aux_sym_352 A D) := aux_sym_3104.2 ⟨h.fld_1142, h.fld_2846, aux_lem_16236 h.indA⟩
theorem left (κ : Γ × Δ → Γ) : aux_sym_311 (fun ω => A ω + κ (D ω, Z ω)) D Z :=
  ⟨(shift h.fld_1142 h.indA κ).1, h.fld_2846, (shift h.fld_1142 h.indA κ).2, h.aux_sym_2109⟩
theorem right (κ : Δ → Γ) : aux_sym_311 A (fun ω => D ω + κ (Z ω)) Z :=
  ⟨h.fld_1142, (shift h.fld_2846 h.aux_sym_2109 κ).1,
    h.indA.mono (aux_lem_22342 A) (aux_lem_24822 (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (aux_sym_352 D Z)),
    (shift h.fld_2846 h.aux_sym_2109 κ).2⟩
end aux_sym_311

end aux_sym_4249.aux_sym_1256.AuxNs6234
