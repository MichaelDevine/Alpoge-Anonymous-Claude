module

public import Proofs.Measure.MeasureFilterDistEqZero3

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs6234

open aux_sym_10020 AuxNs355

variable {Γ Δ Θ : Type}

theorem aux_lem_22342 (Z : aux_sym_1797 → Γ) : auxDef_10189 Z Z := fun _ _ h => h
theorem aux_sym_10186 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z (aux_sym_352 Z Z') :=
  fun _ _ h => congrArg Prod.fst h
theorem aux_sym_2975 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z' (aux_sym_352 Z Z') :=
  fun _ _ h => congrArg Prod.snd h
theorem aux_lem_24822 (f : Γ → Δ) (Z : aux_sym_1797 → Γ) : auxDef_10189 (fun ω => f (Z ω)) Z :=
  fun _ _ => congrArg f
theorem aux_lem_16236 {Z : aux_sym_1797 → Γ} {Y : aux_sym_1797 → Δ} {Y' : aux_sym_1797 → Θ} (h : Indep Z (aux_sym_352 Y Y')) :
    Indep Z Y := h.mono (aux_lem_22342 Z) (aux_sym_10186 Y Y')
theorem aux_lem_2828 {Z : aux_sym_1797 → Γ} {Y : aux_sym_1797 → Δ} {Y' : aux_sym_1797 → Θ} (h : Indep Z (aux_sym_352 Y Y')) :
    Indep Z Y' := h.mono (aux_lem_22342 Z) (aux_sym_2975 Y Y')

theorem aux_lem_24768 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') :
    ∃ (g : auxDef_4947) (I I' : Finset aux_sym_247),
    Disjoint I I' ∧ DependsOn (aux_decl_574 g Z) (I : Set aux_sym_247) ∧ DependsOn (aux_decl_574 g Z') (I' : Set aux_sym_247) :=
  let ⟨g, I, hI, h_step_32633⟩ := AuxNs2970.aux_lem_24768 (Γ := fun b : Bool => cond b Γ Δ)
    (Z := fun b => match b with | true => Z | false => Z') ⟨fun b => b.rec h.2.1 h.1, fun c => by
      rw [Fintype.prod_bool, ← h.2.2 (c true) (c false)]
      exact aux_sym_1069.aux_eq_lem_4678 fun ω => by simpa [Bool.forall_bool] using And.comm⟩
  ⟨g, I true, I false, hI (by decide), h_step_32633 true, h_step_32633 false⟩
theorem aux_lem_20517 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {I : Set aux_sym_247} (h : DependsOn Z I)
    (h' : auxDef_10189 Z' Z) : DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem aux_lem_9686 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : auxDef_10189 Z' Z) (g : auxDef_4947) :
    auxDef_10189 (aux_decl_574 g Z') (aux_decl_574 g Z) := fun _ _ e => h _ _ e

variable [Fintype Γ]

theorem aux_lem_28708 {E E' : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E') (h : Indep E Z)
    (h' : Indep E' Z) : ∃ g : auxDef_4947, aux_decl_574 g E = E' ∧ aux_decl_574 g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (Loc.aux_sym_352 h.1 h.2.1) (Loc.aux_sym_352 h'.1 h'.2.1)
    fun c => by simp only [aux_sym_352, Prod.ext_iff]; rw [h.2.2, h'.2.2, hE.2, h_step_42058.2]
  exact ⟨g, by simpa [funext_iff, Prod.ext_iff, forall_and, aux_sym_352, aux_decl_574] using hg⟩

theorem aux_eq_lem_16245 {K : Type} [Field K] {W : AuxStruct53 K} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x)
    {E E' : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E') : aux_sym_2804 (x E) = aux_sym_2804 (x E') := by
  obtain ⟨g, hg⟩ := conj' hE.1 h_step_42058.1 fun c => by rw [hE.2, h_step_42058.2]
  have aux_sym_6789 : g • (0 : W.M.F) = 0 := by
    simpa only [aux_sym_10020.zero_smul'] using smul_comm g (0 : NNReal) (0 : W.M.F)
  rw [← hg, ← hx g E hE, aux_sym_2804, aux_sym_2804, ← dist_smul g (x E) 0, aux_sym_6789]

variable [AddCommGroup Γ]

theorem shift {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h : Indep E Z) (κ : Δ → Γ) :
    AuxNs2909 (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.aux_sym_4519 hE fun z => Equiv.addRight (κ z)

structure aux_sym_311 (A D : aux_sym_1797 → Γ) (Z : aux_sym_1797 → Δ) : Prop where
  fld_1142 : AuxNs2909 A
  fld_2846 : AuxNs2909 D
  indA : Indep A (aux_sym_352 D Z)
  aux_sym_2109 : Indep D Z

theorem aux_lem_15347 {A : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hA : AuxNs2909 A) (h : Indep A Z) :
    ∃ D, aux_sym_311 A D Z := by
  obtain ⟨D, hD, ind⟩ := aux_lem_9289 Γ (Loc.aux_sym_352 hA.1 h.2.1)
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
  have h' := shift h.fld_1142 h.indA κ; ⟨h'.1, h.fld_2846, h'.2, h.aux_sym_2109⟩

theorem right (κ : Δ → Γ) : aux_sym_311 A (fun ω => D ω + κ (Z ω)) Z :=
  have h' := shift h.fld_2846 h.aux_sym_2109 κ
  ⟨h.fld_1142, h'.1, h.indA.mono (aux_lem_22342 A) fun _ _ e => by simp_all [aux_sym_352], h'.2⟩

end aux_sym_311

end aux_sym_4249.aux_sym_1256.AuxNs6234
