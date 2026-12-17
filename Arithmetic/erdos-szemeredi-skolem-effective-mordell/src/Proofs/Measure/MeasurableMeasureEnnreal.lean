module

public import Proofs.Measure.MeasureZmodFilter
import Proofs.Finset.FinsetIff

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable {Γ Δ Θ : Type}

namespace aux_sym_1069
abbrev finsetDef_426 (I : Finset aux_sym_247) : Type := (n : I) → Fin (AuxClass.size (n : aux_sym_247))

theorem eq_of_finset_lem_205 (I : Finset aux_sym_247) (x : finsetDef_426 I) : aux_sym_9859 I (aux_sym_383 I x) = x :=
  funext fun n => dite_eq_left n.2

theorem eq_of_finset_lem_437 {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247)) (ω : aux_sym_1797) :
    Z (aux_sym_383 I (aux_sym_9859 I ω)) = Z ω :=
  h fun _ hn => dite_eq_left hn

theorem of_finset_lem_354 (I : Finset aux_sym_247) : DependsOn (aux_sym_9859 I) (I : Set aux_sym_247) :=
  fun _ _ h => funext fun n => h n n.2

theorem of_finset_lem_390 (I : Finset aux_sym_247) : Loc (aux_sym_9859 I) := ⟨I, of_finset_lem_354 I⟩

theorem aux_lem_12682 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {S : Set aux_sym_247} (h : DependsOn Z S) (h' : auxDef_10189 Z' Z) :
    DependsOn Z' S := fun _ _ e => h' _ _ (h e)

theorem aux_lem_1273 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {I I' : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247))
    (h' : DependsOn Z' (I' : Set aux_sym_247)) : DependsOn (aux_sym_352 Z Z') ((I ∪ I' : Finset aux_sym_247) : Set aux_sym_247) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [show n ∈ I from hn]))
    (h' fun n hn => e n (by simp [show n ∈ I' from hn]))

theorem aux_lem_24822 (Z : aux_sym_1797 → Γ) (f : Γ → Δ) : auxDef_10189 (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem aux_eq_lem_563 {Z : aux_sym_1797 → Γ} {A : aux_sym_1797 → Prop} (h : auxDef_10189 A Z) : ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun a => ⟨ω, rfl, a⟩, fun ⟨ω', e, a⟩ => h ω' ω e ▸ a⟩⟩
end aux_sym_1069

theorem iff_of_finset_lem_54 {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} :
    DependsOn Z (I : Set aux_sym_247) ↔ aux_sym_384.aux_sym_7508 (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h (AuxNs2836.aux_iff_lem_2007.1 e), fun h _ _ e => h (AuxNs2836.aux_iff_lem_2007.2 e)⟩

theorem Loc.aux_decl_1006 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : auxDef_10189 Z' Z) : Loc Z' :=
  h.imp fun _ hI => aux_sym_1069.aux_lem_12682 hI h'
theorem Loc.comp {Z : aux_sym_1797 → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) := h.aux_decl_1006 (aux_sym_1069.aux_lem_24822 Z f)
theorem Loc.aux_sym_352 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') : Loc (aux_sym_352 Z Z') :=
  let ⟨_, hI⟩ := h
  let ⟨_, hI'⟩ := h'
  ⟨_, aux_sym_1069.aux_lem_1273 hI hI'⟩
theorem Loc.aux_decl_151 {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  have := Fintype.ofFinite σ
  choose I hI using h
  refine ⟨Finset.univ.biUnion I, fun ω ω' e => funext fun α => hI α fun n hn => e n ?_⟩
  exact Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hn⟩
theorem Loc.aux_lem_204 {Z : aux_sym_1797 → Γ} (h : Loc Z) : (Set.range Z).Finite := by
  obtain ⟨I, hI⟩ := h
  refine (Set.finite_range fun x => Z (aux_sym_383 I x)).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨aux_sym_9859 I ω, aux_sym_1069.eq_of_finset_lem_437 hI ω⟩

theorem aux_eq_lem_11065 (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : Setoid.ker (aux_decl_574 g Z) = aux_sym_384.move g.1 (Setoid.ker Z) := rfl
theorem eq_of_finset_lem_348 (I : Finset aux_sym_247) : Setoid.ker (aux_sym_9859 I) = aux_sym_3124 I := rfl
theorem aux_iff_lem_827 {g : auxDef_4947} {Z : aux_sym_1797 → Γ} : aux_decl_574 g Z = Z ↔ g ∈ aux_sym_472 (Setoid.ker Z) := by
  refine ⟨fun h ω => ?_, fun h => funext fun ω => ?_⟩
  · simpa using (congrFun h (g.1 ω)).symm
  · simpa using (h (g.1.symm ω)).symm

namespace aux_sym_1069
theorem aux_eq_lem_8772 (g h : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 (g * h) Z = aux_decl_574 g (aux_decl_574 h Z) := rfl
theorem aux_eq_lem_2021 (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 g (aux_decl_574 g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)

theorem of_finset_lem_187 {g : auxDef_4947} {I : Finset aux_sym_247} (hg : Renaming g.1 I) {Z : aux_sym_1797 → Γ}
    (h : DependsOn Z (I : Set aux_sym_247)) : DependsOn (aux_decl_574 g Z) (I : Set aux_sym_247) :=
  fun _ _ e => h (AuxNs2836.aux_iff_lem_2007.1 (hg.aux_decl_130.2 _ _ (AuxNs2836.aux_iff_lem_2007.2 e)))

theorem aux_lem_6477 {Z : aux_sym_1797 → Γ} (h : Loc Z) (g : auxDef_4947) :
    ∃ I : Finset aux_sym_247, DependsOn Z (I : Set aux_sym_247) ∧ Renaming g.1 I := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, aux_sym_5952⟩ := g.2
  exact ⟨I ∪ J, hI.mono (by simp), aux_sym_5952.mono Finset.subset_union_right⟩

theorem finset_exists_lem_9 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset aux_sym_247, DependsOn Z (I : Set aux_sym_247) ∧ DependsOn Z' (I : Set aux_sym_247) :=
  let ⟨I, hI⟩ := h.aux_sym_352 h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem measurable_of_finset_lem (I : Finset aux_sym_247) : Measurable (aux_sym_9859 I) :=
  Measurable.of_eval fun n => measurable_pi_apply n.1

theorem card_eq_of_finset_lem_14 (I : Finset aux_sym_247) (x : finsetDef_426 I) :
    (aux_sym_7730.map (aux_sym_9859 I)).real {x} = 1 / Fintype.card (finsetDef_426 I) := by
  have h : aux_sym_7730.map (aux_sym_9859 I) = _ := Measure.infinitePi_map_restrict _
  rw [h, measureReal_def, Measure.pi_singleton]
  simp [ENNReal.toReal_prod]

theorem aux_eq_lem_14022 {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    aux_sym_10343.aux_sym_297 (fun x => p (e x)) = aux_sym_10343.aux_sym_297 p := by
  classical
  unfold aux_sym_10343.aux_sym_297
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e fun x => by simp
end aux_sym_1069

theorem Loc.aux_decl_574 {Z : aux_sym_1797 → Γ} (h : Loc Z) (g : auxDef_4947) : Loc (aux_decl_574 g Z) :=
  let ⟨I, hI, hg⟩ := aux_sym_1069.aux_lem_6477 h g
  ⟨I, aux_sym_1069.of_finset_lem_187 hg hI⟩

theorem eq_of_finset_lem_196 {A : aux_sym_1797 → Prop} {I : Finset aux_sym_247} (h : DependsOn A (I : Set aux_sym_247)) : aux_sym_297 A = finsetDef_295 I A := by
  classical
  have e : {ω | A ω} = aux_sym_9859 I ⁻¹' (Finset.univ.filter fun x => A (aux_sym_383 I x) : Finset (aux_sym_1069.finsetDef_426 I)) := by
    ext ω
    simp [aux_sym_1069.eq_of_finset_lem_437 h]
  rw [aux_sym_297, e, ← map_measureReal_apply (aux_sym_1069.measurable_of_finset_lem I) MeasurableSet.of_discrete, ← sum_measureReal_singleton]
  simp only [aux_sym_1069.card_eq_of_finset_lem_14, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  unfold finsetDef_295 aux_sym_10343.aux_sym_297
  congr

theorem aux_eq_lem_7317 (g : auxDef_4947) {A : aux_sym_1797 → Prop} (h : Loc A) : aux_sym_297 (aux_decl_574 g A) = aux_sym_297 A := by
  obtain ⟨I, hI, hg⟩ := aux_sym_1069.aux_lem_6477 h g
  let f : aux_sym_1069.finsetDef_426 I → aux_sym_1069.finsetDef_426 I := fun x => aux_sym_9859 I (g.1.symm (aux_sym_383 I x))
  have inj : Function.Injective f := fun x y e => by
    have := hg.2 _ _ e
    rw [g.1.apply_symm_apply, g.1.apply_symm_apply] at this
    exact (aux_sym_1069.eq_of_finset_lem_205 I x).symm.trans (Eq.trans this (aux_sym_1069.eq_of_finset_lem_205 I y))
  rw [eq_of_finset_lem_196 hI, eq_of_finset_lem_196 (aux_sym_1069.of_finset_lem_187 hg hI), finsetDef_295, finsetDef_295,
    ← aux_sym_1069.aux_eq_lem_14022 (Equiv.ofBijective f inj.bijective_of_finite) fun x => A (aux_sym_383 I x)]
  exact congrArg aux_sym_10343.aux_sym_297 (funext fun x => (aux_sym_1069.eq_of_finset_lem_437 hI _).symm)

namespace aux_sym_1069
theorem aux_sym_9130 (A : aux_sym_1797 → Prop) : 0 ≤ aux_sym_297 A := measureReal_nonneg
theorem aux_sym_607 (A : aux_sym_1797 → Prop) : aux_sym_297 A ≤ 1 := measureReal_le_one
theorem aux_eq_lem_4678 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω ↔ B ω) : aux_sym_297 A = aux_sym_297 B :=
  congrArg aux_sym_297 (funext fun ω => propext (h ω))
theorem aux_eq_lem_2827 {A : aux_sym_1797 → Prop} (h : ∀ ω, A ω) : aux_sym_297 A = 1 := by
  rw [aux_sym_297, Set.eq_univ_of_forall (s := {ω | A ω}) h, probReal_univ]
theorem aux_eq_zero_lem_86 {A : aux_sym_1797 → Prop} (h : ∀ ω, ¬ A ω) : aux_sym_297 A = 0 := by
  rw [aux_sym_297, Set.eq_empty_of_forall_notMem (s := {ω | A ω}) h, measureReal_empty]

theorem measurable_lem_141 {A : aux_sym_1797 → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  have e : {ω | A ω} = aux_sym_9859 I ⁻¹' {x | A (aux_sym_383 I x)} := by
    ext ω
    simp [eq_of_finset_lem_437 hI]
  exact e ▸ measurable_of_finset_lem I MeasurableSet.of_discrete

theorem aux_lt_lem_964 {A : aux_sym_1797 → Prop} (h : Loc A) {ω : aux_sym_1797} (hω : A ω) : 0 < aux_sym_297 A := by
  classical
  obtain ⟨I, hI⟩ := h
  rw [eq_of_finset_lem_196 hI, finsetDef_295, aux_sym_10343.aux_sym_297]
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨aux_sym_9859 I ω, ?_⟩)) (Nat.cast_pos.2 Fintype.card_pos)
  simpa [eq_of_finset_lem_437 hI] using hω

theorem sum_eq_of_finset_lem_43 {Z : aux_sym_1797 → Γ} {A : aux_sym_1797 → Prop} (aux_sym_5944 : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, aux_sym_297 (fun ω => Z ω = c ∧ A ω) = aux_sym_297 A := by
  have e : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := by
    ext ω
    simpa using hs ω
  rw [aux_sym_297, e, measureReal_biUnion_finset]
  · rfl
  · exact fun c _ c' _ ne => Set.disjoint_left.2 fun ω h h' => ne (h.1.symm.trans h'.1)
  · exact fun c _ => measurable_lem_141 ((aux_sym_5944.aux_sym_352 hA).comp fun x => x.1 = c ∧ x.2)

open Classical in
theorem aux_eq_lem_12531 {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    aux_sym_297 (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, aux_sym_297 fun ω => Z ω = c := by
  rw [← sum_eq_of_finset_lem_43 (A := fun ω => P (Z ω)) aux_sym_5944 (aux_sym_5944.comp P) (s := s.filter P) fun ω h => Finset.mem_filter.2 ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => aux_eq_lem_4678 fun ω => ⟨And.left, fun e => ⟨e, ?_⟩⟩
  exact (e ▸ (Finset.mem_filter.1 hc).2 : P (Z ω))

theorem aux_sym_7059 {Z : aux_sym_1797 → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.aux_lem_204.toFinset, fun ω => by simp⟩

theorem sum_eq_lem_669 {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, aux_sym_297 (fun ω => Z ω = c) = 1 := by
  have h := sum_eq_of_finset_lem_43 (A := fun _ => True) aux_sym_5944 (aux_sym_5944.comp fun _ => True) (s := s) fun ω _ => hs ω
  rw [aux_eq_lem_2827 fun _ => trivial] at h
  simpa using h

theorem aux_eq_lem_2616 [Fintype Γ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (P : Γ → Prop) : aux_sym_297 (fun ω => P (E ω)) = aux_sym_10343.aux_sym_297 P := by
  rw [aux_eq_lem_12531 h.1 P (s := Finset.univ) fun _ => Finset.mem_univ _, aux_sym_10343.aux_sym_297]
  simp [h.2, div_eq_mul_inv]

theorem eq_of_finset_lem_208 {A A' : aux_sym_1797 → Prop} {I I' : Finset aux_sym_247} (h : DependsOn A (I : Set aux_sym_247))
    (h' : DependsOn A' (I' : Set aux_sym_247)) (hd : Disjoint I I') : aux_sym_297 (fun ω => A ω ∧ A' ω) = aux_sym_297 A * aux_sym_297 A' := by
  have coords : ProbabilityTheory.iIndepFun (fun n (ω : aux_sym_1797) => ω n) aux_sym_7730 :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have ind := (coords.indepFun_finset I I' hd measurable_pi_apply).measure_inter_preimage_eq_mul
    {x | A (aux_sym_383 I x)} {x | A' (aux_sym_383 I' x)} MeasurableSet.of_discrete MeasurableSet.of_discrete
  have e : (fun (ω : aux_sym_1797) (n : I) => ω n) ⁻¹' {x | A (aux_sym_383 I x)} = {ω | A ω} :=
    Set.ext fun ω => (eq_of_finset_lem_437 h ω).to_iff
  have e' : (fun (ω : aux_sym_1797) (n : I') => ω n) ⁻¹' {x | A' (aux_sym_383 I' x)} = {ω | A' ω} :=
    Set.ext fun ω => (eq_of_finset_lem_437 h' ω).to_iff
  rw [e, e'] at ind
  exact (congrArg ENNReal.toReal ind).trans ENNReal.toReal_mul
end aux_sym_1069

end aux_sym_4249.aux_sym_1256
