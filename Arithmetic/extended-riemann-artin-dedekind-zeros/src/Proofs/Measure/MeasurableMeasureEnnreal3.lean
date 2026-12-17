module

public import Proofs.Measure.MeasureZmodFilter

import Proofs.Finset.FinsetIff3

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

variable {Γ Δ Θ : Type}

namespace aux_sym_1069

abbrev finsetDef_426 (I : Finset aux_sym_247) : Type := (n : I) → Fin (AuxClass.size (n : aux_sym_247))

theorem eq_of_finset_lem_205 (I : Finset aux_sym_247) (x : finsetDef_426 I) : aux_sym_9859 I (aux_sym_383 I x) = x :=
  funext fun n => by simp [aux_sym_9859, aux_sym_383, n.2]

theorem eq_of_finset_lem_437 {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247)) (ω : aux_sym_1797) :
    Z (aux_sym_383 I (aux_sym_9859 I ω)) = Z ω :=
  h fun i hi => by simp [aux_sym_9859, aux_sym_383, Finset.mem_coe.mp hi]

theorem of_finset_lem_354 (I : Finset aux_sym_247) : DependsOn (aux_sym_9859 I) (I : Set aux_sym_247) :=
  fun _ _ h => funext fun n => h n n.2

theorem of_finset_lem_390 (I : Finset aux_sym_247) : Loc (aux_sym_9859 I) := ⟨I, of_finset_lem_354 I⟩

theorem aux_lem_12682 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {S : Set aux_sym_247} (h : DependsOn Z S)
    (h' : auxDef_10189 Z' Z) : DependsOn Z' S :=
  fun _ _ e => h' _ _ (h e)

theorem aux_lem_1273 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {I I' : Finset aux_sym_247}
    (h : DependsOn Z (I : Set aux_sym_247)) (h' : DependsOn Z' (I' : Set aux_sym_247)) :
    DependsOn (aux_sym_352 Z Z') ((I ∪ I' : Finset aux_sym_247) : Set aux_sym_247) :=
  fun _ _ e => Prod.ext (h fun i hi => e i (by simp [hi])) (h' fun i hi => e i (by simp [hi]))

theorem aux_lem_24822 (Z : aux_sym_1797 → Γ) (f : Γ → Δ) : auxDef_10189 (fun ω => f (Z ω)) Z :=
  fun _ _ h => congrArg f h

theorem aux_eq_lem_563 {Z : aux_sym_1797 → Γ} {A : aux_sym_1797 → Prop} (h : auxDef_10189 A Z) :
    ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun hA => ⟨ω, rfl, hA⟩, fun ⟨ω', h₁, h₂⟩ => (h ω' ω h₁).mp h₂⟩⟩

theorem aux_eq_lem_8772 (g h : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 (g * h) Z = aux_decl_574 g (aux_decl_574 h Z) := rfl

theorem aux_eq_lem_2021 (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 g (aux_decl_574 g⁻¹ Z) = Z := by
  rw [← aux_eq_lem_8772, mul_inv_cancel]; rfl

private theorem aux_iff_lem_806 {p : aux_sym_247 → Prop} {x y : aux_sym_1797} :
    (fun n : {n // p n} => x n) = (fun n : {n // p n} => y n) ↔ ∀ n, p n → x n = y n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

theorem of_finset_lem_187 {g : auxDef_4947} {I : Finset aux_sym_247} (hg : Renaming g.1 I) {Z : aux_sym_1797 → Γ}
    (h : DependsOn Z (I : Set aux_sym_247)) : DependsOn (aux_decl_574 g Z) (I : Set aux_sym_247) :=
  fun x y hxy => h (aux_iff_lem_806.1 (hg.aux_decl_130.2 x y (aux_iff_lem_806.2 hxy)))

theorem aux_lem_6477 {Z : aux_sym_1797 → Γ} (h : Loc Z) (g : auxDef_4947) :
    ∃ I : Finset aux_sym_247, DependsOn Z (I : Set aux_sym_247) ∧ Renaming g.1 I :=
  let ⟨J, aux_sym_5952⟩ := h; let ⟨K, hK⟩ := g.2; ⟨J ∪ K, aux_sym_5952.mono (by simp), hK.mono (by simp)⟩

theorem finset_exists_lem_9 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset aux_sym_247, DependsOn Z (I : Set aux_sym_247) ∧ DependsOn Z' (I : Set aux_sym_247) :=
  let ⟨J, aux_sym_5952⟩ := h; let ⟨K, hK⟩ := h'; ⟨J ∪ K, aux_sym_5952.mono (by simp), hK.mono (by simp)⟩

theorem measurable_of_finset_lem (I : Finset aux_sym_247) : Measurable (aux_sym_9859 I) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem card_eq_of_finset_lem_14 (I : Finset aux_sym_247) (x : finsetDef_426 I) :
    (aux_sym_7730.map (aux_sym_9859 I)).real {x} = 1 / Fintype.card (finsetDef_426 I) := by
  rw [show aux_sym_7730.map (aux_sym_9859 I) = Measure.pi fun n : I =>
    (PMF.uniformOfFintype (Fin (AuxClass.size (n : aux_sym_247)))).toMeasure from
      Measure.infinitePi_map_restrict _, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp [PMF.uniformOfFintype_apply, ENNReal.toReal_prod, Fintype.card_pi, Finset.prod_inv_distrib]

theorem aux_eq_lem_14022 {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    aux_sym_10343.aux_sym_297 (fun x => p (e x)) = aux_sym_10343.aux_sym_297 p := by
  classical simp [aux_sym_10343.aux_sym_297, Fintype.card_congr e, Finset.card_equiv e (t := Finset.univ.filter p)]

theorem aux_sym_9130 (A : aux_sym_1797 → Prop) : 0 ≤ aux_sym_297 A := measureReal_nonneg

theorem aux_sym_607 (A : aux_sym_1797 → Prop) : aux_sym_297 A ≤ 1 := measureReal_le_one

theorem aux_eq_lem_4678 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω ↔ B ω) : aux_sym_297 A = aux_sym_297 B :=
  congrArg aux_sym_297 (funext fun ω => propext (h ω))

theorem aux_eq_lem_2827 {A : aux_sym_1797 → Prop} (h : ∀ ω, A ω) : aux_sym_297 A = 1 := by simp [aux_sym_297, h]

theorem aux_eq_zero_lem_86 {A : aux_sym_1797 → Prop} (h : ∀ ω, ¬ A ω) : aux_sym_297 A = 0 := by simp [aux_sym_297, h]

end aux_sym_1069

theorem iff_of_finset_lem_54 {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} :
    DependsOn Z (I : Set aux_sym_247) ↔ aux_sym_384.aux_sym_7508 (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h fun i hi => congrFun e ⟨i, hi⟩, fun h _ _ e => h (funext fun n => e n n.2)⟩

theorem Loc.aux_decl_1006 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : auxDef_10189 Z' Z) : Loc Z' :=
  let ⟨I, hI⟩ := h; ⟨I, aux_sym_1069.aux_lem_12682 hI h'⟩

theorem Loc.comp {Z : aux_sym_1797 → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) :=
  h.aux_decl_1006 (aux_sym_1069.aux_lem_24822 Z f)

theorem Loc.aux_sym_352 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') : Loc (aux_sym_352 Z Z') :=
  let ⟨I, hI⟩ := h; let ⟨I', hI'⟩ := h'; ⟨I ∪ I', aux_sym_1069.aux_lem_1273 hI hI'⟩

theorem Loc.aux_decl_151 {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  classical
  have := Fintype.ofFinite σ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun x y e => funext fun α => hI α fun i hi =>
    e i (Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hi⟩)⟩

theorem Loc.aux_lem_204 {Z : aux_sym_1797 → Γ} (h : Loc Z) : (Set.range Z).Finite :=
  let ⟨I, hI⟩ := h
  (Set.finite_range fun x : aux_sym_1069.finsetDef_426 I => Z (aux_sym_383 I x)).subset
    (Set.range_subset_iff.2 fun ω => ⟨aux_sym_9859 I ω, aux_sym_1069.eq_of_finset_lem_437 hI ω⟩)

theorem aux_eq_lem_11065 (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : Setoid.ker (aux_decl_574 g Z) = aux_sym_384.move g.1 (Setoid.ker Z) := rfl

theorem eq_of_finset_lem_348 (I : Finset aux_sym_247) : Setoid.ker (aux_sym_9859 I) = aux_sym_3124 I := rfl

theorem aux_iff_lem_827 {g : auxDef_4947} {Z : aux_sym_1797 → Γ} : aux_decl_574 g Z = Z ↔ g ∈ aux_sym_472 (Setoid.ker Z) :=
  ⟨fun h ω => Setoid.ker_def.2 <| Eq.symm <| by simpa [aux_decl_574] using congrFun h (g.1 ω),
    fun h => funext fun ω => by simpa [aux_decl_574] using (Setoid.ker_def.1 (h (g.1.symm ω))).symm⟩

theorem Loc.aux_decl_574 {Z : aux_sym_1797 → Γ} (h : Loc Z) (g : auxDef_4947) : Loc (aux_decl_574 g Z) :=
  (aux_sym_1069.aux_lem_6477 h g).imp fun _ h => aux_sym_1069.of_finset_lem_187 h.2 h.1

theorem eq_of_finset_lem_196 {A : aux_sym_1797 → Prop} {I : Finset aux_sym_247} (h : DependsOn A (I : Set aux_sym_247)) :
    aux_sym_297 A = finsetDef_295 I A := by
  classical rw [aux_sym_297, finsetDef_295, aux_sym_10343.aux_sym_297, show {ω | A ω} = aux_sym_9859 I ⁻¹' ↑({x | A (aux_sym_383 I x)} : Finset _)
    by ext ω; simp [aux_sym_1069.eq_of_finset_lem_437 h ω],
    ← map_measureReal_apply (aux_sym_1069.measurable_of_finset_lem I) (Set.toFinite _).measurableSet,
    ← sum_measureReal_singleton]
  simp only [aux_sym_1069.card_eq_of_finset_lem_14, Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem aux_eq_lem_7317 (g : auxDef_4947) {A : aux_sym_1797 → Prop} (h : Loc A) : aux_sym_297 (aux_decl_574 g A) = aux_sym_297 A := by
  open aux_sym_1069 in
  obtain ⟨I, hAI, hg⟩ := aux_lem_6477 h g
  let e : finsetDef_426 I → finsetDef_426 I := fun x => aux_decl_574 g (aux_sym_9859 I) (aux_sym_383 I x)
  have he : Function.Surjective e := fun y => ⟨aux_sym_9859 I ((g : Equiv.Perm aux_sym_1797) (aux_sym_383 I y)), by
    change aux_decl_574 g (aux_sym_9859 I) (aux_sym_383 I (aux_sym_9859 I _)) = y
    rw [eq_of_finset_lem_437 (of_finset_lem_187 hg (of_finset_lem_354 I))]; simp [aux_decl_574, eq_of_finset_lem_205]⟩
  rw [eq_of_finset_lem_196 (of_finset_lem_187 hg hAI), eq_of_finset_lem_196 hAI, finsetDef_295, finsetDef_295, ← aux_eq_lem_14022
    (.ofBijective e ⟨Finite.injective_iff_surjective.mpr he, he⟩) fun y => A (aux_sym_383 I y)]
  exact congrArg _ (funext fun x => (eq_of_finset_lem_437 hAI _).symm)

namespace aux_sym_1069

theorem measurable_lem_141 {A : aux_sym_1797 → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  convert measurable_of_finset_lem I (Set.toFinite {x | A (aux_sym_383 I x)}).measurableSet
  exact Set.ext fun ω => by simp [eq_of_finset_lem_437 hI ω]

theorem aux_lt_lem_964 {A : aux_sym_1797 → Prop} (h : Loc A) {ω : aux_sym_1797} (hω : A ω) : 0 < aux_sym_297 A := by
  obtain ⟨I, hI⟩ := h
  rw [eq_of_finset_lem_196 hI, finsetDef_295, aux_sym_10343.aux_sym_297]
  refine div_pos ?_ (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨aux_sym_9859 I ω⟩)
  exact_mod_cast Finset.card_pos.mpr ⟨aux_sym_9859 I ω, by simp [eq_of_finset_lem_437 hI ω, hω]⟩

theorem sum_eq_of_finset_lem_43 {Z : aux_sym_1797 → Γ} {A : aux_sym_1797 → Prop} (aux_sym_5944 : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, aux_sym_297 (fun ω => Z ω = c ∧ A ω) = aux_sym_297 A := by
  have hU : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := Set.ext fun ω => by simpa using hs ω
  simp only [aux_sym_297]
  rw [hU, measureReal_biUnion_finset _ fun c _ =>
    measurable_lem_141 (A := fun ω => Z ω = c ∧ A ω) ((aux_sym_5944.aux_sym_352 hA).comp fun p => p.1 = c ∧ p.2)]
  exact fun c _ d _ hcd => Set.disjoint_left.mpr fun ω h h' => hcd (h.1.symm.trans h'.1)

open Classical in
theorem aux_eq_lem_12531 {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    aux_sym_297 (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, aux_sym_297 fun ω => Z ω = c := by
  rw [← sum_eq_of_finset_lem_43 aux_sym_5944 (A := fun ω => P (Z ω)) (aux_sym_5944.comp P) (s := s.filter P)
    fun ω h => Finset.mem_filter.mpr ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => aux_eq_lem_4678 fun ω => ?_
  exact ⟨And.left, fun h => ⟨h, h ▸ (Finset.mem_filter.mp hc).2⟩⟩

theorem aux_sym_7059 {Z : aux_sym_1797 → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.aux_lem_204.toFinset, fun ω => by simp⟩

theorem sum_eq_lem_669 {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, aux_sym_297 (fun ω => Z ω = c) = 1 := by
  simpa [aux_eq_lem_2827] using
    sum_eq_of_finset_lem_43 aux_sym_5944 (A := fun _ => True) (aux_sym_5944.comp fun _ => True) fun ω _ => hs ω

theorem aux_eq_lem_2616 [Fintype Γ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (P : Γ → Prop) :
    aux_sym_297 (fun ω => P (E ω)) = aux_sym_10343.aux_sym_297 P := by
  rw [aux_eq_lem_12531 h.1 P fun _ => Finset.mem_univ _]
  simp only [h.2, Finset.sum_const, nsmul_eq_mul, aux_sym_10343.aux_sym_297, mul_one_div]

theorem eq_of_finset_lem_208 {A A' : aux_sym_1797 → Prop} {I I' : Finset aux_sym_247}
    (h : DependsOn A (I : Set aux_sym_247)) (h' : DependsOn A' (I' : Set aux_sym_247)) (hd : Disjoint I I') :
    aux_sym_297 (fun ω => A ω ∧ A' ω) = aux_sym_297 A * aux_sym_297 A' := by
  have hind : ProbabilityTheory.IndepFun (aux_sym_9859 I) (aux_sym_9859 I') aux_sym_7730 := by
    have : ProbabilityTheory.iIndepFun (fun n (ω : aux_sym_1797) => id (ω n)) aux_sym_7730 := by
      unfold aux_sym_7730; exact ProbabilityTheory.iIndepFun_infinitePi fun _ => measurable_id
    exact this.indepFun_finset I I' hd fun n => measurable_pi_apply n
  have hpre {B : aux_sym_1797 → Prop} {J : Finset aux_sym_247} (hB : DependsOn B (J : Set aux_sym_247)) :
      {ω | B ω} = aux_sym_9859 J ⁻¹' {x | B (aux_sym_383 J x)} := by
    ext ω; simp [eq_of_finset_lem_437 hB ω]
  simp only [aux_sym_297, Measure.real, Set.ofPred_and, hpre h, hpre h']
  rw [hind.measure_inter_preimage_eq_mul _ _ (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet, ENNReal.toReal_mul]

end aux_sym_1069

end aux_sym_4249.aux_sym_1256
