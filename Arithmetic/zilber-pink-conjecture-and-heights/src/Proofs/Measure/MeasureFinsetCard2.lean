module

public import Proofs.Measure.MeasurableMeasureEnnreal3

@[expose] public section

open MeasureTheory

namespace aux_sym_4249.aux_sym_1256

variable {Γ Δ Θ : Type}

theorem of_finset_lem_335 (I : Finset aux_sym_247) : AuxNs2909 (aux_sym_9859 I) := ⟨aux_sym_1069.of_finset_lem_390 I, fun c => by
  rw [← aux_sym_1069.card_eq_of_finset_lem_14 I c, MeasureTheory.map_measureReal_apply
    (aux_sym_1069.measurable_of_finset_lem I) (measurableSet_singleton c)]; rfl⟩

theorem AuxNs2909.aux_decl_574 [Fintype Γ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (g : auxDef_4947) : AuxNs2909 (aux_decl_574 g E) :=
  ⟨Loc.aux_decl_574 h.1 g, fun c => h.2 c ▸ aux_eq_lem_7317 g (Loc.comp h.1 (· = c))⟩

theorem AuxNs2909.comp [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) {f : Γ → Δ} (hf : AuxNs234 f) :
    AuxNs2909 (f ∘ E) := by
  classical
  refine ⟨Loc.comp h.1 f, fun c => ?_⟩
  have hc : (Nat.card {a // f a = c} : ℝ) * Fintype.card Δ = Fintype.card Γ := mod_cast hf c
  have : Nonempty Γ := ⟨E (Classical.arbitrary aux_sym_1797)⟩; have : Nonempty Δ := ⟨c⟩
  rw [Function.comp_def, aux_sym_1069.aux_eq_lem_12531 h.1 (f · = c) (s := .univ) (by simp)]
  simp [h.2, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc ⊢
  field_simp; linarith

theorem aux_lem_18682 [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : AuxNs234 e := fun c => by
  simp [Nat.card_eq_fintype_card, Fintype.card_congr e, ← e.eq_symm_apply]

theorem aux_lem_30302 [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : AuxNs234 f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := .univ) (t := .univ) (by simp),
    Finset.sum_congr rfl fun d _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf d) (hf c)]
  simp [mul_comm]

namespace aux_sym_1069

theorem aux_lem_17925 [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (e : Γ ≃ Δ) :
    AuxNs2909 fun ω => e (E ω) := AuxNs2909.comp h (aux_lem_18682 e)

theorem aux_eq_lem_14729 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    aux_sym_297 (fun ω => P (Z ω) ∧ Q (Z' ω)) = aux_sym_297 (fun ω => P (Z ω)) * aux_sym_297 fun ω => Q (Z' ω) := by
  classical
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := And.intro (aux_sym_7059 h.1) (aux_sym_7059 h.2.1)
  change (aux_sym_297 fun ω => P (aux_sym_352 Z Z' ω).1 ∧ Q (aux_sym_352 Z Z' ω).2) = _
  rw [aux_eq_lem_12531 (Loc.aux_sym_352 h.1 h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t)
    (fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩), aux_eq_lem_12531 h.1 P hs, aux_eq_lem_12531 h.2.1 Q ht,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr (by ext; simp [and_and_and_comm]) fun x _ => ?_
  rw [← h.2.2]; exact aux_eq_lem_4678 fun ω => Prod.ext_iff

theorem aux_lem_22342 (Z : aux_sym_1797 → Γ) : auxDef_10189 Z Z := fun _ _ h => h

theorem aux_sym_10186 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z (aux_sym_352 Z Z') :=
  fun _ _ h => congrArg Prod.fst h

theorem aux_sym_2975 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z' (aux_sym_352 Z Z') :=
  fun _ _ h => congrArg Prod.snd h

theorem aux_sym_9113 [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs2909 E := AuxNs2909.comp h (f := Prod.fst) fun c => by
  rw [Nat.card_congr (⟨fun a => a.1.2, fun d => ⟨(c, d), rfl⟩, by rintro ⟨⟨_, _⟩, rfl⟩; rfl,
    fun _ => rfl⟩ : {a : Γ × Δ // a.1 = c} ≃ Δ), Nat.card_eq_fintype_card, Fintype.card_prod,
    mul_comm]

theorem aux_sym_10511 [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs2909 E' := aux_sym_9113 (E' := E) (aux_lem_17925 h (Equiv.prodComm Γ Δ))

end aux_sym_1069

theorem aux_sym_3104 [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} :
    AuxNs2909 (aux_sym_352 E E') ↔ AuxNs2909 E ∧ AuxNs2909 E' ∧ Indep E E' := by
  have hcard : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  have h_step_905 (c : Γ) (z : Δ) : (aux_sym_297 fun ω => aux_sym_352 E E' ω = (c, z)) =
      aux_sym_297 fun ω => E ω = c ∧ E' ω = z := aux_sym_1069.aux_eq_lem_4678 fun _ => Prod.ext_iff
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, _, _, hind⟩ => ⟨Loc.aux_sym_352 h₁.1 h₂.1, fun a => ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := And.intro (aux_sym_1069.aux_sym_9113 h) (aux_sym_1069.aux_sym_10511 h)
    exact ⟨h₁, h₂, h₁.1, h₂.1, fun c z => by rw [← h_step_905, h.2 (c, z), h₁.2 c, h₂.2 z, hcard]⟩
  · rw [h_step_905, hind a.1 a.2, h₁.2, h₂.2, hcard]

theorem aux_iff_lem_1763 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, aux_sym_1797 → Γ α} : AuxNs2909 (fun ω α => E α ω) ↔ (∀ α, AuxNs2909 (E α)) ∧ AuxNs2970 E := by
  have h_step_905 (c : (α : σ) → Γ α) : (aux_sym_297 fun ω => (fun α => E α ω) = c) =
      aux_sym_297 fun ω => ∀ α, E α ω = c α := aux_sym_1069.aux_eq_lem_4678 fun _ => funext_iff
  have hcard : (1 : ℝ) / Fintype.card ((α : σ) → Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by
    rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  refine ⟨fun h => ?_, fun ⟨hE, _, hind⟩ => ⟨Loc.aux_decl_151 fun α => (hE α).1, fun c => ?_⟩⟩
  · have hE : ∀ α, AuxNs2909 (E α) := fun α =>
      aux_sym_1069.aux_sym_9113 (E' := fun ω (j : {j // j ≠ α}) => E j ω)
        (aux_sym_1069.aux_lem_17925 h (Equiv.piSplitAt α Γ))
    refine ⟨hE, fun α => (hE α).1, fun c => ?_⟩
    rw [← h_step_905, h.2 c, hcard]
    exact Finset.prod_congr rfl fun α _ => ((hE α).2 (c α)).symm
  · rw [h_step_905, hind c, hcard]
    exact Finset.prod_congr rfl fun α _ => (hE α).2 (c α)

theorem Indep.symm {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [aux_sym_1069.aux_eq_lem_4678 fun _ => and_comm, h.2.2 c z, mul_comm]⟩

theorem Indep.aux_decl_574 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') (g : auxDef_4947) :
    Indep (aux_decl_574 g Z) (aux_decl_574 g Z') :=
  ⟨Loc.aux_decl_574 h.1 g, Loc.aux_decl_574 h.2.1 g, fun c z => (aux_eq_lem_7317 g (Loc.comp (Loc.aux_sym_352 h.1 h.2.1) fun a =>
    a.1 = c ∧ a.2 = z)).trans ((h.2.2 c z).trans (congrArg₂ (· * ·)
      (aux_eq_lem_7317 g (Loc.comp h.1 (· = c))).symm (aux_eq_lem_7317 g (Loc.comp h.2.1 (· = z))).symm))⟩

theorem Indep.mono {Γ' Δ' : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {Y : aux_sym_1797 → Γ'} {Y' : aux_sym_1797 → Δ'}
    (h : Indep Z Z') (hY : auxDef_10189 Y Z) (hY' : auxDef_10189 Y' Z') : Indep Y Y' := by
  refine ⟨Loc.aux_decl_1006 h.1 hY, Loc.aux_decl_1006 h.2.1 hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := aux_sym_1069.aux_eq_lem_563 (A := (Y · = c)) fun ω ω' hω =>
    congrArg (· = c) (hY ω ω' hω)
  obtain ⟨Q, hQ⟩ := aux_sym_1069.aux_eq_lem_563 (A := (Y' · = z)) fun ω ω' hω =>
    congrArg (· = z) (hY' ω ω' hω)
  rw [hP, hQ, ← aux_sym_1069.aux_eq_lem_14729 h P Q]
  exact aux_sym_1069.aux_eq_lem_4678 fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem of_finset_lem_76 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {I I' : Finset aux_sym_247}
    (h : DependsOn Z (I : Set aux_sym_247)) (h' : DependsOn Z' (I' : Set aux_sym_247)) (hd : Disjoint I I') :
    Indep Z Z' := ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => aux_sym_1069.eq_of_finset_lem_208
    (aux_sym_1069.aux_lem_12682 h (aux_sym_1069.aux_lem_24822 Z (· = c)))
    (aux_sym_1069.aux_lem_12682 h' (aux_sym_1069.aux_lem_24822 Z' (· = z))) hd⟩

theorem Indep.aux_lem_58 {Z₁ : aux_sym_1797 → Γ} {Z₂ : aux_sym_1797 → Δ} {Z₃ : aux_sym_1797 → Θ} (h : Indep Z₁ (aux_sym_352 Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep (aux_sym_352 Z₁ Z₂) Z₃ ∧ Indep Z₂ (aux_sym_352 Z₁ Z₃) := by
  have e₁ := fun a b c => h.2.2 a (b, c)
  have e₂ := (Indep.mono h (aux_sym_1069.aux_lem_22342 Z₁) (aux_sym_1069.aux_sym_10186 Z₂ Z₃)).2.2
  have e₃ := (Indep.mono h (aux_sym_1069.aux_lem_22342 Z₁) (aux_sym_1069.aux_sym_2975 Z₂ Z₃)).2.2
  simp only [aux_sym_352, Prod.mk.injEq] at e₁ e₂ e₃
  refine ⟨⟨Loc.aux_sym_352 h.1 h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩,
    ⟨h'.1, Loc.aux_sym_352 h.1 h'.2.1, fun b ⟨a, c⟩ => ?_⟩⟩ <;>
    simp only [aux_sym_352, Prod.mk.injEq]
  · rw [e₂, mul_assoc, ← h'.2.2 b c, ← e₁]; exact aux_sym_1069.aux_eq_lem_4678 fun _ => and_assoc
  · rw [e₃, mul_left_comm, ← h'.2.2 b c, ← e₁]
    exact aux_sym_1069.aux_eq_lem_4678 fun _ => and_left_comm

theorem Indep.aux_sym_4519 [Fintype Γ] {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : AuxNs2909 (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have hF : Loc fun ω => e (Z ω) (E ω) := Loc.comp (Loc.aux_sym_352 hE.1 h.2.1) fun p => e p.2 p.1
  have meet : ∀ c z, (aux_sym_297 fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) =
      1 / Fintype.card Γ * aux_sym_297 fun ω => Z ω = z := fun c z => by
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact aux_sym_1069.aux_eq_lem_4678 fun ω => and_congr_left fun hz => by
      rw [hz, Equiv.eq_symm_apply]
  obtain ⟨s, hs⟩ := aux_sym_1069.aux_sym_7059 h.2.1
  have aux_sym_4795 : ∀ c, (aux_sym_297 fun ω => e (Z ω) (E ω) = c) = 1 / Fintype.card Γ := fun c => by
    rw [← aux_sym_1069.sum_eq_of_finset_lem_43 (A := fun ω => e (Z ω) (E ω) = c) h.2.1 (Loc.comp hF (· = c))
      fun ω _ => hs ω, Finset.sum_congr rfl fun z _ => (aux_sym_1069.aux_eq_lem_4678 fun _ =>
        and_comm).trans (meet c z), ← Finset.mul_sum, aux_sym_1069.sum_eq_lem_669 h.2.1 hs, mul_one]
  exact ⟨⟨hF, aux_sym_4795⟩, hF, h.2.1, fun c z => by rw [meet c z, aux_sym_4795]⟩

namespace aux_sym_1069

private theorem prod_eq_of_finset_lem_4 {σ : Type} {A : σ → aux_sym_1797 → Prop} {I : σ → Finset aux_sym_247}
    (h : ∀ α, DependsOn (A α) (I α : Set aux_sym_247)) (hd : Pairwise fun α β => Disjoint (I α) (I β))
    (s : Finset σ) : aux_sym_297 (fun ω => ∀ α ∈ s, A α ω) = ∏ α ∈ s, aux_sym_297 (A α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_eq_lem_2827 (A := fun _ => True) fun _ => trivial
  | insert a s ha ih =>
    have hs : DependsOn (fun ω => ∀ α ∈ s, A α ω) ((s.biUnion I : Finset aux_sym_247) : Set aux_sym_247) :=
      fun x y hxy => propext (forall₂_congr fun α hα => Iff.of_eq ((h α) fun i hi =>
        hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨α, hα, hi⟩))))
    rw [Finset.prod_insert ha, ← ih, ← eq_of_finset_lem_208 (h a) hs
      ((Finset.disjoint_biUnion_right _ _ _).2 fun b hb => hd fun e => ha (e ▸ hb))]
    exact aux_eq_lem_4678 fun ω => by simp

theorem of_finset_lem_367 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α}
    {I : σ → Finset aux_sym_247} (h : ∀ α, DependsOn (Z α) (I α : Set aux_sym_247))
    (hd : Pairwise fun α β => Disjoint (I α) (I β)) : AuxNs2970 Z :=
  ⟨fun α => ⟨I α, h α⟩, fun c => (aux_eq_lem_4678 fun _ => by simp).trans (prod_eq_of_finset_lem_4
    (A := fun α ω => Z α ω = c α) (fun α => aux_lem_12682 (h α) (aux_lem_24822 (Z α) (· = c α)))
    hd _)⟩

theorem aux_lem_28442 {Z : aux_sym_1797 → Γ} (h : Loc Z) (g : auxDef_4947) : AuxNs2429 (aux_decl_574 g Z) Z :=
  fun c => aux_eq_lem_7317 g (Loc.comp h (· = c))

theorem aux_lem_22646 [Fintype Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 E) (h' : AuxNs2909 E') :
    AuxNs2429 E E' := fun c => (h.2 c).trans (h'.2 c).symm

theorem aux_lem_3397 {Z Y : aux_sym_1797 → Γ} {Z' Y' : aux_sym_1797 → Δ} (h : Indep Z Z') (h' : Indep Y Y')
    (l : AuxNs2429 Z Y) (l' : AuxNs2429 Z' Y') : AuxNs2429 (aux_sym_352 Z Z') (aux_sym_352 Y Y') := fun ⟨a, b⟩ => by
  simp only [aux_sym_352, Prod.mk.injEq]; rw [h.2.2 a b, h'.2.2 a b, l a, l' b]

end aux_sym_1069

end aux_sym_4249.aux_sym_1256
