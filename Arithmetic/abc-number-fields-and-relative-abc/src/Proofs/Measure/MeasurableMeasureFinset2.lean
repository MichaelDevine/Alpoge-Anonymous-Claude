module

public import Proofs.Measure.MeasurableMeasureEnnreal

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable {Γ Δ Θ : Type}

theorem of_finset_lem_335 (I : Finset aux_sym_247) : AuxNs2909 (aux_sym_9859 I) := by
  refine ⟨aux_sym_1069.of_finset_lem_390 I, fun c => ?_⟩
  rw [← aux_sym_1069.card_eq_of_finset_lem_14 I c, map_measureReal_apply (aux_sym_1069.measurable_of_finset_lem I) MeasurableSet.of_discrete]
  rfl

theorem AuxNs2909.aux_decl_574 [Fintype Γ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (g : auxDef_4947) : AuxNs2909 (aux_decl_574 g E) :=
  ⟨h.1.aux_decl_574 g, fun c => (aux_eq_lem_7317 g (h.1.comp (· = c))).trans (h.2 c)⟩

theorem AuxNs2909.comp [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) {f : Γ → Δ} (hf : AuxNs234 f) :
    AuxNs2909 (f ∘ E) := by
  classical
  refine ⟨h.1.comp f, fun c => (aux_sym_1069.aux_eq_lem_2616 h (f · = c)).trans ?_⟩
  have hΓ : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E 0⟩).ne'
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne'
  rw [aux_sym_10343.aux_sym_297, div_eq_div_iff hΓ hΔ, one_mul, ← hf c, Nat.cast_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem aux_lem_18682 [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : AuxNs234 e := fun c => by
  have : Unique {a // e a = c} :=
    ⟨⟨⟨e.symm c, e.apply_symm_apply c⟩⟩, fun a => Subtype.ext (e.eq_symm_apply.2 a.2)⟩
  rw [Nat.card_unique, one_mul, Fintype.card_congr e]

theorem aux_lem_30302 [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : AuxNs234 f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun c' _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf c') (hf c),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

namespace aux_sym_1069
theorem aux_lem_17925 [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (e : Γ ≃ Δ) : AuxNs2909 fun ω => e (E ω) :=
  h.comp (aux_lem_18682 e)

theorem aux_eq_lem_14729 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    aux_sym_297 (fun ω => P (Z ω) ∧ Q (Z' ω)) = aux_sym_297 (fun ω => P (Z ω)) * aux_sym_297 fun ω => Q (Z' ω) := by
  classical
  obtain ⟨s, hs⟩ := aux_sym_7059 h.1
  obtain ⟨t, ht⟩ := aux_sym_7059 h.2.1
  rw [aux_eq_lem_12531 (h.1.aux_sym_352 h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t) fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩,
    aux_eq_lem_12531 h.1 P hs, aux_eq_lem_12531 h.2.1 Q ht, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.filter_product]
  refine Finset.sum_congr (by congr) fun x _ => ?_
  rw [← h.2.2]
  exact aux_eq_lem_4678 fun ω => Prod.ext_iff

theorem aux_lem_22342 (Z : aux_sym_1797 → Γ) : auxDef_10189 Z Z := fun _ _ e => e
theorem aux_sym_10186 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z (aux_sym_352 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem aux_sym_2975 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z' (aux_sym_352 Z Z') := fun _ _ e => congrArg Prod.snd e

theorem aux_sym_9113 [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 E := by
  refine ⟨h.1.aux_decl_1006 (aux_sym_10186 E E'), fun c => ?_⟩
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E' 0⟩).ne'
  rw [← sum_eq_of_finset_lem_43 (h.1.aux_decl_1006 (aux_sym_2975 E E')) (A := fun ω => E ω = c) (h.1.comp (·.1 = c)) (s := Finset.univ)
    fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun z _ => (aux_eq_lem_4678 fun ω => and_comm.trans Prod.ext_iff.symm).trans (h.2 (c, z)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, mul_one_div,
    div_mul_cancel_right₀ hΔ, one_div]

theorem aux_sym_10511 [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 E' :=
  aux_sym_9113 (aux_lem_17925 h (Equiv.prodComm Γ Δ))
end aux_sym_1069

theorem aux_sym_3104 [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} :
    AuxNs2909 (aux_sym_352 E E') ↔ AuxNs2909 E ∧ AuxNs2909 E' ∧ Indep E E' := by
  have card : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  constructor
  · intro h
    have h₁ := aux_sym_1069.aux_sym_9113 h
    have h₂ := aux_sym_1069.aux_sym_10511 h
    refine ⟨h₁, h₂, h₁.1, h₂.1, fun c z => ?_⟩
    rw [h₁.2, h₂.2, ← card, ← h.2 (c, z)]
    exact aux_sym_1069.aux_eq_lem_4678 fun ω => (Prod.mk_inj).symm
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁.1.aux_sym_352 h₂.1, fun c => ?_⟩
    rw [card, ← h₁.2 c.1, ← h₂.2 c.2, ← h.2.2]
    exact aux_sym_1069.aux_eq_lem_4678 fun ω => Prod.ext_iff

theorem aux_iff_lem_1763 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, aux_sym_1797 → Γ α} : AuxNs2909 (fun ω α => E α ω) ↔ (∀ α, AuxNs2909 (E α)) ∧ AuxNs2970 E := by
  have card : (1 : ℝ) / Fintype.card (∀ α, Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by simp
  constructor
  · intro h
    have h₁ : ∀ α, AuxNs2909 (E α) := fun α => aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_lem_17925 h (Equiv.piSplitAt α Γ))
    refine ⟨h₁, fun α => (h₁ α).1, fun c => ?_⟩
    rw [Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← card, ← h.2 c]
    exact aux_sym_1069.aux_eq_lem_4678 fun ω => funext_iff.symm
  · rintro ⟨h₁, h⟩
    refine ⟨Loc.aux_decl_151 h.1, fun c => ?_⟩
    rw [card, ← Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← h.2]
    exact aux_sym_1069.aux_eq_lem_4678 fun ω => funext_iff

theorem Indep.symm {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [mul_comm, ← h.2.2]; exact aux_sym_1069.aux_eq_lem_4678 fun ω => and_comm⟩

theorem Indep.aux_decl_574 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') (g : auxDef_4947) : Indep (aux_decl_574 g Z) (aux_decl_574 g Z') := by
  refine ⟨h.1.aux_decl_574 g, h.2.1.aux_decl_574 g, fun c z => ?_⟩
  have e := aux_eq_lem_7317 g ((h.1.aux_sym_352 h.2.1).comp fun x => x.1 = c ∧ x.2 = z)
  have e₁ := aux_eq_lem_7317 g (h.1.comp (· = c))
  have e₂ := aux_eq_lem_7317 g (h.2.1.comp (· = z))
  exact e.trans ((h.2.2 c z).trans (congrArg₂ (· * ·) e₁ e₂).symm)

theorem Indep.mono {Γ' Δ' : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {Y : aux_sym_1797 → Γ'} {Y' : aux_sym_1797 → Δ'} (h : Indep Z Z')
    (hY : auxDef_10189 Y Z) (hY' : auxDef_10189 Y' Z') : Indep Y Y' := by
  refine ⟨h.1.aux_decl_1006 hY, h.2.1.aux_decl_1006 hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := aux_sym_1069.aux_eq_lem_563 (Z := Z) (A := fun ω => Y ω = c) fun ω ω' e => congrArg (· = c) (hY ω ω' e)
  obtain ⟨Q, hQ⟩ := aux_sym_1069.aux_eq_lem_563 (Z := Z') (A := fun ω => Y' ω = z) fun ω ω' e => congrArg (· = z) (hY' ω ω' e)
  rw [hP, hQ, ← aux_sym_1069.aux_eq_lem_14729 h]
  exact aux_sym_1069.aux_eq_lem_4678 fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem of_finset_lem_76 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {I I' : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247))
    (h' : DependsOn Z' (I' : Set aux_sym_247)) (hd : Disjoint I I') : Indep Z Z' :=
  ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => aux_sym_1069.eq_of_finset_lem_208 (aux_sym_1069.aux_lem_12682 h (aux_sym_1069.aux_lem_24822 Z (· = c)))
    (aux_sym_1069.aux_lem_12682 h' (aux_sym_1069.aux_lem_24822 Z' (· = z))) hd⟩

theorem Indep.aux_lem_58 {Z₁ : aux_sym_1797 → Γ} {Z₂ : aux_sym_1797 → Δ} {Z₃ : aux_sym_1797 → Θ} (h : Indep Z₁ (aux_sym_352 Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep (aux_sym_352 Z₁ Z₂) Z₃ ∧ Indep Z₂ (aux_sym_352 Z₁ Z₃) := by
  have all : ∀ a b c, aux_sym_297 (fun ω => Z₁ ω = a ∧ aux_sym_352 Z₂ Z₃ ω = (b, c)) =
      aux_sym_297 (fun ω => Z₁ ω = a) * (aux_sym_297 (fun ω => Z₂ ω = b) * aux_sym_297 fun ω => Z₃ ω = c) := fun a b c => by
    rw [h.2.2, ← h'.2.2]
    exact congrArg _ (aux_sym_1069.aux_eq_lem_4678 fun ω => Prod.ext_iff)
  have h₂ := h.mono (aux_sym_1069.aux_lem_22342 Z₁) (aux_sym_1069.aux_sym_10186 Z₂ Z₃)
  have h₃ := h.mono (aux_sym_1069.aux_lem_22342 Z₁) (aux_sym_1069.aux_sym_2975 Z₂ Z₃)
  refine ⟨⟨h.1.aux_sym_352 h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩, h'.1, h.1.aux_sym_352 h'.2.1, fun b ⟨a, c⟩ => ?_⟩
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₂.2.2, mul_assoc, ← all]
    exact aux_sym_1069.aux_eq_lem_4678 fun ω => and_assoc
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₃.2.2, mul_left_comm, ← all]
    exact aux_sym_1069.aux_eq_lem_4678 fun ω => and_left_comm

theorem Indep.aux_sym_4519 [Fintype Γ] {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    AuxNs2909 (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have loc : Loc fun ω => e (Z ω) (E ω) := (h.1.aux_sym_352 h.2.1).comp fun x => e x.2 x.1
  have aux_sym_9001 : ∀ c z, aux_sym_297 (fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) = 1 / Fintype.card Γ * aux_sym_297 fun ω => Z ω = z := by
    intro c z
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact aux_sym_1069.aux_eq_lem_4678 fun ω => and_congr_left fun hz => by rw [hz, Equiv.eq_symm_apply]
  have aux_sym_4795 : AuxNs2909 fun ω => e (Z ω) (E ω) := by
    refine ⟨loc, fun c => ?_⟩
    obtain ⟨s, hs⟩ := aux_sym_1069.aux_sym_7059 h.2.1
    rw [← aux_sym_1069.sum_eq_of_finset_lem_43 h.2.1 (A := fun ω => e (Z ω) (E ω) = c) (loc.comp (· = c)) fun ω _ => hs ω,
      Finset.sum_congr rfl fun z _ => (aux_sym_1069.aux_eq_lem_4678 fun ω => and_comm).trans (aux_sym_9001 c z),
      ← Finset.mul_sum, aux_sym_1069.sum_eq_lem_669 h.2.1 hs, mul_one]
  exact ⟨aux_sym_4795, loc, h.2.1, fun c z => by rw [aux_sym_9001, aux_sym_4795.2]⟩

namespace aux_sym_1069
theorem of_finset_lem_367 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} {I : σ → Finset aux_sym_247}
    (h : ∀ α, DependsOn (Z α) (I α : Set aux_sym_247)) (hd : Pairwise fun α β => Disjoint (I α) (I β)) : AuxNs2970 Z := by
  classical
  refine ⟨fun α => ⟨I α, h α⟩, fun c => ?_⟩
  have key : ∀ s : Finset σ, aux_sym_297 (fun ω => ∀ α ∈ s, Z α ω = c α) = ∏ α ∈ s, aux_sym_297 fun ω => Z α ω = c α := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using aux_eq_lem_2827 fun _ => trivial
    | insert α s hα ih =>
      have dep : DependsOn (fun ω => ∀ β ∈ s, Z β ω = c β) ((s.biUnion I : Finset aux_sym_247) : Set aux_sym_247) :=
        fun ω ω' e => propext (forall₂_congr fun β hβ => by
          rw [h β fun n hn => e n (Finset.mem_biUnion.2 ⟨β, hβ, hn⟩)])
      rw [Finset.prod_insert hα, ← ih, ← eq_of_finset_lem_208 (aux_lem_12682 (h α) (aux_lem_24822 _ (· = c α))) dep
        ((Finset.disjoint_biUnion_right ..).2 fun β hβ => hd fun e => hα (e ▸ hβ))]
      exact aux_eq_lem_4678 fun ω => Finset.forall_mem_insert ..
  simpa using key Finset.univ

theorem aux_lem_28442 {Z : aux_sym_1797 → Γ} (h : Loc Z) (g : auxDef_4947) : AuxNs2429 (aux_decl_574 g Z) Z := fun c => aux_eq_lem_7317 g (h.comp (· = c))

theorem aux_lem_22646 [Fintype Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 E) (h' : AuxNs2909 E') : AuxNs2429 E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm

theorem aux_lem_3397 {Z Y : aux_sym_1797 → Γ} {Z' Y' : aux_sym_1797 → Δ} (h : Indep Z Z') (h' : Indep Y Y') (l : AuxNs2429 Z Y)
    (l' : AuxNs2429 Z' Y') : AuxNs2429 (aux_sym_352 Z Z') (aux_sym_352 Y Y') := fun ⟨c, z⟩ => by
  simp only [Prod.mk.injEq]
  rw [h.2.2, h'.2.2, l, l']
end aux_sym_1069

end aux_sym_4249.aux_sym_1256
