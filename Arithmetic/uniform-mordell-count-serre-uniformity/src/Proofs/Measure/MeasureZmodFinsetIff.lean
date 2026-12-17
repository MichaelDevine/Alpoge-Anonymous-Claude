module

public import Proofs.Measure.MeasureFinsetCardEq
import Proofs.Finset.FinsetIff

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable {Γ Δ Θ : Type}

namespace aux_sym_1069
theorem iff_of_finset_lem_31 {J : Finset aux_sym_247} {E : aux_sym_1797 → Γ} : (aux_sym_788.aux_decl_51 J).Is E ↔ Setoid.ker E = aux_sym_3124 J := Iff.rfl

theorem aux_sym_10659 {J : Finset aux_sym_247} {E : aux_sym_1797 → Γ} (h : (aux_sym_788.aux_decl_51 J).Is E) : DependsOn E (J : Set aux_sym_247) :=
  iff_of_finset_lem_54.2 (iff_of_finset_lem_31.1 h).ge

theorem of_finset_card_lem_16 [Fintype Γ] {J : Finset aux_sym_247} {E : aux_sym_1797 → Γ} (h : (aux_sym_788.aux_decl_51 J).Is E)
    (card : Fintype.card (finsetDef_426 J) = Fintype.card Γ) : AuxNs2909 E := by
  have inj : Function.Injective fun x => E (aux_sym_383 J x) := fun x y e => by
    have : aux_sym_3124 J (aux_sym_383 J x) (aux_sym_383 J y) := (iff_of_finset_lem_31.1 h).le e
    exact (eq_of_finset_lem_205 J x).symm.trans (Eq.trans this (eq_of_finset_lem_205 J y))
  have := aux_lem_17925 (of_finset_lem_335 J) (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, card⟩))
  simpa only [Equiv.ofBijective_apply, eq_of_finset_lem_437 (aux_sym_10659 h)] using this

theorem card_eq_lem_80 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (finsetDef_426 {aux_sym_225 q l}) = q := by
  rw [Fintype.card_pi, Finset.prod_coe_sort {aux_sym_225 q l} fun n => Fintype.card (Fin (AuxClass.size n)),
    Finset.prod_singleton, Fintype.card_fin]
  exact Nat.sub_add_cancel hq

theorem finset_card_eq_lem_30 (I : Finset aux_sym_247) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset aux_sym_247, Disjoint I J ∧ Fintype.card (finsetDef_426 J) = q := by
  rcases (Nat.succ_le_of_lt hq).eq_or_lt with rfl | hq
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp⟩
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨{aux_sym_225 q l}, Finset.disjoint_singleton_right.2 fun h => hl (Finset.mem_image_of_mem Prod.snd h),
    card_eq_lem_80 hq l⟩
end aux_sym_1069

theorem aux_lem_31689 (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset aux_sym_247) :
    ∃ (E : aux_sym_1797 → Γ) (J : Finset aux_sym_247), Disjoint I J ∧ AuxNs2909 E ∧ (aux_sym_788.aux_decl_51 J).Is E := by
  obtain ⟨J, hd, card⟩ := aux_sym_1069.finset_card_eq_lem_30 I (Fintype.card_pos (α := Γ))
  let e := Fintype.equivOfCardEq card
  exact ⟨fun ω => e (aux_sym_9859 J ω), J, hd, aux_sym_1069.aux_lem_17925 (of_finset_lem_335 J) e, Setoid.ext fun _ _ => e.injective.eq_iff⟩

theorem aux_lem_9289 (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : aux_sym_1797 → Δ} (h : Loc Z) :
    ∃ E : aux_sym_1797 → Γ, AuxNs2909 E ∧ Indep E Z :=
  let ⟨I, hI⟩ := h
  let ⟨E, _, hd, hE, aux_sym_5952⟩ := aux_lem_31689 Γ I
  ⟨E, hE, of_finset_lem_76 (aux_sym_1069.aux_sym_10659 aux_sym_5952) hI hd.symm⟩

namespace aux_sym_1069
theorem aux_eq_lem_2913 {X : Type} [Fintype X] (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    aux_sym_10343.aux_sym_297 (fun x : {x // p x} => q x) * aux_sym_10343.aux_sym_297 p = aux_sym_10343.aux_sym_297 fun x => q x ∧ p x := by
  classical
  have pos : (Fintype.card {x // p x} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold aux_sym_10343.aux_sym_297
  rw [← Fintype.card_subtype p, div_mul_div_cancel₀ pos]
  congr 2
  exact Finset.card_bij (fun x _ => x.1) (fun x hx => by simpa [x.2] using hx) (fun _ _ _ _ => Subtype.ext)
    fun x hx => by simpa [and_comm] using hx

theorem aux_lem_21860 {Z' : aux_sym_1797 → Δ} {E : aux_sym_1797 → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset aux_sym_247) :
    ∃ (φ : Set.range E → aux_sym_1797 → Δ) (J : Finset aux_sym_247), Disjoint I J ∧ (∀ e, DependsOn (φ e) (J : Set aux_sym_247)) ∧
      ∀ e z, aux_sym_297 (fun ω => φ e ω = z) * aux_sym_297 (fun ω => E ω = e) = aux_sym_297 fun ω => Z' ω = z ∧ E ω = e := by
  classical
  obtain ⟨K, hK', hK⟩ := finset_exists_lem_9 h' hE
  have := hE.aux_lem_204.fintype
  let fib : Set.range E → Type := fun e => {x : finsetDef_426 K // E (aux_sym_383 K x) = e}
  have : ∀ e, Nonempty (fib e) := fun ⟨_, ω, e⟩ => ⟨⟨aux_sym_9859 K ω, (eq_of_finset_lem_437 hK ω).trans e⟩⟩
  obtain ⟨T, J, hd, hT, aux_sym_5952⟩ := aux_lem_31689 (∀ e, fib e) I
  refine ⟨fun e ω => Z' (aux_sym_383 K (T ω e).1), J, hd,
    fun e => aux_lem_12682 (aux_sym_10659 aux_sym_5952) (aux_lem_24822 T fun t => Z' (aux_sym_383 K (t e).1)), fun e z => ?_⟩
  rw [aux_eq_lem_2616 ((aux_iff_lem_1763 (E := fun e ω => T ω e)).1 hT |>.1 e) fun x => Z' (aux_sym_383 K x.1) = z,
    eq_of_finset_lem_196 (aux_lem_12682 hK (aux_lem_24822 E (· = e.1))),
    eq_of_finset_lem_196 (I := K) fun ω ω' eq => congrArg₂ (fun a b => a = z ∧ b = e.1) (hK' eq) (hK eq)]
  exact aux_eq_lem_2913 (fun x => E (aux_sym_383 K x) = e) fun x => Z' (aux_sym_383 K x) = z
end aux_sym_1069

theorem AuxNs6388.aux_lem_28708 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {E : aux_sym_1797 → Θ} (h : AuxNs6388 Z Z' E) (hE : auxDef_10189 E Z)
    {I : Finset aux_sym_247} (hI : DependsOn Z (I : Set aux_sym_247)) : ∃ (g : auxDef_4947) (I₁ : Finset aux_sym_247), Disjoint I I₁ ∧
      aux_decl_574 g Z = Z ∧ auxDef_10189 (aux_decl_574 g Z') (aux_sym_352 E (aux_sym_9859 I₁)) := by
  obtain ⟨aux_sym_5944, hZ', h_step_4305, cond⟩ := h
  obtain ⟨φ, J, hd, dep, law⟩ := aux_sym_1069.aux_lem_21860 hZ' h_step_4305 I
  let Y : aux_sym_1797 → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : auxDef_10189 Y (aux_sym_352 E (aux_sym_9859 J)) := fun ω ω' e => by
    have e₁ : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst e)
    simp only [Y, e₁]
    exact dep _ (AuxNs2836.aux_iff_lem_2007.1 (congrArg Prod.snd e))
  have aux_sym_1626 : AuxNs2429 (aux_sym_352 Z Z') (aux_sym_352 Z Y) := fun ⟨c, z⟩ => by
    simp only [Prod.mk.injEq]
    by_cases hc : ∃ h_step_36316, Z h_step_36316 = c
    swap
    · rw [aux_sym_1069.aux_eq_zero_lem_86 fun ω hω => hc ⟨ω, hω.1⟩, aux_sym_1069.aux_eq_zero_lem_86 fun ω hω => hc ⟨ω, hω.1⟩]
    obtain ⟨h_step_36316, rfl⟩ := hc
    have e₁ : aux_sym_297 (fun ω => Z ω = Z h_step_36316 ∧ Z' ω = z) = aux_sym_297 fun ω => Z ω = Z h_step_36316 ∧ Z' ω = z ∧ E ω = E h_step_36316 :=
      aux_sym_1069.aux_eq_lem_4678 fun ω => and_congr_right fun e => (and_iff_left (hE _ _ e)).symm
    have e₂ : aux_sym_297 (fun ω => Z ω = Z h_step_36316 ∧ E ω = E h_step_36316) = aux_sym_297 fun ω => Z ω = Z h_step_36316 :=
      aux_sym_1069.aux_eq_lem_4678 fun ω => and_iff_left_of_imp (hE _ _)
    have e₃ : aux_sym_297 (fun ω => Z ω = Z h_step_36316 ∧ Y ω = z) = aux_sym_297 fun ω => Z ω = Z h_step_36316 ∧ φ ⟨E h_step_36316, h_step_36316, rfl⟩ ω = z :=
      aux_sym_1069.aux_eq_lem_4678 fun ω => and_congr_right fun e => by
        have : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E h_step_36316, h_step_36316, rfl⟩ := Subtype.ext (hE _ _ e)
        simp only [Y, this]
    refine mul_right_cancel₀ (aux_sym_1069.aux_lt_lem_964 (A := fun ω => E ω = E h_step_36316) (h_step_4305.comp (· = E h_step_36316)) rfl).ne' ?_
    rw [e₁, cond, e₂, e₃, (of_finset_lem_76 hI (dep _) hd).2.2, mul_assoc, law]
  obtain ⟨g, hg, hg'⟩ := aux_sym_1069.aux_lem_2523 (aux_sym_5944.aux_sym_352 hZ') (aux_sym_5944.aux_sym_352 ((h_step_4305.aux_sym_352 (aux_sym_1069.of_finset_lem_390 J)).aux_decl_1006 hY)) aux_sym_1626
  exact ⟨g, J, hd, hg, hg' ▸ hY⟩

namespace aux_sym_1069
theorem aux_lem_25213 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.Is Z) (g : auxDef_4947) : (B.move g).Is (aux_decl_574 g Z) :=
  congrArg (aux_sym_384.move g.1) h
theorem aux_lem_12206 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.auxDef_12924 Z) (g : auxDef_4947) : (B.move g).auxDef_12924 (aux_decl_574 g Z) :=
  AuxNs2836.aux_mono_lem_44 g.1 h
theorem aux_lem_32473 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.auxDef_7216 Z) (g : auxDef_4947) : (B.move g).auxDef_7216 (aux_decl_574 g Z) :=
  ⟨h.1.aux_decl_574 g, AuxNs2836.aux_mono_lem_44 g.1 h.2⟩
theorem aux_eq_lem_16123 (B : aux_sym_788) : B.move B.g⁻¹ = aux_sym_788.aux_decl_51 B.I := by
  rw [aux_sym_788.move, inv_mul_cancel, aux_sym_788.aux_decl_51]

theorem of_finset_lem_126 {I J : Finset aux_sym_247} (hd : Disjoint I J) {Z : aux_sym_1797 → Γ} (h : DependsOn Z (J : Set aux_sym_247)) :
    (aux_sym_788.aux_decl_51 I).auxDef_7216 Z :=
  ⟨⟨J, h⟩, fun _ _ e => h fun n hn => AuxNs2836.aux_sym_8342.1 e n (Finset.disjoint_right.1 hd hn)⟩

theorem eq_of_finset_lem_217 {I J : Finset aux_sym_247} (hd : Disjoint I J) : aux_sym_90 I = aux_sym_3124 J ⊓ aux_sym_90 (I ∪ J) := by
  refine le_antisymm (le_inf ?_ (AuxNs2836.aux_le_lem_2711 Finset.subset_union_left)) ?_
  · exact fun _ _ e => AuxNs2836.aux_iff_lem_2007.2 fun n hn => AuxNs2836.aux_sym_8342.1 e n (Finset.disjoint_right.1 hd hn)
  · rw [← Finset.union_sdiff_cancel_left hd]
    simpa using AuxNs2836.aux_le_lem_9217 (I := I) (I' := I ∪ J)

theorem eq_of_finset_lem_23 [Fintype Γ] {I J : Finset aux_sym_247} (hd : Disjoint I J) {X Y : aux_sym_1797 → Γ}
    (hX : (aux_sym_788.aux_decl_51 I).Is X) (hY : (aux_sym_788.aux_decl_51 J).Is Y) (h_step_15480 : AuxNs2909 X) (h_step_16412 : AuxNs2909 Y) :
    ∃ g : auxDef_4947, aux_decl_574 g Y = X ∧ (aux_sym_90 J).move g.1 = aux_sym_90 I := by
  have dX := aux_sym_10659 hX
  have aux_sym_5730 := aux_sym_10659 hY
  have ind := of_finset_lem_76 dX aux_sym_5730 hd
  obtain ⟨g, aux_sym_9758, hg⟩ := conj (Finset.union_comm J I ▸ aux_lem_1273 aux_sym_5730 dX) (aux_lem_1273 dX aux_sym_5730)
    (aux_lem_3397 ind.symm ind (aux_lem_22646 h_step_16412 h_step_15480) (aux_lem_22646 h_step_15480 h_step_16412))
  have hXY : aux_decl_574 g X = Y := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), ?_⟩
  rw [eq_of_finset_lem_217 hd.symm, aux_sym_384.aux_eq_lem_387, Finset.union_comm J I, aux_sym_9758.eq_of_finset_lem_403.2, ← iff_of_finset_lem_31.1 hX, ← aux_eq_lem_11065, hXY,
    iff_of_finset_lem_31.1 hY, ← eq_of_finset_lem_217 hd]

theorem aux_eq_lem_1624 [Fintype Γ] {B B' : aux_sym_788} {X Y : aux_sym_1797 → Γ} (hX : B.Is X) (hY : B'.Is Y) (h_step_15480 : AuxNs2909 X)
    (h_step_16412 : AuxNs2909 Y) : ∃ g : auxDef_4947, aux_decl_574 g Y = X ∧ (B'.move g).aux_sym_5928 = B.aux_sym_5928 := by
  have : Nonempty Γ := ⟨X 0⟩
  obtain ⟨E, J, hd, aux_sym_1326, hE⟩ := aux_lem_31689 Γ (B.I ∪ B'.I)
  rw [Finset.disjoint_union_left] at hd
  obtain ⟨g, hg, cg⟩ := eq_of_finset_lem_23 hd.1 (aux_eq_lem_16123 B ▸ aux_lem_25213 hX B.g⁻¹) hE (h_step_15480.aux_decl_574 _) aux_sym_1326
  obtain ⟨k, hk, aux_sym_3549⟩ := eq_of_finset_lem_23 hd.2.symm hE (aux_eq_lem_16123 B' ▸ aux_lem_25213 hY B'.g⁻¹) aux_sym_1326 (h_step_16412.aux_decl_574 _)
  refine ⟨B.g * (g * (k * B'.g⁻¹)), ?_, ?_⟩
  · rw [aux_eq_lem_8772, aux_eq_lem_8772, aux_eq_lem_8772, hk, hg, aux_eq_lem_2021]
  · change aux_sym_384.move B.g.1 (aux_sym_384.move g.1 (aux_sym_384.move k.1 (B'.move B'.g⁻¹).aux_sym_5928)) = _
    rw [aux_eq_lem_16123]
    exact congrArg (aux_sym_384.move B.g.1) ((congrArg (aux_sym_384.move g.1) aux_sym_3549).trans cg)

theorem eq_of_finset_lem_153 (I J : Finset aux_sym_247) : aux_sym_3124 (I ∪ J) = aux_sym_3124 I ⊓ aux_sym_3124 J :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, AuxNs2836.aux_iff_lem_2007, Finset.forall_mem_union]
end aux_sym_1069

theorem Indep.aux_lem_17258 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') : ∃ B : aux_sym_788, B.auxDef_12924 Z ∧ B.auxDef_7216 Z' := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨k, J, hd, aux_sym_5952⟩ := aux_sym_1069.finset_exists_lem_12 h.2.1 I
  have ind := of_finset_lem_76 hI aux_sym_5952 hd
  obtain ⟨g, hg, hg'⟩ := aux_sym_1069.aux_lem_2523 (ind.1.aux_sym_352 ind.2.1) (h.1.aux_sym_352 h.2.1)
    (aux_sym_1069.aux_lem_3397 ind h (fun _ => rfl) (aux_sym_1069.aux_lem_28442 h.2.1 k))
  have on : (aux_sym_788.aux_decl_51 I).auxDef_12924 Z := iff_of_finset_lem_54.1 hI
  exact ⟨(aux_sym_788.aux_decl_51 I).move g, hg ▸ aux_sym_1069.aux_lem_12206 on g, hg' ▸ aux_sym_1069.aux_lem_32473 (aux_sym_1069.of_finset_lem_126 hd aux_sym_5952) g⟩

theorem AuxNs2909.aux_lem_17258 [Fintype Γ] {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h : Indep E Z) :
    ∃ B : aux_sym_788, B.Is E ∧ B.auxDef_7216 Z := by
  have : Nonempty Γ := ⟨E 0⟩
  obtain ⟨I, hI⟩ := h.2.1
  obtain ⟨E₀, J, hd, u₀, aux_sym_5952⟩ := aux_lem_31689 Γ I
  have ind := of_finset_lem_76 (aux_sym_1069.aux_sym_10659 aux_sym_5952) hI hd.symm
  obtain ⟨g, hg, hg'⟩ := aux_sym_1069.aux_lem_2523 (ind.1.aux_sym_352 ind.2.1) (h.1.aux_sym_352 h.2.1)
    (aux_sym_1069.aux_lem_3397 ind h (aux_sym_1069.aux_lem_22646 u₀ hE) fun _ => rfl)
  exact ⟨(aux_sym_788.aux_decl_51 J).move g, hg ▸ aux_sym_1069.aux_lem_25213 aux_sym_5952 g, hg' ▸ aux_sym_1069.aux_lem_32473 (aux_sym_1069.of_finset_lem_126 hd.symm hI) g⟩

theorem aux_sym_788.aux_lem_18055 [Fintype Γ] [Fintype Δ] {B : aux_sym_788} {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : B.Is (aux_sym_352 E E'))
    (hu : AuxNs2909 (aux_sym_352 E E')) : ∃ B₁ B₂, B.AuxStruct11 B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  have : Nonempty Γ := ⟨E 0⟩
  have : Nonempty Δ := ⟨E' 0⟩
  obtain ⟨Y, J, -, h_step_16412, hY⟩ := aux_lem_31689 Γ ∅
  obtain ⟨Y', J', hd, h_step_8485, hY'⟩ := aux_lem_31689 Δ J
  have h_step_21066 : (aux_sym_788.aux_decl_51 (J ∪ J')).Is (aux_sym_352 Y Y') := by
    rw [aux_sym_1069.iff_of_finset_lem_31, aux_sym_1069.eq_of_finset_lem_153, ← aux_sym_1069.iff_of_finset_lem_31.1 hY, ← aux_sym_1069.iff_of_finset_lem_31.1 hY']
    exact Setoid.ext fun _ _ => Prod.ext_iff
  obtain ⟨g, hg, aux_sym_5928⟩ := aux_sym_1069.aux_eq_lem_1624 h h_step_21066 hu
    (aux_sym_3104.2 ⟨h_step_16412, h_step_8485, of_finset_lem_76 (aux_sym_1069.aux_sym_10659 hY) (aux_sym_1069.aux_sym_10659 hY') hd⟩)
  have e : aux_decl_574 g Y = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have e' : aux_decl_574 g Y' = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  exact ⟨⟨g, J⟩, ⟨g, J'⟩, ⟨g, J, J', hd, rfl, rfl, rfl, rfl, h.symm.trans (hg ▸ aux_sym_1069.aux_lem_25213 h_step_21066 g), aux_sym_5928.symm⟩,
    e ▸ aux_sym_1069.aux_lem_25213 hY g, e' ▸ aux_sym_1069.aux_lem_25213 hY' g⟩

theorem aux_sym_788.Is.aux_decl_367 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.Is Z) : Loc Z :=
  ((aux_sym_1069.of_finset_lem_390 B.I).aux_decl_574 B.g).aux_decl_1006 fun _ _ e => Eq.ge h e

theorem aux_lem_19882 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (aux_sym_788.aux_decl_51 {aux_sym_225 q l}).Is (aux_sym_271 q l) := by
  have lt : ∀ ω : aux_sym_1797, (ω (aux_sym_225 q l) : ℕ) < q := fun ω => (ω (aux_sym_225 q l)).2.trans_eq (Nat.sub_add_cancel hq)
  refine aux_sym_1069.iff_of_finset_lem_31.2 (Setoid.ext fun ω ω' => ?_)
  rw [AuxNs2836.aux_iff_lem_2007, Setoid.ker_def, aux_sym_271, aux_sym_271, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
    Nat.mod_eq_of_lt (lt ω'), Fin.val_inj]
  simp

theorem aux_lem_25377 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    AuxNs2909 fun ω α => aux_sym_271 q (i α) ω :=
  aux_iff_lem_1763.2 ⟨fun _ => aux_sym_1069.of_finset_card_lem_16 (aux_lem_19882 hq _) ((aux_sym_1069.card_eq_lem_80 hq _).trans (ZMod.card q).symm),
    aux_sym_1069.of_finset_lem_367 (fun α => aux_sym_1069.aux_sym_10659 (aux_lem_19882 hq (i α))) fun _ _ ne =>
      Finset.disjoint_singleton.2 fun e => ne (i.injective (congrArg Prod.snd e))⟩

theorem aux_sym_788.aux_lem_4483 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {B : aux_sym_788}
    {E : σ → aux_sym_1797 → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : AuxNs2909 fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : auxDef_4947, (∀ α, aux_decl_574 g (aux_sym_271 q (i α)) = E α) ∧
      (aux_sym_788.mk g (Finset.univ.image fun α => aux_sym_225 q (i α))).aux_sym_5928 = B.aux_sym_5928 := by
  have names : (aux_sym_788.aux_decl_51 (Finset.univ.image fun α => aux_sym_225 q (i α))).Is fun ω α => aux_sym_271 q (i α) ω := by
    refine aux_sym_1069.iff_of_finset_lem_31.2 (Setoid.ext fun ω ω' => ?_)
    rw [AuxNs2836.aux_iff_lem_2007, Finset.forall_mem_image, Setoid.ker_def, funext_iff]
    refine forall_congr' fun α => ?_
    have := Setoid.ext_iff.1 (aux_sym_1069.iff_of_finset_lem_31.1 (aux_lem_19882 hq (i α))) ω ω'
    rw [AuxNs2836.aux_iff_lem_2007] at this
    simpa using this
  obtain ⟨g, hg, aux_sym_5928⟩ := aux_sym_1069.aux_eq_lem_1624 hB names hE (aux_lem_25377 hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, aux_sym_5928⟩

end aux_sym_4249.aux_sym_1256
