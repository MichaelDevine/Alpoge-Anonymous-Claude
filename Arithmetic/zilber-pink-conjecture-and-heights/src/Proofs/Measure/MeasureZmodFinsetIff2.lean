module

public import Proofs.Measure.MeasureSubgroupFinsetEq

import Proofs.Finset.FinsetIff3

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

variable {Γ Δ Θ : Type}

namespace aux_sym_1069

theorem iff_of_finset_lem_31 {J : Finset aux_sym_247} {E : aux_sym_1797 → Γ} :
    (aux_sym_788.aux_decl_51 J).Is E ↔ Setoid.ker E = aux_sym_3124 J := Iff.rfl

theorem aux_sym_10659 {J : Finset aux_sym_247} {E : aux_sym_1797 → Γ} (h : (aux_sym_788.aux_decl_51 J).Is E) : DependsOn E
    (J : Set aux_sym_247) := by
  intro x y hxy
  have aux_sym_5181 : (aux_sym_3124 J) x y := funext fun n : J => hxy n n.2
  rwa [← iff_of_finset_lem_31.mp h] at aux_sym_5181

theorem of_finset_card_lem_16 [Fintype Γ] {J : Finset aux_sym_247} {E : aux_sym_1797 → Γ} (h : (aux_sym_788.aux_decl_51 J).Is E)
    (card : Fintype.card (finsetDef_426 J) = Fintype.card Γ) : AuxNs2909 E := by
  let f : finsetDef_426 J → Γ := fun x => E (aux_sym_383 J x)
  have hf : Function.Injective f := fun x y hxy => by
    have h_step_45446 : aux_sym_9859 J (aux_sym_383 J x) = aux_sym_9859 J (aux_sym_383 J y) := (iff_of_finset_lem_31.mp h ▸ hxy : aux_sym_3124 J _ _)
    rwa [eq_of_finset_lem_205, eq_of_finset_lem_205] at h_step_45446
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, card⟩)
  have h_step_12015 : E = fun ω => e (aux_sym_9859 J ω) := funext fun ω => (eq_of_finset_lem_437 (aux_sym_10659 h) ω).symm
  exact h_step_12015 ▸ aux_lem_17925 (of_finset_lem_335 J) e

theorem card_eq_lem_80 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (finsetDef_426 {aux_sym_225 q l}) = q := by
  simp; exact Nat.sub_add_cancel hq

theorem finset_card_eq_lem_30 (I : Finset aux_sym_247) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset aux_sym_247, Disjoint I J ∧ Fintype.card (finsetDef_426 J) = q := by
  rcases Nat.lt_or_ge q 2 with h | h
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp; omega⟩
  · exact ⟨{aux_sym_225 q ((I.image Prod.snd).sup id + 1)}, Finset.disjoint_singleton_right.mpr fun hmem =>
      Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd hmem)),
      card_eq_lem_80 h _⟩

end aux_sym_1069

theorem aux_lem_31689 (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset aux_sym_247) :
    ∃ (E : aux_sym_1797 → Γ) (J : Finset aux_sym_247), Disjoint I J ∧ AuxNs2909 E ∧ (aux_sym_788.aux_decl_51 J).Is E := by
  obtain ⟨J, hIJ, hcard⟩ := aux_sym_1069.finset_card_eq_lem_30 I (Fintype.card_pos (α := Γ))
  let e : aux_sym_1069.finsetDef_426 J ≃ Γ := Fintype.equivOfCardEq hcard
  have his : (aux_sym_788.aux_decl_51 J).Is fun ω => e (aux_sym_9859 J ω) :=
    aux_sym_1069.iff_of_finset_lem_31.mpr (by ext x y; exact e.injective.eq_iff)
  exact ⟨_, J, hIJ, aux_sym_1069.of_finset_card_lem_16 his hcard, his⟩

theorem aux_lem_9289 (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : aux_sym_1797 → Δ} (h : Loc Z) :
    ∃ E : aux_sym_1797 → Γ, AuxNs2909 E ∧ Indep E Z := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨E, J, hIJ, hunif, his⟩ := aux_lem_31689 Γ I
  exact ⟨E, hunif, of_finset_lem_76 (aux_sym_1069.aux_sym_10659 his) hI hIJ.symm⟩

namespace aux_sym_1069

theorem aux_eq_lem_2913 {X : Type} [Fintype X]
    (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    aux_sym_10343.aux_sym_297 (fun x : {x // p x} => q x) * aux_sym_10343.aux_sym_297 p = aux_sym_10343.aux_sym_297 fun x => q x ∧ p x := by
  classical
  have hpos := (Fintype.card_pos (α := { x // p x })).ne'
  unfold aux_sym_10343.aux_sym_297
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter p q).trans
      (Equiv.subtypeEquivRight fun _ => and_comm))]
  field_simp

private theorem aux_sym_4601 {Z : aux_sym_1797 → Δ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247))
    (P : Δ → Prop) :
    aux_sym_297 (fun ω => P (Z ω)) = aux_sym_10343.aux_sym_297 fun x : finsetDef_426 I => P (Z (aux_sym_383 I x)) := by
  rw [eq_of_finset_lem_196 fun ω ω' hh => congrArg P (h hh)]; unfold finsetDef_295; congr 1

private theorem aux_iff_lem_1134 {p : aux_sym_247 → Prop} {ω ω' : aux_sym_1797} :
    Setoid.ker (fun (ω : aux_sym_1797) (n : {n // p n}) => ω n) ω ω' ↔ ∀ n, p n → ω n = ω' n :=
  Setoid.ker_def.trans (funext_iff.trans ⟨fun h n hn => h ⟨n, hn⟩, fun h n => h n n.2⟩)

theorem aux_lem_21860 {Z' : aux_sym_1797 → Δ} {E : aux_sym_1797 → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset aux_sym_247) :
    ∃ (φ : Set.range E → aux_sym_1797 → Δ) (J : Finset aux_sym_247), Disjoint I J ∧
        (∀ e, DependsOn (φ e) (J : Set aux_sym_247)) ∧
      ∀ e z, aux_sym_297 (fun ω => φ e ω = z) * aux_sym_297 (fun ω => E ω = e) = aux_sym_297 fun ω => Z' ω = z ∧ E ω = e := by
  classical
  have : Fintype (Set.range E) := (Loc.aux_lem_204 hE).fintype
  obtain ⟨K, hK⟩ := Loc.aux_sym_352 h' hE
  have h_step_8498 : DependsOn E (K : Set aux_sym_247) := fun _ _ h => congrArg Prod.snd (hK h)
  have _ : ∀ e : Set.range E, Nonempty {x : finsetDef_426 K // E (aux_sym_383 K x) = e} :=
    fun ⟨_, ω, he⟩ => ⟨⟨aux_sym_9859 K ω, (eq_of_finset_lem_437 h_step_8498 ω).trans he⟩⟩
  obtain ⟨T, J, hIJ, hT, h_step_39332⟩ := aux_lem_31689
    ((e : Set.range E) → {x : finsetDef_426 K // E (aux_sym_383 K x) = e}) I
  refine ⟨fun e ω => Z' (aux_sym_383 K (T ω e).1), J, hIJ, fun e ω ω' h => congrArg
    (fun t => Z' (aux_sym_383 K (t e).1)) (aux_sym_10659 h_step_39332 h), fun e z => ?_⟩
  rw [aux_eq_lem_2616 (((aux_iff_lem_1763 (E := fun α ω => T ω α)).1 hT).1 e)
      (fun x => Z' (aux_sym_383 K x.1) = z),
    aux_sym_4601 h_step_8498 (· = e.1), aux_sym_4601 (Z := aux_sym_352 Z' E) hK (fun c => c.1 = z ∧ c.2 = e.1)]
  convert aux_eq_lem_2913 (fun x => E (aux_sym_383 K x) = e.1) (fun x => Z' (aux_sym_383 K x) = z) using 2

end aux_sym_1069

theorem AuxNs6388.aux_lem_28708 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {E : aux_sym_1797 → Θ} (h : AuxNs6388 Z Z' E)
    (hE : auxDef_10189 E Z)
    {I : Finset aux_sym_247} (hI : DependsOn Z (I : Set aux_sym_247)) : ∃ (g : auxDef_4947) (I₁ : Finset aux_sym_247),
        Disjoint I I₁ ∧
      aux_decl_574 g Z = Z ∧ auxDef_10189 (aux_decl_574 g Z') (aux_sym_352 E (aux_sym_9859 I₁)) := by
  obtain ⟨aux_sym_5944, hZ', h_step_42058, h_step_28198⟩ := h
  obtain ⟨φ, J, hIJ, h_step_9908, hφ⟩ := aux_sym_1069.aux_lem_21860 hZ' h_step_42058 I
  let Y : aux_sym_1797 → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : auxDef_10189 Y (aux_sym_352 E (aux_sym_9859 J)) := fun ω ω' h => by
    have he : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst h)
    exact (congrArg (φ · ω) he).trans (h_step_9908 _ fun n hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩)
  suffices h_step_25479 : AuxNs2429 (aux_sym_352 Z Z') (aux_sym_352 Z Y) by
    obtain ⟨g, hg, hg'⟩ := aux_sym_1069.aux_lem_2523 (Loc.aux_sym_352 aux_sym_5944 hZ')
      (Loc.aux_sym_352 aux_sym_5944 (Loc.aux_decl_1006 (Loc.aux_sym_352 h_step_42058 (aux_sym_1069.of_finset_lem_390 J)) hY)) h_step_25479
    exact ⟨g, J, hIJ, hg, hg' ▸ hY⟩
  rintro ⟨a, z⟩
  obtain ⟨h_step_36316, rfl⟩ | ha := em (∃ ω, Z ω = a)
  swap
  · rw [aux_sym_1069.aux_eq_zero_lem_86 fun ω h => ha ⟨ω, congrArg Prod.fst h⟩,
      aux_sym_1069.aux_eq_zero_lem_86 fun ω h => ha ⟨ω, congrArg Prod.fst h⟩]
  set e : Set.range E := ⟨E h_step_36316, h_step_36316, rfl⟩
  have h_step_20093 : ∀ ω, Z ω = Z h_step_36316 → Y ω = φ e ω :=
    fun ω h => congrArg (φ · ω) (Subtype.ext (hE ω h_step_36316 h) : (⟨E ω, ω, rfl⟩ : Set.range E) = e)
  have hleft : (aux_sym_297 fun ω => aux_sym_352 Z Z' ω = (Z h_step_36316, z)) =
      aux_sym_297 fun ω => Z ω = Z h_step_36316 ∧ Z' ω = z ∧ E ω = E h_step_36316 := aux_sym_1069.aux_eq_lem_4678 fun ω =>
    ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h, hE ω h_step_36316 (congrArg Prod.fst h)⟩,
      fun h => Prod.ext h.1 h.2.1⟩
  have hright : (aux_sym_297 fun ω => aux_sym_352 Z Y ω = (Z h_step_36316, z)) =
      (aux_sym_297 fun ω => Z ω = Z h_step_36316) * aux_sym_297 fun ω => φ e ω = z := by
    rw [← aux_sym_1069.eq_of_finset_lem_208 (A := fun ω => Z ω = Z h_step_36316)
      (fun ω ω' h => congrArg (· = Z h_step_36316) (hI h)) (fun ω ω' h => congrArg (· = z) (h_step_9908 _ h)) hIJ]
    exact aux_sym_1069.aux_eq_lem_4678 fun ω => ⟨fun h => ⟨congrArg Prod.fst h,
      (h_step_20093 ω (congrArg Prod.fst h)).symm.trans (congrArg Prod.snd h)⟩,
        fun h => Prod.ext h.1 ((h_step_20093 ω h.1).trans h.2)⟩
  have h_step_25909 : (aux_sym_297 fun ω => Z ω = Z h_step_36316) = aux_sym_297 fun ω => Z ω = Z h_step_36316 ∧ E ω = E h_step_36316 :=
    aux_sym_1069.aux_eq_lem_4678 fun ω => ⟨fun h => ⟨h, hE ω h_step_36316 h⟩, And.left⟩
  rw [hleft, hright, h_step_25909]
  refine mul_right_cancel₀ (?_ : 0 < aux_sym_297 fun ω => E ω = E h_step_36316).ne' ?_
  · exact aux_sym_1069.aux_lt_lem_964 (Loc.comp h_step_42058 (· = E h_step_36316)) rfl
  rw [h_step_28198, ← hφ e z, mul_assoc]

namespace aux_sym_1069

theorem aux_lem_25213 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.Is Z) (g : auxDef_4947) : (B.move g).Is (aux_decl_574 g Z) :=
  (aux_eq_lem_11065 g Z).trans (congrArg _ h)

theorem aux_lem_12206 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.auxDef_12924 Z) (g : auxDef_4947) : (B.move g).auxDef_12924 (aux_decl_574 g Z) :=
  ((aux_sym_384.aux_iff_lem_1183 g.1).2 h).trans_eq (aux_eq_lem_11065 g Z).symm

theorem aux_lem_32473 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.auxDef_7216 Z) (g : auxDef_4947) :
    (B.move g).auxDef_7216 (aux_decl_574 g Z) :=
  ⟨Loc.aux_decl_574 h.1 g, ((aux_sym_384.aux_iff_lem_1183 g.1).2 h.2).trans_eq (aux_eq_lem_11065 g Z).symm⟩

theorem aux_eq_lem_16123 (B : aux_sym_788) : B.move B.g⁻¹ = aux_sym_788.aux_decl_51 B.I :=
  congrArg (fun g => (⟨g, B.I⟩ : aux_sym_788)) (inv_mul_cancel B.g)

theorem of_finset_lem_126 {I J : Finset aux_sym_247} (hd : Disjoint I J) {Z : aux_sym_1797 → Γ}
    (h : DependsOn Z (J : Set aux_sym_247)) :
    (aux_sym_788.aux_decl_51 I).auxDef_7216 Z :=
  ⟨⟨J, h⟩, fun {_ _} h' => Setoid.ker_def.2 (h fun n hn =>
    aux_iff_lem_1134.1 h' n (Finset.disjoint_right.1 hd hn))⟩

theorem eq_of_finset_lem_217 {I J : Finset aux_sym_247} (hd : Disjoint I J) : aux_sym_90 I = aux_sym_3124 J ⊓ aux_sym_90 (I ∪ J) := by
  ext ω ω'
  unfold aux_sym_90 aux_sym_3124
  rw [Setoid.inf_iff_and, aux_iff_lem_1134, aux_iff_lem_1134, aux_iff_lem_1134]
  refine ⟨fun h => ⟨fun n hn => h n (Finset.disjoint_right.1 hd hn),
    fun n hn => h n fun hI => hn (Finset.mem_union_left J hI)⟩, fun ⟨aux_sym_5952, hIJ'⟩ n hn => ?_⟩
  exact if h_step_15334 : n ∈ J then aux_sym_5952 n h_step_15334 else hIJ' n (Finset.notMem_union.2 ⟨hn, h_step_15334⟩)

private theorem aux_nonempty_lem_27 {Γ : Type} (Z : aux_sym_1797 → Γ) : Nonempty Γ :=
  ⟨Z fun n => ⟨0, lt_of_lt_of_le two_pos (AuxClass.two_le n)⟩⟩

private theorem aux_sym_3615 {g : Equiv.Perm aux_sym_1797} {K : Finset aux_sym_247} (hg : Renaming g K) :
    aux_sym_384.move g (aux_sym_90 K) = aux_sym_90 K := by
  have e ω : aux_sym_90 K ω (g.symm ω) := by simpa using hg.1 (g.symm ω)
  exact Setoid.ext fun ω ω' => ⟨fun h => ((e ω).trans h).trans ((aux_sym_90 K).symm' (e ω')),
    fun h => ((aux_sym_90 K).symm' (e ω)).trans (h.trans (e ω'))⟩

private theorem aux_lem_33402 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.Is Z) : (aux_sym_788.aux_decl_51 B.I).Is
    (aux_decl_574 B.g⁻¹ Z) := by
  simpa [aux_eq_lem_16123] using aux_lem_25213 h B.g⁻¹

theorem eq_of_finset_lem_23 [Fintype Γ] {I J : Finset aux_sym_247} (hd : Disjoint I J) {X Y : aux_sym_1797 → Γ}
    (hX : (aux_sym_788.aux_decl_51 I).Is X) (hY : (aux_sym_788.aux_decl_51 J).Is Y) (h_step_15480 : AuxNs2909 X) (h_step_16412 : AuxNs2909 Y) :
    ∃ g : auxDef_4947, aux_decl_574 g Y = X ∧ (aux_sym_90 J).move g.1 = aux_sym_90 I := by
  obtain ⟨dX, aux_sym_5730⟩ := And.intro (aux_sym_10659 hX) (aux_sym_10659 hY)
  obtain ⟨g, hg, e⟩ := conj (aux_lem_1273 aux_sym_5730 dX)
    ((aux_lem_1273 dX aux_sym_5730).mono (Finset.coe_subset.2 (Finset.union_comm I J).le))
    (aux_lem_3397 (of_finset_lem_76 aux_sym_5730 dX hd.symm) (of_finset_lem_76 dX aux_sym_5730 hd)
      (aux_lem_22646 h_step_16412 h_step_15480) (aux_lem_22646 h_step_15480 h_step_16412))
  have aux_sym_4936 : aux_decl_574 g X = Y := funext fun ω => congrArg Prod.snd (congrFun e ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun e ω), ?_⟩
  rw [eq_of_finset_lem_217 hd.symm, show ∀ A B : aux_sym_384 aux_sym_247, aux_sym_384.move (↑g) (A ⊓ B) =
    aux_sym_384.move ↑g A ⊓ aux_sym_384.move ↑g B from fun _ _ => Setoid.ext fun _ _ => Iff.rfl,
    ← iff_of_finset_lem_31.1 hX, ← aux_eq_lem_11065, aux_sym_4936, iff_of_finset_lem_31.1 hY, aux_sym_3615 hg, Finset.union_comm J I,
    ← eq_of_finset_lem_217 hd]

theorem aux_eq_lem_1624 [Fintype Γ] {B B' : aux_sym_788} {X Y : aux_sym_1797 → Γ} (hX : B.Is X)
    (hY : B'.Is Y) (h_step_15480 : AuxNs2909 X)
    (h_step_16412 : AuxNs2909 Y) : ∃ g : auxDef_4947, aux_decl_574 g Y = X ∧ (B'.move g).aux_sym_5928 = B.aux_sym_5928 := by
  have := aux_sym_1069.aux_nonempty_lem_27 X
  obtain ⟨E, K, hK, aux_sym_1326, hE⟩ := aux_lem_31689 Γ (B.I ∪ B'.I)
  obtain ⟨g₁, e₁, c₁⟩ := eq_of_finset_lem_23 (Finset.disjoint_union_left.1 hK).2.symm
    hE (aux_lem_33402 hY) aux_sym_1326 (AuxNs2909.aux_decl_574 h_step_16412 B'.g⁻¹)
  obtain ⟨g₂, e₂, c₂⟩ := eq_of_finset_lem_23 (Finset.disjoint_union_left.1 hK).1
    (aux_lem_33402 hX) hE (AuxNs2909.aux_decl_574 h_step_15480 B.g⁻¹) aux_sym_1326
  refine ⟨B.g * g₂ * g₁ * B'.g⁻¹, ?_, ?_⟩
  · simp only [aux_eq_lem_8772, e₁, e₂, aux_eq_lem_2021]
  · change aux_sym_384.move (↑(B.g * g₂ * g₁ * B'.g⁻¹ * B'.g)) (aux_sym_90 B'.I) = aux_sym_384.move (↑B.g) (aux_sym_90 B.I)
    rw [inv_mul_cancel_right, ← c₂, ← c₁]; rfl

theorem eq_of_finset_lem_153 (I J : Finset aux_sym_247) : aux_sym_3124 (I ∪ J) = aux_sym_3124 I ⊓ aux_sym_3124 J := by
  ext ω ω'
  unfold aux_sym_3124
  simp only [Setoid.inf_iff_and, Setoid.ker_def, funext_iff, Subtype.forall, Finset.mem_union,
    or_imp, forall_and]

end aux_sym_1069

theorem Indep.aux_lem_17258 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ}
    (h : Indep Z Z') : ∃ B : aux_sym_788, B.auxDef_12924 Z ∧ B.auxDef_7216 Z' := by
  obtain ⟨aux_sym_5944, hZ', -⟩ := id h
  obtain ⟨g₁, I₁, -, h₁⟩ := aux_sym_1069.finset_exists_lem_12 aux_sym_5944 ∅
  obtain ⟨g₂, I₂, hI, h₂⟩ := aux_sym_1069.finset_exists_lem_12 hZ' I₁
  have hi := of_finset_lem_76 h₁ h₂ hI
  obtain ⟨g, e₁, e₂⟩ := aux_sym_1069.aux_lem_2523 (Loc.aux_sym_352 hi.1 hi.2.1) (Loc.aux_sym_352 aux_sym_5944 hZ')
    (aux_sym_1069.aux_lem_3397 hi h (aux_sym_1069.aux_lem_28442 aux_sym_5944 g₁)
      (aux_sym_1069.aux_lem_28442 hZ' g₂))
  have h_step_23016 : (aux_sym_788.aux_decl_51 I₁).auxDef_12924 (aux_sym_1256.aux_decl_574 g₁ Z) := fun _ _ hω => h₁ fun i hi =>
      congrFun hω ⟨i, hi⟩
  exact ⟨aux_sym_788.move g (aux_sym_788.aux_decl_51 I₁), e₁ ▸ aux_sym_1069.aux_lem_12206 h_step_23016 g,
    e₂ ▸ aux_sym_1069.aux_lem_32473 (aux_sym_1069.of_finset_lem_126 hI h₂) g⟩

theorem AuxNs2909.aux_lem_17258 [Fintype Γ] {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h : Indep E Z) :
    ∃ B : aux_sym_788, B.Is E ∧ B.auxDef_7216 Z := by
  obtain ⟨h_step_3645, ⟨I, hI⟩, -⟩ := id h
  have := aux_sym_1069.aux_nonempty_lem_27 E
  obtain ⟨E₀, J, hIJ, h_step_35869, aux_sym_5952⟩ := aux_lem_31689 Γ I
  have aux_sym_10016 := aux_sym_1069.aux_sym_10659 aux_sym_5952
  obtain ⟨g, e₁, e₂⟩ := aux_sym_1069.aux_lem_2523 (Loc.aux_sym_352 ⟨J, aux_sym_10016⟩ ⟨I, hI⟩) (Loc.aux_sym_352 h_step_3645 ⟨I, hI⟩)
    (aux_sym_1069.aux_lem_3397 (of_finset_lem_76 aux_sym_10016 hI hIJ.symm) h
      (aux_sym_1069.aux_lem_22646 h_step_35869 hE) fun _ => rfl)
  exact ⟨aux_sym_788.move g (aux_sym_788.aux_decl_51 J), e₁ ▸ aux_sym_1069.aux_lem_25213 aux_sym_5952 g,
    e₂ ▸ aux_sym_1069.aux_lem_32473 (aux_sym_1069.of_finset_lem_126 hIJ.symm hI) g⟩

theorem aux_sym_788.aux_lem_18055 [Fintype Γ] [Fintype Δ] {B : aux_sym_788} {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ}
    (h : B.Is (aux_sym_352 E E'))
    (hu : AuxNs2909 (aux_sym_352 E E')) : ∃ B₁ B₂, B.AuxStruct11 B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  obtain ⟨_, _⟩ : Nonempty Γ ∧ Nonempty Δ :=
      ⟨aux_sym_1069.aux_nonempty_lem_27 E, aux_sym_1069.aux_nonempty_lem_27 E'⟩
  obtain ⟨E₁, J₁, -, u₁, h₁⟩ := aux_lem_31689 Γ ∅
  obtain ⟨E₂, J₂, aux_sym_5952, aux_sym_2424, h₂⟩ := aux_lem_31689 Δ J₁
  have h₁₂ : (aux_sym_788.aux_decl_51 (J₁ ∪ J₂)).Is (aux_sym_352 E₁ E₂) := by
    rw [aux_sym_1069.iff_of_finset_lem_31, aux_sym_1069.eq_of_finset_lem_153,
      ← aux_sym_1069.iff_of_finset_lem_31.1 h₁, ← aux_sym_1069.iff_of_finset_lem_31.1 h₂]
    exact Setoid.ext fun _ _ => Prod.ext_iff
  have u₁₂ := aux_sym_3104.2 ⟨u₁, aux_sym_2424, of_finset_lem_76
    (aux_sym_1069.aux_sym_10659 h₁) (aux_sym_1069.aux_sym_10659 h₂) aux_sym_5952⟩
  obtain ⟨g, e, c⟩ := aux_sym_1069.aux_eq_lem_1624 h h₁₂ hu u₁₂
  have e₁ : aux_decl_574 g E₁ = E := funext fun ω => congrArg Prod.fst (congrFun e ω)
  have e₂ : aux_decl_574 g E₂ = E' := funext fun ω => congrArg Prod.snd (congrFun e ω)
  exact ⟨_, _, ⟨g * 1, J₁, J₂, aux_sym_5952, rfl, rfl, rfl, rfl,
    h ▸ e ▸ aux_sym_1069.aux_lem_25213 h₁₂ g, c.symm⟩,
    e₁ ▸ aux_sym_1069.aux_lem_25213 h₁ g, e₂ ▸ aux_sym_1069.aux_lem_25213 h₂ g⟩

theorem aux_sym_788.Is.aux_decl_367 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.Is Z) : Loc Z := by
  rw [← aux_sym_1069.aux_eq_lem_2021 B.g Z]
  exact Loc.aux_decl_574 ⟨B.I, aux_sym_1069.aux_sym_10659 (aux_sym_1069.aux_lem_33402 h)⟩ B.g

private theorem aux_eq_lem_10435 {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : AuxClass.size (aux_sym_225 q k) = q :=
  show q - 2 + 2 = q by omega

theorem aux_lem_19882 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (aux_sym_788.aux_decl_51 {aux_sym_225 q l}).Is (aux_sym_271 q l) := by
  refine aux_sym_1069.iff_of_finset_lem_31.2 (Setoid.ext fun ω ω' => ?_)
  unfold aux_sym_3124
  simp [aux_sym_271, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (aux_eq_lem_10435 hq _)), Fin.val_inj]

private theorem finset_lem_37 {q : ℕ} (hq : 2 ≤ q) {σ : Type} [Fintype σ] (i : σ ↪ ℕ) :
    (aux_sym_788.aux_decl_51 (Finset.univ.image fun α => aux_sym_225 q (i α))).Is fun ω α => aux_sym_271 q (i α) ω := by
  refine aux_sym_1069.iff_of_finset_lem_31.2 (Setoid.ext fun ω ω' => ?_)
  unfold aux_sym_3124
  simp [aux_sym_271, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (aux_eq_lem_10435 hq _)), Fin.val_inj]

theorem aux_lem_25377 {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    AuxNs2909 fun ω α => aux_sym_271 q (i α) ω := by
  refine aux_sym_1069.of_finset_card_lem_16 (finset_lem_37 hq i) ?_
  simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin]
  rw [Finset.prod_coe_sort _ AuxClass.size,
    Finset.prod_image (g := fun α => aux_sym_225 q (i α)) fun _ _ _ _ h => i.injective (Prod.mk.inj h).2]
  simp [aux_eq_lem_10435 hq]

theorem aux_sym_788.aux_lem_4483 {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] {B : aux_sym_788}
    {E : σ → aux_sym_1797 → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : AuxNs2909 fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : auxDef_4947, (∀ α, aux_decl_574 g (aux_sym_271 q (i α)) = E α) ∧
      (aux_sym_788.mk g (Finset.univ.image fun α => aux_sym_225 q (i α))).aux_sym_5928 = B.aux_sym_5928 := by
  obtain ⟨g, hg, hcov⟩ := aux_sym_1069.aux_eq_lem_1624 hB (finset_lem_37 hq i) hE
      (aux_lem_25377 hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, by
      simpa [aux_sym_788.move, aux_sym_788.aux_decl_51] using hcov⟩

end aux_sym_4249.aux_sym_1256
