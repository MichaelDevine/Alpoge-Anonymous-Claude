module

public import Proofs.Measure.MeasureZmodPrime156
public import Proofs.Measure.MeasureSubmoduleZmod8

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2796 (AuxStruct27 finset_eq_lem_94 eq_of_finset_lem_269 aux_lem_18574 aux_lem_9468 eq_of_finset_lem_426)
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2796 (aux_lem_2137)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (iff_of_finset_lem_31 of_finset_lem_390)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_zero_lem_277 aux_mem_lem_1470 eq_of_finset_lem_289 of_finset_lem_31 distNnrealIInfDef aux_lem_9289)
export _root_.aux_sym_4249.aux_sym_1256 (aux_lem_19882 aux_lem_7689 of_finset_lem_335 aux_iff_lem_1763)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

theorem aux_sym_2305 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
theorem aux_lem_12961 {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : aux_sym_1797 → R} (h : AuxNs2909 (aux_sym_352 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) :
    AuxNs2909 (aux_sym_352 (aux_sym_378 (g 0) ![E₁, E₂]) (aux_sym_378 (g 1) ![E₁, E₂])) := by
  convert aux_lem_29502 h (f := fun x => (g.mulVec ![x.1, x.2] 0, g.mulVec ![x.1, x.2] 1))
    (Finite.injective_iff_bijective.1 fun x y e => by
      have := Matrix.mulVec_injective_of_isUnit hg (funext fun i => by
        fin_cases i; exacts [congrArg Prod.fst e, congrArg Prod.snd e])
      exact Prod.ext (congrFun this 0) (congrFun this 1)) using 1
  funext ω
  simp [aux_sym_378, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private theorem zmod_eq_lem_53 : aux_sym_1611 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  haveI : Fact (1 < p ^ (j + 1)) := ⟨aux_sym_2305 p j⟩
  simp [aux_sym_1611, ZMod.val_one]
section AuxStruct121
variable [W.IsDense] (D : AuxNs413 W) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))}
theorem aux_lem_9134 (hp : 3 ≤ p) (h : AuxNs2909 (aux_sym_352 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) (hγ' : ∀ i, aux_sym_5666 p (γ' i)) :
    aux_sym_7087 (aux_sym_6141 W (j + 1) E₁ ⊞₂ aux_sym_6141 W (j + 1) E₂)
      (nnreal_aux_3 D (j + 1) γ (aux_sym_378 (g 0) ![E₁, E₂]) ⊞₂ nnreal_aux_3 D (j + 1) γ' (aux_sym_378 (g 1) ![E₁, E₂]))
      (nnreal_aux_3 D (j + 1) γ (aux_sym_68 (aux_sym_1611 p 0 (g 0 0)) (aux_sym_1611 p 0 (g 0 1)) E₁ E₂) ⊞₂
        nnreal_aux_3 D (j + 1) γ' (aux_sym_68 (aux_sym_1611 p 0 (g 1 0)) (aux_sym_1611 p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u₀, u₁, -⟩ := aux_sym_3104.1 (aux_lem_12961 h hg)
  have := aux_sym_7565 (D := D) (aux_lem_1808 h) g hg ![γ, γ'] (fun α => by fin_cases α <;> assumption)
    (fun α => nnreal_aux_3 D (j + 1) (![γ, γ'] α) (aux_sym_378 (g α) ![E₁, E₂]))
    (fun α => by fin_cases α; exacts [(of_nnreal_lem_153 hγ).eqv.aux_sym_35 u₀, (of_nnreal_lem_153 hγ').eqv.aux_sym_35 u₁])
    (fun α => aux_lem_9468 _ _) hp
  simp [zmodFinsetDef_2, finset_eq_lem_94] at this
  convert this using 2 <;>
  · unfold nnreal_aux_3
    refine aux_eq_lem_11186 fun i hi => ?_
    rw [eq_of_zmod_lem_198 _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [aux_sym_623, aux_sym_378, Fin.sum_univ_two]
theorem aux_lem_17566 (hp : 3 ≤ p) (h : AuxNs2909 (aux_sym_352 E₁ E₂)) : aux_sym_7087 (aux_sym_6141 W (j + 1) E₁ ⊞₂ aux_sym_6141 W (j + 1) E₂)
    (aux_sym_9505 W fun ω => E₁ ω + E₂ ω) (aux_sym_9505 W (aux_sym_68 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := aux_lem_16472 (W := W)
  have d₀ : aux_sym_1611 p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [aux_sym_1611]
  have hg : IsUnit (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    simp [Matrix.isUnit_iff_isUnit_det]
  obtain ⟨u₀, u₁, -⟩ := aux_sym_3104.1 (aux_lem_12961 h hg)
  have v₀ := (aux_sym_3104.1 (of_zmod_lem_124 one_ne_zero 1 h)).1
  have v₁ := (aux_sym_3104.1 (of_zmod_lem_124 one_ne_zero 0 h)).1
  have := aux_lem_9134 D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => aux_sym_5666.const 1)
    (fun _ => aux_sym_5666.const 0)
  simp [zmod_eq_lem_53, d₀] at this u₀ u₁
  rw [aux_eq_zero_lem_521 D u₁, aux_eq_zero_lem_521 D v₁, aux_sym_4274, aux_sym_4274, aux_sym_10185 u₀, aux_sym_10185 v₀] at this
  convert this using 2
  funext ω
  simp [aux_sym_378, Fin.sum_univ_two]
end AuxStruct121

abbrev aux_sym_7388 (p j l : ℕ) : aux_sym_247 := aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 l)
abbrev aux_sym_7866 (p j l : ℕ) : aux_sym_1797 → ZMod (p ^ (j + 1)) := aux_sym_9634 (aux_sym_253 l : aux_sym_7019 p j)
def aux_sym_1563 (p j a b : ℕ) : Finset aux_sym_247 := {aux_sym_7388 p j a} ∪ {aux_sym_7388 p j b}

omit [Fact p.Prime] in
theorem aux_iff_lem_757 {a b : ℕ} : aux_sym_7388 p j a = aux_sym_7388 p j b ↔ a = b :=
  ⟨fun e => aux_sym_5913.injective (congrArg Prod.snd e :), fun e => e ▸ rfl⟩
omit [Fact p.Prime] in
theorem aux_eq_lem_1619 (l : ℕ) : aux_sym_7866 p j l = aux_sym_271 _ (aux_sym_5913 l) := finsupp_eq_lem_8 aux_sym_5913 l
theorem finsupp_eq_lem_118 (l : ℕ) : zmodDef_53 (aux_sym_253 l : aux_sym_7019 p j) = Finsupp.single l 1 := by
  rw [zmodDef_53, Finsupp.mapRange_single, zmod_eq_lem_53]
theorem aux_ne_zero_lem_203 (l : ℕ) : zmodDef_53 (aux_sym_253 l : aux_sym_7019 p j) ≠ 0 := by
  rw [finsupp_eq_lem_118]
  exact Finsupp.single_ne_zero.2 one_ne_zero
theorem aux_lem_10079 (l : ℕ) : AuxStruct27 {aux_sym_7388 p j l} (aux_sym_7866 p j l) := by
  refine ⟨aux_lem_17204 (aux_ne_zero_lem_203 l), ?_⟩
  rw [aux_eq_lem_1619]
  exact aux_lem_19882 (aux_sym_2305 p j) _
theorem aux_lem_31127 {a b : ℕ} (h : a ≠ b) : AuxStruct27 (aux_sym_1563 p j a b) (aux_sym_352 (aux_sym_7866 p j a) (aux_sym_7866 p j b)) :=
  (aux_lem_10079 a).aux_sym_352 (aux_lem_10079 b) (Finset.disjoint_singleton.2 fun e => h (aux_iff_lem_757.1 e))
omit [Fact p.Prime] in
theorem aux_lem_10111 {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    Disjoint (aux_sym_1563 p j a b) (aux_sym_1563 p j c d) := by
  simp [aux_sym_1563, aux_iff_lem_757]
  tauto
structure AuxNs465 (W : zmodPrimeDef_17 p) (j d : ℕ) (Ξ h_step_14826 : W.M.F) : Prop where
  aux_sym_2786 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826
  inv : ∀ x : W.M.F, aux_sym_6945 x → aux_sym_6440.AuxNs5301 Ξ h_step_14826 x ∧ aux_sym_6129 Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, AuxNs6681 (aux_sym_1563 p j a b) x →
    AuxNs6681 (aux_sym_1563 p j a b) y →
    distNnrealIInfDef Ξ x y = distNnrealIInfDef (aux_sym_6141 W (j + 1) (aux_sym_7866 p j a) ⊞₂ aux_sym_6141 W (j + 1) (aux_sym_7866 p j b)) x y
  aux_sym_1611 : ∀ (D : AuxNs413 W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, aux_sym_5666 p (γ i)) → ∀ L, AuxNs2909 L →
    (∀ i < j + 1, auxDef_10189 (aux_sym_1611 p i ∘ L) fun ω (α : Fin d) => aux_sym_1611 p i (aux_sym_7866 p j α ω)) →
    aux_sym_6440.AuxNs5301 Ξ h_step_14826 (nnreal_aux_3 D (j + 1) γ L)
  neg : ∀ I ⊆ finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (finsetDef_215 W I)

variable [W.IsDense]
theorem of_zmod_lem_156 {n : ℕ} {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    AuxNs3846 (aux_sym_6141 W n E) ∧ aux_sym_34 E (aux_sym_6141 W n E) := by
  obtain ⟨E', -, ind⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 ind.symm
  exact (nnreal_of_zmod_lem_9 (D := aux_lem_16472.some) hE hB).2.1
theorem aux_exists_lem_588 (W : zmodPrimeDef_17 p) [W.IsDense] (j d : ℕ) : ∃ Ξ h_step_14826, AuxNs465 W j d Ξ h_step_14826 := by
  classical
  have hq := aux_sym_2305 p j
  haveI : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  have hE : AuxNs2909 fun ω (α : Fin d) => aux_sym_7866 p j α ω := by
    simpa [aux_eq_lem_1619] using aux_lem_25377 hq (Fin.valEmbedding.trans aux_sym_5913)
  obtain ⟨h_step_14826, aux_sym_2786, ⟨h_step_29534, h_step_37988⟩, ⟨h_step_43317, h_step_14218⟩, -, h_step_35720⟩ :=
    lt_of_zmod_lem_11 (W := W) hE (by simpa [aux_eq_lem_1619] using aux_lem_7689 aux_sym_5913 hq d)
  have aux_sym_7974 := fun (y : W.M.F) => aux_eq_zero_lem_277 (p := y) aux_sym_2786 ⟨h_step_29534, h_step_37988.aux_sym_6757⟩ ⟨h_step_43317, h_step_14218.aux_sym_6757⟩
  obtain ⟨D⟩ := aux_lem_16472 (W := W)
  have aux_sym_7642 : ∀ I, AuxStruct27 I (aux_sym_9859 I) := fun I => ⟨of_finset_lem_335 I, aux_sym_1069.iff_of_finset_lem_31.2 (eq_of_finset_lem_348 I)⟩
  have aux_sym_1691 : ∀ I ⊆ finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d,
      aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (j + 1) fun α : Fin d => aux_sym_7866 p j α) h_step_14826 (aux_sym_9505 W (aux_sym_9859 I)) := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact fun _ => (aux_sym_7974 _ fun g => aux_sym_9660
        (aux_sym_1069.of_finset_lem_390 ∅) g (funext fun _ => funext fun ⟨_, h⟩ => absurd h (by simp))).1
    | insert n I hn ih =>
      intro hI
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (hI (Finset.mem_insert_self _ _))
      have aux_sym_8265 := aux_lem_10079 (p := p) (j := j) l
      have hd := Finset.disjoint_singleton_left.2 hn
      rw [Finset.insert_eq, show aux_sym_9505 W (aux_sym_9859 ({aux_sym_7388 p j l} ∪ I)) = _ from
        (aux_sym_8265.aux_sym_352 (aux_sym_7642 I) hd).is.top.trans (aux_sym_9780 (aux_sym_8265.aux_lem_150 (aux_sym_7642 I) hd)).1]
      exact (aux_lem_18574 aux_sym_2786).box _ (aux_sym_10185 (D := D) aux_sym_8265.aux_sym_4795 ▸ (aux_lem_18574 aux_sym_2786).aux_sym_4518
        fun i hi => by
          rw [Finset.mem_range] at hi
          exact h_step_35720 i hi _ (((D.eqv _ (aux_sym_5666.const 1)).aux_sym_35 (aux_sym_8265.aux_sym_4795.comp (zmod_lem_154 hi))).mono
            fun _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩)) _
        (ih fun m hm => hI (Finset.mem_insert_of_mem hm))
  have aux_sym_1635 : ∀ α : ℕ, AuxNs6681 {aux_sym_7388 p j α} (aux_sym_6141 W (j + 1) (aux_sym_7866 p j α)) := fun α =>
    (aux_lem_10079 α).aux_sym_7447 (of_zmod_lem_156 (aux_lem_10079 α).aux_sym_4795).2
  refine ⟨_, h_step_14826, aux_sym_2786, fun x hx => (aux_sym_7974 x hx).imp_right And.left,
    fun a ha b hb hab x y hx hy => ?_, fun D γ hγ L hL h_step_24235 => (aux_lem_18574 aux_sym_2786).aux_sym_4518
      fun i hi => by
        rw [Finset.mem_range] at hi
        exact h_step_35720 i hi _ (((D.eqv _ (hγ i)).aux_sym_35 (hL.comp (zmod_lem_154 hi))).mono (h_step_24235 i hi)),
    fun I hI => ?_⟩
  · obtain ⟨𝒦, flat, mem, aux_sym_3123⟩ := aux_mem_lem_1470 (aux_iff_lem_1763.1 hE).2
      (x := fun α : Fin d => aux_sym_6141 W (j + 1) (aux_sym_7866 p j α)) fun α => of_zmod_lem_156 ((aux_iff_lem_1763.1 hE).1 α)
    have cone : AuxNs5943 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have := AuxNs938.aux_sym_6586 flat (mem ⟨a, ha⟩) flat.zero (mem ⟨b, hb⟩)
      (cone.aux_sym_4518 (s := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩) fun α _ => mem α)
    rw [aux_sym_4274, aux_sym_3680] at this
    rw [zmodFinsetDef_2, ← Finset.insert_erase (Finset.mem_univ (⟨a, ha⟩ : Fin d)), ← Finset.insert_erase
      (Finset.mem_erase.2 ⟨fun e => hab (congrArg Fin.val e).symm,
        Finset.mem_univ (⟨b, hb⟩ : Fin d)⟩),
      eq_of_finset_lem_289 flat (by simp [Fin.ext_iff, hab]) fun i _ => mem i,
      eq_of_finset_lem_289 flat (by simp) fun i _ => mem i]
    refine (congrArg (distNnrealIInfDef · x y) this).trans (eq_of_finset_lem_269
      (J := ((Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩).image fun α : Fin d => aux_sym_7388 p j (α : ℕ)) ?_
      (aux_sym_3123 _ (cone.aux_sym_4518 fun α _ => mem α)) ((of_finset_lem_31 _).1.aux_sym_4518 fun α hα =>
        (aux_sym_1635 α).mono (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((of_finset_lem_31 _).1.box _ ((aux_sym_1635 a).mono Finset.subset_union_left) _
        ((aux_sym_1635 b).mono Finset.subset_union_right)) hx hy)
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_erase, aux_sym_1563, Finset.mem_union,
      Finset.mem_singleton]
    rintro _ ⟨α, ⟨h₁, h₂, -⟩, rfl⟩ (e | e)
    exacts [h₂ (Fin.ext (aux_iff_lem_757.1 e)), h₁ (Fin.ext (aux_iff_lem_757.1 e))]
  ·
    rw [(aux_sym_7642 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d \ I)).aux_eq_lem_14088 Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hI]
    refine (aux_lem_18574 aux_sym_2786).box _ (aux_sym_1691 _ Finset.sdiff_subset) _ ?_
    have top := (aux_sym_2786.aux_sym_6701 _).1 (aux_sym_1691 _ subset_rfl)
    have p₁ := aux_lem_2137 (aux_sym_788.aux_sym_2786 _) (aux_sym_788.aux_lem_21342 (W := W) h_step_37988)
    have p₂ := aux_lem_2137 (aux_sym_788.aux_sym_2786 _) (aux_sym_788.aux_lem_21342 (W := W) h_step_14218)
    simp only [aux_sym_10020.aux_sym_5591, eq_of_finset_lem_426,
      show ∀ I, (aux_sym_788.aux_decl_51 I).top W = aux_sym_9505 W (aux_sym_9859 I) from fun _ => rfl] at p₁ p₂
    rw [Set.mem_setOf_eq, aux_sym_2786.aux_sym_6701, aux_sym_876 (finsetDef_215 W _), aux_sym_876 (finsetDef_215 W _)]
    rw [aux_sym_876 (aux_sym_9505 W _), aux_sym_876 (aux_sym_9505 W _)] at top
    linarith
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
