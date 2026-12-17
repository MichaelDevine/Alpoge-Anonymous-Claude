module

public import Proofs.Measure.MeasureZmodPrime19
public import Proofs.Measure.MeasureSubmoduleZmod3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

theorem aux_sym_2305 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem aux_lem_12961 {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : aux_sym_1797 → R} (h : AuxNs2909 (aux_sym_352 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) : AuxNs2909 (aux_sym_352 (aux_sym_378 (g 0) ![E₁, E₂]) (aux_sym_378 (g 1) ![E₁, E₂])) := by
  have bij : Function.Bijective g.mulVec :=
    Finite.injective_iff_bijective.1 (Matrix.mulVec_injective_of_isUnit hg)
  exact (aux_lem_29502 (aux_lem_1808 h) bij).comp (aux_lem_18682 (finTwoArrowEquiv R))

section AuxStruct121
variable [W.IsDense] (D : AuxNs413 W) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))}
theorem aux_lem_9134 (hp : 3 ≤ p) (h : AuxNs2909 (aux_sym_352 E₁ E₂)) {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) (hγ' : ∀ i, aux_sym_5666 p (γ' i)) :
    aux_sym_7087 (aux_sym_6141 W (j + 1) E₁ ⊞₂ aux_sym_6141 W (j + 1) E₂)
      (nnreal_aux_3 D (j + 1) γ (aux_sym_378 (g 0) ![E₁, E₂]) ⊞₂ nnreal_aux_3 D (j + 1) γ' (aux_sym_378 (g 1) ![E₁, E₂]))
      (nnreal_aux_3 D (j + 1) γ (aux_sym_68 (aux_sym_1611 p 0 (g 0 0)) (aux_sym_1611 p 0 (g 0 1)) E₁ E₂) ⊞₂
        nnreal_aux_3 D (j + 1) γ' (aux_sym_68 (aux_sym_1611 p 0 (g 1 0)) (aux_sym_1611 p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u, u', -⟩ := aux_sym_3104.1 (aux_lem_12961 h hg)
  have aux_sym_8338 : ∀ α i, aux_sym_5666 p (![γ, γ'] α i) := Fin.forall_fin_two.2 ⟨hγ, hγ'⟩
  have := aux_sym_7565 (D := D) (aux_lem_1808 h) g hg ![γ, γ'] aux_sym_8338
    (fun α => nnreal_aux_3 D (j + 1) (![γ, γ'] α) (aux_sym_378 (g α) ![E₁, E₂]))
    (fun α => (of_nnreal_lem_153 (aux_sym_8338 α)).eqv.aux_sym_35 ((Fin.forall_fin_two (p := fun α => AuxNs2909 (aux_sym_378 (g α) ![E₁, E₂]))).2
      ⟨u, u'⟩ α)) (fun _ => aux_lem_9468 _ _) hp
  rw [zmodFinsetDef_2, finset_eq_lem_94, finset_eq_lem_94, finset_eq_lem_94] at this
  have e : ∀ α (γ : ℕ → ℝ → ℝ≥0), (aux_sym_4518 (Finset.range (j + 1)) fun i => D.aux_sym_2265 (γ i) (aux_sym_623 i (g α) ![E₁, E₂])) =
      nnreal_aux_3 D (j + 1) γ (aux_sym_68 (aux_sym_1611 p 0 (g α 0)) (aux_sym_1611 p 0 (g α 1)) E₁ E₂) := fun α γ => aux_eq_lem_11186 fun i hi => by
    rw [eq_of_zmod_lem_198 _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [aux_sym_623, aux_sym_378]
  rwa [e, e] at this

theorem aux_lem_17566 (hp : 3 ≤ p) (h : AuxNs2909 (aux_sym_352 E₁ E₂)) : aux_sym_7087 (aux_sym_6141 W (j + 1) E₁ ⊞₂ aux_sym_6141 W (j + 1) E₂)
    (aux_sym_9505 W fun ω => E₁ ω + E₂ ω) (aux_sym_9505 W (aux_sym_68 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := aux_lem_16472 (W := W)
  have hg : IsUnit (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp
  have one : aux_sym_1611 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    have : Fact (1 < p ^ (j + 1)) := ⟨aux_sym_2305 p j⟩
    simp [aux_sym_1611, ZMod.val_one]
  have zero : aux_sym_1611 p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [aux_sym_1611]
  obtain ⟨u, u', -⟩ := aux_sym_3104.1 (aux_lem_12961 h hg)
  have := aux_lem_9134 D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => aux_sym_5666.const 1) fun _ => aux_sym_5666.const 0
  have e : aux_sym_68 0 1 E₁ E₂ = E₂ := funext fun ω => by simp [aux_sym_68]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one, zero, e] at this
  rw [aux_eq_zero_lem_521 D u', aux_eq_zero_lem_521 D (aux_sym_3104.1 h).2.1, aux_sym_4274, aux_sym_4274, aux_sym_10185 u,
    aux_sym_10185 (aux_sym_3104.1 (of_zmod_lem_124 one_ne_zero 1 h)).1] at this
  convert this using 2
  funext ω
  simp [aux_sym_378]
end AuxStruct121

abbrev aux_sym_7388 (p j l : ℕ) : aux_sym_247 := aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 l)
abbrev aux_sym_7866 (p j l : ℕ) : aux_sym_1797 → ZMod (p ^ (j + 1)) := aux_sym_9634 (aux_sym_253 l : aux_sym_7019 p j)
def aux_sym_1563 (p j a b : ℕ) : Finset aux_sym_247 := {aux_sym_7388 p j a} ∪ {aux_sym_7388 p j b}

omit [Fact p.Prime] in
theorem aux_iff_lem_757 {a b : ℕ} : aux_sym_7388 p j a = aux_sym_7388 p j b ↔ a = b :=
  ⟨fun h => aux_sym_5913.injective (congrArg Prod.snd h), fun h => h ▸ rfl⟩
omit [Fact p.Prime] in
theorem aux_eq_lem_1619 (l : ℕ) : aux_sym_7866 p j l = aux_sym_271 _ (aux_sym_5913 l) := finsupp_eq_lem_8 _ l
theorem finsupp_eq_lem_118 (l : ℕ) : zmodDef_53 (aux_sym_253 l : aux_sym_7019 p j) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (j + 1)) := ⟨aux_sym_2305 p j⟩
  simp [zmodDef_53, aux_sym_1611, ZMod.val_one]
theorem aux_ne_zero_lem_203 (l : ℕ) : zmodDef_53 (aux_sym_253 l : aux_sym_7019 p j) ≠ 0 := by simp [finsupp_eq_lem_118]
theorem aux_lem_10079 (l : ℕ) : AuxStruct27 {aux_sym_7388 p j l} (aux_sym_7866 p j l) :=
  ⟨aux_lem_17204 (aux_ne_zero_lem_203 l), aux_eq_lem_1619 (p := p) (j := j) l ▸ aux_lem_19882 (aux_sym_2305 p j) _⟩
theorem aux_lem_31127 {a b : ℕ} (h : a ≠ b) : AuxStruct27 (aux_sym_1563 p j a b) (aux_sym_352 (aux_sym_7866 p j a) (aux_sym_7866 p j b)) :=
  (aux_lem_10079 a).aux_sym_352 (aux_lem_10079 b) (by simpa [aux_iff_lem_757] using h)
omit [Fact p.Prime] in
theorem aux_lem_10111 {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) : Disjoint (aux_sym_1563 p j a b) (aux_sym_1563 p j c d) := by
  simp only [aux_sym_1563, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_singleton, ne_eq, aux_iff_lem_757]
  tauto

structure AuxNs465 (W : zmodPrimeDef_17 p) (j d : ℕ) (Ξ h_step_14826 : W.M.F) : Prop where
  aux_sym_2786 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826
  inv : ∀ x : W.M.F, aux_sym_6945 x → aux_sym_6440.AuxNs5301 Ξ h_step_14826 x ∧ aux_sym_6129 Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, AuxNs6681 (aux_sym_1563 p j a b) x → AuxNs6681 (aux_sym_1563 p j a b) y →
    distNnrealIInfDef Ξ x y = distNnrealIInfDef (aux_sym_6141 W (j + 1) (aux_sym_7866 p j a) ⊞₂ aux_sym_6141 W (j + 1) (aux_sym_7866 p j b)) x y
  aux_sym_1611 : ∀ (D : AuxNs413 W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, aux_sym_5666 p (γ i)) → ∀ L, AuxNs2909 L →
    (∀ i < j + 1, auxDef_10189 (aux_sym_1611 p i ∘ L) fun ω (α : Fin d) => aux_sym_1611 p i (aux_sym_7866 p j α ω)) →
    aux_sym_6440.AuxNs5301 Ξ h_step_14826 (nnreal_aux_3 D (j + 1) γ L)
  neg : ∀ I ⊆ finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (finsetDef_215 W I)

variable [W.IsDense]
theorem of_zmod_lem_156 {n : ℕ} {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) : AuxNs3846 (aux_sym_6141 W n E) ∧ aux_sym_34 E (aux_sym_6141 W n E) := by
  obtain ⟨D⟩ := aux_lem_16472 (W := W)
  obtain ⟨E', -, i⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 i.symm
  exact (nnreal_of_zmod_lem_9 (D := D) hE hB).2.1

theorem aux_exists_lem_588 (W : zmodPrimeDef_17 p) [W.IsDense] (j d : ℕ) : ∃ Ξ h_step_14826, AuxNs465 W j d Ξ h_step_14826 := by
  have hE : AuxNs2909 fun ω (α : Fin d) => aux_sym_7866 p j α ω := aux_lem_14047 (1 : aux_sym_2902 p j) Fin.valEmbedding
  have hB : (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)).Is fun ω (α : Fin d) => aux_sym_7866 p j α ω := by
    simpa only [aux_eq_lem_1619] using aux_lem_7689 aux_sym_5913 (aux_sym_2305 p j) d
  obtain ⟨h_step_14826, aux_sym_2786, h_step_53136, h_step_13106, -, aux_sym_1611⟩ := lt_of_zmod_lem_11 (W := W) hE hB
  have aux_sym_6817 : ∀ l, AuxNs3846 (aux_sym_6141 W (j + 1) (aux_sym_7866 p j l)) ∧ aux_sym_34 (aux_sym_7866 p j l) (aux_sym_6141 W (j + 1) (aux_sym_7866 p j l)) := fun l =>
    of_zmod_lem_156 (aux_lem_10079 l).aux_sym_4795
  have h_step_47237 : ∀ (D : AuxNs413 W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, aux_sym_5666 p (γ i)) → ∀ L, AuxNs2909 L →
      (∀ i < j + 1, auxDef_10189 (aux_sym_1256.aux_sym_1611 p i ∘ L) fun ω (α : Fin d) => aux_sym_1256.aux_sym_1611 p i (aux_sym_7866 p j α ω)) →
      aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (j + 1) fun α : Fin d => aux_sym_7866 p j α) h_step_14826 (nnreal_aux_3 D (j + 1) γ L) := fun D γ hγ L hL h =>
    (aux_lem_18574 aux_sym_2786).aux_sym_4518 fun i hi => aux_sym_1611 i (Finset.mem_range.1 hi) _
      (((D.eqv _ (hγ i)).aux_sym_35 (hL.comp (zmod_lem_154 (Finset.mem_range.1 hi)))).mono (h i (Finset.mem_range.1 hi)))
  refine ⟨_, h_step_14826, aux_sym_2786, fun x hx => ?_, fun a ha b hb hab x y hx hy => ?_, h_step_47237, fun I hI => ?_⟩
  · have := aux_eq_zero_lem_277 aux_sym_2786 ⟨h_step_53136.1, h_step_53136.2.aux_sym_6757⟩ ⟨h_step_13106.1, h_step_13106.2.aux_sym_6757⟩ hx
    exact ⟨this.1, this.2.1⟩
  · obtain ⟨𝒦, flat, mem, aux_sym_3123⟩ := aux_mem_lem_1470 (aux_iff_lem_1763.1 hE).2 fun α : Fin d => aux_sym_6817 α
    let s : Finset (Fin d) := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩
    have cone : AuxNs5943 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have aux_sym_8036 : (⟨b, hb⟩ : Fin d) ≠ ⟨a, ha⟩ := by simpa using hab.symm
    have e : Finset.univ = insert ⟨a, ha⟩ (insert ⟨b, hb⟩ s) := by
      rw [Finset.insert_erase (by simpa using aux_sym_8036), Finset.insert_erase (Finset.mem_univ _)]
    rw [zmodFinsetDef_2, e, eq_of_finset_lem_289 flat (by simp [s, aux_sym_8036.symm]) fun i _ => mem i,
      eq_of_finset_lem_289 flat (by simp [s]) fun i _ => mem i,
      ← flat.aux_lem_58 (mem _) (mem _) (cone.aux_sym_4518 fun i _ => mem i)]
    refine eq_of_finset_lem_269 (J := s.image fun α : Fin d => aux_sym_7388 p j α) ?_ (aux_sym_3123 _ (cone.aux_sym_4518 fun i _ => mem i))
      ((of_finset_lem_31 _).1.aux_sym_4518 fun α hα => ((aux_lem_10079 α).aux_sym_7447 (aux_sym_6817 α).2).mono
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((of_finset_lem_31 _).1.box _ (((aux_lem_10079 a).aux_sym_7447 (aux_sym_6817 a).2).mono Finset.subset_union_left) _
        (((aux_lem_10079 b).aux_sym_7447 (aux_sym_6817 b).2).mono Finset.subset_union_right)) hx hy
    simp +contextual [aux_iff_lem_757, s, Fin.ext_iff]
  · obtain ⟨D⟩ := aux_lem_16472 (W := W)
    have all : aux_sym_6440.AuxNs5301 _ h_step_14826 (finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) := (aux_sym_2786.aux_sym_6701 _).2 (by
      rw [← eq_of_finset_lem_426, ← aux_sym_10020.aux_sym_5591.aux_eq_lem_12972 (aux_eq_zero_lem_9 _) (aux_lem_2025 h_step_53136.2).symm (aux_lem_2025 h_step_13106.2).symm, aux_sym_2786,
        aux_eq_zero_lem_235])
    have step : ∀ J ⊆ finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d, Disjoint I J →
        aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (j + 1) fun α : Fin d => aux_sym_7866 p j α) h_step_14826 (finsetDef_215 W (I ∪ J)) →
        aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (j + 1) fun α : Fin d => aux_sym_7866 p j α) h_step_14826 (finsetDef_215 W I) := fun J => by
      induction J using Finset.induction_on with
      | empty => simp
      | insert n J hn ih =>
        intro sub hd h
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (sub (Finset.mem_insert_self _ _))
        rw [Finset.disjoint_insert_right] at hd
        refine ih ((Finset.subset_insert _ _).trans sub) hd.2 ?_
        rw [(aux_lem_10079 (p := p) (j := j) l).aux_eq_lem_14088 (by simp [hn, hd.1]), ← aux_sym_10185 (D := D) (aux_lem_10079 l).aux_sym_4795]
        refine (aux_lem_18574 aux_sym_2786).box _ (h_step_47237 D _ (fun _ => aux_sym_5666.const 1) _ (aux_lem_10079 l).aux_sym_4795
          fun i _ _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩) _ ?_
        rwa [Finset.union_assoc, Finset.union_comm J, ← Finset.insert_eq]
    exact step (_ \ I) Finset.sdiff_subset Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hI])

end aux_sym_4249.aux_sym_1256.AuxNs2796
