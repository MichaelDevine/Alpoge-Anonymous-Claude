module

public import Proofs.Convex.ConvexMeasureIntegralDefs
import Proofs.Finset.FinsetCard13
import Proofs.Finset.FinsetMod13

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false

section AuxNs1889
variable {N : Type} [AuxClass N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (auxDef_77 N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := AuxNs2836.aux_lem_29551 h le
theorem Renaming.mul {g h : Equiv.Perm (auxDef_77 N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω => (aux_sym_90 I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.aux_decl_130 {g : Equiv.Perm (auxDef_77 N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  AuxNs1985.aux_lem_32080 hg
theorem Renaming.aux_sym_62 (I : Finset N) : Renaming (1 : Equiv.Perm (auxDef_77 N)) I :=
  ⟨fun _ => (aux_sym_90 I).refl' _, fun _ _ h => h⟩
theorem AuxNs4763.mul {g h : Equiv.Perm (auxDef_77 N)} (hg : AuxNs4763 g) (hh : AuxNs4763 h) :
    AuxNs4763 (g * h) :=
  let ⟨I, hI⟩ := hg
  let ⟨J, aux_sym_5952⟩ := hh
  ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (aux_sym_5952.mono Finset.subset_union_right)⟩

def subgroupFinsetDef_3 (I : Finset N) : Subgroup (Equiv.Perm (auxDef_77 N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.aux_sym_62 I
  inv_mem' := Renaming.aux_decl_130

def aux_sym_4202 (N : Type) [AuxClass N] [DecidableEq N] : Subgroup (Equiv.Perm (auxDef_77 N)) where
  carrier := {g | AuxNs4763 g}
  mul_mem' := AuxNs4763.mul
  one_mem' := ⟨∅, Renaming.aux_sym_62 ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.aux_decl_130⟩

theorem of_finset_lem_343 (I : Finset N) : Finite (subgroupFinsetDef_3 I) :=
  Finite.of_injective (fun g : subgroupFinsetDef_3 I => AuxNs1985.aux_decl_86 I g.1) fun g g' e =>
    Subtype.ext (AuxNs1985.aux_eq_lem_11056 g.2 g'.2 e)
theorem aux_sym_4202.aux_lem_21185 (s : Finset (aux_sym_4202 N)) : Finite (Subgroup.closure (s : Set (aux_sym_4202 N))) := by
  choose I hI using fun g : aux_sym_4202 N => (g.2 : AuxNs4763 g.1)
  have le : Subgroup.closure (s : Set (aux_sym_4202 N)) ≤ (subgroupFinsetDef_3 (s.sup I)).subgroupOf (aux_sym_4202 N) :=
    (Subgroup.closure_le _).2 fun g hg => (hI g).mono (Finset.le_sup (f := I) hg)
  have := of_finset_lem_343 (s.sup I)
  exact Finite.of_injective (fun g : Subgroup.closure (s : Set (aux_sym_4202 N)) => (⟨g.1.1, le g.2⟩ : subgroupFinsetDef_3 (s.sup I)))
    fun g g' e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
theorem aux_eq_lem_11958 (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (AuxClass.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨AuxNs1985.finsetDef_367 I e, AuxNs1985.aux_lem_15764 e, fun ω n => congrFun (AuxNs1985.aux_eq_lem_14025 e ω) n⟩

theorem aux_sym_384.aux_eq_lem_3549 (Y : aux_sym_384 N) : Y.move 1 = Y := rfl
theorem aux_sym_384.move_mul (g h : Equiv.Perm (auxDef_77 N)) (Y : aux_sym_384 N) : Y.move (g * h) = (Y.move h).move g := rfl
theorem aux_sym_384.aux_eq_lem_387 (g : Equiv.Perm (auxDef_77 N)) (Y Y' : aux_sym_384 N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g := rfl
theorem aux_sym_384.aux_eq_lem_11064 (g : Equiv.Perm (auxDef_77 N)) (Y Y' : aux_sym_384 N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (AuxNs2836.auxDef_9082 g).map_sup Y Y'
theorem aux_sym_384.aux_iff_lem_1183 (g : Equiv.Perm (auxDef_77 N)) {Y Y' : aux_sym_384 N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (AuxNs2836.auxDef_9082 g).le_iff_le
theorem Renaming.eq_of_finset_lem_403 {g : Equiv.Perm (auxDef_77 N)} {I : Finset N} (h : Renaming g I) :
    (aux_sym_3124 I).move g = aux_sym_3124 I ∧ (aux_sym_90 I).move g = aux_sym_90 I :=
  ⟨AuxNs2836.aux_eq_lem_5796 h h.aux_decl_130, AuxNs2836.aux_eq_lem_12130 h.aux_decl_130⟩
theorem Renaming.aux_eq_lem_4608 {g : Equiv.Perm (auxDef_77 N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : aux_sym_384 N} (hY : Y.aux_sym_7508 I') : Y.move g = Y := by
  ext a b
  exact AuxNs1985.aux_iff_lem_860 hY (AuxNs1985.aux_le_lem_10363 hd (h.aux_decl_130.1 a)) (AuxNs1985.aux_le_lem_10363 hd (h.aux_decl_130.1 b))
theorem Renaming.aux_eq_lem_6048 {g : Equiv.Perm (auxDef_77 N)} {I : Finset N} (h : Renaming g I) {Y : aux_sym_384 N}
    (hY : Y.aux_sym_7508 I) : (Y.move g).aux_sym_7508 I ∧ aux_sym_6188 I (Y.move g) = aux_sym_6188 I Y :=
  ⟨h.eq_of_finset_lem_403.1.ge.trans ((aux_sym_384.aux_iff_lem_1183 g).2 hY), AuxNs1985.aux_eq_lem_6048 h hY⟩
theorem aux_sym_1917.aux_eq_lem_3549 (x : aux_sym_1917 N) : x.move 1 = x := rfl
theorem aux_sym_1917.move_mul (g h : Equiv.Perm (auxDef_77 N)) (x : aux_sym_1917 N) : x.move (g * h) = (x.move h).move g := rfl

open Classical in
def finsetCardDef_46 {α : Type} (I : Finset N) (f : auxDef_77 N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (AuxClass.size (n : N)) => f (aux_sym_383 I b) = a).card
theorem aux_lem_28708 {α : Type} (I : Finset N) (f f' : auxDef_77 N → α) (hf : aux_sym_384.aux_sym_7508 (Setoid.ker f) I)
    (hf' : aux_sym_384.aux_sym_7508 (Setoid.ker f') I) (h : ∀ a, finsetCardDef_46 I f a = finsetCardDef_46 I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  obtain ⟨e, he⟩ := AuxNs1985.eq_of_finset_card_lem_7 (fun b => f (aux_sym_383 I b)) (fun b => f' (aux_sym_383 I b)) h
  refine ⟨AuxNs1985.finsetDef_367 I e, AuxNs1985.aux_lem_15764 e, fun ω => ?_⟩
  have h₁ : f' (aux_sym_383 I (AuxNs1985.aux_decl_105 I (AuxNs1985.finsetDef_367 I e ω))) = f' (AuxNs1985.finsetDef_367 I e ω) :=
    hf' (AuxNs1985.aux_lem_17267 _)
  have h₂ : f (aux_sym_383 I (AuxNs1985.aux_decl_105 I ω)) = f ω := hf (AuxNs1985.aux_lem_17267 _)
  rw [← h₁, AuxNs1985.aux_eq_lem_14025, he, h₂]
theorem finset_eq_lem_144 (σ : Equiv.Perm N) (hσ : ∀ n, AuxClass.size (σ n) = AuxClass.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (aux_sym_3124 I).move g = aux_sym_3124 (I.image σ) ∧ (aux_sym_90 I).move g = aux_sym_90 (I.image σ) :=
  ⟨AuxNs1985.auxDef_7825 σ hσ, AuxNs1985.of_finset_lem_139 hσ hS, AuxNs1985.aux_eq_lem_13134 hσ,
    fun I => ⟨AuxNs1985.eq_of_finset_lem_416 hσ I, AuxNs1985.eq_of_finset_lem_197 hσ I⟩⟩
end AuxNs1889

theorem aux_lem_27538 (Z : aux_sym_384 aux_sym_247) {g h : aux_sym_4202 aux_sym_247} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans' (hg _) (hh ω)
theorem aux_lem_29574 (Z : aux_sym_384 aux_sym_247) {g : aux_sym_4202 aux_sym_247} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  simpa using Z.symm' (hg (g.1⁻¹ ω))
def aux_sym_472 (Z : aux_sym_384 aux_sym_247) : Subgroup (aux_sym_4202 aux_sym_247) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => aux_lem_27538 Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => aux_lem_29574 Z hg

theorem aux_eq_lem_272 (J A : Finset aux_sym_247) : ∃ σ : Equiv.Perm aux_sym_247, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := AuxNs1985.aux_eq_lem_272 J A

def aux_sym_247.aux_sym_240 (c : ℕ) (n : aux_sym_247) : aux_sym_247 := (n.1, Nat.pair c n.2)
theorem aux_sym_247.aux_lem_20930 {c c' : ℕ} {n n' : aux_sym_247} (h : aux_sym_247.aux_sym_240 c n = aux_sym_247.aux_sym_240 c' n') : c = c' ∧ n = n' := by
  obtain ⟨hc, h₂⟩ := Nat.pair_eq_pair.1 (congrArg Prod.snd h :)
  exact ⟨hc, Prod.ext (congrArg Prod.fst h :) h₂⟩
def aux_sym_247.aux_sym_81 (c : ℕ) (ω : auxDef_77 aux_sym_247) : auxDef_77 aux_sym_247 := fun n => ω (aux_sym_247.aux_sym_240 c n)
def aux_sym_247.auxDef_7979 (c : ℕ) : aux_sym_384 aux_sym_247 := Setoid.ker fun (ω : auxDef_77 aux_sym_247) (n : {n // ∀ m, aux_sym_247.aux_sym_240 c m ≠ n}) => ω n
def aux_sym_1917.aux_decl_2 (c : ℕ) (x : aux_sym_1917 aux_sym_247) : aux_sym_1917 aux_sym_247 := fun t =>
  if t ≤ 0 then Setoid.comap (aux_sym_247.aux_sym_81 c) (x t) ⊓ aux_sym_247.auxDef_7979 c else Setoid.comap (aux_sym_247.aux_sym_81 c) (x t)
private theorem comap_eq_of_finset_lem (c : ℕ) (I : Finset aux_sym_247) :
    Setoid.comap (aux_sym_247.aux_sym_81 c) (aux_sym_90 I) ⊓ aux_sym_247.auxDef_7979 c = aux_sym_90 (I.image (aux_sym_247.aux_sym_240 c)) := by
  ext a b
  constructor
  · rintro ⟨h₁, h₂⟩
    refine AuxNs2836.aux_sym_8342.2 fun n hn => ?_
    by_cases copy : ∃ m, aux_sym_247.aux_sym_240 c m = n
    · obtain ⟨m, rfl⟩ := copy
      exact AuxNs2836.aux_sym_8342.1 h₁ m fun hm => hn (Finset.mem_image_of_mem _ hm)
    · exact congrFun h₂ ⟨n, fun m hm => copy ⟨m, hm⟩⟩
  · intro h
    refine ⟨AuxNs2836.aux_sym_8342.2 fun m hm => AuxNs2836.aux_sym_8342.1 h (aux_sym_247.aux_sym_240 c m) fun mem => ?_,
      funext fun n => AuxNs2836.aux_sym_8342.1 h n fun mem => ?_⟩
    · obtain ⟨m', hm', e⟩ := Finset.mem_image.1 mem
      exact hm ((aux_sym_247.aux_lem_20930 e).2 ▸ hm')
    · obtain ⟨m, -, e⟩ := Finset.mem_image.1 mem
      exact n.2 m e

theorem eq_of_finset_lem_372 (c : ℕ) (I : Finset aux_sym_247) : ∃ g : aux_sym_4202 aux_sym_247,
    (aux_sym_3124 I).move g.1 = aux_sym_3124 (I.image (aux_sym_247.aux_sym_240 c)) ∧ (aux_sym_90 I).move g.1 = aux_sym_90 (I.image (aux_sym_247.aux_sym_240 c)) ∧
      ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 I → x.aux_decl_2 c = x.move g.1 := by
  obtain ⟨σ, S, keep, h_step_56003, fix⟩ :=
    AuxNs1985.finset_eq_lem_33 I (aux_sym_247.aux_sym_240 c) (fun _ _ _ _ e => (aux_sym_247.aux_lem_20930 e).2) fun _ _ => rfl
  obtain ⟨g, hg, aux_sym_2772, aux_sym_8187⟩ := finset_eq_lem_144 σ (fun n => congrArg (· + 2) (keep n)) S fix
  have image : I.image σ = I.image (aux_sym_247.aux_sym_240 c) := Finset.image_congr h_step_56003
  have agree (ω : auxDef_77 aux_sym_247) : aux_sym_3124 I (aux_sym_247.aux_sym_81 c ω) (g.symm ω) :=
    AuxNs2836.aux_iff_lem_2007.2 fun n hn => Fin.ext <| by
      rw [← aux_sym_2772 (g.symm ω) n, g.apply_symm_apply]
      exact AuxNs1985.aux_eq_lem_4963 ω (h_step_56003 n hn).symm
  have comap_eq {Y : aux_sym_384 aux_sym_247} (hY : Y.aux_sym_7508 I) : Setoid.comap (aux_sym_247.aux_sym_81 c) Y = Y.move g := by
    ext a b
    exact AuxNs1985.aux_iff_lem_860 hY (agree a) (agree b)
  refine ⟨⟨g, S, hg⟩, image ▸ (aux_sym_8187 I).1, image ▸ (aux_sym_8187 I).2, fun x hx => funext fun t => ?_⟩
  change aux_sym_1917.aux_decl_2 c x t = aux_sym_384.move g (x t)
  rcases le_or_gt t 0 with ht | ht
  · rw [aux_sym_1917.aux_decl_2, ite_eq_left ht, hx.neg t ht, aux_sym_384.aux_eq_lem_387, (aux_sym_8187 I).2, image, ← comap_eq_of_finset_lem,
      ← comap_eq (Y := x.aux_decl_158 I t) le_sup_right, ← inf_assoc]
    rfl
  · rw [aux_sym_1917.aux_decl_2, ite_eq_right ht.not_ge, comap_eq (hx.pos t ht)]

end aux_sym_4249
