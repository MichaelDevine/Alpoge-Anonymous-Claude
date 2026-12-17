module
public import Proofs.Convex.ConvexMeasureIntegralDefs
import Proofs.Finset.FinsetCard39
import Proofs.Finset.FinsetMod37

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
  ⟨fun ω => (aux_sym_90 I).refl' ω, fun _ _ e => e⟩
theorem AuxNs4763.mul {g h : Equiv.Perm (auxDef_77 N)} (hg : AuxNs4763 g) (hh : AuxNs4763 h) :
    AuxNs4763 (g * h) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨J, aux_sym_5952⟩ := hh
  exact ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (aux_sym_5952.mono Finset.subset_union_right)⟩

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
  Finite.of_injective (fun g : subgroupFinsetDef_3 I => AuxNs1985.auxDef_1290 (g.2 : Renaming g.1 I))
    fun a b h => Subtype.ext (AuxNs1985.aux_eq_lem_11056 a.2 b.2 (congrArg DFunLike.coe h))
theorem aux_sym_4202.aux_lem_21185 (s : Finset (aux_sym_4202 N)) : Finite (Subgroup.closure (s : Set (aux_sym_4202 N))) := by
  choose J aux_sym_5952 using fun g : aux_sym_4202 N => (g.2 : ∃ I : Finset N, Renaming g.1 I)
  let H : Subgroup (aux_sym_4202 N) := (subgroupFinsetDef_3 (s.biUnion J)).comap (aux_sym_4202 N).subtype
  have hle : Subgroup.closure (s : Set (aux_sym_4202 N)) ≤ H :=
    (Subgroup.closure_le H).2 fun g hg => (aux_sym_5952 g).mono (Finset.subset_biUnion_of_mem J hg)
  have : Finite H := @Finite.of_injective _ _ (of_finset_lem_343 _) (fun g : H => (⟨g.1.1, g.2⟩ : subgroupFinsetDef_3 (s.biUnion J)))
    fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : subgroupFinsetDef_3 (s.biUnion J) => x.1) h))
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
theorem aux_eq_lem_11958 (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (AuxClass.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨AuxNs1985.finsetDef_367 I e, AuxNs1985.aux_lem_15764 e, fun ω n => congrFun (AuxNs1985.aux_eq_lem_14025 e ω) n⟩

theorem aux_sym_384.aux_eq_lem_3549 (Y : aux_sym_384 N) : Y.move 1 = Y := Setoid.ext fun _ _ => Iff.rfl
theorem aux_sym_384.move_mul (g h : Equiv.Perm (auxDef_77 N)) (Y : aux_sym_384 N) : Y.move (g * h) = (Y.move h).move g :=
  Setoid.ext fun _ _ => Iff.rfl
theorem aux_sym_384.aux_eq_lem_387 (g : Equiv.Perm (auxDef_77 N)) (Y Y' : aux_sym_384 N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g :=
  (AuxNs2836.auxDef_9082 g).map_inf Y Y'
theorem aux_sym_384.aux_eq_lem_11064 (g : Equiv.Perm (auxDef_77 N)) (Y Y' : aux_sym_384 N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (AuxNs2836.auxDef_9082 g).map_sup Y Y'
theorem aux_sym_384.aux_iff_lem_1183 (g : Equiv.Perm (auxDef_77 N)) {Y Y' : aux_sym_384 N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (AuxNs2836.auxDef_9082 g).le_iff_le
theorem Renaming.eq_of_finset_lem_403 {g : Equiv.Perm (auxDef_77 N)} {I : Finset N} (h : Renaming g I) :
    (aux_sym_3124 I).move g = aux_sym_3124 I ∧ (aux_sym_90 I).move g = aux_sym_90 I :=
  ⟨AuxNs2836.aux_eq_lem_5796 h (AuxNs1985.aux_lem_32080 h), AuxNs2836.aux_eq_lem_12130 (AuxNs1985.aux_lem_32080 h)⟩
theorem Renaming.aux_eq_lem_4608 {g : Equiv.Perm (auxDef_77 N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : aux_sym_384 N} (hY : Y.aux_sym_7508 I') : Y.move g = Y := by
  have k : ∀ a, Y (g.symm a) a := fun a => hY (AuxNs1985.aux_le_lem_10363 hd ((AuxNs1985.aux_lem_32080 h).1 a))
  exact Setoid.ext fun a b => ⟨fun e => Y.trans (Y.symm (k a)) (Y.trans e (k b)),
    fun e => Y.trans (k a) (Y.trans e (Y.symm (k b)))⟩
theorem Renaming.aux_eq_lem_6048 {g : Equiv.Perm (auxDef_77 N)} {I : Finset N} (h : Renaming g I) {Y : aux_sym_384 N}
    (hY : Y.aux_sym_7508 I) : (Y.move g).aux_sym_7508 I ∧ aux_sym_6188 I (Y.move g) = aux_sym_6188 I Y :=
  ⟨fun a b e => hY ((AuxNs1985.aux_lem_32080 h).2 a b e), AuxNs1985.aux_eq_lem_6048 h hY⟩
theorem aux_sym_1917.aux_eq_lem_3549 (x : aux_sym_1917 N) : x.move 1 = x := funext fun t => aux_sym_384.aux_eq_lem_3549 (x t)
theorem aux_sym_1917.move_mul (g h : Equiv.Perm (auxDef_77 N)) (x : aux_sym_1917 N) : x.move (g * h) = (x.move h).move g :=
  funext fun t => aux_sym_384.move_mul g h (x t)

open Classical in
def finsetCardDef_46 {α : Type} (I : Finset N) (f : auxDef_77 N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (AuxClass.size (n : N)) => f (aux_sym_383 I b) = a).card
theorem aux_lem_28708 {α : Type} (I : Finset N) (f f' : auxDef_77 N → α) (hf : aux_sym_384.aux_sym_7508 (Setoid.ker f) I)
    (hf' : aux_sym_384.aux_sym_7508 (Setoid.ker f') I) (h : ∀ a, finsetCardDef_46 I f a = finsetCardDef_46 I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  unfold finsetCardDef_46 at h
  obtain ⟨e, he⟩ := AuxNs1985.eq_of_finset_card_lem_7 (fun b => f (aux_sym_383 I b)) (fun b => f' (aux_sym_383 I b))
    fun a => by convert h a
  refine ⟨AuxNs1985.finsetDef_367 I e, AuxNs1985.aux_lem_15764 e, fun ω => ?_⟩
  have h₁ : aux_sym_3124 I (AuxNs1985.finsetDef_367 I e ω) (aux_sym_383 I (e (AuxNs1985.aux_decl_105 I ω))) :=
    AuxNs1985.aux_iff_lem_340.2 (by rw [AuxNs1985.aux_eq_lem_14025, AuxNs1985.aux_eq_lem_10882])
  exact (hf' h₁).trans ((he _).trans (hf (AuxNs1985.aux_lem_17267 ω)))
theorem finset_eq_lem_144 (σ : Equiv.Perm N) (hσ : ∀ n, AuxClass.size (σ n) = AuxClass.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (aux_sym_3124 I).move g = aux_sym_3124 (I.image σ) ∧ (aux_sym_90 I).move g = aux_sym_90 (I.image σ) :=
  ⟨AuxNs1985.auxDef_7825 σ hσ, AuxNs1985.of_finset_lem_139 hσ hS, AuxNs1985.aux_eq_lem_13134 hσ,
    fun I => ⟨AuxNs1985.eq_of_finset_lem_416 hσ I, AuxNs1985.eq_of_finset_lem_197 hσ I⟩⟩
end AuxNs1889

theorem aux_lem_27538 (Z : aux_sym_384 aux_sym_247) {g h : aux_sym_4202 aux_sym_247} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans (hg (h.1 ω)) (hh ω)
theorem aux_lem_29574 (Z : aux_sym_384 aux_sym_247) {g : aux_sym_4202 aux_sym_247} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  have k := hg (g.1.symm ω)
  rw [Equiv.apply_symm_apply] at k
  exact Z.symm k
def aux_sym_472 (Z : aux_sym_384 aux_sym_247) : Subgroup (aux_sym_4202 aux_sym_247) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => aux_lem_27538 Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => aux_lem_29574 Z hg

theorem aux_eq_lem_272 (J A : Finset aux_sym_247) : ∃ σ : Equiv.Perm aux_sym_247, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := AuxNs1985.aux_eq_lem_272 J A

def aux_sym_247.aux_sym_240 (c : ℕ) (n : aux_sym_247) : aux_sym_247 := (n.1, Nat.pair c n.2)
theorem aux_sym_247.aux_lem_20930 {c c' : ℕ} {n n' : aux_sym_247} (h : aux_sym_247.aux_sym_240 c n = aux_sym_247.aux_sym_240 c' n') : c = c' ∧ n = n' := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact ⟨(Nat.pair_eq_pair.1 h₂).1, Prod.ext h₁ (Nat.pair_eq_pair.1 h₂).2⟩
def aux_sym_247.aux_sym_81 (c : ℕ) (ω : auxDef_77 aux_sym_247) : auxDef_77 aux_sym_247 := fun n => ω (aux_sym_247.aux_sym_240 c n)
def aux_sym_247.auxDef_7979 (c : ℕ) : aux_sym_384 aux_sym_247 := Setoid.ker fun (ω : auxDef_77 aux_sym_247) (n : {n // ∀ m, aux_sym_247.aux_sym_240 c m ≠ n}) => ω n
def aux_sym_1917.aux_decl_2 (c : ℕ) (x : aux_sym_1917 aux_sym_247) : aux_sym_1917 aux_sym_247 := fun t =>
  if t ≤ 0 then Setoid.comap (aux_sym_247.aux_sym_81 c) (x t) ⊓ aux_sym_247.auxDef_7979 c else Setoid.comap (aux_sym_247.aux_sym_81 c) (x t)

private theorem comap_eq_of_finset_lem (c : ℕ) (I : Finset aux_sym_247) :
    Setoid.comap (aux_sym_247.aux_sym_81 c) (aux_sym_90 I) ⊓ aux_sym_247.auxDef_7979 c = aux_sym_90 (I.image (aux_sym_247.aux_sym_240 c)) := by
  ext a b
  refine ⟨fun ⟨h₁, h₂⟩ => AuxNs2836.aux_sym_8342.2 fun m hm => ?_, fun h => ⟨AuxNs2836.aux_sym_8342.2 fun n hn => ?_, ?_⟩⟩
  · rcases em (∃ n, aux_sym_247.aux_sym_240 c n = m) with ⟨n, rfl⟩ | hc
    · exact AuxNs2836.aux_sym_8342.1 h₁ n fun hn => hm (Finset.mem_image_of_mem _ hn)
    · exact congrFun h₂ ⟨m, fun n e => hc ⟨n, e⟩⟩
  · refine AuxNs2836.aux_sym_8342.1 h _ fun hm => ?_
    obtain ⟨_, hn', e⟩ := Finset.mem_image.1 hm
    exact hn ((aux_sym_247.aux_lem_20930 e).2 ▸ hn')
  · exact funext fun m => AuxNs2836.aux_sym_8342.1 h m.1 fun hm => by
      obtain ⟨n, -, e⟩ := Finset.mem_image.1 hm
      exact m.2 n e

theorem eq_of_finset_lem_372 (c : ℕ) (I : Finset aux_sym_247) : ∃ g : aux_sym_4202 aux_sym_247,
    (aux_sym_3124 I).move g.1 = aux_sym_3124 (I.image (aux_sym_247.aux_sym_240 c)) ∧ (aux_sym_90 I).move g.1 = aux_sym_90 (I.image (aux_sym_247.aux_sym_240 c)) ∧
      ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 I → x.aux_decl_2 c = x.move g.1 := by
  obtain ⟨σ, S, h_step_13932, h_step_5365, h_step_23319⟩ := AuxNs1985.finset_eq_lem_33 I (aux_sym_247.aux_sym_240 c)
    (fun a _ b _ e => (aux_sym_247.aux_lem_20930 e).2) fun _ _ => rfl
  have hσ : ∀ n, AuxClass.size (σ n) = AuxClass.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [h_step_13932]
  obtain ⟨g, hg, h_step_27942, h_step_13974⟩ := finset_eq_lem_144 σ hσ S h_step_23319
  have aux_sym_6739 : I.image σ = I.image (aux_sym_247.aux_sym_240 c) := Finset.image_congr fun n hn => h_step_5365 n hn
  obtain ⟨h_step_20624, hoff⟩ := h_step_13974 I
  rw [aux_sym_6739] at h_step_20624 hoff
  have key : ∀ a, aux_sym_3124 I (g.symm a) (aux_sym_247.aux_sym_81 c a) := fun a => AuxNs2836.aux_iff_lem_2007.2 fun n hn => Fin.ext <| by
    have k := h_step_27942 (g.symm a) n
    rw [Equiv.apply_symm_apply, h_step_5365 n hn] at k
    exact k.symm
  have h_step_56003 : ∀ R : aux_sym_384 aux_sym_247, R.aux_sym_7508 I → Setoid.comap (aux_sym_247.aux_sym_81 c) R = R.move g := fun R hR =>
    Setoid.ext fun a b => (AuxNs1985.aux_iff_lem_860 hR (key a) (key b)).symm
  refine ⟨⟨g, S, hg⟩, h_step_20624, hoff, fun x hx => funext fun t => ?_⟩
  show (if t ≤ 0 then _ else _) = aux_sym_384.move g (x t)
  split_ifs with ht
  · have hR : (x.aux_decl_158 I t).aux_sym_7508 I := show aux_sym_3124 I ≤ x t ⊔ aux_sym_3124 I from le_sup_right
    have hc : ∀ A B : aux_sym_384 aux_sym_247, Setoid.comap (aux_sym_247.aux_sym_81 c) (A ⊓ B) =
        Setoid.comap (aux_sym_247.aux_sym_81 c) A ⊓ Setoid.comap (aux_sym_247.aux_sym_81 c) B := fun _ _ => Setoid.ext fun _ _ => Iff.rfl
    rw [hx.neg t ht, aux_sym_384.aux_eq_lem_387, hoff, hc, inf_assoc, comap_eq_of_finset_lem, h_step_56003 _ hR]
  · exact h_step_56003 _ (hx.pos t (lt_of_not_ge ht))
end aux_sym_4249
