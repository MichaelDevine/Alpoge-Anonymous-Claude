module

public import Proofs.Complex.SubgroupComplexFinsetEq2
public import Proofs.Prime.PrimeFinsetProdMem
public import Proofs.Complex.SubgroupComplexFinsetEq
public import Proofs.Complex.SubgroupPrimeCoprimeEq
public import Proofs.Prime.SubgroupCoprime

@[expose] public section

namespace aux_sym_10207

open scoped Classical

open Module

namespace SubgroupComplexNs4

variable {G : Type*} [Group G] [Fintype G]

noncomputable def subgroupDef_9 (H : Subgroup G) (g : G) : ℤ :=
  ((eq_of_subgroup_lem_9 H g).choose : ℤ)

theorem complex_eq_of_subgroup_lem_2 (H : Subgroup G) (g : G) : ((subgroupDef_9 H g : ℤ) : ℂ) = subgroupComplexDef_12 H 1 g := by
  rw [subgroupDef_9, Int.cast_natCast]
  exact (eq_of_subgroup_lem_9 H g).choose_spec.symm

def aux_sym_1281 (G : Type*) [Group G] [Fintype G] : Set (G → ℤ) :=
  {f | ∃ H : Subgroup G, AuxNs2126 H ∧ f = subgroupDef_9 H}

theorem of_subgroup_lem_6 {H L : Subgroup G} (hH : AuxNs2126 H) (hL : L ≤ H) :
    AuxNs2126 L :=
  AuxNs2126.aux_lem_458 (hH.aux_lem_20 (L.subgroupOf H))
    (Subgroup.subgroupOfEquivOfLe hL).toMonoidHom (Subgroup.subgroupOfEquivOfLe hL).surjective

theorem sum_mem_of_subgroup_lem {ι : Type} [Fintype ι] (L : ι → Subgroup G)
    (hL : ∀ i, AuxNs2126 (L i)) : (∑ i, subgroupDef_9 (L i)) ∈ AddSubgroup.closure (aux_sym_1281 G) :=
  sum_mem fun i _ => AddSubgroup.subset_closure ⟨L i, hL i, rfl⟩

theorem aux_lem_13590 {a b : G → ℤ} (ha : a ∈ aux_sym_1281 G) (hb : b ∈ aux_sym_1281 G) :
    a * b ∈ AddSubgroup.closure (aux_sym_1281 G) := by
  obtain ⟨H, hH, rfl⟩ := ha
  obtain ⟨K, -, rfl⟩ := hb
  obtain ⟨ι, _, L, h_step_12701, aux_sym_8200⟩ := subgroup_sum_le_lem H K
  have key : subgroupDef_9 H * subgroupDef_9 K = ∑ i, subgroupDef_9 (L i) := by
    funext g
    apply Int.cast_injective (α := ℂ)
    simp only [Pi.mul_apply, Finset.sum_apply, Int.cast_mul, Int.cast_sum, complex_eq_of_subgroup_lem_2]
    exact aux_sym_8200 g
  rw [key]
  exact sum_mem_of_subgroup_lem L fun i => of_subgroup_lem_6 hH (h_step_12701 i)

theorem aux_mem_lem_1018 {a b : G → ℤ} (ha : a ∈ AddSubgroup.closure (aux_sym_1281 G))
    (hb : b ∈ AddSubgroup.closure (aux_sym_1281 G)) : a * b ∈ AddSubgroup.closure (aux_sym_1281 G) := by
  have hgen : ∀ x ∈ aux_sym_1281 G, ∀ y ∈ AddSubgroup.closure (aux_sym_1281 G),
      x * y ∈ AddSubgroup.closure (aux_sym_1281 G) := by
    intro x hx y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact aux_lem_13590 hx hy
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact hgen x hx b hb
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

theorem aux_mem_lem_1175 : (1 : G → ℤ) ∈ AddSubgroup.closure (aux_sym_1281 G) := by
  by_contra h1
  obtain ⟨x, p, hp, hdvd⟩ :=
    prime_mem_lem_2 (AddSubgroup.closure (aux_sym_1281 G)) (fun a ha b hb => aux_mem_lem_1018 ha hb) h1
  obtain ⟨H, m, hH, hm, aux_sym_6094⟩ := subgroup_eq_of_prime_lem x p hp
  have hmem : subgroupDef_9 H ∈ AddSubgroup.closure (aux_sym_1281 G) :=
    AddSubgroup.subset_closure ⟨H, hH, rfl⟩
  have aux_sym_1515 : subgroupDef_9 H x = m := by
    apply Int.cast_injective (α := ℂ)
    rw [complex_eq_of_subgroup_lem_2, hm]
    exact (Int.cast_natCast m).symm
  have hpx := hdvd _ hmem
  rw [aux_sym_1515] at hpx
  exact aux_sym_6094 (Int.natCast_dvd_natCast.mp hpx)

theorem sum_lem_35 {f : G → ℤ} (hf : f ∈ AddSubgroup.closure (aux_sym_1281 G)) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (a : ι → ℤ), (∀ i, AuxNs2126 (H i)) ∧
      ∀ g : G, ∑ i, (a i : ℂ) * subgroupComplexDef_12 (H i) 1 g = f g := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨H, hH, rfl⟩ := hf
    exact ⟨Unit, inferInstance, fun _ => H, fun _ => 1, fun _ => hH,
      fun g => by simp [complex_eq_of_subgroup_lem_2]⟩
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun g => by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨ι₁, _, H₁, a₁, hq₁, hs₁⟩ := h₁
    obtain ⟨ι₂, _, H₂, a₂, hq₂, hs₂⟩ := h₂
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim H₁ H₂, Sum.elim a₁ a₂, fun i => ?_, fun g => ?_⟩
    · rcases i with i | i
      exacts [hq₁ i, hq₂ i]
    · rw [Fintype.sum_sum_type]
      refine (congrArg₂ (· + ·) (hs₁ g) (hs₂ g)).trans ?_
      rw [Pi.add_apply, Int.cast_add]
  | neg f _ h =>
    obtain ⟨ι, _, H, a, hq, hs⟩ := h
    refine ⟨ι, inferInstance, H, fun i => -a i, hq, fun g => ?_⟩
    rw [Pi.neg_apply, Int.cast_neg, ← hs g, ← Finset.sum_neg_distrib]
    simp

end SubgroupComplexNs4

theorem subgroup_complex_eq_lem_3 (G : Type*) [Group G] [Fintype G] :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (a : ι → ℤ), (∀ i, AuxNs2126 (H i)) ∧
      ∀ g : G, ∑ i, (a i : ℂ) * subgroupComplexDef_12 (H i) 1 g = 1 := by
  obtain ⟨ι, hι, H, a, hq, hs⟩ :=
    SubgroupComplexNs4.sum_lem_35 (SubgroupComplexNs4.aux_mem_lem_1175 (G := G))
  exact ⟨ι, hι, H, a, hq, fun g => by rw [hs g]; simp⟩

end aux_sym_10207
