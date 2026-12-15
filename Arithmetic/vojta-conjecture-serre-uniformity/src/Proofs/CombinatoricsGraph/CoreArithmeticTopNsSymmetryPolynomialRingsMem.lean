module

public import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticTopNsTopCoreArithmeticTop

@[expose] public section

namespace PlacedTensorLiouville.CoreArithmeticTopNs

variable {A B : Type*}

noncomputable def polynomial_rings_mem_lem_2 (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def wittSubspaceDef_534 (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem combinatorics_graph_eq_lem_6112 (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) : polynomial_rings_mem_lem_2 c (n + n') = polynomial_rings_mem_lem_2 c n + polynomial_rings_mem_lem_2 c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem combinatorics_graph_eq_lem_618 (c : A → B →₀ ℤ) (a : A) (k : ℕ) : polynomial_rings_mem_lem_2 c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem combinatorics_graph_eq_lem_342 (γ : A → ℝ) (n n' : A →₀ ℕ) : wittSubspaceDef_534 γ (n + n') = wittSubspaceDef_534 γ n + wittSubspaceDef_534 γ n' :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

private theorem combinatorics_graph_eq_lem_3204 (γ : A → ℝ) (a : A) (k : ℕ) : wittSubspaceDef_534 γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def combinatoricsGraphDef_492 (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) where
  toFun := polynomial_rings_mem_lem_2 c
  map_zero' := Finsupp.sum_zero_index
  map_add' := combinatorics_graph_eq_lem_6112 c

private noncomputable def combinatoricsGraphDef_382 (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ where
  toFun := wittSubspaceDef_534 γ
  map_zero' := Finsupp.sum_zero_index
  map_add' := combinatorics_graph_eq_lem_342 γ

private theorem combinatorics_graph_exists_lem_386 {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, polynomial_rings_mem_lem_2 c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, polynomial_rings_mem_lem_2 c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, polynomial_rings_mem_lem_2 c n = v := by
  change v ∈ AddMonoidHom.mrange (combinatoricsGraphDef_492 c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w core_arithmetic_eq_lem_15176 hw => exact add_mem core_arithmetic_eq_lem_15176 hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (combinatoricsGraphDef_492 c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (combinatoricsGraphDef_492 c) from neg b) m

private theorem combinatorics_graph_eq_lem_2966 (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  conv_lhs => rw [← v.sum_single, map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) : (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem combinatorics_graph_eq_lem_5818 {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X) (r : R) :
    move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

private noncomputable def trace {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H] :
    (X →₀ R) →+ (X →₀ R) :=
  ∑ h : H, move (h : G)

private theorem combinatorics_graph_prop_of_sum_lem {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H]
    (v : X →₀ R) : trace H v = ∑ h : H, move (h : G) v :=
  AddMonoidHom.finsetSum_apply _ _ _

variable [MulAction G B]

private noncomputable def IsAbsExistsPred108 (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem combinatorics_graph_eq_zero_lem_442 {s t : Set G} (hst : s ⊆ t) : IsAbsExistsPred108 B s ≤ IsAbsExistsPred108 B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, h⟩ => ⟨g, hst hg, h⟩

private theorem combinatorics_graph_eq_zero_lem_596 {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {v : B →₀ ℤ}
    (core_arithmetic_eq_lem_15176 : v ∈ IsAbsExistsPred108 B s) : trace H v = 0 := by
  refine (AddSubgroup.closure_le (trace H).ker).2 ?_ core_arithmetic_eq_lem_15176
  rintro _ ⟨g, hg, b, rfl⟩
  have hshift : trace H (Finsupp.single (g • b) (1 : ℤ)) = trace H (Finsupp.single b 1) := by
    simp only [combinatorics_graph_prop_of_sum_lem, combinatorics_graph_eq_lem_5818]
    exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hs hg⟩ : H)) _ _ fun h => by simp [mul_smul]
  simp [map_sub, hshift]

variable [MulAction G A]

private theorem combinatorics_graph_eq_lem_1734 {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G) (a : A) :
    move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem combinatorics_graph_eq_lem_5476 {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G)
    (n : A →₀ ℕ) : polynomial_rings_mem_lem_2 c (move g n) = move g (polynomial_rings_mem_lem_2 c n) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [polynomial_rings_mem_lem_2]
  | add n n' hn hn' => simp only [map_add, combinatorics_graph_eq_lem_6112, hn, hn']
  | single a k => rw [combinatorics_graph_eq_lem_5818, combinatorics_graph_eq_lem_618, combinatorics_graph_eq_lem_618, map_nsmul, combinatorics_graph_eq_lem_1734 hc]

omit [MulAction G B] in
private theorem combinatorics_graph_eq_lem_596 {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G) (n : A →₀ ℕ) :
    wittSubspaceDef_534 γ (move g n) = wittSubspaceDef_534 γ n := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add n n' hn hn' => simp only [map_add, combinatorics_graph_eq_lem_342, hn, hn']
  | single a k => rw [combinatorics_graph_eq_lem_5818, combinatorics_graph_eq_lem_3204, combinatorics_graph_eq_lem_3204, hγ]

private theorem combinatorics_graph_le_lem_2030 {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (polynomial_rings_eq_lem_1752 : ∀ n : A →₀ ℕ, polynomial_rings_mem_lem_2 c n = 0 → wittSubspaceDef_534 γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ} (hn : polynomial_rings_mem_lem_2 c n ∈ IsAbsExistsPred108 B s) :
    wittSubspaceDef_534 γ n ≤ 0 := by
  have h_step_hyp_57016 : polynomial_rings_mem_lem_2 c (trace H n) = 0 := by
    rw [← combinatorics_graph_eq_zero_lem_596 hs hn, combinatorics_graph_prop_of_sum_lem, combinatorics_graph_prop_of_sum_lem]
    exact (map_sum (combinatoricsGraphDef_492 c) _ _).trans (Finset.sum_congr rfl fun h _ => combinatorics_graph_eq_lem_5476 hc h n)
  have h_eq_hyp_1620 : wittSubspaceDef_534 γ (trace H n) = Fintype.card H * wittSubspaceDef_534 γ n := by
    rw [combinatorics_graph_prop_of_sum_lem, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (map_sum (combinatoricsGraphDef_382 γ) _ _).trans (Finset.sum_congr rfl fun h _ => combinatorics_graph_eq_lem_596 hγ h n)
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  exact nonpos_of_mul_nonpos_right (h_eq_hyp_1620 ▸ polynomial_rings_eq_lem_1752 _ h_step_hyp_57016) hcard

omit [MulAction G A] in
private noncomputable def combinatoricsGraphDef_414 (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ) (γ : A → ℝ) :
    AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), polynomial_rings_mem_lem_2 c n - x.1 ∈ IsAbsExistsPred108 B (s : Set G) ∧ wittSubspaceDef_534 γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [polynomial_rings_mem_lem_2], by simp [wittSubspaceDef_534]⟩
  add_mem' := by
    classical
    rintro x y ⟨s, n, hn, hn'⟩ ⟨t, m, hm, hm'⟩
    refine ⟨s ∪ t, n + m, ?_, by rw [combinatorics_graph_eq_lem_342, hn', hm', Prod.snd_add]⟩
    rw [combinatorics_graph_eq_lem_6112, Prod.fst_add, add_sub_add_comm, Finset.coe_union]
    exact add_mem (combinatorics_graph_eq_zero_lem_442 Set.subset_union_left hn) (combinatorics_graph_eq_zero_lem_442 Set.subset_union_right hm)

omit [MulAction G A] in
private theorem combinatorics_graph_mem_lem_254 (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (polynomial_rings_mem_lem_2 c n, wittSubspaceDef_534 γ n) ∈ combinatoricsGraphDef_414 G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem combinatorics_graph_mem_lem_240 (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ combinatoricsGraphDef_414 G c γ :=
  ⟨{g}, 0, AddSubgroup.subset_closure ⟨g, by simp, b, by simp [polynomial_rings_mem_lem_2]⟩, by simp [wittSubspaceDef_534]⟩

end Symmetry

theorem combinatorics_graph_le_lem_2796 {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (polynomial_rings_eq_lem_1752 : ∀ n : A →₀ ℕ, polynomial_rings_mem_lem_2 c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, polynomial_rings_mem_lem_2 c n = Finsupp.single b 1) (neg : ∀ b, ∃ n, polynomial_rings_mem_lem_2 c n = -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧ ∀ (g : G) b, f (g • b) = f b := by
  have h_eq_hyp_1620 : CoreArithmeticTopNs2 (combinatoricsGraphDef_414 G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := hG s
    have := Fintype.ofFinite (Subgroup.closure (s : Set G))
    exact combinatorics_graph_le_lem_2030 hc hγ polynomial_rings_eq_lem_1752 Subgroup.subset_closure (by simpa using hn)
  have core_arithmetic_eq_lem_7230 : ∀ v, ∃ t, (v, t) ∈ combinatoricsGraphDef_414 G c γ := fun v => by
    obtain ⟨n, rfl⟩ := combinatorics_graph_exists_lem_386 pos neg v
    exact ⟨_, combinatorics_graph_mem_lem_254 c γ n⟩
  obtain ⟨F, hF⟩ := h_eq_hyp_1620.core_arithmetic_mem_of_prime_lem_6 core_arithmetic_eq_lem_7230
  have h_step_hyp_35236 : ∀ (g : G) b, F (Finsupp.single (g • b) 1) ≤ F (Finsupp.single b 1) := fun g b => by
    simpa using hF _ _ (combinatorics_graph_mem_lem_240 c γ g b)
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => le_antisymm (h_step_hyp_35236 g b) ?_⟩
  · rw [← combinatorics_graph_eq_lem_2966]
    simpa [combinatorics_graph_eq_lem_618, combinatorics_graph_eq_lem_3204] using hF _ _ (combinatorics_graph_mem_lem_254 c γ (Finsupp.single a 1))
  · simpa using h_step_hyp_35236 g⁻¹ (g • b)

end PlacedTensorLiouville.CoreArithmeticTopNs
