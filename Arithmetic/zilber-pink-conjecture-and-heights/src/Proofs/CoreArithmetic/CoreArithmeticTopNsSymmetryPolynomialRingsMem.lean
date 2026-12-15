module

public import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticTopNsTopCoreArithmeticTopPart2

@[expose] public section

namespace PlacedTensorLiouville.CoreArithmeticTopNs

variable {A B : Type*}

noncomputable def polynomial_rings_mem_lem_2 (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def wittSubspaceDef_534 (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem combinatorics_graph_eq_lem_6112 (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) :
    polynomial_rings_mem_lem_2 c (n + n') = polynomial_rings_mem_lem_2 c n + polynomial_rings_mem_lem_2 c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem combinatorics_graph_eq_lem_618 (c : A → B →₀ ℤ) (a : A) (k : ℕ) :
    polynomial_rings_mem_lem_2 c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem combinatorics_graph_eq_lem_342 (γ : A → ℝ) (n n' : A →₀ ℕ) : wittSubspaceDef_534 γ (n + n') = wittSubspaceDef_534 γ n + wittSubspaceDef_534 γ n' :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by push_cast; ring

private theorem combinatorics_graph_eq_lem_3204 (γ : A → ℝ) (a : A) (k : ℕ) :
    wittSubspaceDef_534 γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def combinatoricsGraphDef_492 (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) := .mk' _ (combinatorics_graph_eq_lem_6112 c)

private noncomputable def combinatoricsGraphDef_382 (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ := .mk' _ (combinatorics_graph_eq_lem_342 γ)

private theorem sum_eq_zero_lem_160 (c : A → B →₀ ℤ) : polynomial_rings_mem_lem_2 c 0 = 0 := Finsupp.sum_zero_index

private theorem combinatorics_graph_exists_lem_386 {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, polynomial_rings_mem_lem_2 c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, polynomial_rings_mem_lem_2 c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, polynomial_rings_mem_lem_2 c n = v := by
  change v ∈ AddMonoidHom.mrange (combinatoricsGraphDef_492 c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w core_arithmetic_eq_lem_15176 hw => exact add_mem core_arithmetic_eq_lem_15176 hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (combinatoricsGraphDef_492 c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (combinatoricsGraphDef_492 c) from neg b) m

private theorem combinatorics_graph_eq_lem_2966 (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w core_arithmetic_eq_lem_15176 hw => simp [Finsupp.sum_add_index', add_mul, core_arithmetic_eq_lem_15176, hw]
  | single b k =>
    rw [Finsupp.sum_single_index (by simp), ← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single,
      smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) :
    (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem combinatorics_graph_eq_lem_5818 {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X)
    (r : R) : move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

variable [MulAction G B]

private noncomputable def IsAbsExistsPred108 (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem combinatorics_graph_eq_zero_lem_442 {s t : Set G} (hst : s ⊆ t) : IsAbsExistsPred108 B s ≤ IsAbsExistsPred108 B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, b, core_arithmetic_eq_lem_15176⟩ => ⟨g, hst hg, b, core_arithmetic_eq_lem_15176⟩

variable [MulAction G A]

private theorem combinatorics_graph_eq_lem_1734 {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b)
    (g : G) (a : A) : move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem combinatorics_graph_eq_lem_5476 {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b)
    (g : G) (n : A →₀ ℕ) : polynomial_rings_mem_lem_2 c (move g n) = move g (polynomial_rings_mem_lem_2 c n) := by
  induction n using Finsupp.induction_linear <;>
    simp_all [sum_eq_zero_lem_160, combinatorics_graph_eq_lem_6112, combinatorics_graph_eq_lem_618, combinatorics_graph_eq_lem_5818, combinatorics_graph_eq_lem_1734 hc]

omit [MulAction G B] in
private theorem combinatorics_graph_eq_lem_596 {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G)
    (n : A →₀ ℕ) : wittSubspaceDef_534 γ (move g n) = wittSubspaceDef_534 γ n := by
  induction n using Finsupp.induction_linear <;> simp_all [combinatorics_graph_eq_lem_342, combinatorics_graph_eq_lem_3204, combinatorics_graph_eq_lem_5818]

private theorem combinatorics_graph_le_lem_2030 {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (polynomial_rings_eq_lem_1752 : ∀ n : A →₀ ℕ, polynomial_rings_mem_lem_2 c n = 0 → wittSubspaceDef_534 γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ}
    (hn : polynomial_rings_mem_lem_2 c n ∈ IsAbsExistsPred108 B s) : wittSubspaceDef_534 γ n ≤ 0 := by
  have hk : IsAbsExistsPred108 B s ≤ (∑ h : H, move (h : G) : (B →₀ ℤ) →+ (B →₀ ℤ)).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨g, hg, b, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, sub_eq_zero,
      AddMonoidHom.finsetSum_apply, combinatorics_graph_eq_lem_5818]
    exact Fintype.sum_equiv (Equiv.mulRight ⟨g, hs hg⟩) _ _ fun h => by simp [mul_smul]
  have h := polynomial_rings_eq_lem_1752 (∑ h : H, move (h : G) n) <| by
    change combinatoricsGraphDef_492 c _ = 0
    simpa [map_sum, combinatoricsGraphDef_492, combinatorics_graph_eq_lem_5476 hc] using hk hn
  change combinatoricsGraphDef_382 γ _ ≤ 0 at h
  simp [map_sum, combinatoricsGraphDef_382, combinatorics_graph_eq_lem_596 hγ] at h
  exact nonpos_of_mul_nonpos_right h (Nat.cast_pos.2 Fintype.card_pos)

omit [MulAction G A] in
private noncomputable def combinatoricsGraphDef_414 (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ)
    (γ : A → ℝ) : AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), polynomial_rings_mem_lem_2 c n - x.1 ∈ IsAbsExistsPred108 B (s : Set G) ∧
    wittSubspaceDef_534 γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [sum_eq_zero_lem_160], Finsupp.sum_zero_index⟩
  add_mem' := by
    classical
    rintro ⟨v, t⟩ ⟨w, u⟩ ⟨s, n, hn, hg⟩ ⟨s', m, hm, hg'⟩
    refine ⟨s ∪ s', n + m, ?_, by rw [combinatorics_graph_eq_lem_342, hg, hg']; rfl⟩
    rw [combinatorics_graph_eq_lem_6112, Prod.fst_add, add_sub_add_comm]
    exact add_mem (combinatorics_graph_eq_zero_lem_442 (Finset.coe_subset.2 Finset.subset_union_left) hn)
      (combinatorics_graph_eq_zero_lem_442 (Finset.coe_subset.2 Finset.subset_union_right) hm)

omit [MulAction G A] in
private theorem combinatorics_graph_mem_lem_254 (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (polynomial_rings_mem_lem_2 c n, wittSubspaceDef_534 γ n) ∈ combinatoricsGraphDef_414 G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem combinatorics_graph_mem_lem_240 (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ combinatoricsGraphDef_414 G c γ :=
  ⟨{g}, 0, by
    simp only [sum_eq_zero_lem_160, zero_sub, neg_sub]
    exact AddSubgroup.subset_closure ⟨g, by simp, b, rfl⟩, Finsupp.sum_zero_index⟩

end Symmetry

theorem combinatorics_graph_le_lem_2796 {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (polynomial_rings_eq_lem_1752 : ∀ n : A →₀ ℕ, polynomial_rings_mem_lem_2 c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, polynomial_rings_mem_lem_2 c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, polynomial_rings_mem_lem_2 c n = -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧
      ∀ (g : G) b, f (g • b) = f b := by
  classical
  have h_step_hyp_26152 : CoreArithmeticTopNs2 (combinatoricsGraphDef_414 G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := @Fintype.ofFinite _ (hG s)
    exact combinatorics_graph_le_lem_2030 hc hγ polynomial_rings_eq_lem_1752 Subgroup.subset_closure (by simpa using hn)
  obtain ⟨F, hF⟩ := h_step_hyp_26152.core_arithmetic_mem_of_prime_lem_6 fun v => by
    obtain ⟨n, rfl⟩ := combinatorics_graph_exists_lem_386 pos neg v
    exact ⟨_, combinatorics_graph_mem_lem_254 c γ n⟩
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => ?_⟩
  · have h := hF _ _ (combinatorics_graph_mem_lem_254 c γ (Finsupp.single a 1))
    rwa [combinatorics_graph_eq_lem_618, combinatorics_graph_eq_lem_3204, one_smul, Nat.cast_one, one_mul, combinatorics_graph_eq_lem_2966 F] at h
  · have h1 := hF _ _ (combinatorics_graph_mem_lem_240 c γ g b)
    have h2 := hF _ _ (combinatorics_graph_mem_lem_240 c γ g⁻¹ (g • b))
    rw [inv_smul_smul] at h2
    rw [map_sub] at h1 h2
    linarith

end PlacedTensorLiouville.CoreArithmeticTopNs
