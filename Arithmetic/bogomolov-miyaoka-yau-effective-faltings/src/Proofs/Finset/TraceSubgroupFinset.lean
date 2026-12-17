module

public import Mathlib
import Proofs.General.AuxLemmas655

@[expose] public section

namespace aux_sym_4249.AuxNs4964

variable {A B : Type*}

noncomputable def aux_sym_113 (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def aux_sym_5421 (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem aux_sym_10549 (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) : aux_sym_113 c (n + n') = aux_sym_113 c n + aux_sym_113 c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem aux_lem_3686 (c : A → B →₀ ℤ) (a : A) (k : ℕ) : aux_sym_113 c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem aux_eq_lem_1183 (γ : A → ℝ) (n n' : A →₀ ℕ) : aux_sym_5421 γ (n + n') = aux_sym_5421 γ n + aux_sym_5421 γ n' :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

private theorem finsupp_eq_lem_89 (γ : A → ℝ) (a : A) (k : ℕ) : aux_sym_5421 γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def auxDef_9869 (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) where
  toFun := aux_sym_113 c
  map_zero' := Finsupp.sum_zero_index
  map_add' := aux_sym_10549 c

private noncomputable def auxDef_7370 (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ where
  toFun := aux_sym_5421 γ
  map_zero' := Finsupp.sum_zero_index
  map_add' := aux_eq_lem_1183 γ

private theorem eq_of_finsupp_lem_10 {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, aux_sym_113 c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, aux_sym_113 c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, aux_sym_113 c n = v := by
  change v ∈ AddMonoidHom.mrange (auxDef_9869 c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w aux_sym_6589 hw => exact add_mem aux_sym_6589 hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (auxDef_9869 c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (auxDef_9869 c) from neg b) m

private theorem finsupp_sum_eq_lem_21 (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  conv_lhs => rw [← v.sum_single, map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) : (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem finsupp_eq_lem_169 {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X) (r : R) :
    move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

private noncomputable def trace {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H] :
    (X →₀ R) →+ (X →₀ R) :=
  ∑ h : H, move (h : G)

private theorem trace_sum_eq_of_subgroup_lem {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H]
    (v : X →₀ R) : trace H v = ∑ h : H, move (h : G) v :=
  AddMonoidHom.finsetSum_apply _ _ _

variable [MulAction G B]

private noncomputable def aux_sym_3333 (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem aux_le_lem_7612 {s t : Set G} (hst : s ⊆ t) : aux_sym_3333 B s ≤ aux_sym_3333 B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, h⟩ => ⟨g, hst hg, h⟩

private theorem trace_eq_zero_of_subgroup_lem {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {v : B →₀ ℤ}
    (aux_sym_6589 : v ∈ aux_sym_3333 B s) : trace H v = 0 := by
  refine (AddSubgroup.closure_le (trace H).ker).2 ?_ aux_sym_6589
  rintro _ ⟨g, hg, b, rfl⟩
  have hshift : trace H (Finsupp.single (g • b) (1 : ℤ)) = trace H (Finsupp.single b 1) := by
    simp only [trace_sum_eq_of_subgroup_lem, finsupp_eq_lem_169]
    exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hs hg⟩ : H)) _ _ fun h => by simp [mul_smul]
  simp [map_sub, hshift]

variable [MulAction G A]

private theorem aux_eq_lem_4913 {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G) (a : A) :
    move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem aux_eq_lem_14308 {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G)
    (n : A →₀ ℕ) : aux_sym_113 c (move g n) = move g (aux_sym_113 c n) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [aux_sym_113]
  | add n n' hn hn' => simp only [map_add, aux_sym_10549, hn, hn']
  | single a k => rw [finsupp_eq_lem_169, aux_lem_3686, aux_lem_3686, map_nsmul, aux_eq_lem_4913 hc]

omit [MulAction G B] in
private theorem aux_eq_lem_1865 {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G) (n : A →₀ ℕ) :
    aux_sym_5421 γ (move g n) = aux_sym_5421 γ n := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add n n' hn hn' => simp only [map_add, aux_eq_lem_1183, hn, hn']
  | single a k => rw [finsupp_eq_lem_169, finsupp_eq_lem_89, finsupp_eq_lem_89, hγ]

private theorem le_of_subgroup_lem_6 {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (aux_sym_2872 : ∀ n : A →₀ ℕ, aux_sym_113 c n = 0 → aux_sym_5421 γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ} (hn : aux_sym_113 c n ∈ aux_sym_3333 B s) :
    aux_sym_5421 γ n ≤ 0 := by
  have h_step_50466 : aux_sym_113 c (trace H n) = 0 := by
    rw [← trace_eq_zero_of_subgroup_lem hs hn, trace_sum_eq_of_subgroup_lem, trace_sum_eq_of_subgroup_lem]
    exact (map_sum (auxDef_9869 c) _ _).trans (Finset.sum_congr rfl fun h _ => aux_eq_lem_14308 hc h n)
  have h_step_9445 : aux_sym_5421 γ (trace H n) = Fintype.card H * aux_sym_5421 γ n := by
    rw [trace_sum_eq_of_subgroup_lem, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (map_sum (auxDef_7370 γ) _ _).trans (Finset.sum_congr rfl fun h _ => aux_eq_lem_1865 hγ h n)
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  exact nonpos_of_mul_nonpos_right (h_step_9445 ▸ aux_sym_2872 _ h_step_50466) hcard

omit [MulAction G A] in
private noncomputable def aux_decl_766 (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ) (γ : A → ℝ) :
    AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), aux_sym_113 c n - x.1 ∈ aux_sym_3333 B (s : Set G) ∧ aux_sym_5421 γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [aux_sym_113], by simp [aux_sym_5421]⟩
  add_mem' := by
    classical
    rintro x y ⟨s, n, hn, hn'⟩ ⟨t, m, hm, hm'⟩
    refine ⟨s ∪ t, n + m, ?_, by rw [aux_eq_lem_1183, hn', hm', Prod.snd_add]⟩
    rw [aux_sym_10549, Prod.fst_add, add_sub_add_comm, Finset.coe_union]
    exact add_mem (aux_le_lem_7612 Set.subset_union_left hn) (aux_le_lem_7612 Set.subset_union_right hm)

omit [MulAction G A] in
private theorem aux_mem_lem_1674 (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (aux_sym_113 c n, aux_sym_5421 γ n) ∈ aux_decl_766 G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem finsupp_mem_lem_6 (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ aux_decl_766 G c γ :=
  ⟨{g}, 0, AddSubgroup.subset_closure ⟨g, by simp, b, by simp [aux_sym_113]⟩, by simp [aux_sym_5421]⟩

end Symmetry

theorem sum_le_of_subgroup_finset_lem {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (aux_sym_2872 : ∀ n : A →₀ ℕ, aux_sym_113 c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, aux_sym_113 c n = Finsupp.single b 1) (neg : ∀ b, ∃ n, aux_sym_113 c n = -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧ ∀ (g : G) b, f (g • b) = f b := by
  have h_step_9445 : AuxNs5116 (aux_decl_766 G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := hG s
    have := Fintype.ofFinite (Subgroup.closure (s : Set G))
    exact le_of_subgroup_lem_6 hc hγ aux_sym_2872 Subgroup.subset_closure (by simpa using hn)
  have aux_sym_3246 : ∀ v, ∃ t, (v, t) ∈ aux_decl_766 G c γ := fun v => by
    obtain ⟨n, rfl⟩ := eq_of_finsupp_lem_10 pos neg v
    exact ⟨_, aux_mem_lem_1674 c γ n⟩
  obtain ⟨F, hF⟩ := h_step_9445.aux_lem_29288 aux_sym_3246
  have h_step_31071 : ∀ (g : G) b, F (Finsupp.single (g • b) 1) ≤ F (Finsupp.single b 1) := fun g b => by
    simpa using hF _ _ (finsupp_mem_lem_6 c γ g b)
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => le_antisymm (h_step_31071 g b) ?_⟩
  · rw [← finsupp_sum_eq_lem_21]
    simpa [aux_lem_3686, finsupp_eq_lem_89] using hF _ _ (aux_mem_lem_1674 c γ (Finsupp.single a 1))
  · simpa using h_step_31071 g⁻¹ (g • b)

end aux_sym_4249.AuxNs4964
