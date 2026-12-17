import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem aux_iff_lem_1510 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (E : AuxNs84 k F)
    (α : aux_sym_9762 k F → F) : α ∈ submoduleDef_21 E ↔ ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-(E P)) (α P) := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun P => P.aux_sym_10205 _
  | add x y _ _ hx hy => exact fun P => hA k F P _ _ _ (hx P) (hy P)
  | smul c x _ hx =>
    intro P
    have h := P.aux_sym_1014 hM (P.aux_sym_1816 hC c) (hx P)
    rw [zero_add] at h
    simpa [Algebra.smul_def] using h

private theorem aux_le_lem_257 {E E' : AuxNs84 k F} (h : E ≤ E') : submoduleDef_21 E ≤ submoduleDef_21 E' :=
  Submodule.span_mono fun _ hα P => P.aux_lem_27824 (by have := h P; omega) (hα P)

omit [AuxNs699 k F] in
private theorem aux_le_lem_931 {D : AuxNs84 k F} (h : 0 ≤ D) : 0 ≤ D.aux_sym_377 := by
  unfold AuxNs84.aux_sym_377 Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using h P

omit [AuxNs699 k F] in
private theorem finsupp_eq_lem_38 (P : aux_sym_9762 k F) : AuxNs84.aux_sym_377 (Finsupp.single P 1 : AuxNs84 k F) = 1 := by
  unfold AuxNs84.aux_sym_377
  exact Finsupp.sum_single_index rfl

private theorem submodule_finsupp_le_lem (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (hV : algHomDef_121)
    (hP : auxDef_7035) (E : AuxNs84 k F) (P : aux_sym_9762 k F) :
    ∃ e : aux_sym_9762 k F → F,
      submoduleDef_21 (E + Finsupp.single P 1) ≤ submoduleDef_21 E ⊔ Submodule.span k {e} := by
  have hz : P.aux_sym_61 P.aux_sym_350 = 1 := P.aux_eq_lem_12895 hP
  have h_step_18726 : P.aux_sym_350 ≠ 0 := P.aux_ne_zero_lem_266 hP
  set e : aux_sym_9762 k F → F := Pi.single P (P.aux_sym_350 ^ (-(E P + 1))) with he
  refine ⟨e, ?_⟩
  rw [submoduleDef_21, Submodule.span_le]
  intro α hα
  have h_step_38816 : P.aux_decl_218 (-(E P + 1)) (α P) := by simpa using hα P
  have h_step_9658 : P.aux_decl_218 (E P + 1) (P.aux_sym_350 ^ (E P + 1)) :=
    Or.inr (by rw [P.aux_eq_lem_11419 hM h_step_18726, hz, mul_one])
  have h_step_45960 : P.aux_decl_218 (-(E P + 1)) (P.aux_sym_350 ^ (-(E P + 1))) :=
    Or.inr (by rw [P.aux_eq_lem_11419 hM h_step_18726, hz, mul_one])
  have h0 : P.aux_decl_218 0 (α P * P.aux_sym_350 ^ (E P + 1)) := by simpa using P.aux_sym_1014 hM h_step_38816 h_step_9658
  have h1 := P.aux_sym_1310 hV h0
  set c := P.val (α P * P.aux_sym_350 ^ (E P + 1))
  have hmem : α - c • e ∈ submoduleDef_21 E := by
    rw [aux_iff_lem_1510 hM hA hC]
    intro Q
    by_cases hQ : Q = P
    · rw [hQ]
      have heq : (α - c • e) P =
          (α P * P.aux_sym_350 ^ (E P + 1) - algebraMap k F c) * P.aux_sym_350 ^ (-(E P + 1)) := by
        rw [Pi.sub_apply, Pi.smul_apply, he, Pi.single_eq_same, Algebra.smul_def, sub_mul, mul_assoc,
          ← zpow_add₀ h_step_18726, add_neg_cancel, zpow_zero, mul_one]
      rw [heq]
      have h2 := P.aux_sym_1014 hM h1 h_step_45960
      rwa [show (1 : ℤ) + -(E P + 1) = -(E P) by ring] at h2
    · have h_step_23695 : Q.aux_decl_218 (-((E + Finsupp.single P 1 : AuxNs84 k F) Q)) (α Q) := hα Q
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hQ, add_zero] at h_step_23695
      simpa [he, Pi.single_eq_of_ne hQ] using h_step_23695
  have hsplit : α = (α - c • e) +
      c • e := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hmem
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

private theorem submodule_finset_le_lem (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (hV : algHomDef_121)
    (hP : auxDef_7035) (n : ℕ) : ∀ E B : AuxNs84 k F, E ≤ B → (B - E).aux_sym_377 = n →
      ∃ s : Finset (aux_sym_9762 k F → F), (s.card : ℤ) ≤ (B - E).aux_sym_377 ∧
        submoduleDef_21 B ≤ submoduleDef_21 E ⊔ Submodule.span k (s : Set (aux_sym_9762 k F → F)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E B h_step_21099 aux_sym_8921
  by_cases h_step_31046 : B = E
  · subst h_step_31046
    exact ⟨∅, by simp [AuxNs84.aux_sym_377], le_sup_left⟩
  obtain ⟨P, hP'⟩ : ∃ P, E P < B P := by
    by_contra hno
    push Not at hno
    exact h_step_31046 (Finsupp.ext fun Q => le_antisymm (hno Q) (h_step_21099 Q))
  have h_step_25999 : E + Finsupp.single P 1 ≤ B := by
    intro Q
    rw [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · simpa using h_step_21099 Q
  have h_step_13311 : (B - (E + Finsupp.single P 1)).aux_sym_377 = (B - E).aux_sym_377 - 1 := by
    rw [AuxNs84.aux_lem_22815, AuxNs84.aux_lem_25787, finsupp_eq_lem_38, AuxNs84.aux_lem_22815]; ring
  have hnn := aux_le_lem_931 (sub_nonneg.mpr h_step_25999)
  obtain ⟨s, hs, hle⟩ := ih (B - (E + Finsupp.single P 1)).aux_sym_377.toNat (by omega) _ B h_step_25999
    (by omega)
  obtain ⟨e, he⟩ := submodule_finsupp_le_lem hM hA hC hV hP E P
  refine ⟨insert e s, ?_, ?_⟩
  · have := Finset.card_insert_le e s
    have : ((insert e s).card : ℤ) ≤ s.card + 1 := by exact_mod_cast this
    omega
  · calc submoduleDef_21 B ≤ submoduleDef_21 (E + Finsupp.single P 1) ⊔ Submodule.span k (s : Set _) := hle
      _ ≤ (submoduleDef_21 E ⊔ Submodule.span k {e}) ⊔ Submodule.span k (s : Set _) := sup_le_sup_right he _
      _ = submoduleDef_21 E ⊔ Submodule.span k ((insert e s : Finset _) : Set (aux_sym_9762 k F → F)) := by
        rw [Finset.coe_insert, Submodule.span_insert, sup_assoc]

private theorem aux_le_lem_2366 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    {α : aux_sym_9762 k F → F} (hα : α ∈ submoduleDef_28 k F) (B : AuxNs84 k F) :
    ∃ B₁ : AuxNs84 k F, B ≤ B₁ ∧ α ∈ submoduleDef_21 B₁ := by
  induction hα using Submodule.span_induction with
  | mem x hx =>
    have hfin : (Function.support fun P : aux_sym_9762 k F => max 0 (-(P.aux_sym_61 (x P)))).Finite := by
      refine Set.Finite.subset hx fun P hP => ?_
      simp only [Function.mem_support] at hP
      show ¬ P.aux_decl_218 0 (x P)
      rintro (h | h)
      · rw [h, P.aux_sym_210] at hP
        simp at hP
      · exact hP (max_eq_left (by omega))
    refine ⟨B ⊔ AuxNs84.auxDef_165 fun P : aux_sym_9762 k F => max 0 (-(P.aux_sym_61 (x P))), le_sup_left, ?_⟩
    rw [aux_iff_lem_1510 hM hA hC]
    intro P
    have hB : max 0 (-(P.aux_sym_61 (x P))) ≤ (B ⊔ AuxNs84.auxDef_165 fun P : aux_sym_9762 k F =>
        max 0 (-(P.aux_sym_61 (x P)))) P := by
      rw [Finsupp.sup_apply, AuxNs84.aux_eq_lem_7444 _ hfin]
      exact le_sup_right
    have := le_max_right 0 (-(P.aux_sym_61 (x P)))
    exact Or.inr (by omega)
  | zero => exact ⟨B, le_rfl, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨B₁, h₁, hx⟩ := hx
    obtain ⟨B₂, -, hy⟩ := hy
    exact ⟨B₁ ⊔ B₂, le_sup_of_le_left h₁,
      Submodule.add_mem _ (aux_le_lem_257 le_sup_left hx) (aux_le_lem_257 le_sup_right hy)⟩
  | smul c x _ hx =>
    obtain ⟨B₁, h₁, hx⟩ := hx
    exact ⟨B₁, h₁, Submodule.smul_mem _ c hx⟩

private theorem submodule_comap_lem {V : Type} [AddCommGroup V] [Module k V]
    {M N W : Submodule k V} [FiniteDimensional k W] (h : M ≤ N ⊔ W) :
    FiniteDimensional k (M ⧸ Submodule.comap M.subtype N) := by
  let f : M →ₗ[k] V ⧸ N := N.mkQ ∘ₗ M.subtype
  have aux_sym_5181 : LinearMap.ker f = Submodule.comap M.subtype N := by
    ext x
    simp [f, Submodule.Quotient.mk_eq_zero]
  have hr : LinearMap.range f ≤ W.map N.mkQ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h x.2)
    refine ⟨b, hb, ?_⟩
    have ha0 : N.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply, ← hab,
      map_add, ha0, zero_add]
  have : FiniteDimensional k (LinearMap.range f) := Submodule.finiteDimensional_of_le hr
  exact LinearEquiv.finiteDimensional
    ((Submodule.quotEquivOfEq _ _ aux_sym_5181.symm).trans f.quotKerEquivRange).symm

private theorem mem_of_finrank_lem (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (hV : algHomDef_121)
    (hP : auxDef_7035) (hI : auxDef_4706) (hL : auxDef_3804) {B B₁ : AuxNs84 k F} (h_step_45557 : B ≤ B₁)
    (aux_sym_8921 : (B₁ - B).aux_sym_377 ≤ (Module.finrank k (aux_sym_2217 k B₁) : ℤ) - Module.finrank k (aux_sym_2217 k B))
    {α : aux_sym_9762 k F → F} (hα : α ∈ submoduleDef_21 B₁) : α ∈ submoduleDef_21 B ⊔ aux_decl_431 k F := by
  obtain ⟨s, hs, hle⟩ := submodule_finset_le_lem hM hA hC hV hP _ B B₁ h_step_45557
    (Int.toNat_of_nonneg (aux_le_lem_931 (sub_nonneg.mpr h_step_45557))).symm
  let c : F →ₗ[k] (aux_sym_9762 k F → F) := LinearMap.pi fun _ => LinearMap.id
  let T := (Submodule.span k (s : Set (aux_sym_9762 k F → F))).map (submoduleDef_21 B).mkQ
  have hT : ∀ x ∈ submoduleDef_21 B₁, (submoduleDef_21 B).mkQ x ∈ T := by
    intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hle hx)
    refine ⟨b, hb, ?_⟩
    have ha0 : (submoduleDef_21 B).mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    rw [← hab, map_add, ha0, zero_add]
  have h_step_30259 : ∀ (D : AuxNs84 k F) (f : F), c f ∈ submoduleDef_21 D ↔ f ∈ aux_sym_2217 k D := by
    intro D f
    rw [aux_iff_lem_1510 hM hA hC, hI k F]
    rfl
  let ψ : aux_sym_2217 k B₁ →ₗ[k] (aux_sym_9762 k F → F) ⧸ submoduleDef_21 B := (submoduleDef_21 B).mkQ ∘ₗ c ∘ₗ (aux_sym_2217 k B₁).subtype
  have hrange : LinearMap.range ψ ≤ T := by
    rintro _ ⟨f, rfl⟩
    exact hT _ ((h_step_30259 B₁ f).mpr f.2)
  have := hL k F B₁
  have := hL k F B
  have aux_sym_5181 : (LinearMap.ker ψ).map (aux_sym_2217 k B₁).subtype ≤ aux_sym_2217 k B := by
    rintro _ ⟨f, hf, rfl⟩
    have hf' : (submoduleDef_21 B).mkQ (c f) = 0 := hf
    exact (h_step_30259 B f).mp ((Submodule.Quotient.mk_eq_zero _).mp hf')
  have h_step_21081 := Submodule.finrank_mono aux_sym_5181
  rw [Submodule.finrank_map_subtype_eq] at h_step_21081
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  have h_step_24761 : Module.finrank k T ≤ s.card :=
    (Submodule.finrank_map_le _ _).trans (finrank_span_finset_le_card s)
  have heq : LinearMap.range ψ = T := Submodule.eq_of_le_of_finrank_le hrange (by omega)
  obtain ⟨f, hf⟩ : (submoduleDef_21 B).mkQ α ∈ LinearMap.range ψ := heq ▸ hT α hα
  have hdiff : α - c f ∈ submoduleDef_21 B := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have : (submoduleDef_21 B).mkQ (c f) = (submoduleDef_21 B).mkQ α := hf
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at this
    rw [this, sub_self]
  have hsplit : α = (α - c f) + c f := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hdiff (LinearMap.mem_range_self c f)

theorem aux_lem_22370 : auxDef_11871 := by
  intro hAI h_step_50127 hL h_step_49494 _ hI _ hM hA hC _ hV hP k F _ _ _ _
  obtain ⟨γ, hγ⟩ := h_step_50127 k F
  obtain ⟨g, ⟨B₀, hB₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ E : AuxNs84 k F, z = E.aux_sym_377 + 1 - Module.finrank k (aux_sym_2217 k E))
    ⟨γ, by rintro _ ⟨E, rfl⟩; have := hγ E; omega⟩ ⟨_, 0, rfl⟩
  have h_step_19212 : ∀ B, B₀ ≤ B → (Module.finrank k (aux_sym_2217 k B) : ℤ) = B.aux_sym_377 + 1 - g := by
    intro B hB
    have h1 := h_step_49494 k F B₀ B hB
    have h2 := hmax _ ⟨B, rfl⟩
    rw [AuxNs84.aux_lem_22815] at h1
    omega
  have h_step_17180 : ∀ B, B₀ ≤ B → submoduleDef_28 k F ≤ submoduleDef_21 B ⊔ aux_decl_431 k F := by
    intro B hB α hα
    obtain ⟨B₁, h_step_32479, hα₁⟩ := aux_le_lem_2366 hM hA hC hα B
    refine mem_of_finrank_lem hM hA hC hV hP hI hL h_step_32479 ?_ hα₁
    have := h_step_19212 B hB
    have := h_step_19212 B₁ (hB.trans h_step_32479)
    rw [AuxNs84.aux_lem_22815]
    omega
  refine ⟨g, fun E => ?_⟩
  obtain ⟨s, -, hle⟩ := submodule_finset_le_lem hM hA hC hV hP _ E (E ⊔ B₀) le_sup_left
    (Int.toNat_of_nonneg (aux_le_lem_931 (sub_nonneg.mpr le_sup_left))).symm
  have hfd : FiniteDimensional k (aux_sym_4464 k E) := by
    have h : submoduleDef_28 k F ≤ (submoduleDef_21 E ⊔ aux_decl_431 k F) ⊔ Submodule.span k (s : Set (aux_sym_9762 k F → F)) :=
      (h_step_17180 _ le_sup_right).trans (sup_le (hle.trans (sup_le_sup_right le_sup_left _))
        (le_sup_right.trans le_sup_left))
    exact submodule_comap_lem h
  refine ⟨hfd, ?_⟩
  obtain ⟨-, hidx⟩ := hAI k F E (E ⊔ B₀) le_sup_left hfd
  have aux_sym_6647 : finrankDef_20 k (E ⊔ B₀) = 0 := by
    unfold finrankDef_20
    have htop := Submodule.comap_subtype_eq_top.mpr (h_step_17180 (E ⊔ B₀) le_sup_right)
    have : Subsingleton (aux_sym_4464 k (E ⊔ B₀)) := ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with | _ a =>
      induction b using Submodule.Quotient.induction_on with | _ b =>
      rw [Submodule.Quotient.eq, htop]
      exact Submodule.mem_top⟩
    exact Module.finrank_zero_of_subsingleton
  have := h_step_19212 (E ⊔ B₀) le_sup_right
  rw [AuxNs84.aux_lem_22815, aux_sym_6647] at hidx
  push_cast at hidx
  omega

end aux_sym_5167.AuxNs6291
