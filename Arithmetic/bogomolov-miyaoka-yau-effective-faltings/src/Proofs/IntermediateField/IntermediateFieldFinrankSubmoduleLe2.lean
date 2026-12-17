import Proofs.IntermediateField.IntermediateFieldValuationFinrank4

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs1779

open IntermediateField Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem submodule_sum_le_of_nnreal_lem {N : AuxNs345 L t} {ν : aux_sym_3292 L t → V → ℝ≥0} {r s : ℕ} {e : Fin r → V}
    (ha : AuxNs1126 ν (.span Ω (Set.range e))) {g : Fin s → Fin r → Ω} (hg : ∀ i j, g i j ∈ N.1)
    (hgν : ∀ b i, ν b (∑ j, g i j • e j) ≤ 1) :
    ∀ x ∈ Submodule.span L (Set.range g), (∀ j, x j ∈ N.1) ∧ ∀ b, ν b (∑ j, x j • e j) ≤ 1 := by
  have hmem : ∀ x : Fin r → Ω, ∑ j, x j • e j ∈ Submodule.span Ω (Set.range e) := fun x =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨hg i, fun b => hgν b i⟩
  | zero =>
    refine ⟨fun j => N.1.zero_mem, fun b => ?_⟩
    obtain ⟨_, f, -, hon⟩ := ha.1 b
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    rw [hon.aux_eq_zero_lem_15]
    exact zero_le_one
  | add x y _ _ hx hy =>
    refine ⟨fun j => N.1.add_mem (hx.1 j) (hy.1 j), fun b => ?_⟩
    obtain ⟨_, f, hs, hon⟩ := ha.1 b
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    exact (hon.aux_sym_266 (hs ▸ hmem x) (hs ▸ hmem y)).trans (max_le (hx.2 b) (hy.2 b))
  | smul c x _ hx =>
    have halg : algebraMap L Ω c ∈ N.1 := by
      rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω]
      exact N.1.algebraMap_mem _
    refine ⟨fun j => ?_, fun b => ?_⟩
    · rw [Pi.smul_apply, Algebra.smul_def]
      exact N.1.mul_mem halg (hx.1 j)
    · obtain ⟨_, f, hs, hon⟩ := ha.1 b
      have h : ∑ j, (c • x) j • e j = algebraMap L Ω c • ∑ j, x j • e j := by
        simp only [Pi.smul_apply, Algebra.smul_def, mul_smul, Finset.smul_sum]
      rw [h, hon.smul _ (hs ▸ hmem x)]
      by_cases hc : c = 0
      · simp [hc]
      · rw [b.2.1 c hc, one_mul]
        exact hx.2 b

theorem finrank_submodule_le_of_nnreal_lem_2 (h_step_51424 : valuationNnrealDef_6) (hC : AuxNs2638) (hS : submoduleNnrealDef_10) (hB : linIndepNnrealDef)
    (hb : AuxNs311 L t) (hM : GaloisFinrankAlgHomStruct L t) (N : AuxNs345 L t) (ν : aux_sym_3292 L t → V → ℝ≥0) :
    ∀ (r : ℕ) (e : Fin r → V), LinearIndependent Ω e → aux_sym_309 N ν e →
      AuxNs1126 ν (.span Ω (Set.range e)) → (∀ b j, ν b (e j) ≤ 1) →
      ∀ U : Submodule L (Fin r → Ω), FiniteDimensional L U →
        (∀ x ∈ U, (∀ j, x j ∈ N.1) ∧ ∀ b, ν b (∑ j, x j • e j) ≤ 1) →
        (finrank L U : ℝ) ≤ r + finrank L⟮t⟯ N.1 * aux_sym_2348 ν (.span Ω (Set.range e)) := by
  intro r
  induction r with
  | zero =>
    intro e he hr ha h1 U hU hx
    have h_step_23455 : finrank L U = 0 := Module.finrank_zero_of_subsingleton
    have aux_sym_6589 : ∀ b : aux_sym_3292 L t, aux_sym_10069 Ω (ν b) e = 1 := fun b => by simp [aux_sym_10069]
    have h_step_13811 : aux_sym_2348 ν (Submodule.span Ω (Set.range e)) = 0 := by
      rw [(hB L Ω t hb V V V ν 0 e ha he).2.1]
      have hz : (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_sym_10069 Ω (ν b) e)) = 0 := funext fun b => by
        rw [aux_sym_6589 b, aux_sym_1385]
        rfl
      rw [hz]
      exact hM.fld_1035.aux_sym_256
    rw [h_step_23455, h_step_13811]
    simp
  | succ n ih =>
    intro e he hr ha h1 U hU hx
    obtain ⟨D, hD0, h_step_19628, h_step_14446⟩ := aux_lem_29431 h_step_51424 hC hS hB hb hM N ν e he hr ha h1
    obtain ⟨h_step_30410, -⟩ := hM.aux_sym_7738 N
    have := h_step_30410
    have := hC.fld_1753 L N.1 D
    let φ : U →ₗ[L] Ω := (LinearMap.proj (R := L) (φ := fun _ : Fin (n + 1) => Ω) (Fin.last n)).comp
      U.subtype
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    let ι : N.1 →ₗ[L] Ω :=
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrange : LinearMap.range φ ≤ (aux_sym_2217 L D).map ι := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨hN, hν⟩ := hx u.1 u.2
      refine ⟨⟨u.1 (Fin.last n), hN _⟩, h_step_14446 _ ⟨fun i => u.1 i.castSucc, fun b => ?_⟩, rfl⟩
      have h := hν b
      rw [Fin.sum_univ_castSucc] at h
      exact h
    have hr1 : finrank L (LinearMap.range φ) ≤ finrank L (aux_sym_2217 L D) :=
      (Submodule.finrank_mono hrange).trans (Submodule.finrank_map_le _ _)
    have hdim : (finrank L (aux_sym_2217 L D) : ℝ) ≤ D.aux_sym_377 + 1 := by exact_mod_cast hC.fld_1456 L N.1 D hD0
    let τ : LinearMap.ker φ →ₗ[L] (Fin n → Ω) :=
      (LinearMap.pi fun i : Fin n =>
        LinearMap.proj (R := L) (φ := fun _ : Fin (n + 1) => Ω) i.castSucc).comp
        (U.subtype.comp (LinearMap.ker φ).subtype)
    have hlast : ∀ k : LinearMap.ker φ, k.1.1 (Fin.last n) = 0 := fun k => LinearMap.mem_ker.mp k.2
    have hτ : Function.Injective τ := by
      intro k k' h
      apply Subtype.ext
      apply Subtype.ext
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [hlast k, hlast k']
      · exact congrFun h i
    have aux_sym_5181 : finrank L (LinearMap.ker φ) = finrank L (LinearMap.range τ) :=
      (LinearMap.finrank_range_of_inj hτ).symm
    have hle : Submodule.span Ω (Set.range fun i : Fin n => e i.castSucc) ≤
        Submodule.span Ω (Set.range e) :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
    have h_step_38333 := ih (fun i => e i.castSucc) (he.comp Fin.castSucc (Fin.castSucc_injective n))
      (of_nnreal_lem_65 hr) (hS L Ω t hb V V V ν _ _ ha hle) (fun b j => h1 b _) (LinearMap.range τ)
      inferInstance (by
        rintro _ ⟨k, rfl⟩
        obtain ⟨hN, hν⟩ := hx k.1.1 k.1.2
        refine ⟨fun j => hN _, fun b => ?_⟩
        have h := hν b
        rw [Fin.sum_univ_castSucc, hlast k, zero_smul, add_zero] at h
        exact h)
    rw [← hrk, aux_sym_5181]
    push_cast
    have h_step_39528 : (finrank L (LinearMap.range φ) : ℝ) ≤ finrank L (aux_sym_2217 L D) := by exact_mod_cast hr1
    linarith

end aux_sym_5167.AuxNs6291.AuxNs1779

namespace aux_sym_5167.AuxNs6291

open Module

theorem aux_lem_21541 : auxDef_9122 := by
  intro h_step_51424 h_step_5088 hC hS hB _ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ N ν r s e g he hr ha hg hgi hgν h1
  have h := AuxNs1779.finrank_submodule_le_of_nnreal_lem_2 h_step_51424 hC hS hB hb (h_step_5088 L Ω t hb) N ν r e he hr ha h1
    (Submodule.span L (Set.range g)) (FiniteDimensional.span_of_finite L (Set.finite_range g))
    (AuxNs1779.submodule_sum_le_of_nnreal_lem ha hg hgν)
  rwa [finrank_span_eq_card hgi, Fintype.card_fin] at h

end aux_sym_5167.AuxNs6291
