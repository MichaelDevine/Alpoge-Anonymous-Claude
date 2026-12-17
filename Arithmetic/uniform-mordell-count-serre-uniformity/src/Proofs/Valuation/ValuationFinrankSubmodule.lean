import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs5289

open IsLocalRing Module

variable (M : AuxNs400) (Γ : aux_sym_2892 M)

def aux_decl_422 (E : Submodule M.F M.K) : Submodule M.O M.K where
  carrier := {f | f ∈ E ∧ f ∈ Γ.V}
  add_mem' := fun ha hb => ⟨E.add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  zero_mem' := ⟨E.zero_mem, Γ.V.zero_mem⟩
  smul_mem' := fun a f hf => by
    refine ⟨?_, ?_⟩
    · rw [← algebraMap_smul M.F a f]; exact E.smul_mem _ hf.1
    · rw [Algebra.smul_def]; exact mul_mem (Γ.base a) hf.2

theorem inj : Function.Injective (algebraMap M.O M.K) := by
  rw [IsScalarTower.algebraMap_eq M.O M.F M.K]
  exact (algebraMap M.F M.K).injective.comp (IsFractionRing.injective M.O M.F)

theorem clear (hG : AuxNs4317) (x : M.K) :
    ∃ c : M.O, c ≠ 0 ∧ algebraMap M.O M.K c * x ∈ Γ.V := by
  obtain ⟨-, -, aux_sym_1515, -, -⟩ := hG M Γ
  obtain ⟨a, ha⟩ := aux_sym_1515 x
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := M.O) a
  have aux_sym_2439 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have h_step_26473 : algebraMap M.O M.K q ≠ 0 := fun h => aux_sym_2439 (inj M (by rw [h, map_zero]))
  refine ⟨q, aux_sym_2439, ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, ha, map_div₀,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← map_mul,
    mul_div_cancel₀ _ h_step_26473, ValuationSubring.valuation_le_one_iff]
  exact Γ.base p

theorem aux_sym_3186 (hG : AuxNs4317) (hC : ringHomDef_60) (E : Submodule M.F M.K) (ϖ : M.O)
    (hϖ : Irreducible ϖ) (f : Γ.V) (hfE : f.1 ∈ E) (h0 : Γ.ρ f = 0) :
    ∃ g ∈ aux_decl_422 M Γ E, f.1 = algebraMap M.O M.K ϖ * g := by
  obtain ⟨-, -, aux_sym_1515, hrange, -⟩ := hG M Γ
  have aux_sym_5181 := (hC M.K Γ.L Γ.V Γ.ρ ⊤ Γ.aux_sym_1139).1
  have h_step_48396 : algebraMap M.O M.K ϖ ≠ 0 :=
    fun h => hϖ.ne_zero (inj M (by rw [h, map_zero]))
  have hlt : Γ.V.valuation f.1 < 1 := (aux_sym_5181 f).1 h0
  obtain ⟨a, ha⟩ := aux_sym_1515 f.1
  have hmem : algebraMap M.F M.K a ∈ Γ.V := by
    rw [← ValuationSubring.valuation_le_one_iff, ← ha]; exact hlt.le
  obtain ⟨x, rfl⟩ := (hrange a).1 hmem
  rw [← IsScalarTower.algebraMap_apply] at ha
  have hx : x ∈ maximalIdeal M.O := by
    have h1 := (aux_sym_5181 ⟨_, Γ.base x⟩).2 (by rw [← ha]; exact hlt)
    rw [Γ.const, map_eq_zero_iff _ (algebraMap M.auxDef_206 Γ.L).injective, residue_eq_zero_iff] at h1
    exact h1
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
    Ideal.mem_span_singleton'] at hx
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(algebraMap M.O M.K ϖ)⁻¹ * f.1, ⟨?_, ?_⟩, (mul_inv_cancel_left₀ h_step_48396 _).symm⟩
  · have : (algebraMap M.O M.K ϖ)⁻¹ = algebraMap M.F M.K (algebraMap M.O M.F ϖ)⁻¹ := by
      rw [map_inv₀, ← IsScalarTower.algebraMap_apply]
    rw [this, ← Algebra.smul_def]
    exact E.smul_mem _ hfE
  · rw [← ValuationSubring.valuation_le_one_iff, map_mul, ha, map_mul, map_mul, map_inv₀,
      mul_comm, mul_assoc, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 h_step_48396), mul_one,
      ValuationSubring.valuation_le_one_iff]
    exact Γ.base y

end AuxNs5289

theorem AuxNs5289 : auxDef_10839 := by
  intro hG hC hL M Γ E hE
  classical
  set N := AuxNs5289.aux_decl_422 M Γ E with h_step_50861
  have hfg := hL M Γ E N hE (fun f hf => hf)
  have : Module.Finite M.O N := Module.Finite.iff_fg.2 hfg
  have : Module.IsTorsionFree M.O M.K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (AuxNs5289.inj M)
  have : Module.Free M.O N := Module.free_of_finite_type_torsion_free'
  set b := Module.Free.chooseBasis M.O N
  let e : Module.Free.ChooseBasisIndex M.O N → M.K := fun i => (b i : M.K)
  have he : ∀ i, e i ∈ Γ.V := fun i => (b i).2.2
  have heE : ∀ i, e i ∈ E := fun i => (b i).2.1
  let u : Module.Free.ChooseBasisIndex M.O N → Γ.V := fun i => ⟨e i, he i⟩
  have hsum : ∀ (c : Module.Free.ChooseBasisIndex M.O N → M.O) (f : Γ.V),
      f.1 = ∑ i, c i • e i → Γ.ρ f = ∑ i, IsLocalRing.residue M.O (c i) • Γ.ρ (u i) := by
    intro c f hf
    have hf' : f = ∑ i, (⟨_, Γ.base (c i)⟩ : Γ.V) * u i := by
      apply Subtype.ext
      rw [hf]
      push_cast
      simp only [Algebra.smul_def, u]
    rw [hf', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Γ.const, Algebra.smul_def]
  have h_step_24246 : ∀ (x : M.K) (hx : x ∈ N), x = ∑ i, (b.repr ⟨x, hx⟩ i) • e i := by
    intro x hx
    have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    push_cast at this
    exact this.symm
  have h_step_28940 : LinearIndependent M.O e := b.linearIndependent.map' N.subtype N.ker_subtype
  have h_step_29903 : LinearIndependent M.F e := (LinearIndependent.iff_fractionRing M.O M.F).1 h_step_28940
  have h_step_26873 : Submodule.span M.F (Set.range e) = E := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact heE i
    · intro x hx
      obtain ⟨c, hc0, hcx⟩ := AuxNs5289.clear M Γ hG x
      have h_step_7475 : algebraMap M.O M.K c * x ∈ N := by
        refine ⟨?_, hcx⟩
        rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← Algebra.smul_def]
        exact E.smul_mem _ hx
      have aux_sym_7472 : algebraMap M.O M.K c * x ∈ Submodule.span M.F (Set.range e) := by
        rw [h_step_24246 _ h_step_7475]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [← algebraMap_smul M.F]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hcF : algebraMap M.O M.F c ≠ 0 :=
        fun h => hc0 (IsFractionRing.injective M.O M.F (by rw [h, map_zero]))
      have hx' : x = (algebraMap M.O M.F c)⁻¹ • (algebraMap M.O M.K c * x) := by
        rw [Algebra.smul_def, map_inv₀, ← IsScalarTower.algebraMap_apply,
          inv_mul_cancel_left₀]
        rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
        exact (map_ne_zero _).2 hcF
      rw [hx']
      exact Submodule.smul_mem _ _ aux_sym_7472
  have h_step_7546 : Module.finrank M.F E = Fintype.card (Module.Free.ChooseBasisIndex M.O N) := by
    rw [← h_step_26873]; exact finrank_span_eq_card h_step_29903
  have h_step_1555 : LinearIndependent M.auxDef_206 fun i => Γ.ρ (u i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose c hc using fun i => IsLocalRing.residue_surjective (g i)
    have h_step_6581 : ∑ i, c i • e i ∈ Γ.V :=
      sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (Γ.base _) (he i)
    have hfE : ∑ i, c i • e i ∈ E := E.sum_mem fun i _ => by
      rw [← algebraMap_smul M.F]; exact E.smul_mem _ (heE i)
    have h0 : Γ.ρ ⟨_, h_step_6581⟩ = 0 := by
      rw [hsum c _ rfl, ← hg]
      simp only [hc]
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
    obtain ⟨n, hnN, aux_sym_875⟩ := AuxNs5289.aux_sym_3186 M Γ hG hC E ϖ hϖ ⟨_, h_step_6581⟩ hfE h0
    set d := b.repr ⟨n, hnN⟩
    have hsub : ∑ j, (c j - ϖ * d j) • e j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul]
      rw [← Finset.smul_sum, ← h_step_24246 n hnN, sub_eq_zero]
      simp only at aux_sym_875
      rw [aux_sym_875, Algebra.smul_def]
    have hci := Fintype.linearIndependent_iff.1 h_step_28940 _ hsub i
    rw [← hc i, sub_eq_zero.1 hci, map_mul]
    have : IsLocalRing.residue M.O ϖ = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)
    rw [this, zero_mul]
  refine ⟨Submodule.span M.auxDef_206 (Set.range fun i => Γ.ρ (u i)), ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M.auxDef_206).1 hy
      choose c hc using fun i => IsLocalRing.residue_surjective (g i)
      have h_step_6581 : ∑ i, c i • e i ∈ Γ.V :=
        sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (Γ.base _) (he i)
      have hfE : ∑ i, c i • e i ∈ E := E.sum_mem fun i _ => by
        rw [← algebraMap_smul M.F]; exact E.smul_mem _ (heE i)
      refine ⟨⟨_, h_step_6581⟩, hfE, ?_⟩
      rw [hsum c _ rfl]
      simp only [hc]
    · rintro ⟨f, hfE, rfl⟩
      have hfN : f.1 ∈ N := ⟨hfE, f.2⟩
      rw [SetLike.mem_coe, hsum _ f (h_step_24246 _ hfN)]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [finrank_span_eq_card h_step_1555, h_step_7546]

end aux_sym_5167.AuxNs2369
