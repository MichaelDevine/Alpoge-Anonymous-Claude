import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_5453

variable {L : Type} [Field L]

theorem submodule_lem_3 {S : AuxNs5357 L} (hC : AuxNs2638) (E : ∀ i, AuxNs84 L (S.K i))
    (A : Set (∀ i, S.K i)) (hA : ∀ q ∈ A, ∀ i, q i ∈ aux_sym_2217 L (E i)) :
    Module.Finite L (Submodule.span L A) := by
  have : ∀ i, FiniteDimensional L (aux_sym_2217 L (E i)) := fun i => hC.fld_1753 L (S.K i) (E i)
  let f : (∀ i, aux_sym_2217 L (E i)) →ₗ[L] (∀ i, S.K i) :=
    LinearMap.pi fun i => (aux_sym_2217 L (E i)).subtype ∘ₗ LinearMap.proj i
  have hle : Submodule.span L A ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    intro q hq
    exact ⟨fun i => ⟨q i, hA q hq i⟩, by ext i; rfl⟩
  exact Submodule.finiteDimensional_of_le hle

end aux_sym_5453

theorem aux_sym_5453 : auxDef_9759 := by
  intro k h_step_42898 h_step_17529 h_step_28045 hMul L Ω F _ _ _ _ _ _ t ht X b S M hM G T hG h_step_48459
  obtain ⟨-, h_step_4870, h_step_28141, h_step_21706, -, -⟩ := h_step_17529 L Ω F t ht X b S M hM G hG
  have hK : M.toAuxStruct285.AuxStruct41 b.1 := k.aux_decl_222 ht hM
  have hC := k.aux_sym_5632
  have hMod : AuxNs6188 X b.1 M := k.aux_sym_21 ht X hM
  have hV := hM.toAuxStruct159
  have aux_sym_2965 : ∀ i, ∃ c : Ω, b.1 c = nnrealISupDef M G i := by
    intro i
    have := hC.fld_2430 L (S.K i)
    obtain ⟨P⟩ := Infinite.nonempty (aux_sym_9762 L (S.K i))
    obtain ⟨c, hc⟩ := hMod.group i (G ⟨i, P⟩)
    exact ⟨c, by rw [← hc]; exact ((h_step_4870 ⟨i, P⟩).2.2.1).symm⟩
  choose s hs using aux_sym_2965
  have hs0 : ∀ i, s i ≠ 0 := fun i h0 => h_step_28141 i (by rw [← hs i, h0, map_zero])
  obtain ⟨sF, hsF⟩ : ∃ sF : S.ι → F, ∀ i, sF i = algebraMap Ω F (s i) := ⟨_, fun _ => rfl⟩
  have h_step_27719 : ∀ i, sF i ≠ 0 := fun i => by rw [hsF]; exact (map_ne_zero _).mpr (hs0 i)
  have hvs : ∀ i, M.v i (sF i) = nnrealISupDef M G i := fun i => by rw [hsF, hV.ext, hs]
  have h_step_39223 : ∀ i (f : F), M.v i (f * (sF i)⁻¹) = M.v i f / nnrealISupDef M G i := fun i f => by
    rw [map_mul, map_inv₀, hvs, div_eq_mul_inv]
  have aux_sym_4595 : ∀ i (f : F), (s i)⁻¹ • f = f * (sF i)⁻¹ := fun i f => by
    rw [Algebra.smul_def, map_inv₀, ← hsF, mul_comm]
  have h_step_6200 : ∀ β γ : S.aux_sym_10325, (γ = β ∨ γ = S.aux_sym_2786 β) → M.v β.1 (G γ) = nnrealISupDef M G β.1 := by
    rintro β γ (rfl | rfl)
    · exact ((h_step_4870 _).2.2.1).symm
    · have h := (h_step_4870 (S.aux_sym_2786 β)).2.2.2
      rw [S.aux_sym_5386] at h
      exact h.symm
  have h_step_37899 : ∀ β γ : S.aux_sym_10325, (γ = β ∨ γ = S.aux_sym_2786 β) → auxDef_3210 M G β.1 β.2 = -M.aux_sym_120 Ω β (G γ) := by
    rintro β γ (rfl | rfl)
    · exact (h_step_4870 _).1
    · have h := (h_step_4870 (S.aux_sym_2786 β)).2.1
      rw [S.aux_sym_5386] at h
      exact h
  have hu : ∀ β γ : S.aux_sym_10325, (γ = β ∨ γ = S.aux_sym_2786 β) → M.v β.1 (G γ * (sF β.1)⁻¹) = 1 := by
    intro β γ hγ
    rw [map_mul, map_inv₀, h_step_6200 β γ hγ, hvs, mul_inv_cancel₀ (h_step_28141 _)]
  have h_step_15112 : ∀ i (f : F), M.v i f = 1 → M.red i f ≠ 0 := fun i f hf h0 => by
    have := (hV.aux_sym_2057 i f hf.le).mp h0
    rw [hf] at this
    exact lt_irrefl _ this
  have h_step_26621 : ∀ β γ : S.aux_sym_10325, (γ = β ∨ γ = S.aux_sym_2786 β) →
      β.2.aux_sym_61 (M.red β.1 (G γ * (sF β.1)⁻¹)) = -auxDef_3210 M G β.1 β.2 := by
    intro β γ hγ
    have h1 : M.v β.1 ((s β.1)⁻¹ • G γ) = 1 := by rw [aux_sym_4595]; exact hu β γ hγ
    rw [h_step_37899 β γ hγ, neg_neg, hK.aux_sym_7887 β (G γ) _ h1, aux_sym_4595]
  have h_step_14446 : ∀ i (f : F), (∀ P, M.v i (f / G ⟨i, P⟩) ≤ 1 ∧ P.aux_decl_218 0 (M.red i (f / G ⟨i, P⟩))) →
      M.v i (f * (sF i)⁻¹) ≤ 1 ∧ M.red i (f * (sF i)⁻¹) ∈ aux_sym_2217 L (auxDef_3210 M G i) := by
    intro i f hf
    have e : ∀ P, f * (sF i)⁻¹ = f / G ⟨i, P⟩ * (G ⟨i, P⟩ * (sF i)⁻¹) := fun P => by
      simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (hG.ne _)]
    have := hC.fld_2430 L (S.K i)
    obtain ⟨P0⟩ := Infinite.nonempty (aux_sym_9762 L (S.K i))
    refine ⟨?_, (hC.aux_sym_3971 L (S.K i) _ _).mpr fun P => ?_⟩
    · rw [e P0, map_mul, hu ⟨i, P0⟩ _ (Or.inl rfl), mul_one]
      exact (hf P0).1
    · rw [e P, hV.aux_sym_6601 i _ _ (hf P).1 (hu ⟨i, P⟩ _ (Or.inl rfl)).le]
      have h2 : P.aux_decl_218 (-auxDef_3210 M G i P) (M.red i (G ⟨i, P⟩ * (sF i)⁻¹)) :=
        Or.inr (h_step_26621 ⟨i, P⟩ _ (Or.inl rfl)).ge
      have := P.aux_sym_1014 hC.aux_sym_7194 (hf P).2 h2
      rwa [zero_add] at this
  have h_step_23493 : ∀ q ∈ aux_sym_2217 Ω (aux_sym_2075 M G), (∀ i, M.v i (q * (sF i)⁻¹) ≤ 1) → q ∈ auxDef_3305 M G := by
    intro q hq aux_sym_6589
    refine (h_step_21706 q).mpr ⟨hq, ?_⟩
    unfold aux_sym_10002
    refine Finset.sup_le fun i _ => ?_
    rw [← h_step_39223]
    exact aux_sym_6589 i
  let : LinearOrder S.aux_sym_10325 := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨σ, hσ, h_step_7369⟩ : ∃ σ : S.aux_sym_10325 → S.aux_sym_10325, (∀ β, σ β = β ∨ σ β = S.aux_sym_2786 β) ∧
      ∀ β, σ (S.aux_sym_2786 β) = σ β :=
    ⟨fun β => min β (S.aux_sym_2786 β), fun β => min_choice _ _, fun β => by
      show min (S.aux_sym_2786 β) (S.aux_sym_2786 (S.aux_sym_2786 β)) = min β (S.aux_sym_2786 β)
      rw [S.aux_sym_5386, min_comm]⟩
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ∀ β : S.aux_sym_10325, S.K β.1, ∀ β, γ' β = M.red β.1 (sF β.1 / G (σ β)) :=
    ⟨_, fun _ => rfl⟩
  have hv1 : ∀ β : S.aux_sym_10325, M.v β.1 (sF β.1 / G (σ β)) = 1 := fun β => by
    rw [map_div₀, hvs, h_step_6200 β _ (hσ β), div_self (h_step_28141 _)]
  have h_step_2030 : ∀ β : S.aux_sym_10325, ∀ f : F, M.v β.1 (f * (sF β.1)⁻¹) ≤ 1 →
      M.red β.1 (f * (sF β.1)⁻¹) * γ' β = M.red β.1 (f / G (σ β)) := by
    intro β f hf
    rw [hγ', ← hV.aux_sym_6601 β.1 _ _ hf (hv1 β).le]
    congr 1
    simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (h_step_27719 _)]
  have h_step_29846 : ∀ β, γ' β ≠ 0 ∧ β.2.aux_sym_61 (γ' β) = auxDef_3210 M G β.1 β.2 := by
    intro β
    have e : sF β.1 / G (σ β) = (G (σ β) * (sF β.1)⁻¹)⁻¹ := by
      rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    have h1 := hu β (σ β) (hσ β)
    have hn := h_step_15112 _ _ h1
    rw [hγ', e, hK.inv β.1 _ h1]
    exact ⟨inv_ne_zero hn, by rw [β.2.aux_eq_lem_15486 hC.aux_sym_7194 hn, h_step_26621 β _ (hσ β), neg_neg]⟩
  have hgl : ∀ f : S.ι → F, (∀ i, M.v i (f i * (sF i)⁻¹) ≤ 1 ∧
        M.red i (f i * (sF i)⁻¹) ∈ aux_sym_2217 L (auxDef_3210 M G i)) →
      (∀ β ∈ S.aux_decl_114, M.ev β (f β.1 / G (σ β)) = M.ev (S.aux_sym_2786 β) (f (S.aux_sym_2786 β).1 / G (σ β))) →
      (fun i => M.red i (f i * (sF i)⁻¹)) ∈ S.AuxNs6868 1 (auxDef_3210 M G) γ' := by
    intro f hf aux_sym_398
    refine ⟨fun i => (hf i).2, fun β hβ => ?_⟩
    show β.2.val (M.red β.1 (f β.1 * (sF β.1)⁻¹) * γ' β) =
      1 * (S.aux_sym_2786 β).2.val (M.red (S.aux_sym_2786 β).1 (f (S.aux_sym_2786 β).1 * (sF (S.aux_sym_2786 β).1)⁻¹) * γ' (S.aux_sym_2786 β))
    rw [h_step_2030 β _ (hf β.1).1, h_step_2030 (S.aux_sym_2786 β) _ (hf _).1, h_step_7369, one_mul]
    exact aux_sym_398 β hβ
  obtain ⟨U, hU⟩ : ∃ U : Submodule L (∀ i, S.K i), U = Submodule.span L (S.AuxNs6868 1 (auxDef_3210 M G) γ') :=
    ⟨_, rfl⟩
  have h_step_21607 : Module.Finite L U := by
    rw [hU]
    exact aux_sym_5453.submodule_lem_3 hC (auxDef_3210 M G) _ fun q hq => hq.1
  have h_step_47003 : FiniteDimensional Ω (aux_sym_2217 Ω (aux_sym_2075 M G)) := hC.fld_1753 Ω F _
  have hfin : FiniteDimensional Ω (aux_sym_2217 Ω (X.K - aux_sym_2075 M G)) := hC.fld_1753 Ω F _
  have h_step_3722 := k.form.fld_2011 L S 1 (auxDef_3210 M G) γ' T (one_mul 1) (fun β _ => h_step_29846 β) h_step_48459.1 h_step_48459.2.1
    h_step_48459.2.2
  rw [← hU] at h_step_3722
  have h_step_23599 : ∀ q ∈ aux_sym_2217 Ω (aux_sym_2075 M G), (∀ i, M.v i (q * (fun i => (sF i)⁻¹) i) ≤ 1) →
      (fun i => M.red i (q * (fun i => (sF i)⁻¹) i)) ∈ U := by
    intro q hq aux_sym_6589
    have hms := h_step_23493 q hq aux_sym_6589
    have h_step_47482 : ∀ β, q / G β ∈ M.AuxStruct4 β := hms
    rw [hU]
    refine Submodule.subset_span (hgl (fun _ => q) (fun i => h_step_14446 i q fun P =>
      ⟨(h_step_47482 ⟨i, P⟩).2.1, (hMod.value ⟨i, P⟩ _ (h_step_47482 ⟨i, P⟩)).1⟩) fun β hβ => ?_)
    have hO : q / G (σ β) ∈ M.AuxStruct4 β := by
      rcases hσ β with e | e <;> rw [e]
      · exact h_step_47482 β
      · rw [← M.aux_lem_29337]
        exact h_step_47482 _
    exact hMod.eq_of_valuation_alg_hom_lem_11 (fun c hc => b.aux_eq_lem_84 hc) hO
  have hsne : (fun i => (sF i)⁻¹) ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := S.pos
    exact inv_ne_zero (h_step_27719 i) (congrFun h0 i)
  have hR := k.form.reduce L Ω F t ht X b S M hM (fun i => (sF i)⁻¹) (aux_sym_2217 Ω (aux_sym_2075 M G)) U hsne
    inferInstance h_step_21607 h_step_23599
  have h_step_10213 := hC.aux_sym_3234 Ω F X (aux_sym_2075 M G)
  have aux_sym_8921 := (h_step_28045 L Ω F t ht X b S M hM G hG).1
  have hd := k.model.degree L Ω F t ht X b S M hM
  have hsum : ∑ i, (2 * (auxDef_3210 M G i).aux_sym_377 - S.d i) =
      2 * (aux_sym_2075 M G).aux_sym_377 - (2 * (aux_sym_2928 Ω F : ℤ) - 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd, aux_sym_8921]
    rfl
  rw [hsum] at h_step_3722
  have h1 := hR.1
  have hK0 : finrank Ω (aux_sym_2217 Ω (X.K - aux_sym_2075 M G)) = 0 := by omega
  have hUW : finrank L U ≤ finrank Ω (aux_sym_2217 Ω (aux_sym_2075 M G)) := by omega
  refine ⟨Submodule.finrank_eq_zero.mp hK0, fun h hh aux_sym_398 => ?_⟩
  have h_step_946 : ∀ i, M.v i (h i * (sF i)⁻¹) ≤ 1 ∧ M.red i (h i * (sF i)⁻¹) ∈ aux_sym_2217 L (auxDef_3210 M G i) :=
    fun i => h_step_14446 i (h i) fun P =>
      (((h_step_42898 L Ω F t ht X b S M hM).2 ⟨i, P⟩).1 (h i / G ⟨i, P⟩)).mp (hh ⟨i, P⟩)
  have hy : (fun i => M.red i (h i * (sF i)⁻¹)) ∈ U := by
    rw [hU]
    refine Submodule.subset_span (hgl h h_step_946 fun β hβ => ?_)
    rcases hσ β with e | e <;> rw [e]
    · exact aux_sym_398 β hβ
    · have := aux_sym_398 (S.aux_sym_2786 β) (S.aux_sym_1375.mpr hβ)
      rw [S.aux_sym_5386] at this
      exact this.symm
  obtain ⟨q, hqW, hq⟩ := hR.2 hUW _ hy
  have hq' : ∀ i, M.v i (q * (sF i)⁻¹) ≤ 1 ∧ M.red i (q * (sF i)⁻¹) = M.red i (h i * (sF i)⁻¹) :=
    hq
  refine ⟨q, h_step_23493 q hqW fun i => (hq' i).1, fun i => ?_⟩
  have hr : M.red i ((q - h i) * (sF i)⁻¹) = 0 := by
    rw [sub_mul, hV.aux_eq_lem_5028 (hq' i).1 (h_step_946 i).1, (hq' i).2, sub_self]
  have hle : M.v i ((q - h i) * (sF i)⁻¹) ≤ 1 := by
    rw [sub_mul]
    exact Valuation.map_sub_le _ (hq' i).1 (h_step_946 i).1
  have hlt := (hV.aux_sym_2057 i _ hle).mp hr
  rw [h_step_39223] at hlt
  exact (div_lt_one (pos_iff_ne_zero.mpr (h_step_28141 i))).mp hlt

end aux_sym_5167.AuxNs6225.AuxNs36
