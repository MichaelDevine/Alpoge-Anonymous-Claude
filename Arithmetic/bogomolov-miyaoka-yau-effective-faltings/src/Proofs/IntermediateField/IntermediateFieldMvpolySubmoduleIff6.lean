import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank20

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace AuxNs2715

variable {K W W' : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem aux_sym_372 {V : ValuationSubring K} {G : Set W} {c : K} (hc : c ≠ 0) {s : V.ValueGroup}
    (hs : V.valuation c = s) (y : W) : y ∈ aux_sym_208 V s G ↔ c⁻¹ • y ∈ aux_sym_208 V 1 G := by
  have h0 : V.valuation c ≠ 0 := by simpa using hc
  constructor
  · intro h
    exact aux_lem_607 c⁻¹ (by rw [map_inv₀, hs, ← hs, inv_mul_cancel₀ h0]) h
  · intro h
    have := aux_lem_607 (γ' := s) c (by rw [mul_one, hs]) h
    rwa [smul_smul, mul_inv_cancel₀ hc, one_smul] at this

theorem aux_iff_lem_1769 {V : ValuationSubring K} {c : K} (hc : c ≠ 0) {s m : V.ValueGroup}
    (hs : V.valuation c = s) (a : K) : V.valuation (c⁻¹ * a) ≤ m ↔ V.valuation a ≤ m * s := by
  have h0 : V.valuation c ≠ 0 := by simpa using hc
  rw [map_mul, map_inv₀, hs]
  subst hs
  constructor
  · intro h
    calc V.valuation a = V.valuation c * ((V.valuation c)⁻¹ * V.valuation a) := by
          rw [mul_inv_cancel_left₀ h0]
      _ ≤ V.valuation c * m := mul_le_mul_right h _
      _ = m * V.valuation c := mul_comm _ _
  · intro h
    calc (V.valuation c)⁻¹ * V.valuation a ≤ (V.valuation c)⁻¹ * (m * V.valuation c) :=
          mul_le_mul_right h _
      _ = m := by rw [mul_comm m, inv_mul_cancel_left₀ h0]

end AuxNs2715

theorem AuxNs2715 : auxDef_829 := by
  intro hSub L Ω K _ _ _ _ _ t x ht hx W W' _ _ _ _ _ G A' π
  have := hx.closed
  obtain ⟨G₀, S, h_step_44130, hG₀⟩ := hSub L Ω K t x ht hx W G A'
  have hA' : ∀ V γ y, y ∈ aux_sym_208 V γ (G₀ : Set W) → y ∈ A' := fun V γ y h => ((hG₀ V γ y).mp h).1
  refine ⟨G₀.image π, aux_decl_224 K S, fun hG => ?_, fun A w hw M hk hA => ?_⟩
  · rw [Finset.coe_image, Submodule.span_image]
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro g hg
      exact hA' ⊤ 1 g (aux_mem_lem_122 hg)
    · intro y hy
      have h_step_55440 : y ∈ Submodule.span K (G : Set W) := hG ▸ Submodule.mem_top
      obtain ⟨f, hf⟩ := (Submodule.mem_span_finset).mp h_step_55440
      have h1 : y ∈ aux_sym_208 (⊤ : ValuationSubring K) 1 (G : Set W) :=
        aux_iff_lem_47.mpr ⟨f, fun g _ => (⊤ : ValuationSubring K).valuation_le_one ⟨f g, trivial⟩,
          hf.2.symm⟩
      have h2 : y ∈ aux_sym_208 (⊤ : ValuationSubring K) ((aux_decl_53 (aux_decl_224 K S) ⊤)⁻¹ * aux_decl_53 (aux_decl_224 K S) ⊤)
          (G : Set W) := by
        rwa [inv_mul_cancel₀ (aux_ne_zero_lem_924 _ _)]
      exact aux_sym_143 ((hG₀ ⊤ _ y).mpr ⟨hy, h2⟩)
  · unfold AuxNs57
    have h_step_3140 : w ∉ A ↔ π w ∉ A.map π := by
      refine not_congr ⟨fun h => ⟨w, h, rfl⟩, fun ⟨z, hz, e⟩ => ?_⟩
      have hd : w - z ∈ A' ⊓ LinearMap.ker π :=
        ⟨sub_mem hw (hA hz), by simp [LinearMap.mem_ker, e]⟩
      simpa using add_mem (hk hd) hz
    have key : ∀ V (a : K) (c : K), c ≠ 0 → V.valuation c = aux_decl_53 (aux_decl_224 K S) V →
        ((∃ z ∈ A.map π, a • π w + z ∈ aux_sym_208 V 1 ((G₀.image π : Finset W') : Set W')) ↔
          ∃ z ∈ A, (c⁻¹ * a) • w + z ∈ aux_sym_208 V 1 (G : Set W)) := by
      intro V a c hc h_step_8070
      rw [Finset.coe_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
        obtain ⟨y, hy, e⟩ := aux_lem_384 π h
        have hd : y - (a • w + z) ∈ A' ⊓ LinearMap.ker π :=
          ⟨sub_mem (hA' V 1 y hy) (add_mem (A'.smul_mem a hw) (hA hz)), by
            simp [LinearMap.mem_ker, e]⟩
        have hy' := ((hG₀ V 1 y).mp hy).2
        rw [one_mul, aux_sym_5167.AuxNs6225.AuxNs4727.AuxNs2715.aux_sym_372 hc h_step_8070] at hy'
        refine ⟨c⁻¹ • (z + (y - (a • w + z))), A.smul_mem _ (add_mem hz (hk hd)), ?_⟩
        convert hy' using 1
        simp only [smul_add, smul_sub, mul_smul]
        abel
      · rintro ⟨z, hz, h⟩
        refine ⟨π (c • z), ⟨c • z, A.smul_mem c hz, rfl⟩, ?_⟩
        have hy : a • w + c • z ∈ aux_sym_208 V 1 (G₀ : Set W) := by
          refine (hG₀ V 1 _).mpr ⟨add_mem (A'.smul_mem a hw) (hA (A.smul_mem c hz)), ?_⟩
          rw [one_mul, aux_sym_5167.AuxNs6225.AuxNs4727.AuxNs2715.aux_sym_372 hc h_step_8070]
          convert h using 1
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
        have := aux_sym_206 π hy
        rw [map_add, map_smul] at this
        exact this
    constructor
    · rintro ⟨h_step_22852, hst⟩
      refine ⟨h_step_3140.mp h_step_22852, fun V hV a => ?_⟩
      obtain ⟨c, hc, h_step_8070⟩ := aux_ne_zero_lem_979 (aux_decl_224 K S) V
      rw [key V a c hc h_step_8070, hst V hV, aux_lem_32305, aux_sym_5167.AuxNs6225.AuxNs4727.AuxNs2715.aux_iff_lem_1769 hc h_step_8070]
    · rintro ⟨h_step_22852, hst⟩
      refine ⟨h_step_3140.mpr h_step_22852, fun V hV a => ?_⟩
      obtain ⟨c, hc, h_step_8070⟩ := aux_ne_zero_lem_979 (aux_decl_224 K S) V
      have := hst V hV (c * a)
      rw [key V _ c hc h_step_8070, inv_mul_cancel_left₀ hc, aux_lem_32305,
        ← aux_sym_5167.AuxNs6225.AuxNs4727.AuxNs2715.aux_iff_lem_1769 hc h_step_8070 (c * a), inv_mul_cancel_left₀ hc] at this
      exact this

end aux_sym_5167.AuxNs6225.AuxNs4727
