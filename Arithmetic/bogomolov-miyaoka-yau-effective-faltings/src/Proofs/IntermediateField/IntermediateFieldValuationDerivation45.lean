import Proofs.General.AuxDefs35

noncomputable section

namespace aux_sym_5167.AuxNs2369



namespace AuxNs4057
open aux_sym_7962 Module KaehlerDifferential PiTensorProduct IntermediateField
open scoped TensorProduct

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_lem_23754 [PerfectField k]
    (hfin : ∀ φ : K, Transcendental k φ → FiniteDimensional k⟮φ⟯ K) (t : K)
    (ht : Function.Bijective fun s : K => s • D k K t) (z : K) (hz : D k K z ≠ 0) :
    auxDef_12956 k z := by
  have aux_sym_6778 : Transcendental k z := by
    intro halg
    have hint := halg.isIntegral
    have hsep : (minpoly k z).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hint)
    have h1 := (D k K).map_aeval (minpoly k z) z
    rw [minpoly.aeval, map_zero] at h1
    exact hz ((smul_eq_zero.mp h1.symm).resolve_left
      (hsep.aeval_derivative_ne_zero (minpoly.aeval k z)))
  refine ⟨aux_sym_6778, ?_⟩
  have := hfin z aux_sym_6778
  obtain ⟨c, hc⟩ := ht.2 (D k K z)
  simp only at hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hz hc.symm
  have hz' : D k⟮z⟯ K z = 0 := by
    exact (D k⟮z⟯ K).map_algebraMap (⟨z, mem_adjoin_simple_self k z⟩ : k⟮z⟯)
  have aux_sym_6647 : ∀ ω : Ω[K⁄k⟮z⟯], ω = 0 := by
    intro ω
    obtain ⟨η, rfl⟩ := KaehlerDifferential.map_surjective k k⟮z⟯ K ω
    obtain ⟨s, rfl⟩ := ht.2 η
    have : s • D k K t = (s * c⁻¹) • D k K z := by
      rw [← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    simp only
    rw [this, LinearMap.map_smul, KaehlerDifferential.map_D, Algebra.algebraMap_self_apply, hz',
      smul_zero]
  have : Subsingleton Ω[K⁄k⟮z⟯] := ⟨fun a b => by rw [aux_sym_6647 a, aux_sym_6647 b]⟩
  have : Algebra.FormallyUnramified k⟮z⟯ K := Algebra.FormallyUnramified.mk inferInstance
  exact Algebra.FormallyUnramified.isSeparable k⟮z⟯ K

theorem eq_of_subalgebra_lem (A : Subalgebra k K) (W : ValuationSubring K)
    (h_step_25723 : (A : Set K) ⊆ W) (ω : Ω[K⁄k]) (s : Set A) (hs : Algebra.adjoin k s = ⊤)
    (hg : ∀ g ∈ s, ∃ a ∈ W, D k K (g : K) = a • ω) (x : A) :
    ∃ a ∈ W, D k K (x : K) = a • ω := by
  have hx : x ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hg x hx
  | algebraMap r => exact ⟨0, W.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    exact ⟨a + b, add_mem ha hb, by rw [Subalgebra.coe_add, map_add, hxa, hyb, add_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨(x : K) * b + (y : K) * a,
      add_mem (mul_mem (h_step_25723 x.2) hb) (mul_mem (h_step_25723 y.2) ha), ?_⟩
    rw [Subalgebra.coe_mul, Derivation.leibniz, hxa, hyb, smul_smul, smul_smul, add_smul]

theorem eq_of_subalgebra_lem_6 (A : Subalgebra k K) (W : ValuationSubring K) (ω : Ω[K⁄k])
    (h_step_18509 : ∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A)
    (hA : ∀ x ∈ A, ∃ a ∈ W, D k K x = a • ω) (u : K) (hu : u ∈ W) :
    ∃ a ∈ W, D k K u = a • ω := by
  obtain ⟨s, hs, aux_sym_6589, aux_sym_10045⟩ := h_step_18509 u hu
  obtain ⟨a, ha, h1⟩ := hA _ aux_sym_10045
  obtain ⟨b, hb, h2⟩ := hA _ hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at aux_sym_6589
  have h_step_32981 : s⁻¹ ∈ W := by
    rw [← W.valuation_le_one_iff, map_inv₀, aux_sym_6589, inv_one]
  refine ⟨s⁻¹ * (a - u * b), mul_mem h_step_32981 (sub_mem ha (mul_mem hu hb)), ?_⟩
  rw [Derivation.leibniz, h2] at h1
  have h3 : s • D k K u = (a - u * b) • ω := by
    rw [sub_smul, ← h1, smul_smul]
    abel
  calc D k K u = s⁻¹ • s • D k K u := by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
    _ = _ := by rw [h3, smul_smul]

end AuxNs4057

namespace AuxNs4057
open aux_sym_7962 Module KaehlerDifferential PiTensorProduct IntermediateField
open scoped TensorProduct

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_lem_7490 (t : K) (ht : Function.Bijective fun s : K => s • D k K t)
    (A : Subalgebra k K) (W : ValuationSubring K) (hA : SubalgebraStruct2 A) (h_step_25723 : (A : Set K) ⊆ W)
    (h_step_18509 : ∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A) :
    ∃ z ∈ A, D k K z ≠ 0 ∧ ∀ u ∈ W, ∃ a ∈ W, D k K u = a • D k K z := by
  have h_step_21322 : D k K t ≠ 0 := fun h => one_ne_zero (ht.1
    (show (1 : K) • D k K t = (0 : K) • D k K t by rw [h, smul_zero, smul_zero]))
  choose c hc using fun u : K => ht.2 (D k K u)
  simp only at hc
  have := hA.finiteType
  have := hA.fraction
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  by_cases hex : ∃ g ∈ s, c (g : K) ≠ 0
  · obtain ⟨aux_sym_6713, hg0, aux_sym_8036⟩ := hex
    obtain ⟨i, his, hmax⟩ :=
      s.exists_max_image (fun g : A => W.valuation (c (g : K))) ⟨aux_sym_6713, hg0⟩
    have hci : c (i : K) ≠ 0 := by
      intro h0
      have := hmax aux_sym_6713 hg0
      simp only [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
      exact aux_sym_8036 this
    refine ⟨i, i.2, by rw [← hc]; exact smul_ne_zero hci h_step_21322, ?_⟩
    refine eq_of_subalgebra_lem_6 A W _ h_step_18509 (fun x hx => ?_)
    refine eq_of_subalgebra_lem A W h_step_25723 (D k K (i : K)) (s : Set A) hs (fun g hg => ?_) ⟨x, hx⟩
    refine ⟨c g / c i, ?_, ?_⟩
    · rw [← W.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax g hg) zero_le
    · rw [← hc g, ← hc i, smul_smul, div_mul_cancel₀ _ hci]
  · push Not at hex
    have h0 := eq_of_subalgebra_lem A W h_step_25723 0 (s : Set A) hs
      (fun g hg => ⟨0, W.zero_mem, by rw [← hc, hex g hg, zero_smul, smul_zero]⟩)
    exfalso
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := A) t
    have hy0 : (y : K) ≠ 0 := by
      intro h
      exact nonZeroDivisors.ne_zero hy (Subtype.ext h)
    have hx0 : D k K (x : K) = 0 := by
      obtain ⟨a, -, ha⟩ := h0 x
      rw [ha, smul_zero]
    have h_step_2737 : D k K (y : K) = 0 := by
      obtain ⟨a, -, ha⟩ := h0 y
      rw [ha, smul_zero]
    have h_step_7602 : t * (y : K) = x := by
      rw [← hxy]
      exact div_mul_cancel₀ _ hy0
    have := congrArg (D k K) h_step_7602
    rw [Derivation.leibniz, h_step_2737, hx0, smul_zero, zero_add] at this
    exact h_step_21322 ((smul_eq_zero.mp this).resolve_left hy0)

end AuxNs4057

theorem AuxNs4057 : auxDef_10290 := by
  intro G aux_sym_4191 k K _ _ _ _ hK A W hA h_step_25723
  obtain ⟨hfin, ⟨t, ht⟩, hbij⟩ := G.aux_sym_6575 k K hK
  have h_step_18509 := ((G.aux_sym_4512 K A.toSubring hA.fld_1644 hA.fraction).2.2 W h_step_25723).1
  obtain ⟨z, h_step_19002, h_step_18726, hz⟩ := AuxNs4057.aux_lem_7490 t (hbij t ht) A W hA h_step_25723 h_step_18509
  have hsep := AuxNs4057.aux_lem_23754 hfin t (hbij t ht) z h_step_18726
  refine ⟨z, h_step_19002, hsep, fun m s => ?_⟩
  obtain ⟨hb, aux_sym_8200⟩ := aux_sym_4191 k K hK z m hsep
  constructor
  · intro hmem
    have key : ∀ ω ∈ pluriformsOn_2 k m (W : Set K),
        ∃ w ∈ W, ω = w • aux_decl_196 k m (KaehlerDifferential.D k K z) := by
      intro ω hω
      induction hω using Submodule.span_induction with
      | mem ω hω =>
        obtain ⟨c, hc, u, hu, rfl⟩ := hω
        choose a ha hau using fun i => hz (u i) (hu i)
        refine ⟨c * ∏ i, a i, mul_mem hc (prod_mem fun i _ => ha i), ?_⟩
        rw [show (fun i => KaehlerDifferential.D k K (u i)) =
          fun i => a i • KaehlerDifferential.D k K z from funext hau, aux_sym_8200, smul_smul]
      | zero => exact ⟨0, W.zero_mem, (zero_smul _ _).symm⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb', rfl⟩ := hy
        exact ⟨a + b, add_mem ha hb', (add_smul _ _ _).symm⟩
      | smul r x _ hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        refine ⟨algebraMap k K r * a, mul_mem (h_step_25723 (A.algebraMap_mem r)) ha, ?_⟩
        rw [← smul_smul, algebraMap_smul]
    obtain ⟨w, hw, he⟩ := key _ hmem
    have h_step_12413 : s = w := hb.1 he
    exact h_step_12413 ▸ hw
  · intro hs
    exact Submodule.subset_span ⟨s, hs, fun _ => z, fun _ => h_step_25723 h_step_19002, rfl⟩

end aux_sym_5167.AuxNs2369
