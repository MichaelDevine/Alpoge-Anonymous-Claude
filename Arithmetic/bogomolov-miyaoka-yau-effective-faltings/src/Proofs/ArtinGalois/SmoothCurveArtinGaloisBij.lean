import Proofs.CoreArithmetic.SmoothCurvePolynomialRingsStruct232

noncomputable section

namespace Arithmetic2.SmoothCurve



namespace ArtinGaloisNs1826
open MilnorWood Module KaehlerDifferential PiTensorProduct IntermediateField
open scoped TensorProduct

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_prop_of_bij_lem [PerfectField k]
    (hfin : ∀ φ : K, Transcendental k φ → FiniteDimensional k⟮φ⟯ K) (t : K)
    (ht : Function.Bijective fun s : K => s • D k K t) (z : K) (hz : D k K z ≠ 0) :
    IsDerivCoeffExistsPred2 k z := by
  have matrix_linear_mem_lem_1702 : Transcendental k z := by
    intro halg
    have hint := halg.isIntegral
    have hsep : (minpoly k z).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hint)
    have h1 := (D k K).map_aeval (minpoly k z) z
    rw [minpoly.aeval, map_zero] at h1
    exact hz ((smul_eq_zero.mp h1.symm).resolve_left
      (hsep.aeval_derivative_ne_zero (minpoly.aeval k z)))
  refine ⟨matrix_linear_mem_lem_1702, ?_⟩
  have := hfin z matrix_linear_mem_lem_1702
  obtain ⟨c, hc⟩ := ht.2 (D k K z)
  simp only at hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hz hc.symm
  have hz' : D k⟮z⟯ K z = 0 := by
    exact (D k⟮z⟯ K).map_algebraMap (⟨z, mem_adjoin_simple_self k z⟩ : k⟮z⟯)
  have witt_subspace_eq_zero_lem_174 : ∀ ω : Ω[K⁄k⟮z⟯], ω = 0 := by
    intro ω
    obtain ⟨η, rfl⟩ := KaehlerDifferential.map_surjective k k⟮z⟯ K ω
    obtain ⟨s, rfl⟩ := ht.2 η
    have : s • D k K t = (s * c⁻¹) • D k K z := by
      rw [← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    simp only
    rw [this, LinearMap.map_smul, KaehlerDifferential.map_D, Algebra.algebraMap_self_apply, hz',
      smul_zero]
  have : Subsingleton Ω[K⁄k⟮z⟯] := ⟨fun a b => by rw [witt_subspace_eq_zero_lem_174 a, witt_subspace_eq_zero_lem_174 b]⟩
  have : Algebra.FormallyUnramified k⟮z⟯ K := Algebra.FormallyUnramified.mk inferInstance
  exact Algebra.FormallyUnramified.isSeparable k⟮z⟯ K

theorem artin_galois_exists_lem_112 (A : Subalgebra k K) (W : ValuationSubring K)
    (h_le_hyp_7178 : (A : Set K) ⊆ W) (ω : Ω[K⁄k]) (s : Set A) (hs : Algebra.adjoin k s = ⊤)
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
      add_mem (mul_mem (h_le_hyp_7178 x.2) hb) (mul_mem (h_le_hyp_7178 y.2) ha), ?_⟩
    rw [Subalgebra.coe_mul, Derivation.leibniz, hxa, hyb, smul_smul, smul_smul, add_smul]

theorem artin_galois_exists_of_val_lem (A : Subalgebra k K) (W : ValuationSubring K) (ω : Ω[K⁄k])
    (h_mem_hyp_1504 : ∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A)
    (hA : ∀ x ∈ A, ∃ a ∈ W, D k K x = a • ω) (u : K) (hu : u ∈ W) :
    ∃ a ∈ W, D k K u = a • ω := by
  obtain ⟨s, hs, core_arithmetic_eq_lem_15176, artin_galois_eq_lem_9628⟩ := h_mem_hyp_1504 u hu
  obtain ⟨a, ha, h1⟩ := hA _ artin_galois_eq_lem_9628
  obtain ⟨b, hb, h2⟩ := hA _ hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at core_arithmetic_eq_lem_15176
  have h_mem_hyp_2552 : s⁻¹ ∈ W := by
    rw [← W.valuation_le_one_iff, map_inv₀, core_arithmetic_eq_lem_15176, inv_one]
  refine ⟨s⁻¹ * (a - u * b), mul_mem h_mem_hyp_2552 (sub_mem ha (mul_mem hu hb)), ?_⟩
  rw [Derivation.leibniz, h2] at h1
  have h3 : s • D k K u = (a - u * b) • ω := by
    rw [sub_smul, ← h1, smul_smul]
    abel
  calc D k K u = s⁻¹ • s • D k K u := by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
    _ = _ := by rw [h3, smul_smul]

end ArtinGaloisNs1826

namespace ArtinGaloisNs1826
open MilnorWood Module KaehlerDifferential PiTensorProduct IntermediateField
open scoped TensorProduct

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem prod_eq_zero_of_coeff_lem (t : K) (ht : Function.Bijective fun s : K => s • D k K t)
    (A : Subalgebra k K) (W : ValuationSubring K) (hA : ArtinGaloisStruct650 A) (h_le_hyp_7178 : (A : Set K) ⊆ W)
    (h_mem_hyp_1504 : ∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A) :
    ∃ z ∈ A, D k K z ≠ 0 ∧ ∀ u ∈ W, ∃ a ∈ W, D k K u = a • D k K z := by
  have h_step_hyp_24056 : D k K t ≠ 0 := fun h => one_ne_zero (ht.1
    (show (1 : K) • D k K t = (0 : K) • D k K t by rw [h, smul_zero, smul_zero]))
  choose c hc using fun u : K => ht.2 (D k K u)
  simp only at hc
  have := hA.finiteType
  have := hA.fraction
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  by_cases hex : ∃ g ∈ s, c (g : K) ≠ 0
  · obtain ⟨matrixLinearDef_936, hg0, coeff_ne_zero_of_val_lem⟩ := hex
    obtain ⟨i, his, hmax⟩ :=
      s.exists_max_image (fun g : A => W.valuation (c (g : K))) ⟨matrixLinearDef_936, hg0⟩
    have hci : c (i : K) ≠ 0 := by
      intro h0
      have := hmax matrixLinearDef_936 hg0
      simp only [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
      exact coeff_ne_zero_of_val_lem this
    refine ⟨i, i.2, by rw [← hc]; exact smul_ne_zero hci h_step_hyp_24056, ?_⟩
    refine artin_galois_exists_of_val_lem A W _ h_mem_hyp_1504 (fun x hx => ?_)
    refine artin_galois_exists_lem_112 A W h_le_hyp_7178 (D k K (i : K)) (s : Set A) hs (fun g hg => ?_) ⟨x, hx⟩
    refine ⟨c g / c i, ?_, ?_⟩
    · rw [← W.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax g hg) zero_le
    · rw [← hc g, ← hc i, smul_smul, div_mul_cancel₀ _ hci]
  · push Not at hex
    have h0 := artin_galois_exists_lem_112 A W h_le_hyp_7178 0 (s : Set A) hs
      (fun g hg => ⟨0, W.zero_mem, by rw [← hc, hex g hg, zero_smul, smul_zero]⟩)
    exfalso
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := A) t
    have hy0 : (y : K) ≠ 0 := by
      intro h
      exact nonZeroDivisors.ne_zero hy (Subtype.ext h)
    have hx0 : D k K (x : K) = 0 := by
      obtain ⟨a, -, ha⟩ := h0 x
      rw [ha, smul_zero]
    have h_ne_zero_hyp_98 : D k K (y : K) = 0 := by
      obtain ⟨a, -, ha⟩ := h0 y
      rw [ha, smul_zero]
    have h_step_hyp_8640 : t * (y : K) = x := by
      rw [← hxy]
      exact div_mul_cancel₀ _ hy0
    have := congrArg (D k K) h_step_hyp_8640
    rw [Derivation.leibniz, h_ne_zero_hyp_98, hx0, smul_zero, zero_add] at this
    exact h_step_hyp_24056 ((smul_eq_zero.mp this).resolve_left hy0)

end ArtinGaloisNs1826

theorem ArtinGaloisNs1826 : IsCoreArithmeticEqPred2172 := by
  intro G PolynomialRingsNs922 k K _ _ _ _ hK A W hA h_le_hyp_7178
  obtain ⟨hfin, ⟨t, ht⟩, hbij⟩ := G.val_fld_3932 k K hK
  have h_mem_hyp_1504 := ((G.val_fld_2674 K A.toSubring hA.val_fld_3698 hA.fraction).2.2 W h_le_hyp_7178).1
  obtain ⟨z, h_mem_hyp_1534, h_step_hyp_21172, hz⟩ := ArtinGaloisNs1826.prod_eq_zero_of_coeff_lem t (hbij t ht) A W hA h_le_hyp_7178 h_mem_hyp_1504
  have hsep := ArtinGaloisNs1826.artin_galois_prop_of_bij_lem hfin t (hbij t ht) z h_step_hyp_21172
  refine ⟨z, h_mem_hyp_1534, hsep, fun m s => ?_⟩
  obtain ⟨hb, mvpoly_poly_tot_deg_le_lem_206⟩ := PolynomialRingsNs922 k K hK z m hsep
  constructor
  · intro hmem
    have key : ∀ ω ∈ pluriformsOn k m (W : Set K),
        ∃ w ∈ W, ω = w • power_2 k m (KaehlerDifferential.D k K z) := by
      intro ω hω
      induction hω using Submodule.span_induction with
      | mem ω hω =>
        obtain ⟨c, hc, u, hu, rfl⟩ := hω
        choose a ha hau using fun i => hz (u i) (hu i)
        refine ⟨c * ∏ i, a i, mul_mem hc (prod_mem fun i _ => ha i), ?_⟩
        rw [show (fun i => KaehlerDifferential.D k K (u i)) =
          fun i => a i • KaehlerDifferential.D k K z from funext hau, mvpoly_poly_tot_deg_le_lem_206, smul_smul]
      | zero => exact ⟨0, W.zero_mem, (zero_smul _ _).symm⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb', rfl⟩ := hy
        exact ⟨a + b, add_mem ha hb', (add_smul _ _ _).symm⟩
      | smul r x _ hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        refine ⟨algebraMap k K r * a, mul_mem (h_le_hyp_7178 (A.algebraMap_mem r)) ha, ?_⟩
        rw [← smul_smul, algebraMap_smul]
    obtain ⟨w, hw, he⟩ := key _ hmem
    have h_step_hyp_14074 : s = w := hb.1 he
    exact h_step_hyp_14074 ▸ hw
  · intro hs
    exact Submodule.subset_span ⟨s, hs, fun _ => z, fun _ => h_le_hyp_7178 h_mem_hyp_1534, rfl⟩

end Arithmetic2.SmoothCurve
