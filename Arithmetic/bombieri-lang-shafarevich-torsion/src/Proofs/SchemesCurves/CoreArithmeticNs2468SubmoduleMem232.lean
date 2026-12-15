module
public import Proofs.SchemesCurves.CoreArithmeticNs2468CoeffExistsPred22
public import Proofs.ArtinGalois.DualMatrixLinearMem
public import Proofs.CoreArithmetic.CoreArithmeticNs2468CoreArithmeticEq
public import Proofs.ArtinGalois.CoreArithmeticNs2468ArtinGaloisMem
public import Proofs.CoreArithmetic.CoreArithmeticNs2468CoreArithmetic2930

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.CoreArithmeticNs2468
open NumberField Neron Dual

namespace ArtinGaloisNs1996

variable {K' : Type} [Field K'] {M : Type} [AddCommGroup M] [Module K' M]

theorem submodule_mem_lem_232 {g : ℕ} (S : Subring K')
    (hM : ∀ (s : S) (x : M), s • x = (s : K') • x) (hE : ∀ (s : S) (e : ⋀[K']^g M), s • e = (s : K') • e)
    (V : Set M) (v : Fin g → M) (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ Submodule.span S V) :
    exteriorPower.ιMulti K' g v ∈
      Submodule.span S (Set.range fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : M)) := by
  classical
  choose n c u hcu using fun i => Submodule.mem_span_set'.mp (core_arithmetic_eq_lem_15176 i)
  have hv' : v = fun i => ∑ t, ((c i t : S) : K') • ((u i t : V) : M) := by
    funext i
    rw [← hcu i]
    simp only [hM]
  rw [hv']
  have hsum := (exteriorPower.ιMulti K' g (M := M)).toMultilinearMap.map_sum
    (fun i t => ((c i t : S) : K') • ((u i t : V) : M))
  simp only [AlternatingMap.coe_multilinearMap] at hsum
  rw [hsum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have supp_deg_mem_lem := (exteriorPower.ιMulti K' g (M := M)).toMultilinearMap.map_smul_univ
    (fun i => ((c i (r i) : S) : K')) (fun i => ((u i (r i) : V) : M))
  simp only [AlternatingMap.coe_multilinearMap] at supp_deg_mem_lem
  rw [supp_deg_mem_lem]
  have hmem : (∏ i, ((c i (r i) : S) : K')) ∈ S := prod_mem fun i _ => (c i (r i)).2
  rw [show (∏ i, ((c i (r i) : S) : K')) = ((⟨_, hmem⟩ : S) : K') from rfl, ← hE]
  exact Submodule.smul_mem _ (⟨_, hmem⟩ : S) (Submodule.subset_span (Set.mem_range_self
    (f := fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : M)) fun i => u i (r i)))

end ArtinGaloisNs1996

open ArtinGaloisNs1996 in
theorem schemes_curves_prop_lem_726 (hD : IsCoeffExistsPred22) (hI : ArtinGaloisNs1738) (hQ : CoreArithmeticNs680) :
    IsCoeffMemPred2 := by
  classical
  intro hF L K F _ _ _ _ _ _ a ψ polynomial_rings_eq_lem_148 g m h_step_hyp_54108 hcov hO hc
  let O : ValuationSubring K := { h_step_hyp_54108.toSubring with mem_or_inv_mem' := hO.1 }
  obtain ⟨L', K', _, _, _, _, _, b, O', c, n, A, f, hK, halg, hcomap, hL', hc0, hmem, heq⟩ :=
    hD hF L K F a ψ polynomial_rings_eq_lem_148 g m O hcov hc
  set ι := algebraMap K K'
  have h_iff_hyp_70 (y : K) : ι y ∈ O' ↔ y ∈ h_step_hyp_54108 := by
    rw [← ValuationSubring.mem_comap, hcomap]
    rfl
  set R := Subring.closure (ι '' O ∪ Set.range (algebraMap L' K')) with hR
  have h_le_hyp_3838 : R ≤ O'.toSubring := by
    refine Subring.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨y, hy, rfl⟩
      exact (h_iff_hyp_70 y).mpr hy
    · rintro _ ⟨l, rfl⟩
      exact hL' l
  set x : Fin g → K := fun j => (m.coord j : K) with hx
  have hxb : LinearRecurrenceNs4 L x := ((hF.core_arithmetic_eq_lem_14966 L K g).1 m).1
  have h_step_hyp_18494 : LinearRecurrenceNs4 L' (ι ∘ x) := ArtinGaloisNs2388.artin_galois_prop_lem_1848 hK hxb
  obtain ⟨hrep, -, -⟩ := (hF.core_arithmetic_eq_lem_16476 L K g x).2.2 hxb
  choose J matrix_eq_zero_lem_168 using fun o : Fin g → K => (hrep (sum_eq_lem_32 L 1 o)).exists
  obtain ⟨h_eq_hyp_5202, -, -⟩ := (hF.core_arithmetic_eq_lem_16476 L' K' g (ι ∘ x)).2.2 h_step_hyp_18494
  set h_step_hyp_41136 := exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (ι (x j)) with h_ne_zero_hyp_1736
  have h_ne_zero_hyp_148 : h_step_hyp_41136 ≠ 0 := by
    have := ((hF.core_arithmetic_eq_lem_16476 L' K' g (ι ∘ x)).2.1).mp h_step_hyp_18494.1
    simpa [sum_eq_lem_32, h_ne_zero_hyp_1736] using this
  have hJ' (o : Fin g → K) :
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (ι (o i))) = ι (J o) • h_step_hyp_41136 := by
    have h0 : ∑ j, sum_eq_lem_32 L (![1, -J o] j) (![o, x] j) = 0 := by
      rw [Fin.sum_univ_two]
      show sum_eq_lem_32 L 1 o + sum_eq_lem_32 L (-J o) x = 0
      rw [matrix_eq_zero_lem_168 o]
      simp only [sum_eq_lem_32, neg_smul, add_neg_cancel]
    have h1 := (hF.core_arithmetic_eq_lem_5192 L K L' K' b ι g 2 ![1, -J o] ![o, x] hK.1).1 h0
    rw [Fin.sum_univ_two] at h1
    change sum_eq_lem_32 L' (ι 1) (ι ∘ o) + sum_eq_lem_32 L' (ι (-J o)) (ι ∘ x) = 0 at h1
    simp only [sum_eq_lem_32, map_one, one_smul, map_neg, neg_smul, Function.comp_apply, add_neg_eq_zero] at h1
    exact h1
  let S := O'.toSubring
  set V : Set (Ω[K'⁄L']) := (fun y => KaehlerDifferential.D L' K' (ι y)) '' O
  have h_le_hyp_866 (z : K') (hz : z ∈ R) : KaehlerDifferential.D L' K' z ∈ Submodule.span S V := by
    rw [hR] at hz
    induction hz using Subring.closure_induction with
    | mem z hz =>
      rcases hz with ⟨y, hy, rfl⟩ | ⟨l, rfl⟩
      · exact Submodule.subset_span ⟨y, hy, rfl⟩
      · rw [Derivation.map_algebraMap]
        exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | one => rw [Derivation.map_one_eq_zero]; exact Submodule.zero_mem _
    | add z₁ z₂ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | neg z _ h => rw [map_neg]; exact Submodule.neg_mem _ h
    | mul z₁ z₂ hz₁ hz₂ h₁ h₂ =>
      rw [Derivation.leibniz]
      exact Submodule.add_mem _ (Submodule.smul_mem _ (⟨z₁, h_le_hyp_3838 (hR ▸ hz₁)⟩ : S) h₂)
        (Submodule.smul_mem _ (⟨z₂, h_le_hyp_3838 (hR ▸ hz₂)⟩ : S) h₁)
  have h_submodule_mem_hyp_78 (y : K') (hy : y ∈ O') : KaehlerDifferential.D L' K' y ∈ Submodule.span S V := by
    obtain ⟨r, s, hr, hs, hs0, hsi, core_arithmetic_eq_lem_9086⟩ := hQ K K' O O' halg hcomap y hy
    have hlb := (KaehlerDifferential.D L' K').leibniz y s
    rw [core_arithmetic_eq_lem_9086] at hlb
    have hy' : KaehlerDifferential.D L' K' y =
        s⁻¹ • (KaehlerDifferential.D L' K' r - y • KaehlerDifferential.D L' K' s) := by
      rw [hlb, add_sub_cancel_left, inv_smul_smul₀ hs0]
    rw [hy']
    exact Submodule.smul_mem _ (⟨s⁻¹, hsi⟩ : S) (Submodule.sub_mem _ (h_le_hyp_866 r (hI L K L' K' b O hK hc r hr))
      (Submodule.smul_mem _ (⟨y, hy⟩ : S) (h_le_hyp_866 s (hI L K L' K' b O hK hc s hs))))
  set complex_analytic_eq_lem_98 : Set (⋀[K']^g Ω[K'⁄L']) :=
    Set.range fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : Ω[K'⁄L'])
  have h_exists_hyp_166 (j : Fin n) :
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (f j i)) ∈ Submodule.span S complex_analytic_eq_lem_98 :=
    submodule_mem_lem_232 S (fun _ _ => rfl) (fun _ _ => rfl) V _ fun i => h_submodule_mem_hyp_78 _ ((hmem j).2 i)
  let CoreArithmeticNs3170 : K' → Prop := fun z => z = 0 ∨ ∃ o : Fin g → K, (∀ i, o i ∈ h_step_hyp_54108) ∧ J o ≠ 0 ∧ z * (ι (J o))⁻¹ ∈ O'
  have h_step_hyp_55074 (e) (he : e ∈ Submodule.span S complex_analytic_eq_lem_98) : ∃ z, e = z • h_step_hyp_41136 ∧ CoreArithmeticNs3170 z := by
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨u, rfl⟩ := he
      choose o ho finrank_le_lem_38 using fun i => (u i).2
      have hu : (fun i => ((u i : V) : Ω[K'⁄L'])) = fun i => KaehlerDifferential.D L' K' (ι (o i)) :=
        funext fun i => (finrank_le_lem_38 i).symm
      refine ⟨ι (J o), ?_, ?_⟩
      · show exteriorPower.ιMulti K' g (fun i => ((u i : V) : Ω[K'⁄L'])) = _
        rw [hu, hJ']
      by_cases h0 : J o = 0
      · left
        rw [h0, map_zero]
      · right
        refine ⟨o, ho, h0, ?_⟩
        rw [mul_inv_cancel₀ ((map_ne_zero ι).mpr h0)]
        exact O'.one_mem
    | zero => exact ⟨0, (zero_smul _ _).symm, Or.inl rfl⟩
    | add e₁ e₂ _ _ h₁ h₂ =>
      obtain ⟨z₁, rfl, g₁⟩ := h₁
      obtain ⟨z₂, rfl, g₂⟩ := h₂
      refine ⟨z₁ + z₂, (add_smul _ _ _).symm, ?_⟩
      rcases g₁ with rfl | ⟨o₁, ho₁, hJ₁, hz₁⟩
      · simpa using g₂
      rcases g₂ with rfl | ⟨o₂, ho₂, h_le_hyp_5118, hz₂⟩
      · rw [add_zero]
        exact Or.inr ⟨o₁, ho₁, hJ₁, hz₁⟩
      right
      have h_step_hyp_54542 : ι (J o₁) ≠ 0 := (map_ne_zero ι).mpr hJ₁
      have h_step_hyp_30026 : ι (J o₂) ≠ 0 := (map_ne_zero ι).mpr h_le_hyp_5118
      rcases O.mem_or_inv_mem (J o₂ / J o₁) with h | h
      · refine ⟨o₁, ho₁, hJ₁, ?_⟩
        have hq : ι (J o₂ / J o₁) ∈ O' := (h_iff_hyp_70 _).mpr h
        have he : (z₁ + z₂) * (ι (J o₁))⁻¹ = z₁ * (ι (J o₁))⁻¹ + z₂ * (ι (J o₂))⁻¹ * ι (J o₂ / J o₁) := by
          rw [map_div₀]
          field_simp
        rw [he]
        exact add_mem hz₁ (mul_mem hz₂ hq)
      · refine ⟨o₂, ho₂, h_le_hyp_5118, ?_⟩
        have hq : ι (J o₁ / J o₂) ∈ O' := (h_iff_hyp_70 _).mpr (by rw [inv_div] at h; exact h)
        have he : (z₁ + z₂) * (ι (J o₂))⁻¹ = z₁ * (ι (J o₁))⁻¹ * ι (J o₁ / J o₂) + z₂ * (ι (J o₂))⁻¹ := by
          rw [map_div₀]
          field_simp
        rw [he]
        exact add_mem (mul_mem hz₁ hq) hz₂
    | smul s e _ h =>
      obtain ⟨z, rfl, hz⟩ := h
      refine ⟨(s : K') * z, ?_, ?_⟩
      · show (s : K') • (z • h_step_hyp_41136) = _
        rw [smul_smul]
      rcases hz with rfl | ⟨o, ho, h_step_hyp_126, h_coeff_ne_hyp⟩
      · left
        rw [mul_zero]
      · right
        refine ⟨o, ho, h_step_hyp_126, ?_⟩
        rw [mul_assoc]
        exact mul_mem s.2 h_coeff_ne_hyp
  have h_sum_eq_hyp_24 : (∑ j, A j • exteriorPower.ιMulti K' g fun i => KaehlerDifferential.D L' K' (f j i)) ∈
      Submodule.span S complex_analytic_eq_lem_98 :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (⟨A j, (hmem j).1⟩ : S) (h_exists_hyp_166 j)
  obtain ⟨z, hz, h_ne_zero_hyp_186⟩ := h_step_hyp_55074 _ h_sum_eq_hyp_24
  rw [← heq] at hz
  have hφ : algebraMap L' K' c * ι (m.coeff : K) = z := by
    apply smul_left_injective K' h_ne_zero_hyp_148
    simp only
    rw [← hz, AbelianHeightsNs168.primeSpectrumCoeffDef, smul_smul]
  have hc' : algebraMap L' K' c ≠ 0 := (map_ne_zero _).mpr hc0
  have h_step_hyp_21172 : z ≠ 0 := by
    rw [← hφ]
    exact mul_ne_zero hc' ((map_ne_zero _).mpr (by exact_mod_cast m.coeff_ne_zero))
  obtain ⟨o, ho, h_step_hyp_126, h_coeff_ne_hyp⟩ := h_ne_zero_hyp_186.resolve_left h_step_hyp_21172
  have h_step_hyp_30882 : ι (J o) ≠ 0 := (map_ne_zero ι).mpr h_step_hyp_126
  have hq : (m.coeff : K) / J o ∈ h_step_hyp_54108 := by
    rw [← h_iff_hyp_70, map_div₀]
    have he : ι (m.coeff : K) / ι (J o) = algebraMap L' K' c⁻¹ * (z * (ι (J o))⁻¹) := by
      rw [← hφ, map_inv₀]
      field_simp
    rw [he]
    exact mul_mem (hL' _) h_coeff_ne_hyp
  refine ⟨1, fun _ => (m.coeff : K) / J o, fun _ => o, fun _ => ⟨hq, ho⟩, ?_⟩
  have h1 := matrix_eq_zero_lem_168 o
  simp only [sum_eq_lem_32, one_smul] at h1
  rw [Fin.sum_univ_one, h1, smul_smul, div_mul_cancel₀ _ h_step_hyp_126, AbelianHeightsNs168.primeSpectrumCoeffDef]
  simp [hx]

public theorem schemes_curves_eq_lem_1402 : IsCoeffMemPred2 :=
  schemes_curves_prop_lem_726 core_arithmetic_eq_lem_7838 artin_galois_eq_lem_740 core_arithmetic_mem_lem_802

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.CoreArithmeticNs2468
