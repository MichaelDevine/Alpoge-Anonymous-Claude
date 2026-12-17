module
public import Proofs.NumberField.NumberFieldKaehlerRingHom
public import Proofs.IntermediateField.IntermediateFieldNumberFieldLinearMapMem
public import Proofs.NumberField.NumberFieldPolyRingHom3
public import Proofs.IntermediateField.IntermediateFieldPolyRingHomMem
public import Proofs.Valuation.ValuationPolyAlgHom2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4218
open NumberField AuxNs4886 Dual

namespace AuxNs4317

variable {K' : Type} [Field K'] {M : Type} [AddCommGroup M] [Module K' M]

theorem submodule_mem_of_subring_lem_2 {g : ℕ} (S : Subring K')
    (hM : ∀ (s : S) (x : M), s • x = (s : K') • x) (hE : ∀ (s : S) (e : ⋀[K']^g M), s • e = (s : K') • e)
    (V : Set M) (v : Fin g → M) (aux_sym_6589 : ∀ i, v i ∈ Submodule.span S V) :
    exteriorPower.ιMulti K' g v ∈
      Submodule.span S (Set.range fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : M)) := by
  classical
  choose n c u hcu using fun i => Submodule.mem_span_set'.mp (aux_sym_6589 i)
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
  have aux_sym_2955 := (exteriorPower.ιMulti K' g (M := M)).toMultilinearMap.map_smul_univ
    (fun i => ((c i (r i) : S) : K')) (fun i => ((u i (r i) : V) : M))
  simp only [AlternatingMap.coe_multilinearMap] at aux_sym_2955
  rw [aux_sym_2955]
  have hmem : (∏ i, ((c i (r i) : S) : K')) ∈ S := prod_mem fun i _ => (c i (r i)).2
  rw [show (∏ i, ((c i (r i) : S) : K')) = ((⟨_, hmem⟩ : S) : K') from rfl, ← hE]
  exact Submodule.smul_mem _ (⟨_, hmem⟩ : S) (Submodule.subset_span (Set.mem_range_self
    (f := fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : M)) fun i => u i (r i)))

end AuxNs4317

open AuxNs4317 in
theorem aux_lem_15114 (hD : auxDef_8339) (hI : AuxNs3866) (hQ : AuxNs1292) :
    algHomSubalgebraCoeffDef_2 := by
  classical
  intro hF L K F _ _ _ _ _ _ a ψ aux_sym_446 g m h_step_47882 hcov hO hc
  let O : ValuationSubring K := { h_step_47882.toSubring with mem_or_inv_mem' := hO.1 }
  obtain ⟨L', K', _, _, _, _, _, b, O', c, n, A, f, hK, halg, hcomap, hL', hc0, hmem, heq⟩ :=
    hD hF L K F a ψ aux_sym_446 g m O hcov hc
  set ι := algebraMap K K'
  have h_step_39841 (y : K) : ι y ∈ O' ↔ y ∈ h_step_47882 := by
    rw [← ValuationSubring.mem_comap, hcomap]
    rfl
  set R := Subring.closure (ι '' O ∪ Set.range (algebraMap L' K')) with hR
  have h_step_13985 : R ≤ O'.toSubring := by
    refine Subring.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨y, hy, rfl⟩
      exact (h_step_39841 y).mpr hy
    · rintro _ ⟨l, rfl⟩
      exact hL' l
  set x : Fin g → K := fun j => (m.coord j : K) with hx
  have hxb : AuxNs146 L x := ((hF.aux_sym_6498 L K g).1 m).1
  have h_step_16346 : AuxNs146 L' (ι ∘ x) := AuxNs5233.alg_hom_lem_125 hK hxb
  obtain ⟨hrep, -, -⟩ := (hF.aux_sym_7109 L K g x).2.2 hxb
  choose J aux_sym_5952 using fun o : Fin g → K => (hrep (aux_sym_198 L 1 o)).exists
  obtain ⟨h_step_30158, -, -⟩ := (hF.aux_sym_7109 L' K' g (ι ∘ x)).2.2 h_step_16346
  set h_step_36316 := exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (ι (x j)) with h_step_46737
  have h_step_4597 : h_step_36316 ≠ 0 := by
    have := ((hF.aux_sym_7109 L' K' g (ι ∘ x)).2.1).mp h_step_16346.1
    simpa [aux_sym_198, h_step_46737] using this
  have hJ' (o : Fin g → K) :
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (ι (o i))) = ι (J o) • h_step_36316 := by
    have h0 : ∑ j, aux_sym_198 L (![1, -J o] j) (![o, x] j) = 0 := by
      rw [Fin.sum_univ_two]
      show aux_sym_198 L 1 o + aux_sym_198 L (-J o) x = 0
      rw [aux_sym_5952 o]
      simp only [aux_sym_198, neg_smul, add_neg_cancel]
    have h1 := (hF.aux_sym_2426 L K L' K' b ι g 2 ![1, -J o] ![o, x] hK.1).1 h0
    rw [Fin.sum_univ_two] at h1
    change aux_sym_198 L' (ι 1) (ι ∘ o) + aux_sym_198 L' (ι (-J o)) (ι ∘ x) = 0 at h1
    simp only [aux_sym_198, map_one, one_smul, map_neg, neg_smul, Function.comp_apply, add_neg_eq_zero] at h1
    exact h1
  let S := O'.toSubring
  set V : Set (Ω[K'⁄L']) := (fun y => KaehlerDifferential.D L' K' (ι y)) '' O
  have h_step_3064 (z : K') (hz : z ∈ R) : KaehlerDifferential.D L' K' z ∈ Submodule.span S V := by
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
      exact Submodule.add_mem _ (Submodule.smul_mem _ (⟨z₁, h_step_13985 (hR ▸ hz₁)⟩ : S) h₂)
        (Submodule.smul_mem _ (⟨z₂, h_step_13985 (hR ▸ hz₂)⟩ : S) h₁)
  have h_step_54628 (y : K') (hy : y ∈ O') : KaehlerDifferential.D L' K' y ∈ Submodule.span S V := by
    obtain ⟨r, s, hr, hs, hs0, hsi, aux_sym_3988⟩ := hQ K K' O O' halg hcomap y hy
    have hlb := (KaehlerDifferential.D L' K').leibniz y s
    rw [aux_sym_3988] at hlb
    have hy' : KaehlerDifferential.D L' K' y =
        s⁻¹ • (KaehlerDifferential.D L' K' r - y • KaehlerDifferential.D L' K' s) := by
      rw [hlb, add_sub_cancel_left, inv_smul_smul₀ hs0]
    rw [hy']
    exact Submodule.smul_mem _ (⟨s⁻¹, hsi⟩ : S) (Submodule.sub_mem _ (h_step_3064 r (hI L K L' K' b O hK hc r hr))
      (Submodule.smul_mem _ (⟨y, hy⟩ : S) (h_step_3064 s (hI L K L' K' b O hK hc s hs))))
  set aux_sym_1281 : Set (⋀[K']^g Ω[K'⁄L']) :=
    Set.range fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : Ω[K'⁄L'])
  have h_step_18723 (j : Fin n) :
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (f j i)) ∈ Submodule.span S aux_sym_1281 :=
    submodule_mem_of_subring_lem_2 S (fun _ _ => rfl) (fun _ _ => rfl) V _ fun i => h_step_54628 _ ((hmem j).2 i)
  let aux_sym_8606 : K' → Prop := fun z => z = 0 ∨ ∃ o : Fin g → K, (∀ i, o i ∈ h_step_47882) ∧ J o ≠ 0 ∧ z * (ι (J o))⁻¹ ∈ O'
  have h_step_48755 (e) (he : e ∈ Submodule.span S aux_sym_1281) : ∃ z, e = z • h_step_36316 ∧ aux_sym_8606 z := by
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨u, rfl⟩ := he
      choose o ho aux_sym_1189 using fun i => (u i).2
      have hu : (fun i => ((u i : V) : Ω[K'⁄L'])) = fun i => KaehlerDifferential.D L' K' (ι (o i)) :=
        funext fun i => (aux_sym_1189 i).symm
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
      rcases g₂ with rfl | ⟨o₂, ho₂, h_step_18401, hz₂⟩
      · rw [add_zero]
        exact Or.inr ⟨o₁, ho₁, hJ₁, hz₁⟩
      right
      have h_step_48303 : ι (J o₁) ≠ 0 := (map_ne_zero ι).mpr hJ₁
      have h_step_26512 : ι (J o₂) ≠ 0 := (map_ne_zero ι).mpr h_step_18401
      rcases O.mem_or_inv_mem (J o₂ / J o₁) with h | h
      · refine ⟨o₁, ho₁, hJ₁, ?_⟩
        have hq : ι (J o₂ / J o₁) ∈ O' := (h_step_39841 _).mpr h
        have he : (z₁ + z₂) * (ι (J o₁))⁻¹ = z₁ * (ι (J o₁))⁻¹ + z₂ * (ι (J o₂))⁻¹ * ι (J o₂ / J o₁) := by
          rw [map_div₀]
          field_simp
        rw [he]
        exact add_mem hz₁ (mul_mem hz₂ hq)
      · refine ⟨o₂, ho₂, h_step_18401, ?_⟩
        have hq : ι (J o₁ / J o₂) ∈ O' := (h_step_39841 _).mpr (by rw [inv_div] at h; exact h)
        have he : (z₁ + z₂) * (ι (J o₂))⁻¹ = z₁ * (ι (J o₁))⁻¹ * ι (J o₁ / J o₂) + z₂ * (ι (J o₂))⁻¹ := by
          rw [map_div₀]
          field_simp
        rw [he]
        exact add_mem (mul_mem hz₁ hq) hz₂
    | smul s e _ h =>
      obtain ⟨z, rfl, hz⟩ := h
      refine ⟨(s : K') * z, ?_, ?_⟩
      · show (s : K') • (z • h_step_36316) = _
        rw [smul_smul]
      rcases hz with rfl | ⟨o, ho, h_step_97, h_step_49849⟩
      · left
        rw [mul_zero]
      · right
        refine ⟨o, ho, h_step_97, ?_⟩
        rw [mul_assoc]
        exact mul_mem s.2 h_step_49849
  have h_step_31584 : (∑ j, A j • exteriorPower.ιMulti K' g fun i => KaehlerDifferential.D L' K' (f j i)) ∈
      Submodule.span S aux_sym_1281 :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (⟨A j, (hmem j).1⟩ : S) (h_step_18723 j)
  obtain ⟨z, hz, h_step_5611⟩ := h_step_48755 _ h_step_31584
  rw [← heq] at hz
  have hφ : algebraMap L' K' c * ι (m.coeff : K) = z := by
    apply smul_left_injective K' h_step_4597
    simp only
    rw [← hz, AuxNs1953.kaehlerAlgHomCoeffDef, smul_smul]
  have hc' : algebraMap L' K' c ≠ 0 := (map_ne_zero _).mpr hc0
  have h_step_18726 : z ≠ 0 := by
    rw [← hφ]
    exact mul_ne_zero hc' ((map_ne_zero _).mpr (by exact_mod_cast m.coeff_ne_zero))
  obtain ⟨o, ho, h_step_97, h_step_49849⟩ := h_step_5611.resolve_left h_step_18726
  have h_step_27258 : ι (J o) ≠ 0 := (map_ne_zero ι).mpr h_step_97
  have hq : (m.coeff : K) / J o ∈ h_step_47882 := by
    rw [← h_step_39841, map_div₀]
    have he : ι (m.coeff : K) / ι (J o) = algebraMap L' K' c⁻¹ * (z * (ι (J o))⁻¹) := by
      rw [← hφ, map_inv₀]
      field_simp
    rw [he]
    exact mul_mem (hL' _) h_step_49849
  refine ⟨1, fun _ => (m.coeff : K) / J o, fun _ => o, fun _ => ⟨hq, ho⟩, ?_⟩
  have h1 := aux_sym_5952 o
  simp only [aux_sym_198, one_smul] at h1
  rw [Fin.sum_univ_one, h1, smul_smul, div_mul_cancel₀ _ h_step_97, AuxNs1953.kaehlerAlgHomCoeffDef]
  simp [hx]

public theorem aux_lem_11477 : algHomSubalgebraCoeffDef_2 :=
  aux_lem_15114 aux_lem_10090 aux_lem_2563 aux_lem_20662

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4218
