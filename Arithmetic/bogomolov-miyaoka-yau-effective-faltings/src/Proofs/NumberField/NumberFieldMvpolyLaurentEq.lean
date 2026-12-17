import Proofs.General.AuxLemmas912
import Proofs.NumberField.NumberFieldMvpolyLaurent
import Proofs.PowerSeries.PowerSeriesLaurentLinearMap
import Proofs.MvPolynomial.MvpolyPolyLaurent9
import Proofs.NumberField.NumberFieldPlaceMvpolyEq26

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513
open AuxNs3968 AuxNs3968.AuxNs204 NumberFieldMvpolyNs10 PowerSeriesLaurentNs3 MvpolyPolyNs46 NumberFieldPlaceNs30

private theorem ring_hom_eq_of_laurent_lem_2 {F : Type} [Field F] (y : F⸨X⸩) : y.map (RingHom.id F) = y := by
  ext n
  rfl

private theorem of_laurent_lem_10 {E : Type} [Field E] {k : ℕ} {y : E⸨X⸩} (ho : y.order = -(k : ℤ))
    (hl : y.leadingCoeff = 1) : AuxNs2916 k y := by
  have hy : y ≠ 0 := by
    intro h
    simp [h] at hl
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rwa [ho])⟩
  rw [← ho, ← hl, HahnSeries.leadingCoeff_eq]

theorem aux_lem_9490 : auxDef_857 := by
  intro cells aux_sym_1831 position aux_sym_430 aux_sym_1488 aux_sym_2370 aux_sym_2005 δ Δ hδ hΔ F _ _ G x hG aux_sym_4595 hx hx0
  obtain ⟨G₀, X₀, X, ρ, l, hpos, hX, hl, h_step_43164, hreg⟩ :=
    laurent_ring_hom_ne_zero_of_eval_lem aux_sym_1831 position G x hG aux_sym_4595 hx hx0
  have h_step_36672 : aux_decl_46 X = aux_decl_46 X₀ := by
    simpa only [ring_hom_eq_of_laurent_lem_2] using (hreg F (RingHom.id F)).1
  have hA : IsPointedCurve2 (aux_sym_2928 δ) (aux_decl_46 X) := by
    rw [h_step_36672]
    exact of_laurent_lem_3 cells aux_sym_1831 aux_sym_430 aux_sym_1488 aux_sym_2370 hδ hpos
  have hg : 0 < aux_sym_2928 δ := Nat.choose_pos (by omega)
  refine ⟨X, ρ, hX, hA, fun w a hw ha h_step_43520 => of_number_field_place_lem_22 aux_sym_1831 position aux_sym_2005
    (fun h => ring_hom_eq_of_laurent_local_ring_lem aux_sym_1831 aux_sym_430 aux_sym_1488 h) hδ hΔ hG aux_sym_4595 hx hx0 hX w a hw ha h_step_43520, ?_⟩
  intro E _ _ v ι μ hι
  set φ : F →+* E := algebraMap F E with hφ
  obtain ⟨C, h_step_31245, hCe, h_step_2826⟩ := (cells.aux_sym_10313.aux_sym_9094 F (aux_sym_2928 δ) (aux_decl_46 X)).1 hA.2.1 hA.2.2
  obtain ⟨μ', Φ, hμ', hΦ, h_step_26292⟩ := laurent_alg_hom_eq_of_subalgebra_lem cells C h_step_31245 hCe h_step_2826 v ι μ hι
  set h_step_3496 : Fin 3 → E⸨X⸩ := fun i => (X i).map φ with hXE
  have h_step_29401 : laurentDef_15 (map φ G) (φ ∘ x) h_step_3496 (ρ.map φ) := ((aux_sym_1831 δ F G hG).2 x X ρ hX).2.1 E φ
  obtain ⟨h_step_34322, ρ', h_step_19577, h_step_39170⟩ := ((aux_sym_1831 δ E (map φ G) (hG.map φ)).2 (φ ∘ x) h_step_3496 (ρ.map φ) h_step_29401).2.2.1 μ' Φ hΦ
  obtain ⟨D, h_step_38058, -, h_step_21353⟩ := ring_hom_eq_of_laurent_local_ring_lem aux_sym_1831 aux_sym_430 aux_sym_1488 hpos
  have hDF : D.ring = aux_decl_46 X₀ := by
    have h_step_21528 : D.map (RingHom.id F) = D := by
      cases D
      simp only [AuxStruct209.map, ring_hom_eq_of_laurent_lem_2]
    simpa only [h_step_21528, ring_hom_eq_of_laurent_lem_2] using h_step_21353 F (RingHom.id F)
  have h_step_55815 : aux_decl_46 h_step_3496 = aux_decl_46 (fun i => (X₀ i).map φ) := (hreg E φ).1
  have hDE : (D.map φ).ring = aux_decl_46 h_step_3496 := by rw [h_step_55815, h_step_21353 E φ]
  have hmem : ∀ f ∈ aux_decl_46 X, f.map φ ∈ aux_decl_46 h_step_3496 := by
    intro f hf
    rw [← hDE]
    exact ((cells.aux_sym_10313.aux_sym_9134 F (aux_sym_2928 δ) D h_step_38058).2.2.2.2.2.1 E φ).2.2.2.1 f (by rwa [hDF, ← h_step_36672])
  have h_step_26873 : ∀ y ∈ Submodule.span E (Set.range ι), y ∈ aux_decl_46 (Φ ∘ h_step_3496) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f, rfl⟩ := h
      rw [h_step_26292 f, ← h_step_34322]
      exact Subalgebra.mem_map.2 ⟨_, hmem f.1 f.2, rfl⟩
    | zero => exact Subalgebra.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Subalgebra.add_mem _ h₁ h₂
    | smul a _ _ h =>
      exact mem_of_laurent_subalgebra_lem_7 _ a h
  have hk : ∀ k ∈ Set.Icc (2 * aux_sym_2928 δ) (4 * aux_sym_2928 δ), ∃ y ∈ aux_decl_46 (Φ ∘ h_step_3496), AuxNs2916 k y ∧
      AuxNs381 {w | v w ≤ 1} y := by
    intro k hk
    obtain ⟨y, hy, ho, hl, aux_sym_6589⟩ := hι.2.2 k hk
    exact ⟨y, h_step_26873 y hy, of_laurent_lem_10 ho hl, aux_sym_6589⟩
  obtain ⟨y, hyr, h_step_50446, hyv⟩ := hk (2 * aux_sym_2928 δ) ⟨le_rfl, by omega⟩
  obtain ⟨z, hzr, h_step_9658, aux_sym_6080⟩ := hk (2 * aux_sym_2928 δ + 1) ⟨by omega, by omega⟩
  obtain ⟨C', h_step_23189, -, h_step_49478⟩ := (cells.aux_sym_8896 E (aux_sym_2928 δ) (D.map φ)
    μ' (((cells.aux_sym_10313.aux_sym_9134 F (aux_sym_2928 δ) D h_step_38058).2.2.2.2.2.1 E φ).1)).2.1 Φ hΦ
  have h_step_13728 : C'.ring = aux_decl_46 (Φ ∘ h_step_3496) := by rw [← h_step_49478.2, hDE, h_step_34322]
  have h_step_30622 := of_laurent_ring_hom_lem_6 aux_sym_1831 hpos φ
  obtain ⟨c, hc0, hc⟩ := (aux_sym_1488 δ E _ _ h_step_30622).2
  have h_step_31711 : ∀ j, Φ c * (Φ ∘ h_step_3496) j ∈ aux_decl_46 (Φ ∘ h_step_3496) := by
    intro j
    have h₁ := (hreg E φ).2 c hc j
    rw [← h_step_55815] at h₁
    rw [Function.comp_apply, ← map_mul, ← h_step_34322]
    exact Subalgebra.mem_map.2 ⟨_, h₁, rfl⟩
  have h_step_3645 : ∑ i, φ (l i) * (φ ∘ x) i = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_sum, hl, map_zero]
  have h_step_6259 : ∑ i, φ (l i) • (Φ ∘ h_step_3496) i ≠ 0 := by
    have h₁ : ∑ i, φ (l i) • h_step_3496 i = (∑ i, l i • X i).map φ := by
      ext n
      simp [hXE, Fin.sum_univ_three, map_add, map_mul]
    have h₂ : ∑ i, φ (l i) • (Φ ∘ h_step_3496) i = Φ (∑ i, φ (l i) • h_step_3496 i) := by
      simp only [Function.comp_apply, map_sum, eq_of_laurent_alg_hom_lem_27]
    rw [h₂, h₁]
    intro h
    apply h_step_43164
    have h' : (∑ i, l i • X i).map φ = 0 := (map_eq_zero_iff Φ Φ.injective).1 h
    ext n
    have h₃ : φ (∑ i, l i * (X i).coeff n) = 0 := by
      simpa [map_sum, map_mul] using congrArg (fun s => s.coeff n) h'
    simpa using (map_eq_zero φ).1 h₃
  obtain ⟨c', n, H, H', hc', h_step_44048, hH, h_step_47210, aux_sym_8036, heq⟩ := laurent_aeval_ne_zero_of_sum_lem cells hg h_step_19577 C'
    h_step_23189 h_step_13728 (fun i => φ (l i)) h_step_3645 h_step_6259 (Φ c) ((map_ne_zero_iff Φ Φ.injective).2 hc0) h_step_31711 y z hyr hzr h_step_50446 h_step_9658
  refine ⟨Φ ∘ h_step_3496, ρ', c', y, z, n, H, H', h_step_19577, ?_, h_step_50446, h_step_9658, hyv, aux_sym_6080, hc', h_step_44048, hH, h_step_47210, aux_sym_8036, heq⟩
  rw [h_step_39170, hμ']
  rfl

end aux_sym_5167.aux_sym_7962.AuxNs1513
