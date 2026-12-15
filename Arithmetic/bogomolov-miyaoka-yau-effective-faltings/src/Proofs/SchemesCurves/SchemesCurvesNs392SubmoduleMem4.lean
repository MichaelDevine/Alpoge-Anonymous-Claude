import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct166

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs392
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct

variable {E K : Type} [Field E] [Field K] [Algebra E K]

lemma submodule_mem_lem_4 (h_mem_hyp_1504 : ValAbsStruct8) (A : Subalgebra E K) (hA : ArtinGaloisStruct650 A) (δ : K → K) (m : ℕ) (φ : K)
    (H : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → ∃ a ∈ A, δ a ≠ 0 ∧ φ * ((δ a) ^ m)⁻¹ ∈ W) :
    φ ∈ Submodule.span A (Set.range fun a : A => δ a ^ m) := by
  have := hA.val_fld_3698
  have := hA.fraction
  set M := Submodule.span A (Set.range fun a : A => δ a ^ m) with hM
  let I : Ideal A := M.comap (LinearMap.toSpanSingleton A K φ)
  have hI : ∀ x : A, x ∈ I ↔ x • φ ∈ M := fun x => Iff.rfl
  have hw : ∀ (a : K) (ha : a ∈ A) (x : A), x • δ a ^ m ∈ M := fun a ha x =>
    M.smul_mem x (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
  have supp_deg_mem_lem : ∀ (x : A) (y : K), x • y = (x : K) * y := fun x y => rfl
  suffices h1 : (1 : A) ∈ I by simpa using (hI 1).1 h1
  by_contra coeff_ne_zero_of_val_lem
  have h_step_hyp_28050 : I ≠ ⊤ := fun h => coeff_ne_zero_of_val_lem (h ▸ Submodule.mem_top)
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal I h_step_hyp_28050
  obtain ⟨a0, ha0, h_le_hyp_2186, -⟩ := H ⊤ (fun _ _ => trivial)
  have hw0 : δ a0 ^ m ≠ 0 := pow_ne_zero _ h_le_hyp_2186
  obtain ⟨y, s, h_step_hyp_12206, hs⟩ := IsFractionRing.div_surjective (A := A) (φ * (δ a0 ^ m)⁻¹)
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero h_step_hyp_12206
  have hsK : (s : K) ≠ 0 := by
    intro h; apply hs0; exact Subtype.ext h
  have h_step_hyp_59778 : s ∈ I := by
    rw [hI, supp_deg_mem_lem]
    have : (s : K) * φ = (y : K) * δ a0 ^ m := by
      have e : algebraMap A K y / algebraMap A K s = φ * (δ a0 ^ m)⁻¹ := hs
      have e2 : (algebraMap A K y : K) = y := rfl
      have matrix_linear_eq_lem_9940 : (algebraMap A K s : K) = s := rfl
      rw [e2, matrix_linear_eq_lem_9940] at e
      field_simp at e
      linear_combination -e
    rw [this, ← supp_deg_mem_lem]
    exact hw _ ha0 y
  have h_step_hyp_60104 : 𝔪 ≠ ⊥ := by
    intro h; rw [h] at hle; exact hs0 ((Submodule.mem_bot A).1 (hle h_step_hyp_59778))
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨𝔪, hmax.isPrime, h_step_hyp_60104⟩
  let W := (v.valuation K).valuationSubring
  have h_le_hyp_7178 : (A : Set K) ⊆ W := by
    intro x hx
    show x ∈ (v.valuation K).valuationSubring
    rw [Valuation.mem_valuationSubring_iff]
    exact v.valuation_le_one ⟨x, hx⟩
  obtain ⟨a, ha, hda, hW⟩ := H W h_le_hyp_7178
  obtain ⟨s', h_step_hyp_4206, h_le_hyp_8820, h_step_hyp_56778⟩ := ((h_mem_hyp_1504 K A.toSubring hA.val_fld_3698 hA.fraction).2.2 W h_le_hyp_7178).1 _ hW
  have h_mem_hyp_2304 : (⟨s', h_step_hyp_4206⟩ : A) ∈ I := by
    rw [hI, supp_deg_mem_lem]
    have : s' * φ = (s' * (φ * (δ a ^ m)⁻¹)) * δ a ^ m := by
      field_simp
    rw [show ((⟨s', h_step_hyp_4206⟩ : A) : K) = s' from rfl, this]
    exact hw _ ha ⟨_, h_step_hyp_56778⟩
  have hmem : (⟨s', h_step_hyp_4206⟩ : A) ∈ v.asIdeal := hle h_mem_hyp_2304
  have hlt : v.valuation K s' < 1 := (v.valuation_lt_one_iff_mem ⟨s', h_step_hyp_4206⟩).2 hmem
  have h_mem_hyp_948 : s' ∈ W := h_le_hyp_7178 h_step_hyp_4206
  have hunit : IsUnit (⟨s', h_mem_hyp_948⟩ : W) := (W.valuation_eq_one_iff ⟨s', h_mem_hyp_948⟩).2 h_le_hyp_8820
  have h_mvpoly_poly_ne_zero_hyp_22 : s' ≠ 0 := by
    intro h; rw [h, map_zero] at h_le_hyp_8820; exact zero_ne_one h_le_hyp_8820
  have hinv : s'⁻¹ ∈ W := by
    obtain ⟨u, hu⟩ := hunit
    have : ((u⁻¹ : Wˣ) : W) * (⟨s', h_mem_hyp_948⟩ : W) = 1 := by rw [← hu]; exact u.inv_mul
    have e : (((u⁻¹ : Wˣ) : W) : K) = s'⁻¹ := by
      have h3 : (((u⁻¹ : Wˣ) : W) : K) * s' = 1 := congrArg (fun x : W => (x : K)) this
      exact eq_inv_of_mul_eq_one_left h3
    rw [← e]; exact ((u⁻¹ : Wˣ) : W).2
  have h_val_hyp_138 : v.valuation K s'⁻¹ ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 hinv
  have : v.valuation K s' * v.valuation K s'⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h_mvpoly_poly_ne_zero_hyp_22, map_one]
  have h2 : v.valuation K s' * v.valuation K s'⁻¹ < 1 :=
    lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left h_val_hyp_138 (zero_le : 0 ≤ v.valuation K s')) hlt
  exact (ne_of_lt h2) this

lemma schemes_curves_eq_lem_836 (m : ℕ) (c : K) (ω : Ω[K⁄E]) : power_2 E m (c • ω) = c ^ m • power_2 E m ω := by
  unfold power_2
  rw [(PiTensorProduct.tprod K).map_smul_univ (fun _ => c) (fun _ => ω), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs392
