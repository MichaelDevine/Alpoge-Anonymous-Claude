import Proofs.Scheme.MeasureIntegralSchemeDefs

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs2757
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory AuxNs2369
open scoped ENNReal NNReal TensorProduct

variable {E K : Type} [Field E] [Field K] [Algebra E K]

lemma aux_sym_143 (h_step_18509 : subringDef_28) (A : Subalgebra E K) (hA : SubalgebraStruct2 A) (δ : K → K) (m : ℕ) (φ : K)
    (H : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → ∃ a ∈ A, δ a ≠ 0 ∧ φ * ((δ a) ^ m)⁻¹ ∈ W) :
    φ ∈ Submodule.span A (Set.range fun a : A => δ a ^ m) := by
  have := hA.fld_1644
  have := hA.fraction
  set M := Submodule.span A (Set.range fun a : A => δ a ^ m) with hM
  let I : Ideal A := M.comap (LinearMap.toSpanSingleton A K φ)
  have hI : ∀ x : A, x ∈ I ↔ x • φ ∈ M := fun x => Iff.rfl
  have hw : ∀ (a : K) (ha : a ∈ A) (x : A), x • δ a ^ m ∈ M := fun a ha x =>
    M.smul_mem x (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
  have aux_sym_2955 : ∀ (x : A) (y : K), x • y = (x : K) * y := fun x y => rfl
  suffices h1 : (1 : A) ∈ I by simpa using (hI 1).1 h1
  by_contra aux_sym_8036
  have h_step_24796 : I ≠ ⊤ := fun h => aux_sym_8036 (h ▸ Submodule.mem_top)
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal I h_step_24796
  obtain ⟨a0, ha0, h_step_8022, -⟩ := H ⊤ (fun _ _ => trivial)
  have hw0 : δ a0 ^ m ≠ 0 := pow_ne_zero _ h_step_8022
  obtain ⟨y, s, h_step_10761, hs⟩ := IsFractionRing.div_surjective (A := A) (φ * (δ a0 ^ m)⁻¹)
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero h_step_10761
  have hsK : (s : K) ≠ 0 := by
    intro h; apply hs0; exact Subtype.ext h
  have h_step_52889 : s ∈ I := by
    rw [hI, aux_sym_2955]
    have : (s : K) * φ = (y : K) * δ a0 ^ m := by
      have e : algebraMap A K y / algebraMap A K s = φ * (δ a0 ^ m)⁻¹ := hs
      have e2 : (algebraMap A K y : K) = y := rfl
      have aux_sym_7858 : (algebraMap A K s : K) = s := rfl
      rw [e2, aux_sym_7858] at e
      field_simp at e
      linear_combination -e
    rw [this, ← aux_sym_2955]
    exact hw _ ha0 y
  have h_step_53203 : 𝔪 ≠ ⊥ := by
    intro h; rw [h] at hle; exact hs0 ((Submodule.mem_bot A).1 (hle h_step_52889))
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨𝔪, hmax.isPrime, h_step_53203⟩
  let W := (v.valuation K).valuationSubring
  have h_step_25723 : (A : Set K) ⊆ W := by
    intro x hx
    show x ∈ (v.valuation K).valuationSubring
    rw [Valuation.mem_valuationSubring_iff]
    exact v.valuation_le_one ⟨x, hx⟩
  obtain ⟨a, ha, hda, hW⟩ := H W h_step_25723
  obtain ⟨s', h_step_3705, h_step_31579, h_step_50264⟩ := ((h_step_18509 K A.toSubring hA.fld_1644 hA.fraction).2.2 W h_step_25723).1 _ hW
  have h_step_30000 : (⟨s', h_step_3705⟩ : A) ∈ I := by
    rw [hI, aux_sym_2955]
    have : s' * φ = (s' * (φ * (δ a ^ m)⁻¹)) * δ a ^ m := by
      field_simp
    rw [show ((⟨s', h_step_3705⟩ : A) : K) = s' from rfl, this]
    exact hw _ ha ⟨_, h_step_50264⟩
  have hmem : (⟨s', h_step_3705⟩ : A) ∈ v.asIdeal := hle h_step_30000
  have hlt : v.valuation K s' < 1 := (v.valuation_lt_one_iff_mem ⟨s', h_step_3705⟩).2 hmem
  have h_step_11758 : s' ∈ W := h_step_25723 h_step_3705
  have hunit : IsUnit (⟨s', h_step_11758⟩ : W) := (W.valuation_eq_one_iff ⟨s', h_step_11758⟩).2 h_step_31579
  have h_step_44136 : s' ≠ 0 := by
    intro h; rw [h, map_zero] at h_step_31579; exact zero_ne_one h_step_31579
  have hinv : s'⁻¹ ∈ W := by
    obtain ⟨u, hu⟩ := hunit
    have : ((u⁻¹ : Wˣ) : W) * (⟨s', h_step_11758⟩ : W) = 1 := by rw [← hu]; exact u.inv_mul
    have e : (((u⁻¹ : Wˣ) : W) : K) = s'⁻¹ := by
      have h3 : (((u⁻¹ : Wˣ) : W) : K) * s' = 1 := congrArg (fun x : W => (x : K)) this
      exact eq_inv_of_mul_eq_one_left h3
    rw [← e]; exact ((u⁻¹ : Wˣ) : W).2
  have h_step_22516 : v.valuation K s'⁻¹ ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 hinv
  have : v.valuation K s' * v.valuation K s'⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h_step_44136, map_one]
  have h2 : v.valuation K s' * v.valuation K s'⁻¹ < 1 :=
    lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left h_step_22516 (zero_le : 0 ≤ v.valuation K s')) hlt
  exact (ne_of_lt h2) this

lemma aux_eq_lem_3543 (m : ℕ) (c : K) (ω : Ω[K⁄E]) : aux_decl_196 E m (c • ω) = c ^ m • aux_decl_196 E m ω := by
  unfold aux_decl_196
  rw [(PiTensorProduct.tprod K).map_smul_univ (fun _ => c) (fun _ => ω), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs2757
