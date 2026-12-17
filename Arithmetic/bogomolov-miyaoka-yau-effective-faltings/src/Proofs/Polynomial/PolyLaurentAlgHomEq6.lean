import Proofs.Polynomial.PolyLaurentSubalgebraLe2

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {k d g : ℕ}

theorem eq_of_complex_lem_605 {u : AuxNs1909 k d} {β : ℂ} {n n' : ℕ} (h : u.complexEventuallyNhdsDef_29 β n) (h' : u.complexEventuallyNhdsDef_29 β n') :
    n = n' :=
  let ⟨_, h₁, h₂⟩ := (h.and h').exists
  h₁.symm.trans h₂

theorem subalgebra_eq_zero_of_laurent_complex_lem {A B : Subalgebra ℂ ℂ⸨X⸩} (i : A ≤ B) {c : AuxStruct7 k → ℂ} {φ f : A} (h : aux_decl_124 c φ f = 0) :
    aux_decl_124 c (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) = 0 := by
  have := congrArg (Subalgebra.inclusion i) h
  simpa only [aux_decl_124, map_add, map_sub, map_pow, map_sum, map_smul, map_mul, map_zero] using this

theorem alg_hom_complex_mem_of_laurent_lem (aux_sym_8265 : laurentSubalgebraComplexDef_3) (dl : AuxNs782) (aux_sym_1028 : eventuallyDef_17) {A B : Subalgebra ℂ ℂ⸨X⸩}
    (hA : AuxNs923 A g) (hB : AuxNs3603 A B) (hk : 0 < k) (hd : d + 1 = 2 * g + k) {φ f : A} {u : AuxNs1909 k d}
    (hu : AuxNs3650 φ f u) {β : ℂ} {n : ℕ} (h₂ : u.complexEventuallyNhdsDef_29 β n)
    (h₃ : (aux_decl_332 u.2).rootMultiplicity β + n = d + 1) :
    AuxNs923 B 0 ∧ ∀ y ∈ B, ((φ - algebraMap ℂ A β) ^ g : A).1 * y ∈ A := by
  obtain ⟨i, hn, γ', hγ⟩ := hB.aux_sym_8186 aux_sym_8265 hA
  obtain ⟨hφ, hf, he, hD⟩ := hu
  obtain ⟨D', η, hD', hd', hη, hmul, aux_sym_8921, hmem⟩ := dl.poly_subalgebra_eq_lem hA hγ i hk hφ hf (poly_of_complex_lem_3 _) hD
  obtain ⟨hb, hm, -⟩ := aux_sym_1028 B γ' k d _ _ u D' β hγ hk hφ hf (subalgebra_eq_zero_of_laurent_complex_lem i he) hn hd'
  have aux_sym_8036 : D' * (η * η) ≠ 0 := (hD'.mul (hη.mul hη)).ne_zero
  rw [hmul, pow_two, rootMultiplicity_mul aux_sym_8036, rootMultiplicity_mul (right_ne_zero_of_mul aux_sym_8036),
    eq_of_complex_lem_605 h₂ hb] at h₃
  have hdvd : (X - C β) ^ g ∣ η := by
    rw [show g = η.rootMultiplicity β by omega]
    exact pow_rootMultiplicity_dvd η β
  have hg : ((X - C β) ^ g).natDegree = g := by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hle := natDegree_le_of_dvd hdvd hη.ne_zero
  obtain rfl : γ' = 0 := by omega
  obtain rfl := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C β).pow g) hη hdvd (by omega)
  refine ⟨hγ, fun y hy => ?_⟩
  simpa using hmem y hy

end aux_sym_5167.aux_sym_7962.AuxNs5282
