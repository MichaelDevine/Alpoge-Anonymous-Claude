import Proofs.Polynomial.PolyLaurentLinearMapEq

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {A B : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ}

theorem AuxNs3603.aux_sym_8186 (aux_sym_8265 : laurentSubalgebraComplexDef_3) (hA : AuxNs923 A γ) (hB : AuxNs3603 A B) :
    A ≤ B ∧ IsIntegrallyClosed B ∧ ∃ γ', AuxNs923 B γ' := by
  obtain ⟨B', γ', h₁, h₂, h₃, h₄, -⟩ := (aux_sym_8265.2 A γ hA).2.2.2
  obtain rfl : B' = B := SetLike.ext fun y => (h₁ y).trans (hB y).symm
  exact ⟨h₂, h₄, γ', h₃⟩

theorem AuxNs782.poly_subalgebra_eq_lem (dl : AuxNs782) {γ' : ℕ} (hA : AuxNs923 A γ) (hB : AuxNs923 B γ') (i : A ≤ B)
    (hk : 0 < k)
    {φ f : A} (hφ : AuxNs2916 k φ.1) (hf : AuxNs2916 (k + 1) f.1) {D : ℂ[X]} (hD : D.Monic) (hd : AuxNs1743 k φ D) :
    ∃ D' η : ℂ[X], D'.Monic ∧ AuxNs1743 k (Subalgebra.inclusion i φ) D' ∧ η.Monic ∧ D = D' * η ^ 2 ∧
      γ' + η.natDegree = γ ∧ ∀ y ∈ B, aeval φ.1 η * y ∈ A := by
  obtain ⟨D', ⟨h₁, h₂⟩, -⟩ := (dl B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf).1
  obtain ⟨η, h⟩ := (dl A γ k φ f hA hk hφ hf).2.2.2 B γ' i D D' hB hD h₁ hd h₂
  exact ⟨D', η, h₁, h₂, h⟩

theorem aux_lem_19093 (aux_sym_8265 : laurentSubalgebraComplexDef_3) (fl : polyLaurentSubalgebraDef_2) (dl : AuxNs782) (hA : AuxNs923 A γ) (hB : AuxNs3603 A B) :
    (aux_sym_6131 A B).Finite := by
  obtain ⟨i, -, γ', hB'⟩ := hB.aux_sym_8186 aux_sym_8265 hA
  obtain ⟨φ, hφA, hφ⟩ := (aux_sym_8265.2 A γ hA).1 (2 * γ + 1) (by omega)
  obtain ⟨f, hfA, hf⟩ := (aux_sym_8265.2 A γ hA).1 (2 * γ + 1 + 1) (by omega)
  have hk : 0 < 2 * γ + 1 := by omega
  obtain ⟨D, ⟨hD, hd⟩, -⟩ := (dl A γ _ ⟨φ, hφA⟩ ⟨f, hfA⟩ hA hk hφ hf).1
  obtain ⟨-, η, -, -, hη, -, -, h⟩ := dl.poly_subalgebra_eq_lem hA hB' i hk (φ := ⟨φ, hφA⟩) (f := ⟨f, hfA⟩) hφ hf hD hd
  refine ((η.finite_setOfPred_isRoot hη.ne_zero).biUnion fun T _ =>
    (fl A γ _ ⟨φ, hφA⟩ ⟨f, hfA⟩ hA hk hφ hf).2.2.1 T).subset fun x hx => ?_
  refine mem_biUnion (x := x ⟨φ, hφA⟩) ?_ rfl
  have h0 := hx (aeval (⟨φ, hφA⟩ : A) η) fun z hz => by rw [aeval_eq_lem_38]; exact h z hz
  rwa [aeval_eval_eq_of_poly_lem_20] at h0

end aux_sym_5167.aux_sym_7962.AuxNs5282
