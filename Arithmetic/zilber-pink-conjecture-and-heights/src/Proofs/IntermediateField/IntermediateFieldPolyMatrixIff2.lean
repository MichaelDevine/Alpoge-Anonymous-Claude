import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly99
import Proofs.MvPolynomial.MvpolyPolyAlgHom57

set_option autoImplicit false
namespace aux_sym_4729.K.AuxNs4807
open Polynomial Module IntermediateField Matrix

theorem aux_sym_9828 (aux_sym_1298 : ringHomComplexNormDef) {R : ℕ} (aux_sym_7269 : 4 ≤ R) : ∃ (M : ℕ) (c : ℂ → ℕ → ℤ), AuxNs34 R 143 M ∧ (∀ z, aux_sym_1701 R z → ∀ m, |c z m| ≤ M) ∧
    ∀ (σ : Type) [Fintype σ] (l : σ → ℂ) (x : σ → ℚ), (∀ i, aux_sym_1701 R (l i)) →
      (l ⬝ᵥ (fun i => (x i : ℂ)) = 0 ↔ ∀ m, ∑ i, c (l i) m * x i = 0) := by
  obtain ⟨-, -, _, ζ, M, Δ, m, aux_sym_2279, top, -, -, aux_sym_1531, -, -, co⟩ := aux_sym_216 aux_sym_1298 aux_sym_7269 (aux_lem_8175 R).toFinset fun z => (aux_lem_8175 R).mem_toFinset.1
  choose! q aux_sym_1323 aux_sym_1492 c c1 c2 using fun z (h : aux_sym_1701 R z) => co z ((aux_lem_8175 R).mem_toFinset.2 h)
  refine ⟨M, c, m, c1, fun σ _ l x h => ?_⟩
  have e : aeval (ζ : ℂ) (∑ i, x i • q (l i)) = R.factorial * l ⬝ᵥ fun i => (x i : ℂ) := by
    rw [map_sum, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, aux_sym_1492 _ (h i), Rat.smul_def]; ring
  have f : ∀ m, ∑ i, c (l i) m * x i = Δ * (∑ i, x i • q (l i)).coeff m := fun m => by
    rw [finset_sum_coeff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← c2 _ (h i), coeff_smul, smul_eq_mul]; ring
  have g := mem_degreeLT.1 (Submodule.sum_mem _ (t := Finset.univ) fun i _ => Submodule.smul_mem _ (x i) (mem_degreeLT.2 (aux_sym_1323 _ (h i))))
  simp only [f]
  generalize ∑ i, x i • q (l i) = Q at e g
  refine ⟨fun z m => ?_, fun z => ?_⟩
  · rw [show Q = 0 from by_contra fun aux_sym_9284 => g.not_ge ?_, coeff_zero, mul_zero]
    rw [← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ ζ).1 top, ← degree_eq_natDegree (minpoly.ne_zero aux_sym_2279.tower_top)]
    exact minpoly.degree_le_of_ne_zero ℚ ζ aux_sym_9284 (Subtype.ext ((aeval_algHom_apply (IntermediateField.val _) ζ Q).symm.trans
      (e.trans (by rw [z, mul_zero]; rfl))))
  · rw [show Q = 0 from Polynomial.ext fun m => (mul_eq_zero.1 (z m)).resolve_left (Int.cast_ne_zero.2 aux_sym_1531), map_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (Nat.cast_ne_zero.2 R.factorial_ne_zero)

theorem aux_lem_20302 (aux_sym_1298 : ringHomComplexNormDef) : auxDef_961 := by
  intro σ _ R 𝓛 aux_sym_7269 n h
  have aux_sym_7269 : 65536 ≤ R := aux_sym_7269
  obtain ⟨M, c, m, c1, e⟩ := aux_sym_9828 aux_sym_1298 (R := R) (by omega)
  have r : AuxNs34 R 0 R := ⟨by omega, le_rfl⟩
  have t : AuxNs34 R 0 2 := r.aux_decl_157 (by omega)
  refine aux_sym_5846 {v | ∃ l ∈ 𝓛, ∃ k, v = fun i => c (l i) k} (M := M) ?_ (by omega) n
    ((r.mul (r.mul (((t.mul (r.mul m)).add (t.aux_decl_157 one_le_two)).pow (t.pow r)))).fin (by omega)) _ fun x =>
    ⟨?_, fun k l a => (e σ l x fun i => h l a (i, ())).2 fun j => k _ ⟨l, a, j, rfl⟩⟩
  · rintro _ ⟨l, a, k, rfl⟩ i
    exact c1 _ (h l a (i, ())) k
  · rintro k _ ⟨l, a, j, rfl⟩
    exact (e σ l x fun i => h l a (i, ())).1 (k l a) j

end aux_sym_4729.K.AuxNs4807
