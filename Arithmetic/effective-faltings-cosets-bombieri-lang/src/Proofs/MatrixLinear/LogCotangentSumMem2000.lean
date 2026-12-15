module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PolynomialRingsNs946
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem sum_mem_lem_2000 {n : ℕ} (f : Fin n → Derivation k K K) (y : K) :
    (∑ j, f j) y = ∑ j, f j y :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation k K K => D y) fun _ _ => rfl) f Finset.univ

private theorem sum_eq_lem_2572 {n : ℕ} (a : Fin ω.g) (c : Fin n → K) (D : Fin n → Derivation k K K) :
    ω.value_2 a o ξ ⇑(∑ s, c s • D s) = ∑ s, c s * ω.value_2 a o ξ ⇑(D s) := by
  simp only [PolynomialRingsNs1216.value_2, sum_mem_lem_2000, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by ring

theorem matrix_linear_exists_lem_516 (Φ₀ : ω.SchemesCurvesNs168 o ξ) :
    ∃ (Φ : ω.SchemesCurvesNs168 o ξ) (a : Fin Φ.n → Fin ω.g), ∀ i j, Φ.e i (a j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨m, e', σ, hmem, h_step_hyp_48218, hrep⟩ := MatrixLinearNs1930.submodule_exists_lem_8 (Submodule.span k (Set.range Φ₀.e))
  choose β hβ using fun s => (Submodule.mem_span_range_iff_exists_fun k).mp (hmem s)
  have hγ : ∀ i j, ∑ s, Φ₀.e i (σ s) * β s j = if i = j then 1 else 0 := by
    intro i j
    have hi := hrep (Φ₀.e i) (Submodule.subset_span ⟨i, rfl⟩)
    refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp Φ₀.independent
      (fun j => ∑ s, Φ₀.e i (σ s) * β s j - if i = j then 1 else 0) ?_ j)
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, sub_eq_zero]
    conv_rhs => rw [hi]
    simp only [← hβ, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  obtain ⟨D', hD'⟩ : ∃ D' : Fin m → Derivation k K K, ∀ s, D' s = ∑ i, algebraMap k K (β s i) • Φ₀.D i :=
    ⟨_, fun _ => rfl⟩
  have zmodDef_48 : ∀ s a, ω.value_2 a o ξ (D' s) = algebraMap k K (e' s a) := by
    intro s a
    have h1 : e' s a = ∑ i, β s i * Φ₀.e i a := by
      rw [← hβ s]
      simp [Finset.sum_apply]
    rw [hD', sum_eq_lem_2572, h1]
    simp [Φ₀.tensor_liouville_eq_lem_180]
  have hli : LinearIndependent K D' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have h := congrArg (fun D : Derivation k K K => ω.value_2 (σ t) o ξ D) hc
    simp only [sum_eq_lem_2572, zmodDef_48, h_step_hyp_48218] at h
    simpa [PolynomialRingsNs1216.value_2] using h
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span K (Set.range D') := by
    rw [← Φ₀.D.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h : Φ₀.D i = ∑ s, algebraMap k K (Φ₀.e i (σ s)) • D' s := by
      simp only [hD', Finset.smul_sum, smul_smul, ← map_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← map_sum, hγ]
      simp [apply_ite (algebraMap k K), ite_smul]
    rw [h]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  refine ⟨⟨Φ₀.mvpolyPolyCardDef_18, Φ₀.adjoin, m, Module.Basis.mk hli mvpoly_poly_submodule_exists_lem_6, e', ?_, ?_, ?_⟩, σ, h_step_hyp_48218⟩
  · refine Fintype.linearIndependent_iff.mpr fun c hc t => ?_
    have h := congrFun hc (σ t)
    simpa [Finset.sum_apply, h_step_hyp_48218] using h
  · intro s a
    simpa using zmodDef_48 s a
  · intro b hb s l
    simp only [Module.Basis.mk_apply, hD', sum_mem_lem_2000, Derivation.smul_apply, smul_eq_mul]
    exact Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Φ₀.regular b hb i l)

end PolynomialRingsNs946
end Corollaries.LogCotangent
