module
public import Proofs.Complex.SubringComplexFinsetLe2

@[expose] public section
namespace AuxNs3019

open UpperHalfPlane

variable {σ : Type*} {N : ℕ} {S : Subring ℂ} {I : AddSubgroup ℂ} {P Q : ℍ → MvPolynomial σ ℂ}

theorem mem_of_complex_lem_174 {l : ℕ} {x y : ℂ} (hx : x ∈ S) (hy : y ∈ subringComplexDef_7 S l) :
    x * y ∈ subringComplexDef_7 S l := by
  obtain ⟨c, hc, rfl⟩ := hy
  exact ⟨x * c, S.mul_mem hx hc, by ring⟩

theorem AuxNs826.add (hP : AuxNs826 N I P) (hQ : AuxNs826 N I Q) :
    AuxNs826 N I fun τ => P τ + Q τ := by
  intro m
  have key : ∀ τ, (P τ + Q τ).coeff m = (P τ).coeff m + (Q τ).coeff m := fun τ => by simp
  simpa only [key] using (hP m).add (hQ m)

theorem AuxNs826.aux_sym_60 (hP : AuxNs826 N I P) (hQ : AuxNs826 N I Q) :
    AuxNs826 N I fun τ => P τ - Q τ := by
  intro m
  simpa only [MvPolynomial.coeff_sub] using (hP m).aux_sym_60 (hQ m)

theorem AuxNs826.aux_sym_39 {ι : Type*} (s : Finset ι) {P : ι → ℍ → MvPolynomial σ ℂ}
    (h : ∀ i ∈ s, AuxNs826 N I (P i)) : AuxNs826 N I fun τ => ∑ i ∈ s, P i τ := by
  intro m
  simpa only [MvPolynomial.coeff_sum] using AuxNs3300.aux_sym_39 s fun i hi => h i hi m

theorem mvpoly_lem_126 (i : σ) : AuxNs826 N S.toAddSubgroup fun _ => MvPolynomial.X i := by
  intro m
  classical
  simp only [MvPolynomial.coeff_X]
  split_ifs
  · exact AuxNs3300.const S.one_mem
  · exact AuxNs3300.const S.zero_mem

theorem mvpoly_complex_lem_10 {f : ℍ → ℂ} (hf : AuxNs3300 N I f) :
    AuxNs826 N I fun τ => (MvPolynomial.C (f τ) : MvPolynomial σ ℂ) := by
  intro m
  classical
  simp only [MvPolynomial.coeff_C]
  split_ifs
  · exact hf
  · exact AuxNs3300.const I.zero_mem

theorem AuxNs826.mvpoly_complex_lem_13 (l : ℕ) (hP : AuxNs826 N S.toAddSubgroup P) :
    AuxNs826 N (subringComplexDef_7 S l) fun τ => (l : MvPolynomial σ ℂ) * P τ := by
  intro m
  obtain ⟨A, β, hβ, h_step_23904, hsum⟩ := hP m
  have key : ∀ τ, ((l : MvPolynomial σ ℂ) * P τ).coeff m = l * (P τ).coeff m := fun τ => by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℂ)) l, MvPolynomial.coeff_C_mul]
  refine ⟨A, fun n => l * β n, fun n => ⟨β n, hβ n, rfl⟩, ?_, fun τ => ?_⟩
  · simp only [key]
    exact mdifferentiable_const.mul h_step_23904
  · simp only [key]
    convert (hsum τ).mul_left (l : ℂ) using 1
    · ext n; ring
    · ring

theorem AuxNs826.rename {σ' : Type*} {e : σ → σ'} (he : Function.Injective e)
    (hP : AuxNs826 N I P) :
    AuxNs826 N I fun τ => MvPolynomial.rename e (P τ) := by
  intro m
  by_cases hm : ∃ u, Finsupp.mapDomain e u = m
  · obtain ⟨u, rfl⟩ := hm
    simpa only [MvPolynomial.coeff_rename_mapDomain e he] using hP u
  · push Not at hm
    have h0 : ∀ τ, (MvPolynomial.rename e (P τ)).coeff m = 0 := fun τ =>
      MvPolynomial.coeff_rename_eq_zero e (P τ) m fun u hu => absurd hu (hm u)
    simp only [h0]
    exact AuxNs3300.const I.zero_mem

end AuxNs3019
