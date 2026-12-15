module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170
public import Proofs.CoreArithmetic.LogCotangentInjInjStruct

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs2326
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (x : σ → A) (p : MvPolynomial σ ℤ) :
    k (aeval x p) = aeval (k ∘ x) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem polynomial_rings_exists_lem_536 {K : Type} [CommRing K] [Algebra ℚ K] {B S : Subalgebra ℚ K} (h : B ≤ S) {x : K}
    (hx : IsIntegral B x) : IsIntegral S x := by
  obtain ⟨p, hm, hp⟩ := hx
  exact ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, by rw [Polynomial.eval₂_map]; exact hp⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_224 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
    {r : ℕ} {ι : Type} [Fintype ι] (y : Fin r → K) (hy : AlgebraicIndependent ℚ y) (w : ι → K)
    (hw : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range y)) (w i)) (t : ι → ℤ) (P : MvPolynomial (Option (Fin r)) ℚ)
    (hP : aeval (fun o : Option (Fin r) => o.elim (∑ i, (t i : K) * w i) y) P = 0)
    (hgen : ∀ Q : MvPolynomial (Option (Fin r)) ℚ,
      aeval (fun o : Option (Fin r) => o.elim (∑ i, (t i : K) * w i) y) Q = 0 → P ∣ Q)
    (y' : Fin r → L) (α : L) (hα : aeval (fun o : Option (Fin r) => o.elim α y') P = 0) :
    ∃ v : ι → L, Specialises (Sum.elim y w) (Sum.elim y' v) ∧ ∑ i, (t i : L) * v i = α := by
  classical
  set u : K := ∑ i, (t i : K) * w i with h_step_hyp_27284
  let polynomial_rings_eq_lem_1186 : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] K := aeval fun o => o.elim u y
  let prop_fld_28 : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] L := aeval fun o => o.elim α y'
  have det_exists_lem_30 : ∀ p, polynomial_rings_eq_lem_1186 p = 0 → prop_fld_28 p = 0 := fun p hp => by
    obtain ⟨q, rfl⟩ := hgen p hp
    rw [map_mul, show prop_fld_28 P = 0 from hα, zero_mul]
  let S0 : Subalgebra ℚ K := polynomial_rings_eq_lem_1186.range
  let f : MvPolynomial (Option (Fin r)) ℚ →+* S0 := polynomial_rings_eq_lem_1186.rangeRestrict.toRingHom
  have hf : Function.Surjective f := polynomial_rings_eq_lem_1186.rangeRestrict_surjective
  let h_cont_hyp_200 : S0 →+* L := RingHom.liftOfSurjective f hf ⟨prop_fld_28.toRingHom, fun p hp =>
    RingHom.mem_ker.mpr (det_exists_lem_30 p (by simpa [f] using congrArg Subtype.val (RingHom.mem_ker.mp hp)))⟩
  have h_step_hyp_23344 : ∀ p, h_cont_hyp_200 (f p) = prop_fld_28 p := fun p => RingHom.liftOfSurjective_comp_apply f hf _ p
  let S1 : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range (Sum.elim y w))
  have h_mem_hyp_3674 : ∀ k, y k ∈ S0 := fun k => ⟨X (some k), by simp [polynomial_rings_eq_lem_1186]⟩
  have h_mem_hyp_56 : u ∈ S1 := Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩)
  have h_le_hyp_5308 : S0 ≤ S1 := by
    rintro _ ⟨p, rfl⟩
    change polynomial_rings_eq_lem_1186 p ∈ S1
    induction p using MvPolynomial.induction_on with
    | C a => simpa [polynomial_rings_eq_lem_1186] using S1.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S1.add_mem hp hq
    | mul_X p o hp =>
      rw [map_mul]
      refine S1.mul_mem hp ?_
      cases o with
      | none => rw [show polynomial_rings_eq_lem_1186 (X none) = u by simp [polynomial_rings_eq_lem_1186]]; exact h_mem_hyp_56
      | some k => rw [show polynomial_rings_eq_lem_1186 (X (some k)) = y k by simp [polynomial_rings_eq_lem_1186]]; exact Algebra.subset_adjoin ⟨Sum.inl k, rfl⟩
  letI : Algebra S0 S1 := (Subalgebra.inclusion h_le_hyp_5308).toRingHom.toAlgebra
  let χ : S1 →ₐ[S0] K := { toRingHom := S1.val.toRingHom, commutes' := fun _ => rfl }
  have h_step_hyp_7838 : Algebra.adjoin ℚ (Set.range y) ≤ S0 := Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact h_mem_hyp_3674 k)
  have h_integrable_hyp_90 : ∀ s : S1, IsIntegral S0 (s : K) := by
    have hle : S1 ≤ (integralClosure S0 K).restrictScalars ℚ := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
      cases j with
      | inl k => exact isIntegral_algebraMap (R := S0) (A := K) (x := ⟨y k, h_mem_hyp_3674 k⟩)
      | inr i => exact polynomial_rings_exists_lem_536 h_step_hyp_7838 (hw i)
    intro s
    have := hle s.2
    rwa [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at this
  obtain ⟨ψ, hψ, -⟩ := CoreArithmeticNs622.extend_2 (R := S0) (S := S1) (F := K) (L := L) Subtype.val_injective χ 1
    one_ne_zero (fun s => ⟨0, by rw [pow_zero, one_smul]; exact h_integrable_hyp_90 s⟩) h_cont_hyp_200 (by rw [map_one]; exact one_ne_zero)
  have h_step_hyp_208 : ∀ s : S0, ψ (Subalgebra.inclusion h_le_hyp_5308 s) = h_cont_hyp_200 s := fun s => RingHom.congr_fun hψ s
  let complex_analytic_eq_lem_98 : Fin r ⊕ ι → S1 := fun j => ⟨Sum.elim y w j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let v : ι → L := fun i => ψ (complex_analytic_eq_lem_98 (Sum.inr i))
  have hgy : ∀ k, ψ (complex_analytic_eq_lem_98 (Sum.inl k)) = y' k := fun k => by
    have : complex_analytic_eq_lem_98 (Sum.inl k) = Subalgebra.inclusion h_le_hyp_5308 (f (X (some k))) := Subtype.ext (by simp [complex_analytic_eq_lem_98, f, polynomial_rings_eq_lem_1186])
    rw [this, h_step_hyp_208, h_step_hyp_23344]
    simp [prop_fld_28]
  have hgu : ψ ⟨u, h_mem_hyp_56⟩ = α := by
    have : (⟨u, h_mem_hyp_56⟩ : S1) = Subalgebra.inclusion h_le_hyp_5308 (f (X none)) := Subtype.ext (by simp [f, polynomial_rings_eq_lem_1186])
    rw [this, h_step_hyp_208, h_step_hyp_23344]
    simp [prop_fld_28]
  have hcomp : ψ ∘ complex_analytic_eq_lem_98 = Sum.elim y' v := by
    funext j
    cases j with
    | inl k => exact hgy k
    | inr i => rfl
  refine ⟨v, fun F hF => ?_, ?_⟩
  · have h1 : ((aeval complex_analytic_eq_lem_98 F : S1) : K) = 0 := by
      rw [← hF]
      exact polynomial_rings_eq_of_mvpoly_poly_lem_142 S1.val.toRingHom complex_analytic_eq_lem_98 F
    have h0 : aeval complex_analytic_eq_lem_98 F = 0 := Subtype.ext h1
    calc aeval (Sum.elim y' v) F = aeval (ψ ∘ complex_analytic_eq_lem_98) F := by rw [hcomp]
      _ = ψ (aeval complex_analytic_eq_lem_98 F) := (polynomial_rings_eq_of_mvpoly_poly_lem_142 ψ complex_analytic_eq_lem_98 F).symm
      _ = 0 := by rw [h0, map_zero]
  · have hsum : (∑ i, (t i : S1) * complex_analytic_eq_lem_98 (Sum.inr i)) = ⟨u, h_mem_hyp_56⟩ := Subtype.ext (by simp [complex_analytic_eq_lem_98, u])
    calc ∑ i, (t i : L) * v i = ψ (∑ i, (t i : S1) * complex_analytic_eq_lem_98 (Sum.inr i)) := by simp [v, map_sum]
      _ = α := by rw [hsum, hgu]

end Corollaries.LogCotangent.PolynomialRingsNs2326
