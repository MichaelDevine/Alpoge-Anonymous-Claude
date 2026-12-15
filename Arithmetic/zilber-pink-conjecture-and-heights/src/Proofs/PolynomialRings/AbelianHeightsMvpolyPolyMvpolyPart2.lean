module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPoly954

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {ι : Type} {d : ℕ}

private def mvpolyPolyMvpolyDef_444 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (i : ι) :
    MvPolynomial (Fin d ⊕ Option ι) ℂ :=
  F.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr (some i)))

private def mvpolyPolyDef_1066 (d : ℕ) (p : ι → ℂ) (i₀ : ι) : MvPolynomial (Fin d ⊕ Option ι) ℂ :=
  X (Sum.inr (some i₀)) - C (p i₀)

private def mvpolyPolyDef_134 [Fintype ι] (b : Fin d → ι → ℂ) (p : ι → ℂ) (j : Fin d) :
    MvPolynomial (Fin d ⊕ Option ι) ℂ :=
  -(∑ i, C (b j i) * (X (Sum.inr (some i)) - C (p i))) * X (Sum.inr none)

private def mvpolyPolyIdealDef_206 (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ)
    (p : ι → ℂ) (i₀ : ι) : Ideal (MvPolynomial (Fin d ⊕ Option ι) ℂ) :=
  Ideal.span (Set.range (fun i => mvpolyPolyMvpolyDef_444 (E i) i) ∪
    {rename Sum.inl N, X (Sum.inr none) * mvpolyPolyDef_1066 d p i₀ - 1})

private def IsMvpolyPolyLePred84 (coord : Fin d → MvPolynomial ι ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) :
    Fin d ⊕ Option ι → ℂ
  | Sum.inl j => eval x (coord j)
  | Sum.inr (some i) => x i
  | Sum.inr none => (x i₀ - p i₀)⁻¹

private lemma polynomial_rings_le_of_mvpoly_poly_lem_8 (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) (p : ι → ℂ)
    (i₀ : ι) {x : ι → ℂ} (hx : x ∈ mvpolyPolyDef_954 coord E N) (coeff_ne_zero_of_val_lem : x i₀ ≠ p i₀) :
    mvpolyPolyIdealDef_206 E N p i₀ ≤ RingHom.ker (eval (IsMvpolyPolyLePred84 coord p i₀ x)) := by
  have hcomp : (eval (IsMvpolyPolyLePred84 coord p i₀ x)).comp
      (rename (R := ℂ) (Sum.inl (β := Option ι))).toRingHom = eval (fun j => eval x (coord j)) := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [IsMvpolyPolyLePred84]
  rw [mvpolyPolyIdealDef_206, Ideal.span_le]
  rintro f (⟨i, rfl⟩ | hf)
  · have h := hx.1 i
    rw [SetLike.mem_coe, RingHom.mem_ker]
    dsimp only [mvpolyPolyMvpolyDef_444]
    rw [Polynomial.hom_eval₂, hcomp]
    simpa [mvpolyPolyMvpolyDef_266, Polynomial.eval_map, IsMvpolyPolyLePred84] using h
  · rcases hf with rfl | rfl
    · rw [SetLike.mem_coe, RingHom.mem_ker, eval_rename]
      exact hx.2
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [mvpolyPolyDef_1066, IsMvpolyPolyLePred84, inv_mul_cancel₀ (sub_ne_zero.mpr coeff_ne_zero_of_val_lem)]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_274 [Fintype ι] (coord : Fin d → MvPolynomial ι ℂ)
    (b : Fin d → ι → ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) :
    (fun j => eval (IsMvpolyPolyLePred84 coord p i₀ x) (mvpolyPolyDef_134 b p j)) = sumDef_554 b p i₀ x := by
  funext j
  simp [mvpolyPolyDef_134, sumDef_554, IsMvpolyPolyLePred84, div_eq_mul_inv]

private lemma mvpoly_poly_ne_zero_lem_42 [Fintype ι] (E : ι → Polynomial (MvPolynomial (Fin d) ℂ))
    (N : MvPolynomial (Fin d) ℂ) (hE : ∀ i, (E i).Monic) (hN : N ≠ 0) (p : ι → ℂ) (i₀ : ι)
    (b : Fin d → ι → ℂ) (Q : Ideal (MvPolynomial (Fin d ⊕ Option ι) ℂ)) (hQp : Q.IsPrime)
    (hQ : mvpolyPolyIdealDef_206 E N p i₀ ≤ Q) :
    ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧ aeval (mvpolyPolyDef_134 b p) R ∈ Q := by
  by_contra hcon
  push Not at hcon
  let D := MvPolynomial (Fin d ⊕ Option ι) ℂ ⧸ Q
  let π : MvPolynomial (Fin d ⊕ Option ι) ℂ →ₐ[ℂ] D := Ideal.Quotient.mkₐ ℂ Q
  have hπ : ∀ f ∈ mvpolyPolyIdealDef_206 E N p i₀, π f = 0 := fun f hf =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hQ hf)
  have h_step_hyp_18484 : ∀ {κ : Type} (v : κ → MvPolynomial (Fin d ⊕ Option ι) ℂ)
      (R : MvPolynomial κ ℂ), π (aeval v R) = aeval (fun j => π (v j)) R := fun v R => by
    rw [← AlgHom.comp_apply, comp_aeval]
  let g : Fin d ⊕ Option ι → D := fun s => π (X s)
  let y : Fin d → D := fun j => g (Sum.inl j)
  have hind : AlgebraicIndependent ℂ (fun j => π (mvpolyPolyDef_134 b p j)) := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro R hR
    by_contra h_step_hyp_14068
    apply hcon R h_step_hyp_14068
    rw [← h_step_hyp_18484] at hR
    exact Ideal.Quotient.eq_zero_iff_mem.mp hR
  let T := Algebra.adjoin ℂ (Set.range y)
  let artinGaloisDef_1138 : MvPolynomial (Fin d) ℂ →+* T :=
    (aeval fun j => (⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : T)).toRingHom
  have h_eq_hyp_538 : (algebraMap T D).comp artinGaloisDef_1138 = π.toRingHom.comp (rename Sum.inl).toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [artinGaloisDef_1138, y, g]
  have hX : ∀ i, IsIntegral T (g (Sum.inr (some i))) := fun i => by
    refine ⟨(E i).map artinGaloisDef_1138, (hE i).map artinGaloisDef_1138, ?_⟩
    rw [Polynomial.eval₂_map, h_eq_hyp_538]
    exact (Polynomial.hom_eval₂ (E i) (rename Sum.inl).toRingHom π.toRingHom
      (X (Sum.inr (some i)))).symm.trans (hπ _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩)))
  set u := π (mvpolyPolyDef_1066 d p i₀) with hu
  have hui : IsIntegral T u := by
    rw [hu, mvpolyPolyDef_1066, map_sub, MvPolynomial.algHom_C,
      IsScalarTower.algebraMap_apply ℂ T D]
    exact (hX i₀).sub isIntegral_algebraMap
  have hW : g (Sum.inr none) * u = 1 := by
    have h := hπ _ (Ideal.subset_span (Or.inr (Or.inr rfl)))
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at h
  have hu0 : u ≠ 0 := fun h => by
    rw [h, mul_zero] at hW
    exact zero_ne_one hW
  have h_analytic_hyp_30 : IsAlgebraic T (g (Sum.inr none)) :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hu0) hui.isAlgebraic
      (by rw [mul_comm, hW]; exact isAlgebraic_one)
  have h_step_hyp_32382 : aeval g = π := MvPolynomial.algHom_ext fun s => by simp [g]
  have htop : Algebra.adjoin ℂ (Set.range g) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top, h_step_hyp_32382]
    exact Ideal.Quotient.mkₐ_surjective ℂ Q
  have halg : Algebra.IsAlgebraic T D := ⟨fun a => by
    refine IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range g) ?_ ?_
    · rintro _ ⟨⟨s, rfl⟩, hs⟩
      rcases s with j | _ | i
      · exact absurd ⟨j, rfl⟩ hs
      · exact h_analytic_hyp_30
      · exact (hX i).isAlgebraic
    · exact isAlgebraic_algebraMap (⟨a, htop ▸ Algebra.mem_top⟩ : Algebra.adjoin ℂ (Set.range g))⟩
  have hle : Cardinal.mk (Fin d) ≤ Algebra.trdeg ℂ D := hind.cardinalMk_le_trdeg
  have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ y hle
  apply hN
  apply hbasis.1
  rw [map_zero]
  have h := hπ _ (Ideal.subset_span (Or.inr (Or.inl rfl)))
  rw [← h, ← h_step_hyp_32382, aeval_rename]
  rfl

theorem polynomial_rings_eq_lem_1594 : MvpolyPolyStruct300 := by
  intro ι _ d coord E N hE hN p i₀ b
  classical
  have hfin := (mvpolyPolyIdealDef_206 E N p i₀).finite_minimalPrimes_of_isNoetherianRing
  have hex : ∀ Q ∈ (mvpolyPolyIdealDef_206 E N p i₀).minimalPrimes, ∃ R : MvPolynomial (Fin d) ℂ,
      R ≠ 0 ∧ aeval (mvpolyPolyDef_134 b p) R ∈ Q := fun Q hQ =>
    mvpoly_poly_ne_zero_lem_42 E N hE hN p i₀ b Q hQ.1.1 hQ.1.2
  choose! R h_step_hyp_14068 val_fld_3994 using hex
  refine ⟨∏ Q ∈ hfin.toFinset, R Q, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    exact fun Q hQ => h_step_hyp_14068 Q (hfin.mem_toFinset.mp hQ)
  intro x hx coeff_ne_zero_of_val_lem
  have hmem : aeval (mvpolyPolyDef_134 b p) (∏ Q ∈ hfin.toFinset, R Q) ∈
      (mvpolyPolyIdealDef_206 E N p i₀).radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q hQ
    rw [map_prod, ← Finset.mul_prod_erase _ _ (hfin.mem_toFinset.mpr hQ)]
    exact Q.mul_mem_right _ (val_fld_3994 Q hQ)
  obtain ⟨k, hk⟩ := hmem
  have h := polynomial_rings_le_of_mvpoly_poly_lem_8 coord E N p i₀ hx coeff_ne_zero_of_val_lem hk
  rw [RingHom.mem_ker, map_pow] at h
  have key : ∀ f : MvPolynomial (Fin d) ℂ, eval (IsMvpolyPolyLePred84 coord p i₀ x)
      (aeval (mvpolyPolyDef_134 b p) f) =
        eval (fun j => eval (IsMvpolyPolyLePred84 coord p i₀ x) (mvpolyPolyDef_134 b p j)) f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f j hf => rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X]
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_274 coord b p i₀ x, ← key]
  exact (pow_eq_zero_iff'.mp h).1

end Arithmetic2.AbelianHeights
