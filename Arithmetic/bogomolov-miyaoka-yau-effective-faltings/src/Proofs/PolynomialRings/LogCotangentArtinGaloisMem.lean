module
public import Proofs.MatrixLinear.PolynomialRingsNs1556SubmoduleMemSum
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyEq
public import Proofs.PolynomialRings.PolynomialRingsNs1556PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PolynomialRingsNs1556

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {E L σ : Type} [Field E] [Field L] [Algebra E L] (O : ValuationSubring L)
    (hE : ∀ c, algebraMap E L c ∈ O) (y : σ → L) (hy : ∀ v, y v ∈ O) (P : MvPolynomial σ E) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hE a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy v)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1324 {E A : Type} [CommRing E] [CommRing A] [Algebra E A] {m n : ℕ} (c : Fin m → E)
    (y : Fin n → A) (F : MvPolynomial (Fin m ⊕ Fin n) E) :
    aeval y (aeval (Sum.elim (fun s => C (c s)) X) F) = aeval (Sum.elim (fun s => algebraMap E A (c s)) y) F := by
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext v
  cases v <;> simp

theorem polynomial_rings_ne_zero_lem_428 {E K₂ L : Type} [Field E] [Field K₂] [Field L] [Algebra E K₂] [Algebra E L]
    {S : Subalgebra E K₂} (ψ : S →ₐ[E] L) (s : S) (hs : (s : K₂)⁻¹ ∈ S) (h0 : (s : K₂) ≠ 0) : ψ s ≠ 0 := by
  intro h
  have h1 : s * ⟨_, hs⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have h2 := congrArg ψ h1
  rw [map_mul, h, zero_mul, map_one] at h2
  exact zero_ne_one h2

theorem sum_eq_lem_962 {R' : Type} [CommRing R'] {n p m' : ℕ} (l : Fin n) (h_step_hyp_30644 : Fin p → R')
    (coef : Fin p → Fin n → R') (σ : Fin m' → Fin n) (h_step_hyp_46868 : Fin m' → R') (CombinatoricsGraphNs140 : Fin n → R') :
    ∑ l', ((if l' = l then 1 else 0) - ∑ j, h_step_hyp_30644 j * coef j l' - ∑ s, if σ s = l' then h_step_hyp_46868 s else 0) * CombinatoricsGraphNs140 l' =
      CombinatoricsGraphNs140 l - ∑ j, h_step_hyp_30644 j * ∑ l', coef j l' * CombinatoricsGraphNs140 l' - ∑ s, h_step_hyp_46868 s * CombinatoricsGraphNs140 (σ s) := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (f := fun l' j => h_step_hyp_30644 j * (coef j l' * CombinatoricsGraphNs140 l'))]
  congr 1
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem matrix_linear_eq_lem_4858 {E K₂ L : Type} [Field E] [Field K₂] [Field L] [Algebra E K₂] [Algebra E L]
    {n p m' : ℕ} (S : Subalgebra E K₂) (ψ : S →ₐ[E] L) (w : Fin n → K₂) (hw : ∀ l, w l ∈ S)
    (h_step_hyp_31070 : ∀ a : Fin n → S, (∀ D₀ : Derivation E K₂ K₂, ∑ l, (a l : K₂) * D₀ (w l) = 0) →
      ∀ D : Derivation E L L, ∑ l, ψ (a l) * D (ψ ⟨w l, hw l⟩) = 0)
    (l : Fin n) (h_step_hyp_30644 : Fin p → S) (coef : Fin p → Fin n → S) (σ : Fin m' → Fin n) (h_step_hyp_46868 : Fin m' → S)
    (hK : ∀ D₀ : Derivation E K₂ K₂, D₀ (w l) =
      ∑ j, (h_step_hyp_30644 j : K₂) * ∑ l', (coef j l' : K₂) * D₀ (w l') + ∑ s, (h_step_hyp_46868 s : K₂) * D₀ (w (σ s)))
    (D : Derivation E L L) :
    D (ψ ⟨w l, hw l⟩) = ∑ j, ψ (h_step_hyp_30644 j) * ∑ l', ψ (coef j l') * D (ψ ⟨w l', hw l'⟩) +
      ∑ s, ψ (h_step_hyp_46868 s) * D (ψ ⟨w (σ s), hw (σ s)⟩) := by
  classical
  let a' : Fin n → S := fun l' =>
    (if l' = l then 1 else 0) - ∑ j, h_step_hyp_30644 j * coef j l' - ∑ s, if σ s = l' then h_step_hyp_46868 s else 0
  have h := h_step_hyp_31070 a' (fun D₀ => ?_) D
  · have e := sum_eq_lem_962 l (fun j => ψ (h_step_hyp_30644 j)) (fun j l' => ψ (coef j l')) σ (fun s => ψ (h_step_hyp_46868 s))
      (fun l' => D (ψ ⟨w l', hw l'⟩))
    beta_reduce at e
    simp only [a', map_sub, map_sum, map_mul, apply_ite ψ, map_one, map_zero] at h
    linear_combination h - e
  · have e := sum_eq_lem_962 l (fun j => (h_step_hyp_30644 j : K₂)) (fun j l' => (coef j l' : K₂)) σ (fun s => (h_step_hyp_46868 s : K₂))
      (fun l' => D₀ (w l'))
    beta_reduce at e
    have hc : ∀ l', (a' l' : K₂) = (if l' = l then 1 else 0) - ∑ j, (h_step_hyp_30644 j : K₂) * coef j l' -
        ∑ s, if σ s = l' then (h_step_hyp_46868 s : K₂) else 0 := by
      intro l'
      simp [a', apply_ite Subtype.val]
    simp only [hc]
    linear_combination e + hK D₀

end PolynomialRingsNs1556

theorem polynomial_rings_eq_lem_4740 : PolynomialRingsNs1556 := by
  intro h_step_hyp_15928 k _ _ r ι ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 E K K₀ _ _ _ _ _ _ _ _ _ _ _ m p e lam h_submodule_eq_hyp_12 o β hβ h1 h2 h_eq_hyp_7248 ζ hζ _
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨K₂, _, _, _, _, i, β₂, z', o', j₀, m', σ, A, B, h_step_hyp_50378, h_step_hyp_22078, hB, hℓ, h_step_hyp_28838, hinj, coreArithmeticDef_2274⟩ :=
    PolynomialRingsNs1556.mvpoly_poly_eq_zero_lem_108 hρ G mvpoly_poly_submodule_exists_lem_6 e lam h_submodule_eq_hyp_12 hβ h1 h2 hζ
  set ζ₂ : Fin (r + 1) → K₂ := fun l => i (ζ l)
  have hζ₂ : ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 ζ₂ := PolynomialRingsNs1556.artin_galois_eq_lem_9176 (i.restrictScalars k) hζ
  set t : Fin m' → K₂ := fun s => z' (σ s)
  set ℓ := aeval (Sum.elim ζ₂ β₂) (G.law j₀ o')
  obtain ⟨hb, -, h_step_hyp_14554⟩ := PolynomialRingsNs1556.sum_eq_zero_of_mvpoly_poly_lem_4 (E := E) β₂
  obtain ⟨hz, -, h_step_hyp_57388⟩ := PolynomialRingsNs1556.sum_eq_zero_of_mvpoly_poly_lem_4 (E := E) z'
  let complex_analytic_eq_lem_98 : Set K₂ := Set.range ζ₂ ∪ Set.range β₂ ∪ Set.range z' ∪
    Set.range (fun x : Fin (r + 1) × Fin p => A x.1 x.2) ∪ Set.range (fun x : Fin (r + 1) × Fin m' => B x.1 x.2) ∪
    Set.range (fun l => (aeval β₂ (hb l))⁻¹) ∪ Set.range (fun l => (aeval z' (hz l))⁻¹) ∪ {ℓ⁻¹}
  let S : Subalgebra E K₂ := Algebra.adjoin E complex_analytic_eq_lem_98
  have h_step_hyp_2866 : ∀ x ∈ complex_analytic_eq_lem_98, x ∈ S := fun x hx => Algebra.subset_adjoin hx
  have h_mem_hyp_1926 : ∀ l, ζ₂ l ∈ S := fun l => h_step_hyp_2866 _ (by simp [complex_analytic_eq_lem_98])
  have h_eq_hyp_2298 : ∀ l, β₂ l ∈ S := fun l => h_step_hyp_2866 _ (by simp [complex_analytic_eq_lem_98])
  have h_step_hyp_3496 : ∀ l, z' l ∈ S := fun l => h_step_hyp_2866 _ (by simp [complex_analytic_eq_lem_98])
  have h_step_hyp_146 : ∀ l j, A l j ∈ S := fun l j => h_step_hyp_2866 _ (by simp [complex_analytic_eq_lem_98])
  have hBS : ∀ l s, B l s ∈ S := fun l s => h_step_hyp_2866 _ (by simp [complex_analytic_eq_lem_98])
  have h_le_hyp_6578 : ∀ l, (aeval β₂ (hb l))⁻¹ ∈ S := fun l => h_step_hyp_2866 _ (by simp [complex_analytic_eq_lem_98])
  have h_step_hyp_52204 : ∀ l, (aeval z' (hz l))⁻¹ ∈ S := fun l => h_step_hyp_2866 _ (by simp [complex_analytic_eq_lem_98])
  have h_mem_hyp_1914 : ℓ⁻¹ ∈ S := h_step_hyp_2866 _ (by simp [complex_analytic_eq_lem_98])
  have hfin : complex_analytic_eq_lem_98.Finite :=
    (((((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_singleton _)
  haveI : Algebra.FiniteType E S := (Subalgebra.fg_iff_finiteType S).1 ⟨hfin.toFinset, by simp [S]⟩
  let R : Subalgebra E K₂ := (aeval (Sum.elim t ζ₂) : MvPolynomial (Fin m' ⊕ Fin (r + 1)) E →ₐ[E] K₂).range
  have hRS : R ≤ S := by
    rintro _ ⟨F, rfl⟩
    show aeval (Sum.elim t ζ₂) F ∈ S
    induction F using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact S.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul, aeval_X]
      refine S.mul_mem hp ?_
      rcases v with s | l
      · exact h_step_hyp_3496 (σ s)
      · exact h_mem_hyp_1926 l
  letI : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
  haveI : IsScalarTower E R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType E R S
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, hf⟩ := h_step_hyp_15928 R S (Subalgebra.inclusion_injective hRS)
  obtain ⟨F, hF⟩ := f.2
  have hF0 : aeval (Sum.elim t fun l => i (ζ l)) F ≠ 0 := fun h => core_arithmetic_eq_zero_lem_46 (Subtype.ext (hF.symm.trans h))
  obtain ⟨c, hc⟩ := PolynomialRingsNs1556.witt_subspace_exists_of_mvpoly_poly_lem i t ζ F hF0
  refine ⟨aeval (Sum.elim (fun s => C (c s)) X) F, by rwa [PolynomialRingsNs1556.polynomial_rings_eq_of_mvpoly_poly_lem_1324], ?_⟩
  intro L _ _ _ _ _ x hx h_ideal_hyp_46
  rw [PolynomialRingsNs1556.polynomial_rings_eq_of_mvpoly_poly_lem_1324] at h_ideal_hyp_46 ⊢
  obtain ⟨φ, hφ⟩ := MatrixLinearNs2620.mvpoly_poly_eq_lem_324 (E := E) (Sum.elim t ζ₂)
    (Sum.elim (fun s => algebraMap E L (c s)) x)
    fun G' hG' => PolynomialRingsNs1556.polynomial_rings_eq_zero_of_mvpoly_poly_lem_52 i t hinj ζ x hx c G' hG'
  have h_step_hyp_12420 : ∀ G' : MvPolynomial (Fin m' ⊕ Fin (r + 1)) E,
      φ ((aeval (Sum.elim t ζ₂)).rangeRestrict G') = aeval (Sum.elim (fun s => algebraMap E L (c s)) x) G' := by
    intro G'
    rw [← AlgHom.comp_apply]
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun v => ?_) G'
    rw [AlgHom.comp_apply, aeval_X, ← hφ v]
    congr 1
    exact Subtype.ext (by simp)
  have h_mem_hyp_1680 : f = (aeval (Sum.elim t ζ₂)).rangeRestrict F := Subtype.ext hF.symm
  have h_ne_zero_hyp_570 : φ f = aeval (Sum.elim (fun s => algebraMap E L (c s)) x) F := by rw [h_mem_hyp_1680, h_step_hyp_12420]
  obtain ⟨ψ, hψ, h_mem_hyp_22⟩ := hf L φ.toRingHom (by show φ f ≠ 0; rw [h_ne_zero_hyp_570]; exact h_ideal_hyp_46)
  have h_step_hyp_33678 : ∀ y : R, ψ (Subalgebra.inclusion hRS y) = φ y := fun y => RingHom.congr_fun hψ y
  let h_step_hyp_27436 : S →ₐ[E] L :=
    { ψ with commutes' := fun a => (congrArg ψ (Subtype.ext rfl)).trans ((h_step_hyp_33678 (algebraMap E R a)).trans (φ.commutes a)) }
  let h_step_hyp_29672 : Fin (r + 1) → S := fun l => ⟨ζ₂ l, h_mem_hyp_1926 l⟩
  let h_step_hyp_37774 : Fin (r + 1) → S := fun l => ⟨β₂ l, h_eq_hyp_2298 l⟩
  let h_step_hyp_63352 : Fin (r + 1) → S := fun l => ⟨z' l, h_step_hyp_3496 l⟩
  have h_step_hyp_30872 : ∀ l, h_step_hyp_27436 (h_step_hyp_29672 l) = x l := by
    intro l
    have h := (h_step_hyp_33678 ((aeval (Sum.elim t ζ₂)).rangeRestrict (X (Sum.inr l)))).trans (h_step_hyp_12420 _)
    rw [aeval_X, Sum.elim_inr] at h
    exact (congrArg ψ (Subtype.ext (by
      show ζ₂ l = aeval (Sum.elim t ζ₂) (X (Sum.inr l))
      rw [aeval_X]; rfl))).trans h
  have h_step_hyp_2088 : ∀ s, h_step_hyp_27436 (h_step_hyp_63352 (σ s)) = algebraMap E L (c s) := by
    intro s
    have h := (h_step_hyp_33678 ((aeval (Sum.elim t ζ₂)).rangeRestrict (X (Sum.inl s)))).trans (h_step_hyp_12420 _)
    rw [aeval_X, Sum.elim_inl] at h
    exact (congrArg ψ (Subtype.ext (by
      show z' (σ s) = aeval (Sum.elim t ζ₂) (X (Sum.inl s))
      rw [aeval_X]; rfl))).trans h
  have tr : ∀ {σ' : Type} (u : σ' → S) (P : MvPolynomial σ' k),
      h_step_hyp_27436 (aeval u (map (algebraMap k E) P)) = aeval (fun v => h_step_hyp_27436 (u v)) P := fun u P => by
    rw [← aeval_map_algebraMap E (fun v => h_step_hyp_27436 (u v)) P, MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32]
  have combinatorics_graph_exists_lem_98 : ∀ {σ' : Type} (u : σ' → S) (P : MvPolynomial σ' k),
      ((aeval u (map (algebraMap k E) P) : S) : K₂) = aeval (fun v => (u v : K₂)) P := fun u P => by
    rw [← aeval_map_algebraMap E (fun v => (u v : K₂)) P]
    exact (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 S.val u _).symm
  have h_step_hyp_260 : ∀ {h_step_hyp_44458 : Fin (r + 1)} (u : Fin (r + 1) → S), ω.IsAbelianHeightsEqZeroPred8 h_step_hyp_44458 (fun l => (u l : K₂)) →
      ω.IsAbelianHeightsEqZeroPred8 h_step_hyp_44458 (fun l => h_step_hyp_27436 (u l)) := by
    intro h_step_hyp_44458 u hu
    refine ⟨hu.1, ?_, fun j => ?_⟩
    · show h_step_hyp_27436 (u h_step_hyp_44458) = 1
      rw [show u h_step_hyp_44458 = 1 from Subtype.ext hu.2.1, map_one]
    · rw [← tr, show aeval u (map (algebraMap k E) (ρ j)) = 0 from
        Subtype.ext ((combinatorics_graph_exists_lem_98 u (ρ j)).trans (hu.2.2 j)), map_zero]
  have hxc : ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 x := by
    have h := h_step_hyp_260 h_step_hyp_29672 hζ₂
    rwa [show (fun l => h_step_hyp_27436 (h_step_hyp_29672 l)) = x from funext h_step_hyp_30872] at h
  have hbc : ω.IsAbelianHeightsEqZeroPred8 o (fun l => h_step_hyp_27436 (h_step_hyp_37774 l)) := h_step_hyp_260 h_step_hyp_37774 h_step_hyp_50378
  have h_step_hyp_33820 : ω.IsAbelianHeightsEqZeroPred8 o' (fun l => h_step_hyp_27436 (h_step_hyp_63352 l)) := h_step_hyp_260 h_step_hyp_63352 h_step_hyp_22078
  have hint : ∀ {h_step_hyp_44458 : Fin (r + 1)} {v : Fin (r + 1) → L}, ω.IsAbelianHeightsEqZeroPred8 h_step_hyp_44458 v → Interior ω.Λ v :=
    fun h => ⟨_, h.1, by rw [h.2.1]; exact one_ne_zero⟩
  obtain ⟨polynomialRingsDef_452, hpx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ hxc.2.2 (hint hxc)
  obtain ⟨pb, hpb⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ hbc.2.2 (hint hbc)
  let uS : Fin (r + 1) ⊕ Fin (r + 1) → S := Sum.elim h_step_hyp_29672 h_step_hyp_37774
  have h_step_hyp_39884 : (fun v => (uS v : K₂)) = Sum.elim ζ₂ β₂ := funext fun v => by cases v <;> rfl
  have h_log_le_hyp_706 : (fun v => h_step_hyp_27436 (uS v)) = Sum.elim x fun l => h_step_hyp_27436 (h_step_hyp_37774 l) :=
    funext fun v => by cases v <;> simp [uS, h_step_hyp_30872]
  let h_step_hyp_30454 : Fin (r + 1) → S := fun l => aeval uS (map (algebraMap k E) (G.law j₀ l))
  have h_step_hyp_24358 : ∀ l, (h_step_hyp_30454 l : K₂) = aeval (Sum.elim ζ₂ β₂) (G.law j₀ l) := fun l => by
    rw [combinatorics_graph_exists_lem_98, h_step_hyp_39884]
  have h_step_hyp_23040 : ∀ l, h_step_hyp_27436 (h_step_hyp_30454 l) = aeval (Sum.elim x fun l => h_step_hyp_27436 (h_step_hyp_37774 l)) (G.law j₀ l) := fun l => by
    rw [tr, h_log_le_hyp_706]
  have h_le_hyp_7132 : h_step_hyp_27436 (h_step_hyp_30454 o') ≠ 0 :=
    PolynomialRingsNs1556.polynomial_rings_ne_zero_lem_428 h_step_hyp_27436 (h_step_hyp_30454 o') (by rw [h_step_hyp_24358]; exact h_mem_hyp_1914) (by rw [h_step_hyp_24358]; exact hℓ)
  have h_step_hyp_61092 : ∀ l, h_step_hyp_27436 (h_step_hyp_63352 l) * h_step_hyp_27436 (h_step_hyp_30454 o') = h_step_hyp_27436 (h_step_hyp_30454 l) := fun l => by
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_mul, h_step_hyp_24358, h_step_hyp_24358]
    exact h_step_hyp_28838 l
  have hsub := G.sound L polynomialRingsDef_452 pb x _ hpx hpb j₀ o' (by rw [← h_step_hyp_23040]; exact h_le_hyp_7132)
  have hη : ((G.group L).sub polynomialRingsDef_452 pb).ConvexMeasureNs74 fun l => h_step_hyp_27436 (h_step_hyp_63352 l) := by
    have h := hsub.smul (inv_ne_zero h_le_hyp_7132)
    convert h using 1
    funext l
    show h_step_hyp_27436 (h_step_hyp_63352 l) = (h_step_hyp_27436 (h_step_hyp_30454 o'))⁻¹ * aeval (Sum.elim x fun l => h_step_hyp_27436 (h_step_hyp_37774 l)) (G.law j₀ l)
    rw [← h_step_hyp_23040, ← h_step_hyp_61092 l, mul_comm (h_step_hyp_27436 (h_step_hyp_63352 l)), ← mul_assoc, inv_mul_cancel₀ h_le_hyp_7132, one_mul]
  have h_step_hyp_17574 : ∀ (D : Derivation E L L) a, ω.value_2 a o' (fun l => h_step_hyp_27436 (h_step_hyp_63352 l)) D =
      ω.value_2 a h_eq_hyp_7248 x D - ω.value_2 a o (fun l => h_step_hyp_27436 (h_step_hyp_37774 l)) D :=
    fun D a => G.invariant L polynomialRingsDef_452 pb x _ _ h_eq_hyp_7248 o o' hpx hpb hη hxc hbc h_step_hyp_33820 a (D.restrictScalars k)
  have hbL : ∀ (D : Derivation E L L) j, ∑ a, lam j a • ω.value_2 a o (fun l => h_step_hyp_27436 (h_step_hyp_37774 l)) D = 0 := by
    intro D j
    have hs := h_step_hyp_14554 S h_eq_hyp_2298 h_le_hyp_6578
      (fun l => ∑ a, lam j a • aeval h_step_hyp_37774 (map (algebraMap k E) (ω.c a o l))) (fun D₀ => ?_) L h_step_hyp_27436 D
    · rw [PolynomialRingsNs1556.sum_eq_lem_1570]
      simp only [map_sum, map_smul, tr] at hs
      exact hs
    · have h := hB D₀ j
      rw [PolynomialRingsNs1556.sum_eq_lem_1570] at h
      simpa [combinatorics_graph_exists_lem_98, h_step_hyp_37774] using h
  have h_eq_hyp_2760 : ∀ (D : Derivation E L L) l, D (h_step_hyp_27436 (h_step_hyp_63352 l)) = ∑ j, h_step_hyp_27436 ⟨A l j, h_step_hyp_146 l j⟩ *
      ∑ a, lam j a • ω.value_2 a o' (fun l => h_step_hyp_27436 (h_step_hyp_63352 l)) D + ∑ s, h_step_hyp_27436 ⟨B l s, hBS l s⟩ * D (h_step_hyp_27436 (h_step_hyp_63352 (σ s))) := by
    intro D l
    let h_step_hyp_42770 : Fin p → Fin (r + 1) → S := fun j l' =>
      ∑ a, lam j a • aeval h_step_hyp_63352 (map (algebraMap k E) (ω.c a o' l'))
    have h := PolynomialRingsNs1556.matrix_linear_eq_lem_4858 S h_step_hyp_27436 z' h_step_hyp_3496 (fun a' ha' D => h_step_hyp_57388 S h_step_hyp_3496 h_step_hyp_52204 a' ha' L h_step_hyp_27436 D) l
      (fun j => ⟨A l j, h_step_hyp_146 l j⟩) h_step_hyp_42770 σ (fun s => ⟨B l s, hBS l s⟩) (fun D₀ => ?_) D
    · simp only [h_step_hyp_42770, map_sum, map_smul, tr] at h
      simp only [PolynomialRingsNs1556.sum_eq_lem_1570]
      exact h
    · rw [coreArithmeticDef_2274 D₀ l]
      simp only [h_step_hyp_42770, PolynomialRingsNs1556.sum_eq_lem_1570, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, combinatorics_graph_exists_lem_98]
      rfl
  refine ⟨o', fun l => h_step_hyp_27436 (h_step_hyp_63352 l), h_step_hyp_33820, fun O hE h_eq_hyp_5250 h_poly_hyp_98 l => ?_, fun D => ⟨fun j => ?_, fun hD l => ?_⟩⟩
  · refine h_mem_hyp_22 O (fun y => ?_) ?_ (h_step_hyp_63352 l)
    · obtain ⟨G', hG'⟩ := y.2
      have hy : y = (aeval (Sum.elim t ζ₂)).rangeRestrict G' := Subtype.ext hG'.symm
      show φ y ∈ O
      rw [hy, h_step_hyp_12420]
      exact PolynomialRingsNs1556.artin_galois_mem_of_mvpoly_poly_lem_90 O hE _ (fun v => by rcases v with s | l'; exacts [hE (c s), h_eq_hyp_5250 l']) G'
    · show (φ f)⁻¹ ∈ O
      rw [h_ne_zero_hyp_570]
      exact h_poly_hyp_98
  · simp only [h_step_hyp_17574, smul_sub, Finset.sum_sub_distrib, hbL D j, sub_zero]
  · have hθ : ∀ j, ∑ a, lam j a • ω.value_2 a o' (fun l => h_step_hyp_27436 (h_step_hyp_63352 l)) D = 0 := fun j => by
      simp only [h_step_hyp_17574, smul_sub, Finset.sum_sub_distrib, hbL D j, sub_zero]
      exact hD j
    have matrix_linear_exists_lem_1318 : ∀ s, D (h_step_hyp_27436 (h_step_hyp_63352 (σ s))) = 0 := fun s => by rw [h_step_hyp_2088 s]; exact D.map_algebraMap _
    show D (h_step_hyp_27436 (h_step_hyp_63352 l)) = 0
    rw [h_eq_hyp_2760 D l]
    simp [hθ, matrix_linear_exists_lem_1318]

end Corollaries.LogCotangent
