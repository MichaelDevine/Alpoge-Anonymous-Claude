module
public import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs882
open MvPolynomial WittJetPolynomials

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem witt_subspace_eq_lem_1726 (a b : CombinatoricsGraphNs4 dep) : absDef_436 p (a + b) = absDef_436 p a + absDef_436 p b := by
  ext l; exact map_add (Finsupp.weight _) a b

theorem witt_subspace_eq_zero_lem_90 : absDef_436 p (0 : CombinatoricsGraphNs4 dep) = 0 := by
  ext l; exact map_zero (Finsupp.weight _)

theorem witt_subspace_eq_lem_458 (v : ConvexMeasureNs106 dep) (l : ι) :
    absDef_436 p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  rw [absDef_436, Finsupp.weight_single, one_smul]

variable (p dep K) in
def schemesCurvesDef_280 (l : ι) : FilteredRingGrading (CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) where
  F x :=
    { carrier := {G | ∀ I, ∀ a ∈ (G.coeff I).support, ((absDef_436 p a l + absDef_436 p I l : ℕ) : ℤ) = x}
      zero_mem' := fun I a ha => by simp at ha
      add_mem' := fun {G H} hG hH I a ha => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        exacts [hG I a h, hH I a h]
      neg_mem' := fun {G} hG I a ha => hG I a (by simpa using ha) }
  one := by
    intro I a ha
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [← C_1] at ha
      rw [PolynomialRingsNs590.mvpoly_poly_supp_eq_zero_lem_12 ha, witt_subspace_eq_zero_lem_90]
      simp
    · simp at ha
  mul := by
    intro x y G H hG hH I a ha
    rw [coeff_mul] at ha
    obtain ⟨⟨I₁, I₂⟩, hI, ha'⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha')
    have hI' : I₁ + I₂ = I := by simpa using hI
    rw [← hG I₁ a₁ h₁, ← hH I₂ a₂ h₂, ← hI', witt_subspace_eq_lem_1726, witt_subspace_eq_lem_1726]
    simp only [Pi.add_apply]
    push_cast
    ring

theorem witt_subspace_mem_lem_4 (l : ι) (I a : CombinatoricsGraphNs4 dep) (c : K) :
    (monomial I (monomial a c) : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) ∈
      (schemesCurvesDef_280 p dep K l).F (absDef_436 p a l + absDef_436 p I l : ℕ) := by
  intro J b hb
  have matrix_eq_zero_lem_168 : I = J := by_contra fun hIJ => by simp [coeff_monomial, hIJ] at hb
  subst matrix_eq_zero_lem_168
  rw [coeff_monomial, if_pos rfl] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem witt_subspace_mem_lem_98 {l : ι} {I a : CombinatoricsGraphNs4 dep} {c : K} {x : ℤ}
    (h : ((absDef_436 p a l + absDef_436 p I l : ℕ) : ℤ) = x) :
    (monomial I (monomial a c) : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) ∈ (schemesCurvesDef_280 p dep K l).F x := by
  rw [← h]
  exact witt_subspace_mem_lem_4 l I a c

variable [Fact p.Prime]

theorem witt_subspace_mem_lem_208 (l : ι) (v : ConvexMeasureNs106 dep) :
    core_arithmetic_eq_of_prime_lem_4 p dep K (X v) ∈ (schemesCurvesDef_280 p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have IsPolyCoeffNatDegLePred6 : ∀ i (hi : i < dep v.1.1), ((absDef_436 p (Finsupp.single (wittSubspaceDef_22 _ i hi) 1) l : ℕ) : ℤ) =
      (if v.1.1 = l then 1 else 0) * (p : ℤ) ^ i := fun i hi => by
    rw [witt_subspace_eq_lem_458]
    by_cases h : v.1.1 = l <;> simp [wittSubspaceDef_22, h]
  have h₁ : LinearRecurrenceNs54 (schemesCurvesDef_280 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) (threeSiteGhzOrWittVar p dep K v.1.1)) := fun i hi => by
    have hi' := hi.trans_lt v.2
    rw [WittVector.map_coeff, witt_coeff_eq_lem_34 hi']
    exact witt_subspace_mem_lem_98 (I := 0) (a := Finsupp.single (wittSubspaceDef_22 _ i hi') 1) (c := (1 : K))
      (by rw [witt_subspace_eq_zero_lem_90, Pi.zero_apply, add_zero, IsPolyCoeffNatDegLePred6])
  have h₂ : LinearRecurrenceNs54 (schemesCurvesDef_280 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (threeSiteGhzOrWittVar p dep (CoreArithmeticNs16 K dep) v.1.1) := fun i hi => by
    have hi' := hi.trans_lt v.2
    rw [witt_coeff_eq_lem_34 hi']
    exact witt_subspace_mem_lem_98 (I := Finsupp.single (wittSubspaceDef_22 _ i hi') 1) (a := 0) (c := (1 : K))
      (by rw [witt_subspace_eq_zero_lem_90, Pi.zero_apply, zero_add, IsPolyCoeffNatDegLePred6])
  rw [witt_coeff_eq_lem_42]
  convert (h₁.add h₂) v.1.2 le_rfl using 2
  by_cases h : v.1.1 = l <;> simp [h]

theorem witt_subspace_mem_lem_100 (l : ι) (b : CombinatoricsGraphNs4 dep) (c : K) :
    core_arithmetic_eq_of_prime_lem_4 p dep K (monomial b c) ∈ (schemesCurvesDef_280 p dep K l).F (absDef_436 p b l) := by
  have hK : ∀ k : K, algebraMap K (CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) k ∈ (schemesCurvesDef_280 p dep K l).F 0 := fun k =>
    witt_subspace_mem_lem_98 (I := 0) (a := 0) (c := k) (by rw [witt_subspace_eq_zero_lem_90]; rfl)
  rw [aeval_unique (core_arithmetic_eq_of_prime_lem_4 p dep K)]
  refine FilteredRingGrading.mvpoly_poly_supp_eq_lem _ hK (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => witt_subspace_mem_lem_208 l v) fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  exact supp_sum_mem_lem_52 a

theorem supp_exists_of_coeff_lem {I a : CombinatoricsGraphNs4 dep} {Q : CoreArithmeticNs16 K dep} (ha : a ∈ ((core_arithmetic_eq_of_prime_lem_4 p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, absDef_436 p b = absDef_436 p a + absDef_436 p I := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum, coeff_sum] at ha
  obtain ⟨b, hb, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (witt_subspace_mem_lem_100 l b _ I a (mem_support_iff.2 coeff_ne_zero_of_val_lem)).symm

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs882
