module
public import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs882
open MvPolynomial WittJetPolynomials

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem witt_subspace_eq_lem_1726 (a b : CombinatoricsGraphNs4 dep) : absDef_436 p (a + b) = absDef_436 p a + absDef_436 p b :=
  funext fun _ => map_add _ a b

theorem witt_subspace_eq_zero_lem_90 : absDef_436 p (0 : CombinatoricsGraphNs4 dep) = 0 :=
  funext fun _ => map_zero _

theorem witt_subspace_eq_lem_458 (v : ConvexMeasureNs106 dep) (l : ι) :
    absDef_436 p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 :=
  PolynomialRingsNs590.witt_subspace_eq_lem_186 _ v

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
    (monomial I (monomial a c) : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) ∈ (schemesCurvesDef_280 p dep K l).F (absDef_436 p a l + absDef_436 p I l : ℕ) := by
  intro I' a' ha
  rw [coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  · simp at ha

variable [Fact p.Prime]

theorem witt_subspace_mem_lem_208 (l : ι) (v : ConvexMeasureNs106 dep) :
    core_arithmetic_eq_of_prime_lem_4 p dep K (X v) ∈ (schemesCurvesDef_280 p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have IsPolyCoeffNatDegLePred6 : ∀ t : ConvexMeasureNs106 dep, ((absDef_436 p (Finsupp.single t 1) l : ℕ) : ℤ) =
      (if t.1.1 = l then 1 else 0) * (p : ℤ) ^ t.1.2 := by
    intro t
    rw [witt_subspace_eq_lem_458]
    split_ifs <;> simp
  have hw : LinearRecurrenceNs54 (schemesCurvesDef_280 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) (threeSiteGhzOrWittVar p dep K v.1.1)) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := witt_subspace_mem_lem_4 (p := p) l 0 (Finsupp.single (wittSubspaceDef_22 _ i hi') 1) (1 : K)
    rw [witt_subspace_eq_zero_lem_90, Pi.zero_apply, add_zero, IsPolyCoeffNatDegLePred6] at h
    rw [WittVector.map_coeff, witt_coeff_eq_lem_34 hi']
    exact h
  have he : LinearRecurrenceNs54 (schemesCurvesDef_280 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2 (threeSiteGhzOrWittVar p dep (CoreArithmeticNs16 K dep) v.1.1) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := witt_subspace_mem_lem_4 (p := p) l (Finsupp.single (wittSubspaceDef_22 _ i hi') 1) 0 (1 : K)
    rw [witt_subspace_eq_zero_lem_90, Pi.zero_apply, zero_add, IsPolyCoeffNatDegLePred6] at h
    rw [witt_coeff_eq_lem_34 hi']
    exact h
  have h := (hw.add he) v.1.2 le_rfl
  rw [witt_coeff_eq_lem_42]
  convert h using 2
  split_ifs <;> simp

theorem witt_subspace_mem_lem_100 (l : ι) (b : CombinatoricsGraphNs4 dep) (c : K) :
    core_arithmetic_eq_of_prime_lem_4 p dep K (monomial b c) ∈ (schemesCurvesDef_280 p dep K l).F (absDef_436 p b l) := by
  have hC : ∀ c : K, algebraMap K (CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) c ∈ (schemesCurvesDef_280 p dep K l).F 0 := fun c => by
    have h := witt_subspace_mem_lem_4 (p := p) l (0 : CombinatoricsGraphNs4 dep) 0 c
    rw [witt_subspace_eq_zero_lem_90] at h
    exact h
  rw [aeval_unique (core_arithmetic_eq_of_prime_lem_4 p dep K)]
  refine FilteredRingGrading.mvpoly_poly_supp_eq_lem _ hC (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => witt_subspace_mem_lem_208 l v) fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact supp_sum_mem_lem_52 b

theorem supp_exists_of_coeff_lem {I a : CombinatoricsGraphNs4 dep} {Q : CoreArithmeticNs16 K dep} (ha : a ∈ ((core_arithmetic_eq_of_prime_lem_4 p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, absDef_436 p b = absDef_436 p a + absDef_436 p I := by
  rw [Q.as_sum, map_sum, coeff_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (witt_subspace_mem_lem_100 l b _ I a hab).symm

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs882
