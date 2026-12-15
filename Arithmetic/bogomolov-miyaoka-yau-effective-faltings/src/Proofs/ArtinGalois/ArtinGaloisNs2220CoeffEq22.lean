import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmeticEq

noncomputable section

namespace Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220

open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace ArtinGaloisNs638

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

theorem coeff_eq_lem_22 (ρ : R →+* R') (y : R⸨X⸩) (n : ℤ) : (y.map ρ).coeff n = ρ (y.coeff n) := rfl

theorem matrix_eq_lem_46 (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (ρ' : R' →+* R'') :
    (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

theorem mvpoly_poly_iff_lem_8 (C : CoreArithmeticNs2430 R g) : C.map (RingHom.id R) = C := rfl

theorem map_mul' (ρ : R →+* R') (x y : R⸨X⸩) : (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem ideal_mem_of_mvpoly_poly_lem_50 (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') {y : R⸨X⸩}
    (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y.map ρ ∈ Submodule.span R' (Set.range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    have h : (0 : R⸨X⸩).map ρ = 0 := by ext n; simp
    rw [h]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h : (x + y).map ρ = x.map ρ + y.map ρ := by ext n; simp
    rw [h]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h : (a • x).map ρ = ρ a • x.map ρ := by ext n; simp
    rw [h]; exact Submodule.smul_mem _ _ hx

theorem artin_galois_prop_lem_444 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (ρ : R →+* R') : (C.map ρ).CoreArithmeticModelNs where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one]; ext n
    rw [coeff_eq_lem_22, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj]; ext n; simp
  mvpoly_poly_submodule_exists_lem_28 j hj i hi := by
    show ρ ((C.f j).coeff _) = _
    rw [hC.mvpoly_poly_submodule_exists_lem_28 j hj i hi]; split_ifs <;> simp
  mul i j := by
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← map_mul']
    exact ideal_mem_of_mvpoly_poly_lem_50 C ρ (hC.mul i j)

theorem artin_galois_lt_lem_488 [Subsingleton R] (C : CoreArithmeticNs2430 R g) : C.PolynomialRingsNs74 ∧ IsUnit C.matrix_linear_eq_lem_128 :=
  ⟨⟨HahnSeries.ext (funext fun _ => Subsingleton.elim _ _), fun _ _ _ => Subsingleton.elim _ _⟩,
    isUnit_of_subsingleton _⟩

theorem artin_galois_eq_lem_1130 (cells : ConvexMeasureNs20) (hg : 0 < g) (ρ : R →+* R') (C : CoreArithmeticNs2430 R g) {ι : Type}
    (C' : ι → CoreArithmeticNs2430 R g) (hs : IsUnit (small g : R)) (hC : C.CoreArithmeticModelNs) (polynomial_rings_eq_lem_5442 : C.IsPolynomialRingsExistsPred114 C') :
    (C.map ρ).IsPolynomialRingsExistsPred114 fun a => (C' a).map ρ := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := polynomial_rings_eq_lem_5442.1 a
    have hSt := (cells.val_fld_4310 R g C hg hs hC).1 _ b (C' a) hb.1
    have h_eq_hyp_5892 : (C.map ρ).IsWittSubspaceExistsPred278 (C' a).card_le_of_prime_lem_16 (ρ ∘ b) ((C' a).map ρ) := hSt.2.2 R' ρ
    refine ⟨ρ ∘ b, h_eq_hyp_5892, ?_⟩
    by_cases hR' : Nontrivial R'
    · have : Nontrivial R := ρ.domain_nontrivial
      obtain ⟨P, m, hP⟩ := cells.val_fld_5328 R g C (C' a).card_le_of_prime_lem_16 hg hs hC
      have h1 := (hP R (RingHom.id R) b).1 ⟨C' a, by rw [mvpoly_poly_iff_lem_8]; exact hb⟩
      obtain ⟨C'', hC''⟩ : ∃ C'', (C.map ρ).CoreArithmeticNs3540 (C' a).card_le_of_prime_lem_16 (ρ ∘ b) C'' := by
        refine (hP R' ρ (ρ ∘ b)).2 ⟨?_, fun i => ?_⟩
        · have h := h1.1.map ρ
          rwa [MvPolynomial.eval₂_comp_left, RingHom.comp_id] at h
        · have h := congrArg ρ (h1.2 i)
          rwa [MvPolynomial.eval₂_comp_left, RingHom.comp_id, map_zero] at h
      have hs' : IsUnit (small g : R') := by simpa using hs.map ρ
      have he := ((cells.val_fld_4310 R' g (C.map ρ) hg hs' (artin_galois_prop_lem_444 hC ρ)).1 _ _ _
        hC''.1).2.1 _ h_eq_hyp_5892
      show ((C' a).map ρ).PolynomialRingsNs74 ∧ IsUnit ((C' a).map ρ).matrix_linear_eq_lem_128
      rw [he]; exact hC''.2
    · have : Subsingleton R' := not_nontrivial_iff_subsingleton.mp hR'
      exact artin_galois_lt_lem_488 _
  · rw [matrix_eq_lem_46] at hD
    obtain ⟨a, rfl⟩ := polynomial_rings_eq_lem_5442.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, rfl⟩

theorem artin_galois_exists_lem_904 (cells : ConvexMeasureNs20) (hg : 0 < g) {K : Type} [Field K] [CharZero K] (C : CoreArithmeticNs2430 K g)
    (hC : C.CoreArithmeticModelNs) (P : (K →+* K) → Prop)
    (hP : ∀ (L : Type) [Field L] [Algebra K L], FiniteDimensional K L →
      ∃ τ : L →+* K, P (τ.comp (algebraMap K L))) :
    ∃ τ : K →+* K, P τ ∧ ∃ (r : ℕ) (C' : Fin r → CoreArithmeticNs2430 K g), (C.map τ).IsPolynomialRingsExistsPred114 C' := by
  have hs : IsUnit (small g : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have : FaithfulSMul K (AlgebraicClosure K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap K (AlgebraicClosure K)).injective
  obtain ⟨T, hT⟩ := cells.val_fld_6004 K (AlgebraicClosure K) g C hg hs hC
  let L := IntermediateField.adjoin K (T : Set (AlgebraicClosure K))
  have hfd : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨r, C'', hC''⟩ := hT L.toSubalgebra (IntermediateField.subset_adjoin _ _)
  obtain ⟨τ, hτ⟩ := hP L hfd
  let i : L.toSubalgebra →+* L :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs' : IsUnit (small g : L.toSubalgebra) := by simpa using hs.map (algebraMap K L.toSubalgebra)
  have h := artin_galois_eq_lem_1130 cells hg (τ.comp i) _ C'' hs' (artin_galois_prop_lem_444 hC _) hC''
  rw [matrix_eq_lem_46] at h
  exact ⟨τ.comp (algebraMap K L), hτ, r, _, h⟩

end ArtinGaloisNs638

theorem ArtinGaloisNs638 : IsCoreArithmeticEqPred890 := by
  intro cells core_arithmetic_eq_lem_14054 g hg
  refine ⟨fun R R' ι _ _ ρ C C' hs hC polynomial_rings_eq_lem_5442 => ArtinGaloisNs638.artin_galois_eq_lem_1130 cells hg ρ C C' hs hC polynomial_rings_eq_lem_5442,
    fun G C hC => ?_⟩
  obtain ⟨τ, ⟨N, hN, hτ⟩, r, C', h⟩ := ArtinGaloisNs638.artin_galois_exists_lem_904 cells hg C hC
    (fun τ => ∃ N > 0, G.WittSubspaceNs156 N τ) fun L _ _ hfd => by
      obtain ⟨N, hN, τ, hτ⟩ := core_arithmetic_eq_lem_14054 G L hfd
      exact ⟨τ, N, hN, hτ⟩
  exact ⟨N, hN, τ, r, C', hτ, h⟩

end Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220
