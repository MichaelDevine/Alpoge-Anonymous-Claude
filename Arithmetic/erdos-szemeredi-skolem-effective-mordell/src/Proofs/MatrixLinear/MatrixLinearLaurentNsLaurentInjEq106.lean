module
public import Proofs.MatrixLinear.MatrixLinearNs8MatrixLinear856
public import Mathlib.Algebra.MonoidAlgebra.Grading

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8.MatrixLinearLaurentNs

open MvPolynomial

variable {ι B : Type*} [CommRing B]

section Laurent

theorem inj_eq_lem_106 : Function.Injective (matrixLinearDef_472 ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [matrixLinearDef_472] using congrFun h i

theorem matrix_linear_le_of_mvpoly_poly_lem_22 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mvpolyPolyDef_992 ι B p).coeff.support) (i : ι) : 0 ≤ a i := by
  classical
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact Int.natCast_nonneg (d i)

theorem combinatorics_graph_exists_of_supp_coeff_lem [Finite ι] (f : matrixLinearDef_856 ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, mvpolyPolyDef_992 ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ inj_eq_lem_106 f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [matrixLinearDef_472, hf a ha i]

theorem supp_coeff_mem_lem_6 {b a : ι → ℤ} {f : matrixLinearDef_856 ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

theorem matrix_linear_eq_lem_1688 (d : ι →₀ ℕ) (r : B) :
    mvpolyPolyDef_992 ι B (monomial d r) = AddMonoidAlgebra.single (matrixLinearDef_472 ι d) r := by
  simp only [mvpolyPolyDef_992, AddMonoidAlgebra.mapDomainRingHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

def IsSubmoduleSuppAbsIffPred (J : Finset ι) : Submodule B (matrixLinearDef_856 ι B) :=
  AddMonoidAlgebra.supported B B {a | ∀ i ∉ J, 0 ≤ a i}

theorem matrix_linear_iff_lem_460 {J : Finset ι} {f : matrixLinearDef_856 ι B} :
    f ∈ IsSubmoduleSuppAbsIffPred J ↔ ConvexMeasureConeNs26 J f := by
  simp [IsSubmoduleSuppAbsIffPred, AddMonoidAlgebra.mem_supported, Set.subset_def, ConvexMeasureConeNs26]

theorem matrix_linear_prop_of_mvpoly_poly_lem_372 (J : Finset ι) (p : MvPolynomial ι B) :
    ConvexMeasureConeNs26 J (mvpolyPolyDef_992 ι B p) :=
  fun _ ha i _ => matrix_linear_le_of_mvpoly_poly_lem_22 ha i

theorem matrix_linear_prop_lem_1770 {J : Finset ι} {b : ι → ℤ} (hb : ∀ i ∉ J, 0 ≤ b i) (r : B) :
    ConvexMeasureConeNs26 J (AddMonoidAlgebra.single b r) := fun a ha i hi => by
  rw [AddMonoidAlgebra.coeff_single] at ha
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
  exact hb i hi

theorem matrix_linear_prop_lem_2036 {J : Finset ι} {b : ι → ℤ} (hb : ∀ i ∉ J, 0 ≤ b i)
    {f : matrixLinearDef_856 ι B} (hf : ConvexMeasureConeNs26 J f) : ConvexMeasureConeNs26 J (AddMonoidAlgebra.single b 1 * f) :=
  fun a ha i hi => by
    have h1 := hf _ (supp_coeff_mem_lem_6 ha) i hi
    have h2 := hb i hi
    simp only [Pi.add_apply, Pi.neg_apply] at h1
    omega

variable [DecidableEq ι]

def IsMatrixLinearLePred22 (J : Finset ι) (N : ℤ) : ι → ℤ := fun i => if i ∈ J then N else 0

theorem supp_coeff_exists_lem_2 {J : Finset ι} (N : ℤ) : ∀ i ∉ J, 0 ≤ (-IsMatrixLinearLePred22 J N) i :=
  fun i hi => by simp [IsMatrixLinearLePred22, hi]

omit [DecidableEq ι] in
theorem supp_coeff_le_lem [Finite ι] (f : matrixLinearDef_856 ι B) :
    ∃ N : ℕ, ∀ a ∈ f.coeff.support, ∀ i, -a i ≤ N := by
  have := Fintype.ofFinite ι
  exact ⟨f.coeff.support.sup fun a => Finset.univ.sup fun i => (-a i).toNat, fun a ha i => by
    have h1 : (-a i).toNat ≤ Finset.univ.sup fun i => (-a i).toNat :=
      Finset.le_sup (f := fun i => (-a i).toNat) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat) ha
    omega⟩

theorem matrix_linear_exists_of_supp_coeff_lem [Finite ι] {J : Finset ι} {f : matrixLinearDef_856 ι B}
    (hf : ConvexMeasureConeNs26 J f) {N : ℕ} (hN : ∀ a ∈ f.coeff.support, ∀ i, -a i ≤ N) :
    ∃ p, f = AddMonoidAlgebra.single (-IsMatrixLinearLePred22 J N) 1 * mvpolyPolyDef_992 ι B p := by
  have sum_le_lem_332 : ∀ a ∈ (AddMonoidAlgebra.single (IsMatrixLinearLePred22 J N) 1 * f).coeff.support, ∀ i,
      0 ≤ a i := by
    intro a ha i
    have ha' := supp_coeff_mem_lem_6 ha
    by_cases hi : i ∈ J
    · have := hN _ ha' i
      simp only [Pi.add_apply, Pi.neg_apply, IsMatrixLinearLePred22, hi, ite_true] at this
      omega
    · have := hf _ ha' i hi
      simpa [IsMatrixLinearLePred22, hi] using this
  obtain ⟨p, hp⟩ := combinatorics_graph_exists_of_supp_coeff_lem _ sum_le_lem_332
  refine ⟨p, ?_⟩
  rw [hp, ← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
    ← AddMonoidAlgebra.one_def, one_mul]

theorem mvpoly_poly_exists_lem_268 [Finite ι] {n : ℕ} {J : Finset ι} (v : Fin n → matrixLinearDef_856 ι B)
    (core_arithmetic_eq_lem_15176 : ∀ l, ConvexMeasureConeNs26 J (v l)) : ∃ (N : ℕ) (p : Fin n → MvPolynomial ι B),
      v = AddMonoidAlgebra.single (-IsMatrixLinearLePred22 J N) (1 : B) • (mvpolyPolyDef_992 ι B ∘ p) := by
  choose N hN using fun l => supp_coeff_le_lem (v l)
  have hle : ∀ l, ∀ a ∈ (v l).coeff.support, ∀ i, -a i ≤ ((∑ l, N l : ℕ) : ℤ) :=
    fun l a ha i => (hN l a ha i).trans (by
      exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  choose p hp using fun l => matrix_linear_exists_of_supp_coeff_lem (core_arithmetic_eq_lem_15176 l) (hle l)
  exact ⟨_, p, funext hp⟩

end Laurent

section Grading

variable [Fintype ι]

def matrixLinearDef_32 : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

abbrev submoduleDef_234 (m : ℤ) : Submodule B (matrixLinearDef_856 ι B) :=
  AddMonoidAlgebra.gradeBy B (matrixLinearDef_32 (ι := ι)) m

theorem matrix_linear_iff_lem_800 {m : ℤ} {f : matrixLinearDef_856 ι B} :
    IsSuppCoeffSumMemPred m f ↔ f ∈ submoduleDef_234 m := by
  simp [IsSuppCoeffSumMemPred, AddMonoidAlgebra.mem_gradeBy_iff, Set.subset_def, matrixLinearDef_32]

def matrixLinearDef_1184 (m : ℤ) : matrixLinearDef_856 ι B →ₗ[B] matrixLinearDef_856 ι B :=
  (submoduleDef_234 m).subtype ∘ₗ DirectSum.component B ℤ (fun i => submoduleDef_234 (B := B) i) m ∘ₗ
    (DirectSum.decomposeLinearEquiv (submoduleDef_234 (ι := ι) (B := B))).toLinearMap

theorem matrix_linear_eq_lem_13068 (m : ℤ) (f : matrixLinearDef_856 ι B) :
    matrixLinearDef_1184 m f =
      (DirectSum.decompose (submoduleDef_234 (ι := ι) (B := B)) f m : matrixLinearDef_856 ι B) :=
  rfl

theorem matrix_linear_mem_lem_852 (m : ℤ) (f : matrixLinearDef_856 ι B) : matrixLinearDef_1184 m f ∈ submoduleDef_234 m := by
  rw [matrix_linear_eq_lem_13068]
  exact SetLike.coe_mem _

theorem matrix_linear_eq_lem_9218 {m : ℤ} {f : matrixLinearDef_856 ι B} (h : f ∈ submoduleDef_234 m) :
    matrixLinearDef_1184 m f = f := by
  rw [matrix_linear_eq_lem_13068, DirectSum.decompose_of_mem_same _ h]

theorem matrix_linear_eq_lem_11234 {n m : ℤ} {a : matrixLinearDef_856 ι B} (f : matrixLinearDef_856 ι B)
    (ha : a ∈ submoduleDef_234 n) : matrixLinearDef_1184 (n + m) (a * f) = a * matrixLinearDef_1184 m f := by
  rw [matrix_linear_eq_lem_13068, matrix_linear_eq_lem_13068,
    DirectSum.coe_decompose_mul_add_of_left_mem _ ha]

theorem matrix_linear_prop_lem_1880 {J : Finset ι} (m : ℤ) {f : matrixLinearDef_856 ι B} (hf : ConvexMeasureConeNs26 J f) :
    ConvexMeasureConeNs26 J (matrixLinearDef_1184 m f) := by
  have key : IsSubmoduleSuppAbsIffPred J ≤ (IsSubmoduleSuppAbsIffPred J).comap (matrixLinearDef_1184 (B := B) m) := by
    conv_lhs => rw [IsSubmoduleSuppAbsIffPred, AddMonoidAlgebra.supported_eq_span_single]
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have hs : AddMonoidAlgebra.single a (1 : B) ∈ submoduleDef_234 (matrixLinearDef_32 a) :=
      AddMonoidAlgebra.single_mem_gradeBy _ _ _
    rw [SetLike.mem_coe, Submodule.mem_comap]
    by_cases h : matrixLinearDef_32 a = m
    · subst h
      rw [matrix_linear_eq_lem_9218 hs]
      exact matrix_linear_iff_lem_460.2 (matrix_linear_prop_lem_1770 ha 1)
    · rw [matrix_linear_eq_lem_13068, DirectSum.decompose_of_mem_ne _ hs h]
      exact zero_mem _
  exact matrix_linear_iff_lem_460.1 (key (matrix_linear_iff_lem_460.2 hf))

theorem matrix_linear_mem_of_mvpoly_poly_lem_230 {p : MvPolynomial ι B} {n : ℕ}
    (h : p.IsHomogeneous n) : mvpolyPolyDef_992 ι B p ∈ submoduleDef_234 n := by
  classical
  rw [← matrix_linear_iff_lem_800]
  intro a ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hw : Finsupp.degree d = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (Finsupp.mem_support_iff.1 hd)
  rw [← hw, Finsupp.degree_eq_sum]
  simp [matrixLinearDef_472]

end Grading

end Arithmetic2.AbelianHeights.MatrixLinearNs8.MatrixLinearLaurentNs
