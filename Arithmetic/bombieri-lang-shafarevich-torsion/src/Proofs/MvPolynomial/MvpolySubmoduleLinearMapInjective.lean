module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule23
public import Mathlib.Algebra.MonoidAlgebra.Grading

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs41.MvpolySubmoduleNs

open MvPolynomial

variable {ι B : Type*} [CommRing B]

section Laurent

theorem aux_injective_lem_78 : Function.Injective (auxDef_4238 ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [auxDef_4238] using congrFun h i

theorem le_of_mvpoly_coeff_lem_7 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mvpolyRingHomDef_11 ι B p).coeff.support) (i : ι) : 0 ≤ a i := by
  classical
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact Int.natCast_nonneg (d i)

theorem aux_eq_lem_5526 [Finite ι] (f : auxDef_7772 ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, mvpolyRingHomDef_11 ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ aux_injective_lem_78 f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [auxDef_4238, hf a ha i]

theorem coeff_mem_lem_11 {b a : ι → ℤ} {f : auxDef_7772 ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

theorem aux_eq_lem_2123 (d : ι →₀ ℕ) (r : B) :
    mvpolyRingHomDef_11 ι B (monomial d r) = AddMonoidAlgebra.single (auxDef_4238 ι d) r := by
  simp only [mvpolyRingHomDef_11, AddMonoidAlgebra.mapDomainRingHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

def submoduleFinsetDef_10 (J : Finset ι) : Submodule B (auxDef_7772 ι B) :=
  AddMonoidAlgebra.supported B B {a | ∀ i ∉ J, 0 ≤ a i}

theorem iff_of_finset_lem_26 {J : Finset ι} {f : auxDef_7772 ι B} :
    f ∈ submoduleFinsetDef_10 J ↔ AuxNs6681 J f := by
  simp [submoduleFinsetDef_10, AddMonoidAlgebra.mem_supported, Set.subset_def, AuxNs6681]

theorem of_mvpoly_finset_lem_16 (J : Finset ι) (p : MvPolynomial ι B) :
    AuxNs6681 J (mvpolyRingHomDef_11 ι B p) :=
  fun _ ha i _ => le_of_mvpoly_coeff_lem_7 ha i

theorem of_finset_lem_276 {J : Finset ι} {b : ι → ℤ} (hb : ∀ i ∉ J, 0 ≤ b i) (r : B) :
    AuxNs6681 J (AddMonoidAlgebra.single b r) := fun a ha i hi => by
  rw [AddMonoidAlgebra.coeff_single] at ha
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
  exact hb i hi

theorem of_finset_lem_327 {J : Finset ι} {b : ι → ℤ} (hb : ∀ i ∉ J, 0 ≤ b i)
    {f : auxDef_7772 ι B} (hf : AuxNs6681 J f) : AuxNs6681 J (AddMonoidAlgebra.single b 1 * f) :=
  fun a ha i hi => by
    have h1 := hf _ (coeff_mem_lem_11 ha) i hi
    have h2 := hb i hi
    simp only [Pi.add_apply, Pi.neg_apply] at h1
    omega

variable [DecidableEq ι]

def finsetDef_73 (J : Finset ι) (N : ℤ) : ι → ℤ := fun i => if i ∈ J then N else 0

theorem le_of_finset_lem_21 {J : Finset ι} (N : ℤ) : ∀ i ∉ J, 0 ≤ (-finsetDef_73 J N) i :=
  fun i hi => by simp [finsetDef_73, hi]

omit [DecidableEq ι] in
theorem coeff_le_lem_12 [Finite ι] (f : auxDef_7772 ι B) :
    ∃ N : ℕ, ∀ a ∈ f.coeff.support, ∀ i, -a i ≤ N := by
  have := Fintype.ofFinite ι
  exact ⟨f.coeff.support.sup fun a => Finset.univ.sup fun i => (-a i).toNat, fun a ha i => by
    have h1 : (-a i).toNat ≤ Finset.univ.sup fun i => (-a i).toNat :=
      Finset.le_sup (f := fun i => (-a i).toNat) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat) ha
    omega⟩

theorem eq_of_finset_coeff_lem_2 [Finite ι] {J : Finset ι} {f : auxDef_7772 ι B}
    (hf : AuxNs6681 J f) {N : ℕ} (hN : ∀ a ∈ f.coeff.support, ∀ i, -a i ≤ N) :
    ∃ p, f = AddMonoidAlgebra.single (-finsetDef_73 J N) 1 * mvpolyRingHomDef_11 ι B p := by
  have aux_sym_2555 : ∀ a ∈ (AddMonoidAlgebra.single (finsetDef_73 J N) 1 * f).coeff.support, ∀ i,
      0 ≤ a i := by
    intro a ha i
    have ha' := coeff_mem_lem_11 ha
    by_cases hi : i ∈ J
    · have := hN _ ha' i
      simp only [Pi.add_apply, Pi.neg_apply, finsetDef_73, hi, ite_true] at this
      omega
    · have := hf _ ha' i hi
      simpa [finsetDef_73, hi] using this
  obtain ⟨p, hp⟩ := aux_eq_lem_5526 _ aux_sym_2555
  refine ⟨p, ?_⟩
  rw [hp, ← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
    ← AddMonoidAlgebra.one_def, one_mul]

theorem mvpoly_eq_of_finset_lem_13 [Finite ι] {n : ℕ} {J : Finset ι} (v : Fin n → auxDef_7772 ι B)
    (aux_sym_6589 : ∀ l, AuxNs6681 J (v l)) : ∃ (N : ℕ) (p : Fin n → MvPolynomial ι B),
      v = AddMonoidAlgebra.single (-finsetDef_73 J N) (1 : B) • (mvpolyRingHomDef_11 ι B ∘ p) := by
  choose N hN using fun l => coeff_le_lem_12 (v l)
  have hle : ∀ l, ∀ a ∈ (v l).coeff.support, ∀ i, -a i ≤ ((∑ l, N l : ℕ) : ℤ) :=
    fun l a ha i => (hN l a ha i).trans (by
      exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  choose p hp using fun l => eq_of_finset_coeff_lem_2 (aux_sym_6589 l) (hle l)
  exact ⟨_, p, funext hp⟩

end Laurent

section Grading

variable [Fintype ι]

def finsetSumDef_3 : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

abbrev submoduleDef_100 (m : ℤ) : Submodule B (auxDef_7772 ι B) :=
  AddMonoidAlgebra.gradeBy B (finsetSumDef_3 (ι := ι)) m

theorem aux_iff_lem_1304 {m : ℤ} {f : auxDef_7772 ι B} :
    coeffSumDef_3 m f ↔ f ∈ submoduleDef_100 m := by
  simp [coeffSumDef_3, AddMonoidAlgebra.mem_gradeBy_iff, Set.subset_def, finsetSumDef_3]

def linearMapDef_98 (m : ℤ) : auxDef_7772 ι B →ₗ[B] auxDef_7772 ι B :=
  (submoduleDef_100 m).subtype ∘ₗ DirectSum.component B ℤ (fun i => submoduleDef_100 (B := B) i) m ∘ₗ
    (DirectSum.decomposeLinearEquiv (submoduleDef_100 (ι := ι) (B := B))).toLinearMap

theorem aux_lem_31017 (m : ℤ) (f : auxDef_7772 ι B) :
    linearMapDef_98 m f =
      (DirectSum.decompose (submoduleDef_100 (ι := ι) (B := B)) f m : auxDef_7772 ι B) :=
  rfl

theorem aux_mem_lem_840 (m : ℤ) (f : auxDef_7772 ι B) : linearMapDef_98 m f ∈ submoduleDef_100 m := by
  rw [aux_lem_31017]
  exact SetLike.coe_mem _

theorem aux_eq_lem_10820 {m : ℤ} {f : auxDef_7772 ι B} (h : f ∈ submoduleDef_100 m) :
    linearMapDef_98 m f = f := by
  rw [aux_lem_31017, DirectSum.decompose_of_mem_same _ h]

theorem aux_eq_lem_13204 {n m : ℤ} {a : auxDef_7772 ι B} (f : auxDef_7772 ι B)
    (ha : a ∈ submoduleDef_100 n) : linearMapDef_98 (n + m) (a * f) = a * linearMapDef_98 m f := by
  rw [aux_lem_31017, aux_lem_31017,
    DirectSum.coe_decompose_mul_add_of_left_mem _ ha]

theorem of_finset_lem_297 {J : Finset ι} (m : ℤ) {f : auxDef_7772 ι B} (hf : AuxNs6681 J f) :
    AuxNs6681 J (linearMapDef_98 m f) := by
  have key : submoduleFinsetDef_10 J ≤ (submoduleFinsetDef_10 J).comap (linearMapDef_98 (B := B) m) := by
    conv_lhs => rw [submoduleFinsetDef_10, AddMonoidAlgebra.supported_eq_span_single]
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have hs : AddMonoidAlgebra.single a (1 : B) ∈ submoduleDef_100 (finsetSumDef_3 a) :=
      AddMonoidAlgebra.single_mem_gradeBy _ _ _
    rw [SetLike.mem_coe, Submodule.mem_comap]
    by_cases h : finsetSumDef_3 a = m
    · subst h
      rw [aux_eq_lem_10820 hs]
      exact iff_of_finset_lem_26.2 (of_finset_lem_276 ha 1)
    · rw [aux_lem_31017, DirectSum.decompose_of_mem_ne _ hs h]
      exact zero_mem _
  exact iff_of_finset_lem_26.1 (key (iff_of_finset_lem_26.2 hf))

theorem mem_of_mvpoly_lem_120 {p : MvPolynomial ι B} {n : ℕ}
    (h : p.IsHomogeneous n) : mvpolyRingHomDef_11 ι B p ∈ submoduleDef_100 n := by
  classical
  rw [← aux_iff_lem_1304]
  intro a ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hw : Finsupp.degree d = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (Finsupp.mem_support_iff.1 hd)
  rw [← hw, Finsupp.degree_eq_sum]
  simp [auxDef_4238]

end Grading

end aux_sym_5167.aux_sym_6953.AuxNs41.MvpolySubmoduleNs
