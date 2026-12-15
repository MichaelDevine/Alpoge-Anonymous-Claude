import Proofs.MatrixLinear.WittSubspaceNs696DefsWittMvpolyPoly
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Taylor
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem witt_subspace_eq_lem_994 {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f
    : A →+* B)
    (z : ArtinGaloisNs1088 p ι A) : ArtinGaloisNs1088.map g (ArtinGaloisNs1088.map f z) = ArtinGaloisNs1088.map (g.comp f) z := by
  funext l
  ext j
  simp only [ArtinGaloisNs1088.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem witt_subspace_eq_lem_630 {A B : Type} [CommRing A] [CommRing B] (f : CoreArithmeticNs16 A dep →+* CoreArithmeticNs16 B dep)
    (hf : ∀ v, f (X v) = X v) : ArtinGaloisNs1088.map f (threeSiteGhzOrWittVar p dep A) = threeSiteGhzOrWittVar p dep B := by
  funext l
  ext1 j
  rw [ArtinGaloisNs1088.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [WittSubspaceNs882.witt_coeff_eq_lem_34 hj, WittSubspaceNs882.witt_coeff_eq_lem_34 hj, hf]
  · simp [threeSiteGhzOrWittVar, hj]

private theorem coeff_eq_lem_444 (x : ArtinGaloisNs1088 p ι S) (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) :
    (ev K dep (ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S dep) x + threeSiteGhzOrWittVar p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (core_arithmetic_eq_of_prime_lem_4 p dep K Q) =
      ev K dep (ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S dep) x + threeSiteGhzOrWittVar p dep S) Q := by
    rw [core_arithmetic_eq_of_prime_lem_4, witt_eq_lem_238, ArtinGaloisNs1088.witt_eq_lem_4, witt_subspace_eq_lem_994,
      witt_subspace_eq_lem_630 (A := CoreArithmeticNs16 K dep) (B := S) _ fun v => by
          rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => ?_
    rw [ArtinGaloisNs1088.map, ArtinGaloisNs1088.map, WittVector.map_coeff, WittVector.map_coeff, WittSubspaceNs882.witt_coeff_eq_lem_34 hj]
    exact (map_C _ _).trans (congrArg C (ideal_eq_lem_354 x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl
end Taylor

section Shift
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] {N :
    ℕ} (m : ℕ)
  (j₁ j₂ : Fin N)

private def mvpolyPolyDef_1316 : ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 S fun _ : Fin N => m + 1) :=
  fun l => if l = j₁ ∨ l = j₂ then threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) S l else 0

private def IsWittMvpolyPolyLtPred2 (z : ArtinGaloisNs1088 p (Fin N) (MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) S)) :
    ArtinGaloisNs1088 p (Fin N) (MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) (CoreArithmeticNs16 S fun _ : Fin N => m + 1)) :=
  ArtinGaloisNs1088.map ((mapAlgHom (IsScalarTower.toAlgHom K S (CoreArithmeticNs16 S fun _ : Fin N => m + 1)) :
      MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) S →ₐ[K]
        MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) (CoreArithmeticNs16 S fun _ : Fin N => m + 1)) : _ →+* _) z +
    ArtinGaloisNs1088.map ((IsScalarTower.toAlgHom K (CoreArithmeticNs16 S fun _ : Fin N => m + 1)
      (MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) (CoreArithmeticNs16 S fun _ : Fin N => m + 1)) :
      (CoreArithmeticNs16 S fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) (CoreArithmeticNs16 S fun _ :
          Fin N => m + 1)) :
        _ →+* _) (mvpolyPolyDef_1316 p S m j₁ j₂)

private def wittPrimeWittDef (u : Fin 2 → WittVector p S) : Fin 2 → WittVector p (CoreArithmeticNs16 S fun _ : Fin N => m +
    1) :=
  fun i => WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : Fin N => m + 1) (u
      i) + mvpolyPolyDef_1316 p S m j₁ j₂ (![j₁, j₂] i)
end Shift

section Extract
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {N m : ℕ} {j₁ j₂ : Fin N}

omit [Fact (Nat.Prime p)] in
private theorem witt_subspace_ne_lem_50 (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p (a.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p a :=
        by
  have h0 : IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p (a.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) = 0 := by
    rw [IsPrimeSpectrumIdealNormIdealExistsPred30, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at core_arithmetic_eq_lem_15176
    rw [matrixLinearDef_774, if_pos (by tauto), smul_zero]
  conv_rhs => rw [← Finsupp.filter_add_filter_not a fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂]
  unfold IsPrimeSpectrumIdealNormIdealExistsPred30 at h0 ⊢
  rw [map_add, h0, add_zero]

private theorem witt_subspace_eq_zero_of_supp_lem_6 {f : CombinatoricsGraphNs4 fun _ : Fin N => m + 1}
    (hf : ∀ v ∈ f.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) (h0 : IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p f = 0) : f = 0 := by
  rw [IsPrimeSpectrumIdealNormIdealExistsPred30, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h0
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finsupp.ne_iff.1 coeff_ne_zero_of_val_lem
  have hmem : v ∈ f.support := Finsupp.mem_support_iff.2 core_arithmetic_eq_lem_15176
  have h := h0 v hmem
  rw [matrixLinearDef_774, if_neg (not_or.2 (hf v hmem)), smul_eq_mul] at h
  exact core_arithmetic_eq_lem_15176 ((mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

omit [Fact (Nat.Prime p)] in
private theorem witt_subspace_eq_of_mvpoly_poly_lem_448 {S : Type} [CommRing S] [Algebra K S] (t : S)
    (z : ArtinGaloisNs1088 p (Fin N) (MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) S))
    (hz : ∀ v : ConvexMeasureNs106 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    ev K (fun _ : Fin N => m + 1) z (monomial a 1) = monomial a (t ^ ((m + 1) * IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁
        j₂ p a)) := by
  rw [ev, aeval_monomial, map_one, one_mul]
  have e : ∀ v ∈ a.support, ((z v.1.1).coeff v.1.2) ^ a v =
      C ((t ^ ((m + 1) * p ^ v.1.2)) ^ a v) * X v ^ a v := by
    intro v core_arithmetic_eq_lem_15176
    rw [hz v (ha v core_arithmetic_eq_lem_15176).1 (ha v core_arithmetic_eq_lem_15176).2, mul_pow, ← map_pow]
  refine (Finset.prod_congr rfl e).trans ?_
  rw [Finset.prod_mul_distrib, prod_X_pow_eq_monomial, ← map_prod, C_mul_monomial, mul_one]
  congr 1
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, IsPrimeSpectrumIdealNormIdealExistsPred30, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
  rw [matrixLinearDef_774, if_neg (not_or.2 (ha v core_arithmetic_eq_lem_15176)), smul_eq_mul]
  ring

private theorem witt_subspace_eq_of_supp_lem_10 (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1)
    (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    mvpolyPolyDef_1166 m j₁ j₂ K (monomial a 1) = monomial a 1 := by
  rw [mvpolyPolyDef_1166, aeval_monomial, map_one, one_mul]
  refine (Finset.prod_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_).trans prod_X_pow_eq_monomial
  dsimp only
  rw [if_neg (ha v core_arithmetic_eq_lem_15176).1, if_neg (ha v core_arithmetic_eq_lem_15176).2]

private theorem witt_subspace_eq_of_witt_mvpoly_lem_18 {S : Type} [CommRing S] [Algebra K S] (coeff_ne_zero_of_val_lem : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (z : ArtinGaloisNs1088 p (Fin N) (MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u
        1)
    (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) :
    ∃ q : CoreArithmeticNs16 K fun _ : Fin 2 => m + 1, mvpolyPolyDef_1166 m j₁ j₂ K (monomial a 1) = C q ∧
      ev K (fun _ : Fin 2 => m + 1) u q = constantCoeff (ev K (fun _ : Fin N => m + 1) z (monomial
          a 1)) := by
  refine ⟨∏ v ∈ a.support, X (⟨(if v.1.1 = j₁ then 0 else 1, v.1.2), v.2⟩ : ConvexMeasureNs106 fun _ : Fin 2 => m
      + 1) ^ a v,
    ?_, ?_⟩
  · rw [mvpolyPolyDef_1166, aeval_monomial, map_one, one_mul]
    refine (Finset.prod_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_).trans (map_prod C _ _).symm
    dsimp only
    refine (congrArg (· ^ a v) ?_).trans (map_pow C _ _).symm
    split_ifs with h h' <;> first | rfl | exact absurd ⟨h, h'⟩ (ha v core_arithmetic_eq_lem_15176)
  · have hR : ev K (fun _ : Fin N => m + 1) z (monomial a 1) = ∏ v ∈ a.support, ((z v.1.1).coeff
      v.1.2) ^ a v := by
      rw [ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [hR]
    refine (map_prod _ _ _).trans ((Finset.prod_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_).trans
        (map_prod _ _ _).symm)
    refine (map_pow _ _ _).trans ((congrArg (· ^ a v) ?_).trans (map_pow _ _ _).symm)
    refine (ideal_eq_lem_354 u _).trans ?_
    show (u (if v.1.1 = j₁ then 0 else 1)).coeff v.1.2 = constantCoeff ((z v.1.1).coeff v.1.2)
    rw [← WittVector.map_coeff]
    have hv' : v.1.1 = j₁ ∨ v.1.1 = j₂ := by have := ha v core_arithmetic_eq_lem_15176; tauto
    rcases hv' with h | h
    · rw [if_pos h, h, h1]
    · have h' : v.1.1 ≠ j₁ := fun e => coeff_ne_zero_of_val_lem (e.symm.trans h)
      rw [if_neg h', h, h2]

private theorem witt_subspace_prop_of_witt_mvpoly_lem_84 {S : Type} [CommRing S] [Algebra K S] (coeff_ne_zero_of_val_lem : j₁ ≠ j₂)
    (P : CoreArithmeticNs16 K fun _ : Fin N => m + 1) (b : CombinatoricsGraphNs4 fun _ : Fin N => m + 1)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ a ∈ P.support, IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p b ≤ IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p a)
    (u : Fin 2 → WittVector p S) (t : S) (z : ArtinGaloisNs1088 p (Fin N) (MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m +
        1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u
        1)
    (hz : ∀ v : ConvexMeasureNs106 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) :
    (ev K (fun _ : Fin N => m + 1) z P).coeff b =
      t ^ ((m + 1) * IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (coeffDef_86 m j₁ j₂
          K b P) := by
  rw [coeffDef_86]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, coeff_sum, map_sum, coeff_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : monomial α (P.coeff α) = P.coeff α • monomial α (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, map_smul, map_smul, coeff_smul, coeff_smul, map_smul, mul_smul_comm]
  congr 1
  have hsplit : monomial α (1 : K) = monomial (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) 1 *
      monomial (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) 1 := by
    rw [monomial_mul, mul_one, Finsupp.filter_add_filter_not]
  have hout : ∀ v ∈ (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂).support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂
      := by
    intro v core_arithmetic_eq_lem_15176
    rw [Finsupp.support_filter, Finset.mem_filter] at core_arithmetic_eq_lem_15176
    exact core_arithmetic_eq_lem_15176.2
  have core_arithmetic_prop_lem_2620 : ∀ v ∈ (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)).support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠
      j₂) := by
    intro v core_arithmetic_eq_lem_15176
    rw [Finsupp.support_filter, Finset.mem_filter] at core_arithmetic_eq_lem_15176
    exact core_arithmetic_eq_lem_15176.2
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := witt_subspace_eq_of_witt_mvpoly_lem_18 (K := K) coeff_ne_zero_of_val_lem u z h1 h2 _ core_arithmetic_prop_lem_2620
  have hw : IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p b ≤ IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1
      ≠ j₂) := by
    rw [witt_subspace_ne_lem_50]
    exact artin_galois_exists_of_submodule_matrix_lem α hα
  rw [hsplit, map_mul, map_mul, witt_subspace_eq_of_mvpoly_poly_lem_448 t z hz _ hout, witt_subspace_eq_of_supp_lem_10 _
      hout, polynomial_rings_eq_lem_774,
    coeff_monomial_mul', coeff_monomial_mul', coeff_C]
  by_cases hle : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ≤ b
  · have heq : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = b := by
      refine le_antisymm hle (tsub_eq_zero_iff_le.1 ?_)
      refine witt_subspace_eq_zero_of_supp_lem_6 (p := p) (j₁ := j₁) (j₂ := j₂)
        (fun v core_arithmetic_eq_lem_15176 => hb v (Finsupp.support_tsub core_arithmetic_eq_lem_15176)) ?_
      have h4 : IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p b = IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧
          v.1.1 ≠ j₂) +
          IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p (b - α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
        conv_lhs => rw [← add_tsub_cancel_of_le hle]
        exact map_add (Finsupp.weight (matrixLinearDef_774 m j₁ j₂ p)) _ _
      omega
    subst heq
    rw [if_pos le_rfl, if_pos le_rfl, tsub_self, if_pos rfl, one_mul, ← constantCoeff_eq, norm_le_lem_540]
  · rw [if_neg hle, if_neg hle, map_zero, mul_zero]

private theorem coeff_eq_lem_108 {S : Type} [CommRing S] (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) :
    (mvpolyPolyDef_1316 p S m j₁ j₂ v.1.1).coeff v.1.2 = if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 := by
  simp only [mvpolyPolyDef_1316]
  split_ifs
  · exact WittSubspaceNs882.witt_coeff_le_lem_6 v
  · exact WittVector.zero_coeff _ _ _

private theorem coeff_eq_lem_684 {S : Type} [CommRing S] [Algebra K S]
    (J : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) (I : CombinatoricsGraphNs4 fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin N => m + 1) (mvpolyPolyDef_1316 p S m j₁ j₂) (monomial J 1)).coeff
        (Finsupp.mapDomain (matrixLinearDef_412 m j₁ j₂) I) =
      if J = Finsupp.mapDomain (matrixLinearDef_412 m j₁ j₂) I then 1 else 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  simp only [coeff_eq_lem_108]
  by_cases matrix_eq_zero_lem_168 : ∀ v ∈ J.support, v.1.1 = j₁ ∨ v.1.1 = j₂
  · have e : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) S) ^ J v = monomial J 1 := by
      rw [← prod_X_pow_eq_monomial]
      exact Finset.prod_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [if_pos (matrix_eq_zero_lem_168 v core_arithmetic_eq_lem_15176)]
    rw [e, coeff_monomial]
  · push_neg at matrix_eq_zero_lem_168
    obtain ⟨v, core_arithmetic_eq_lem_15176, hv'⟩ := matrix_eq_zero_lem_168
    have hrange : v ∉ Set.range (matrixLinearDef_412 m j₁ j₂) := by
      rintro ⟨w, rfl⟩
      have hσ : ∀ i : Fin 2, ![j₁, j₂] i = j₁ ∨ ![j₁, j₂] i = j₂ := by
        intro i
        fin_cases i <;> simp
      exact (hσ w.1.1).elim hv'.1 hv'.2
    have e0 : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) S) ^ J v = 0 :=
      Finset.prod_eq_zero core_arithmetic_eq_lem_15176 (by
          rw [if_neg (not_or.2 hv'), zero_pow (Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176)])
    rw [e0, if_neg]
    · simp
    intro e
    exact Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176 (by
        rw [e]; exact Finsupp.mapDomain_of_notMem_range _ _ hrange)

private theorem inj_eq_lem_258 (coeff_ne_zero_of_val_lem : j₁ ≠ j₂) :
    Function.Injective (matrixLinearDef_412 m j₁ j₂ : ConvexMeasureNs106 (fun _ : Fin 2 => m + 1) → ConvexMeasureNs106 fun _ : Fin N =>
        m + 1) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [matrixLinearDef_412, Prod.mk.injEq] at h'
  refine Subtype.ext (Prod.ext ?_ h'.2)
  have key : ∀ i i' : Fin 2, ![j₁, j₂] i = ![j₁, j₂] i' → i = i' := by
    intro i i' e
    fin_cases i <;> fin_cases i' <;> simp at e ⊢ <;> first | exact coeff_ne_zero_of_val_lem e | exact coeff_ne_zero_of_val_lem e.symm
  exact key _ _ h'.1

private theorem coeff_eq_of_mvpoly_poly_lem_200 {S : Type} [CommRing S] [Algebra K S]
    (z : ArtinGaloisNs1088 p (Fin N) (MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) S)) (P : CoreArithmeticNs16 K fun _ : Fin N => m +
        1)
    (b : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) (I : CombinatoricsGraphNs4 fun _ : Fin 2 => m + 1) :
    ((ev K (fun _ : Fin N => m + 1) (IsWittMvpolyPolyLtPred2 p K S m j₁ j₂ z) P).coeff b).coeff
        (Finsupp.mapDomain (matrixLinearDef_412 m j₁ j₂) I) =
      (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (matrixLinearDef_412 m j₁ j₂) I)
          P)).coeff b := by
  have key : ∀ (F : MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) S) (c : CoreArithmeticNs16 S fun _ : Fin N => m + 1),
      ((mapAlgHom (IsScalarTower.toAlgHom K S (CoreArithmeticNs16 S fun _ : Fin N => m + 1)) F *
        IsScalarTower.toAlgHom K (CoreArithmeticNs16 S fun _ : Fin N => m + 1)
          (MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) (CoreArithmeticNs16 S fun _ : Fin N => m + 1)) c).coeff b).coeff
          (Finsupp.mapDomain (matrixLinearDef_412 m j₁ j₂) I) =
        F.coeff b * c.coeff (Finsupp.mapDomain (matrixLinearDef_412 m j₁ j₂) I) := by
    intro F c
    rw [IsScalarTower.toAlgHom_apply, algebraMap_eq, mul_comm, coeff_C_mul, mapAlgHom_apply,
        coeff_map]
    simp only [RingHom.coe_coe, IsScalarTower.toAlgHom_apply, algebraMap_eq]
    rw [mul_comm, coeff_C_mul]
  rw [IsWittMvpolyPolyLtPred2, deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ P (s := insert (Finsupp.mapDomain (matrixLinearDef_412 m j₁ j₂) I) (core_arithmetic_eq_of_prime_lem_4 p _ K
      P).support)
    (Finset.subset_insert _ _), coeff_sum, coeff_sum,
    Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _)]
  · rw [← witt_eq_lem_238, ← witt_eq_lem_238, key, coeff_eq_lem_684, if_pos rfl, mul_one]
  · intro J _ matrix_eq_zero_lem_168
    rw [← witt_eq_lem_238, ← witt_eq_lem_238, key, coeff_eq_lem_684, if_neg matrix_eq_zero_lem_168, mul_zero]

private theorem coeff_eq_of_witt_lem_30 {S : Type} [CommRing S] [Algebra K S] (coeff_ne_zero_of_val_lem : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (I : CombinatoricsGraphNs4 fun _ : Fin 2 => m + 1) (Q : CoreArithmeticNs16 K fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin 2 => m + 1) (wittPrimeWittDef p S m j₁ j₂ u) Q).coeff
        (Finsupp.mapDomain (matrixLinearDef_412 m j₁ j₂) I) =
      ev K (fun _ : Fin 2 => m + 1) u (D p K I Q) := by
  rw [← coeff_eq_lem_444 u I Q, ← coeff_rename_mapDomain _ (inj_eq_lem_258 coeff_ne_zero_of_val_lem)]
  refine congrArg (fun F : CoreArithmeticNs16 S (fun _ : Fin N => m + 1) => F.coeff (Finsupp.mapDomain (matrixLinearDef_412
      m j₁ j₂) I)) ?_
  have h := witt_eq_lem_238 ((rename (matrixLinearDef_412 m j₁ j₂)).restrictScalars K :
    (CoreArithmeticNs16 S fun _ : Fin 2 => m + 1) →ₐ[K] CoreArithmeticNs16 S fun _ : Fin N => m + 1)
    (ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S fun _ : Fin 2 => m + 1) u + threeSiteGhzOrWittVar p (fun _ : Fin 2 => m + 1) S) Q
  rw [AlgHom.restrictScalars_apply] at h
  rw [h]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 (p := p) (ι := Fin 2) (K := K) (dep := fun _ : Fin 2 => m + 1)
    (S := CoreArithmeticNs16 S fun _ : Fin N => m + 1) fun i => ?_) Q
  simp only [wittPrimeWittDef, ArtinGaloisNs1088.map, Pi.add_apply]
  rw [map_add, map_add, map_add]
  congr 1
  · refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun k _ => ?_
    simp [WittVector.map_coeff]
  · refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun k hk => ?_
    have hσ : mvpolyPolyDef_1316 p S m j₁ j₂ (![j₁, j₂] i) = threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) S (![j₁, j₂]
        i) := by
      simp only [mvpolyPolyDef_1316]
      rw [if_pos]
      fin_cases i <;> simp
    rw [hσ, WittVector.map_coeff, WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := fun _ : Fin N => m + 1) (l :=
        ![j₁, j₂] i) hk,
      WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := fun _ : Fin 2 => m + 1) (l := i) hk]
    simp only [RingHom.coe_coe, AlgHom.coe_restrictScalars', rename_X]
    rfl

private theorem witt_eq_of_mvpoly_poly_lem_2 {S : Type} [CommRing S] [Algebra K S]
    (z : ArtinGaloisNs1088 p (Fin N) (MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) S)) (l : Fin N) :
    WittVector.map constantCoeff (IsWittMvpolyPolyLtPred2 p K S m j₁ j₂ z l) =
      WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : Fin N => m + 1) (WittVector.map constantCoeff (z l)) +
        mvpolyPolyDef_1316 p S m j₁ j₂ l := by
  simp only [IsWittMvpolyPolyLtPred2, Pi.add_apply, ArtinGaloisNs1088.map]
  rw [map_add]
  congr 1
  ext k
  simp [WittVector.map_coeff, mapAlgHom_apply, constantCoeff_map]

private theorem coeff_eq_of_mvpoly_poly_lem_260 {S : Type} [CommRing S] [Algebra K S]
    (z : ArtinGaloisNs1088 p (Fin N) (MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) S)) (t : S)
    (hz : ∀ v : ConvexMeasureNs106 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) (h1 : v.1.1 ≠ j₁) (h2 : v.1.1 ≠ j₂) :
    (IsWittMvpolyPolyLtPred2 p K S m j₁ j₂ z v.1.1).coeff v.1.2 =
      C ((C t : CoreArithmeticNs16 S fun _ : Fin N => m + 1) ^ ((m + 1) * p ^ v.1.2)) * X v := by
  have h0 : mvpolyPolyDef_1316 p S m j₁ j₂ v.1.1 = 0 := by
    simp only [mvpolyPolyDef_1316]
    exact if_neg (not_or.2 ⟨h1, h2⟩)
  simp only [IsWittMvpolyPolyLtPred2, Pi.add_apply, ArtinGaloisNs1088.map]
  rw [h0, map_zero, add_zero, WittVector.map_coeff, hz v h1 h2]
  simp [mapAlgHom_apply]
end Extract

theorem witt_eq_lem_64 : IsWittMvpolyPolyNePred2 := by
  intro p _ K _ S _ _ N m j₁ j₂ coeff_ne_zero_of_val_lem P b hb artin_galois_exists_of_submodule_matrix_lem u t z matrix_linear_eq_lem_13028 hz2 hz I
  have h_log_hyp_204 : WittVector.map constantCoeff (z j₂) = u 1 := by
    rw [hz2]
    ext k
    simp [WittVector.map_coeff]
  have hE := witt_subspace_prop_of_witt_mvpoly_lem_84 (S := CoreArithmeticNs16 S fun _ : Fin N => m + 1) coeff_ne_zero_of_val_lem P b hb artin_galois_exists_of_submodule_matrix_lem
    (wittPrimeWittDef p S m j₁ j₂ u) (C t) (IsWittMvpolyPolyLtPred2 p K S m j₁ j₂ z)
    (by rw [witt_eq_of_mvpoly_poly_lem_2, matrix_linear_eq_lem_13028]; simp [wittPrimeWittDef])
    (by rw [witt_eq_of_mvpoly_poly_lem_2, h_log_hyp_204]; simp [wittPrimeWittDef])
    (fun v h1 h2 => coeff_eq_of_mvpoly_poly_lem_260 z t hz v h1 h2)
  rw [← coeff_eq_of_mvpoly_poly_lem_200 z P b I, hE, ← map_pow, coeff_C_mul, coeff_eq_of_witt_lem_30 coeff_ne_zero_of_val_lem u I]

end ExplicitBounds.WittSubspaceNs696
