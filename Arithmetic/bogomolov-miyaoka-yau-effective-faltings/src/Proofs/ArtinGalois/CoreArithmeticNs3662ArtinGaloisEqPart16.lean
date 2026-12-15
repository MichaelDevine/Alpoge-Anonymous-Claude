import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

namespace ArtinGaloisNs1694

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem artin_galois_eq_of_mvpoly_poly_lem_178 [IsAlgClosed k] {g : F}
    (h : IsAlgebraic k g) : ∃ c : k, g = algebraMap k F c := by
  have hi := h.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff (A := k) (x := g)).mp
    (Polynomial.natDegree_eq_of_degree_eq_some hd)
  exact ⟨c, hc.symm⟩

private theorem artin_galois_prop_lem_2 [MatrixLinearNs232 k F] {g : F} (hg : Transcendental k g) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => g)) F := by
  obtain ⟨x, -, hfin⟩ := (inferInstance : MatrixLinearNs232 k F).prime_spectrum_abs_mem_lem
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set F)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have h2 : Algebra.trdeg k F ≤ Cardinal.mk ({x} : Set F) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({x} : Set F)
  have hind : AlgebraicIndependent k (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr hg
  refine (hind.isTranscendenceBasis_of_trdeg_le_of_finite ?_).isAlgebraic
  simpa using h2

private theorem poly_nat_deg_ne_zero_lem_10 [MatrixLinearNs232 k F] [IsAlgClosed k] (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412)
    (P : Place k F) {g : F}
    (hg : ∀ c : k, g - algebraMap k F c ≠ 0 ∧ P.nat_deg_exists_lem (g - algebraMap k F c) = 0) :
    ∀ (n : ℕ) (q : Polynomial k), q.natDegree = n → q ≠ 0 →
      Polynomial.aeval g q ≠ 0 ∧ P.nat_deg_exists_lem (Polynomial.aeval g q) = 0 := by
  intro n
  induction n with
  | zero =>
    intro q hn hq
    have hc : q.coeff 0 ≠ 0 := by
      intro h0
      apply hq
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn, h0, map_zero]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.aeval_C]
    exact ⟨(map_ne_zero _).mpr hc, hC k F P _ hc⟩
  | succ n ih =>
    intro q hn hq
    have h_step_hyp_53686 : q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hq]
      exact_mod_cast (by omega : q.natDegree ≠ 0)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q h_step_hyp_53686
    have log_height_le_lem_26 := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hc
    have hq' : q /ₘ (Polynomial.X - Polynomial.C c) ≠ 0 := by
      intro h
      rw [h, mul_zero] at log_height_le_lem_26
      exact hq log_height_le_lem_26.symm
    have IsPolyCoeffNatDegLePred6 : (q /ₘ (Polynomial.X - Polynomial.C c)).natDegree = n := by
      have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq'
      rw [log_height_le_lem_26, Polynomial.natDegree_X_sub_C] at this
      omega
    obtain ⟨h1, h2⟩ := ih _ IsPolyCoeffNatDegLePred6 hq'
    rw [← log_height_le_lem_26, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    refine ⟨mul_ne_zero (hg c).1 h1, ?_⟩
    rw [hM k F P _ _ (hg c).1 h1, (hg c).2, h2, add_zero]

private theorem artin_galois_prop_lem_1332 [MatrixLinearNs232 k F] (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (hP : ArtinGaloisStruct334) (P : Place k F) {g : F} (hg : P.suppSumProdDef 0 g) :
    ∃ c : k, P.suppSumProdDef 1 (g - algebraMap k F c) := by
  have : IsAlgClosed k := (inferInstance : MatrixLinearNs232 k F).val_fld_182
  by_cases halg : IsAlgebraic k g
  · obtain ⟨c, rfl⟩ := artin_galois_eq_of_mvpoly_poly_lem_178 halg
    exact ⟨c, Or.inl (sub_self _)⟩
  by_contra hno
  push Not at hno
  have matrix_linear_mem_lem_2216 : ∀ c : k, g - algebraMap k F c ≠ 0 ∧ P.nat_deg_exists_lem (g - algebraMap k F c) = 0 := by
    intro c
    have h1 := hno c
    have coeff_ne_zero_of_val_lem : g - algebraMap k F c ≠ 0 := fun h => h1 (Or.inl h)
    have h0 : P.suppSumProdDef 0 (g - algebraMap k F c) := P.matrix_linear_eq_lem_4472 hM hA hg (P.artin_galois_eq_lem_1500 hC c)
    have h2 := (P.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).mp h0
    have h3 : ¬ 1 ≤ P.nat_deg_exists_lem (g - algebraMap k F c) := fun h => h1 (Or.inr h)
    exact ⟨coeff_ne_zero_of_val_lem, by omega⟩
  have := artin_galois_prop_lem_2 (k := k) (F := F) (g := g) halg
  obtain ⟨p, hp0, hpz⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k (Set.range fun _ : Unit => g)) P.polynomial_rings_exists_lem_18
  have h_step_hyp_40776 : ∀ a : Algebra.adjoin k (Set.range fun _ : Unit => g), a ≠ 0 →
      algebraMap _ F a ≠ 0 ∧ P.nat_deg_exists_lem (algebraMap _ F a) = 0 := by
    intro a ha
    have hmem : (a : F) ∈ Algebra.adjoin k ({g} : Set F) := by
      simpa [Set.range_const] using a.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
      rintro rfl
      apply ha
      ext
      simpa using hq.symm
    change (a : F) ≠ 0 ∧ P.nat_deg_exists_lem (a : F) = 0
    rw [← hq]
    exact poly_nat_deg_ne_zero_lem_10 hM hC P matrix_linear_mem_lem_2216 _ q rfl polynomial_rings_eq_lem_1442
  have hz := P.matrix_linear_exists_lem_1188 hP
  have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 hP
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hpz
  have hj : p.natTrailingDegree ∈ p.support := Polynomial.natTrailingDegree_mem_support_of_nonzero hp0
  rw [← Finset.add_sum_erase _ _ hj] at hpz
  have h_prod_mem_hyp_4 : P.suppSumProdDef (p.natTrailingDegree + 1) (∑ i ∈ p.support.erase p.natTrailingDegree,
      algebraMap _ F (p.coeff i) * P.polynomial_rings_exists_lem_18 ^ i) := by
    apply P.sum_mem_lem_1008 hA
    intro i hi
    have hij : p.natTrailingDegree < i :=
      lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_mem_supp i (Finset.mem_of_mem_erase hi))
        (Ne.symm (Finset.ne_of_mem_erase hi))
    have hci := h_step_hyp_40776 (p.coeff i) (Polynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hi))
    right
    rw [hM k F P _ _ hci.1 (pow_ne_zero _ h_step_hyp_21172), hci.2, P.artin_galois_eq_lem_18 hM h_step_hyp_21172, hz]
    omega
  have hcj := h_step_hyp_40776 (p.coeff p.natTrailingDegree) (Polynomial.mem_support_iff.mp hj)
  have hlead := eq_neg_of_add_eq_zero_left hpz
  have hneg := P.matrix_linear_eq_lem_9004 hM h_prod_mem_hyp_4
  rw [← hlead] at hneg
  rcases hneg with h | h
  · exact mul_ne_zero hcj.1 (pow_ne_zero _ h_step_hyp_21172) h
  · rw [hM k F P _ _ hcj.1 (pow_ne_zero _ h_step_hyp_21172), hcj.2, P.artin_galois_eq_lem_18 hM h_step_hyp_21172, hz] at h
    omega

variable {k' F' : Type} [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F']
  [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

private theorem nat_deg_eq_of_lin_indep_deriv_lem (hE : IsArtinGaloisPropPred114 k F k' F') {ι : Type} (b : Module.Basis ι k k') :
    LinearIndependent F (fun i => algebraMap k' F' (b i)) := by
  rw [linearIndependent_iff]
  intro l hl
  apply TensorProduct.sum_tmul_basis_left_eq_zero b l
  apply hE.2
  rw [map_zero]
  rw [Finsupp.linearCombination_apply] at hl
  simpa [Finsupp.sum, map_sum, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def,
    mul_comm] using hl

private theorem artin_galois_eq_lem_8358 {ι : Type} (b : Module.Basis ι k k') {r : F'}
    (hr : r ∈ Algebra.adjoin k' (Set.range (algebraMap F F'))) :
    ∃ φ : ι →₀ F, r = Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ := by
  let f := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    (IsScalarTower.toAlgHom k F F')
  have hrange : r ∈ Set.range f := by
    refine Algebra.adjoin_induction (p := fun x _ => x ∈ Set.range f) ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨a, rfl⟩
      exact ⟨1 ⊗ₜ a, by simp [f]⟩
    · intro c
      exact ⟨c ⊗ₜ 1, by simp [f]⟩
    · rintro x y - - ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u + v, map_add f u v⟩
    · rintro x y - - ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u * v, map_mul f u v⟩
  obtain ⟨x, rfl⟩ := hrange
  obtain ⟨φ, rfl⟩ := TensorProduct.eq_repr_basis_left b x
  refine ⟨φ, ?_⟩
  rw [Finsupp.linearCombination_apply]
  simp [f, Finsupp.sum, map_sum, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def,
    mul_comm]

private theorem mvpoly_poly_eq_lem_2038 (hE : IsArtinGaloisPropPred114 k F k' F') {ι : Type} (b : Module.Basis ι k k') (y : F') :
    ∃ φ ψ : ι →₀ F, y = Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ /
      Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) ψ := by
  have hy : y ∈ IntermediateField.adjoin k' (Set.range (algebraMap F F')) := by
    rw [hE.1]; exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
  obtain ⟨φ, rfl⟩ := artin_galois_eq_lem_8358 b hr
  obtain ⟨ψ, rfl⟩ := artin_galois_eq_lem_8358 b hs
  exact ⟨φ, ψ, rfl⟩

private def artinGaloisDef_1366 (P : Place k F) : Subalgebra k F :=
  { P.R.toSubring with algebraMap_mem' := P.prop_fld_770 }

private theorem artin_galois_eq_lem_2250 {ι : Type} (b : Module.Basis ι k k') (c : ι →₀ k) :
    Finsupp.linearCombination F (fun i => algebraMap k' F' (b i))
      (c.mapRange (algebraMap k F) (map_zero _)) =
    algebraMap k' F' (Finsupp.linearCombination k b c) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun i a => a • algebraMap k' F' (b i)) (fun _ => zero_smul _ _), map_finsuppSum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply k k' F']

private theorem prime_spectrum_ideal_eq_lem_10 [MatrixLinearNs232 k F] [MatrixLinearNs232 k' F'] (hM : ArtinGaloisStruct316)
    (hC : ArtinGaloisStruct412) (h_mem_hyp_1476 : ArtinGaloisStruct296) (hP : ArtinGaloisStruct334) (hE : IsArtinGaloisPropPred114 k F k' F')
    (P : Place k F) : ∃ P' : Place k' F', P'.R.comap (algebraMap F F') = P.R := by
  let b := Module.Basis.ofVectorSpace k k'
  have hli := nat_deg_eq_of_lin_indep_deriv_lem (F := F) (F' := F') hE b
  let f := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    ((IsScalarTower.toAlgHom k F F').comp (artinGaloisDef_1366 P).val)
  let A : Subring F' := f.range.toSubring
  have hfA : ∀ x, f x ∈ A := fun x => ⟨x, rfl⟩
  have hRA : ∀ g ∈ P.R, algebraMap F F' g ∈ A := fun g hg => by
    have := hfA (1 ⊗ₜ ⟨g, hg⟩)
    simpa [f, Algebra.TensorProduct.productMap_apply_tmul] using this
  have h_step_hyp_62032 : ∀ c : k', algebraMap k' F' c ∈ A := fun c => by
    have := hfA (c ⊗ₜ 1)
    simpa [f, Algebra.TensorProduct.productMap_apply_tmul] using this
  have matrix_linear_eq_lem_13028 : P.nat_deg_exists_lem P.polynomial_rings_exists_lem_18 = 1 := P.matrix_linear_exists_lem_1188 hP
  have h_step_hyp_21172 : P.polynomial_rings_exists_lem_18 ≠ 0 := P.matrix_linear_ne_zero_lem_230 hP
  have h_mem_hyp_2100 : P.polynomial_rings_exists_lem_18 ∈ P.R := (h_mem_hyp_1476 k F P _).mpr (Or.inr (by omega))
  have hI : Ideal.span {(⟨algebraMap F F' P.polynomial_rings_exists_lem_18, hRA _ h_mem_hyp_2100⟩ : A)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro ⟨u, hu⟩
    have hmem : ((↑(u⁻¹ : Aˣ) : A) : F') ∈ f.range := ((u⁻¹ : Aˣ) : A).2
    obtain ⟨x, hx⟩ := (AlgHom.mem_range f).mp hmem
    have matrix_linear_le_lem_796 : algebraMap F F' P.polynomial_rings_exists_lem_18 * f x = 1 := by
      have h1 := congrArg Subtype.val u.mul_inv
      rw [hu] at h1
      rw [hx]
      exact h1
    obtain ⟨φ, hφ⟩ := TensorProduct.eq_repr_basis_left b x
    let φ' := φ.mapRange (fun n : artinGaloisDef_1366 P => (n : F)) rfl
    have hfx : f x = φ.sum fun i n => algebraMap k' F' (b i) * algebraMap F F' (n : F) := by
      rw [← hφ, map_finsuppSum]
      rfl
    have hlc : Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) (P.polynomial_rings_exists_lem_18 • φ') =
        Finsupp.linearCombination F (fun i => algebraMap k' F' (b i))
          ((b.repr 1).mapRange (algebraMap k F) (map_zero _)) := by
      rw [artin_galois_eq_lem_2250, b.linearCombination_repr, map_one, map_smul, ← matrix_linear_le_lem_796, hfx,
        Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (h := fun i a => a • algebraMap k' F' (b i))
          (fun _ => zero_smul _ _), Algebra.smul_def, Finsupp.mul_sum, Finsupp.mul_sum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.smul_def]
      ring
    have heq := hli hlc
    obtain ⟨i, hi⟩ : ∃ i, b.repr 1 i ≠ 0 := by
      by_contra h
      push Not at h
      have : b.repr 1 = 0 := Finsupp.ext h
      exact one_ne_zero ((b.repr.map_eq_zero_iff).mp this)
    have hzi := congrArg (fun ψ => ψ i) heq
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, φ'] at hzi
    have h_mem_hyp_384 : ((φ i : artinGaloisDef_1366 P) : F) ∈ P.R := (φ i).2
    by_cases h0 : ((φ i : artinGaloisDef_1366 P) : F) = 0
    · rw [h0, mul_zero] at hzi
      exact hi ((map_eq_zero_iff _ (algebraMap k F).injective).mp hzi.symm)
    · have IsSumExistsPred28 := (h_mem_hyp_1476 k F P _).mp h_mem_hyp_384
      have h1 := hM k F P _ _ h_step_hyp_21172 h0
      rw [hzi, hC k F P _ hi] at h1
      rcases IsSumExistsPred28 with h | h
      · exact h0 h
      · omega
  obtain ⟨V, h_step_hyp_1986, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h_mem_hyp_1428 : ∀ y ∈ A, y ∈ V := fun y hy => h_step_hyp_1986 hy
  have hzV : algebraMap F F' P.polynomial_rings_exists_lem_18 ∈ V.nonunits :=
    hV ⟨_, Ideal.mem_span_singleton_self _, rfl⟩
  have h_eq_hyp_722 : (algebraMap F F' P.polynomial_rings_exists_lem_18)⁻¹ ∉ V := by
    rcases (ValuationSubring.mem_nonunits_iff_or (A := V)).mp hzV with h | h
    · exact absurd h ((map_ne_zero _).mpr h_step_hyp_21172)
    · exact h
  refine ⟨⟨V, fun c => h_mem_hyp_1428 _ (h_step_hyp_62032 c), fun h => h_eq_hyp_722 (h ▸ ValuationSubring.mem_top _)⟩, ?_⟩
  ext g
  rw [ValuationSubring.mem_comap]
  change algebraMap F F' g ∈ V ↔ g ∈ P.R
  refine ⟨fun hg => ?_, fun hg => h_mem_hyp_1428 _ (hRA g hg)⟩
  by_contra h_eq_hyp_9244
  have h_not_hyp_80 : ¬ P.suppSumProdDef 0 g := fun h => h_eq_hyp_9244 ((h_mem_hyp_1476 k F P g).mpr h)
  have hg0 : g ≠ 0 := fun h => h_not_hyp_80 (Or.inl h)
  have hneg : P.nat_deg_exists_lem g < 0 := by
    by_contra h
    exact h_not_hyp_80 (Or.inr (by omega))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, P.nat_deg_exists_lem g = -((m : ℤ) + 1) := ⟨(-P.nat_deg_exists_lem g - 1).toNat, by omega⟩
  have hu0 : g * P.polynomial_rings_exists_lem_18 ^ (m + 1) ≠ 0 := mul_ne_zero hg0 (pow_ne_zero _ h_step_hyp_21172)
  have hu : P.nat_deg_exists_lem (g * P.polynomial_rings_exists_lem_18 ^ (m + 1)) = 0 := by
    rw [hM k F P _ _ hg0 (pow_ne_zero _ h_step_hyp_21172), P.artin_galois_eq_lem_18 hM h_step_hyp_21172, hm, matrix_linear_eq_lem_13028]
    push_cast
    ring
  have h_mem_hyp_98 : (g * P.polynomial_rings_exists_lem_18 ^ (m + 1))⁻¹ ∈ P.R :=
    (h_mem_hyp_1476 k F P _).mpr (Or.inr (by rw [P.artin_galois_eq_lem_9850 hM hu0, hu]; norm_num))
  have coreArithmeticDef_2274 : (P.polynomial_rings_exists_lem_18)⁻¹ = g * P.polynomial_rings_exists_lem_18 ^ m * (g * P.polynomial_rings_exists_lem_18 ^ (m + 1))⁻¹ := by
    field_simp
    ring
  apply h_eq_hyp_722
  rw [← map_inv₀, coreArithmeticDef_2274, map_mul, map_mul, map_pow]
  exact mul_mem (mul_mem hg (pow_mem (h_mem_hyp_1428 _ (hRA _ h_mem_hyp_2100)) m)) (h_mem_hyp_1428 _ (hRA _ h_mem_hyp_98))



section WittSubspaceWeightNs2

variable [MatrixLinearNs232 k F] [MatrixLinearNs232 k' F']

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [MatrixLinearNs232 k F]
  [MatrixLinearNs232 k' F'] in
private theorem artin_galois_mem_of_val_lem {P' : Place k' F'} {P : Place k F}
    (h : P'.R.comap (algebraMap F F') = P.R) {f : F} : algebraMap F F' f ∈ P'.R ↔ f ∈ P.R := by
  rw [← h, ValuationSubring.mem_comap]

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem artin_galois_eq_zero_lem_720 (hM : ArtinGaloisStruct316) (h_mem_hyp_1476 : ArtinGaloisStruct296) {P' : Place k' F'}
    {P : Place k F} (h : P'.R.comap (algebraMap F F') = P.R) {u : F} (hu : u ≠ 0)
    (h0 : P.nat_deg_exists_lem u = 0) : P'.nat_deg_exists_lem (algebraMap F F' u) = 0 := by
  have hu1 : u ∈ P.R := (h_mem_hyp_1476 k F P u).mpr (Or.inr h0.ge)
  have hu2 : u⁻¹ ∈ P.R := (h_mem_hyp_1476 k F P _).mpr (Or.inr (by rw [P.artin_galois_eq_lem_9850 hM hu, h0]; simp))
  have hu' : algebraMap F F' u ≠ 0 := (map_ne_zero _).mpr hu
  have h1 := ((h_mem_hyp_1476 k' F' P' _).mp ((artin_galois_mem_of_val_lem h).mpr hu1)).resolve_left hu'
  have h2 := ((h_mem_hyp_1476 k' F' P' _).mp ((artin_galois_mem_of_val_lem h).mpr hu2))
  rw [map_inv₀] at h2
  have h2 := h2.resolve_left (inv_ne_zero hu')
  rw [P'.artin_galois_eq_lem_9850 hM hu'] at h2
  omega

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem artin_galois_eq_lem_2622 (hM : ArtinGaloisStruct316) (h_mem_hyp_1476 : ArtinGaloisStruct296) (hP : ArtinGaloisStruct334) {P' : Place k' F'}
    {P : Place k F} (h : P'.R.comap (algebraMap F F') = P.R) {f : F} (hf : f ≠ 0) :
    P'.nat_deg_exists_lem (algebraMap F F' f) = P'.nat_deg_exists_lem (algebraMap F F' P.polynomial_rings_exists_lem_18) * P.nat_deg_exists_lem f := by
  have hz := P.matrix_linear_ne_zero_lem_230 hP
  have matrix_linear_eq_lem_13028 := P.matrix_linear_exists_lem_1188 hP
  set m := P.nat_deg_exists_lem f
  have hu : f * P.polynomial_rings_exists_lem_18 ^ (-m) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hz)
  have hu0 : P.nat_deg_exists_lem (f * P.polynomial_rings_exists_lem_18 ^ (-m)) = 0 := by
    rw [hM k F P _ _ hf (zpow_ne_zero _ hz), P.artin_galois_eq_zero_lem_668 hM hz, matrix_linear_eq_lem_13028]; ring
  have hfe : f = (f * P.polynomial_rings_exists_lem_18 ^ (-m)) * P.polynomial_rings_exists_lem_18 ^ m := by
    rw [mul_assoc, ← zpow_add₀ hz]; simp
  have hz' : algebraMap F F' P.polynomial_rings_exists_lem_18 ≠ 0 := (map_ne_zero _).mpr hz
  rw [hfe, map_mul, hM k' F' P' _ _ ((map_ne_zero _).mpr hu) (by simpa using zpow_ne_zero m hz'),
    artin_galois_eq_zero_lem_720 hM h_mem_hyp_1476 h hu hu0, map_zpow₀, P'.artin_galois_eq_zero_lem_668 hM hz']
  ring

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem artin_galois_le_lem_3780 (hM : ArtinGaloisStruct316) (h_mem_hyp_1476 : ArtinGaloisStruct296) (hP : ArtinGaloisStruct334) {P' : Place k' F'}
    {P : Place k F} (h : P'.R.comap (algebraMap F F') = P.R) :
    1 ≤ P'.nat_deg_exists_lem (algebraMap F F' P.polynomial_rings_exists_lem_18) := by
  have hz := P.matrix_linear_ne_zero_lem_230 hP
  have matrix_linear_eq_lem_13028 := P.matrix_linear_exists_lem_1188 hP
  have hz' : algebraMap F F' P.polynomial_rings_exists_lem_18 ≠ 0 := (map_ne_zero _).mpr hz
  have hmem : P.polynomial_rings_exists_lem_18 ∈ P.R := (h_mem_hyp_1476 k F P _).mpr (Or.inr (by rw [matrix_linear_eq_lem_13028]; norm_num))
  have h0 := ((h_mem_hyp_1476 k' F' P' _).mp ((artin_galois_mem_of_val_lem h).mpr hmem)).resolve_left hz'
  by_contra hlt
  have he : P'.nat_deg_exists_lem (algebraMap F F' P.polynomial_rings_exists_lem_18) = 0 := by omega
  have hinv : algebraMap F F' P.polynomial_rings_exists_lem_18⁻¹ ∈ P'.R := by
    refine (h_mem_hyp_1476 k' F' P' _).mpr (Or.inr ?_)
    rw [map_inv₀, P'.artin_galois_eq_lem_9850 hM hz', he]; simp
  have := ((h_mem_hyp_1476 k F P _).mp ((artin_galois_mem_of_val_lem h).mp hinv)).resolve_left (inv_ne_zero hz)
  rw [P.artin_galois_eq_lem_9850 hM hz, matrix_linear_eq_lem_13028] at this
  omega

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem artin_galois_prop_lem_2164 (hM : ArtinGaloisStruct316) (h_mem_hyp_1476 : ArtinGaloisStruct296) (hP : ArtinGaloisStruct334) {P' : Place k' F'}
    {P : Place k F} (h : P'.R.comap (algebraMap F F') = P.R) {f : F} (hf : P.suppSumProdDef 1 f) :
    P'.suppSumProdDef 1 (algebraMap F F' f) := by
  rcases hf with hf | hf
  · left; simp [hf]
  by_cases h0 : f = 0
  · left; simp [h0]
  right
  rw [artin_galois_eq_lem_2622 hM h_mem_hyp_1476 hP h h0]
  have := artin_galois_le_lem_3780 hM h_mem_hyp_1476 hP h
  nlinarith

variable {ι : Type} (b : Module.Basis ι k k')

private theorem artin_galois_ne_zero_lem_876 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (h_mem_hyp_1476 : ArtinGaloisStruct296)
    (hP : ArtinGaloisStruct334) {P' : Place k' F'} {P : Place k F}
    (h : P'.R.comap (algebraMap F F') = P.R) (φ : ι →₀ F) (hφ : ∀ i, P.suppSumProdDef 0 (φ i)) (j : ι)
    (hj : φ j ≠ 0) (hj0 : P.nat_deg_exists_lem (φ j) = 0) :
    Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ ≠ 0 ∧
      P'.nat_deg_exists_lem (Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ) = 0 := by
  choose a ha using fun i => artin_galois_prop_lem_1332 hM hA hC hP P (hφ i)
  set y := Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ
  set C : k' := ∑ i ∈ φ.support, a i • b i
  set D : F' := ∑ i ∈ φ.support, (φ i - algebraMap k F (a i)) • algebraMap k' F' (b i)
  have hy : y = algebraMap k' F' C + D := by
    simp only [y, C, D, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def (a i) (b i), map_mul, ← IsScalarTower.algebraMap_apply k k' F',
      IsScalarTower.algebraMap_apply k F F', Algebra.smul_def, Algebra.smul_def, map_sub]
    ring
  have haj : a j ≠ 0 := by
    intro h0
    have := ha j
    rw [h0, map_zero, sub_zero] at this
    have := this.resolve_left hj
    omega
  have val_fld_5594 : C ≠ 0 := by
    intro h0
    have := (linearIndependent_iff'.mp b.linearIndependent) φ.support a h0 j
      (Finsupp.mem_support_iff.mpr hj)
    exact haj this
  have hD : P'.suppSumProdDef 1 D := by
    refine P'.sum_mem_lem_1008 hA _ _ _ fun i _ => ?_
    rw [Algebra.smul_def]
    simpa using P'.matrix_linear_le_lem_176 hM (artin_galois_prop_lem_2164 hM h_mem_hyp_1476 hP h (ha i)) (P'.artin_galois_eq_lem_1500 hC (b i))
  have hnot : ¬ P'.suppSumProdDef 1 y := by
    intro hy1
    have h2 : P'.suppSumProdDef 1 (algebraMap k' F' C) := by
      have := P'.matrix_linear_eq_lem_4472 hM hA hy1 hD
      rwa [hy, add_sub_cancel_right] at this
    exact val_fld_5594 (P'.abs_eq_zero_lem_240 hC h2)
  have hy0 : y ≠ 0 := fun h0 => hnot (Or.inl h0)
  refine ⟨hy0, ?_⟩
  have IsSumExistsPred28 : P'.suppSumProdDef 0 y := by
    rw [hy]; exact hA k' F' P' 0 _ _ (P'.artin_galois_eq_lem_1500 hC C) (P'.sum_mem_lem_1812 (by norm_num) hD)
  have h1 := IsSumExistsPred28.resolve_left hy0
  have h2 : ¬ 1 ≤ P'.nat_deg_exists_lem y := fun h' => hnot (Or.inr h')
  omega

private theorem artin_galois_exists_lem_636 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (h_mem_hyp_1476 : ArtinGaloisStruct296)
    (hP : ArtinGaloisStruct334) {P' : Place k' F'} {P : Place k F}
    (h : P'.R.comap (algebraMap F F') = P.R) (φ : ι →₀ F) (hφ : φ ≠ 0) :
    ∃ m : ℤ, (∀ i, P.suppSumProdDef m (φ i)) ∧ (∃ j, φ j ≠ 0 ∧ P.nat_deg_exists_lem (φ j) = m) ∧
      Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ ≠ 0 ∧
      P'.nat_deg_exists_lem (Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ) =
        P'.nat_deg_exists_lem (algebraMap F F' P.polynomial_rings_exists_lem_18) * m := by
  have coeff_ne_zero_of_val_lem : φ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hφ
  obtain ⟨j, hj, artin_galois_exists_of_submodule_matrix_lem⟩ := φ.support.exists_min_image (fun i => P.nat_deg_exists_lem (φ i)) coeff_ne_zero_of_val_lem
  have hj0 : φ j ≠ 0 := Finsupp.mem_support_iff.mp hj
  set m := P.nat_deg_exists_lem (φ j)
  have IsSumExistsPred28 : ∀ i, P.suppSumProdDef m (φ i) := by
    intro i
    by_cases hi : φ i = 0
    · exact Or.inl hi
    · exact Or.inr (artin_galois_exists_of_submodule_matrix_lem i (Finsupp.mem_support_iff.mpr hi))
  have hz := P.matrix_linear_ne_zero_lem_230 hP
  have matrix_linear_eq_lem_13028 := P.matrix_linear_exists_lem_1188 hP
  have h_norm_sum_le_hyp_2 : P.nat_deg_exists_lem (P.polynomial_rings_exists_lem_18 ^ (-m)) = -m := by rw [P.artin_galois_eq_zero_lem_668 hM hz, matrix_linear_eq_lem_13028]; ring
  set ψ := (P.polynomial_rings_exists_lem_18 ^ (-m)) • φ
  have hψ : ∀ i, P.suppSumProdDef 0 (ψ i) := by
    intro i
    have := P.matrix_linear_le_lem_176 hM (Or.inr h_norm_sum_le_hyp_2.ge : P.suppSumProdDef (-m) (P.polynomial_rings_exists_lem_18 ^ (-m))) (IsSumExistsPred28 i)
    simpa [ψ] using this
  have h_step_hyp_15342 : ψ j ≠ 0 := by
    simp only [ψ, Finsupp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (zpow_ne_zero _ hz) hj0
  have h_step_hyp_27946 : P.nat_deg_exists_lem (ψ j) = 0 := by
    simp only [ψ, Finsupp.smul_apply, smul_eq_mul]
    rw [hM k F P _ _ (zpow_ne_zero _ hz) hj0, h_norm_sum_le_hyp_2]; ring
  obtain ⟨hy0, hy⟩ := artin_galois_ne_zero_lem_876 b hM hA hC h_mem_hyp_1476 hP h ψ hψ j h_step_hyp_15342 h_step_hyp_27946
  have hrel : Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ =
      algebraMap F F' (P.polynomial_rings_exists_lem_18 ^ m) *
        Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) ψ := by
    rw [map_smul, ← Algebra.smul_def, smul_smul, ← zpow_add₀ hz]; simp
  have h_ideal_mem_hyp_2 : P.polynomial_rings_exists_lem_18 ^ m ≠ 0 := zpow_ne_zero _ hz
  refine ⟨m, IsSumExistsPred28, ⟨j, hj0, rfl⟩, ?_, ?_⟩
  · rw [hrel]; exact mul_ne_zero ((map_ne_zero _).mpr h_ideal_mem_hyp_2) hy0
  · rw [hrel, hM k' F' P' _ _ ((map_ne_zero _).mpr h_ideal_mem_hyp_2) hy0, hy,
      artin_galois_eq_lem_2622 hM h_mem_hyp_1476 hP h h_ideal_mem_hyp_2, P.artin_galois_eq_zero_lem_668 hM hz, matrix_linear_eq_lem_13028]
    ring

omit [MatrixLinearNs232 k F] in
private theorem artin_galois_eq_lem_9382 {φ : ι →₀ F} {P : Place k F} {m n : ℤ}
    (hm : (∀ i, P.suppSumProdDef m (φ i)) ∧ ∃ j, φ j ≠ 0 ∧ P.nat_deg_exists_lem (φ j) = m)
    (hn : (∀ i, P.suppSumProdDef n (φ i)) ∧ ∃ j, φ j ≠ 0 ∧ P.nat_deg_exists_lem (φ j) = n) : m = n := by
  obtain ⟨hm1, j, hj, hjm⟩ := hm
  obtain ⟨hn1, l, hl, hln⟩ := hn
  have h1 := (hm1 l).resolve_left hl
  have h2 := (hn1 j).resolve_left hj
  omega

private theorem artin_galois_eq_lem_3854 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (h_mem_hyp_1476 : ArtinGaloisStruct296)
    (hP : ArtinGaloisStruct334) (hE : IsArtinGaloisPropPred114 k F k' F') {P' : Place k' F'} {P : Place k F}
    (h : P'.R.comap (algebraMap F F') = P.R) : P'.nat_deg_exists_lem (algebraMap F F' P.polynomial_rings_exists_lem_18) = 1 := by
  let b := Module.Basis.ofVectorSpace k k'
  obtain ⟨t, ht⟩ := hP k' F' P'
  obtain ⟨φ, ψ, hφψ⟩ := mvpoly_poly_eq_lem_2038 hE b t
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    intro h0; rw [h0, Place.artin_galois_eq_zero_lem_4] at ht; exact absurd ht (by norm_num)
  have hφ : φ ≠ 0 := by intro h0; rw [h0, map_zero, zero_div] at hφψ; exact matrix_linear_exists_lem_1318 hφψ
  have hψ : ψ ≠ 0 := by intro h0; rw [h0, map_zero, div_zero] at hφψ; exact matrix_linear_exists_lem_1318 hφψ
  obtain ⟨m, -, -, h1, h_eq_hyp_8490⟩ := artin_galois_exists_lem_636 b hM hA hC h_mem_hyp_1476 hP h φ hφ
  obtain ⟨n, -, -, h2, h2'⟩ := artin_galois_exists_lem_636 b hM hA hC h_mem_hyp_1476 hP h ψ hψ
  rw [hφψ, P'.sum_prod_ne_zero_lem_10 hM h1 h2, h_eq_hyp_8490, h2', ← mul_sub] at ht
  exact Int.eq_one_of_mul_eq_one_right (by have := artin_galois_le_lem_3780 hM h_mem_hyp_1476 hP h; omega) ht

end WittSubspaceWeightNs2

private theorem artin_galois_eq_lem_9006 [MatrixLinearNs232 k F] [MatrixLinearNs232 k' F'] (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216)
    (hC : ArtinGaloisStruct412) (h_mem_hyp_1476 : ArtinGaloisStruct296) (hP : ArtinGaloisStruct334) (hE : IsArtinGaloisPropPred114 k F k' F')
    (P' : Place k' F') (P : Place k F) (h : P'.R.comap (algebraMap F F') = P.R) (f : F) :
    P'.nat_deg_exists_lem (algebraMap F F' f) = P.nat_deg_exists_lem f := by
  by_cases hf : f = 0
  · simp [hf, Place.artin_galois_eq_zero_lem_4]
  rw [artin_galois_eq_lem_2622 hM h_mem_hyp_1476 hP h hf, artin_galois_eq_lem_3854 hM hA hC h_mem_hyp_1476 hP hE h, one_mul]

private theorem schemes_curves_eq_of_ideal_surj_lem_2 [MatrixLinearNs232 k F] [MatrixLinearNs232 k' F'] (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216)
    (hC : ArtinGaloisStruct412) (h_mem_hyp_1476 : ArtinGaloisStruct296) (hP : ArtinGaloisStruct334) (hE : IsArtinGaloisPropPred114 k F k' F')
    (P₁ P₂ : Place k' F') (P : Place k F) (h₁ : P₁.R.comap (algebraMap F F') = P.R)
    (h₂ : P₂.R.comap (algebraMap F F') = P.R) : P₁ = P₂ := by
  let b := Module.Basis.ofVectorSpace k k'
  apply Place.matrix_linear_eq_lem_12806
  ext y
  rw [h_mem_hyp_1476 k' F' P₁ y, h_mem_hyp_1476 k' F' P₂ y]
  by_cases hy : y = 0
  · simp [hy, Place.suppSumProdDef]
  obtain ⟨φ, ψ, hφψ⟩ := mvpoly_poly_eq_lem_2038 hE b y
  have hφ : φ ≠ 0 := by intro h0; rw [h0, map_zero, zero_div] at hφψ; exact hy hφψ
  have hψ : ψ ≠ 0 := by intro h0; rw [h0, map_zero, div_zero] at hφψ; exact hy hφψ
  obtain ⟨m₁, hm₁, h_step_hyp_9866, h_step_hyp_5702, h_step_hyp_18260⟩ := artin_galois_exists_lem_636 b hM hA hC h_mem_hyp_1476 hP h₁ φ hφ
  obtain ⟨n₁, hn₁, hn₁', h_step_hyp_4728, h_step_hyp_54372⟩ := artin_galois_exists_lem_636 b hM hA hC h_mem_hyp_1476 hP h₁ ψ hψ
  obtain ⟨m₂, hm₂, h_step_hyp_32528, -, h_step_hyp_1526⟩ := artin_galois_exists_lem_636 b hM hA hC h_mem_hyp_1476 hP h₂ φ hφ
  obtain ⟨n₂, hn₂, hn₂', -, h_step_hyp_40826⟩ := artin_galois_exists_lem_636 b hM hA hC h_mem_hyp_1476 hP h₂ ψ hψ
  have hm := artin_galois_eq_lem_9382 ⟨hm₁, h_step_hyp_9866⟩ ⟨hm₂, h_step_hyp_32528⟩
  have hn := artin_galois_eq_lem_9382 ⟨hn₁, hn₁'⟩ ⟨hn₂, hn₂'⟩
  have o₁ : P₁.nat_deg_exists_lem y = m₁ - n₁ := by
    rw [hφψ, P₁.sum_prod_ne_zero_lem_10 hM h_step_hyp_5702 h_step_hyp_4728, h_step_hyp_18260, h_step_hyp_54372, artin_galois_eq_lem_3854 hM hA hC h_mem_hyp_1476 hP hE h₁]; ring
  have o₂ : P₂.nat_deg_exists_lem y = m₂ - n₂ := by
    rw [hφψ, P₂.sum_prod_ne_zero_lem_10 hM h_step_hyp_5702 h_step_hyp_4728, h_step_hyp_1526, h_step_hyp_40826, artin_galois_eq_lem_3854 hM hA hC h_mem_hyp_1476 hP hE h₂]; ring
  simp only [Place.suppSumProdDef, hy, false_or, o₁, o₂, hm, hn]

end ArtinGaloisNs1694

theorem artin_galois_mem_lem_1168 : IsArtinGaloisEqPred2092 := by
  intro _ hM hA hC h_mem_hyp_1476 hP _ _ _ k F k' F' _ _ _ _ _ _ _ _ _ _ _ hF hF' hE
  refine ⟨fun P' => ?_, fun P => ?_⟩
  · by_cases htop : P'.R.comap (algebraMap F F') = ⊤
    · right
      intro f
      refine (h_mem_hyp_1476 k' F' P' _).mp ?_
      have : f ∈ P'.R.comap (algebraMap F F') := by rw [htop]; exact ValuationSubring.mem_top f
      exact ValuationSubring.mem_comap.mp this
    · left
      let P : Place k F :=
        { R := P'.R.comap (algebraMap F F')
          prop_fld_770 := fun c => by
            rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
              IsScalarTower.algebraMap_apply k k' F']
            exact P'.prop_fld_770 _
          ne_top := htop }
      exact ⟨P, rfl, ArtinGaloisNs1694.artin_galois_eq_lem_9006 hM hA hC h_mem_hyp_1476 hP hE P' P rfl⟩
  · obtain ⟨P', hP'⟩ := ArtinGaloisNs1694.prime_spectrum_ideal_eq_lem_10 hM hC h_mem_hyp_1476 hP hE P
    exact ⟨P', hP', fun Q hQ => ArtinGaloisNs1694.schemes_curves_eq_of_ideal_surj_lem_2 hM hA hC h_mem_hyp_1476 hP hE Q P' P hQ hP'⟩

end Arithmetic2.CoreArithmeticNs3662
