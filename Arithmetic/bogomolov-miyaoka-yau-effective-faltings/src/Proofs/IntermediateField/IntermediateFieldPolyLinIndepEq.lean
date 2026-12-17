import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical

namespace IntermediateFieldPolyNs15

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem alg_hom_eq_lem_165 [IsAlgClosed k] {g : F}
    (h : IsAlgebraic k g) : ∃ c : k, g = algebraMap k F c := by
  have hi := h.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff (A := k) (x := g)).mp
    (Polynomial.natDegree_eq_of_degree_eq_some hd)
  exact ⟨c, hc.symm⟩

private theorem aux_lem_146 [AuxNs699 k F] {g : F} (hg : Transcendental k g) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => g)) F := by
  obtain ⟨x, -, hfin⟩ := (inferInstance : AuxNs699 k F).aux_sym_1031
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set F)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have h2 : Algebra.trdeg k F ≤ Cardinal.mk ({x} : Set F) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({x} : Set F)
  have hind : AlgebraicIndependent k (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr hg
  refine (hind.isTranscendenceBasis_of_trdeg_le_of_finite ?_).isAlgebraic
  simpa using h2

private theorem poly_aeval_ne_zero_of_alg_hom_lem_2 [AuxNs699 k F] [IsAlgClosed k] (hM : auxDef_6758) (hC : algHomDef_173)
    (P : aux_sym_9762 k F) {g : F}
    (hg : ∀ c : k, g - algebraMap k F c ≠ 0 ∧ P.aux_sym_61 (g - algebraMap k F c) = 0) :
    ∀ (n : ℕ) (q : Polynomial k), q.natDegree = n → q ≠ 0 →
      Polynomial.aeval g q ≠ 0 ∧ P.aux_sym_61 (Polynomial.aeval g q) = 0 := by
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
    have h_step_47511 : q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hq]
      exact_mod_cast (by omega : q.natDegree ≠ 0)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q h_step_47511
    have aux_sym_2075 := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hc
    have hq' : q /ₘ (Polynomial.X - Polynomial.C c) ≠ 0 := by
      intro h
      rw [h, mul_zero] at aux_sym_2075
      exact hq aux_sym_2075.symm
    have aux_sym_8921 : (q /ₘ (Polynomial.X - Polynomial.C c)).natDegree = n := by
      have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq'
      rw [aux_sym_2075, Polynomial.natDegree_X_sub_C] at this
      omega
    obtain ⟨h1, h2⟩ := ih _ aux_sym_8921 hq'
    rw [← aux_sym_2075, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    refine ⟨mul_ne_zero (hg c).1 h1, ?_⟩
    rw [hM k F P _ _ (hg c).1 h1, (hg c).2, h2, add_zero]

private theorem alg_hom_exists_lem_9 [AuxNs699 k F] (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hP : auxDef_7035) (P : aux_sym_9762 k F) {g : F} (hg : P.aux_decl_218 0 g) :
    ∃ c : k, P.aux_decl_218 1 (g - algebraMap k F c) := by
  have : IsAlgClosed k := (inferInstance : AuxNs699 k F).fld_78
  by_cases halg : IsAlgebraic k g
  · obtain ⟨c, rfl⟩ := alg_hom_eq_lem_165 halg
    exact ⟨c, Or.inl (sub_self _)⟩
  by_contra hno
  push Not at hno
  have aux_sym_8786 : ∀ c : k, g - algebraMap k F c ≠ 0 ∧ P.aux_sym_61 (g - algebraMap k F c) = 0 := by
    intro c
    have h1 := hno c
    have aux_sym_8036 : g - algebraMap k F c ≠ 0 := fun h => h1 (Or.inl h)
    have h0 : P.aux_decl_218 0 (g - algebraMap k F c) := P.aux_sym_3675 hM hA hg (P.aux_sym_1816 hC c)
    have h2 := (P.aux_iff_lem_967 aux_sym_8036).mp h0
    have h3 : ¬ 1 ≤ P.aux_sym_61 (g - algebraMap k F c) := fun h => h1 (Or.inr h)
    exact ⟨aux_sym_8036, by omega⟩
  have := aux_lem_146 (k := k) (F := F) (g := g) halg
  obtain ⟨p, hp0, hpz⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k (Set.range fun _ : Unit => g)) P.aux_sym_350
  have h_step_36023 : ∀ a : Algebra.adjoin k (Set.range fun _ : Unit => g), a ≠ 0 →
      algebraMap _ F a ≠ 0 ∧ P.aux_sym_61 (algebraMap _ F a) = 0 := by
    intro a ha
    have hmem : (a : F) ∈ Algebra.adjoin k ({g} : Set F) := by
      simpa [Set.range_const] using a.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    have aux_sym_2439 : q ≠ 0 := by
      rintro rfl
      apply ha
      ext
      simpa using hq.symm
    change (a : F) ≠ 0 ∧ P.aux_sym_61 (a : F) = 0
    rw [← hq]
    exact poly_aeval_ne_zero_of_alg_hom_lem_2 hM hC P aux_sym_8786 _ q rfl aux_sym_2439
  have hz := P.aux_eq_lem_12895 hP
  have h_step_18726 := P.aux_ne_zero_lem_266 hP
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hpz
  have hj : p.natTrailingDegree ∈ p.support := Polynomial.natTrailingDegree_mem_support_of_nonzero hp0
  rw [← Finset.add_sum_erase _ _ hj] at hpz
  have h_step_12352 : P.aux_decl_218 (p.natTrailingDegree + 1) (∑ i ∈ p.support.erase p.natTrailingDegree,
      algebraMap _ F (p.coeff i) * P.aux_sym_350 ^ i) := by
    apply P.sum_mem_of_finset_lem_38 hA
    intro i hi
    have hij : p.natTrailingDegree < i :=
      lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_mem_supp i (Finset.mem_of_mem_erase hi))
        (Ne.symm (Finset.ne_of_mem_erase hi))
    have hci := h_step_36023 (p.coeff i) (Polynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hi))
    right
    rw [hM k F P _ _ hci.1 (pow_ne_zero _ h_step_18726), hci.2, P.aux_lem_108 hM h_step_18726, hz]
    omega
  have hcj := h_step_36023 (p.coeff p.natTrailingDegree) (Polynomial.mem_support_iff.mp hj)
  have hlead := eq_neg_of_add_eq_zero_left hpz
  have hneg := P.aux_sym_7075 hM h_step_12352
  rw [← hlead] at hneg
  rcases hneg with h | h
  · exact mul_ne_zero hcj.1 (pow_ne_zero _ h_step_18726) h
  · rw [hM k F P _ _ hcj.1 (pow_ne_zero _ h_step_18726), hcj.2, P.aux_lem_108 hM h_step_18726, hz] at h
    omega

variable {k' F' : Type} [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F']
  [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

private theorem lin_indep_lem (hE : intermediateFieldAlgHomDef_14 k F k' F') {ι : Type} (b : Module.Basis ι k k') :
    LinearIndependent F (fun i => algebraMap k' F' (b i)) := by
  rw [linearIndependent_iff]
  intro l hl
  apply TensorProduct.sum_tmul_basis_left_eq_zero b l
  apply hE.2
  rw [map_zero]
  rw [Finsupp.linearCombination_apply] at hl
  simpa [Finsupp.sum, map_sum, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def,
    mul_comm] using hl

private theorem alg_hom_finsupp_eq_lem_2 {ι : Type} (b : Module.Basis ι k k') {r : F'}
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

private theorem aux_lem_25788 (hE : intermediateFieldAlgHomDef_14 k F k' F') {ι : Type} (b : Module.Basis ι k k') (y : F') :
    ∃ φ ψ : ι →₀ F, y = Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ /
      Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) ψ := by
  have hy : y ∈ IntermediateField.adjoin k' (Set.range (algebraMap F F')) := by
    rw [hE.1]; exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
  obtain ⟨φ, rfl⟩ := alg_hom_finsupp_eq_lem_2 b hr
  obtain ⟨ψ, rfl⟩ := alg_hom_finsupp_eq_lem_2 b hs
  exact ⟨φ, ψ, rfl⟩

private def subalgebraDef_31 (P : aux_sym_9762 k F) : Subalgebra k F :=
  { P.R.toSubring with algebraMap_mem' := P.alg_hom_fld_13 }

private theorem alg_hom_finsupp_lem {ι : Type} (b : Module.Basis ι k k') (c : ι →₀ k) :
    Finsupp.linearCombination F (fun i => algebraMap k' F' (b i))
      (c.mapRange (algebraMap k F) (map_zero _)) =
    algebraMap k' F' (Finsupp.linearCombination k b c) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun i a => a • algebraMap k' F' (b i)) (fun _ => zero_smul _ _), map_finsuppSum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply k k' F']

private theorem aux_eq_lem_14440 [AuxNs699 k F] [AuxNs699 k' F'] (hM : auxDef_6758)
    (hC : algHomDef_173) (h_step_18265 : auxDef_6227) (hP : auxDef_7035) (hE : intermediateFieldAlgHomDef_14 k F k' F')
    (P : aux_sym_9762 k F) : ∃ P' : aux_sym_9762 k' F', P'.R.comap (algebraMap F F') = P.R := by
  let b := Module.Basis.ofVectorSpace k k'
  have hli := lin_indep_lem (F := F) (F' := F') hE b
  let f := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    ((IsScalarTower.toAlgHom k F F').comp (subalgebraDef_31 P).val)
  let A : Subring F' := f.range.toSubring
  have hfA : ∀ x, f x ∈ A := fun x => ⟨x, rfl⟩
  have hRA : ∀ g ∈ P.R, algebraMap F F' g ∈ A := fun g hg => by
    have := hfA (1 ⊗ₜ ⟨g, hg⟩)
    simpa [f, Algebra.TensorProduct.productMap_apply_tmul] using this
  have h_step_54914 : ∀ c : k', algebraMap k' F' c ∈ A := fun c => by
    have := hfA (c ⊗ₜ 1)
    simpa [f, Algebra.TensorProduct.productMap_apply_tmul] using this
  have aux_sym_10234 : P.aux_sym_61 P.aux_sym_350 = 1 := P.aux_eq_lem_12895 hP
  have h_step_18726 : P.aux_sym_350 ≠ 0 := P.aux_ne_zero_lem_266 hP
  have h_step_27280 : P.aux_sym_350 ∈ P.R := (h_step_18265 k F P _).mpr (Or.inr (by omega))
  have hI : Ideal.span {(⟨algebraMap F F' P.aux_sym_350, hRA _ h_step_27280⟩ : A)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro ⟨u, hu⟩
    have hmem : ((↑(u⁻¹ : Aˣ) : A) : F') ∈ f.range := ((u⁻¹ : Aˣ) : A).2
    obtain ⟨x, hx⟩ := (AlgHom.mem_range f).mp hmem
    have aux_sym_3753 : algebraMap F F' P.aux_sym_350 * f x = 1 := by
      have h1 := congrArg Subtype.val u.mul_inv
      rw [hu] at h1
      rw [hx]
      exact h1
    obtain ⟨φ, hφ⟩ := TensorProduct.eq_repr_basis_left b x
    let φ' := φ.mapRange (fun n : subalgebraDef_31 P => (n : F)) rfl
    have hfx : f x = φ.sum fun i n => algebraMap k' F' (b i) * algebraMap F F' (n : F) := by
      rw [← hφ, map_finsuppSum]
      rfl
    have hlc : Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) (P.aux_sym_350 • φ') =
        Finsupp.linearCombination F (fun i => algebraMap k' F' (b i))
          ((b.repr 1).mapRange (algebraMap k F) (map_zero _)) := by
      rw [alg_hom_finsupp_lem, b.linearCombination_repr, map_one, map_smul, ← aux_sym_3753, hfx,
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
    have h_step_4402 : ((φ i : subalgebraDef_31 P) : F) ∈ P.R := (φ i).2
    by_cases h0 : ((φ i : subalgebraDef_31 P) : F) = 0
    · rw [h0, mul_zero] at hzi
      exact hi ((map_eq_zero_iff _ (algebraMap k F).injective).mp hzi.symm)
    · have aux_sym_1561 := (h_step_18265 k F P _).mp h_step_4402
      have h1 := hM k F P _ _ h_step_18726 h0
      rw [hzi, hC k F P _ hi] at h1
      rcases aux_sym_1561 with h | h
      · exact h0 h
      · omega
  obtain ⟨V, h_step_1720, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h_step_17505 : ∀ y ∈ A, y ∈ V := fun y hy => h_step_1720 hy
  have hzV : algebraMap F F' P.aux_sym_350 ∈ V.nonunits :=
    hV ⟨_, Ideal.mem_span_singleton_self _, rfl⟩
  have h_step_4404 : (algebraMap F F' P.aux_sym_350)⁻¹ ∉ V := by
    rcases (ValuationSubring.mem_nonunits_iff_or (A := V)).mp hzV with h | h
    · exact absurd h ((map_ne_zero _).mpr h_step_18726)
    · exact h
  refine ⟨⟨V, fun c => h_step_17505 _ (h_step_54914 c), fun h => h_step_4404 (h ▸ ValuationSubring.mem_top _)⟩, ?_⟩
  ext g
  rw [ValuationSubring.mem_comap]
  change algebraMap F F' g ∈ V ↔ g ∈ P.R
  refine ⟨fun hg => ?_, fun hg => h_step_17505 _ (hRA g hg)⟩
  by_contra h_step_52882
  have h_step_19191 : ¬ P.aux_decl_218 0 g := fun h => h_step_52882 ((h_step_18265 k F P g).mpr h)
  have hg0 : g ≠ 0 := fun h => h_step_19191 (Or.inl h)
  have hneg : P.aux_sym_61 g < 0 := by
    by_contra h
    exact h_step_19191 (Or.inr (by omega))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, P.aux_sym_61 g = -((m : ℤ) + 1) := ⟨(-P.aux_sym_61 g - 1).toNat, by omega⟩
  have hu0 : g * P.aux_sym_350 ^ (m + 1) ≠ 0 := mul_ne_zero hg0 (pow_ne_zero _ h_step_18726)
  have hu : P.aux_sym_61 (g * P.aux_sym_350 ^ (m + 1)) = 0 := by
    rw [hM k F P _ _ hg0 (pow_ne_zero _ h_step_18726), P.aux_lem_108 hM h_step_18726, hm, aux_sym_10234]
    push_cast
    ring
  have h_step_1129 : (g * P.aux_sym_350 ^ (m + 1))⁻¹ ∈ P.R :=
    (h_step_18265 k F P _).mpr (Or.inr (by rw [P.aux_eq_lem_15486 hM hu0, hu]; norm_num))
  have aux_sym_8526 : (P.aux_sym_350)⁻¹ = g * P.aux_sym_350 ^ m * (g * P.aux_sym_350 ^ (m + 1))⁻¹ := by
    field_simp
    ring
  apply h_step_4404
  rw [← map_inv₀, aux_sym_8526, map_mul, map_mul, map_pow]
  exact mul_mem (mul_mem hg (pow_mem (h_step_17505 _ (hRA _ h_step_27280)) m)) (h_step_17505 _ (hRA _ h_step_1129))



section AuxNs4698

variable [AuxNs699 k F] [AuxNs699 k' F']

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [AuxNs699 k F]
  [AuxNs699 k' F'] in
private theorem aux_lem_421 {P' : aux_sym_9762 k' F'} {P : aux_sym_9762 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) {f : F} : algebraMap F F' f ∈ P'.R ↔ f ∈ P.R := by
  rw [← h, ValuationSubring.mem_comap]

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem alg_hom_eq_zero_of_comap_lem (hM : auxDef_6758) (h_step_18265 : auxDef_6227) {P' : aux_sym_9762 k' F'}
    {P : aux_sym_9762 k F} (h : P'.R.comap (algebraMap F F') = P.R) {u : F} (hu : u ≠ 0)
    (h0 : P.aux_sym_61 u = 0) : P'.aux_sym_61 (algebraMap F F' u) = 0 := by
  have hu1 : u ∈ P.R := (h_step_18265 k F P u).mpr (Or.inr h0.ge)
  have hu2 : u⁻¹ ∈ P.R := (h_step_18265 k F P _).mpr (Or.inr (by rw [P.aux_eq_lem_15486 hM hu, h0]; simp))
  have hu' : algebraMap F F' u ≠ 0 := (map_ne_zero _).mpr hu
  have h1 := ((h_step_18265 k' F' P' _).mp ((aux_lem_421 h).mpr hu1)).resolve_left hu'
  have h2 := ((h_step_18265 k' F' P' _).mp ((aux_lem_421 h).mpr hu2))
  rw [map_inv₀] at h2
  have h2 := h2.resolve_left (inv_ne_zero hu')
  rw [P'.aux_eq_lem_15486 hM hu'] at h2
  omega

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem alg_hom_eq_of_comap_lem_2 (hM : auxDef_6758) (h_step_18265 : auxDef_6227) (hP : auxDef_7035) {P' : aux_sym_9762 k' F'}
    {P : aux_sym_9762 k F} (h : P'.R.comap (algebraMap F F') = P.R) {f : F} (hf : f ≠ 0) :
    P'.aux_sym_61 (algebraMap F F' f) = P'.aux_sym_61 (algebraMap F F' P.aux_sym_350) * P.aux_sym_61 f := by
  have hz := P.aux_ne_zero_lem_266 hP
  have aux_sym_10234 := P.aux_eq_lem_12895 hP
  set m := P.aux_sym_61 f
  have hu : f * P.aux_sym_350 ^ (-m) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hz)
  have hu0 : P.aux_sym_61 (f * P.aux_sym_350 ^ (-m)) = 0 := by
    rw [hM k F P _ _ hf (zpow_ne_zero _ hz), P.aux_eq_lem_11419 hM hz, aux_sym_10234]; ring
  have hfe : f = (f * P.aux_sym_350 ^ (-m)) * P.aux_sym_350 ^ m := by
    rw [mul_assoc, ← zpow_add₀ hz]; simp
  have hz' : algebraMap F F' P.aux_sym_350 ≠ 0 := (map_ne_zero _).mpr hz
  rw [hfe, map_mul, hM k' F' P' _ _ ((map_ne_zero _).mpr hu) (by simpa using zpow_ne_zero m hz'),
    alg_hom_eq_zero_of_comap_lem hM h_step_18265 h hu hu0, map_zpow₀, P'.aux_eq_lem_11419 hM hz']
  ring

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem alg_hom_le_of_comap_lem (hM : auxDef_6758) (h_step_18265 : auxDef_6227) (hP : auxDef_7035) {P' : aux_sym_9762 k' F'}
    {P : aux_sym_9762 k F} (h : P'.R.comap (algebraMap F F') = P.R) :
    1 ≤ P'.aux_sym_61 (algebraMap F F' P.aux_sym_350) := by
  have hz := P.aux_ne_zero_lem_266 hP
  have aux_sym_10234 := P.aux_eq_lem_12895 hP
  have hz' : algebraMap F F' P.aux_sym_350 ≠ 0 := (map_ne_zero _).mpr hz
  have hmem : P.aux_sym_350 ∈ P.R := (h_step_18265 k F P _).mpr (Or.inr (by rw [aux_sym_10234]; norm_num))
  have h0 := ((h_step_18265 k' F' P' _).mp ((aux_lem_421 h).mpr hmem)).resolve_left hz'
  by_contra hlt
  have he : P'.aux_sym_61 (algebraMap F F' P.aux_sym_350) = 0 := by omega
  have hinv : algebraMap F F' P.aux_sym_350⁻¹ ∈ P'.R := by
    refine (h_step_18265 k' F' P' _).mpr (Or.inr ?_)
    rw [map_inv₀, P'.aux_eq_lem_15486 hM hz', he]; simp
  have := ((h_step_18265 k F P _).mp ((aux_lem_421 h).mp hinv)).resolve_left (inv_ne_zero hz)
  rw [P.aux_eq_lem_15486 hM hz, aux_sym_10234] at this
  omega

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem alg_hom_of_comap_lem_3 (hM : auxDef_6758) (h_step_18265 : auxDef_6227) (hP : auxDef_7035) {P' : aux_sym_9762 k' F'}
    {P : aux_sym_9762 k F} (h : P'.R.comap (algebraMap F F') = P.R) {f : F} (hf : P.aux_decl_218 1 f) :
    P'.aux_decl_218 1 (algebraMap F F' f) := by
  rcases hf with hf | hf
  · left; simp [hf]
  by_cases h0 : f = 0
  · left; simp [h0]
  right
  rw [alg_hom_eq_of_comap_lem_2 hM h_step_18265 hP h h0]
  have := alg_hom_le_of_comap_lem hM h_step_18265 hP h
  nlinarith

variable {ι : Type} (b : Module.Basis ι k k')

private theorem alg_hom_finsupp_ne_zero_of_comap_lem_2 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (h_step_18265 : auxDef_6227)
    (hP : auxDef_7035) {P' : aux_sym_9762 k' F'} {P : aux_sym_9762 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) (φ : ι →₀ F) (hφ : ∀ i, P.aux_decl_218 0 (φ i)) (j : ι)
    (hj : φ j ≠ 0) (hj0 : P.aux_sym_61 (φ j) = 0) :
    Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ ≠ 0 ∧
      P'.aux_sym_61 (Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ) = 0 := by
  choose a ha using fun i => alg_hom_exists_lem_9 hM hA hC hP P (hφ i)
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
  have aux_sym_9176 : C ≠ 0 := by
    intro h0
    have := (linearIndependent_iff'.mp b.linearIndependent) φ.support a h0 j
      (Finsupp.mem_support_iff.mpr hj)
    exact haj this
  have hD : P'.aux_decl_218 1 D := by
    refine P'.sum_mem_of_finset_lem_38 hA _ _ _ fun i _ => ?_
    rw [Algebra.smul_def]
    simpa using P'.aux_sym_1014 hM (alg_hom_of_comap_lem_3 hM h_step_18265 hP h (ha i)) (P'.aux_sym_1816 hC (b i))
  have hnot : ¬ P'.aux_decl_218 1 y := by
    intro hy1
    have h2 : P'.aux_decl_218 1 (algebraMap k' F' C) := by
      have := P'.aux_sym_3675 hM hA hy1 hD
      rwa [hy, add_sub_cancel_right] at this
    exact aux_sym_9176 (P'.eq_zero_of_alg_hom_lem_28 hC h2)
  have hy0 : y ≠ 0 := fun h0 => hnot (Or.inl h0)
  refine ⟨hy0, ?_⟩
  have aux_sym_1561 : P'.aux_decl_218 0 y := by
    rw [hy]; exact hA k' F' P' 0 _ _ (P'.aux_sym_1816 hC C) (P'.aux_lem_27824 (by norm_num) hD)
  have h1 := aux_sym_1561.resolve_left hy0
  have h2 : ¬ 1 ≤ P'.aux_sym_61 y := fun h' => hnot (Or.inr h')
  omega

private theorem alg_hom_finsupp_ne_zero_of_comap_lem (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (h_step_18265 : auxDef_6227)
    (hP : auxDef_7035) {P' : aux_sym_9762 k' F'} {P : aux_sym_9762 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) (φ : ι →₀ F) (hφ : φ ≠ 0) :
    ∃ m : ℤ, (∀ i, P.aux_decl_218 m (φ i)) ∧ (∃ j, φ j ≠ 0 ∧ P.aux_sym_61 (φ j) = m) ∧
      Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ ≠ 0 ∧
      P'.aux_sym_61 (Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ) =
        P'.aux_sym_61 (algebraMap F F' P.aux_sym_350) * m := by
  have aux_sym_8036 : φ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hφ
  obtain ⟨j, hj, aux_sym_2099⟩ := φ.support.exists_min_image (fun i => P.aux_sym_61 (φ i)) aux_sym_8036
  have hj0 : φ j ≠ 0 := Finsupp.mem_support_iff.mp hj
  set m := P.aux_sym_61 (φ j)
  have aux_sym_1561 : ∀ i, P.aux_decl_218 m (φ i) := by
    intro i
    by_cases hi : φ i = 0
    · exact Or.inl hi
    · exact Or.inr (aux_sym_2099 i (Finsupp.mem_support_iff.mpr hi))
  have hz := P.aux_ne_zero_lem_266 hP
  have aux_sym_10234 := P.aux_eq_lem_12895 hP
  have h_step_9658 : P.aux_sym_61 (P.aux_sym_350 ^ (-m)) = -m := by rw [P.aux_eq_lem_11419 hM hz, aux_sym_10234]; ring
  set ψ := (P.aux_sym_350 ^ (-m)) • φ
  have hψ : ∀ i, P.aux_decl_218 0 (ψ i) := by
    intro i
    have := P.aux_sym_1014 hM (Or.inr h_step_9658.ge : P.aux_decl_218 (-m) (P.aux_sym_350 ^ (-m))) (aux_sym_1561 i)
    simpa [ψ] using this
  have h_step_13552 : ψ j ≠ 0 := by
    simp only [ψ, Finsupp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (zpow_ne_zero _ hz) hj0
  have h_step_24696 : P.aux_sym_61 (ψ j) = 0 := by
    simp only [ψ, Finsupp.smul_apply, smul_eq_mul]
    rw [hM k F P _ _ (zpow_ne_zero _ hz) hj0, h_step_9658]; ring
  obtain ⟨hy0, hy⟩ := alg_hom_finsupp_ne_zero_of_comap_lem_2 b hM hA hC h_step_18265 hP h ψ hψ j h_step_13552 h_step_24696
  have hrel : Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ =
      algebraMap F F' (P.aux_sym_350 ^ m) *
        Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) ψ := by
    rw [map_smul, ← Algebra.smul_def, smul_smul, ← zpow_add₀ hz]; simp
  have h_step_3178 : P.aux_sym_350 ^ m ≠ 0 := zpow_ne_zero _ hz
  refine ⟨m, aux_sym_1561, ⟨j, hj0, rfl⟩, ?_, ?_⟩
  · rw [hrel]; exact mul_ne_zero ((map_ne_zero _).mpr h_step_3178) hy0
  · rw [hrel, hM k' F' P' _ _ ((map_ne_zero _).mpr h_step_3178) hy0, hy,
      alg_hom_eq_of_comap_lem_2 hM h_step_18265 hP h h_step_3178, P.aux_eq_lem_11419 hM hz, aux_sym_10234]
    ring

omit [AuxNs699 k F] in
private theorem aux_eq_lem_14810 {φ : ι →₀ F} {P : aux_sym_9762 k F} {m n : ℤ}
    (hm : (∀ i, P.aux_decl_218 m (φ i)) ∧ ∃ j, φ j ≠ 0 ∧ P.aux_sym_61 (φ j) = m)
    (hn : (∀ i, P.aux_decl_218 n (φ i)) ∧ ∃ j, φ j ≠ 0 ∧ P.aux_sym_61 (φ j) = n) : m = n := by
  obtain ⟨hm1, j, hj, hjm⟩ := hm
  obtain ⟨hn1, l, hl, hln⟩ := hn
  have h1 := (hm1 l).resolve_left hl
  have h2 := (hn1 j).resolve_left hj
  omega

private theorem alg_hom_eq_of_comap_lem_3 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (h_step_18265 : auxDef_6227)
    (hP : auxDef_7035) (hE : intermediateFieldAlgHomDef_14 k F k' F') {P' : aux_sym_9762 k' F'} {P : aux_sym_9762 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) : P'.aux_sym_61 (algebraMap F F' P.aux_sym_350) = 1 := by
  let b := Module.Basis.ofVectorSpace k k'
  obtain ⟨t, ht⟩ := hP k' F' P'
  obtain ⟨φ, ψ, hφψ⟩ := aux_lem_25788 hE b t
  have aux_sym_9449 : t ≠ 0 := by
    intro h0; rw [h0, aux_sym_9762.aux_sym_210] at ht; exact absurd ht (by norm_num)
  have hφ : φ ≠ 0 := by intro h0; rw [h0, map_zero, zero_div] at hφψ; exact aux_sym_9449 hφψ
  have hψ : ψ ≠ 0 := by intro h0; rw [h0, map_zero, div_zero] at hφψ; exact aux_sym_9449 hφψ
  obtain ⟨m, -, -, h1, h_step_48525⟩ := alg_hom_finsupp_ne_zero_of_comap_lem b hM hA hC h_step_18265 hP h φ hφ
  obtain ⟨n, -, -, h2, h2'⟩ := alg_hom_finsupp_ne_zero_of_comap_lem b hM hA hC h_step_18265 hP h ψ hψ
  rw [hφψ, P'.aux_eq_lem_10546 hM h1 h2, h_step_48525, h2', ← mul_sub] at ht
  exact Int.eq_one_of_mul_eq_one_right (by have := alg_hom_le_of_comap_lem hM h_step_18265 hP h; omega) ht

end AuxNs4698

private theorem alg_hom_lem_187 [AuxNs699 k F] [AuxNs699 k' F'] (hM : auxDef_6758) (hA : auxDef_4433)
    (hC : algHomDef_173) (h_step_18265 : auxDef_6227) (hP : auxDef_7035) (hE : intermediateFieldAlgHomDef_14 k F k' F')
    (P' : aux_sym_9762 k' F') (P : aux_sym_9762 k F) (h : P'.R.comap (algebraMap F F') = P.R) (f : F) :
    P'.aux_sym_61 (algebraMap F F' f) = P.aux_sym_61 f := by
  by_cases hf : f = 0
  · simp [hf, aux_sym_9762.aux_sym_210]
  rw [alg_hom_eq_of_comap_lem_2 hM h_step_18265 hP h hf, alg_hom_eq_of_comap_lem_3 hM hA hC h_step_18265 hP hE h, one_mul]

private theorem eq_of_comap_lem_2 [AuxNs699 k F] [AuxNs699 k' F'] (hM : auxDef_6758) (hA : auxDef_4433)
    (hC : algHomDef_173) (h_step_18265 : auxDef_6227) (hP : auxDef_7035) (hE : intermediateFieldAlgHomDef_14 k F k' F')
    (P₁ P₂ : aux_sym_9762 k' F') (P : aux_sym_9762 k F) (h₁ : P₁.R.comap (algebraMap F F') = P.R)
    (h₂ : P₂.R.comap (algebraMap F F') = P.R) : P₁ = P₂ := by
  let b := Module.Basis.ofVectorSpace k k'
  apply aux_sym_9762.aux_eq_lem_15170
  ext y
  rw [h_step_18265 k' F' P₁ y, h_step_18265 k' F' P₂ y]
  by_cases hy : y = 0
  · simp [hy, aux_sym_9762.aux_decl_218]
  obtain ⟨φ, ψ, hφψ⟩ := aux_lem_25788 hE b y
  have hφ : φ ≠ 0 := by intro h0; rw [h0, map_zero, zero_div] at hφψ; exact hy hφψ
  have hψ : ψ ≠ 0 := by intro h0; rw [h0, map_zero, div_zero] at hφψ; exact hy hφψ
  obtain ⟨m₁, hm₁, h_step_8680, h_step_4987, h_step_16132⟩ := alg_hom_finsupp_ne_zero_of_comap_lem b hM hA hC h_step_18265 hP h₁ φ hφ
  obtain ⟨n₁, hn₁, hn₁', h_step_4144, h_step_48146⟩ := alg_hom_finsupp_ne_zero_of_comap_lem b hM hA hC h_step_18265 hP h₁ ψ hψ
  obtain ⟨m₂, hm₂, h_step_28665, -, h_step_1298⟩ := alg_hom_finsupp_ne_zero_of_comap_lem b hM hA hC h_step_18265 hP h₂ φ hφ
  obtain ⟨n₂, hn₂, hn₂', -, h_step_36062⟩ := alg_hom_finsupp_ne_zero_of_comap_lem b hM hA hC h_step_18265 hP h₂ ψ hψ
  have hm := aux_eq_lem_14810 ⟨hm₁, h_step_8680⟩ ⟨hm₂, h_step_28665⟩
  have hn := aux_eq_lem_14810 ⟨hn₁, hn₁'⟩ ⟨hn₂, hn₂'⟩
  have o₁ : P₁.aux_sym_61 y = m₁ - n₁ := by
    rw [hφψ, P₁.aux_eq_lem_10546 hM h_step_4987 h_step_4144, h_step_16132, h_step_48146, alg_hom_eq_of_comap_lem_3 hM hA hC h_step_18265 hP hE h₁]; ring
  have o₂ : P₂.aux_sym_61 y = m₂ - n₂ := by
    rw [hφψ, P₂.aux_eq_lem_10546 hM h_step_4987 h_step_4144, h_step_1298, h_step_36062, alg_hom_eq_of_comap_lem_3 hM hA hC h_step_18265 hP hE h₂]; ring
  simp only [aux_sym_9762.aux_decl_218, hy, false_or, o₁, o₂, hm, hn]

end IntermediateFieldPolyNs15

theorem aux_lem_27483 : auxDef_13223 := by
  intro _ hM hA hC h_step_18265 hP _ _ _ k F k' F' _ _ _ _ _ _ _ _ _ _ _ hF hF' hE
  refine ⟨fun P' => ?_, fun P => ?_⟩
  · by_cases htop : P'.R.comap (algebraMap F F') = ⊤
    · right
      intro f
      refine (h_step_18265 k' F' P' _).mp ?_
      have : f ∈ P'.R.comap (algebraMap F F') := by rw [htop]; exact ValuationSubring.mem_top f
      exact ValuationSubring.mem_comap.mp this
    · left
      let P : aux_sym_9762 k F :=
        { R := P'.R.comap (algebraMap F F')
          alg_hom_fld_13 := fun c => by
            rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
              IsScalarTower.algebraMap_apply k k' F']
            exact P'.alg_hom_fld_13 _
          ne_top := htop }
      exact ⟨P, rfl, IntermediateFieldPolyNs15.alg_hom_lem_187 hM hA hC h_step_18265 hP hE P' P rfl⟩
  · obtain ⟨P', hP'⟩ := IntermediateFieldPolyNs15.aux_eq_lem_14440 hM hC h_step_18265 hP hE P
    exact ⟨P', hP', fun Q hQ => IntermediateFieldPolyNs15.eq_of_comap_lem_2 hM hA hC h_step_18265 hP hE Q P' P hQ hP'⟩

end aux_sym_5167.AuxNs6291
