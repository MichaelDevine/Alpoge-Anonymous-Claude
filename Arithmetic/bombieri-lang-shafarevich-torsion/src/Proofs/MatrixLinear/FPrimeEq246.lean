import Proofs.PolynomialRings.FHom
import Proofs.MatrixLinear.MatrixLinearNs1506IdealExistsPrime
set_option autoImplicit false

open MvPolynomial IsLocalRing
namespace ProjectiveVarieties.F
theorem prime_eq_lem_246 : PolynomialRingsStruct168 → IsPolynomialRingsEqPred1696 → IsMvpolyPolyIdealExistsPred178 → IsIdealExistsPred82 := by
  intro o matrixLinearDef_900 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 N n K _ _ O π I val_exists_of_mvpoly_poly_lem complex_analytic_eq_zero_of_mvpoly_poly_lem_12 matrix_linear_le_lem_2338 st hom h_sum_hyp_170 P ⟨hP, _, le, ⟨l, hl⟩, e, a, ha⟩ m
  have polynomial_rings_eq_lem_4420 : I.IsPrime := by
    obtain ⟨Q, p, q, -⟩ := matrix_linear_le_lem_2338.integral K (RingHom.id K)
    rw [show MvPolynomial.map (RingHom.id K) = RingHom.id (CombinatoricsGraphNs8 N K) from RingHom.ext MvPolynomial.map_id, Ideal.map_id] at q
    exact (show Q = I from (Ideal.ext q).trans st) ▸ p
  have h_step_hyp_7124 := matrixLinearDef_900 N n K O π I val_exists_of_mvpoly_poly_lem complex_analytic_eq_zero_of_mvpoly_poly_lem_12 matrix_linear_le_lem_2338 st hom h_sum_hyp_170
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J, J = I.comap (MvPolynomial.map O.subtype) := ⟨_, rfl⟩
  have h_step_hyp_22870 : ∀ p, p ∈ J ↔ MvPolynomial.map O.subtype p ∈ I := fun p => matrix_eq_zero_lem_168 ▸ Iff.rfl
  have h_step_hyp_44194 : J.IsPrime := matrix_eq_zero_lem_168 ▸ Ideal.comap_isPrime _ I
  beta_reduce at h_step_hyp_7124
  rw [← matrix_eq_zero_lem_168] at h_step_hyp_7124 le ha ⊢
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
  have convexMeasureDef_456 : ∀ j, G j ∈ J := fun j => hG.le (Submodule.subset_span ⟨j, rfl⟩)
  have gp : ∀ p, eval₂ ((algebraMap (CombinatoricsGraphNs8 N O) P.ResidueField).comp C) (algebraMap (CombinatoricsGraphNs8 N O) P.ResidueField ∘ X) p = 0 ↔ p ∈ P := fun p => by
    rw [← eval₂_comp_left, eval₂_eta, Ideal.algebraMap_residueField_eq_zero]
  obtain ⟨ι, κ, h, h1, h2⟩ := h_step_hyp_7124 q G hG _ _ _ ⟨fun z => hl (Ideal.algebraMap_residueField_eq_zero.1 (congrFun z l)), fun f u => (gp f).2 (le (Ideal.mem_sup_left (hG.le u)))⟩
  replace h2 := mt (gp _).2 h2
  have coreArithmeticDef_1180 : ∀ e, X l ^ e ∉ P := fun e u => hl (hP.mem_of_pow_mem e u)
  have hr : ∀ r : O, residue O r = 0 ↔ π ∣ r := fun r => by rw [residue_eq_zero_iff, complex_analytic_eq_zero_of_mvpoly_poly_lem_12.maximalIdeal_eq, Ideal.mem_span_singleton]
  refine MatrixLinearNs1506.ideal_exists_of_prime_lem complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (Subtype.val : {i // i ∉ Set.range κ} → Fin N) (fun u => polynomial_rings_eq_lem_4420.ne_top (I.eq_top_of_isUnit_mem ((h_step_hyp_22870 _).1 u) ?_)) le hl (fun U u => ?_) (fun L _ φ i F => ?_) m
  · rw [map_C]
    exact (IsUnit.mk0 (O.subtype π) fun z => complex_analytic_eq_zero_of_mvpoly_poly_lem_12.ne_zero (Subtype.ext z)).map C
  · have sj := MvPolynomial.map_surjective (σ := Fin N) (residue O) residue_surjective
    have tensorKronecker : RingHom.ker (MvPolynomial.map (σ := Fin N) (residue O)) ≤ P := fun f z => le (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ((C_dvd_iff_map_hom_eq_zero _ π hr f).2 z)))
    have matrix_linear_mem_lem_2048 : ∀ f, MvPolynomial.map (residue O) f ∈ P.map (MvPolynomial.map (residue O)) → f ∈ P := fun f v => sup_le le_rfl tensorKronecker ((Ideal.comap_map_of_surjective _ sj P).le v)
    refine (C_dvd_iff_map_hom_eq_zero _ π hr U).2 (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 N _ _ (fun j => MvPolynomial.map (residue O) (G (ι j))) κ _ (Ideal.map_isPrime_of_surjective sj tensorKronecker)
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.mem_map_of_mem _ (le (Ideal.mem_sup_left (convexMeasureDef_456 _))))) (fun v => h2 (P.mul_mem_left h (matrix_linear_mem_lem_2048 _ (MatrixLinearNs1506.matrix_det_deriv_eq_lem_10 (residue O) G ι κ ▸ v))))
      (fun f v => ?_) _ (by rw [← map_rename]; exact Ideal.mem_map_of_mem _ u))
    obtain ⟨f, rfl⟩ := sj f
    obtain ⟨r, w⟩ := (ha l).2.2 f (matrix_linear_mem_lem_2048 f v) l
    obtain ⟨b, mvpoly_poly_eq_lem_1986, _, c1, e1⟩ := Submodule.mem_sup.1 w
    refine ⟨MvPolynomial.map (residue O) (h * (X l ^ r * a l)), fun z => (hP.mem_or_mem (matrix_linear_mem_lem_2048 _ z)).elim (fun z => h2 (P.mul_mem_right _ z)) fun z => (hP.mem_or_mem z).elim (coreArithmeticDef_1180 r)
      fun z => coreArithmeticDef_1180 e (by simpa using P.add_mem (ha l).2.1 z), ?_⟩
    rw [← map_mul, mul_assoc, mul_assoc, ← e1, mul_add, map_add, (C_dvd_iff_map_hom_eq_zero _ π hr _).1 ((Ideal.mem_span_singleton.1 c1).mul_left h), add_zero]
    exact (Ideal.span_le (I := (gen fun j => MvPolynomial.map (residue O) (G (ι j))).comap (MvPolynomial.map (residue O)))).2 (Set.range_subset_iff.2 fun j => Ideal.subset_span ⟨j, rfl⟩)
      ((Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft _ h) (gen (G ∘ ι)))).2 (Set.range_subset_iff.2 h1) (hG.ge mvpoly_poly_eq_lem_1986))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K →+* L, ψ.comp O.subtype = φ := ⟨IsFractionRing.lift i, RingHom.ext fun c => IsFractionRing.lift_algebraMap i c⟩
  have mm : ∀ p : CombinatoricsGraphNs8 N O, MvPolynomial.map φ p = MvPolynomial.map ψ (MvPolynomial.map O.subtype p) := fun p => by rw [MvPolynomial.map_map, hψ]
  have _i : CharZero L := charZero_of_injective_ringHom ψ.injective
  obtain ⟨Q, hQ, mQ, -⟩ := matrix_linear_le_lem_2338.integral L ψ
  have artin_galois_le_lem_2234 : I.map (MvPolynomial.map ψ) ≤ J.map (MvPolynomial.map φ) := Ideal.map_le_iff_le_comap.2 fun p u => by
    obtain ⟨d, c, d0, e⟩ := MatrixLinearNs1506.den O.subtype (fun z => by
      obtain ⟨a, b, m, rfl⟩ := IsFractionRing.div_surjective O z
      have := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) m
      exact ⟨a, b, this, mul_div_cancel₀ _ this⟩) p
    have v := Ideal.mem_map_of_mem (MvPolynomial.map φ) ((h_step_hyp_22870 c).2 (e ▸ I.mul_mem_left _ u))
    rw [mm, ← e, map_mul] at v
    exact (Ideal.unit_mul_mem_iff_mem _ (((IsUnit.mk0 _ d0).map C).map (MvPolynomial.map ψ))).1 v
  rcases MatrixLinearNs1506.mvpoly_poly_exists_of_ideal_prime_lem o.val_fld_4424 (fun j => MvPolynomial.map φ (G (ι j))) κ Q (fun j => (mQ _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ (by rw [mm]; exact Ideal.mem_map_of_mem _ ((h_step_hyp_22870 _).1 (convexMeasureDef_456 _)))⟩) (fun u => by
    obtain ⟨r, w⟩ := (mQ _).1 u l
    rw [MatrixLinearNs1506.matrix_det_deriv_eq_lem_10, ← map_X φ, ← map_pow, ← map_mul, mm] at w
    exact (hP.mem_or_mem (le (Ideal.mem_sup_left ((h_step_hyp_22870 _).2 (MatrixLinearNs1506.flat ψ I w))))).elim (coreArithmeticDef_1180 r) fun z => h2 (P.mul_mem_left h z)) F with u | ⟨u, u0, c, v⟩
  · exact ((mQ _).1 u l).imp fun _ w => .inl (artin_galois_le_lem_2234 w)
  · exact ((mQ _).1 v l).imp fun _ w => .inr ⟨u, u0, c, artin_galois_le_lem_2234 w⟩
end ProjectiveVarieties.F
