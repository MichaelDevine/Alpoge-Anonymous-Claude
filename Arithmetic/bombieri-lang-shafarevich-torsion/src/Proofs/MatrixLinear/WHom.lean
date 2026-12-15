import Proofs.MatrixLinear.WCoreArithmeticNs134
import Proofs.MatrixLinear.MatrixLinearNs2614CoreArithmeticExists
import Proofs.MatrixLinear.CombinatoricsGraphNs6IdealIff16
import Proofs.MatrixLinear.ProjectiveVarietiesSig
import Proofs.MatrixLinear.ProjectiveVarietiesOneDetProdMatrix
set_option autoImplicit false

noncomputable section
open MvPolynomial Set IsLocalRing SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E ProjectiveVarieties.SmoothCase

namespace ProjectiveVarieties.W
namespace MatrixLinearNs2614
variable {N n d a b σ D : ℕ} {K : Type} [Field K] {O : ValuationSubring K} {I : Ideal (CombinatoricsGraphNs8 N K)}

theorem hom (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∀ f ∈ I.comap (map O.subtype), ∀ m, homogeneousComponent m f ∈ I.comap (map O.subtype) :=
  fun f p m => Ideal.mem_comap.2 (by rw [mvpoly_poly_eq_lem_1232]; exact h _ p m)

theorem matrix_linear_prop_of_matrix_lem [CharZero K] [IsAlgClosed K] (o : CoreArithmeticNs14) (la : CoreArithmeticNs134) (sr : MatrixLinearNs602) (matrixLinearDef_1292 : MatrixLinearNs130)
    (cont_sum_eq_lem_2 : ∀ c ≤ σ, ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L] (G : Fin c → CombinatoricsGraphNs8 c F) (x : Fin c → L) (t : CombinatoricsGraphNs8 c F),
      (∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) → aeval x (mvpolyPolyMvpolyDef G id id) ≠ 0 → t.totalDegree ≤ 1 →
        ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ D ∧ Polynomial.aeval (aeval x t) χ = 0)
    (le : N + d ≤ σ) (finrankDef_12 : IsModel n d a b I) {κ : Fin (N - (n + 1)) → Fin N} (i : κ.Injective)
    (artin_galois_mem_lem_526 : ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) z, ArtinGaloisNs2186 (I.comap (map O.subtype)) (φ.comp (residue O)) z → ∃ l ∉ range κ, z l ≠ 0)
    {x : Fin N → ResidueField O} (x0 : x ≠ 0)
    (ta : ArtinGaloisNs2186 (I.comap (map O.subtype)) (residue O) x → ∀ v ∈ tangent_2 (I.comap (map O.subtype)) (residue O) x, (∀ l ∉ range κ, v l = 0) → v = 0)
    (va : ∀ f ∈ I.comap (map O.subtype), f.IsHomogeneous D → eval₂ (residue O) x f = 0) : ArtinGaloisNs2186 (I.comap (map O.subtype)) (residue O) x ∧
      ∃ G : Fin (N - (n + 1)) → CombinatoricsGraphNs8 N O, (∀ j, G j ∈ I.comap (map O.subtype) ∧ (G j).IsHomogeneous D) ∧ eval₂ (residue O) x (mvpolyPolyMvpolyDef G id κ) ≠ 0 := by
  classical
  have := submodule_mem_lem_6 O
  obtain ⟨matrix_linear_le_lem_2338, hI, -⟩ := (la N n K I).1 d a b finrankDef_12
  have nN := ((la N n K I).2 matrix_linear_le_lem_2338).2.2 inferInstance
  have combinatoricsGraphDef_556 : I = IsAbsExistsPred10 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext finrankDef_12.cut
  obtain ⟨P, pr, hP, ln⟩ := finrankDef_12.integral K (RingHom.id K)
  obtain rfl : P = I := Ideal.ext fun f => by
    rw [hP, show (map (RingHom.id K) : CombinatoricsGraphNs8 N K →+* CombinatoricsGraphNs8 N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id, ← CombinatoricsGraphNs6.ideal_iff_lem_16, combinatoricsGraphDef_556, CombinatoricsGraphNs6.core_arithmetic_eq_lem_5028]
  obtain ⟨L, _, _, ξ, mvpolyPolySuppDef_90, hξ⟩ := generic P
  have on : ArtinGaloisNs2186 P (algebraMap K L) ξ := ⟨fun z => X_ne_zero (R := K) (⟨0, by omega⟩ : Fin N) (ln _ ((hξ _).2 (by simp [z])) (isHomogeneous_X _ _)), fun f m => (hξ f).1 m⟩
  have matrix_eq_zero_lem_168 : ∀ f, f ∈ P.comap (map O.subtype) ↔ aeval ξ (map O.subtype f) = 0 := fun f => hξ _
  have h_step_hyp_43616 : ∀ f, eval₂ ((algebraMap K L).comp O.subtype) ξ f = aeval ξ (map O.subtype f) := fun f => (eval₂_map _ _ _ _).symm
  have it := matrixLinearDef_1292 N O L ((algebraMap K L).comp O.subtype) _ (range κ)ᶜ ξ (hom hI) (fun f m => (h_step_hyp_43616 f).trans ((matrix_eq_zero_lem_168 f).1 m)) artin_galois_mem_lem_526
  obtain ⟨Z, h_step_hyp_7534, IsConvexMeasureExistsPred82⟩ := abs_sum_le_of_matrix_det_lem _ (residue O) x it
  rw [show range ((algebraMap K L).comp O.subtype) = algebraMap K L '' O from Set.ext fun y =>
    ⟨fun ⟨u, e⟩ => ⟨u, u.2, e⟩, fun ⟨u, m, e⟩ => ⟨⟨u, m⟩, e⟩⟩] at it
  obtain ⟨w, li, hw⟩ := matrix_linear_le_lem_2338.smooth L _ ξ on.1 on.2
  have lF : Subring.closure (algebraMap K L '' O ∪ ξ '' (range κ)ᶜ) ≤ (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)).toSubring := Subring.closure_le.2
    (union_subset (image_subset_iff.2 fun u _ => IntermediateField.algebraMap_mem _ u) (IntermediateField.subset_adjoin K _))
  obtain ⟨inj, polynomial_rings_eq_lem_3548⟩ := ncard_supp_eq_zero_of_lin_indep_lem o.derive o.val_fld_4424 i mvpolyPolySuppDef_90 (by omega) li (fun v m f z => hw.le m f ((hξ f).2 z)) fun l =>
    ((it l).map_of_comp_eq (T := IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) ((Subring.subtype _).codRestrict _ fun u => lF u.2) (RingHom.id L) rfl).isAlgebraic
  obtain ⟨G, mG, derivSumDef_2⟩ := matrix_det_ne_zero_of_sum_lem_10 (algebraMap K L) ξ {g | g ∈ P ∧ g.IsHomogeneous d} i fun v h => inj v (hw.ge (by
    have s : Ideal.span {g | g ∈ P ∧ g.IsHomogeneous d} ≤ CombinatoricsGraphNs6.idealDef_134 (algebraMap K L) ξ v := Ideal.span_le.2 fun f m => (CombinatoricsGraphNs6.matrix_linear_iff_lem_288 _ _ _ f).2 ⟨on.2 f m.1, h f m⟩
    rw [combinatoricsGraphDef_556, CombinatoricsGraphNs6.matrix_linear_eq_of_ideal_lem_92 _ _ _ ⟨on.1, fun f m => ((CombinatoricsGraphNs6.matrix_linear_iff_lem_288 _ _ _ f).1 (s m)).1⟩]
    exact fun f m => ((CombinatoricsGraphNs6.matrix_linear_iff_lem_288 _ _ _ f).1 (s m)).2))
  obtain ⟨θ, hθ⟩ := matrixLinearDef_20 (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) i fun l m => IntermediateField.subset_adjoin K _ ⟨l, m, rfl⟩
  have : CharZero (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) := algebraRat.charZero _
  obtain ⟨l, xl⟩ := Function.ne_iff.1 x0
  have one : ∀ s : Fin N → ResidueField O, (∀ u ∈ (· - x) '' Z, ∑ i, s i * u i = 0 → u = 0) → ArtinGaloisNs2186 (P.comap (map O.subtype)) (residue O) x ∧
      ∃ f, (f ∈ P.comap (map O.subtype) ∧ f.IsHomogeneous D) ∧ ∃ u ≠ 0, ∀ j, eval₂ (residue O) x (pderiv (κ j) f) = u * s (κ j) := fun s hs => by
    choose t ht using fun l => residue_surjective (s l)
    obtain ⟨χ, prop_fld_28, h_nat_deg_le_hyp_104, h_poly_hyp_46⟩ := cont_sum_eq_lem_2 _ (by omega) _ L (fun j => θ (G j)) (ξ ∘ κ) (θ (∑ l, C (t l : K) * X l))
      (fun j => ⟨(hθ _).2.1.trans ((mG j).2.totalDegree_le.trans (by omega)), (hθ _).1.trans ((hξ _).1 (mG j).1)⟩)
      (by
        rw [show mvpolyPolyMvpolyDef (fun j => θ (G j)) id id = θ (mvpolyPolyMvpolyDef G id κ) from (congrArg Matrix.det (Matrix.ext fun p q => (hθ (G p)).2.2 q)).trans (θ.map_det _).symm, (hθ _).1]
        exact derivSumDef_2)
      ((hθ _).2.1.trans (IsHomogeneous.sum _ _ 1 fun l _ => isHomogeneous_C_mul_X _ l).totalDegree_le)
    rw [(hθ _).1, show aeval ξ (∑ l, C (t l : K) * X l : CombinatoricsGraphNs8 N K) = ∑ l, (t l : K) • ξ l by simp [Algebra.smul_def]] at h_poly_hyp_46
    obtain ⟨f, supp_coeff_eq_lem_2, m, coreArithmeticDef_1244, hf, f1, f2⟩ := sr N _ D K L O ξ κ _ t x χ matrix_eq_zero_lem_168 (hom hI) polynomial_rings_eq_lem_3548 it prop_fld_28 h_nat_deg_le_hyp_104 h_poly_hyp_46 fun k _ φ z p q r => by
      obtain ⟨y, my, rfl⟩ := IsConvexMeasureExistsPred82 k φ z (fun f e => p f ((matrix_eq_zero_lem_168 f).2 ((h_step_hyp_43616 f).symm.trans e))) q
      rw [sub_eq_zero.1 (hs _ ⟨y, my, rfl⟩ (φ.injective (by simpa [ht] using r)))]
    have mF : X l ^ (D - m) * f ∈ P.comap (map O.subtype) ∧ (X l ^ (D - m) * f).IsHomogeneous D :=
      ⟨Ideal.mul_mem_left _ _ supp_coeff_eq_lem_2, by simpa [Nat.sub_add_cancel coreArithmeticDef_1244] using (isHomogeneous_X_pow l (D - m)).mul hf⟩
    have z := va _ mF.1 mF.2
    rw [eval₂_mul, eval₂_pow, eval₂_X] at z
    replace z := (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ xl)
    have h_step_hyp_9448 : ArtinGaloisNs2186 (P.comap (map O.subtype)) (residue O) x := ⟨x0, fun g p => by_contra fun q => f1 ⟨g, p, q⟩ z⟩
    obtain ⟨H, coreArithmeticDef_2596, h_diff_on_diff_hyp_44⟩ := matrix_det_ne_zero_of_sum_lem_10 (residue O) x (P.comap (map O.subtype)) i (ta h_step_hyp_9448)
    obtain ⟨u, u0, hu⟩ := f2 H coreArithmeticDef_2596 h_step_hyp_9448.2 h_diff_on_diff_hyp_44
    refine ⟨h_step_hyp_9448, _, mF, x l ^ (D - m) * u, mul_ne_zero (pow_ne_zero _ xl) u0, fun j => ?_⟩
    rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, z, hu, ht, eval₂_pow, eval₂_X]
    ring
  obtain ⟨s₀, h₀⟩ := artin_galois_exists_lem_6 (h_step_hyp_7534.image (· - x))
  obtain ⟨s, hs, core_arithmetic_eq_lem_10620⟩ := matrix_det_ne_zero_of_inj_lem (h_step_hyp_7534.image (· - x)) i
  choose f supp_coeff_eq_lem_2 u u0 hu using fun p => (one _ (hs p)).2
  refine ⟨(one _ h₀).1, f, supp_coeff_eq_lem_2, ?_⟩
  rw [show eval₂ (residue O) x (mvpolyPolyMvpolyDef f id κ) = (Matrix.of fun p j => u p * (Matrix.of fun p j => s p (κ j)) p j).det from
    ((eval₂Hom (residue O) x).map_det _).trans (congrArg Matrix.det (Matrix.ext hu)), Matrix.det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun p _ => u0 p) core_arithmetic_eq_lem_10620
end MatrixLinearNs2614
open MatrixLinearNs2614

theorem computable_eq_lem_292 : CoreArithmeticNs14 → IsComputableEqPred14 → CoreArithmeticNs134 → IsPolyNatDegTotDegExistsPred → MatrixLinearNs602 → IsIdealLinIndepSubmoduleExistsPred → MatrixLinearNs130 → IsMatrixLinearExistsPred548 := by
  rintro o e la ⟨c, cc, cont_sum_eq_lem_2⟩ sr core_arithmetic_eq_lem_16174 matrixLinearDef_1292
  refine ⟨fun σ => σ + c σ, ((e id c).2 Computable.id cc).1, fun σ => ⟨Nat.le_add_right _ _, fun N n d a b K _ _ O I le finrankDef_12 matrix_linear_le_lem_2338 cl x x0 va => ?_⟩⟩
  have := submodule_mem_lem_6 O
  have artin_galois_le_lem_2234 := o.subst
  have matrix_eq_zero_lem_168 := hom (O := O) ((la N n K I).1 d a b finrankDef_12).2.1
  have nN := ((la N n O _).2 matrix_linear_le_lem_2338).2.2 inferInstance
  obtain ⟨w, li, hw⟩ : ∃ w : Fin (n + 1) → Fin N → ResidueField O, LinearIndependent (ResidueField O) w ∧ (ArtinGaloisNs2186 (I.comap (map O.subtype)) (residue O) x →
      (Submodule.span (ResidueField O) (range w) : Set _) = tangent_2 (I.comap (map O.subtype)) (residue O) x) := by
    by_cases h : ArtinGaloisNs2186 (I.comap (map O.subtype)) (residue O) x
    · exact (matrix_linear_le_lem_2338.smooth _ _ x h.1 h.2).imp fun w p => ⟨p.1, fun _ => p.2⟩
    · exact ⟨_, (Pi.basisFun (ResidueField O) (Fin N)).linearIndependent.comp _ (Fin.castLE_injective nN), fun p => absurd p h⟩
  obtain ⟨g', κ, i, artin_galois_mem_lem_526, ta⟩ := core_arithmetic_eq_lem_16174 N n _ _ w (((la N n O _).2 matrix_linear_le_lem_2338).2.1 _ (residue O)) (fun f p m => by
    obtain ⟨f, q, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ residue_surjective)).1 p
    rw [← mvpoly_poly_eq_lem_1232]
    exact Ideal.mem_map_of_mem _ (matrix_eq_zero_lem_168 f q m)) li
  obtain ⟨g, rfl⟩ := lift g'
  have mv : (move (Matrix.GeneralLinearGroup.map O.subtype g) I).comap (map O.subtype) = move g (I.comap (map O.subtype)) := Ideal.ext fun f => by
    rw [Ideal.mem_comap, MatrixLinearNs224.matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234, MatrixLinearNs224.matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234, Ideal.mem_comap, ((artin_galois_le_lem_2234 N O f).2.2.2.2.2.1 K O.subtype).1, ← map_inv]
    rfl
  have convexMeasureDef_464 : (g.val.map (residue O)).mulVec ((g⁻¹.val.map (residue O)).mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  have k := matrix_linear_prop_of_matrix_lem (D := σ + c σ) (O := O) (x := (g⁻¹.val.map (residue O)).mulVec x) o la sr matrixLinearDef_1292
    (fun r h F L _ _ _ _ G y t p q s => (cont_sum_eq_lem_2 σ r h F L G y t p q s).imp fun χ u => ⟨u.1, u.2.1.trans (Nat.le_add_left _ _), u.2.2⟩) le
    ((o.val_fld_2112 N n a b K I (Matrix.GeneralLinearGroup.map O.subtype g)).2 d finrankDef_12) i
  rw [mv] at k
  obtain ⟨h_step_hyp_9448, G, mG, derivSumDef_2⟩ := k (fun k _ φ z p => artin_galois_mem_lem_526 k φ z (by rw [← MatrixLinearNs224.matrix_eq_of_ideal_lem artin_galois_le_lem_2234]; exact (CombinatoricsGraphNs6.matrix_linear_iff_of_ideal_lem_6 _ _ φ z).2 p))
    (fun z => x0 (by rw [← convexMeasureDef_464, z, Matrix.mulVec_zero])) (fun p v q => ta v (by
      rw [MatrixLinearNs224.matrix_linear_iff_of_ideal_lem_2 artin_galois_le_lem_2234, convexMeasureDef_464] at p
      rw [MatrixLinearNs224.matrix_linear_iff_of_ideal_lem_4 artin_galois_le_lem_2234, convexMeasureDef_464, ← hw p] at q
      exact q)) fun f p q => by
      rw [← MatrixLinearNs224.polynomial_rings_eq_of_mvpoly_poly_lem_1238]
      exact va _ ((MatrixLinearNs224.matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234 g _ f).1 p) ((artin_galois_le_lem_2234 N O f).2.2.1 _ _ q)
  rw [MatrixLinearNs224.matrix_linear_iff_of_ideal_lem_2 artin_galois_le_lem_2234, convexMeasureDef_464] at h_step_hyp_9448
  obtain ⟨κ', h⟩ := ArtinGaloisNs1548.matrix_linear_ne_zero_lem_388 _ x artin_galois_le_lem_2234 g⁻¹ derivSumDef_2
  exact ⟨h_step_hyp_9448, _, κ', fun j => ⟨(MatrixLinearNs224.matrix_linear_iff_of_ideal_lem_20 artin_galois_le_lem_2234 g _ _).1 (mG j).1, (artin_galois_le_lem_2234 N O _).2.2.1 _ _ (mG j).2⟩, h⟩
end ProjectiveVarieties.W
