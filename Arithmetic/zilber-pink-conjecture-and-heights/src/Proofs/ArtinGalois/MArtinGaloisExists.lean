import Proofs.ArtinGalois.MPrimeExists36
import Proofs.LinearRecurrence.WAbs32
import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.CombinatoricsGraph.NMvpolyPolyTot

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.M
open Matrix PureShimura.L PureShimura.LT.A Polynomial IntermediateField PureShimuraBounds.W
variable {D : PolynomialRingsNs280}
theorem _root_.PureShimuraBounds.W.artin_galois_exists_lem_338 (h : ArtinGaloisNs1596 D) : ∃ Z, PolynomialRingsNs1402 D (K := ℂ) Z := by
  obtain ⟨J, -, E, r, A, P, cm, F, IsMatrixSumEqPred2, r2⟩ := h
  have t := det_eq_lem_342 P
  have h_step_hyp_5202 : ∀ i j, A i j = A j i := fun i j => congrFun₂ IsMatrixSumEqPred2 j i
  obtain ⟨i, j, d, a⟩ : ∃ i j, i ≠ j ∧ A i j = -1 := by
    by_contra! n
    obtain ⟨w, polynomial_rings_lt_lem_158, p⟩ := P.matrix_linear_le_lem_378.1.pos
    refine absurd ((P.matrix_linear_le_lem_378.1.con {⟨0, by omega⟩} ⟨_, rfl⟩ fun i a j b => (by_contra fun d : i ≠ j => ?_ : i = j) ▸ a).ge
      (Set.mem_univ ⟨1, r2⟩)) (by simp)
    have := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun e => by simpa [d] using congrFun e i
    simp only [star_trivial, mulVec_add, add_dotProduct, single_dotProduct, one_mul, Pi.add_apply, mulVec_single_one, col_apply,
      mul_diagonal, t.two, h_step_hyp_5202 j i] at this
    have : A i j ≤ -2 := by have := P.matrix_linear_le_lem_378.1.neg i j d; have := n i j d; omega
    nlinarith [polynomial_rings_lt_lem_158 i, polynomial_rings_lt_lem_158 j]
  obtain ⟨θ, h_le_hyp_7984, -, h_step_hyp_47404, pl, T, T1, MatrixLinearNs352⟩ := norm_lt_of_prime_lem cm
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : IsPolynomialRingsEqPred490 D.n ℂ →+ IsPolynomialRingsEqPred490 D.n ℂ, ∀ x, Φ x = ∑ σ ∈ T, S σ x :=
    ⟨.mk' (fun x => ∑ σ ∈ T, S σ x) fun _ _ => by simp only [map_add, Finset.sum_add_distrib], fun _ => rfl⟩
  have one : ∀ σ ∈ T, ∀ x ∈ CoreArithmeticNs2152 D.L P.e P.f, ∀ y ∈ CoreArithmeticNs2152 D.L P.e P.f, B D.L (S σ x) (Φ y) = S σ (B D.L x y) := fun σ m x a y b => by
    rw [hΦ, map_sum, Finset.sum_eq_single_of_mem σ m fun ρ m' n => t.polynomialRingsDef_124 F (fun p => n (MatrixLinearNs352 _ m _ m' (p θ h_le_hyp_7984 h_step_hyp_47404)).symm) a b, matrix_eq_lem_1498]
  have matrix_linear_iff_lem_120 := primeDef_176 t d a (h_step_hyp_5202 j i ▸ a)
  generalize IsConvexMeasureExistsPred82 : ![![0, P.e i, B D.L (P.e i) (P.e j)], ![P.f i, 0, P.e j], ![B D.L (P.f j) (P.f i), P.f j, 0]] = Z at matrix_linear_iff_lem_120
  have mZ : ∀ p q, Z p q ∈ CoreArithmeticNs2152 D.L P.e P.f ∧ ArtinGaloisNs846 E (Z p q) := IsConvexMeasureExistsPred82 ▸ artin_galois_prop_lem_1666 (fun x => x ∈ CoreArithmeticNs2152 D.L P.e P.f ∧ ArtinGaloisNs846 E x)
    ⟨zero_mem _, fun _ => zero_mem E⟩ ⟨submodule_mem_lem_332 i, t.polynomial_rings_mem_lem_312 i⟩ ⟨artin_galois_mem_lem_134 (submodule_mem_lem_332 i) (submodule_mem_lem_332 j), (t.polynomial_rings_mem_lem_312 i).matrix_linear_le_of_matrix_lem_2 (t.polynomial_rings_mem_lem_312 j)⟩ ⟨submodule_le_lem_174 i, t.supp_coeff_eq_lem_2 i⟩ ⟨submodule_mem_lem_332 j, t.polynomial_rings_mem_lem_312 j⟩
    ⟨artin_galois_mem_lem_134 (submodule_le_lem_174 j) (submodule_le_lem_174 i), (t.supp_coeff_eq_lem_2 j).matrix_linear_le_of_matrix_lem_2 (t.supp_coeff_eq_lem_2 i)⟩ ⟨submodule_le_lem_174 j, t.supp_coeff_eq_lem_2 j⟩
  suffices H : PolynomialRingsNs1402 D fun p q => Φ (Z p q) from ⟨_, H⟩
  refine ⟨matrix_linear_iff_lem_120.map Φ (P := (· ∈ CoreArithmeticNs2152 D.L P.e P.f)) (fun p q => (mZ p q).1) fun x y a b => ⟨artin_galois_mem_lem_134 a b, ?_⟩, fun W w id => ?_⟩
  · show B D.L (Φ x) (Φ y) = Φ (B D.L x y)
    rw [hΦ x, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun σ m => one σ m x a y b, hΦ]
  replace w : Φ (P.e i) ∈ W := by subst IsConvexMeasureExistsPred82; exact w
  have id' : ∀ w ∈ W, ∀ b, B D.L w b ∈ W := fun w m b => by rw [det_sum_eq_of_matrix_lem]; exact neg_mem (id b w m)
  have al : ∀ σ ∈ T, ∀ k, P.e k ∈ W.comap (S σ) ∧ P.f k ∈ W.comap (S σ) := fun σ m => by
    refine artin_galois_mem_of_submodule_lem_10 t P.matrix_linear_le_lem_378.1 h_step_hyp_5202 (fun w m b => ?_) (i := i) ((Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_)
    · rw [Submodule.mem_comap, matrix_eq_lem_1498]; exact id' _ m _
    · rw [← t.artinGaloisDef_18, Submodule.mem_comap, ← one σ m _ (artin_galois_mem_lem_134 (submodule_mem_lem_332 i) (submodule_le_lem_174 i)) _ (submodule_mem_lem_332 i)]; exact id _ _ w
  refine eq_top_iff.2 fun x _ => LT.A.gen P (fun x a y _ => id' x a y) (fun ρ k => ?_) (convex_measure_iff_lem_52.2 fun _ => trivial)
  obtain ⟨σ, m, e⟩ := T1 ρ
  obtain h | h := (pl _ _ e).IsCoreArithmeticEqPred2 cm
  · rw [(t.polynomial_rings_mem_lem_312 k).congr h]; exact (al σ m k).1
  · rw [(t.polynomial_rings_mem_lem_312 k).conj h, (t.polynomial_rings_mem_lem_312 k).matrix_linear_eq_lem_2540 cm, t.polynomial_rings_eq_lem_2330]; exact Submodule.smul_mem (W.comap (S σ)) _ (al σ m k).2
theorem _root_.PureShimuraBounds.W.artin_galois_eq_zero_lem_154 {Z} : PolynomialRingsNs1402 D (K := ℂ) Z ↔ MatrixLinearNs100 (ad D.L ℂ · *ᵥ ·) Z ∧ ∀ M : CoreArithmeticNs1920 D.n ℂ, M *ᵥ Z 0 1 = 0 →
    (∀ b w, M *ᵥ w = 0 → M *ᵥ ad D.L ℂ b *ᵥ w = 0) → M = 0 :=
  ⟨fun h => ⟨h.1, fun M a b => toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 (h.2 _ a b))⟩, fun h => ⟨h.1, fun W a b =>
    let ⟨M, e⟩ := matrix_iff_of_submodule_lem_2 W
    eq_top_iff.2 fun x _ => (e x).1 (by rw [h.2 M ((e _).2 a) fun c w m => (e _).2 (b c w ((e w).1 m)), zero_mulVec])⟩⟩
end PureShimura.CoreArithmeticNs3740.M
namespace PureShimuraBounds.W
open PureShimura PureShimura.CoreArithmeticNs3740.M K Polynomial IntermediateField
variable {D : PolynomialRingsNs280} {R : ℕ}
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
theorem artin_galois_eq_of_abs_lem_24 (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (b : ContainsSpecialLinear R) (l : D.n ≤ R) (hc : ∀ i j k, |D.L.c i j k| ≤ R) :
    IsArtinGaloisEqPred1512 (A 40 R) fun p : Unit × (Fin 3 → Fin 3 → Fin D.n → ℂ) => PolynomialRingsNs1402 D p.2 := by
  have := matrixMatrixDef_114.coreArithmeticDef_2880 b
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) D.n 0 := ⟨l⟩
  have : ∀ i, LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 b) ((D.L.c i).map (Int.cast : ℤ → ℂ)) 1 := fun i => ⟨fun y => (LinearRecurrenceNs138.int (E := ℂ) (c := D.L.c i y.1 y.2.1)
    (h := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hc _ _ _))⟩) (i := 0)).al y.2.2⟩
  simp only [artin_galois_eq_zero_lem_154, CoreArithmeticNs3740.M.MatrixLinearNs100, ad]
  exact polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 40
theorem prime_abs_exists_lem_10 (R : ℕ) : artin_galois_le_lem_2990 ((R + 1) ^ R * 2 ^ R) ≤ A 30 R := by
  simp only [artin_galois_le_lem_2990, absDef_32]
  exact N.polynomial_rings_le_lem_384 _
theorem prime_exists_lem_24 (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (wi : IsPolynomialRingsEqPred660) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsEqPred330) (fl : IsPolyDiscrFinrankExistsPred2) (li : IsNormAbsNeZeroPred) (b : ContainsSpecialLinear R) (l : D.n ≤ R) (hc : ∀ i j k, |D.L.c i j k| ≤ R)
    (h : CoreArithmeticNs3740.ArtinGaloisNs1596 D) : ∃ r ≤ A 74 R, ∃ _ : Fact r.Prime, 16 ≤ r ∧ ∃ Z, PolynomialRingsNs1402 D (K := ℚ_[r]) Z ∧ ∀ i j, ‖Z i j‖ ≤ 1 := by
  obtain ⟨Z, h⟩ := artin_galois_exists_lem_338 h
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) D.n 0 := ⟨l⟩
  have c : diff_deriv_eq_lem ℂ (Fin 3 → Fin 3 → Fin D.n → ℂ) ≤ A 40 R := absDef (coreArithmeticDef_2880 b) _ 40
  have c0 : ∀ x, diff_deriv_eq_lem ℂ Unit ≤ x := fun x => Fintype.card_empty.trans_le x.zero_le
  have mvpoly_poly_eq_lem_1986 : ContainsSpecialLinear (A 40 R) := b.trans (P.matrix_linear_le_lem_576 _ _)
  obtain ⟨Z, h, u⟩ := (wi _ _ _ mvpoly_poly_eq_lem_1986 (c0 _) c _ (artin_galois_eq_of_abs_lem_24 matrixMatrixDef_114 b l hc) () () Z h).1
  replace u := IsMvpolyPolyCoeffNeZeroPred.1 _ _ _ (mvpoly_poly_eq_lem_1986.trans (P.matrix_linear_le_lem_576 2 _)) (c0 _) (c.trans (P.matrix_linear_le_lem_576 2 _)) () Z nofun u
  have polynomial_rings_eq_lem_4406 : ContainsSpecialLinear (A 1 (A 2 (A 40 R))) := (mvpoly_poly_eq_lem_1986.trans (P.matrix_linear_le_lem_576 _ _)).trans (P.matrix_linear_le_lem_576 _ _)
  have e : A 74 R = A 30 (A 1 (A 1 (A 2 (A 40 R)))) := by simp only [A, ← Function.iterate_add_apply]
  rw [e]
  generalize A 1 (A 2 (A 40 R)) = R' at u polynomial_rings_eq_lem_4406
  obtain ⟨-, -, ζ, ⟨Q, q0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩, i, e, -⟩ := fl R' (.range (MatrixLinearNs44.e (K := ℂ) Z)) polynomial_rings_eq_lem_4406 (Set.forall_mem_range.2 u)
  have d := minpoly.isIntegrallyClosed_dvd i matrix_linear_ne_zero_lem_334
  obtain ⟨r, _, r1, r2, ⟨φ⟩⟩ := IsCoreArithmeticEqPred10 i ((natDegree_le_of_dvd d q0).trans witt_subspace_eq_lem_336) fun z m =>
    (li _ z ⟨Q, q0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, aeval_eq_zero_of_dvd_aeval_eq_zero d m⟩).1
  replace r1 := (P.matrix_linear_le_lem_576 1 _).trans_lt r1
  refine ⟨r, r2.trans (prime_abs_exists_lem_10 _), ‹_›, (P.IsCoreArithmeticEqPred2 polynomial_rings_eq_lem_4406).trans r1.le, _, (PolynomialRingsNs1402.ideal_prime_eq_zero_lem (K := ℚ⟮ζ⟯) (K' := ℂ) (Z := fun p q k =>
    ⟨Z p q k, e.ge (subset_adjoin _ _ ⟨(p, q, k, ()), rfl⟩)⟩) h).up φ, fun p q => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => combinatorics_graph_le_of_fin_place_lem_2 ?_ r1⟩
  rw [Function.comp_apply, ← map_natCast φ, ← map_mul]
  exact (isIntegral_algebraMap_iff.1 (show IsIntegral ℤ (algebraMap _ ℂ _) by
    rw [map_mul, map_natCast]; exact (li _ _ (u (p, q, k, ()))).2.2.2.2.1)).map φ.toIntAlgHom
end PureShimuraBounds.W
