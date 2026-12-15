import Proofs.ArtinGalois.ACoreArithmeticEq
import Proofs.MatrixLinear.UMatrixLinearExistsPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
open PureShimura.MatrixLinearNs1342 (ArtinGaloisNs912 CombinatoricsGraphNs978 IsMatrixMemPred10 matrix_linear_le_lem_12 idealSumDef absMeasurableDef AbelianHeightsNs16 CoreArithmeticNs782 CoreArithmeticNs3798 IsPolynomialRingsEqZeroPred ConvexMeasureSitesNs zmodDef_386 MatrixLinearNs2008 IsMatrixLinearEqPred912)
open PureShimura.W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54)
open PureShimura.CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)

section
variable {n r : ℕ} {L : MatrixMatrixSumStruct n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}
theorem artin_galois_exists_lem_598 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) {V : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (h : ∀ σ, ∀ v ∈ V, S σ v ∈ V) : ∃ U : MatrixLinearNs1520 n, core_arithmetic_le_lem U = V := by
  classical
  have lt : ∀ {u v : IsPolynomialRingsEqPred490 n ℂ} {k}, (∀ i, v i = 0 → u i = 0) → v k ≠ 0 → u k = 0 →
      (Finset.univ.filter fun i => u i ≠ 0).card < (Finset.univ.filter fun i => v i ≠ 0).card := fun {u v k} a b c =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i d => by simpa using mt (a i) (by simpa using d)).2
      ⟨k, by simpa using b, by simpa using c⟩)
  have ex : ∀ v ∈ V, ∀ k, v k ≠ 0 → ∃ w j, coeff_deg_sum_mem_lem w ∈ V ∧ coeff_deg_sum_mem_lem w j = 1 ∧ ∀ i, v i = 0 → coeff_deg_sum_mem_lem w i = 0 := fun v => by
    induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
    subst hn
    intro m k d
    have z : ∀ i, v i = 0 → ((v k)⁻¹ • v) i = 0 := fun i a => by simp [a]
    have o : ((v k)⁻¹ • v) k = 1 := inv_mul_cancel₀ d
    have m' := V.smul_mem (v k)⁻¹ m
    generalize (v k)⁻¹ • v = u at *
    by_cases! c : ∀ ρ i, (S ρ u - u) i = 0
    · choose q hq using fun i => artin_galois_eq_lem_2448 a2 (c := u i) fun ρ => sub_eq_zero.1 (c ρ i)
      obtain rfl : coeff_deg_sum_mem_lem q = u := funext hq
      exact ⟨q, k, m', o, z⟩
    · obtain ⟨ρ, j, c⟩ := c
      have z' : ∀ i, v i = 0 → (S ρ u - u) i = 0 := fun i a => show ρ (u i) - u i = 0 by simp [z i a]
      obtain ⟨w, j, a, b, e⟩ := ih _ (lt z' d (show ρ (u k) - u k = 0 by simp [o])) _ rfl (sub_mem (h ρ u m') m') j c
      exact ⟨w, j, a, b, fun i f => e i (z' i f)⟩
  refine ⟨(V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), le_antisymm (Submodule.span_le.2 (by
    rintro _ ⟨x, a, rfl⟩; exact a)) fun v => ?_⟩
  induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
  subst hn
  intro m
  by_cases! c : ∀ k, v k = 0
  · rw [show v = 0 from funext c]; exact zero_mem _
  obtain ⟨k, c⟩ := c
  obtain ⟨w, j, a, b, e⟩ := ex v m k c
  rw [← sub_add_cancel v (v j • coeff_deg_sum_mem_lem w)]
  exact add_mem (ih _ (lt (k := j) (fun i f => by simp [f, e i f]) (fun f => one_ne_zero (b.symm.trans (e j f))) (by simp [b])) _ rfl
    (sub_mem m (V.smul_mem _ a))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, a, rfl⟩))
theorem CoreArithmeticNs1322.coeffZmodWittDef {e f : Fin r → IsPolynomialRingsEqPred490 n ℂ} {c : Fin r → ℂ} (t : CoreArithmeticNs1322 L E A e f c) (cm : CombinatoricsGraphNs366 E) (matrix_linear_le_lem_378 : CombinatoricsGraphAlgNs A ∧ 0 < r) (F : SchemesCurvesStruct258 L E e f)
    {J : IsPolynomialRingsEqPred490 n ℝ} {μ : LinearRecurrenceNs94 → Fin r → ℤ} (h : ∀ σ i, B L (mvpoly_poly_eq_lem_10 J) (S σ (e i)) = (I * μ σ i) • S σ (e i)) {U : MatrixLinearNs1520 n}
    (s : Lie.Sub L (core_arithmetic_le_lem U)) (m : ∀ σ i, S σ (e i) ∈ core_arithmetic_le_lem U) (g : ∀ W, (∀ σ, ∀ x ∈ CoreArithmeticNs2152 L e f, S σ x ∈ W) → core_arithmetic_le_lem U ≤ W) :
    ∃ P : MatrixLinearNs946 L J E A U, P.Full ∧ P.μ = μ := by
  refine ⟨⟨e, f, c, μ, matrix_linear_le_lem_378, fun i => ⟨t.e0 i, fun k => ⟨t.polynomial_rings_mem_lem_312 i k, t.supp_coeff_eq_lem_2 i k⟩, t.polynomial_rings_eq_lem_2330 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.coreArithmeticDef_570 i j⟩, h, fun σ i j => ?_, ⟨⟨s, m⟩,
    fun W w => g W fun σ x a => submodule_mem_lem_256 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.PolynomialRingsNs90]; exact W.smul_mem _ (w.2 _ i)⟩) a⟩, fun W abelianHeightsDef_260 complexAnalyticDef_38 σ i j => (F σ).elim
    (fun p => core_arithmetic_prop_lem_1694 abelianHeightsDef_260 complexAnalyticDef_38 (artin_galois_mem_lem_134 (t.artin_galois_mem_lem_938 cm p (submodule_mem_lem_332 i)) (submodule_mem_lem_332 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : CoreArithmeticNs226 E σ (.refl ℂ)
  · rcases CoreArithmeticNs226.IsCoreArithmeticEqPred2 cm p.symm with k | k
    · rw [((t.polynomial_rings_mem_lem_312 i).matrix_linear_le_of_matrix_lem_2 (t.supp_coeff_eq_lem_2 i)).congr k]; exact t.complexAnalyticDef_2 i j
    · rw [((t.polynomial_rings_mem_lem_312 i).matrix_linear_le_of_matrix_lem_2 (t.supp_coeff_eq_lem_2 i)).conj k, show S val_lt_lem_128 (S (.refl ℂ) (B L (e i) (f i))) = _ from t.mvpolyPolyDef_12 i, map_neg, LinearMap.neg_apply,
        t.complexAnalyticDef_2, neg_zero]
  · exact t.polynomialRingsDef_124 F p (artin_galois_mem_lem_134 (submodule_mem_lem_332 i) (submodule_le_lem_174 i)) (artin_galois_mem_lem_134 (submodule_mem_lem_332 j) (submodule_le_lem_174 j))
end

variable {D : PolynomialRingsNs280} {J : IsPolynomialRingsEqPred490 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : LinearRecurrenceNs94 → ι → ℤ}
  {𝔪 h_submodule_hyp_14 : Submodule ℂ (CombinatoricsGraphNs978 ι)} {ρ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 ι} {U : Finset ι} {t : CoreArithmeticNs1920 D.n ℚ} (R : ArtinGaloisNs912 D J E h ν 𝔪 ρ) (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170)
  (l : ConvexMeasureSitesNs E h ν 𝔪 h_submodule_hyp_14 U)
include R a2 l
theorem matrix_iff_lem_176 : ∃ (V : MatrixLinearNs1520 D.n) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : MatrixLinearNs946 D.L J E A V), P.Full ∧ Aᵀ = A ∧ 2 ≤ r ∧
    (∃ σ, P.μ σ ≠ 0) ∧ (∀ v, v ∈ core_arithmetic_le_lem V ↔ ∀ σ, ρ (S σ v) ∈ h_submodule_hyp_14) ∧ ∀ x ∈ SchemesCurvesNs922 E ρ, ρ x ∈ h_submodule_hyp_14 → x ∈ core_arithmetic_le_lem V := by
  have cm := R.mem.2.1
  obtain ⟨r, A, e, c, μ, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, ⟨matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610⟩, finrank_eq_lem_10⟩ := l.gen
  choose x x1 core_arithmetic_le_lem_5742 using fun i => artin_galois_exists_lem_1020 R (l.matrix_linear_le_lem_2338.2.1 (matrix_linear_eq_lem_11610 i).1)
  choose y core_arithmetic_le_lem_1694 y2 using fun i => artin_galois_exists_lem_1020 R (l.matrix_linear_le_lem_2338.2.1 (matrix_linear_eq_lem_11610 i).2)
  have t : CoreArithmeticNs1322 D.L E A x y c := ⟨fun i => (artin_galois_eq_lem_4184 i).1, fun i z => (artin_galois_eq_lem_4184 i).2.1 (by rw [← core_arithmetic_le_lem_5742, z, map_zero]),
    fun i => matrix_exists_lem_120 R a2 (x1 i) (by rw [core_arithmetic_le_lem_5742]; exact (artin_galois_eq_lem_4184 i).2.2.1), fun i => matrix_exists_lem_120 R a2 (core_arithmetic_le_lem_1694 i) (by rw [y2]; exact fun p q => (artin_galois_eq_lem_4184 i).2.2.1 q p),
    fun i => artin_galois_mem_lem_124 R (artin_galois_mem_lem_512 artin_galois_eq_lem_6412 (x1 i)) (Submodule.smul_mem _ _ (core_arithmetic_le_lem_1694 i)) (artin_galois_eq_lem_2186 R (by
      rw [map_smul, core_arithmetic_le_lem_5742, y2, mul_smul_comm]; exact (artin_galois_eq_lem_4184 i).2.2.2.1)),
    fun i j => artin_galois_mem_lem_124 R (artin_galois_exists_lem_616 R _ (x1 i)) (Submodule.smul_mem _ _ (x1 i)) (by
      rw [artin_galois_eq_lem_9612 R, artin_galois_eq_lem_9612 R, map_smul, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5742, y2, Int.cast_smul_eq_zsmul]; exact ((artin_galois_eq_lem_4184 i).2.2.2.2.2 j).2),
    fun i j d => artin_galois_mem_lem_124 R (artin_galois_exists_lem_616 R _ (core_arithmetic_le_lem_1694 j)) (zero_mem _) (by rw [artin_galois_eq_lem_9612 R, core_arithmetic_le_lem_5742, y2, (((artin_galois_eq_lem_4184 i).2.2.2.2.2 j).1 d).2, sub_self, map_zero])⟩
  have F : ∀ σ, ¬ CoreArithmeticNs226 E σ (.refl ℂ) → ∀ u ∈ SchemesCurvesNs922 E ρ, ∀ v ∈ SchemesCurvesNs922 E ρ, B D.L (S σ u) v = 0 := fun σ p u a v b =>
    artin_galois_mem_lem_124 R (artin_galois_exists_lem_616 R _ b) (zero_mem _) (by rw [artin_galois_eq_lem_9612 R, (submodule_iff_lem_56.1 a σ).resolve_left p]; simp)
  have artin_galois_le_lem_2234 : Lie.Sub D.L (h_submodule_hyp_14.comap ρ) := fun u a v b => Submodule.mem_comap.2 (by rw [matrix_linear_le_of_matrix_lem_2, R.lie]; exact matrix_linear_eq_lem_266 _ a _ b)
  have abelianHeightsDef_260 : CoreArithmeticNs2152 D.L x y ≤ SchemesCurvesNs922 E ρ := core_arithmetic_prop_lem_1694 (fun u _ v b => artin_galois_exists_lem_616 R u b) fun i => ⟨x1 i, core_arithmetic_le_lem_1694 i⟩
  have complexAnalyticDef_38 : CoreArithmeticNs2152 D.L x y ≤ h_submodule_hyp_14.comap ρ := core_arithmetic_prop_lem_1694 artin_galois_le_lem_2234 fun i => ⟨Submodule.mem_comap.2 (by rw [core_arithmetic_le_lem_5742]; exact (matrix_linear_eq_lem_11610 i).1),
    Submodule.mem_comap.2 (by rw [y2]; exact (matrix_linear_eq_lem_11610 i).2)⟩
  have complexAnalyticDef_128 : ∀ u ∈ SchemesCurvesNs922 E ρ, ρ u ∈ h_submodule_hyp_14 → u ∈ CoreArithmeticNs2152 D.L x y := fun u a b => by
    obtain ⟨v, c, d⟩ := finrank_eq_lem_10 (a := (CoreArithmeticNs2152 D.L x y).map ρ) ⟨by
      rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, artin_galois_mem_lem_134 a b, artin_galois_eq_lem_9612 R u v⟩, fun i => ⟨⟨_, submodule_mem_lem_332 i, core_arithmetic_le_lem_5742 i⟩, _, submodule_le_lem_174 i, y2 i⟩⟩ b
    rwa [← artin_galois_mem_lem_124 R (abelianHeightsDef_260 c) a d]
  have mv : ∀ v, v ∈ ⨅ σ : LinearRecurrenceNs94, (h_submodule_hyp_14.comap ρ).comap (S σ) ↔ ∀ σ, ρ (S σ v) ∈ h_submodule_hyp_14 := fun v => by
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
  obtain ⟨V, hV⟩ := artin_galois_exists_lem_598 a2 fun τ v a => (mv _).2 fun σ => (mv v).1 a (τ.trans σ)
  rw [← hV] at mv
  have complexAnalyticDef_66 : ∀ u ∈ CoreArithmeticNs2152 D.L x y, u ∈ core_arithmetic_le_lem V := fun u a => (mv u).2 fun σ => (submodule_iff_lem_56.1 (abelianHeightsDef_260 a) σ).elim (fun p => complexAnalyticDef_38 (t.artin_galois_mem_lem_938 cm p a))
    fun z => by rw [z]; exact zero_mem _
  obtain ⟨P, p1, rfl⟩ := t.coeffZmodWittDef cm ⟨⟨t.two, fun i j d => (((artin_galois_eq_lem_4184 i).2.2.2.2.2 j).1 d).1, ⟨1, fun _ => one_pos, by
      rwa [show diagonal 1 = (1 : Matrix (Fin r) (Fin r) ℤ) from rfl, mul_one]⟩, artin_galois_eq_lem_10278⟩, by omega⟩
    (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ (x1 i) _ (x1 j), F σ p _ (x1 i) _ (core_arithmetic_le_lem_1694 j)⟩) (J := J) (μ := μ) (fun σ i => by
      rw [← artin_galois_eq_lem_2548 σ (mvpoly_poly_eq_lem_10 J), ← matrix_eq_lem_1498, artin_galois_mem_lem_124 R (artin_galois_exists_lem_616 R (S σ.symm (mvpoly_poly_eq_lem_10 J)) (x1 i)) (Submodule.smul_mem _ (σ.symm (I * μ σ i)) (x1 i)) ((R.matrix_linear_eq_lem_5466 σ _).trans (by
        rw [map_smul, core_arithmetic_le_lem_5742, (artin_galois_eq_lem_4184 i).2.2.2.2.1, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul])), artin_galois_eq_lem_8172, σ.apply_symm_apply])
    (U := V) (fun u a v b => (mv _).2 fun σ => artin_galois_mem_lem_276 artin_galois_le_lem_2234 σ u ((mv u).1 a σ) v ((mv v).1 b σ)) (fun σ i => submodule_matrix_mem_lem_18 σ _ (complexAnalyticDef_66 _ (submodule_mem_lem_332 i)))
    fun W a v b => by
      obtain ⟨T, hT⟩ := sum_mem_lem_302 R
      choose u u1 core_arithmetic_eq_lem_20322 using fun σ : LinearRecurrenceNs94 => artin_galois_exists_lem_1020 R (R.ran (S σ.symm v))
      rw [matrix_linear_eq_lem_10464 R (x := v) (y := ∑ σ ∈ T, S σ (u σ)) fun τ => ?_]
      · exact sum_mem fun σ _ => a σ _ (complexAnalyticDef_128 _ (u1 σ) (by rw [core_arithmetic_eq_lem_20322]; exact (mv v).1 b _))
      obtain ⟨σ, -, p, e⟩ := hT τ
      have := matrix_abs_eq_zero_lem R p (x := S σ.symm v - u σ) (by rw [map_sub, core_arithmetic_eq_lem_20322, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero, ← e u u1, ← artin_galois_eq_lem_6302 τ σ, artin_galois_eq_lem_2548] at this
  exact ⟨V, r, A, P, p1, g2, g1, artin_galois_eq_lem_1364, mv, fun u a b => complexAnalyticDef_66 u (complexAnalyticDef_128 u a b)⟩
omit a2 in
theorem abs_mem_lem_174 (a : MatrixLinearNs2008 ρ (absMeasurableDef U) t) (i : D.MatrixLinearNs62 D t) (j : coreArithmeticDef_224 t J = J) {V : MatrixLinearNs1520 D.n} (mv : ∀ v, v ∈ core_arithmetic_le_lem V ↔ ∀ σ, ρ (S σ v) ∈ h_submodule_hyp_14)
    (s : Lie.Sub D.L (core_arithmetic_le_lem V)) (IsAbsExistsPred342 : ∀ v ∈ core_arithmetic_le_lem V, B D.L (mvpoly_poly_eq_lem_10 J) v ∈ core_arithmetic_le_lem V) : {x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D.L J | x - J ∈ matrixLinearDef_666 V} = W.SchemesCurvesNs450 D (artin_galois_iff_lem_86 t) := by
  have matrix_eq_zero_lem_168 := matrix_linear_mem_lem_2604 R.mem.1
  have hb : MatrixLinearNs2814 D.L (artin_galois_iff_lem_86 t) := Top.U.MatrixLinearNs2806.matrix_det_eq_lem_2 ℝ i.2.2.1
  replace j : artin_galois_iff_lem_86 t *ᵥ J = J := j
  rw [W.SchemesCurvesNs450, ← matrix_linear_iff_lem_1008 R.mem.1]
  refine Set.ext fun x => and_congr_right fun b => ⟨fun c => ?_, fun c => ?_⟩
  · rw [← sub_left_inj (a := J)]
    refine ((congrArg _ j.symm).trans (mulVec_sub _ _ _).symm).trans (inj_ne_zero_lem_10 ((artin_galois_eq_lem_4794 t _).trans (matrix_linear_eq_lem_10464 R fun σ => ?_)))
    rw [matrix_eq_lem_752, ← mul_one (ρ _), ← l.convexMeasureDef_652.inv.1, ← mul_assoc, a, artin_galois_iff_lem_782.2 (l.matrix_linear_le_lem_2338.2.2 _ ((mv _).1 (artin_galois_iff_lem_40.2 c) σ)), mul_assoc, l.convexMeasureDef_652.inv.1,
      mul_one]
  obtain ⟨v, d, rfl⟩ := (closed_eq_lem_2 matrix_eq_zero_lem_168).1.le b
  have e : artin_galois_iff_lem_86 t *ᵥ v = v := (matrix_linear_iff_of_submodule_lem_54 matrix_eq_zero_lem_168 d (U := LinearMap.eqLocus (artin_galois_iff_lem_86 t).mulVecLin .id) (fun u (f : artin_galois_iff_lem_86 t *ᵥ u = u) w
    (g : artin_galois_iff_lem_86 t *ᵥ w = w) => (hb.matrix_linear_le_of_matrix_lem_2 u w).trans (by rw [f, g]; rfl)) fun w (g : artin_galois_iff_lem_86 t *ᵥ w = w) => (hb.matrix_linear_le_of_matrix_lem_2 J w).trans
    (by rw [j, g]; rfl)).1 (show artin_galois_iff_lem_86 t *ᵥ (absDef_232 D.L J v - J) = absDef_232 D.L J v - J by rw [mulVec_sub, c, j])
  refine (matrix_linear_iff_of_submodule_lem_54 matrix_eq_zero_lem_168 d (fun u f w g => artin_galois_iff_lem_40.1 (by rw [matrix_linear_le_of_matrix_lem_2, inj_eq_lem_266]; exact s _ (artin_galois_iff_lem_40.2 f) _ (artin_galois_iff_lem_40.2 g))) fun w g =>
    artin_galois_iff_lem_40.1 (by rw [inj_eq_lem_266]; exact IsAbsExistsPred342 _ (artin_galois_iff_lem_40.2 g))).2 (artin_galois_iff_lem_40.1 ((mv _).2 fun σ =>
      l.core_arithmetic_eq_of_matrix_lem_476 σ.symm _ (R.ran _) (submodule_exists_lem_62 R d.1 σ.symm) (artin_galois_iff_lem_782.1 ?_)))
  rw [← a, ← matrix_eq_lem_752, ← artin_galois_eq_lem_4794, show coreArithmeticDef_224 t v = v from e]
omit R l
theorem core_arithmetic_prop_lem_12 : IsMatrixLinearEqPred912 := fun D J E ι _ _ h ν 𝔪 ρ R h_submodule_hyp_14 U t l a i j abs_lt_lem_418 => by
  have matrix_eq_zero_lem_168 := matrix_linear_mem_lem_2604 R.mem.1
  obtain ⟨V, r, A, P, p1, p2, core_arithmetic_ne_zero_lem_70, ⟨σ₀, matrix_linear_le_lem_512⟩, mv, mvpoly_poly_le_of_submodule_lem⟩ := matrix_iff_lem_176 R a2 l
  obtain ⟨m, L', φ, J', h', ⟨-, z, -, im, ⟨q, q0, hq⟩, P', e1, e2⟩, inj, hm, hj, polynomial_rings_eq_lem_3886⟩ := matrix_inj_abs_iff_lem matrix_eq_zero_lem_168 P
  obtain ⟨α, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ : ∃ α : Matrix (Fin D.n) (Fin m) ℚ, coreArithmeticDef_2886 φ = polynomial_rings_eq_of_matrix_lem_166 α ∧ matrixMatrixDef_34 φ = submoduleMatrixMatrixDef_2 α := ⟨φ.map Int.cast,
    Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, Matrix.ext fun _ _ => (Rat.cast_intCast _).symm⟩
  rw [linear_recurrence_eq_lem_486] at inj hm hj polynomial_rings_eq_lem_3886
  rw [linear_recurrence_eq_lem_500] at z im hq
  have matrix_linear_mem_of_norm_lem_8 : J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L' J' := mem_connectedComponentIn h'
  have R' : ArtinGaloisNs912 ⟨m, L', J', h'⟩ J' E h ν h_submodule_hyp_14 (ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 α).mulVecLin) := ⟨⟨matrix_linear_mem_of_norm_lem_8, R.mem.2.1, l.matrix_linear_le_lem_2338.1, R.mem.2.2.2⟩,
    fun x y => (congrArg ρ (hm x y)).trans (artin_galois_eq_lem_9612 R _ _), fun k => artin_galois_mem_lem_544 R (x := polynomial_rings_eq_of_matrix_lem_166 α *ᵥ Pi.single k 1) (by
      rw [← matrix_mem_lem_142, ← artin_galois_eq_lem_5340]; exact artin_galois_eq_lem_6570 _), fun x => by have := artin_galois_eq_zero_lem_764 R (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ x); rwa [matrix_eq_lem_752] at this,
    fun x b => inj ((R.inj _ fun σ => (congrArg ρ (matrix_eq_lem_752 α σ x)).trans (b σ)).trans (mulVec_zero _).symm),
    fun x => (mv _).1 ((polynomial_rings_eq_lem_3886 _).2 ⟨x, rfl⟩) (.refl ℂ), fun X b => by
      obtain ⟨x, c, rfl⟩ := artin_galois_exists_lem_1020 R (l.matrix_linear_le_lem_2338.2.1 b)
      obtain ⟨x, rfl⟩ := (polynomial_rings_eq_lem_3886 x).1 (mvpoly_poly_le_of_submodule_lem x c b)
      exact ⟨x, rfl, fun σ => (submodule_iff_lem_56.1 c σ).imp_right (congrArg ρ (matrix_eq_lem_752 α σ x)).symm.trans⟩, fun σ x => by
      have := artin_galois_eq_lem_9528 R σ (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ S σ x)
      rwa [← hj, matrix_eq_lem_752, matrix_eq_lem_752, matrix_eq_lem_1498, artin_galois_eq_lem_2466] at this⟩
  have absDef_436 : ∀ (ω : CoreArithmeticNs1920 D.n ℚ) (ω' : CoreArithmeticNs1920 m ℚ) (f : ℂ), (∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ x) = f • ρ x) →
      (∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ polynomial_rings_eq_of_matrix_lem_166 ω' *ᵥ x) = f • ρ (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ x)) → ω * α = α * ω' := fun ω ω' f b c =>
    ext_iff_mulVec.2 fun v => convex_measure_eq_lem_6694 (matrix_linear_eq_lem_10464 R fun σ => by simp only [← mulVec_mulVec, artin_galois_eq_lem_5340, matrix_eq_lem_752, b, c])
  have qs : ∀ {k} (q : ℚ) (x : IsPolynomialRingsEqPred490 k ℂ), polynomial_rings_eq_of_matrix_lem_166 (q • 1 : CoreArithmeticNs1920 k ℚ) *ᵥ x = (q : ℂ) • x := fun q => artin_galois_eq_lem_3386 (f := mulVecLin _)
    (g := (q : ℂ) • .id) fun v => (artin_galois_eq_lem_5340 _ v).symm.trans (by rw [smul_mulVec, one_mulVec]; exact funext fun _ => Rat.cast_mul _ _)
  refine ⟨⟨m, L', J', h'⟩, α, J - coreArithmeticDef_224 α J', J', ⟨⟨⟨fun (b : J' = 0) => matrix_linear_le_lem_512 (funext fun k => ?_), (Top.U.matrix_linear_eq_lem_8692 P' h').2⟩,
    (LinearMap.finrank_range_of_inj (f := α.mulVecLin) fun x y e => convex_measure_eq_lem_6694 (inj ((artin_galois_eq_lem_5340 α x).symm.trans
      ((congrArg coeff_deg_sum_mem_lem e).trans (artin_galois_eq_lem_5340 α y))))).trans (Module.finrank_fin_fun ℚ), fun x => ⟨ext_iff_mulVec.2 fun y => convex_measure_eq_lem_6694 (by
        simp only [← mulVec_mulVec, matrix_eq_lem_2240, artin_galois_eq_lem_5340 α, hm]), by rw [← matrix_eq_lem_1592, mulVec_mulVec]; erw [z]; exact zero_mulVec _⟩⟩,
    (Set.image_congr fun y _ => ?_).trans (im.trans (abs_mem_lem_174 R l a i j mv P.gen.1.1 fun v b => ?_)), ⟨fun ω b => ?_, fun ω b => ?_⟩,
    q, q0, Matrix.ext fun u v => Rat.cast_injective (α := ℝ) ?_⟩, add_sub_cancel _ _, ?_,
    ⟨J', matrix_linear_mem_of_norm_lem_8, E, r, A, P', R.mem.2.1, e2 p1, p2, core_arithmetic_ne_zero_lem_70⟩, R'⟩
  · refine artin_galois_prop_lem_1150 (x := S σ₀ (P'.e k)) ?_ (artin_galois_exists_lem_728 ((det_eq_lem_342 P').e0 k))
    rw [← e1, ← matrix_linear_eq_lem_5466, show mvpoly_poly_eq_lem_10 J' = 0 from congrArg mvpoly_poly_eq_lem_10 b]; simp
  · rw [mulVec_sub, add_sub, add_sub, add_comm]; rfl
  · obtain ⟨x, rfl⟩ := (polynomial_rings_eq_lem_3886 v).1 b
    exact (polynomial_rings_eq_lem_3886 _).2 ⟨_, hj x⟩
  · obtain ⟨f, c, d, e⟩ := artin_galois_exists_lem_854 R b
    exact (artin_galois_le_lem_990 R' a2 c d).imp fun ω' g => ⟨g.1, absDef_436 ω ω' f e g.2⟩
  · obtain ⟨f, c, d, e⟩ := artin_galois_exists_lem_854 R' b
    exact (artin_galois_le_lem_990 R a2 c d).imp fun ω' g => ⟨g.1, absDef_436 ω' ω f g.2 e⟩
  · simpa [mul_apply, matrix_linear_mem_lem_2370, submoduleMatrixMatrixDef_2, Rat.smul_def] using congrFun (congrFun hq u) v
  · obtain ⟨ω, b, nb⟩ := abs_lt_lem_418
    obtain ⟨f, c, d, e⟩ := artin_galois_exists_lem_854 R b
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := artin_galois_exists_lem_342 R'
    refine (artin_galois_le_lem_990 R' a2 c d).imp fun ω' g => ⟨g.1, fun q u => nb q (ext_iff_mulVec.2 fun w => convex_measure_eq_lem_6694 (matrix_linear_eq_lem_10464 R fun σ => ?_))⟩
    have := g.2 (coeff_deg_sum_mem_lem v)
    rw [u, qs, map_smul] at this
    rw [artin_galois_eq_lem_5340, artin_galois_eq_lem_5340, matrix_eq_lem_752, matrix_eq_lem_752, e, qs, map_smul, smul_left_injective ℂ core_arithmetic_eq_lem_15176 this]

end PureShimura.LT.A
