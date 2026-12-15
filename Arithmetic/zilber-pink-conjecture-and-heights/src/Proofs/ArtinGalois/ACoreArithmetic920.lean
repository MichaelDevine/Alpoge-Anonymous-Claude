import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.ArtinGalois.AArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
open PureShimura.MatrixLinearNs1342 (ArtinGaloisNs912 CombinatoricsGraphNs978 IsMatrixMemPred10 matrix_linear_le_lem_12 idealSumDef absMeasurableDef AbelianHeightsNs16 CoreArithmeticNs782 IsPolynomialRingsEqZeroPred ConvexMeasureSitesNs zmodDef_386 MatrixLinearNs2008)
open PureShimura.W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54)
open PureShimura.CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open PureShimuraBounds (ContainsSpecialLinear MatrixLinearNs1734 PolynomialRingsNs410)
open PureShimuraBounds.MatrixLinearNs1292 (LinearRecurrenceNs128 CoreArithmeticNs3620 SumStruct4 ArtinGaloisNs2522 IsMatrixExistsPred66 MatrixLinearNs1958 ArtinGaloisNs3068 coeff_ne_zero_lem_18 sum_mem_lem_512 artin_galois_eq_lem_6822 matrix_card_le_lem_38 polynomial_rings_eq_lem_4406 artin_galois_le_lem_900 up artin_galois_eq_lem_10188 artin_galois_iff_lem_370)

section
variable {n r : ℕ} {L : MatrixMatrixSumStruct n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}
theorem CoreArithmeticNs1322.coreArithmeticDef_920 {e f : Fin r → IsPolynomialRingsEqPred490 n ℂ} {c : Fin r → ℂ} (t : CoreArithmeticNs1322 L E A e f c) (cm : CombinatoricsGraphNs366 E) (matrix_linear_le_lem_378 : CombinatoricsGraphAlgNs A ∧ 0 < r) (F : SchemesCurvesStruct258 L E e f)
    {J : IsPolynomialRingsEqPred490 n ℝ} {μ : LinearRecurrenceNs94 → Fin r → ℤ} (h : ∀ σ i, B L (mvpoly_poly_eq_lem_10 J) (S σ (e i)) = (I * μ σ i) • S σ (e i)) {U : MatrixLinearNs1520 n}
    (s : Lie.Sub L (core_arithmetic_le_lem U)) (m : ∀ σ i, S σ (e i) ∈ core_arithmetic_le_lem U) (g : ∀ W, (∀ σ, ∀ x ∈ CoreArithmeticNs2152 L e f, S σ x ∈ W) → core_arithmetic_le_lem U ≤ W) :
    ∃ P : MatrixLinearNs946 L J E A U, P.Full ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  refine ⟨⟨e, f, c, μ, matrix_linear_le_lem_378, fun i => ⟨t.e0 i, fun k => ⟨t.polynomial_rings_mem_lem_312 i k, t.supp_coeff_eq_lem_2 i k⟩, t.polynomial_rings_eq_lem_2330 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.coreArithmeticDef_570 i j⟩, h, fun σ i j => ?_, ⟨⟨s, m⟩,
    fun W w => g W fun σ x a => submodule_mem_lem_256 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.PolynomialRingsNs90]; exact W.smul_mem _ (w.2 _ i)⟩) a⟩, fun W abelianHeightsDef_260 complexAnalyticDef_38 σ i j => (F σ).elim
    (fun p => core_arithmetic_prop_lem_1694 abelianHeightsDef_260 complexAnalyticDef_38 (artin_galois_mem_lem_134 (t.artin_galois_mem_lem_938 cm p (submodule_mem_lem_332 i)) (submodule_mem_lem_332 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : CoreArithmeticNs226 E σ (.refl ℂ)
  · rcases CoreArithmeticNs226.IsCoreArithmeticEqPred2 cm p.symm with k | k
    · rw [((t.polynomial_rings_mem_lem_312 i).matrix_linear_le_of_matrix_lem_2 (t.supp_coeff_eq_lem_2 i)).congr k]; exact t.complexAnalyticDef_2 i j
    · rw [((t.polynomial_rings_mem_lem_312 i).matrix_linear_le_of_matrix_lem_2 (t.supp_coeff_eq_lem_2 i)).conj k, show S val_lt_lem_128 (S (.refl ℂ) (B L (e i) (f i))) = _ from t.mvpolyPolyDef_12 i, map_neg, LinearMap.neg_apply,
        t.complexAnalyticDef_2, neg_zero]
  · exact t.polynomialRingsDef_124 F p (artin_galois_mem_lem_134 (submodule_mem_lem_332 i) (submodule_le_lem_174 i)) (artin_galois_mem_lem_134 (submodule_mem_lem_332 j) (submodule_le_lem_174 j))
end

variable {D : PolynomialRingsNs280} {J : IsPolynomialRingsEqPred490 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : LinearRecurrenceNs94 → ι → ℤ}
  {𝔪 h_submodule_hyp_14 : Submodule ℂ (CombinatoricsGraphNs978 ι)} {ρ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 ι} {Φ G : ℕ → ℕ} {N : ℕ}
section
variable (R : ArtinGaloisNs912 D J E h ν 𝔪 ρ) (ln : SumStruct4 Φ) (b₀ : ContainsSpecialLinear N) (c₀ : D.n ≤ N) (s₀ : ∀ k, PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798 N (ρ (Pi.single k 1)))
include R ln b₀ c₀ s₀
theorem matrix_eq_lem_1896 {x : IsPolynomialRingsEqPred490 D.n ℂ} (a : x ∈ SchemesCurvesNs922 E ρ) (v : PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798 N (ρ x)) : LinearRecurrenceNs128 (Φ N) x := by
  let M : Matrix ({σ : LinearRecurrenceNs94 // σ = .refl ℂ ∨ ¬ CoreArithmeticNs226 E σ (.refl ℂ)} × ι × ι) (Fin D.n) ℂ :=
    of fun l k => l.1.1.symm (ρ (Pi.single k 1) l.2.1 l.2.2)
  have e : ∀ y l, (M *ᵥ y) l = l.1.1.symm (ρ (S l.1.1 y) l.2.1 l.2.2) := fun y l => by
    rw [matrix_sum_eq_lem_198, map_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, mul_comm]
    exact congrArg (· * _) (l.1.1.symm_apply_apply _).symm
  have schemesCurvesDef_666 : LinearRecurrenceNs128 N (M *ᵥ x) := fun ⟨⟨σ, p⟩, i, j⟩ => by
    rw [e]
    show PolynomialRingsNs410 N (σ.symm (ρ (S σ x) i j))
    rcases p with rfl | p
    · exact v i j
    · rw [(submodule_iff_lem_56.1 a σ).resolve_left p, Matrix.zero_apply, map_zero]
      exact PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 b₀)
  obtain ⟨y, u, t, -⟩ := ((ln N _ _ M _ ⊤ b₀ ((Fintype.card_fin _).trans_le c₀) (fun l k => coeff_ne_zero_lem_18 l.1.1.symm.toRingHom (s₀ k _ _)) schemesCurvesDef_666).1
    fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x rfl
  have k : ∀ σ : LinearRecurrenceNs94, σ = .refl ℂ ∨ ¬ CoreArithmeticNs226 E σ (.refl ℂ) → ρ (S σ y) = ρ (S σ x) := fun σ p => Matrix.ext fun i j =>
    σ.symm.injective ((e y (⟨σ, p⟩, i, j)).symm.trans ((congrFun u _).trans (e x _)))
  exact artin_galois_mem_lem_124 R (submodule_iff_lem_56.2 fun σ => (em _).imp_right fun p => (k σ (.inr p)).trans ((submodule_iff_lem_56.1 a σ).resolve_left p)) a (k _ (.inl rfl)) ▸ t
theorem matrix_iff_lem_106 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (le : h_submodule_hyp_14 ≤ 𝔪) {N₀ : ℕ} (mvpolyPolySuppDef_90 : CoreArithmeticNs3620 N₀ E h ν h_submodule_hyp_14) (l : N₀ ≤ N) : ∃ (V : MatrixLinearNs1520 D.n) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : MatrixLinearNs946 D.L J E A V), P.Full ∧ Aᵀ = A ∧ 2 ≤ r ∧
    (∃ σ, P.μ σ ≠ 0) ∧ (∀ v, v ∈ core_arithmetic_le_lem V ↔ ∀ σ, ρ (S σ v) ∈ h_submodule_hyp_14) ∧ (∀ x ∈ SchemesCurvesNs922 E ρ, ρ x ∈ h_submodule_hyp_14 → x ∈ core_arithmetic_le_lem V) ∧
      ∀ i, LinearRecurrenceNs128 (Φ N) (P.e i) ∧ LinearRecurrenceNs128 (Φ N) (P.f i) := by
  have cm := R.mem.2.1
  obtain ⟨r, A, e, c, μ, matrixLinearDef_936, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, ⟨matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610⟩, finrank_eq_lem_10⟩ := mvpolyPolySuppDef_90
  choose x x1 core_arithmetic_le_lem_5742 using fun i => artin_galois_exists_lem_1020 R (le (matrix_linear_eq_lem_11610 i).1)
  choose y core_arithmetic_le_lem_1694 y2 using fun i => artin_galois_exists_lem_1020 R (le (matrix_linear_eq_lem_11610 i).2)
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
  obtain ⟨P, p1, rfl, rfl, rfl⟩ := t.coreArithmeticDef_920 cm ⟨⟨t.two, fun i j d => (((artin_galois_eq_lem_4184 i).2.2.2.2.2 j).1 d).1, ⟨1, fun _ => one_pos, by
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
  exact ⟨V, r, A, P, p1, g2, g1, artin_galois_eq_lem_1364, mv, fun u a b => complexAnalyticDef_66 u (complexAnalyticDef_128 u a b), fun i =>
    ⟨matrix_eq_lem_1896 R ln b₀ c₀ s₀ (x1 i) (core_arithmetic_le_lem_5742 i ▸ (matrixLinearDef_936 i).mono l), matrix_eq_lem_1896 R ln b₀ c₀ s₀ (core_arithmetic_le_lem_1694 i) (y2 i ▸ fun p q => (matrixLinearDef_936 i).mono l q p)⟩⟩
end

def MatrixLinearNs2500 (J : IsPolynomialRingsEqPred490 D.n ℝ) (V : MatrixLinearNs1520 D.n) (H : PolynomialRingsNs280) (α : Matrix (Fin D.n) (Fin H.n) ℚ) : Prop := ad D.L ℝ (J - submoduleMatrixMatrixDef_2 α *ᵥ H.y₀) * submoduleMatrixMatrixDef_2 α = 0 ∧
  Function.Injective (polynomial_rings_eq_of_matrix_lem_166 α).mulVec ∧ (∀ x y, polynomial_rings_eq_of_matrix_lem_166 α *ᵥ B H.L x y = B D.L (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ x) (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ y)) ∧
    (∀ y, polynomial_rings_eq_of_matrix_lem_166 α *ᵥ B H.L (mvpoly_poly_eq_lem_10 H.y₀) y = B D.L (mvpoly_poly_eq_lem_10 J) (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ y)) ∧ ∀ v, v ∈ core_arithmetic_le_lem V ↔ ∃ x, polynomial_rings_eq_of_matrix_lem_166 α *ᵥ x = v
section
variable {V : MatrixLinearNs1520 D.n} {H H' : PolynomialRingsNs280} {α : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem matrix_mem_lem_4 {n m : ℕ} (φ : Matrix (Fin n) (Fin m) ℤ) : coreArithmeticDef_2886 φ = polynomial_rings_eq_of_matrix_lem_166 (φ.map Int.cast) ∧ matrixMatrixDef_34 φ = submoduleMatrixMatrixDef_2 (φ.map Int.cast) :=
  ⟨Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, Matrix.ext fun _ _ => (Rat.cast_intCast _).symm⟩
theorem artin_galois_exists_lem_1028 {r A} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 D.L) (P : MatrixLinearNs946 D.L J E (r := r) A V) : ∃ H α, MatrixLinearNs2500 J V H α := by
  obtain ⟨m, L', φ, J', h', ⟨-, z, -⟩, k⟩ := matrix_inj_abs_iff_lem matrix_eq_zero_lem_168 P
  rw [(matrix_mem_lem_4 φ).1] at k
  rw [(matrix_mem_lem_4 φ).2] at z
  exact ⟨⟨m, L', J', h'⟩, _, z, k⟩
theorem artinGaloisDef_56 (inj : Function.Injective (polynomial_rings_eq_of_matrix_lem_166 α).mulVec) : α.rank = H.n :=
  (LinearMap.finrank_range_of_inj (f := α.mulVecLin) fun x y e => convex_measure_eq_lem_6694 (inj ((artin_galois_eq_lem_5340 α x).symm.trans
    ((congrArg coeff_deg_sum_mem_lem e).trans (artin_galois_eq_lem_5340 α y))))).trans (Module.finrank_fin_fun ℚ)
theorem logHeightFinrankDef_2 (hm : ∀ x y, polynomial_rings_eq_of_matrix_lem_166 α *ᵥ B H.L x y = B D.L (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ x) (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ y)) (x) : α * ad H.L ℚ x = ad D.L ℚ (α *ᵥ x) * α :=
  ext_iff_mulVec.2 fun y => convex_measure_eq_lem_6694 (by simp only [← mulVec_mulVec, matrix_eq_lem_2240, artin_galois_eq_lem_5340 α, hm])
theorem MatrixLinearNs2500.IsMatrixLinearLePred72 (e : MatrixLinearNs2500 J V H α) : LinearMap.range α.mulVecLin = V := by
  refine Submodule.ext fun x => ⟨fun ⟨y, a⟩ => matrix_linear_iff_lem_854.1 (artin_galois_iff_lem_40.1 ((e.2.2.2.2 _).2 ⟨coeff_deg_sum_mem_lem y, (artin_galois_eq_lem_5340 α y).symm.trans (congrArg coeff_deg_sum_mem_lem a)⟩)),
    fun a => matrix_linear_iff_lem_854.1 (artin_galois_iff_lem_40.1 ?_)⟩
  obtain ⟨w, b⟩ := (e.2.2.2.2 _).1 (artin_galois_iff_lem_40.2 (submodule_iff_lem_144 a))
  rw [← b]
  refine convex_measure_iff_lem_52.2 fun f => ⟨f ∘ w, funext fun i => ?_⟩
  show ∑ j, α i j * f (w j) = f (∑ j, (α i j : ℂ) * w j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => ((congrArg f (Rat.smul_def (α i j) (w j)).symm).trans (f.map_smul _ _)).symm
theorem MatrixLinearNs2500.polynomial_rings_eq_lem_5700 (e : MatrixLinearNs2500 J V H α) {β : Matrix (Fin H.n) (Fin H'.n) ℚ} {β' : Matrix (Fin H'.n) (Fin H.n) ℚ} (i : H'.MatrixLinearNs62 H β) (u : β * β' = 1)
    (v : β' * β = 1) (w : coreArithmeticDef_224 β H'.y₀ = H.y₀) : MatrixLinearNs2500 J V H' (α * β) := by
  obtain ⟨z, inj, hm, hj, polynomial_rings_eq_lem_3886⟩ := e
  have mm : ∀ {a b c} (s : Matrix (Fin a) (Fin b) ℚ) (t : Matrix (Fin b) (Fin c) ℚ) x, polynomial_rings_eq_of_matrix_lem_166 (s * t) *ᵥ x = polynomial_rings_eq_of_matrix_lem_166 s *ᵥ polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x := fun s t x =>
    (congrArg (· *ᵥ x) (Top.U.matrix_eq_lem_2100 (R := ℂ) s t)).trans (mulVec_mulVec _ _ _).symm
  have o : ∀ {a} x, polynomial_rings_eq_of_matrix_lem_166 (1 : CoreArithmeticNs1920 a ℚ) *ᵥ x = x := fun x => (congrArg (· *ᵥ x) (Top.U.matrix_eq_lem_1778 (R := ℂ))).trans (one_mulVec x)
  have hβ : ∀ x y, polynomial_rings_eq_of_matrix_lem_166 β *ᵥ B H'.L x y = B H.L (polynomial_rings_eq_of_matrix_lem_166 β *ᵥ x) (polynomial_rings_eq_of_matrix_lem_166 β *ᵥ y) := (Top.U.MatrixLinearNs2806.matrix_det_eq_lem_2 ℂ i.2.2.1).matrix_linear_le_of_matrix_lem_2
  refine ⟨?_, fun x y k => ?_, fun x y => by rw [mm, mm, mm, hβ, hm], fun y => by rw [mm, mm, hβ, ← artin_galois_eq_lem_4794, w, hj],
    fun x => (polynomial_rings_eq_lem_3886 x).trans ⟨fun ⟨y, k⟩ => ⟨polynomial_rings_eq_of_matrix_lem_166 β' *ᵥ y, by rw [← mm, Matrix.mul_assoc, u, Matrix.mul_one, k]⟩, fun ⟨y, k⟩ => ⟨_, (mm _ _ _).symm.trans k⟩⟩⟩
  · rw [matrix_eq_lem_2850, ← mulVec_mulVec, show submoduleMatrixMatrixDef_2 β *ᵥ H'.y₀ = H.y₀ from w, ← Matrix.mul_assoc, z, Matrix.zero_mul]
  · rw [← o x, ← o y, ← v, mm, mm, inj ((mm _ _ _).symm.trans (k.trans (mm _ _ _)))]
end

theorem artin_galois_le_lem_2234 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (hG : ArtinGaloisNs3068 Φ G) (ln : SumStruct4 Φ) (pj : ArtinGaloisNs2522 Φ) (mvpoly_poly_ideal_mem_lem_34 : IsMatrixExistsPred66 Φ) : MatrixLinearNs1958 G := by
  intro D J E ι _ _ h ν 𝔪 ρ R N h_submodule_hyp_14 U t ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560⟩ l mvpolyPolySuppDef_90 a i j abs_lt_lem_418
  have g := hG.1
  have b₀ := s1.1
  have matrix_eq_zero_lem_168 := matrix_linear_mem_lem_2604 R.mem.1
  obtain ⟨V, r₀, A₀, P, -, -, -, -, mv, mvpoly_poly_le_of_submodule_lem, sp⟩ := matrix_iff_lem_106 R ln b₀ s1.2.1.1 witt_subspace_le_lem_560 a2 l.matrix_linear_le_lem_2338.2.1 mvpolyPolySuppDef_90 le_rfl
  obtain ⟨H₀, α₀, e₀⟩ := artin_galois_exists_lem_1028 matrix_eq_zero_lem_168 P
  obtain ⟨H, β, β', φ, core_arithmetic_le_lem_4728, -, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312, t1, t2, linear_recurrence_eq_lem_476, -⟩ := mvpoly_poly_ideal_mem_lem_34 D H₀ (Φ^[2] N) α₀ J ((artin_galois_iff_lem_370.1 s1).1.mono (up g N 0 2)) (artinGaloisDef_56 e₀.2.1) (logHeightFinrankDef_2 e₀.2.2.1)
    (e₀.IsMatrixLinearLePred72 ▸ (pj D _ J E _ _ V P ((artin_galois_iff_lem_370.1 s1).1.mono (up g N 0 1)) R.mem.1 R.mem.2.1 ⟨witt_subspace_eq_lem_2272.mono (up g N 0 1), sp⟩).2.2.1)
    (s2.mono (up g N 0 2)) e₀.1
  obtain ⟨z, inj, hm, hj, polynomial_rings_eq_lem_3886⟩ := e₀.polynomial_rings_eq_lem_5700 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_mem_lem_4 φ
  rw [linear_recurrence_eq_lem_476] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  generalize α₀ * β = α at *
  have matrix_linear_mem_of_norm_lem_8 : H.y₀ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 H.L H.y₀ := mem_connectedComponentIn H.mem
  have R' : ArtinGaloisNs912 H H.y₀ E h ν h_submodule_hyp_14 (ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 α).mulVecLin) := ⟨⟨matrix_linear_mem_of_norm_lem_8, R.mem.2.1, l.matrix_linear_le_lem_2338.1, R.mem.2.2.2⟩,
    fun x y => (congrArg ρ (hm x y)).trans (artin_galois_eq_lem_9612 R _ _), fun k => artin_galois_mem_lem_544 R (x := polynomial_rings_eq_of_matrix_lem_166 α *ᵥ Pi.single k 1) (by
      rw [← matrix_mem_lem_142, ← artin_galois_eq_lem_5340]; exact artin_galois_eq_lem_6570 _), fun x => by have := artin_galois_eq_zero_lem_764 R (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ x); rwa [matrix_eq_lem_752] at this,
    fun x b => inj ((R.inj _ fun σ => (congrArg ρ (matrix_eq_lem_752 α σ x)).trans (b σ)).trans (mulVec_zero _).symm),
    fun x => (mv _).1 ((polynomial_rings_eq_lem_3886 _).2 ⟨x, rfl⟩) (.refl ℂ), fun X b => by
      obtain ⟨x, c, rfl⟩ := artin_galois_exists_lem_1020 R (l.matrix_linear_le_lem_2338.2.1 b)
      obtain ⟨x, rfl⟩ := (polynomial_rings_eq_lem_3886 x).1 (mvpoly_poly_le_of_submodule_lem x c b)
      exact ⟨x, rfl, fun σ => (submodule_iff_lem_56.1 c σ).imp_right (congrArg ρ (matrix_eq_lem_752 α σ x)).symm.trans⟩, fun σ x => by
      have := artin_galois_eq_lem_9528 R σ (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ S σ x)
      rwa [← hj, matrix_eq_lem_752, matrix_eq_lem_752, matrix_eq_lem_1498, artin_galois_eq_lem_2466] at this⟩
  have sα : MatrixLinearNs1734 (Φ^[3] N) α := linear_recurrence_eq_lem_476 ▸ t2.map (Int.castRingHom ℚ)
  have h_eq_hyp_4360 : ∀ k, PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798 (Φ^[4] N) ((ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 α).mulVecLin) (Pi.single k 1)) := fun k p q =>
    (matrix_sum_eq_lem_198 (ρ := ρ) (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ Pi.single k 1) p q).symm ▸ sum_mem_lem_512 g (artin_galois_le_lem_900 g b₀ 3) ((Finset.card_fin _).trans_le (s1.2.1.1.trans (up g N 0 3)))
      (fun u => mulVec_single_one (polynomial_rings_eq_of_matrix_lem_166 α) k ▸ coeff_ne_zero_lem_18 (Rat.castHom ℂ) (sα u k)) fun u => (witt_subspace_le_lem_560 u).mono (up g N 0 3) p q
  obtain ⟨V', r, A, P', p1, p2, core_arithmetic_ne_zero_lem_70, ⟨σ₀, matrix_linear_le_lem_512⟩, h_step_hyp_63414, -, h_exists_hyp_290⟩ :=
    matrix_iff_lem_106 R' ln (artin_galois_le_lem_900 g b₀ 4) (t1.2.1.1.trans (up g N 3 4)) h_eq_hyp_4360 a2 le_rfl mvpolyPolySuppDef_90 (up g N 0 4)
  obtain rfl : V' = ⊤ := eq_top_iff.2 fun x _ => matrix_linear_iff_lem_854.1 (artin_galois_iff_lem_40.1 ((h_step_hyp_63414 _).2 fun σ => R'.ran _))
  obtain ⟨q, q0, hq⟩ := artin_galois_eq_lem_56 P' (φ := φ) (linear_recurrence_eq_lem_486 ▸ inj) (linear_recurrence_eq_lem_486 ▸ hm)
  rw [linear_recurrence_eq_lem_500] at hq
  have im := abs_mem_of_submodule_matrix_lem_4 matrix_eq_zero_lem_168 H.mem (Φ := submoduleMatrixMatrixDef_2 α) (fun x y e => inj_ne_zero_lem_10 (inj ((artin_galois_eq_lem_4794 α x).symm.trans ((congrArg mvpoly_poly_eq_lem_10 e).trans (artin_galois_eq_lem_4794 α y)))))
    (Top.U.MatrixLinearNs2806.matrix_det_eq_lem_2 ℝ (logHeightFinrankDef_2 hm)) z (Rat.cast_pos.2 q0) (hq.trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm) (V := matrixLinearDef_666 V) fun x =>
    ⟨fun b => ((polynomial_rings_eq_lem_3886 _).1 (artin_galois_iff_lem_40.2 b)).elim fun w e => (log_le_lem (x := w) (inj (by rw [← matrix_eq_lem_752, e, artin_galois_eq_lem_4612]))).imp fun y f =>
      inj_ne_zero_lem_10 ((artin_galois_eq_lem_4794 α y).trans (by rw [f, e])), fun ⟨y, e⟩ => artin_galois_iff_lem_40.1 ((polynomial_rings_eq_lem_3886 _).2 ⟨mvpoly_poly_eq_lem_10 y, (artin_galois_eq_lem_4794 α y).symm.trans (congrArg mvpoly_poly_eq_lem_10 e)⟩)⟩
  have zmodZmodDef_122 := artin_galois_eq_lem_10188 (hG.mvpoly_poly_tot_deg_ne_zero_lem N 3) t1
  have artinGaloisDef_678 := witt_subspace_eq_lem_2272.mono (hG.mvpoly_poly_tot_deg_ne_zero_lem N 0)
  have absDef_436 : ∀ (ω : CoreArithmeticNs1920 D.n ℚ) (ω' : CoreArithmeticNs1920 H.n ℚ) (f : ℂ), (∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ x) = f • ρ x) →
      (∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ polynomial_rings_eq_of_matrix_lem_166 ω' *ᵥ x) = f • ρ (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ x)) → ω * α = α * ω' := fun ω ω' f b c =>
    ext_iff_mulVec.2 fun v => convex_measure_eq_lem_6694 (matrix_linear_eq_lem_10464 R fun σ => by simp only [← mulVec_mulVec, artin_galois_eq_lem_5340, matrix_eq_lem_752, b, c])
  have qs : ∀ {k} (q : ℚ) (x : IsPolynomialRingsEqPred490 k ℂ), polynomial_rings_eq_of_matrix_lem_166 (q • 1 : CoreArithmeticNs1920 k ℚ) *ᵥ x = (q : ℂ) • x := fun q => artin_galois_eq_lem_3386 (f := mulVecLin _)
    (g := (q : ℂ) • .id) fun v => (artin_galois_eq_lem_5340 _ v).symm.trans (by rw [smul_mulVec, one_mulVec]; exact funext fun _ => Rat.cast_mul _ _)
  refine ⟨H, α, J - coreArithmeticDef_224 α H.y₀, H.y₀, ⟨⟨⟨⟨fun (b : H.y₀ = 0) => matrix_linear_le_lem_512 (funext fun k => ?_), (Top.U.matrix_linear_eq_lem_8692 P' H.mem).2⟩,
    artinGaloisDef_56 inj, fun x => ⟨logHeightFinrankDef_2 hm x, by rw [← matrix_eq_lem_1592, mulVec_mulVec]; erw [z]; exact zero_mulVec _⟩⟩,
    (Set.image_congr fun y _ => ?_).trans (im.trans (abs_mem_lem_174 R l a i j mv P.gen.1.1 fun v b => ?_)), ⟨fun ω b => ?_, fun ω b => ?_⟩,
    q, q0, Matrix.ext fun u v => Rat.cast_injective (α := ℝ) ?_⟩, zmodZmodDef_122, PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798.mono (hG.mvpoly_poly_tot_deg_ne_zero_lem N 3) sα,
    LinearRecurrenceNs128.mono (R := Φ (Φ^[4] N)) (hG.mvpoly_poly_tot_deg_ne_zero_lem N 5) fun u => artin_galois_eq_lem_6822 g (artin_galois_le_lem_900 g b₀ 4) (s2.mono (up g N 0 4) u) (matrix_card_le_lem_38 g (artin_galois_le_lem_900 g b₀ 3) ((Fintype.card_fin _).trans_le t1.2.1.1)
      (PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798.map (Rat.castHom ℝ) sα) (artin_galois_iff_lem_370.1 t1).2 u)⟩, add_sub_cancel _ _, ?_,
    ⟨zmodZmodDef_122, H.y₀, matrix_linear_mem_of_norm_lem_8, E, r, A, P', R.mem.2.1, p1, p2, core_arithmetic_ne_zero_lem_70, artinGaloisDef_678, fun u => (h_exists_hyp_290 u).imp (.mono (hG.mvpoly_poly_tot_deg_ne_zero_lem N 5)) (.mono (hG.mvpoly_poly_tot_deg_ne_zero_lem N 5))⟩, R',
    zmodZmodDef_122, (artin_galois_iff_lem_370.1 zmodZmodDef_122).2, artinGaloisDef_678, witt_subspace_eq_lem_3180.trans (hG.mvpoly_poly_tot_deg_ne_zero_lem N 0), fun k => (h_eq_hyp_4360 k).mono (hG.mvpoly_poly_tot_deg_ne_zero_lem N 4)⟩
  · refine artin_galois_prop_lem_1150 (x := S σ₀ (P'.e k)) ?_ (artin_galois_exists_lem_728 ((det_eq_lem_342 P').e0 k))
    rw [← matrix_linear_eq_lem_5466, show mvpoly_poly_eq_lem_10 H.y₀ = 0 from congrArg mvpoly_poly_eq_lem_10 b]; simp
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
