import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.MatrixLinear.MatrixLinearNs1292CoreArithmeticNs3620
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs1342MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1450PolynomialRings2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MatrixLinearNs1342
open Matrix Complex Finset Lie
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsPolynomialRingsNeZeroPred)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6 MatrixStruct80 ContainsSpecialLinear ArtinGaloisNs1596)
open LT.A (LinearRecurrenceNs94 polynomial_rings_eq_lem_2986 artin_galois_eq_lem_8808)
variable {Φ Ψ : ℕ → ℕ} {submoduleAbsDef_18 : ℕ}
theorem core_arithmetic_prop_lem_1306 (g : PureShimuraBounds.PolynomialRingsNs712 Φ) (R j k : ℕ) (h : j < k := by omega) : Φ (Φ^[j] R) ≤ Φ^[k] R :=
  (Function.iterate_succ_apply' Φ j R).ge.trans (PureShimuraBounds.MatrixLinearNs1292.up g R _ _ h)
theorem abs_ne_zero_lem_242 {x n : ℤ} {a b : ℕ} (v : |x| ≤ a) (w : a + 1 ≤ b) (h : x = n ∨ x = n + 1) : |n| ≤ b := by
  rw [abs_le] at v ⊢
  omega
theorem artin_galois_ne_zero_lem_398 {D : PolynomialRingsNs280} (a : IsPolynomialRingsNeZeroPred D) {J} (x : J ∈ D.X) : J ≠ 0 := fun z => a.1 (by
  obtain ⟨Y, -, -, e⟩ := (L.matrix_linear_eq_lem_10916 _ _ J (connectedComponentIn_subset _ _ x)).2.2.2.2.2.1 _
    ((connectedComponentIn_eq x).le (mem_connectedComponentIn D.mem))
  rw [e, z, mulVec_zero])
theorem core_arithmetic_prop_of_matrix_lem_52 (g : PureShimuraBounds.PolynomialRingsNs712 Φ) {ι : Type} [Fintype ι] [DecidableEq ι] {D : PolynomialRingsNs280} {E J m} {ρ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 ι} {K K' : CombinatoricsGraphNs978 ι}
    {β : Matrix ι (Fin m) ℂ} (h : PureShimuraBounds.MatrixLinearNs1292.PolynomialRingsNs1156 submoduleAbsDef_18 E D J ρ) (b : PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798 submoduleAbsDef_18 β) (k : PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798 submoduleAbsDef_18 K) (k' : PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798 submoduleAbsDef_18 K') (i) :
    PureShimuraBounds.MatrixLinearNs1292.PolynomialRingsNs1156 (Φ^[2] submoduleAbsDef_18) E D J (![ρ, val_lt_lem_128 ρ K K'] i) ∧ PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798 (Φ^[2] submoduleAbsDef_18) (![β, K' * β] i) := by
  have l := PureShimuraBounds.MatrixLinearNs1292.witt_subspace_le_of_fin_place_ideal_lem_2 g
  have u := h.mono (PureShimuraBounds.MatrixLinearNs1292.up g submoduleAbsDef_18 0 2)
  exact Fin.forall_fin_two (p := fun i => PureShimuraBounds.MatrixLinearNs1292.PolynomialRingsNs1156 (Φ^[2] submoduleAbsDef_18) E D J (![ρ, val_lt_lem_128 ρ K K'] i) ∧ PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798 (Φ^[2] submoduleAbsDef_18) (![β, K' * β] i)).2
    ⟨⟨u, b.mono (PureShimuraBounds.MatrixLinearNs1292.up g submoduleAbsDef_18 0 2)⟩, ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, fun x => PureShimuraBounds.MatrixLinearNs1292.coeff_exists_lem_14 g (PureShimuraBounds.MatrixLinearNs1292.abs_lt_lem_418 g h.1.1) (h.2.2.2.1.trans (l _)) (k'.mono (l _))
      (PureShimuraBounds.MatrixLinearNs1292.coeff_exists_lem_14 g h.1.1 h.2.2.2.1 (h.2.2.2.2 x) k)⟩, (PureShimuraBounds.MatrixLinearNs1292.coeff_exists_lem_14 g h.1.1 h.2.2.2.1 k' b).mono (l _)⟩ i
theorem core_arithmetic_prop_of_sum_lem_68 (g : PureShimuraBounds.PolynomialRingsNs712 Φ) {D : PolynomialRingsNs280} (a : IsPolynomialRingsNeZeroPred D) {J m} (x : J ∈ D.X) {ϱ : Fin D.n → CoreArithmeticNs1920 m ℚ} {q : ℚ} (s : PureShimuraBounds.ArtinGaloisNs818 D submoduleAbsDef_18) (j : PureShimuraBounds.MatrixLinearNs1292.LinearRecurrenceNs128 submoduleAbsDef_18 J)
    (l : m ≤ submoduleAbsDef_18) (r : ∀ k, PureShimuraBounds.MatrixLinearNs1734 submoduleAbsDef_18 (ϱ k)) (h : ((∑ k, J k • artin_galois_iff_lem_86 (ϱ k)) ^ 2).trace = q * (J ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ J)) {N N' : ℕ} (u : N ≤ submoduleAbsDef_18)
    (v : N' ≤ submoduleAbsDef_18) : PureShimuraBounds.PolynomialRingsNs410 (Φ^[8] submoduleAbsDef_18) (q * N / N') := by
  have b := PureShimuraBounds.MatrixLinearNs1292.artin_galois_le_lem_900 g s.1
  have w := fun j => PureShimuraBounds.MatrixLinearNs1292.up g submoduleAbsDef_18 0 j
  have n := fun j => (Fintype.card_fin _).trans_le (s.2.1.1.trans (w j))
  have c := fun j => (Fintype.card_fin _).trans_le (l.trans (w j))
  have z := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 x).dotProduct_mulVec_pos (artin_galois_ne_zero_lem_398 a x)
  rw [star_trivial, WittSubspaceNs26.matrix_linear_mem_lem_2632, L.matrix_eq_lem_2460, neg_pos] at z
  have X : PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798 (Φ submoduleAbsDef_18) (∑ k, J k • artin_galois_iff_lem_86 (ϱ k)) := fun p q => by
    rw [Matrix.sum_apply]; exact PureShimuraBounds.MatrixLinearNs1292.sum_mem_lem_512 g s.1 (n 0) j fun k => PureShimuraBounds.MatrixLinearNs1292.coeff_ne_zero_lem_18 (Rat.castHom ℝ) (r k p q)
  have t := PureShimuraBounds.MatrixLinearNs1292.artin_galois_eq_lem_796 g (b 5) (PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_1476 (PureShimuraBounds.MatrixLinearNs1292.sum_prod_le_lem_16 g (b 2) (s := univ) (c 2) fun p _ => PureShimuraBounds.MatrixLinearNs1292.coeff_exists_lem_14 g (b 1) (c 1) X X p p) (core_arithmetic_prop_lem_1306 g submoduleAbsDef_18 2 5))
    (PureShimuraBounds.PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem (PureShimuraBounds.MatrixLinearNs1292.sum_mem_lem_512 g (b 4) (s := univ) (n 4) (j.mono (w 4)) (PureShimuraBounds.MatrixLinearNs1292.matrix_card_le_lem_38 g (b 3) (n 3) (PureShimuraBounds.MatrixLinearNs1292.artin_galois_eq_lem_1396 g ⟨s.1, s.2.1⟩) (j.mono (w 3)))))
  have i : ∀ {N : ℕ} k, N ≤ submoduleAbsDef_18 → PureShimuraBounds.PolynomialRingsNs410 (Φ^[k] submoduleAbsDef_18) (N : ℚ) := fun k u => Int.cast_natCast (R := ℚ) _ ▸
    PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 (u.trans (w k)))) (PureShimuraBounds.MatrixLinearNs1292.polynomial_rings_eq_lem_4406 (b k))
  rw [div_eq_mul_inv]
  refine PureShimuraBounds.MatrixLinearNs1292.artin_galois_eq_lem_796 (F := Φ) g (b 7) (PureShimuraBounds.MatrixLinearNs1292.artin_galois_eq_lem_796 (F := Φ) g (b 6) (PureShimuraBounds.MatrixLinearNs1292.polynomial_rings_eq_of_coeff_lem_18 (Rat.castHom ℝ) Rat.cast_injective ?_) (i 6 u)) (PureShimuraBounds.PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem (i 7 v))
  rw [show Rat.castHom ℝ q = _ from (eq_mul_inv_iff_mul_eq₀ z.ne).2 h.symm, sq]
  exact t
theorem matrix_exists_lem_44 (g : PureShimuraBounds.PolynomialRingsNs712 Φ) (pj : PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs2522 Φ) (mv : PureShimuraBounds.MatrixLinearNs1292.PolynomialRingsStruct36 Φ) (tb : IsSubmoduleMatrixExistsPred) {D : PolynomialRingsNs280} (a : IsPolynomialRingsNeZeroPred D) (b : PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1596 submoduleAbsDef_18 D) : ∃ J ∈ D.X,
    ∃ (E : CoreArithmeticNs2402) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : MatrixLinearNs946 D.L J E A ⊤), CombinatoricsGraphNs366 E ∧ P.Full ∧ PureShimuraBounds.MatrixLinearNs1292.IsMultiplicativeSpectrumPoint (Φ^[2] submoduleAbsDef_18) P ∧ r ≤ submoduleAbsDef_18 ∧
      AbelianHeightsNs136 A (Set.range P.μ) := by
  classical
  obtain ⟨sd, J, x, E, r, A, P, cm, F, IsMatrixSumEqPred2, r2, sp⟩ := b
  obtain ⟨combinatoricsGraphDef_88, -, -, sj⟩ := pj D submoduleAbsDef_18 J E r A ⊤ P ⟨sd.1, sd.2.1⟩ x cm sp
  replace sp := sp.mono (PureShimuraBounds.MatrixLinearNs1292.witt_subspace_le_of_fin_place_ideal_lem_2 g submoduleAbsDef_18)
  have x' := connectedComponentIn_subset _ _ x
  have coreArithmeticDef_1180 : D.X = matrix_linear_prop_of_mvpoly_poly_lem_2 D.L J := connectedComponentIn_eq x
  obtain ⟨p, hp⟩ := det_eq_lem_278 cm
  have matrix_linear_eq_lem_8260 : ∀ σ, ¬ p σ → -P.μ σ ∈ P.μ '' {σ | p σ} := fun σ h =>
    ⟨σ.trans LT.A.val_lt_lem_128, ((hp σ _).2 fun _ _ => rfl).2 h, artin_galois_eq_lem_8808 P fun _ _ => rfl⟩
  obtain ⟨σ, z⟩ := Top.U.matrix_linear_exists_lem_1004 P x' fun z => a.1 (by
    obtain ⟨Y, -, -, e⟩ := (L.matrix_linear_eq_lem_10916 _ _ J x').2.2.2.2.2.1 _ (coreArithmeticDef_1180.le (mem_connectedComponentIn D.mem))
    rw [e, z, mulVec_zero])
  obtain ⟨e, f, h, t⟩ := tb r A (P.μ '' {σ | p σ}) P.matrix_linear_le_lem_378.1 IsMatrixSumEqPred2 r2 (Set.forall_mem_image.2 fun σ _ => matrix_linear_eq_lem_7858 P x' cm σ)
    ((em (p σ)).elim (fun k => ⟨_, ⟨σ, k, rfl⟩, z⟩) fun k => ⟨_, matrix_linear_eq_lem_8260 σ k, neg_ne_zero.2 z⟩)
  obtain ⟨J', y, P', F', m, h_exists_hyp_290, -⟩ := mv ⟨_, _, J, x'⟩ E r _ (convexMeasureDef_866 P e) (Φ submoduleAbsDef_18) (PureShimuraBounds.MatrixLinearNs1292.artin_galois_iff_lem_370.2 ⟨.mono (PureShimuraBounds.MatrixLinearNs1292.witt_subspace_le_of_fin_place_ideal_lem_2 g submoduleAbsDef_18) ⟨sd.1, sd.2.1⟩,
    sj L.matrix_linear_mem_lem_2534⟩) cm ⟨sp.1, fun i => sp.2 _⟩ (fun σ => (F σ).imp_right fun h i j => h _ _)
    (fun σ => if p σ then f (P.μ σ) else -f (-P.μ σ)) (fun σ => by
      split_ifs with k
      exacts [h _ ⟨σ, k, rfl⟩, (congrArg (IsMatrixLinearExistsPred280 _ · _) (neg_neg _)).mp (Top.U.core_arithmetic_eq_lem_12706 (h _ (matrix_linear_eq_lem_8260 σ k)))]) fun σ τ k => by
      by_cases q : p σ <;> simp [(hp σ τ).2 k, q, artin_galois_eq_lem_8808 P k]
  refine ⟨J', coreArithmeticDef_1180.ge y, E, r, _, P', cm, F', h_exists_hyp_290, combinatoricsGraphDef_88.trans sd.2.1.1, m ▸ t.pm ?_ (Set.forall_mem_range.2 fun σ => ?_)⟩
  · rintro _ ⟨_, ⟨σ, k, rfl⟩, rfl⟩
    exact ⟨σ, if_pos k⟩
  · split_ifs with k
    exacts [.inl ⟨_, ⟨σ, k, rfl⟩, rfl⟩, .inr ⟨_, matrix_linear_eq_lem_8260 σ k, (neg_neg _).symm⟩]
theorem core_arithmetic_prop_lem_2484 (ge : PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs3068 Φ Ψ) (tb : IsSubmoduleMatrixExistsPred) (lv : CanonicalHeights) (cut : PolynomialRingsNs1500) (matrix_linear_eq_lem_11710 : IsLinearRecurrenceMemPred6) (core_arithmetic_prop_lem_290 : IsSumIffPred16) (gen : PolynomialRingsNs1888) (h_step_hyp_13872 : PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs2522 Φ) (mv : PureShimuraBounds.MatrixLinearNs1292.PolynomialRingsStruct36 Φ)
    (matrix_linear_ne_zero_lem_198 : PureShimuraBounds.MatrixLinearNs1292.IsMvpolyPolyTotDegExistsPred44 Φ) (IsAbsExistsPred256 : PureShimuraBounds.MatrixLinearNs1292.IsMatrixLinearExistsPred360 Φ) (psi : PureShimuraBounds.MatrixLinearNs1292.IsSubmoduleAbsExistsPred60 Φ) (polynomial_rings_exists_lem_154 : PureShimuraBounds.MatrixLinearNs1292.IsMatrixLinearExistsPred108 Φ) (h_step_hyp_11078 : PureShimuraBounds.MatrixLinearNs1292.SubmoduleMatrixStruct Φ) (sub : PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs1958 Φ) (threeSiteGhzOrWittVar : PureShimuraBounds.MatrixLinearNs1292.MatrixStruct62 Φ) : PureShimuraBounds.MatrixLinearNs1292.IsMatrixLinearExistsPred224 Ψ := by
  intro D submoduleAbsDef_18 h_step_hyp_36044 derivDef_20 pS
  classical
  have matrixLinearDef_1292 := ge.1
  have coeffDef_22 := pS.core_arithmetic_eq_lem_15082
  have matrixLinearDef_962 := PureShimuraBounds.MatrixLinearNs1292.artin_galois_le_lem_900 matrixLinearDef_1292 pS.1.1
  have ex := fun j (l : j < 99) => (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 j 99 l).trans (ge.mvpoly_poly_tot_deg_ne_zero_lem submoduleAbsDef_18 99)
  obtain ⟨J, matrix_eq_zero_lem_168, E, r, A, P, cm, F, sp, rR, ϖ, s, col, I', β₀, π, t⟩ := matrix_exists_lem_44 matrixLinearDef_1292 h_step_hyp_13872 mv tb h_step_hyp_36044 pS
  replace rR := fun j => rR.trans (PureShimuraBounds.MatrixLinearNs1292.up matrixLinearDef_1292 submoduleAbsDef_18 0 j)
  obtain ⟨sc, matrix_linear_eq_lem_2540, -⟩ := matrix_linear_ne_zero_lem_198 r A ϖ s col E 1 0 t.ws (fun i => ⟨one_mem _, by simp⟩) (fun _ _ _ => by simp) _ (matrixLinearDef_962 2) (rR 2)
  replace sc := fun j (l : 2 < j) => sc.trans (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 2 j l)
  obtain ⟨o, N₀, MatrixLinearNs996, ho⟩ := t.pr
  obtain ⟨p, hp⟩ := det_eq_lem_278 cm
  choose! N hN using fun μ m => (t.mu μ m).2
  obtain ⟨n, n1, polynomial_rings_not_lem_24⟩ : ∃ n : LinearRecurrenceNs94 → ℤ, (∀ σ τ : LinearRecurrenceNs94, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) →
      n τ = -n σ - 1)) ∧ ∀ i σ, ∀ q ∈ CoreArithmeticNs3786 s (I' i) (π i), q.1 ⬝ᵥ P.μ σ = n σ ∨ q.1 ⬝ᵥ P.μ σ = n σ + 1 := by
    refine ⟨fun σ => if p σ then N (P.μ σ) else -N (-P.μ σ) - 1, fun σ τ => ⟨fun k => by simp only [(hp σ τ).1 k, polynomial_rings_eq_lem_2986 P k],
      fun k => by by_cases q : p σ <;> simp [(hp σ τ).2 k, q, artin_galois_eq_lem_8808 P k]⟩, fun i σ q m => ?_⟩
    have a := hN _ ⟨σ, rfl⟩ i q q.2 (mem_filter.1 m).2
    have b := hN _ ⟨σ.trans LT.A.val_lt_lem_128, artin_galois_eq_lem_8808 P (σ := σ) fun _ _ => rfl⟩ i q q.2 (mem_filter.1 m).2
    rw [dotProduct_neg] at b
    dsimp only
    omega
  have nb : ∀ σ, |n σ| ≤ (Φ^[4] submoduleAbsDef_18 : ℕ) := fun σ => by
    obtain ⟨q, u⟩ := card_pos.1 (MatrixLinearNs996.trans_eq (ho 0).2.symm)
    have := polynomial_rings_not_lem_24 0 σ ⟨q, (mem_filter.1 u).1⟩ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 u).2.1⟩)
    have k := Top.U.box P (connectedComponentIn_subset _ _ matrix_eq_zero_lem_168) σ
    have v : |q ⬝ᵥ P.μ σ| ≤ _ := MatrixLinearNs806.MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 (b := 1) (matrix_linear_eq_lem_2540 q (mem_filter.1 u).1) fun i => abs_le.2 ⟨k.1 i, k.2 i⟩
    have w := (PureShimuraBounds.ArtinGaloisNs2270.ad (matrixLinearDef_962 3) (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 (matrixLinearDef_962 3) (j := 0) (rR 3) ((mul_one _).trans_le (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 2 3))) (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 (matrixLinearDef_962 3) (a := 1) (by decide))).trans
      ((PureShimuraBounds.MatrixLinearNs1292.artin_galois_le_lem_1810 matrixLinearDef_1292 _).trans (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 3 4))
    exact abs_ne_zero_lem_242 v w this
  obtain ⟨η, hη, ρ, m, submodule_iff_lem_122, β, ϱ, ψ, a, z, M, matrixLinearDef_666, sh, sβ, h_step_hyp_9598, polynomialRingsDef_692, sz⟩ := polynomial_rings_exists_lem_154 D _ J E r A P ϖ s col n (PureShimuraBounds.MatrixLinearNs1292.artin_galois_eq_lem_10188 (PureShimuraBounds.MatrixLinearNs1292.up matrixLinearDef_1292 submoduleAbsDef_18 0 4) pS.1)
    (sp.mono (PureShimuraBounds.MatrixLinearNs1292.up matrixLinearDef_1292 submoduleAbsDef_18 2 4)) (sc 4 (by decide)) (fun p u i => (matrix_linear_eq_lem_2540 p u i).trans (Int.ofNat_le.2 (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 2 4))) nb matrix_eq_zero_lem_168 cm F t.ws n1
  replace submodule_iff_lem_122 := fun j (l : 4 < j) => submodule_iff_lem_122.trans (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 4 j l)
  have cs := fun j (l : 2 < j) => (Fintype.card_coe s).trans_le (sc j l)
  have IsMvpolyPolyCardExistsPred10 := fun σ => (t.mu _ ⟨σ, rfl⟩).1
  obtain ⟨-, -, l1, sqrtNormIntegralDef⟩ := lv r A ϖ s col E η P.μ t.ws hη IsMvpolyPolyCardExistsPred10
  have mvpolyPolySuppDef_90 := fun j => (matrix_linear_ne_zero_lem_198 r A ϖ s col E η P.μ t.ws hη IsMvpolyPolyCardExistsPred10 _ (matrixLinearDef_962 j) (rR j)).2.2
  replace IsAbsExistsPred256 := fun I I' β π => IsAbsExistsPred256 r A ϖ s col E η P.μ t.ws hη IsMvpolyPolyCardExistsPred10 _ I I' β π (matrixLinearDef_962 5) (rR 5) (sc 5 (by decide)) (sh.mono (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 4 5))
  replace psi := psi r A ϖ s col E η P.μ t.ws hη IsMvpolyPolyCardExistsPred10
  let h := fun p : s => ∏ i, (η i : ℂ) ^ p.1 i
  let ν := fun σ (p : s) => p.1 ⬝ᵥ P.μ σ
  have two : ∀ ρ (β : Matrix s (Fin m) ℂ) (K K' : CombinatoricsGraphNs978 s), MatrixLinearNs1644 J E h ν (complexAnalyticDef_6 A ϖ s col univ) ρ β ϱ ψ a z n →
      IsPolynomialRingsEqZeroPred E h ν (complexAnalyticDef_6 A ϖ s col univ) K K' → ∀ i, MatrixLinearNs1644 J E h ν (complexAnalyticDef_6 A ϖ s col univ) (![ρ, val_lt_lem_128 ρ K K'] i) (![β, K' * β] i) ϱ ψ a z n :=
    fun ρ β K K' M o => Fin.forall_fin_two.2 ⟨M, (matrix_linear_eq_lem_11710 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M).1 K K' o⟩
  obtain ⟨K, K', submoduleMatrixSubmoduleDef, h_step_hyp_42298, linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := IsAbsExistsPred256 univ I' β₀ π t.matrix_linear_le_lem_368
  obtain ⟨τ, c, a0, a1⟩ := (cut _ _ _ _ _ _ _ _ M.separable_eq_lem_16.1).2 _ _ K K' (fun i => (sqrtNormIntegralDef _ _ _ t.matrix_linear_le_lem_368 i (π i)).1) (linear_recurrence_eq_lem_486 _ subset_rfl) linear_recurrence_eq_lem_320 h_step_hyp_36044 derivDef_20 coeffDef_22
  have ArtinGaloisNs2070 := two ρ β K K' M (linear_recurrence_eq_lem_486 _ subset_rfl)
  have ad : ∀ i, MatrixLinearNs2008 (![ρ, val_lt_lem_128 ρ K K'] i) (absMeasurableDef (CoreArithmeticNs3786 s (I' i) (π i))) (τ i) := Fin.forall_fin_two.2 ⟨a0, a1⟩
  choose e he using fun i => (matrix_linear_eq_lem_11710 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ArtinGaloisNs2070 i)).2.1 (idealSumDef (CoreArithmeticNs3786 s (I' i) (π i))) fun p q => by
    rw [idealSumDef, diagonal_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  have s2 := fun i => (core_arithmetic_prop_of_matrix_lem_52 matrixLinearDef_1292 (matrixLinearDef_666.mono (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 4 6)) (sβ.mono (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 4 6)) (submoduleMatrixSubmoduleDef.mono (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 5 6)) (h_step_hyp_42298.mono (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 5 6)) i).imp
    (PureShimuraBounds.MatrixLinearNs1292.PolynomialRingsNs1156.mono (Function.iterate_add_apply Φ 2 6 submoduleAbsDef_18).ge) (PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798.mono (Function.iterate_add_apply Φ 2 6 submoduleAbsDef_18).ge)
  have h_eq_hyp_9792 := fun k => h_step_hyp_11078.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ _ (matrixLinearDef_962 5) (cs 5 (by decide)) (submodule_iff_lem_122 5 (by decide)) (sβ.mono (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 4 5))
    ((matrixLinearDef_666.2.2.2.2 k).mono (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 4 5)) (M.rho k)
  have p1 := fun i => core_arithmetic_prop_lem_290 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ArtinGaloisNs2070 i) _ _ _ _ N₀ _ (sqrtNormIntegralDef _ _ _ t.matrix_linear_le_lem_368 i (π i)).1 (ad i) (c.inv i).1
    (c.inv i).2.2.2 (he i) (l1 _) (polynomial_rings_not_lem_24 i) ((ho i).2 ▸ (sqrtNormIntegralDef _ _ _ t.matrix_linear_le_lem_368 i (π i)).2 o (ho i).1)
  obtain ⟨-, -, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := matrix_linear_eq_lem_11710 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M
  obtain ⟨g1, g2⟩ := gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ K K' τ e (linear_recurrence_eq_lem_486 _ subset_rfl) (linear_recurrence_eq_lem_844 col t) a0 a1 (he 0) (he 1)
  obtain ⟨q, q0, hq⟩ := M.matrix_linear_mem_lem_2370
  have WittSubspaceWeightNs10 : 0 < #{m ∈ s | wt A ϖ m o = 1} := card_pos.2 ((t.ws.tot_deg_le_lem_164 o).imp fun _ => mem_filter.2)
  have sq := core_arithmetic_prop_of_sum_lem_68 matrixLinearDef_1292 h_step_hyp_36044 matrix_eq_zero_lem_168 (PureShimuraBounds.MatrixLinearNs1292.artin_galois_eq_lem_10188 (PureShimuraBounds.MatrixLinearNs1292.up matrixLinearDef_1292 submoduleAbsDef_18 0 6) pS.1) (matrixLinearDef_666.2.1.mono (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 4 6)) (submodule_iff_lem_122 6 (by decide)) (fun k => PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798.mono (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 5 6) (h_eq_hyp_9792 k))
    (sum_eq_lem_1332 hq J) ((ho 0).2.ge.trans ((card_filter_le _ _).trans (sc 6 (by decide)))) ((card_filter_le s fun m => wt A ϖ m o = 1).trans (sc 6 (by decide)))
  generalize #{m ∈ s | wt A ϖ m o = 1} = N' at p1 WittSubspaceWeightNs10 sq
  have pr : 0 < q * N₀ / N' ∧ ∀ i, ∀ y ∈ D.X, coreArithmeticDef_224 (τ i) y = y → ∀ v ∈ D.pp y, coreArithmeticDef_224 (τ i) v = v →
      ((∑ k, v k • artin_galois_iff_lem_86 (ϱ k)) ^ 2 * artin_galois_iff_lem_86 (e i)).trace = (q * N₀ / N' : ℚ) * (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) := ⟨by positivity, fun i y u1 core_arithmetic_eq_lem_20322 v wittMvpolyPolyDef_84 u4 => by
    rw [eq_div_of_mul_eq (by positivity) (((p1 i).2.2 y u1 core_arithmetic_eq_lem_20322).2 v wittMvpolyPolyDef_84 u4), sum_eq_lem_1332 hq]
    push_cast
    ring⟩
  suffices S : ∀ i, ∃ H φ c y' t', PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1778 (Ψ submoduleAbsDef_18) D (τ i) H φ c ∧ PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs3176 (Ψ submoduleAbsDef_18) H y' t' ∧ ∀ j, ∃ H' φ' c' e', PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1778 (Ψ submoduleAbsDef_18) H (t' j) H' φ' c' ∧
      e' * e i = e' ∧ (∀ b ∈ ConvexMeasureCellNs6 ϱ a φ, b * polynomial_rings_eq_of_matrix_lem_166 e' = polynomial_rings_eq_of_matrix_lem_166 e' * b) ∧ PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs2990 (Ψ submoduleAbsDef_18) ϱ ψ a (coreArithmeticDef_224 φ y' + c) (φ * φ') e' from
   ⟨J, τ, m, ϱ, ψ, a, z, e, ⟨⟨⟨c, ⟨⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, fun i => ⟨(c.inv i).1, (c.inv i).2.1, (c.inv i).2.2.1, (p1 i).1⟩, fun i y u v =>
    ((p1 i).2.2 y u v).1, ⟨_, Rat.cast_pos.2 pr.1, pr.2⟩, g1.1, g1.2, J, matrix_eq_zero_lem_168, fun i => (c.inv i).2.2.2, c.tr⟩, matrix_linear_ne_zero_lem_334⟩, core_arithmetic_exists_lem_1208,
    fun i => (p1 i).2.1, g2, fun i => let ⟨H, φ, c, y', t', a, b, d⟩ := S i
      ⟨H, φ, c, y', t', a.1, b.1, fun j => let ⟨H', φ', c', e', u, v, w, x⟩ := d j; ⟨H', φ', c', e', u.1, v, w, x.1⟩⟩⟩,
    c, pS.mono (ge.mvpoly_poly_tot_deg_ne_zero_lem submoduleAbsDef_18 0), matrixLinearDef_666.2.1.mono (ex 4 (by decide)), fun i => PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798.mono (ex 8 (by decide)) (h_step_hyp_11078.1 _ _ _ _ _ _ _ _ (ArtinGaloisNs2070 i).separable_eq_lem_16.1 _ _ _ (s2 i).1 (ad i))⟩,
    ⟨(submodule_iff_lem_122 5 (by decide)).trans (ge.mvpoly_poly_tot_deg_ne_zero_lem submoduleAbsDef_18 5), fun k => PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798.mono (ex 5 (by decide)) (h_eq_hyp_9792 k), PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798.mono (ex 4 (by decide)) h_step_hyp_9598, PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798.mono (ex 4 (by decide)) polynomialRingsDef_692, sz.mono (ex 4 (by decide)), fun i =>
      PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798.mono (ex 8 (by decide)) (h_step_hyp_11078.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ArtinGaloisNs2070 i) _ _ _ (matrixLinearDef_962 8) (cs 8 (by decide)) (submodule_iff_lem_122 8 (by decide)) (s2 i).2 (fun p q => by
        rw [idealSumDef, diagonal_apply]
        split_ifs
        exacts [PureShimuraBounds.MatrixLinearNs1292.mvpoly_poly_iff_lem_86 (matrixLinearDef_962 8), PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_102 (PureShimuraBounds.MatrixLinearNs1292.polynomial_rings_eq_lem_4406 (matrixLinearDef_962 8)), PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_102 (PureShimuraBounds.MatrixLinearNs1292.polynomial_rings_eq_lem_4406 (matrixLinearDef_962 8))]) (he i))⟩, S⟩, polynomial_rings_eq_lem_2634, _, pr.1,
    PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_1476 sq ((Function.iterate_add_apply Φ 8 6 submoduleAbsDef_18).ge.trans (ge.mvpoly_poly_tot_deg_ne_zero_lem submoduleAbsDef_18 14)), pr.2⟩
  intro i
  have lv := (sqrtNormIntegralDef _ _ _ t.matrix_linear_le_lem_368 i (π i)).1
  obtain ⟨H, φ, c₀, J', s1, s2', witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, R, polynomialRingsDef_772⟩ := sub _ _ _ _ _ _ _ _ (ArtinGaloisNs2070 i).separable_eq_lem_16.1 _ _ _ _ (s2 i).1 lv (mvpolyPolySuppDef_90 8 _ _ _ t.matrix_linear_le_lem_368 i) (ad i) (c.inv i).1 (c.inv i).2.2.2 derivDef_20
  obtain ⟨k, g, β', t1, t2⟩ := t.sum_eq_lem_2258 i
  obtain ⟨G, G', coreArithmeticDef_1832, h_step_hyp_5454, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -⟩ := IsAbsExistsPred256 _ _ β' 0 t1
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := cut _ _ _ _ _ _ _ _ R
  obtain ⟨τ', c', matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := core_arithmetic_eq_lem_20322 _ _ G G' (fun j => (sqrtNormIntegralDef _ _ _ t1 j 0).1) (linear_recurrence_eq_lem_486 _ subset_rfl) linear_recurrence_eq_lem_320 s1.1.hom.1 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180.core_arithmetic_eq_lem_15082
  obtain ⟨U', un⟩ := psi _ _ _ _ g (matrixLinearDef_962 11) (sc 11 (by decide)) (le_trans (by
    simpa using Fintype.card_le_of_injective g fun u v e => by_contra fun d => by
      have := congrFun (congrFun t2.matrix_linear_le_lem_378.1 u) v
      rw [submatrix_apply, e, t.ws.two, CartanMatrix.A, of_apply, if_neg d] at this
      split_ifs at this <;> omega) (rR 11)) t2 (t1.sub 0).2
  rw [← Function.iterate_succ_apply' Φ] at un
  have witt_subspace_le_lem_560 := fun j => (core_arithmetic_prop_of_matrix_lem_52 matrixLinearDef_1292 (polynomialRingsDef_772.mono (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 8 10)) ((s2 i).2.mono (PureShimuraBounds.MatrixLinearNs1292.up matrixLinearDef_1292 submoduleAbsDef_18 8 10)) (coreArithmeticDef_1832.mono (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 5 10))
    (h_step_hyp_5454.mono (core_arithmetic_prop_lem_1306 matrixLinearDef_1292 submoduleAbsDef_18 5 10)) j).imp (PureShimuraBounds.MatrixLinearNs1292.PolynomialRingsNs1156.mono (Function.iterate_add_apply Φ 2 10 submoduleAbsDef_18).ge) (PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798.mono (Function.iterate_add_apply Φ 2 10 submoduleAbsDef_18).ge)
  have M' := two _ _ G G' (ArtinGaloisNs2070 i) (linear_recurrence_eq_lem_486 _ (subset_univ _))
  have matrix_linear_eq_zero_lem_1192 := he i
  generalize ![ρ, val_lt_lem_128 ρ K K'] i = ρ at M' R u1 matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomialRingsDef_772 witt_subspace_le_lem_560
  generalize ![β, K' * β] i = β at M' matrix_linear_eq_zero_lem_1192 witt_subspace_le_lem_560
  have core_arithmetic_eq_lem_5898 : ∀ j, PureShimuraBounds.MatrixLinearNs1292.PolynomialRingsNs1156 (Φ^[12] submoduleAbsDef_18) E H J' (![ρ, val_lt_lem_128 ρ G G'] j ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 φ).mulVecLin) := Fin.forall_fin_two.2 ⟨(witt_subspace_le_lem_560 0).1, (witt_subspace_le_lem_560 1).1⟩
  have all : ∀ j, ArtinGaloisNs912 H J' E h ν (complexAnalyticDef_6 A ϖ s col (I' i)) (![ρ, val_lt_lem_128 ρ G G'] j ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 φ).mulVecLin) ∧ MatrixLinearNs2008 (![ρ, val_lt_lem_128 ρ G G'] j ∘ₗ
      (polynomial_rings_eq_of_matrix_lem_166 φ).mulVecLin) (absMeasurableDef (CoreArithmeticNs3786 s (univ.image g) 0)) (τ' j) ∧ ArtinGaloisNs3170 (![β, G' * β] j) (idealSumDef (CoreArithmeticNs3786 s (I' i) (π i))) (e i) := by
    refine Fin.forall_fin_two.2 ⟨⟨R, matrix_linear_eq_lem_4104, matrix_linear_eq_zero_lem_1192⟩, u1 G G' (linear_recurrence_eq_lem_486 _ subset_rfl), mvpoly_poly_eq_lem_1986, ?_⟩
    have core_arithmetic_le_lem_4728 := (linear_recurrence_eq_lem_486 _ subset_rfl).inv.1
    show G' * β * polynomial_rings_eq_of_matrix_lem_166 (e i) = idealSumDef (CoreArithmeticNs3786 s (I' i) (π i)) * (G' * β)
    rw [Matrix.mul_assoc, show β * polynomial_rings_eq_of_matrix_lem_166 (e i) = _ from matrix_linear_eq_zero_lem_1192, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_one (G' * _), ← core_arithmetic_le_lem_4728, ← mul_assoc, mul_assoc G', linear_recurrence_eq_lem_500 _ lv.matrix_linear_le_lem_2338.2.2, ← mul_assoc,
      mul_eq_one_comm.1 core_arithmetic_le_lem_4728, one_mul]
  refine ⟨H, φ, c₀, J', τ', s1.mono (ex 8 (by decide)), ⟨c', witt_subspace_eq_lem_3180.mono (ex 8 (by decide)), polynomialRingsDef_772.2.1.mono (ex 8 (by decide)), fun j => PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798.mono (ex 12 (by decide))
    (h_step_hyp_11078.1 _ _ _ _ _ _ _ _ (all j).1 _ _ _ (core_arithmetic_eq_lem_5898 j) (all j).2.1)⟩, fun j => ?_⟩
  obtain ⟨R', b, r'⟩ := all j
  obtain ⟨H', φ', c₁, val_fld_1388, v1, -, -, -, R'', -⟩ := sub _ _ _ _ _ _ _ _ R' _ _ _ _ (core_arithmetic_eq_lem_5898 j) (sqrtNormIntegralDef _ _ _ t1 j 0).1 (mvpolyPolySuppDef_90 12 _ _ _ t1 j) b (c'.inv j).1 (c'.inv j).2.2.2 witt_subspace_eq_lem_2272
  obtain ⟨e', abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := threeSiteGhzOrWittVar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (M' j) _ H H' φ (φ * φ') J' val_fld_1388 _ _ _ U' (e i) (matrixLinearDef_962 12) (cs 12 (by decide)) (submodule_iff_lem_122 12 (by decide)) (witt_subspace_le_lem_560 j).2 R' (by
    rwa [show polynomial_rings_eq_of_matrix_lem_166 (φ * φ') = polynomial_rings_eq_of_matrix_lem_166 φ * polynomial_rings_eq_of_matrix_lem_166 φ' from Matrix.map_mul (f := Rat.castHom ℂ), mulVecLin_mul]) un r'
  exact ⟨H', φ', c₁, e', v1.mono (ex 12 (by decide)), abelianHeightsDef_260, complexAnalyticDef_38, s2'.symm ▸ complexAnalyticDef_128.mono (ex 12 (by decide))⟩
end PureShimura.MatrixLinearNs1342
