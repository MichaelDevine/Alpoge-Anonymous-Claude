import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearIff
import Proofs.PolynomialRings.OptimalSubvarietiesMvpolyPolyExists
import Proofs.MatrixLinear.OptimalSubvarietiesLogCardSum
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem matrix_linear_eq_lem_2782 {g₁ r₁ : ℕ} {T : ArtinGaloisNs1088 (g₁ + g + (r₁ + r))} (h : T.IsSymm)
    (o : ∀ i j, T (convex_measure_eq_lem_4402 g₁ r₁ g r (.inl i)) (convex_measure_eq_lem_4402 g₁ r₁ g r (.inr j)) = 0) : T = zmodDef_96 (T.submatrix
      (convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inl) (convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inl)) (T.submatrix (convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inr) (convex_measure_eq_lem_4402 g₁ r₁ g r ∘ .inr)) := by
  have o' := fun i j => (h.apply _ _).trans (o i j)
  ext i j
  obtain ⟨i | i, rfl⟩ := (convex_measure_eq_lem_4402 g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (convex_measure_eq_lem_4402 g₁ r₁ g r).surjective j <;>
    simp [o, o', zmodDef_96]
theorem matrix_linear_eq_lem_12812 {g₁ r₁ : ℕ} {κ : Type} {d : ℂ → κ → ℂ} {U : ℂ → ArtinGaloisNs1088 (g + r)} {Δ : ArtinGaloisNs1088 (g + r)} (h : polynomialRingsDef_620 d U Δ)
    (s : ArtinGaloisNs1088 (g₁ + r₁)) : polynomialRingsDef_620 d (fun t => zmodDef_96 s (U t)) (zmodDef_96 0 Δ) := fun P hP => by
  choose q hq using fun x => show ∃ q : MvPolynomial (κ ⊕ EuclideanPlaneR2 (g + r)) ℂ, ∀ t T, eval (Sum.elim (d t) (matrix_linear_eq_lem_166 T)) q =
      Sum.elim (d t) (matrix_linear_eq_lem_166 (zmodDef_96 s T)) x by
    rcases x with x | ⟨i, j⟩
    · exact ⟨X (.inl x), fun _ _ => eval_X _⟩
    obtain ⟨i | i, rfl⟩ := (convex_measure_eq_lem_4402 g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (convex_measure_eq_lem_4402 g₁ r₁ g r).surjective j
    exacts [⟨.C (s i j), by simp [zmodDef_96, matrix_linear_eq_lem_166]⟩, ⟨0, by simp [zmodDef_96, matrix_linear_eq_lem_166]⟩, ⟨0, by simp [zmodDef_96, matrix_linear_eq_lem_166]⟩,
      ⟨X (.inr (i, j)), by simp [zmodDef_96, matrix_linear_eq_lem_166]⟩]
  simpa only [matrix_linear_eq_lem_13820, hq, abs_eq_lem_136] using h (bind₁ q P) fun t ht => by simpa only [matrix_linear_eq_lem_13820, hq] using hP t ht
theorem submodule_le_lem_62 {n : ℕ} (𝔥 : Lie n) (T : ArtinGaloisNs1088 n) :
    Submodule.span ℂ ((fun A : AbelianHeightsNs14 n ℂ => matrixDef_792 T * A * matrixDef_106 T) '' core_arithmetic_le_lem 𝔥) ≤ submodule_abs_mem_lem_20 𝔥 T := by
  refine Submodule.span_le.2 (Set.image_subset_iff.2 fun A hA => ?_)
  induction hA using Submodule.span_induction with
  | mem x hx => exact hx.elim fun A h => Submodule.subset_span ⟨A, h.1, h.2 ▸ rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa [Matrix.mul_add, Matrix.add_mul] using add_mem hx hy
  | smul t x _ hx => simpa using Submodule.smul_mem _ t hx
theorem matrix_linear_mem_lem_922 (b : IsFinrankExistsPred178) {M : ℕ} {c₀ : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hg : CoreArithmeticNs3170 g M c₀ 𝒯) {𝔲 : Sub r} {D : TensorLiouvilleNs16 g r M 𝔲}
    {V : Set (ArtinGaloisNs1088 (g + r))} (hV : F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 V) {Z : CoreArithmeticStepNs2 g r M 𝔲} {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r)
    (h : ∀ P k, P.IsHomogeneous k → (∀ T ∈ V ∩ Z.Z, eval (co M T) P = 0) → eval (co M T) P = 0) : T ∈ V ∩ Z.Z := by
  obtain ⟨𝓕, u1, core_arithmetic_eq_lem_20322⟩ := ((((b.val_fld_6416 g r M _ _ hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).1
  refine ⟨core_arithmetic_eq_lem_20322.ge ⟨hT, fun f hf => ?_⟩, hT, funext fun i => ?_⟩
  · obtain ⟨n, P, wittMvpolyPolyDef_84, -, rfl⟩ := u1 hf
    exact h P n wittMvpolyPolyDef_84 fun T hT => (core_arithmetic_eq_lem_20322.le hT.1).2 _ hf
  · have := h _ _ ((isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)) fun T hT => by
      rw [map_sub, ← mvpoly_poly_eq_lem_74, ← mvpoly_poly_eq_lem_74, hT.2.2, sub_self]
    rwa [map_sub, ← mvpoly_poly_eq_lem_74, ← mvpoly_poly_eq_lem_74, sub_eq_zero] at this

theorem matrix_linear_exists_lem_1288 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) {M : ℕ} (M0 : 0 < M) {c₀ : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
    (hg : CoreArithmeticNs3170 g M c₀ 𝒯) {𝔲 : Sub r} {D : TensorLiouvilleNs16 g r M 𝔲} (ha : D.WittSubspaceNs1056) {V : Set (ArtinGaloisNs1088 (g + r))}
    (hV : F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 V) (Z : CoreArithmeticStepNs2 g r M 𝔲) (g₁ r₁ : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (μ μ' : ℕ) :
    ∃ C : ℝ, ∀ s : ArtinGaloisNs1088 (g₁ + r₁), IsSubmoduleMatrixAbsLePred c s → ∀ (k N : ℕ) (S : Finset (ArtinGaloisNs1088 (g + r))), 1 ≤ N →
      (∀ p ∈ S, IsSubmoduleMatrixAbsLePred c p ∧ p ∈ V ∩ Z.Z ∧ D.matrixLinearDef_510 (D.coreArithmeticDef_62 p) = k ∧ ∃ 𝔥, ConvexMeasureNs1540 𝔥 (zmodDef_96 s p) ∧ MatrixLinearNs466 𝔥 N ∧ finrankSubmoduleDef_2 (core_arithmetic_le_lem 𝔥) (zmodDef_96 s p) = μ ∧
        finrankSubmoduleDef_8 (core_arithmetic_le_lem 𝔥) (zmodDef_96 s p) = μ' ∧ ∀ T ∈ absDef_574 g r, ConvexMeasureNs1540 𝔥 (zmodDef_96 s T) → T ∈ D.coreArithmeticDef_62 p) → C * (N : ℝ) ^ ε < S.card →
      ∃ T : ℂ → ArtinGaloisNs1088 (g + r), T 0 ∈ S ∧ IsTensorLiouvilleMemPred8 T ∧ (∀ t ∈ ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧
        ∀ 𝔩, ArtinGaloisNs1668 𝔩 (T 0) → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ submoduleAbsDef 𝔩 (T 0)) → IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (𝔩 ⊓ tensorLiouvilleDef_70 𝔲 (T 0)) (T 0)) (artinGaloisDef_934 T) := by
  classical
  obtain ⟨M', δ, β, _, m0, hf⟩ := mvpoly_poly_exists_lem_76 b M0 (b.val_fld_5832 g r M _ _ hg) (W := V ∩ Z.Z) (fun _ h => h.2.1) g₁ r₁
  obtain ⟨L, _, R, hR⟩ := matrixLinearDef_14 k (g₁ + g + (r₁ + r)) μ μ' (artinGaloisDef_1040 (g₁ + g + (r₁ + r)) × artinGaloisDef_1040 (g₁ + g + (r₁ + r)))
  obtain ⟨δ', hδ⟩ := Finite.exists_le fun i => (R i).totalDegree
  obtain ⟨e, ms⟩ := l.val_fld_3962 (g₁ + g) (r₁ + r) c hc
  obtain ⟨rk, C₁, norm_sum_eq_lem_28⟩ := (l.val_fld_678 (g₁ + g) (r₁ + r)).imp_right (· c hc)
  obtain ⟨C, matrix_linear_le_lem_368⟩ := b.val_fld_3188 (g₁ + g) (r₁ + r) M' (δ + δ' + 1) c (ε / (e + 1 : ℕ)) ((artinGaloisDef_1040 (g₁ + g + (r₁ + r)) ×
    artinGaloisDef_1040 (g₁ + g + (r₁ + r))) × artinGaloisDef_1040 (g₁ + g + (r₁ + r)) × artinGaloisDef_1040 (g₁ + g + (r₁ + r))) (L ⊕ Fin (g₁ + r₁) × Fin (g + r))
    ((artinGaloisDef_1040 (g₁ + g + (r₁ + r)) × artinGaloisDef_1040 (g₁ + g + (r₁ + r))) ⊕ Fin (g₁ + r₁) × Fin (g + r)) β m0 hc (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (g₁ + g + (r₁ + r) : ℕ) + (g₁ + g + (r₁ + r) : ℕ) := ⟨_, rfl⟩
  refine ⟨C * ((B * B * |C₁| + 1) * 3 ^ (e + 1)) ^ (ε / (e + 1 : ℕ)), fun s hs k N S WittSubspaceWeightNs10 hS hC => ?_⟩
  obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := hf s hs.1
  have red := fun p hp => ((l.val_fld_366 g₁ r₁ g r).1 s p).2.1 c hs (hS p hp).1
  choose! 𝔥 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 using fun p hp => (hS p hp).2.2.2
  choose! H Λ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using fun p hp => ms _ _ N (red p hp) (a1 p hp) (a2 p hp)
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ : ∃ Y : ℝ, 1 ≤ Y ∧ (∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ Y) ∧ Y = 3 ^ (e + 1) * N ^ (e + 1) := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 WittSubspaceWeightNs10
    rw [← mul_pow]
    exact ⟨_, one_le_pow₀ (by linarith), fun z h => le_trans (by exact_mod_cast h) ((pow_le_pow_left₀ (by positivity)
      (show (N : ℝ) + 2 ≤ 3 * N by linarith) e).trans (pow_le_pow_right₀ (by linarith) e.le_succ)), rfl⟩
  have IsWittSubspaceLtPred50 : Y ≤ (B * B * |C₁| + 1) * Y := le_mul_of_one_le_left (by linarith)
    (le_add_of_nonneg_left (mul_nonneg (mul_self_nonneg B) (abs_nonneg _)))
  let σ := convex_measure_eq_lem_4402 g₁ r₁ g r
  have pr : ∀ p, (zmodDef_96 s p).submatrix (σ ∘ .inr) (σ ∘ .inr) = p := fun p => by ext i j; simp [zmodDef_96, σ]
  have off : ∀ p i j, matrix_linear_eq_lem_166 (zmodDef_96 s p) (σ (.inl i), σ (.inr j)) = 0 := fun p i j => by simp [zmodDef_96, σ, matrix_linear_eq_lem_166]
  have dt : ∀ p ∈ S, matrix_linear_eq_lem_14106 (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) = core_arithmetic_le_lem (𝔥 p) := fun p hp => (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans (polynomial_rings_eq_lem_4406 p hp).symm
  have hR' := fun p hp T => dt p hp ▸ hR (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) T
  have ad : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, eval (Sum.elim (fun x => (H p' x.1 x.2.1 x.2.2 : ℂ)) (matrix_linear_eq_lem_166 (zmodDef_96 s p))) (R i) = 0) →
      ConvexMeasureNs1540 (𝔥 p') (zmodDef_96 s p) := fun p hp p' hp' h => ((rk _ _ (a1 p' hp')).1 _ (red p hp).1).2 (by
    rw [a3 p' hp', polynomial_rings_le_lem_1128 p' hp']; exact (hR' p' hp' _).1.1 h)
  obtain ⟨_, h1, _, h2, T, d, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, ⟨t₀, polynomial_rings_prop_lem_1164, matrix_linear_prop_lem_1382⟩, matrix_linear_prop_lem_1058⟩ := matrix_linear_le_lem_368 _ (S.image (zmodDef_96 s))
    (fun P x => H (P.submatrix (σ ∘ .inr) (σ ∘ .inr)) x.1 x.2.1 x.2.2) f
    (Sum.elim R fun x => X (.inr (σ (.inl x.1), σ (.inr x.2)))) (core_arithmetic_le_lem_1694.trans IsWittSubspaceLtPred50) (fun i => (f1 i).trans (by omega))
    (Sum.rec (fun i => (hδ i).trans (by omega)) fun _ => (totalDegree_X _).trans_le (by omega))
    (Finset.forall_mem_image.2 fun p hp => by
      simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, off, implies_true, and_true]
      exact ⟨red p hp, f2 p (hS p hp).2.1, (hR' p hp _).1.2 ⟨(a3 p hp).le, (polynomial_rings_le_lem_1128 p hp).le⟩,
        fun x => (y2 _ (mvpoly_poly_eq_lem_1986 p hp _ _ _).1).trans IsWittSubspaceLtPred50⟩)
    (Finset.forall_mem_image.2 fun p' hp' => ⟨Sum.elim (fun x j => Λ p' x (.inr j.2) (.inl j.1))
      fun x => Pi.single (σ (.inl x.1), σ (.inr x.2)) 1, by
        simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, matrix_linear_eq_of_sum_lem_66, Pi.single_apply, Int.cast_ite, Int.cast_one,
          Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, (hR' p' hp' _).1]
        refine ⟨⟨fun x j => (y2 _ (mvpoly_poly_eq_lem_1986 p' hp' _ _ _).2).trans IsWittSubspaceLtPred50, fun x j => by split_ifs <;> simp <;> linarith⟩,
          fun Δ T _ _ h h' => ⟨?_, fun x => (congrArg₂ (· + ·) (h'.2 x) (h.2 x)).trans (add_zero _)⟩,
          Finset.forall_mem_image.2 fun p hp h => ⟨fun x => ?_, fun x => by rw [off, norm_zero]; linarith⟩⟩
        · obtain ⟨a, b⟩ := (rk _ _ (a1 p' hp')).2.1 T Δ ((polynomial_rings_eq_lem_3516 p' hp' _).2 h.1)
          rw [a, b]
          exact h'.1
        obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := norm_sum_eq_lem_28 _ _ (red p hp) (ad p hp p' hp' ((hR' p' hp' _).1.2 h.1))
        have := artin_galois_le_lem_1308 (Y := fromBlocks 0 (zmodDef_96 s p) 0 0 - W) (fun i j => y2 _ (mvpoly_poly_eq_lem_1986 p' hp' x i j).2)
          fun i j => (complexAnalyticDef_38 i j).trans (le_abs_self _)
        rw [Matrix.mul_sub, trace_sub, (polynomial_rings_eq_lem_3516 p' hp' W).1 abelianHeightsDef_260 x, sub_zero, ← hB] at this
        linarith⟩) (by
      rw [Finset.card_image_of_injective (f := zmodDef_96 s) _ fun p q e => by rw [← pr p, e, pr], h_val_hyp_172, ← mul_assoc _ _ (_ ^ _),
        Real.mul_rpow (mul_nonneg (add_nonneg (mul_nonneg (mul_self_nonneg B) (abs_nonneg _)) zero_le_one) (by positivity))
          (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg, mul_div_cancel₀ _ (by positivity),
        ← mul_assoc]
      exact hC)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 h1) (Finset.mem_image.1 h2)
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  clear matrix_linear_le_lem_368 ms norm_sum_eq_lem_28 hC f1 f2 hf hδ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516 y2 IsWittSubspaceLtPred50 h1 h2
  simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, Prod.forall] at combinatoricsGraphDef_634 matrix_linear_prop_lem_1058
  obtain ⟨U', U, h_step_hyp_37878, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198, rfl, d1⟩ : ∃ U' U, ComplexAnalyticNs154 (artinGaloisDef_934 U') ∧ ComplexAnalyticNs154 (artinGaloisDef_934 U) ∧ U' 0 = s ∧ U 0 = p ∧
      ∀ t ∈ ball (0 : ℂ) 1, T t = zmodDef_96 (U' t) (U t) :=
    ⟨fun t => (T t).submatrix (σ ∘ .inl) (σ ∘ .inl), fun t => (T t).submatrix (σ ∘ .inr) (σ ∘ .inr), fun x => c1.1 (_, _),
      fun x => c1.1 (_, _), by ext i j; simp [matrix_linear_eq_lem_12938, zmodDef_96, σ], by ext i j; simp [matrix_linear_eq_lem_12938, zmodDef_96, σ],
      fun t ht => matrix_linear_eq_lem_2782 (c1.2 t ht).1 (matrix_linear_prop_lem_1058 t ht).2.2⟩
  have d2 := fun t ht => ((l.val_fld_366 g₁ r₁ g r).1 (U' t) (U t)).1.1 (by rw [← d1 t ht]; exact c1.2 t ht)
  have d3 := fun t ht => linear_recurrence_eq_lem_228 _ (d2 t ht).1 _ (d2 t ht).2 (by rw [← d1 t ht]; exact (matrix_linear_prop_lem_1058 t ht).1)
  replace d1 : ∀ t ∈ ball (0 : ℂ) 1, T t = zmodDef_96 s (U t) := fun t ht => by
    rw [d1 t ht, matrix_linear_mem_lem_2138 h_step_hyp_37878 (fun t ht => (d3 t ht).1) t ht, matrix_eq_zero_lem_198]
  refine ⟨U, hp, ⟨combinatorics_graph_eq_lem_3330, fun t ht => (d2 t ht).2⟩, fun t ht => matrix_linear_mem_lem_922 b hg hV (d2 t ht).2 (d3 t ht).2,
    ⟨t₀, polynomial_rings_prop_lem_1164, fun h => matrix_linear_prop_lem_1382 (by rw [d1 t₀ polynomial_rings_prop_lem_1164, h])⟩, fun 𝔩 e1 e2 => finrank_prop_of_submodule_lem_4 G c2 combinatorics_graph_eq_lem_3330 combinatoricsGraphDef_290 (U := submodule_abs_mem_lem_20 (𝔩 ⊓ tensorLiouvilleDef_70 𝔲 (U 0)) (U 0))
      fun Δ h => ?_⟩
  have g1 := ad _ hp p' hp' fun i => by rw [← combinatoricsGraphDef_634, ← matrix_linear_eq_lem_12938]; exact (matrix_linear_prop_lem_1058 0 z0).2.1 i
  obtain ⟨𝔨, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := (l.val_fld_366 g₁ r₁ g r).2.2.1 _ _ _ g1
  have artin_galois_eq_lem_1364 := TensorLiouvilleNs16.finrank_eq_lem_24 l ha (hS _ hp).1.1
  have artin_galois_eq_lem_4184 := TensorLiouvilleNs16.finrank_eq_lem_24 l ha (hS _ hp').1.1
  rw [(hS _ hp).2.2.1] at artin_galois_eq_lem_1364
  rw [(hS _ hp').2.2.1] at artin_galois_eq_lem_4184
  rw [((l.val_fld_546 g r _ _ e1).2.2.2.1 _ ((((l.val_fld_3830 g r).2.2 _ e1.1).2.2.2.2.2 𝔲 D.symm).1.matrix_linear_prop_lem_2132 l)).2.2.1]
  refine ⟨artin_galois_mem_lem_614 l h e1 e2, matrix_linear_le_lem_1776 G l D g2 (hS _ hp').1.1 (fun T hT => polynomial_rings_le_lem_1056 p' hp' T hT.1 (coreArithmeticDef_2204.le hT)) (artin_galois_eq_lem_4184.symm.trans artin_galois_eq_lem_1364)
    ((artin_galois_eq_lem_10278 Δ).2 (submodule_le_lem_62 _ _ ?_))⟩
  obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := rk _ _ g1
  have := (hR' p' hp' _).2 ((le_antisymm (((rk _ _ (a1 p' hp')).1 _ g1.1).1 g1).1
    ((linear_recurrence_eq_lem_486 _ (a1 p' hp').1).1 (a1 p' hp')).1).trans (a3 p' hp')) (zmodDef_96 0 Δ) (fun i => by
      rw [← combinatoricsGraphDef_634]
      exact matrix_linear_eq_lem_12812 h s (R i) fun t ht => by simpa only [← d1 t ht] using (matrix_linear_prop_lem_1058 t ht).2.1 i) _ g1.2.2 linear_recurrence_eq_lem_500
  rwa [linear_recurrence_eq_lem_320, Submodule.smul_mem_iff _ (by simp)] at this
end N
end OptimalSubvarieties
