import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.MatrixLinear.MatrixLinearNs1486MatrixDetEq
import Proofs.MatrixLinear.MatrixLinearNs2744ArtinGaloisEq

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.MatrixLinearNs2744
variable {s N n d a b : ℕ}

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {k : Type} [Field k] {f : CombinatoricsGraphNs8 N k} (p : f.IsHomogeneous 1) : ∃ c : Fin N → k, f = ∑ j, C (c j) * X j := by
  have p : f ∈ homogeneousSubmodule (Fin N) k 1 := p
  rw [homogeneousSubmodule_one_eq_span_X] at p
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 p
  exact ⟨c, by simp only [smul_eq_C_mul]⟩

theorem matrix_eq_lem_1402 (o : CoreArithmeticNs14) {k : Type} [Field k] [CharZero k] {F : PolynomialRingsNs1434 s N k} (polynomial_rings_eq_lem_2166 : ComplexAnalyticNs74 n d a b F) (Y : Matrix (Fin N) (Fin N) k)
    (h : ∀ f ∈ polyIdealPrimeDef d F, f.IsHomogeneous d → arithmeticAction Y f ∈ polyIdealPrimeDef d F) : ∃ μ : k, Y = μ • (1 : Matrix (Fin N) (Fin N) k) := by
  obtain ⟨G, IsArtinGaloisLtPred82, hG⟩ := o.val_fld_4590 s N n d a b k F polynomial_rings_eq_lem_2166
  have hh := fun j => (hG _).1 (Submodule.subset_span ⟨j, rfl⟩)
  have core_arithmetic_le_lem_5828 := (o.idealMatrixDetDef s N d k G fun j => (hh j).2).2.2.2.2.2.2.2.1 Y
  choose c hc using fun j => MatrixLinearNs1486.matrix_linear_eq_of_submodule_lem_124 G j (G j) (sub_mem ((hG _).2 ⟨h _ (hh j).1 (hh j).2, MatrixLinearNs1486.matrix_linear_eq_of_matrix_lem_206 Y (hh j).2 polynomial_rings_eq_lem_2166.pos⟩) (Submodule.subset_span ⟨j, rfl⟩))
  simp only [add_sub_cancel, Function.update_eq_self] at hc
  simp only [hc, ← IsArtinGaloisLtPred82] at core_arithmetic_le_lem_5828
  have z : derivSumMatrixDef (Y + (-((∑ j, (1 + c j)) / (((s + 1) * d : ℕ) : k))) • 1) F = 0 := by
    rw [MatrixLinearNs1486.matrix_eq_lem_1826, ((o.matrixSumMatrixDef_20 s N k F).2.2.2.1 d polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420).2.2.1, ← mul_assoc, ← map_mul, neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_pos s.succ_pos polynomial_rings_eq_lem_2166.pos).ne'), core_arithmetic_le_lem_5828,
      map_neg, neg_mul, map_sum, Finset.sum_mul, add_neg_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_one, add_mul, one_mul]
  generalize (∑ j, (1 + c j)) / (((s + 1) * d : ℕ) : k) = μ at z
  obtain ⟨I, hI⟩ := polynomial_rings_eq_lem_2166.trans
  have := Matrix.eq_zero_of_mulVec_eq_zero hI (v := fun r => (Y + (-μ) • (1 : Matrix (Fin N) (Fin N) k)) r.1 r.2) (funext fun q =>
    ((o.matrixSumMatrixDef_20 s N k F).2.2.2.2.2.2.1 _ I q).symm.trans (by rw [z]; rfl))
  refine ⟨μ, ?_⟩
  rw [← add_neg_eq_zero, ← neg_smul]
  exact Matrix.ext fun i j => congrFun this (i, j)

theorem prime_eventually_lem (o : CoreArithmeticNs14) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : PolynomialRingsNs1434 s N k} (polynomial_rings_eq_lem_2166 : ComplexAnalyticNs74 n d a b F) : (polyIdealPrimeDef d F).IsPrime := by
  obtain ⟨⟨hG, matrix_linear_le_lem_2338, -⟩, sp, ln, -⟩ := polynomial_rings_eq_lem_2166.nice
  have sc := matrix_eq_lem_1402 o polynomial_rings_eq_lem_2166
  have st := o.sat N k (gen (mvpoly_poly_log_height_le_lem_8 d F))
  have mvpolyPolySuppDef_90 := (o.gen N k _ (mvpoly_poly_log_height_le_lem_8 d F)).1 k (RingHom.id k)
  have matrix_linear_exists_lem_470 := fun f => o.radical N _ k _ (mvpoly_poly_log_height_le_lem_8 d F) matrix_linear_le_lem_2338 f k (RingHom.id k)
  have hI : ∀ f ∈ polyIdealPrimeDef d F, ∀ x, ArtinGaloisNs2186 (gen (mvpoly_poly_log_height_le_lem_8 d F)) (RingHom.id k) x → eval x f = 0 := fun f hf x hx => ((st.2.2.2.1 k _ x).1.2 hx).2 f hf
  obtain ⟨x₀, h₀⟩ : ∃ x, ArtinGaloisNs2186 (gen (mvpoly_poly_log_height_le_lem_8 d F)) (RingHom.id k) x := by
    by_contra hn
    obtain ⟨α, hα⟩ := support_nonempty.2 polynomial_rings_eq_lem_2166.ne
    have := (Finset.mem_filter.1 (polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420 hα)).2 0
    obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne polynomial_rings_eq_lem_2166.pos.ne')
    exact one_ne_zero (congrFun (sp k (RingHom.id k) (fun _ => 1) fun x hx => (hn ⟨x, hx⟩).elim) i)
  obtain ⟨P, e, u, polynomial_rings_eq_lem_3520, le, hu, u₀, hs⟩ := split {x | ArtinGaloisNs2186 (gen (mvpoly_poly_log_height_le_lem_8 d F)) (RingHom.id k) x} (polyIdealPrimeDef d F) hI (fun x x0 h => ⟨x0, fun f hf => h f (st.1 hf)⟩)
    (fun x hx c c0 => (mvpolyPolySuppDef_90 _).1.2 ⟨smul_ne_zero c0 hx.1, fun j => (artin_galois_eq_zero_of_mvpoly_poly_lem_26 (hG j) c x).trans (mul_eq_zero_of_left (((mvpolyPolySuppDef_90 x).1.1 hx).2 j) _)⟩) (fun x hx => by
      obtain ⟨ι, κ, h, h1, h2⟩ := matrix_linear_le_lem_2338 k _ x hx
      have h3 : eval x h * eval x (mvpolyPolyMvpolyDef (mvpoly_poly_log_height_le_lem_8 d F) ι κ) ≠ 0 := (map_mul (eval x) _ _).symm.trans_ne h2
      obtain ⟨P, polynomial_rings_eq_lem_3520, hP⟩ := o.val_fld_4348 N _ k (mvpoly_poly_log_height_le_lem_8 d F ∘ ι) κ x (fun i => ((mvpolyPolySuppDef_90 x).1.1 hx).2 _) (right_ne_zero_of_mul h3)
      refine ⟨P, polynomial_rings_eq_lem_3520, fun f => (hP f).trans ⟨fun ⟨g, g1, g2⟩ => ⟨g, g1, st.1 (Ideal.span_mono (Set.range_comp_subset_range _ _) g2)⟩, fun ⟨g, g1, g2⟩ => ?_⟩⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
      obtain ⟨e, he⟩ := g2 l
      refine ⟨h * (X l ^ e * g), ?_, ?_⟩
      · rw [map_mul, map_mul, map_pow, eval_X]
        exact mul_ne_zero (left_ne_zero_of_mul h3) (mul_ne_zero (pow_ne_zero _ hl) g1)
      · rw [mul_assoc, mul_assoc]
        exact (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft _ h) (gen (mvpoly_poly_log_height_le_lem_8 d F ∘ ι)))).2 (Set.forall_mem_range.2 h1) he) h₀
  have : ∀ i, ∃ c : Fin N → k, ∀ x, ArtinGaloisNs2186 (gen (mvpoly_poly_log_height_le_lem_8 d F)) (RingHom.id k) x → ∀ l, eval x (u l) * x i = x l ^ e * ∑ j, c j * x j := fun i => by
    obtain ⟨f, p, q⟩ := ln e (fun l => u l * X i) (fun l => (hu l).mul (isHomogeneous_X _ _)) fun l l' => matrix_linear_exists_lem_470 _ fun x hx => by
      show eval x _ = 0
      rcases hs x hx with h | h
      · simp [h.2]
      · simp only [map_sub, map_mul, map_pow, eval_X, h]
        ring
    obtain ⟨c, rfl⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 p
    exact ⟨c, fun x hx l => by simpa [sub_eq_zero] using hI _ (q l) x hx⟩
  choose Y hY using this
  have sumDef_200 : ∀ x, ArtinGaloisNs2186 (gen (mvpoly_poly_log_height_le_lem_8 d F)) (RingHom.id k) x → (∀ l, eval x (u l) = 0) → ∀ i, ∑ j, Y i j * x j = 0 := fun x hx h i => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    exact (mul_eq_zero.1 ((hY i x hx l).symm.trans (by rw [h, zero_mul]))).resolve_left (pow_ne_zero _ hl)
  have core_arithmetic_le_lem_1694 : ∀ x, ArtinGaloisNs2186 (gen (mvpoly_poly_log_height_le_lem_8 d F)) (RingHom.id k) x → (∀ l, eval x (u l) = x l ^ e) → ∀ i, ∑ j, Y i j * x j = x i := fun x hx h i => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    exact mul_left_cancel₀ (pow_ne_zero e hl) ((hY i x hx l).symm.trans (by rw [h]))
  obtain ⟨μ, hμ⟩ := sc (.of Y) fun f hf hd => matrix_linear_exists_lem_470 _ fun x hx => by
    have ev : eval x (arithmeticAction (.of Y) f) = ∑ i, (∑ j, Y i j * x j) * eval x (pderiv i f) := by
      simp only [arithmeticAction, map_sum, map_mul, eval_C, eval_X, Matrix.of_apply, Finset.sum_mul, mul_assoc]
    refine ev.trans ?_
    rcases hs x hx with h | h
    · simp [sumDef_200 x hx h.2]
    · have := congrArg (eval x) hd.sum_X_mul_pderiv
      simpa [core_arithmetic_le_lem_1694 x hx h, hI f hf x hx] using this
  have prodDef_40 : ∀ (x : Fin N → k) i, ∑ j, Y i j * x j = μ * x i := fun x i => by
    have : ∀ j, Y i j = (μ • (1 : Matrix (Fin N) (Fin N) k)) i j := fun j => congrFun (congrFun hμ i) j
    simp [this, Matrix.one_apply]
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀.1
  have m0 : μ = 0 := (mul_eq_zero.1 ((prodDef_40 x₀ l).symm.trans (sumDef_200 x₀ h₀ u₀ l))).resolve_right hl
  have : polyIdealPrimeDef d F = P := le_antisymm le fun p hp => matrix_linear_exists_lem_470 p fun x hx => (hs x hx).elim (fun h => h.1 p hp) fun h =>
    (hx.1 (funext fun i => (core_arithmetic_le_lem_1694 x hx h i).symm.trans ((prodDef_40 x i).trans (by rw [m0, zero_mul]; rfl)))).elim
  exact this ▸ polynomial_rings_eq_lem_3520

theorem up (o : CoreArithmeticNs14) {K L : Type} [Field K] [Field L] (ψ : K →+* L) (F : PolynomialRingsNs1434 s N K) : polyIdealPrimeDef d (map ψ F) = (polyIdealPrimeDef d F).map (map ψ) := by
  letI := ψ.toAlgebra
  obtain ⟨⟨ε, -, hε⟩, -⟩ := o.mvpoly_poly_log_height_le_lem_8 s N d
  have e : mvpoly_poly_log_height_le_lem_8 d (map ψ F) = complexAnalyticDef_134 ψ (mvpoly_poly_log_height_le_lem_8 d F) := funext fun β => MvPolynomial.ext _ _ fun α => by rw [hε, complexAnalyticDef_134, coeff_map, coeff_map, hε]
  rw [polyIdealPrimeDef, e, ((o.gen N K _ (mvpoly_poly_log_height_le_lem_8 d F)).2.2.2 L ψ).1]
  exact (o.field N K L _).2.1
end ProjectiveVarieties.MatrixLinearNs2744

namespace ProjectiveVarieties
open MatrixLinearNs2744
theorem matrix_linear_eq_lem_926 : CoreArithmeticNs14 → Irred := by
  intro o s N n d a b K _ _ F polynomial_rings_eq_lem_2166
  have st := o.sat N K (gen (mvpoly_poly_log_height_le_lem_8 d F))
  refine ⟨fun f => ⟨fun h => st.2.2.1 _ (Ideal.span_mono ?_) h, fun h => st.2.1.le ((o.sat N K _).2.2.1 _ (Ideal.span_le.2 fun g hg => hg.1) h)⟩, fun k _ φ => ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨st.1 (Ideal.subset_span ⟨j, rfl⟩), polynomial_rings_eq_lem_2166.nice.1.1 j⟩
  · haveI : CharZero k := charZero_of_injective_ringHom φ.injective
    have g1 := ((o.val_fld_1050 s N n d a b K F).2 k φ).2 polynomial_rings_eq_lem_2166
    have g2 := ((o.val_fld_1050 s N n d a b k _).2 _ (algebraMap k (AlgebraicClosure k))).2 g1
    have s1 := o.sat N k (gen (mvpoly_poly_log_height_le_lem_8 d (map φ F)))
    refine ⟨polyIdealPrimeDef d (map φ F), ?_, fun f => ?_, fun f hf p => ?_⟩
    · have := prime_eventually_lem o g2
      rw [up o] at this
      rw [← (o.field N k (AlgebraicClosure k) (polyIdealPrimeDef d (map φ F))).1]
      exact Ideal.comap_isPrime _ _
    · rw [← up o]
      exact ⟨fun h => s1.2.1.ge h, fun h => s1.2.1.le h⟩
    · obtain ⟨c, rfl⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 p
      have := g1.nice.2.1 _ (algebraMap k (AlgebraicClosure k)) (fun i => algebraMap k _ (c i)) fun x hx => by
        have := ((s1.2.2.2.1 _ _ x).1.2 hx).2 _ hf
        simpa [eval₂_sum] using this
      exact Finset.sum_eq_zero fun i _ => by rw [(map_eq_zero _).1 (congrFun this i), map_zero, zero_mul]
  · obtain ⟨e, γ, h⟩ := polynomial_rings_eq_lem_2166.nice.1.2.2
    exact ⟨e, γ, (st.2.2.2.2.2.1 n a b e γ).2 h⟩
theorem matrix_linear_eq_lem_13782 : CoreArithmeticNs14 → CoreArithmeticStruct16 → Irred := fun o _ => matrix_linear_eq_lem_926 o
end ProjectiveVarieties
