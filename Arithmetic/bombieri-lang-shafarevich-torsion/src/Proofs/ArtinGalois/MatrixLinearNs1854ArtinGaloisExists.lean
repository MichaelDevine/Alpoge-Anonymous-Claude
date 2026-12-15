import Proofs.ArtinGalois.MatrixLinearNs1854ConvexMeasureEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs2160.MatrixLinearNs1854
open MvPolynomial IntermediateField Filter ArtinGaloisNs3042 PolynomialRingsNs ENNReal CoreArithmeticNs3364 Matrix
noncomputable section
variable {σ : CoreArithmeticNs3364} {Ω : Type} [Field Ω] [CharZero Ω] [Algebra Ω σ.Q]

theorem artin_galois_exists_lem_136 (Φ : ConvexMeasureNs1988 ℚ Ω) {a : Ω} (ha : ¬ IsAlgebraic ℚ a) {L ι : Type} [Field L] [CharZero L] [Algebra Ω L] [Finite ι]
    (z : ι → L) (alg : Algebra.IsAlgebraic (adjoin Ω (Set.range z)) L) :
    ∃ (n : ℕ) (D : Fin (n + 1) → Derivation ℚ L L) (y : Fin (n + 1) → L), SchemesCurvesNs954 ℚ D y ∧ ∀ i, y i ∈ adjoin Ω (Set.range z) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = Set.range (algebraMap Ω L ∘ Φ.b) ∪ Set.range z := ⟨_, rfl⟩
  have s1 : ∀ a ∈ S, a ∈ (adjoin ℚ S).toSubfield := fun a h => subset_adjoin ℚ S h
  have s2 : ∀ c, c ∈ (adjoin ℚ S).toSubfield.comap (algebraMap Ω L) := fun c => val_le_lem_234 (Ω := ℚ) (s := Set.range Φ.b) _
    (fun q => SubfieldClass.ratCast_mem _ q) (Set.forall_mem_range.2 fun i => s1 _ (hS.ge (Or.inl ⟨i, rfl⟩))) (Φ.top.ge mem_top)
  have le : (adjoin Ω (Set.range z)).toSubfield ≤ (adjoin ℚ S).toSubfield := fun c hc =>
    val_le_lem_234 (Ω := Ω) (s := Set.range z) (adjoin ℚ S).toSubfield s2 (fun c h => s1 _ (hS.ge (Or.inr h))) hc
  obtain ⟨n, y, tb, hy⟩ := polynomial_rings_exists_lem_486 (K := ℚ) (s := S) (((Set.finite_range _).union (Set.finite_range z)).subset hS.le)
    ⟨fun c => (alg.isAlgebraic c).ringHom_of_comp_eq (S := adjoin ℚ S)
      (Subfield.inclusion le) (RingHom.id L) (RingHom.injective _) rfl⟩
  cases n with
  | zero =>
    exact (ha ((isAlgebraic_algHom_iff (algebraMap Ω L).toRatAlgHom (algebraMap Ω L).injective).1
      ((tb.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic _))).elim
  | succ n =>
    choose D hD using fun a => polynomial_rings_eq_lem_6832 tb fun b => if a = b then 1 else 0
    refine ⟨n, D, y, ⟨tb, hD⟩, fun i => ?_⟩
    obtain ⟨j, h⟩ | h := hS.le (hy i)
    · rw [← h]; exact IntermediateField.algebraMap_mem _ (Φ.b j)
    · exact subset_adjoin _ _ h

abbrev wt (Φ : ConvexMeasureNs1988 ℚ Ω) {L : Type} [Field L] [Algebra Ω L] {l m : ℕ} (b : Fin l → Ω) (c w ν : ℕ) (z : Fin m → Fin (Φ.M + 1) → L)
    (O : ValuationSubring L) : O.ValueGroup :=
  max 1 (valDef_34 O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, valDef_34 O ((matrix_linear_exists_lem_20 Φ.F)^[ν] (z i)) ^ w
theorem artin_galois_prop_lem_848 (loc : IsCompactNormExistsPred) (Φ : ConvexMeasureNs1988 ℚ Ω) {L τ : Type} [Field L] [IsAlgClosed L] [CharZero L] [Algebra Ω L] [Fintype τ] {l m n : ℕ}
    (b : Fin l → Ω) (c w ν : ℕ) {z : Fin m → Fin (Φ.M + 1) → L} {D : Fin (n + 1) → Derivation ℚ L L} {y : Fin (n + 1) → L}
    (mvpolyPolySuppDef_10 : SchemesCurvesNs954 ℚ D y) (E : IntermediateField Ω L) (hy : ∀ i, y i ∈ E) (prop_fld_264 : ∀ i j, z i j ∈ E) (core_arithmetic_ne_lem_176 : ∀ i, Φ.I ≤ polyIdealPrimeDef Ω (z i))
    (z0 : ∀ i ν, (matrix_linear_exists_lem_20 Φ.F)^[ν] (z i) ≠ 0) (g : τ → L) (mvpolyPolyDef_420 : ∀ J, g J ∈ E) (hg : ∀ J, MatrixLinearNs2330 D (g J) (Φ.δ ^ ν) (wt Φ b c w ν z)) :
    ∃ U : Finset (Fin (n + 1) → L), (∀ u ∈ U, IsInfPlaceFinPlaceExistsPred4 D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) →
      ∃ u ∈ U, (∀ i, O.valuation (u i) = 1) ∧ valDef_34 O g ^ Φ.δ ^ ν ≤ O.valuation (IsInfPlaceFinPlaceExistsPred4 D u) ^ Φ.δ ^ ν *
        (wt Φ b c w ν z O * max 1 (valDef_34 O (algebraMap Ω L ∘ Fin.append Φ.b b)) ^ Φ.δ ^ ν) := by
  obtain ⟨l₁, s, s0, artinGaloisDef_678, hs⟩ : ArtinGaloisNs1886 E (wt Φ b c w ν z) :=
    ((ArtinGaloisNs1886.opt (a := algebraMap Ω L ∘ b) fun i => E.algebraMap_mem (b i)).pow (c * Φ.δ ^ ν)).mul
      (ArtinGaloisNs1886.sum_prod_mem_of_mvpoly_poly_lem (fun i => (ArtinGaloisNs1886.convexMeasureDef_16 (z0 i ν) (complex_analytic_mem_of_ideal_lem E Φ.F ν (prop_fld_264 i))).pow w) Finset.univ)
  obtain ⟨l₂, s', -, h_eq_hyp_4246, hs'⟩ := ArtinGaloisNs1886.sum_prod_mem_of_mvpoly_poly_lem (fun i => (ArtinGaloisNs1886.convexMeasureDef_16 (a := z i) (z0 i 0) (prop_fld_264 i)).pow w) Finset.univ
  obtain ⟨U, hU, hO⟩ := loc ℚ L n D y mvpolyPolySuppDef_10 (E.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q) (Φ.δ ^ ν) _ _ _ _
    (g ∘ (Fintype.equivFin τ).symm) s s' (algebraMap Ω L ∘ Fin.append Φ.b b) hy (fun i => mvpolyPolyDef_420 ((Fintype.equivFin τ).symm i)) artinGaloisDef_678 h_eq_hyp_4246
    (fun i => E.algebraMap_mem (Fin.append Φ.b b i)) (pow_pos (two_pos.trans_le Φ.two) ν) s0
    (fun i O u h => (hg ((Fintype.equivFin τ).symm i) O u h).trans_eq (congrArg _ (hs O).symm)) fun O h1 h2 => by
      have h3 : valDef_34 O (algebraMap Ω L ∘ b) ≤ 1 :=
        Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (by simpa using h2 (Fin.natAdd _ i))
      simp only [hs, hs', wt]
      rw [max_eq_left h3, one_pow, one_mul, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by
        rw [artin_galois_eq_lem_7904 Φ O (fun q => by simpa using h1 q) (fun i => by simpa using h2 (Fin.castAdd _ i)) ν _ (core_arithmetic_ne_lem_176 i),
          pow_right_comm]
  exact ⟨U, hU, fun O h => by simpa only [hs, artin_galois_eq_lem_7490] using hO O h⟩
theorem push (Φ : ConvexMeasureNs1988 ℚ Ω) {L Q τ : Type} [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] [Fintype τ] {l l' m : ℕ}
    (e : L →ₐ[Ω] Q) (b : Fin l → Ω) (b' : Fin l' → Ω) (c w ν A : ℕ) (z : Fin m → Fin (Φ.M + 1) → L) (η j : L) (v : τ → L)
    (O : ValuationSubring Q) {O' : ValuationSubring L} (hO : O' = O.comap e.toRingHom)
    (h : valDef_34 O' (η • v) ^ A ≤ O'.valuation j ^ A * (wt Φ b c w ν z O' * max 1 (valDef_34 O' (algebraMap Ω L ∘ b')) ^ A)) :
    (∀ u, O'.valuation u = 1 → O.valuation (e u) = 1) ∧ O.valuation (e η ^ A) * valDef_34 O (e ∘ v) ^ A ≤ O.valuation (e j) ^ A *
      (wt Φ b c w ν (fun i => e ∘ z i) O * max 1 (valDef_34 O (algebraMap Ω Q ∘ b')) ^ A) := by
  subst hO
  obtain ⟨φ, h_mvpoly_poly_hyp_26, h_mem_hyp_3796⟩ := mono_val_eq_lem e.toRingHom O
  have artin_galois_le_lem_2990 : ∀ {ι : Type} (b : ι → Ω), e.toRingHom ∘ algebraMap Ω L ∘ b = algebraMap Ω Q ∘ b := fun b =>
    _root_.funext fun i => e.commutes _
  refine ⟨fun u hu => (h_mem_hyp_3796 u).symm.trans (by rw [hu, map_one]), ?_⟩
  replace h := h_mvpoly_poly_hyp_26 h
  rw [val_eventually_lem_6] at h
  simp only [wt, map_pow, map_mul, map_prod, h_mvpoly_poly_hyp_26.map_max, map_one, h_mem_hyp_3796, artin_galois_eq_of_mono_val_lem h_mvpoly_poly_hyp_26 h_mem_hyp_3796, artin_galois_le_lem_2990] at h
  rw [map_pow, ← mul_pow]
  simp only [wt, ← artin_galois_eq_lem_8034]
  exact h
theorem computable_eq_lem_998 {B κ τ : Type} [Fintype B] [Fintype κ] [Fintype τ] {j : B → σ.Q} {u : B → κ → σ.Q} (fb : σ.IsArtinGaloisEventuallyPred4 j u 0)
    (v : τ → σ.Q) {g : σ.Q} (matrixLinearDef_936 : g ≠ 0) (A : ℕ) {f c} (hb : PolynomialRingsNs2312.ContainsSpecialLinear.MatrixLinearNs796 σ f c) (key : ∀ O : ValuationSubring σ.Q, Over ArtinGaloisStruct462 O →
      ∃ β, (∀ i, O.valuation (u β i) = 1) ∧ O.valuation g * valDef_34 O v ^ A ≤ O.valuation (j β) ^ A * f O) : A * σ.artinGaloisDef_1432 v ≤ c := by
  rcases eq_or_ne v 0 with rfl | v0
  · exact ((congrArg _ (σ.val_eq_zero_lem 0)).trans (mul_zero _)).trans_le zero_le
  obtain ⟨_, _, v', v1, v2, -⟩ := σ.ArtinGaloisStruct116 v A
  obtain ⟨_, _, t, -, t1, t2⟩ := hb
  simp only [← v1, ← t1] at key
  have m1 := σ.artin_galois_prop_of_val_lem_30 t (v2 v0) fb A 0 1 matrixLinearDef_936 ∅ ∅ (fun O h => (key O h).imp fun _ h => by rw [pow_one]; exact h.2)
    (fun q _ => (key _ (σ.val_iff_lem_408 q)).imp fun _ h => ⟨h.1, by rw [pow_one]; exact h.2⟩) fun _ h => h.elim
  have log_sum_prod_exists_lem := σ.artin_galois_le_of_val_lem v v' v0 A 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, v1]
  simp only [σ.artin_galois_eq_zero_lem_528, mul_zero, add_zero, Nat.cast_one, one_mul] at m1 log_sum_prod_exists_lem
  exact log_sum_prod_exists_lem.trans (m1.trans t2)
theorem abelian_heights_le_of_abs_lem {A m c w W : ℕ} {x β₁ β₂ H : ℝ≥0∞} (PolynomialRingsNs498 : 0 < A) (h1 : m ≤ A) (h2 : w ≤ W)
    (h : A * x ≤ (c * A : ℕ) * β₁ + m * (w * H) + A * β₂) : x ≤ c * β₁ + W * H + β₂ := by
  refine (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.2 PolynomialRingsNs498.ne') (natCast_ne_top _)).1 (h.trans ?_)
  rw [mul_add, mul_add, Nat.cast_mul, mul_comm (c : ℝ≥0∞) A, mul_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 h1) (mul_le_mul' (Nat.cast_le.2 h2) le_rfl))) le_rfl
omit [CharZero Ω] in
theorem artin_galois_mem_of_matrix_lem {L Q : Type} [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] (e : L →ₐ[Ω] Q) {M m r : ℕ} (P : Fin r → ArtinGaloisNs1316 M Ω)
    (C : Matrix (Fin m → Fin r) (Fin m → Fin r) Ω) (z : Fin m → Fin (M + 1) → L) (T : Subfield Q)
    (h1 : ∀ a, algebraMap Ω Q a ∈ T) (h2 : ∀ i j, e (z i j) ∈ T) :
    (C.map (algebraMap Ω Q) *ᵥ sum_iff_lem_44 P fun i => e ∘ z i) = e ∘ (C.map (algebraMap Ω L) *ᵥ sum_iff_lem_44 P z) ∧
      (∀ J, (C.map (algebraMap Ω L) *ᵥ sum_iff_lem_44 P z) J ∈ adjoin Ω (Set.range z.uncurry)) ∧
      ∀ a ∈ adjoin Ω (Set.range z.uncurry), e a ∈ T := by
  refine ⟨_root_.funext fun J => ?_, fun J => sum_mem fun K _ => mul_mem (IntermediateField.algebraMap_mem _ _)
    (prod_mem fun i _ => artin_galois_mem_of_mvpoly_poly_lem_90 _ (z := z i) (fun j => subset_adjoin Ω (Set.range z.uncurry) ⟨(i, j), rfl⟩) _), fun a h => val_le_lem_234 (T.comap e.toRingHom)
      (fun c => by simpa using h1 c) (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact h2 i j) h⟩
  simp only [Function.comp_apply, mulVec, dotProduct, sum_iff_lem_44, map_sum, map_mul, map_prod, polynomial_rings_prop_of_mvpoly_poly_lem_830, Matrix.map_apply,
    AlgHom.commutes]
theorem artin_galois_not_lem_34 (Φ : ConvexMeasureNs1988 ℚ Ω) {ι : Type} [Fintype ι] (y₀ : ι → Ω) (h₀ : σ.artinGaloisDef_1432 (algebraMap Ω σ.Q ∘ y₀) ≠ 0) :
    ∃ a : Ω, ¬ IsAlgebraic ℚ a := not_forall.1 fun h => h₀ (val_abs_eq_zero_lem fun p =>
  (IntermediateField.mem_bot.1 (Φ.reg (y₀ p) (h _))).imp fun q e =>
    (congrArg (algebraMap Ω σ.Q) e).symm.trans (map_ratCast (algebraMap Ω σ.Q) q))

theorem matrix_linear_prop_of_matrix_lem (integralDef_28 : IsMatrixLinearNeZeroPred50) (loc : IsCompactNormExistsPred) (core_arithmetic_eq_lem_8186 : MatrixDetSumStruct18) (Φ : ConvexMeasureNs1988 ℚ Ω) (T : Subfield σ.Q) (hT : ∀ a ∈ T, ArtinGaloisNs2632 a ∧ σ.artinGaloisDef_1432 ![1, a] ≠ ⊤)
    (h_step_hyp_61992 : ∀ a, algebraMap Ω σ.Q a ∈ T) {ι : Type} [Fintype ι] (y₀ : ι → Ω) (h₀ : σ.artinGaloisDef_1432 (algebraMap Ω σ.Q ∘ y₀) ≠ 0)
    {H : ℝ≥0∞} (hH : H ≠ ⊤) :
    ∃ (A : MatrixLinearNs42 Φ.I) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
      C.det ≠ 0 ∧ ∀ x : Fin m → Fin (Φ.M + 1) → σ.Q, (∀ i j, x i j ∈ T) →
        (∀ i ν, (matrix_linear_exists_lem_20 Φ.F)^[ν] (x i) ≠ 0 ∧ σ.artinGaloisDef_1432 ((matrix_linear_exists_lem_20 Φ.F)^[ν] (x i)) ≤ H) → CoreArithmeticNs146 Φ.I Φ.κ x → σ.artinGaloisDef_1432 (C *ᵥ sum_iff_lem_44 (A.P a) x) ≤ C₀ := by
  obtain ⟨A, l, c, b, w, hA⟩ := core_arithmetic_eq_lem_8186 Ω Φ
  obtain ⟨a₀, h₀⟩ := artin_galois_not_lem_34 Φ y₀ h₀
  have k : ∀ {l : ℕ} (b : Fin l → Ω), ∃ β ≠ ⊤, PolynomialRingsNs2312.ContainsSpecialLinear.MatrixLinearNs796 σ (fun O => max 1 (valDef_34 O (algebraMap Ω σ.Q ∘ b))) β := fun b =>
    ⟨_, σ.artin_galois_ne_lem_26 (algebraMap Ω σ.Q ∘ b) fun j => (hT _ (h_step_hyp_61992 (b j))).2, artin_galois_mem_lem_988 _⟩
  obtain ⟨β₁, f1, linear_recurrence_eq_lem_486⟩ := k b
  obtain ⟨β₂, f2, linear_recurrence_eq_lem_500⟩ := k (Fin.append Φ.b b)
  refine ⟨A, c * β₁ + (∑ a, w a : ℕ) * H + β₂, add_ne_top.2 ⟨add_ne_top.2 ⟨mul_ne_top (natCast_ne_top _) f1,
    mul_ne_top (natCast_ne_top _) hH⟩, f2⟩, fun a m => ?_⟩
  obtain ⟨C, hC, hN⟩ := hA a m m
  clear hA
  refine ⟨C.map (algebraMap Ω σ.Q), by rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_ne_zero], fun x hx hg hi => ?_⟩
  have linear_recurrence_eq_lem_320 : ∀ i, PolynomialRingsNs2312.ContainsSpecialLinear.MatrixLinearNs796 σ (valDef_34 · ((matrix_linear_exists_lem_20 Φ.F)^[m] (x i))) H := fun i =>
    ⟨_, inferInstance, _, (hg i m).1, fun _ => rfl, (hg i m).2⟩
  have linear_recurrence_eq_lem_844 := ((linear_recurrence_eq_lem_486.pow (c * Φ.δ ^ m)).mul (PolynomialRingsNs2312.ContainsSpecialLinear.MatrixLinearNs796.sum_prod_mem_of_mvpoly_poly_lem fun i => (linear_recurrence_eq_lem_320 i).pow (w a))).mul (linear_recurrence_eq_lem_500.pow (Φ.δ ^ m))
  obtain ⟨L, _, _, _, e, z', hz, alg⟩ := PolynomialRingsStruct50 (K := Ω) x.uncurry
  obtain ⟨z, rfl⟩ : ∃ z : Fin m → Fin (Φ.M + 1) → L, z' = z.uncurry := ⟨Function.curry z', rfl⟩
  obtain rfl : x = fun i => e ∘ z i := funext₂ fun i j => (hz (i, j)).symm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  obtain ⟨n, D, y, mvpolyPolySuppDef_10, hy⟩ := artin_galois_exists_lem_136 Φ h₀ _ alg
  replace hi := polynomial_rings_eq_of_mvpoly_poly_lem_692 e hi
  obtain ⟨η, h_norm_le_hyp_56, val_fld_3528, hη⟩ := hN L n D y z mvpolyPolySuppDef_10 hi hy
  clear hN
  obtain ⟨ev, zmodDef_278, eT⟩ := artin_galois_mem_of_matrix_lem e (A.P a) C z T h_step_hyp_61992 hx
  rw [ev]
  generalize C.map (algebraMap Ω L) *ᵥ sum_iff_lem_44 (A.P a) z = v at hη zmodDef_278
  obtain ⟨U, hU, hO⟩ := artin_galois_prop_lem_848 loc Φ b c (w a) m (z := z) mvpolyPolySuppDef_10 _ hy
    (fun i j => subset_adjoin Ω (Set.range z.uncurry) ⟨(i, j), rfl⟩) (fun i => (hi.1 i).1)
    (fun i ν h => (hg i ν).1 ((artin_galois_eq_lem_8034 e Φ.F ν (z i)).symm.trans (by rw [h]; exact _root_.funext fun _ => map_zero e)))
    (η • v) (fun J => mul_mem h_norm_le_hyp_56 (zmodDef_278 J)) hη
  have fb := integralDef_28 σ T hT L e.toRingHom _ D y U mvpolyPolySuppDef_10 (fun i => eT _ (hy i)) fun u hu => ⟨(hU u hu).1, fun i => eT _ ((hU u hu).2 i)⟩
  refine abelian_heights_le_of_abs_lem (pow_pos (two_pos.trans_le Φ.two) m) ((Fintype.card_fin m).trans_le (Nat.lt_pow_self Φ.two).le)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    (computable_eq_lem_998 fb _ (pow_ne_zero (Φ.δ ^ m) ((map_ne_zero e).2 val_fld_3528)) _ linear_recurrence_eq_lem_844 fun O h => ?_)
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := hO (O.comap e.toRingHom) fun q =>
    ValuationSubring.mem_comap.2 (by rw [map_ratCast]; exact matrix_linear_mem_lem_1694 h q)
  obtain ⟨p1, p2⟩ := push Φ e b _ c (w a) m _ z η _ v O rfl wittMvpolyPolyDef_84
  exact ⟨⟨u, u1⟩, fun i => p1 _ (core_arithmetic_eq_lem_20322 i), p2⟩

section
variable {k Q ι : Type} [Field k] [Field Q] [Algebra k Q] {M : ℕ}
theorem finrank_exists_of_card_abs_lem [IsAlgClosed Q] (E : IntermediateField k Q) {I : Ideal (ArtinGaloisNs1316 M Q)} {F : Fin (M + 1) → ArtinGaloisNs1316 M Q} (polynomial_rings_prop_lem_664 : CoreArithmeticNs2824 E I F)
    (pr : I.IsPrime) (hom : Hom I) {δ t : ℕ} (artin_galois_eq_lem_1890 : ∀ j, (F j).IsHomogeneous δ) (maps : ∀ P ∈ I, bind₁ F P ∈ I)
    (G : Fin (M + 1) → Fin (M + 1) → ArtinGaloisNs1316 M Q) (hG : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧
      ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E) {J : Ideal (ArtinGaloisNs1316 M E)}
    (matrix_eq_zero_lem_168 : J = I.comap (MvPolynomial.map (algebraMap E Q))) : ∃ (F' : Fin (M + 1) → ArtinGaloisNs1316 M E) (G' : Fin (M + 1) → Fin (M + 1) → ArtinGaloisNs1316 M E),
      Hom J ∧ (∀ (L : Type) [Field L] [Algebra E L], (J.map (MvPolynomial.map (algebraMap E L))).IsPrime) ∧
      Algebra.trdeg E (ArtinGaloisNs1316 M E ⧸ J) = Algebra.trdeg Q (ArtinGaloisNs1316 M Q ⧸ I) ∧ (∀ j, (F' j).IsHomogeneous δ) ∧ (∀ P ∈ J, bind₁ F' P ∈ J) ∧
      matrix_linear_exists_lem_20 (L := Q) F' = matrix_linear_exists_lem_20 F ∧ (∀ i j, (G' i j).IsHomogeneous t) ∧ ∀ i, X i ^ (t + δ) - ∑ j, G' i j * F' j ∈ J := by
  choose F' hF using fun j => convex_measure_prop_lem_20 (K := E) (F j) fun α => ⟨⟨_, polynomial_rings_prop_lem_664.1 j α⟩, rfl⟩
  choose G' hG' using fun i j => convex_measure_prop_lem_20 (K := E) (G i j) fun α => ⟨⟨_, ((hG i).2 j).2 α⟩, rfl⟩
  have hh : ∀ {P : ArtinGaloisNs1316 M E} {P' m}, MvPolynomial.map (algebraMap E Q) P = P' → P'.IsHomogeneous m → P.IsHomogeneous m :=
    fun e h => IsHomogeneous.of_map (algebraMap E Q).injective (by rw [e]; exact h)
  have d2 : J.map (MvPolynomial.map (algebraMap E Q)) = I := by rw [matrix_eq_zero_lem_168]; exact polynomial_rings_prop_lem_664.2
  have h_step_hyp_22870 : ∀ P, P ∈ J ↔ MvPolynomial.map (algebraMap E Q) P ∈ I := fun P => by rw [matrix_eq_zero_lem_168, Ideal.mem_comap]
  have p2 : (J.map (MvPolynomial.map (algebraMap E Q))).IsPrime := by rw [d2]; exact pr
  refine ⟨F', G', fun P hP m => ?_, fun L _ _ => polynomial_rings_eq_lem_2166 J p2, (mvpoly_poly_eq_lem_888 J p2).trans (by rw [d2]), fun j => hh (hF j) (artin_galois_eq_lem_1890 j),
    fun P hP => ?_, funext₂ fun x j => ?_, fun i j => hh (hG' i j) ((hG i).2 j).1, fun i => ?_⟩
  · have e : MvPolynomial.map (algebraMap E Q) (homogeneousComponent m P) =
        homogeneousComponent m (MvPolynomial.map (algebraMap E Q) P) := MvPolynomial.ext _ _ fun α => by
      simp only [coeff_map, coeff_homogeneousComponent]; split_ifs <;> simp
    rw [h_step_hyp_22870, e]; exact hom _ ((h_step_hyp_22870 P).1 hP) m
  · rw [h_step_hyp_22870, map_bind₁, _root_.funext hF]; exact maps _ ((h_step_hyp_22870 P).1 hP)
  · change aeval x (F' j) = aeval x (F j)
    rw [← hF, aeval_map_algebraMap]
  · simpa only [h_step_hyp_22870, map_sub, map_pow, map_X, map_sum, map_mul, hF, hG'] using (hG i).1
theorem complex_analytic_eq_lem_98 [Algebra ℚ Q] (y : ι → Q) (T : Subfield Q) (h : ∀ i, y i ∈ T) : ∃ y' : ι → adjoin ℚ (Set.range y),
    algebraMap _ Q ∘ y' = y ∧ (∀ a, a ∈ Subfield.closure (Set.range y')) ∧ ∀ a : adjoin ℚ (Set.range y), algebraMap _ Q a ∈ T := by
  let y' : ι → adjoin ℚ (Set.range y) := fun p => ⟨y p, subset_adjoin _ _ ⟨p, rfl⟩⟩
  refine ⟨y', rfl, fun a => ?_, fun a => val_le_lem_234 T (fun q => by simp) (Set.forall_mem_range.2 h) a.2⟩
  obtain ⟨a', h1, h2⟩ := val_le_lem_234 (Ω := ℚ) (s := Set.range y) (a := a.1) ((Subfield.closure (Set.range y')).map (algebraMap _ Q))
    (fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q)
    (by rintro _ ⟨p, rfl⟩; exact ⟨y' p, Subfield.subset_closure ⟨p, rfl⟩, rfl⟩) a.2
  rwa [← show a' = a from Subtype.ext h2]
end
theorem zmodZmodDef_10 (D : ArtinGaloisNs2300 σ) (hom : ∀ j, (D.F j).IsHomogeneous D.δ) {H : ℝ≥0∞}
    (hb : ∀ x : Fin (D.M + 1) → σ.Q, x ∈ D.P → σ.artinGaloisDef_1432 x ≤ H) (ν : ℕ) {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ D.P) :
    (matrix_linear_exists_lem_20 D.F)^[ν] x ≠ 0 ∧ σ.artinGaloisDef_1432 ((matrix_linear_exists_lem_20 D.F)^[ν] x) ≤ H := by
  obtain ⟨c, hc⟩ : ∃ c : σ.Q, c • (matrix_linear_exists_lem_20 D.F)^[ν] x ∈ D.P := by
    induction ν with
    | zero => exact ⟨1, by rw [one_smul]; exact hx⟩
    | succ ν ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', h⟩ := D.artin_galois_exists_of_submodule_lem _ hc
      rw [artin_galois_eq_lem_66 hom, smul_smul, ← Function.iterate_succ_apply' (matrix_linear_exists_lem_20 D.F)] at h
      exact ⟨_, h⟩
  exact ⟨right_ne_zero_of_smul hc.1, (σ.artin_galois_ne_zero_lem_64 _ (left_ne_zero_of_smul hc.1)).ge.trans (hb _ hc)⟩

theorem matrix_linear_eq_lem_13616 : matrix_linear_le_lem_1954 := by
  intro artin_galois_eq_lem_4852 hb integralDef_28 loc core_arithmetic_eq_lem_8186 σ D
  obtain ⟨T, hT⟩ := artin_galois_iff_lem_274 σ
  obtain ⟨H, hH, hb⟩ := hb σ D
  obtain ⟨-, hom, cert⟩ := artin_galois_eq_lem_4852 σ D.toCoreArithmeticNs228
  obtain ⟨t, G, hG⟩ := cert _ D.polynomial_rings_prop_lem_664
  obtain ⟨F, G', d1, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, ap, matrix_eq_zero_lem_198, h_eq_hyp_9174⟩ := finrank_exists_of_card_abs_lem D.E D.polynomial_rings_prop_lem_664 D.prime D.hom hom D.maps G hG (J := D.J) rfl
  have sqrtDef_2 : ∀ x ∈ D.P, ∀ i, x i = 1 → ∀ j, x j ∈ T := fun x hx i hi j =>
    (hT _).2 ⟨hx.2.2.1 j, ne_top_of_le_ne_top hH ((val_exists_lem_142 hi j).trans (hb x hx))⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, IsConvexMeasureIffPred6⟩ := complex_analytic_eq_lem_98 D.y.uncurry T fun p => sqrtDef_2 _ (D.mem p.1).1 0 (D.mem p.1).2 p.2
  obtain ⟨s, b, top, matrix_linear_eq_of_mvpoly_poly_lem_274⟩ := artin_galois_exists_of_ideal_sum_lem (two_pos.trans_le D.two).ne' D.J F G' core_arithmetic_le_lem_3474 matrix_eq_zero_lem_198 h_eq_hyp_9174 y y2
  obtain ⟨A, C₀, h0, h⟩ := matrix_linear_prop_of_matrix_lem integralDef_28 loc core_arithmetic_eq_lem_8186
    { s := s, M := D.M, κ := D.κ, δ := D.δ, b := b, top := top, reg := fun a => matrixDef_8 a ((hT _).1 (IsConvexMeasureIffPred6 a)).1, two := D.two
      pos := D.pos, I := D.J, hom := d1, polynomial_rings_eq_lem_2166 := d2, dim := d3.trans D.dim, F := F, artin_galois_eq_lem_1890 := core_arithmetic_le_lem_3474, maps := combinatorics_graph_eq_lem_3330
      matrix_linear_eq_of_mvpoly_poly_lem_274 := fun L _ _ O x _ => matrix_linear_eq_of_mvpoly_poly_lem_274 L O x } T (fun a => (hT a).1) IsConvexMeasureIffPred6 y (by rw [core_arithmetic_le_lem_1694, D.one]; exact one_ne_zero) hH
  refine ⟨A, C₀, h0, fun a m => ?_⟩
  obtain ⟨C, h1, h2⟩ := h a m
  refine ⟨C, h1, fun x hx hi => h2 x (fun i => (hi.1 i).2.elim (sqrtDef_2 _ (hx i))) (fun i ν => ?_) hi⟩
  dsimp only
  rw [ap]
  exact zmodZmodDef_10 D.toArtinGaloisNs2300 hom hb ν (hx i)

end
end MatrixLinearNs2160.MatrixLinearNs1854
