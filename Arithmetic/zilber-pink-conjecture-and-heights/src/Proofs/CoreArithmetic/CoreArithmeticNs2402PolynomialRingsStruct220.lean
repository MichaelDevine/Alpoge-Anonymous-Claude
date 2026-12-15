import Proofs.MatrixLinear.CoreArithmeticNs2402IdealCoeffSum
import Proofs.CoreArithmetic.CoreArithmeticNs2402PolynomialRingsMvpoly
import Proofs.CoreArithmetic.ArtinGaloisNs2232CoreArithmeticIdeal

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l p m N : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : CoreArithmeticNs812 n m R} {I : Ideal A} {π : A} {x x₁ x₂ : R →+* A} {g Γ Y₁ Y₂ : CoreArithmeticNs1920 n A}

abbrev PolynomialRingsStruct220 := ∀ {p : ℕ}, Loc p → Prop
theorem computable_eq_lem_1214 {P Q : PolynomialRingsStruct220} (a : IsMatrixLinearPropPred30 fun e _ => P e) (b : IsMatrixLinearPropPred30 fun e _ => P e → Q e) : IsMatrixLinearPropPred30 fun e _ => Q e := fun s =>
  let ⟨c, h, u⟩ := a s
  let ⟨c', _, v⟩ := b s
  ⟨c + c', by omega, fun p e t l => v p e t (by omega) (u p e t (by omega))⟩
theorem contDef_4 {Q : ∀ (_ : ℕ) {n l : ℕ}, ArtinGaloisNs1828 n l → (Fin l → ℤ) → MatrixLinearNs1452.ArtinGaloisFramesNs l → Prop} (h : MatrixLinearStruct116 fun p _ _ H μ Λ _ => Q p H μ Λ) {P : PolynomialRingsStruct220}
    (k : ∀ p (e : Loc p), (∀ Λ, Q p e.H e.μ Λ) → P e) : IsMatrixLinearPropPred30 fun e _ => P e := fun s =>
  (h _ _ s.H s.hH.1).imp fun c u => ⟨u.1, fun p e t l => k p e fun Λ => by
    subst t
    exact u.2 Λ p _ e.v.hp.1 l fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega⟩
theorem computable_abs_exists_lem (j : A →+* B) (i : Function.Injective j) (y : R →+* B) (h : ∀ f, ∃ s, j s = y f) : ∃ x, j.comp x = y := by
  choose s hs using h
  exact ⟨⟨⟨⟨s, i (by simp [hs])⟩, fun _ _ => i (by simp [hs])⟩, i (by simp [hs]), fun _ _ => i (by simp [hs])⟩, RingHom.ext hs⟩
theorem ideal_eq_lem_476 [IsAdicComplete I A] (h : π ∈ I) : IsAdicComplete (Ideal.span {π}) A := by
  have h1 : IsHausdorff (Ideal.span {π}) A := ⟨fun b c => PureShimura.SchemesCurvesNs588.ideal_exists_lem_74 (I := I) fun k => by
    obtain ⟨w, e⟩ := (ArtinGaloisNs2232.ideal_submodule_iff_lem k _ _).1 (c k)
    exact sub_zero b ▸ e ▸ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h k)⟩
  have h2 : IsPrecomplete (Ideal.span {π}) A := ⟨fun f c => by
    choose w hw using fun k => (ArtinGaloisNs2232.ideal_submodule_iff_lem k _ _).1 (c k.le_succ)
    obtain ⟨v, e, -⟩ := polynomial_rings_exists_lem I (fun v k => w k + π * v (k + 1)) fun k v v' e i => by
      rw [add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
      exact Ideal.mul_mem_mul h (e _)
    refine ⟨f 0 - v 0, fun k => (ArtinGaloisNs2232.ideal_submodule_iff_lem k _ _).2 ⟨v k, ?_⟩⟩
    induction k with
    | zero => simp
    | succ k ih => linear_combination ih - hw k - π ^ k * congrFun e k⟩
  exact ⟨⟩
theorem ArtinGaloisNs636.core_arithmetic_eq_of_inj_lem_30 (E : ArtinGaloisNs636 H μ A) (τ : A →+* B) (i : Function.Injective τ) (h : IsArtinGaloisNeZeroPred6 H Λ (g.map τ)) : IsArtinGaloisNeZeroPred6 H Λ g := by
  have k : gᵀ * matrix_linear_mem_lem_2370 H.L A * g = matrix_linear_mem_lem_2370 H.L A := Matrix.map_injective i (by
    simp only [Matrix.map_mul, ideal_matrix_prime_exists_lem]; exact L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 h.1.2 (mul_nonsing_inv _ (det_eq_of_matrix_lem_126 h)))
  refine ⟨⟨isUnit_of_mul_isUnit_right (k.symm ▸ (isUnit_iff_isUnit_det _).2 E.k), fun v => Matrix.map_injective i ?_⟩,
    fun u v c => h.2 u v fun z => c (i (z.trans (map_zero τ).symm))⟩
  simp only [Matrix.map_mul, ← matrix_sum_eq_lem_132, ← linear_recurrence_eq_lem_50]
  exact h.1.2 _
namespace CoreArithmeticNs1810
variable (W : CoreArithmeticNs1810 p H μ Λ) (o : a.ConvexMeasureSitesNs2 p H μ Λ) (d : MatrixLinearNs1610 p I π) (u : IsRegular Γ.det)
include W o d u
theorem core_arithmetic_eq_of_ideal_lem_4 (m₁ : TensorLiouvilleNs16 (Ideal.span {π}) x x₁) (t₁ : SchemesCurvesNs588 H a I x x₁ Y₁) (f₁ : CoreArithmeticNs3732 H μ (Y₁ * Γ)) (m₂ : TensorLiouvilleNs16 (Ideal.span {π}) x x₂)
    (t₂ : SchemesCurvesNs588 H a I x x₂ Y₂) (f₂ : CoreArithmeticNs3732 H μ (Y₂ * Γ)) : x₁ = x₂ ∧ Y₁ = Y₂ := by
  obtain ⟨a₁, c, -⟩ := ((W.ch _ _ a o).1 A I π x _ d m₁).2 _ t₁
  have a₂ := det_eq_of_matrix_lem_126 (((W.ch _ _ a o).1 A I π x _ d m₂).2 _ t₂).1
  exact Prod.ext_iff.1 ((W.sum_ne_zero_of_abs_lem o d x a₁ fun i j h => by
    simpa [one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) h.ne), Ideal.mem_span_singleton] using c i j).unique (y₁ := (x₁, Y₁))
      (y₂ := (x₂, Y₂)) ⟨m₁, t₁, (mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a₁)).symm ▸ matrix_linear_iff_of_matrix_lem_60.2 (linear_recurrence_eq_lem_772 (nat_deg_exists_lem_2 μ).zero_mem _)⟩ ⟨m₂, t₂,
        linear_recurrence_eq_of_det_lem_2 f₂ (det_mul Y₂ Γ ▸ a₂.isRegular.mul u) (by rwa [mul_assoc, nonsing_inv_mul_cancel_left _ _ a₂])⟩)
omit u in
theorem ideal_exists_lem_98 (x : R →+* A) {Z : IsPolynomialRingsEqPred490 n A} (z : AbelianHeightsNs112 H μ Λ Z) (f : CoreArithmeticNs3732 H μ (ex H (π • Z) * Γ)) :
    ∃ x' Y, TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ SchemesCurvesNs588 H a I x x' Y ∧ CoreArithmeticNs3732 H μ (Y * Γ) := by
  have E := W.tac_step_4 A I d.2.2.1 d.2.2.2.1
  have z' := LinearRecurrenceNs128.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π
  obtain ⟨x', ⟨m1, Y, t, y⟩, -⟩ := (W.ch _ _ a o).2.2 A I π x d _ (LinearRecurrenceNs128.mvpoly_poly_eq_lem_14 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z)
  refine ⟨x', Y, m1, t, ?_⟩
  have := matrix_linear_le_lem_816 y f
  rwa [mul_assoc, ← mul_assoc (ex H _), smul_neg, E.core_arithmetic_eq_lem_22888 z', one_mul] at this
end CoreArithmeticNs1810

theorem core_arithmetic_eq_lem_3202 (ty : IsPolynomialRingsEqPred130) (fb : IsFinrankExistsPred178) (artinGaloisDef_1108 : CoreArithmeticNs1694) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (witt_subspace_eq_lem_1904 : IsIdealMonoExistsPred2) (norm_eq_lem_444 : IsCoeffExistsPred12) (ext : IsMatrixExistsPred210) : IsIdealExistsPred54 :=
  computable_eq_lem_1214 witt_subspace_eq_lem_1904 (computable_eq_lem_1214 norm_eq_lem_444 (computable_eq_lem_1214 ext (contDef_4 (schemes_curves_eq_lem_2 ty fb artinGaloisDef_1108) fun p e W ext norm_eq_lem_444 witt_subspace_eq_lem_1904 r m R _ a x G₂ G g o matrix_linear_le_lem_2338 tensorLiouvilleDef_126 al h_step_hyp_47316 artinGaloisDef_260 wn b c => by
  replace W := W ⊤
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  obtain ⟨-, l', P, -⟩ := mvpolyPolyIdealDef_138 p 1 _ _ W.hp.1 r.tensorPower.1.1 r.tensorPower.1.2.1
  replace l' := l' _ r.tensorPower.1
  obtain ⟨h_ne_hyp_174, IsFinrankExistsPred28, IsMatrixLinearLePred76, st⟩ := r.core_arithmetic_dvd_lem_44
  have := ArtinGaloisNs2232.matrix_linear_prop_of_mvpoly_poly_lem_2 r
  have inj : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun s h => ArtinGaloisNs2232.mvpoly_poly_supp_eq_zero_lem_18 P.2 (α := {s // r.ι s = 0}) (·.1)
    (fun s => let ⟨s', e⟩ := st s.1 (by rw [s.2]; exact dvd_zero _); ⟨1, ⟨s', h_ne_hyp_174.1.left.mul_left_eq_zero_iff.1 (by
      rw [← map_natCast r.ι, ← map_mul, ← e, s.2])⟩, by rw [mul_one]; exact e⟩) ⟨s, h⟩
  obtain ⟨y, hy⟩ := computable_abs_exists_lem (Ideal.quotientMap _ r.ι (computable_le_lem_16 (p := p) _)) (Ideal.quotientMap_injective' fun s h =>
    Ideal.mem_span_singleton.2 (st s (Ideal.mem_span_singleton.1 h))) ((Ideal.Quotient.mk _).comp x) fun f =>
      let ⟨s, h⟩ := (r.res.2.2.2 _).1 (tensorLiouvilleDef_126 f); ⟨Ideal.Quotient.mk _ s, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)).symm⟩
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (y (a.t i))
  obtain ⟨x₁, ⟨rfl, -⟩, -⟩ := matrix_linear_le_lem_2338 _ _ P.2 (Ideal.mem_span_singleton_self _) y τ hτ
  have m1 : TensorLiouvilleNs16 (Ideal.span {(p : r.O)}) (r.ι.comp x₁) x := fun f => Ideal.Quotient.eq.1 (DFunLike.congr_fun hy f).symm
  choose w hw using fun i => Ideal.mem_span_singleton.1 (m1 (a.t i))
  choose D J matrix_eq_zero_lem_168 using fun i : Fin m ⊕ Fin e.s.N × Fin e.s.N => (norm_eq_lem_444 r).1 (Sum.elim w (fun q : _ × _ => g q.1 q.2) i) (by
    rcases i with i | q
    · exact IsAlgebraic.of_smul (y := (p : r.ι.range)) (mem_nonZeroDivisors_of_ne_zero fun z => h_ne_hyp_174.1.ne_zero
        (congrArg Subtype.val z)) ((hw i ▸ (al i).sub (isAlgebraic_algebraMap (⟨_, x₁ (a.t i), rfl⟩ : r.ι.range)) :
          IsAlgebraic r.ι.range (p * w i)))
    · exact h_step_hyp_47316 _ _)
  obtain ⟨mvpolyPolyDef_182, iA, -, ad⟩ := witt_subspace_eq_lem_1904 r
  obtain ⟨j, d, diff_matrix_det_eq_lem, hj⟩ : ∃ j d, 2 * j ≤ d ∧ ∀ i, r.τ.1 ^ j * Sum.elim w (fun q : _ × _ => g q.1 q.2) i ∈ r.A d :=
    ⟨∑ i, J i, 2 * ∑ i, J i + ∑ i, D i, by omega, fun i => by
      obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun i _ => (J i).zero_le) (Finset.mem_univ i))
      have := Finset.single_le_sum (fun i _ => (D i).zero_le) (Finset.mem_univ i)
      exact mvpolyPolyDef_182 (show D i ≤ _ by omega) (by rw [e, pow_add, mul_assoc]; exact mul_mem (ArtinGaloisNs2232.core_arithmetic_exists_lem_776 r _ _) (matrix_eq_zero_lem_168 i))⟩
  obtain ⟨u, π, hu, hπ, pd', -⟩ := ad d j diff_matrix_det_eq_lem
  have := pd'.2.2.1
  have h_lt_hyp_790 : ∀ z : r.O, π.1 * (r.τ.1 ^ j * z) = p * z := fun z => by
    rw [hπ, mul_assoc, ← mul_assoc _ _ z, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨x₂, ⟨log_sum_prod_exists_lem, t2⟩, -⟩ := o.measurableDef_2 _ _ (ideal_eq_lem_476 pd'.2.2.2.2.1) (Ideal.mem_span_singleton.2 ⟨⟨_, ArtinGaloisNs2232.core_arithmetic_exists_lem_776 r d j⟩, Subtype.ext
    (by simpa using (h_lt_hyp_790 1).symm)⟩) ((r.ι.codRestrict _ (iA d)).comp x₁) (fun i => ⟨_, iA d (x₁ (a.t i))⟩ + π * ⟨_, hj (.inl i)⟩)
    fun i => Ideal.mem_span_singleton.2 ⟨_, add_sub_cancel_left _ _⟩
  obtain rfl : (r.A d).subtype.comp x₂ = x := (o.measurableDef_2 _ _ h_ne_hyp_174.2 (Ideal.mem_span_singleton_self _) _ _ fun i => m1 _).unique
    ⟨fun f => le π _ hπ (log_sum_prod_exists_lem f), fun i => (congrArg Subtype.val (t2 i)).trans ((congrArg (r.ι (x₁ (a.t i)) + ·)
      ((h_lt_hyp_790 _).trans (hw i).symm)).trans (add_sub_cancel _ _))⟩ ⟨m1, fun _ => rfl⟩
  obtain ⟨⟨Y, t, -⟩, ty2⟩ := ty _ _ π _ x₂ pd' log_sum_prod_exists_lem
  have IsAbsLePred194 := (ty2 Y t).1
  have h_mem_hyp_1224 : SchemesCurvesNs588 e.H a _ (r.ι.comp x₁) _ _ := witt_subspace_eq_of_ideal_lem_12 t (r.A d).subtype (le u _ hu)
  obtain ⟨G₁, mvpoly_poly_eq_lem_1986, -⟩ := (fb _ r.φ₁ x₁ P l').1
  have coreArithmeticDef_1982 := polynomial_rings_prop_lem_392 IsAbsLePred194 (r.A d).subtype
  have c1 := matrix_det_eq_zero_lem_2 c (matrix_eq_lem_2070 (((fb _ _ _ h_ne_hyp_174 IsFinrankExistsPred28).2 _ (matrix_linear_eq_lem_7702 mvpoly_poly_eq_lem_1986 r.ι r.tensorPower.2.1)).2.2 _ _ _ b h_mem_hyp_1224) (det_eq_of_matrix_lem_126 coreArithmeticDef_1982))
  obtain ⟨G', hG'⟩ := ((W.mvpolyPolySumDef P).core_arithmetic_eq_lem_14526 wn).2.1
  obtain ⟨c₀, hc⟩ := ext r _ ((Y.map (r.A d).subtype)⁻¹ * g) G₁ G' d j (fun s t => by
    rw [← sum_iff_lem_76 (det_eq_of_matrix_lem_126 IsAbsLePred194), mul_apply, Finset.mul_sum]
    exact sum_mem fun q _ => mul_left_comm (Y⁻¹ s q).1 _ _ ▸ mul_mem (Y⁻¹ s q).2 (hj (.inr (q, t)))) (by
      rw [c1, mul_assoc, ← Matrix.map_mul, hG']
      ext s t
      simp [mul_apply, one_apply, apply_ite r.ι, mul_comm])
  have a0 : IsArtinGaloisNeZeroPred6 e.H ⊤ c₀ := (W.mvpolyPolySumDef P).core_arithmetic_eq_of_inj_lem_30 r.ι inj (hc ▸ linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_872 coreArithmeticDef_1982) ⟨artinGaloisDef_260, fun _ _ _ => trivial⟩)
  have c0 : ConvexMeasureCellNs6 r.φ₁ G G₁ c₀ := Matrix.map_injective inj (by
    rw [hc] at c1
    simp only [Matrix.map_mul]
    exact c1.trans (congrArg (· * _) (Matrix.ext fun s t => DFunLike.congr_fun r.tensorPower.2.1 _)))
  obtain ⟨⟨f, k⟩, ⟨F, Y₁, t1, e1⟩, -⟩ := W.move o P l' (fun s h => st s (Ideal.mem_span_singleton.1 (IsMatrixLinearLePred76.isPrime.mem_of_pow_mem p
    (Ideal.mem_span_singleton.2 (by simpa using map_dvd r.ι h))))) mvpoly_poly_eq_lem_1986 wn (linear_recurrence_eq_lem_872 a0) (matrix_eq_lem_2070 c0 (det_eq_of_matrix_lem_126 a0))
  have h_step_hyp_47284 := matrix_eq_lem_36 W.hp.1 W.hp.2 h_ne_hyp_174
  have t1 := witt_subspace_eq_of_ideal_lem_12 t1 r.ι (computable_le_lem_16 _)
  have abelian_heights_eq_lem_2914 : TensorLiouvilleNs16 (Ideal.span {(p : r.O)}) (r.ι.comp f) ((r.A d).subtype.comp x₂) := fun s => by
    simpa only [sub_sub_sub_cancel_right] using sub_mem (m1 s) (t1.1 s)
  obtain ⟨Y', t', -⟩ := (ty _ _ _ _ _ h_step_hyp_47284 abelian_heights_eq_lem_2914).1
  obtain ⟨a1, -, -, co⟩ := (ty _ _ _ _ _ h_step_hyp_47284 t1.1).2 _ t1
  refine ⟨f, k, F, (a1.1.1.mul_right_cancel ?_ : Y' = g * k.map r.ι) ▸ t'⟩
  rw [(ty _ _ _ _ _ h_step_hyp_47284 m1).1.unique (co _ _ abelian_heights_eq_lem_2914 t') h_mem_hyp_1224, mul_assoc, ← Matrix.map_mul, e1, sum_iff_lem_76 (det_eq_of_matrix_lem_126 a0), ← hc, Matrix.mul_inv_rev,
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det g).1 artinGaloisDef_260.1), nonsing_inv_nonsing_inv _ (det_eq_of_matrix_lem_126 coreArithmeticDef_1982)])))

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
