import Proofs.WittSubspace.SchemesCurvesNs588AbelianHeightsEq
import Proofs.CoreArithmetic.CoreArithmeticNs1734MatrixLinearRing
import Proofs.MatrixLinear.CoreArithmeticNs2402PolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs588
open Matrix Filter PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l m m' m'' p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ Λ' : MatrixLinearNs1452.ArtinGaloisFramesNs l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : CoreArithmeticNs1920 n A} {u : Fin m → A}

variable (p H Λ a) in
structure CoreArithmeticNs2678 : Prop where
  pad : MatrixLinearNs1720 p R
  measurableDef_2 : SchemesCurvesNs856 p a.t
  dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0
  sub : ∀ i c, a.A i c ≠ 0 → H.wt c ∈ Λ
  polynomial_rings_eq_of_inj_lem_26 : ∀ i j c, a.d i (a.A j c) - a.d j (a.A i c) = (ad H.L R (a.A i) *ᵥ a.A j) c
theorem matrix_linear_eq_lem_3778 (h : a.ConvexMeasureSitesNs2 p H μ Λ) : CoreArithmeticNs2678 p H Λ a := ⟨h.pad.1, h.measurableDef_2, h.dt, h.sub, h.polynomial_rings_eq_of_inj_lem_26⟩
theorem ideal_sum_le_lem_4 (c : Fin m → A) : ad H.L A (∑ j, c j • fun r => x (a.A j r)) = ∑ j, c j • (ad H.L R (a.A j)).map x := by
  simp only [L.sum_mem_lem_2116, L.matrix_linear_eq_zero_lem_1314, ← matrix_sum_eq_lem_132]; rfl
theorem core_arithmetic_prop_of_ideal_lem_10 (f : A →+* A') {I' : Ideal A'} (l : I ≤ I'.comap f) (h : SchemesCurvesNs588 H a I x x' Y) :
    SchemesCurvesNs588 H a I' (f.comp x) (f.comp x') (Y.map f) := ⟨fun r => by simpa using l (h.1 r), h.2.elim fun q h =>
  ⟨f ∘ q, fun J => by simpa using congrArg f (h.1 J), fun k => (h.2 k).mono fun N t i j => by
    simpa [Matrix.sum_apply] using Ideal.le_comap_pow f k (Ideal.pow_right_mono l k (t i j))⟩⟩
theorem combinatorics_graph_eq_lem_798 {c : CoreArithmeticNs812 n m'' R''} {d : MatrixLinearRingNs4 A} {y z} (h : IsSumEqPred30 H a b d x y Y) (k : IsSumEqPred30 H b c d y z Y') :
    IsSumEqPred30 H a c d x z (Y' * Y) := by
  rw [IsSumEqPred30, ArtinGaloisNs2926.matrix_eq_zero_lem_228, ← mul_assoc, ← k, add_mul, mul_assoc Y' _ Y, ← h, mul_add, add_assoc, mul_assoc]
theorem ideal_le_lem_62 {φ : A →+* A} {ψ : R →+* R} (h : Lift p φ) (k : Lift p ψ) : TensorLiouvilleNs16 (.span {(p : A)}) (x.comp ψ) (φ.comp x) :=
  fun f => by simpa using sub_mem (h (x f)) (Ideal.mem_span_singleton.2
    (by simpa using map_dvd x (Ideal.mem_span_singleton.1 (k f))) : x (ψ f) - x f ^ p ∈ _)
theorem matrix_linear_le_lem (f : A →+* A') : Ideal.span {(p : A)} ≤ (Ideal.span {(p : A')}).comap f :=
  (Ideal.span_singleton_le_iff_mem _).2 (by simp)
theorem core_arithmetic_eq_of_prime_lem_26 (hp : p.Prime) (o : p ≠ 2) (h : MatrixLinearNs1720 p A) : MatrixLinearNs1610 p (.span {(p : A)}) (p : A) := by
  have := h.2
  obtain ⟨q, hq⟩ := matrix_eq_lem_36 hp (Ideal.mem_span_singleton_self (p : A)) o
  exact ⟨h.1, h.1, h.2, Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _, q, fun j => (hq j).1,
    fun j => Ideal.mem_span_singleton.2 ((dvd_pow_self _ (by omega)).trans (hq _).2), fun k =>
      (eventually_ge_atTop (2 * k)).mono fun j l => by
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact (pow_dvd_pow _ (by omega)).trans (hq j).2⟩
def IsPolynomialRingsExistsPred10 (hp : p.Prime) (h : MatrixLinearNs1610 p I π) : CombinatoricsGraphNs812 A :=
  have := h.2.2.1
  wittSubspaceDef_286 hp h.2.2.2.1 h.1 h.2.1 h.2.2.2.2.2.choose_spec.1 h.2.2.2.2.2.choose_spec.2.2
namespace CoreArithmeticNs2678
variable (o : CoreArithmeticNs2678 p H Λ a)
include o
theorem log_card_sum_le_lem [IsHausdorff I A] (polynomial_rings_eq_lem_4420 : (p : A) ∈ I) (δ : MatrixLinearRingNs4 A) (f : R) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  o.measurableDef_2.log_card_sum_le_lem polynomial_rings_eq_lem_4420 (δ := δ.toLinearMap.toAddMonoidHom.comp x) (fun f g => (congrArg δ (map_mul x f g)).trans (δ.leibniz _ _)) o.dt f
def combinatoricsGraphDef_36 : ArtinGaloisNs2926 R (Fin n) m where
  d := a.d
  B i := ad H.L R (a.A i)
  polynomialRingsDef_124 i j f := have := o.pad.2
    sub_eq_zero.1 ((o.log_card_sum_le_lem (x := .id R) (Ideal.mem_span_singleton_self _) ⁅a.d i, a.d j⁆ f).trans (by
      simp [Derivation.commutator_apply, o.dt, apply_ite (a.d _)]))
  polynomial_rings_eq_of_inj_lem_26 i j := by
    have e : ∀ i j, (ad H.L R (a.A j)).map (a.d i) = ad H.L R (a.d i ∘ a.A j) := fun i j => by
      ext; simp [matrix_sum_eq_lem_22, mul_comm]
    rw [e, e, add_comm _ (ad H.L R (a.A i) * _), ← sub_eq_sub_iff_add_eq_add, ← L.matrix_linear_eq_lem_7996, ← L.matrix_linear_eq_lem_4996]
    exact congrArg _ (funext (o.polynomial_rings_eq_of_inj_lem_26 i j))
theorem exp_norm_sum_eq_lem : ∀ w, CoreArithmeticNs1734.mvpoly_poly_ideal_eq_zero_lem_10 H a w = o.combinatoricsGraphDef_36.mvpoly_poly_ideal_eq_zero_lem_10 w
  | [] => rfl
  | i :: w => by rw [CoreArithmeticNs1734.mvpoly_poly_ideal_eq_zero_lem_10, exp_norm_sum_eq_lem w]; rfl
theorem matrix_linear_eq_of_matrix_lem_1364 [IsHausdorff I A] (polynomial_rings_eq_lem_4420 : (p : A) ∈ I) {η : R' →+* R} {Γ : CoreArithmeticNs1920 n R}
    (h : ∀ i, IsSumEqPred30 H a b (a.d i) (.id R) η Γ) (d : MatrixLinearRingNs4 A) : IsSumEqPred30 H a b d x (x.comp η) (Γ.map x) := by
  simp only [IsSumEqPred30, ideal_sum_le_lem_4, RingHom.id_apply, o.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, RingHom.coe_id, Matrix.map_id] at h ⊢
  rw [show (Γ.map x).map d = ∑ j, d (x (a.t j)) • (Γ.map (a.d j)).map x by
    ext i j; simpa [Matrix.sum_apply] using o.log_card_sum_le_lem polynomial_rings_eq_lem_4420 d _, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [mul_smul_comm, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add x), h, RingHom.comp_apply,
    o.log_card_sum_le_lem polynomial_rings_eq_lem_4420 d (η _), Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_mul, ← smul_mul_assoc]
  congr 1; ext i j; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
theorem polynomial_rings_eq_lem_90 (F : CombinatoricsGraphNs812 A) : IsArtinGaloisNeZeroPred6 H Λ (o.combinatoricsGraphDef_36.Y F x u) := by
  have j : ∀ w, IsMultiplicativeSpectrumPoint H Λ (o.combinatoricsGraphDef_36.mvpoly_poly_ideal_eq_zero_lem_10 w) := fun w => by
    induction w with
    | nil => exact linear_recurrence_eq_lem_854.2
    | cons i w ih => exact IsMultiplicativeSpectrumPoint.add (fun r s e => ih r s fun z => e ((congrArg (a.d i) z).trans (map_zero _)))
                      (ih.mul (LinearRecurrenceNs128.ad (o.sub i)) fun _ s _ t => add_mem s t)
  have s : ∀ (B : Type) [CommRing B] (M : CoreArithmeticNs1920 n B) k, ∑ l, M l k • matrixMatrixDef_208 (H.L.c l) = ad H.L B (M *ᵥ Pi.single k 1) :=
    fun B _ M k => by simp [ad]
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse ((o.combinatoricsGraphDef_36.IsAbsPropPred42 o.dt (-u)).2.symm.trans
    (by rw [add_neg_cancel, ArtinGaloisNs2926.matrix_lt_lem_96]))), fun v => ?_⟩, fun r c e =>
    by_contra fun z => e ((o.combinatoricsGraphDef_36.witt_subspace_eq_lem_2884 F x u r c).trans ((congrArg (F.S u) (funext fun J => (congrArg x
      (by_contra fun t => z (j _ r c t))).trans (map_zero x))).trans (map_zero _)))⟩
  have := o.combinatoricsGraphDef_36.sum_eq_of_matrix_lem_140 F x u H.L.c fun i k => by
    rw [s, ← show ad H.L R (Pi.single k 1) = matrixMatrixDef_208 (H.L.c k) by simp [ad, Pi.single_apply]]; exact (L.matrix_linear_eq_lem_4996 _ _).symm
  simp only [s] at this
  conv_rhs => rw [pi_eq_sum_univ' v, mulVec_sum, L.sum_mem_lem_2116, Finset.sum_mul]
  simp only [mulVec_smul, L.matrix_linear_eq_zero_lem_1314, smul_mul_assoc, ← this]
  simp only [ad, Finset.mul_sum, mul_smul_comm]
variable (hp : p.Prime) (h : MatrixLinearNs1610 p I π)
include hp h
theorem sum_eq_lem_20 (finrankDef_12 : TensorLiouvilleNs16 I x x') (hu : ∀ i, x' (a.t i) = x (a.t i) + π * u i) :
    o.combinatoricsGraphDef_36.polynomial_rings_eq_lem_72 (IsPolynomialRingsExistsPred10 hp h) x u = x' ∧ ∀ Y, SchemesCurvesNs588 H a I x x' Y ↔ Y = o.combinatoricsGraphDef_36.Y (IsPolynomialRingsExistsPred10 hp h) x u := by
  have := h.2.2.1
  have q : ∀ J, (∏ i, (J i).factorial) • ((IsPolynomialRingsExistsPred10 hp h).co J * CombinatoricsGraphNs812.mvpolyPolyDef_182 u J) = ∏ i, (x' (a.t i) - x (a.t i)) ^ J i := fun J => by
    rw [← smul_mul_assoc, CombinatoricsGraphNs812.matrix_linear_eq_lem_10524, ← Finset.prod_pow_eq_pow_sum, CombinatoricsGraphNs812.mvpolyPolyDef_182, ← Finset.prod_mul_distrib]
    simp only [hu, add_sub_cancel_left, mul_pow]; rfl
  have t : ∀ k, ∀ᶠ N in atTop, MatrixLinearNs1452.IsIdealMemPred4 (I ^ k) (o.combinatoricsGraphDef_36.Y (IsPolynomialRingsExistsPred10 hp h) x u) (∑ J ∈ Fintype.piFinset fun _ => Finset.range N,
      ((IsPolynomialRingsExistsPred10 hp h).co J * CombinatoricsGraphNs812.mvpolyPolyDef_182 u J) • (CoreArithmeticNs1734.mvpoly_poly_ideal_eq_zero_lem_10 H a (abs_sum_exists_of_deg_lem J)).map x) := fun k => eventually_all.2 fun i => eventually_all.2 fun j =>
    ((tendsto_atTop_finset_of_monotone (fun _ _ l => Fintype.piFinset_subset _ _ fun _ => Finset.range_mono l) fun J =>
      ⟨∑ i, J i + 1, Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
        (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))⟩).eventually
      ((IsPolynomialRingsExistsPred10 hp h).WittSubspaceNs628 u (fun J => x (o.combinatoricsGraphDef_36.mvpoly_poly_ideal_eq_zero_lem_10 (abs_sum_exists_of_deg_lem J) i j)) k)).mono fun N e => by
        simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, ArtinGaloisNs2926.witt_subspace_eq_lem_2884, o.exp_norm_sum_eq_lem, smul_eq_mul,
          mul_assoc] using! e
  refine ⟨o.measurableDef_2.ext h.2.2.2.1 (fun f => by
    simpa using sub_mem (I.mem_of_dvd ((o.combinatoricsGraphDef_36.ideal_matrix_sum_exists_lem (IsPolynomialRingsExistsPred10 hp h) x u).1 f) h.2.2.2.2.1) (finrankDef_12 f))
    fun i => (o.combinatoricsGraphDef_36.core_arithmetic_eq_lem_3942 _ x u o.dt i).trans (hu i).symm, fun Y => ⟨fun ⟨_, q', e, s⟩ => ?_, fun e => e ▸ ⟨finrankDef_12, _, q, t⟩⟩⟩
  obtain rfl : q' = _ := funext fun J => (IsPolynomialRingsExistsPred10 hp h).matrix_linear_eq_lem_3186 (Finset.prod_ne_zero_iff.2 fun i _ => (J i).factorial_ne_zero)
    ((e J).trans (q J).symm)
  exact Matrix.ext fun i j => sub_eq_zero.1 (ideal_exists_lem_74 (I := I) fun k => ((s k).and (t k)).exists.elim fun N c =>
    (congrArg (· ∈ I ^ k) (sub_sub_sub_cancel_right _ _ _)).mp (sub_mem (c.1 i j) (c.2 i j)))
theorem artin_galois_eq_lem_4406 (finrankDef_12 : TensorLiouvilleNs16 (.span {π}) x x') : ∃ u, (∀ i, x' (a.t i) = x (a.t i) + π * u i) ∧
    o.combinatoricsGraphDef_36.polynomial_rings_eq_lem_72 (IsPolynomialRingsExistsPred10 hp h) x u = x' ∧ ∀ Y, SchemesCurvesNs588 H a I x x' Y ↔ Y = o.combinatoricsGraphDef_36.Y (IsPolynomialRingsExistsPred10 hp h) x u := by
  choose u hu using fun i => Ideal.mem_span_singleton.1 (finrankDef_12 (a.t i))
  exact ⟨u, fun i => eq_add_of_sub_eq' (hu i), o.sum_eq_lem_20 hp h (fun f => (Ideal.span_singleton_le_iff_mem _).2 h.2.2.2.2.1 (finrankDef_12 f))
    fun i => eq_add_of_sub_eq' (hu i)⟩
variable (finrankDef_12 : TensorLiouvilleNs16 (.span {π}) x x')
include finrankDef_12
theorem core_arithmetic_exists_lem_932 : ∃! Y, SchemesCurvesNs588 H a I x x' Y := (o.artin_galois_eq_lem_4406 hp h finrankDef_12).elim fun _ k => ⟨_, (k.2.2 _).2 rfl, fun _ => (k.2.2 _).1⟩
variable (t : SchemesCurvesNs588 H a I x x' Y)
include t
theorem core_arithmetic_dvd_lem_104 : IsArtinGaloisNeZeroPred6 H Λ Y ∧ ∀ i j, π ∣ (Y - 1) i j := (o.artin_galois_eq_lem_4406 hp h finrankDef_12).elim fun u k => (k.2.2 _).1 t ▸
  ⟨o.polynomial_rings_eq_lem_90 _, (o.combinatoricsGraphDef_36.ideal_matrix_sum_exists_lem (IsPolynomialRingsExistsPred10 hp h) x u).2⟩
theorem core_arithmetic_eq_lem_24610 (md' : TensorLiouvilleNs16 (.span {π}) x' x'') (t' : SchemesCurvesNs588 H a I x' x'' Y') : SchemesCurvesNs588 H a I x x'' (Y' * Y) := by
  obtain ⟨u, a1, rfl, a2⟩ := o.artin_galois_eq_lem_4406 hp h finrankDef_12
  obtain ⟨v, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := o.artin_galois_eq_lem_4406 hp h md'
  refine ((o.sum_eq_lem_20 hp h (u := u + v) (fun f => by simpa using add_mem (t'.1 f) (t.1 f)) fun i => ?_).2 _).2 ?_
  · rw [mvpoly_poly_eq_lem_1986, a1, Pi.add_apply, mul_add, add_assoc]
  · rw [(a2 _).1 t, (polynomial_rings_eq_lem_4406 _).1 t', (o.combinatoricsGraphDef_36.IsAbsPropPred42 o.dt v).2]
theorem core_arithmetic_eq_lem_21182 (o' : CoreArithmeticNs2678 p H Λ' b) {η : R' →+* R} {Γ : CoreArithmeticNs1920 n R} (fl : ∀ i, IsSumEqPred30 H a b (a.d i) (.id R) η Γ)
    (t' : SchemesCurvesNs588 H b I (x.comp η) (x'.comp η) Y') : Y' * Γ.map x = Γ.map x' * Y := by
  obtain ⟨v, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := o'.artin_galois_eq_lem_4406 hp h (x := x.comp η) (x' := x'.comp η) fun f => finrankDef_12 (η f)
  obtain ⟨u, -, rfl, a2⟩ := o.artin_galois_eq_lem_4406 hp h finrankDef_12
  have := o.pad.2
  rw [(a2 _).1 t, (polynomial_rings_eq_lem_4406 _).1 t']
  exact (o.combinatoricsGraphDef_36.polynomial_rings_eq_of_mvpoly_poly_lem_4 o'.combinatoricsGraphDef_36 η (fun k => η (b.t k)) (fun i => o'.log_card_sum_le_lem (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => by simpa [IsSumEqPred30, ideal_sum_le_lem_4, o.dt] using! fl i) mvpoly_poly_eq_lem_1986).2
theorem core_arithmetic_eq_lem_15564 {d : MatrixLinearRingNs4 A} (c : d π = 0) (l : ∀ k, ∀ z ∈ I ^ k, d z ∈ I ^ k) : IsSumEqPred30 H a a d x x' Y := by
  obtain ⟨u, a1, rfl, a2⟩ := o.artin_galois_eq_lem_4406 hp h finrankDef_12
  have := h.2.2.1
  rw [IsSumEqPred30, (a2 _).1 t, (o.combinatoricsGraphDef_36.sum_eq_lem_1692 ⟨c, l⟩ (o.log_card_sum_le_lem h.2.2.2.1 d)).2, ideal_sum_le_lem_4, ideal_sum_le_lem_4]
  simp only [a1, map_add, d.leibniz, c, smul_zero, add_zero]
  exact sub_add_cancel _ _
theorem sum_mem_of_ideal_lem_8 {𝔟 : Ideal A} {k : ℕ} (l : I ^ k ≤ 𝔟) (hu : ∀ i, x' (a.t i) = x (a.t i) + π * u i)
    (s : ∀ i j, ∀ r ∈ I, r * (u i * u j) ∈ 𝔟) : (∀ f, ∃ e ∈ 𝔟, x' f = x f + π * (∑ j, u j * x (a.d j f) + e)) ∧
      ∃ e : CoreArithmeticNs1920 n A, (∀ i j, e i j ∈ 𝔟) ∧ Y = 1 + π • (ad H.L A (∑ j, u j • fun r => x (a.A j r)) + e) := by
  obtain ⟨rfl, a2⟩ := o.sum_eq_lem_20 hp h t.1 hu
  rw [(a2 _).1 t, ideal_sum_le_lem_4]
  exact o.combinatoricsGraphDef_36.matrix_sum_mem_of_ideal_lem (IsPolynomialRingsExistsPred10 hp h) x u l fun i j K r e =>
    s i j r ((IsPolynomialRingsExistsPred10 hp h).witt_subspace_mem_of_ideal_lem_10 h.2.2.2.2.1 h.2.2.2.2.2.choose_spec.2.1 i j K r e)
end CoreArithmeticNs2678
theorem ideal_lt_lem_10 (d : MatrixLinearRingNs4 A) (k : ℕ) : ∀ z ∈ Ideal.span {(p : A)} ^ k, d z ∈ Ideal.span {(p : A)} ^ k := by
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro _ ⟨z, rfl⟩
  exact ⟨d z, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
theorem low (h : ∀ i j, π ∣ (Y - 1) i j) (i j : Fin n) (l : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : π ∣ Y i j := by
  simpa [one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) l.ne)] using h i j

theorem polynomial_rings_eq_lem_72 : IsPolynomialRingsEqPred130 := fun _ _ H s => (IsMatrixLinearPropPred s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h finrankDef_12 => by
  have o := matrix_linear_eq_lem_3778 ok
  refine ⟨o.core_arithmetic_exists_lem_932 hp h finrankDef_12, fun Y t => ?_⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := o.core_arithmetic_dvd_lem_104 hp h finrankDef_12 t
  have := h.2.2.1
  exact ⟨mvpoly_poly_eq_lem_1986, fun i j => Ideal.mem_span_singleton.2 (polynomial_rings_eq_lem_4406 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).matrix_linear_exists_lem_1506 h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) mvpoly_poly_eq_lem_1986 (low (e ▸ polynomial_rings_eq_lem_4406)), fun _ _ => o.core_arithmetic_eq_lem_24610 hp h finrankDef_12 t⟩⟩
theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 : IsMatrixExistsPred180 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ h_eq_hyp_5822 fl _ _ _ _ _ _ h finrankDef_12 t =>
  (matrix_linear_eq_lem_3778 ok).core_arithmetic_eq_lem_21182 hp h finrankDef_12 t (matrix_linear_eq_lem_3778 h_eq_hyp_5822) fl⟩
theorem core_arithmetic_eq_lem_6920 (h : a.ConvexMeasureSitesNs2 p H μ Λ) (i : Fin m) : IsSumEqPred30 H a a (a.d i) (.id R) a.φ a.G := by
  simpa [IsSumEqPred30, h.dt] using h.flat i
theorem matrix_norm_sum_eq_lem : IsFinrankExistsPred178 := fun _ _ H s => (IsMatrixLinearPropPred s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa mvpoly_poly_le_of_submodule_lem => by
  have o := matrix_linear_eq_lem_3778 ok
  have h := core_arithmetic_eq_of_prime_lem_26 hp (by have := (g.2 p μ hp l w).1; omega) pa
  have finrankDef_12 := fun x : R →+* A => ideal_le_lem_62 (x := x) mvpoly_poly_le_of_submodule_lem ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.core_arithmetic_exists_lem_932 hp h (finrankDef_12 x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := o.core_arithmetic_dvd_lem_104 hp h (finrankDef_12 x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).matrix_linear_exists_lem_1506 h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) mvpoly_poly_eq_lem_1986 (low polynomial_rings_eq_lem_4406)
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ok.wn
  refine ⟨⟨_, linear_recurrence_eq_lem_954 c1 (polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_486 x), by rw [linear_recurrence_eq_lem_500, Matrix.map_mul, linear_recurrence_eq_lem_474, ← mul_assoc, c2, mul_assoc]⟩, fun d => combinatorics_graph_eq_lem_798
    (o.matrix_linear_eq_of_matrix_lem_1364 h.2.2.2.1 (core_arithmetic_eq_lem_6920 ok) d) (o.core_arithmetic_eq_lem_15564 hp h (finrankDef_12 x) t (d.map_natCast p) (ideal_lt_lem_10 d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have log_sum_prod_exists_lem : TensorLiouvilleNs16 _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.core_arithmetic_exists_lem_932 hp h log_sum_prod_exists_lem
  have z' := core_arithmetic_prop_of_ideal_lem_10 φ (matrix_linear_le_lem φ) z
  have t₃ := o.core_arithmetic_eq_lem_24610 hp h log_sum_prod_exists_lem t₂ (finrankDef_12 x') t₁
  rw [ConvexMeasureCellNs6, mul_assoc, ← o.core_arithmetic_eq_lem_21182 hp h z.1 z o (core_arithmetic_eq_lem_6920 ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.core_arithmetic_exists_lem_932 hp h t₃.1).unique t₃ (o.core_arithmetic_eq_lem_24610 hp h (finrankDef_12 x) t z'.1 z')]⟩
theorem CoreArithmeticNs2678.matrix_linear_prop_lem_1354 (o : CoreArithmeticNs2678 p H Λ a) (hp : p.Prime) (h : MatrixLinearNs1610 p I π) (G : ArtinGaloisNs636 H μ A) (e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ})
    (he : IsUnit (of fun i j => a.A i (e j).1).det) (x : R →+* A) (Z : IsPolynomialRingsEqPred490 n A) (lo : AbelianHeightsNs112 H μ Λ Z) :
    ∃! x', TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ ∃ Y, SchemesCurvesNs588 H a I x x' Y ∧ CoreArithmeticNs3732 H μ (Y * ex H (π • Z)) := by
  have := h.2.2.1
  have j := IsAdicComplete.le_jacobson_bot I
  have h_step_hyp_9458 : ∀ {r}, π ∣ r → r ∈ I := fun t => I.mem_of_dvd t h.2.2.2.2.1
  have mv : ∀ (J : Ideal A) (M : CoreArithmeticNs1920 n A) v i, (∀ r, M i r * v r ∈ J) → (M *ᵥ v) i ∈ J := fun J M v i t => by
    rw [mulVec, dotProduct]; exact sum_mem fun r _ => t r
  have mvpolyPolyDef_976 : AbelianHeightsNs112 H μ Λ (π • Z) := fun i t => lo i (right_ne_zero_of_mul t)
  have h0 : ∀ i, G.h (e i).1 = 0 := fun i => by_contra fun t => by simpa [show H.wt _ = 0 from G.linear_recurrence_eq_lem_362 _ t] using (e i).2.1
  have finrankDef_12 : ∀ x u, TensorLiouvilleNs16 (.span {π}) x (o.combinatoricsGraphDef_36.polynomial_rings_eq_lem_72 (IsPolynomialRingsExistsPred10 hp h) x u) := fun x u f =>
    Ideal.mem_span_singleton.2 ((o.combinatoricsGraphDef_36.ideal_matrix_sum_exists_lem (IsPolynomialRingsExistsPred10 hp h) x u).1 f)
  have k := fun x u => ((o.sum_eq_lem_20 hp h (fun f => h_step_hyp_9458 (Ideal.mem_span_singleton.1 (finrankDef_12 x u f))) (o.combinatoricsGraphDef_36.core_arithmetic_eq_lem_3942 _ x u o.dt)).2 _).2 rfl
  have d : ∀ u i, π ∣ (o.combinatoricsGraphDef_36.Y (IsPolynomialRingsExistsPred10 hp h) x u *ᵥ (G.h + π • Z) - G.h) i := fun u i => by
    rw [show o.combinatoricsGraphDef_36.Y (IsPolynomialRingsExistsPred10 hp h) x u *ᵥ (G.h + π • Z) - G.h = (o.combinatoricsGraphDef_36.Y (IsPolynomialRingsExistsPred10 hp h) x u - 1) *ᵥ (G.h + π • Z) + π • Z by
      rw [sub_mulVec, one_mulVec]; abel]
    refine dvd_add ?_ ⟨Z i, rfl⟩
    rw [mulVec, dotProduct]
    refine Finset.dvd_sum fun r _ => Dvd.dvd.mul_right ?_ _
    exact (o.combinatoricsGraphDef_36.ideal_matrix_sum_exists_lem (IsPolynomialRingsExistsPred10 hp h) x u).2 i r
  choose F hF using fun u i => d u (e i).1
  simp only [Pi.sub_apply, h0, sub_zero] at hF
  have q : ∀ u, CoreArithmeticNs3732 H μ (o.combinatoricsGraphDef_36.Y (IsPolynomialRingsExistsPred10 hp h) x u * ex H (π • Z)) ↔ F u = 0 := fun u => by
    have b := linear_recurrence_eq_lem_954 (o.polynomial_rings_eq_lem_90 (x := x) (u := u) (IsPolynomialRingsExistsPred10 hp h)) (G.linear_recurrence_eq_lem_116 mvpolyPolyDef_976)
    have v := fun i => (congrFun ((mulVec_mulVec _ _ _).symm.trans (congrArg _ (G.linear_recurrence_eq_lem_610 mvpolyPolyDef_976))) _).trans (hF u i)
    refine ⟨fun t => funext fun i => h.2.1.1 ((v i).symm.trans ?_), fun t => G.matrix_linear_le_lem_170 b (G.matrix_det_eq_of_ideal_lem j ?_) (funext fun i => ?_)⟩
    · simpa only [MatrixLinearNs16, mulVec_diagonal, (e i).2.1, if_true, one_mul, Pi.zero_apply, mul_zero] using congrFun (G.matrix_linear_eq_zero_lem_1332 t) (e i).1
    · rw [Matrix.map_mul, G.linear_recurrence_eq_lem_504, show Ideal.Quotient.mk I ∘ (π • Z) = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.2 (h_step_hyp_9458 ⟨_, rfl⟩), show (o.combinatoricsGraphDef_36.Y (IsPolynomialRingsExistsPred10 hp h) x u).map (Ideal.Quotient.mk I) =
          (1 : CoreArithmeticNs1920 _ A).map (Ideal.Quotient.mk I) from Matrix.ext fun r c => Ideal.Quotient.eq.2
            (h_step_hyp_9458 ((o.combinatoricsGraphDef_36.ideal_matrix_sum_exists_lem (IsPolynomialRingsExistsPred10 hp h) x u).2 r c))]
      simp [ex, L.sum_eq_zero_lem_176, computable_eq_lem_48, CoreArithmeticNs170]
    · rw [MatrixLinearNs16, mulVec_diagonal, Pi.zero_apply]
      split_ifs with c
      · refine mul_eq_zero_of_right _ (by_contra fun z => z ?_)
        obtain ⟨r, rfl⟩ : ∃ r, (e r).1 = i := ⟨e.symm ⟨i, c, IsMultiplicativeSpectrumPoint.matrix_linear_eq_lem_120 (U := Λ) b.2 G.linear_recurrence_eq_lem_362 (fun _ s _ t => by
          rwa [Set.mem_singleton_iff.1 t, add_zero]) i z⟩, by simp⟩
        rw [v, t, Pi.zero_apply, mul_zero]
      · exact zero_mul _
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_ne_of_mvpoly_poly_lem (I := I) F (L := ((of fun i j => a.A i (e j).1).map x)ᵀ)
    (by rw [det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact he.map x) fun N u z t i => by
      obtain ⟨-, E, e1, e2⟩ := o.sum_mem_of_ideal_lem_8 hp h (finrankDef_12 _ z) (k (o.combinatoricsGraphDef_36.polynomial_rings_eq_lem_72 (IsPolynomialRingsExistsPred10 hp h) x u) z) (𝔟 := I ^ (N + 1)) le_rfl
        (o.combinatoricsGraphDef_36.core_arithmetic_eq_lem_3942 _ _ z o.dt) fun i j r s => by
          rw [pow_succ']; exact Ideal.mul_mem_mul s (Ideal.mul_mem_right _ _ (t i))
      have := hF (u + z) i
      rw [(o.combinatoricsGraphDef_36.IsAbsPropPred42 o.dt z).2, ← mulVec_mulVec, e2, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, hF, Pi.smul_apply,
        smul_eq_mul, ← mul_add] at this
      rw [Pi.sub_apply, Pi.sub_apply, ← h.2.1.1 this, add_sub_cancel_left, add_mulVec, Pi.add_apply, add_sub_right_comm,
        ideal_sum_le_lem_4, sum_mulVec, Finset.sum_apply, show (((of fun i j => a.A i (e j).1).map x)ᵀ *ᵥ z) i = ∑ r, x (a.A r (e i).1) * z r from rfl,
        ← Finset.sum_sub_distrib]
      refine add_mem (sum_mem fun r _ => ?_) (mv _ _ _ _ fun r => Ideal.mul_mem_right _ _ (e1 _ r))
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm _ (z r), ← mul_sub, pow_succ]
      refine Ideal.mul_mem_mul (t r) ?_
      rw [← matrix_sum_eq_lem_132, eq_add_of_sub_eq (rfl : o.combinatoricsGraphDef_36.Y (IsPolynomialRingsExistsPred10 hp h) x u *ᵥ (G.h + π • Z) - G.h = _), mulVec_add, L.matrix_eq_lem_1910 _ G.h,
        G.linear_recurrence_eq_lem_392, PolynomialRingsNs1498, Pi.add_apply, Pi.neg_apply, mulVec_diagonal, (e i).2.1, add_sub_assoc]
      exact add_mem (mv _ _ _ _ fun s => I.mul_mem_left _ (h_step_hyp_9458 (d u s)))
        (by simpa using h_step_hyp_9458 (Ideal.mem_span_singleton.1 (finrankDef_12 x u (a.A r (e i).1))))
  refine ⟨_, ⟨finrankDef_12 x u, _, k x u, (q u).2 u1⟩, fun x' ⟨mvpoly_poly_eq_lem_1986, Y, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ => ?_⟩
  obtain ⟨v, -, rfl, polynomial_rings_exists_lem_690⟩ := o.artin_galois_eq_lem_4406 hp h mvpoly_poly_eq_lem_1986
  rw [core_arithmetic_eq_lem_20322 v ((q v).1 ((polynomial_rings_exists_lem_690 _).1 polynomial_rings_eq_lem_4406 ▸ polynomial_rings_eq_lem_3516))]
theorem artinGaloisDef_1108 : CoreArithmeticNs1694 := fun _ _ H s => (IsMatrixLinearPropPred s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.sumDef_80.elim fun e he => (matrix_linear_eq_lem_3778 ok).matrix_linear_prop_lem_1354 hp h G e he x, fun _ => G.matrix_linear_exists_of_ideal_lem_2 h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩

end PureShimura.SchemesCurvesNs588
