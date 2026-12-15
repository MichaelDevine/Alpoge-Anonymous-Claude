import Proofs.MatrixLinear.SchemesCurvesNs592TensorLiouvilleLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open MatrixLinearNs1452 (G PolynomialRingsNs1658 MatrixLinearNs2206)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : CoreArithmeticNs1920 n A}
variable {m : ℕ} {R : Type} [CommRing R] {φ : A →+* A} {u u' : CoreArithmeticNs1920 n A}

theorem core_arithmetic_prop_lem_1544 {a : CoreArithmeticNs812 n m R} {ψ : B →+* B} {x : R →+* A} (h : CoreArithmeticNs2796 p H a φ x g) (f : A →+* B) (e : f.comp φ = ψ.comp f) :
    CoreArithmeticNs2796 p H a ψ (f.comp x) (g.map f) := by
  obtain ⟨Y, ⟨h1, q, h2, h3⟩, rfl⟩ := h
  rw [CoreArithmeticNs2796, ← RingHom.comp_assoc x f ψ, ← e]
  refine ⟨Y.map f, ⟨fun r => Set.mem_of_eq_of_mem (map_sub f _ _).symm (pm f (h1 r)), fun J => f (q J), fun J => by simpa using congrArg f (h2 J),
    fun k => (h3 k).mono fun N h i j => ?_⟩, Matrix.map_mul⟩
  simpa [Matrix.sum_apply] using MatrixLinearNs1352.matrix_linear_mem_of_ideal_lem_2 (pm f) (h i j)
theorem det_eq_lem_66 (d : IsUnit u.det) (e : g * u = g' * u) : g = g' := ((isUnit_iff_isUnit_det _).2 d).mul_right_cancel e
theorem matrix_exists_lem_280 (d : MatrixLinearRingNs4 A) (x : IsPolynomialRingsEqPred490 n A) : (ad H.L A x).map d = ad H.L A (d ∘ x) := Matrix.ext fun i j => by
  simp [matrix_sum_eq_lem_22, mul_comm]
theorem deriv_log_eq_lem_2 (γ : MatrixLinearNs2206 H A) (a : MatrixLinearNs34 H.L g) (d : MatrixLinearRingNs4 A) : ∃ y, g⁻¹ * g.map d = ad H.L A y := γ.toArtinGaloisNs636.tot_deg_ne_zero_lem_2 fun i => by
  have v := det_eq_of_matrix_lem_126 (core_arithmetic_iff_lem_800.2 a)
  have z : d ∘ (Pi.single i 1 : IsPolynomialRingsEqPred490 n A) = 0 := funext fun j => by by_cases e : j = i <;> simp [e]
  have y : d ∘ (g *ᵥ Pi.single i 1) = g.map d *ᵥ Pi.single i 1 := funext fun j => by simp
  have := congrArg (·.map d) (a.2 (Pi.single i 1))
  simp only [combinatorics_graph_prop_of_mvpoly_poly_lem_126, matrix_exists_lem_280, z, y, L.sum_eq_zero_lem_176, mul_zero, add_zero] at this
  rw [← mulVec_mulVec, L.MatrixLinearNs2814.matrix_linear_eq_lem_11628 (linear_recurrence_eq_lem_872 (core_arithmetic_iff_lem_800.2 a)).1.2 (nonsing_inv_mul _ v), mul_assoc, mul_assoc, this,
    L.MatrixLinearNs2814.matrix_linear_eq_lem_11628 a.2 (mul_nonsing_inv _ v), mul_add, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ v, add_sub_cancel_right]
theorem expDef_2 (γ : MatrixLinearNs2206 H A) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {b : CoreArithmeticNs812 n m A} (o : b.ConvexMeasureSitesNs2 p H μ ⊤)
    (ch : ∀ (x : A →+* A) (d : MatrixLinearRingNs4 A) f, d (x f) = ∑ i, x (b.d i f) * d (x (b.t i))) (a : MatrixLinearNs34 H.L g) (f : CoreArithmeticNs3732 H μ g)
    (wn : coreArithmeticDef_382 p H μ ⊤ g') (e : ConvexMeasureCellNs6 b.φ b.G g' g) : ∃ A', CoreArithmeticNs812.ConvexMeasureSitesNs2 p H μ ⊤ ⟨b.t, b.d, A', b.φ, g'⟩ ∧
      ∀ (x : A →+* A) d, IsSumEqPred30 H b ⟨b.t, b.d, A', b.φ, g'⟩ d x x (g.map x) := by
  have v := det_eq_of_matrix_lem_126 (core_arithmetic_iff_lem_800.2 a)
  choose y hy using fun i => deriv_log_eq_lem_2 γ a (b.d i)
  have E : ∀ i, g.map (b.d i) + g * ad H.L A (b.A i) = ad H.L A (g *ᵥ (y i + b.A i)) * g := fun i => by
    rw [← a.2, L.matrix_linear_eq_lem_7480, ← hy, mul_add, mul_nonsing_inv_cancel_left _ _ v]
  have coreArithmeticDef_1042 : ∀ (x : A →+* A) d, IsSumEqPred30 H b ⟨b.t, b.d, fun i => g *ᵥ (y i + b.A i), b.φ, g'⟩ d x x (g.map x) := fun x d => by
    have : (g.map x).map d = ∑ j, d (x (b.t j)) • (g.map (b.d j)).map x := Matrix.ext fun r s => by
      rw [Matrix.sum_apply]; exact (ch x d _).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    rw [IsSumEqPred30, this, L.sum_mem_lem_2116, L.sum_mem_lem_2116, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (·.map x) (E j)
    simp only [Matrix.map_add _ (map_add x), Matrix.map_mul, ← matrix_sum_eq_lem_132] at this
    rw [L.matrix_linear_eq_zero_lem_1314, L.matrix_linear_eq_zero_lem_1314, mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact congrArg _ this
  refine ⟨fun i => g *ᵥ (y i + b.A i), ⟨o.pad, o.measurableDef_2, o.dt, fun _ _ _ => trivial, fun i j => congrFun (sub_eq_zero.1 (γ.toArtinGaloisNs636.inj
    (y := b.d i ∘ (g *ᵥ (y j + b.A j)) - b.d j ∘ (g *ᵥ (y i + b.A i)) - _) ?_)), ?_, fun i => det_eq_lem_66 v ?_, wn⟩, coreArithmeticDef_1042⟩
  · rw [L.matrix_linear_eq_lem_7996, L.matrix_linear_eq_lem_7996, L.matrix_linear_eq_lem_4996, ← matrix_exists_lem_280, ← matrix_exists_lem_280, sub_eq_zero]
    refine det_eq_lem_66 v (mvpolyPolyIdealDef_48 (fun x => sub_eq_zero.1 ((Derivation.commutator_apply x).symm.trans ((ch (.id A) _ x).trans
      (Finset.sum_eq_zero fun r _ => ?_)))) (E i) (E j) ?_)
    · simp [Derivation.commutator_apply, o.dt, apply_ite (b.d i), apply_ite (b.d j)]
    · rw [matrix_exists_lem_280, matrix_exists_lem_280, ← L.matrix_linear_eq_lem_4996, ← L.matrix_linear_eq_lem_7996]; exact congrArg _ (funext (o.polynomial_rings_eq_of_inj_lem_26 i j))
  · obtain ⟨ε, hε⟩ := o.sumDef_80
    have matrix_linear_le_lem_2338 : ∀ (x : IsPolynomialRingsEqPred490 n A) j, ∑ r, g (ε j) (ε r) * x (ε r) = ∑ s, g (ε j) s * x s := fun x j =>
      Fintype.sum_of_injective (fun r => (ε r).1) (Subtype.val_injective.comp ε.injective) _ _ (fun s z => by
        rw [f _ s ((ε j).2.1.trans_lt (lt_of_le_of_ne (abs_le.1 (w s)).1 fun t =>
          z ⟨ε.symm ⟨s, t.symm, trivial⟩, by simp⟩)), zero_mul]) fun _ => rfl
    have : (of fun i j => (g *ᵥ (y i + b.A i)) (ε j).1) = (of fun i j => b.A i (ε j).1) * (of fun i j => g (ε i) (ε j))ᵀ :=
      Matrix.ext fun i j => (matrix_linear_le_lem_2338 _ j).symm.trans (Finset.sum_congr rfl fun r _ => by
        have artinGaloisDef_1116 : ad H.L A (y i) ∈ PolynomialRingsNs1658 H A (nat_deg_exists_lem_2 μ) := by
          rw [← hy]
          exact core_arithmetic_iff_lem_672.2 (matrix_linear_iff_of_matrix_lem_60.1 (matrix_linear_le_lem_816 (det_eq_lem f v) fun r s z => (congrArg (b.d i) (f r s z)).trans (map_zero _)))
        rw [Pi.add_apply, γ.toArtinGaloisNs636.coreArithmeticDef_100 artinGaloisDef_1116 (i := ε r) fun z => absurd (le_of_le_of_eq z (ε r).2.1 : (0 : ℤ) ≤ -1) (by omega), zero_add]
        exact mul_comm _ _)
    refine ⟨ε, (congrArg (fun M => IsUnit (det M)) this).mpr ?_⟩
    rw [det_mul, det_transpose]
    refine hε.mul (isUnit_det_of_right_inverse (B := of fun i j => g⁻¹ (ε i) (ε j))
      (Matrix.ext fun i j => (matrix_linear_le_lem_2338 (g⁻¹ · (ε j)) i).trans ((congrFun₂ (mul_nonsing_inv g v) _ _).trans ?_)))
    simp [one_apply, Subtype.val_inj]
  · show (g'.map (b.d i) + g' * ad H.L A (g *ᵥ (y i + b.A i))) * g = _ * g' * g
    rw [← schemes_curves_eq_of_matrix_lem_26 (E i), mul_assoc _ g' g, show g' * g = _ from e, schemes_curves_eq_of_matrix_lem_26 (o.flat i), ← mul_assoc]
    exact congrArg (· * b.G) (coreArithmeticDef_1042 b.φ (b.d i))

theorem matrix_eq_zero_lem_106 (a : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) g) : coeffDef_30 p H μ A * g = g * coeffDef_30 p H μ A := Matrix.ext fun i j => by
  rw [coeffDef_30, diagonal_mul, mul_diagonal, mul_comm]
  by_cases z : g i j = 0
  · rw [z, zero_mul, zero_mul]
  · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (core_arithmetic_iff_lem_902.1 (a.2 i j z)))]
theorem core_arithmetic_eq_lem_18588 (a : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) g) : CoreArithmeticNs3732 H μ g := matrix_linear_iff_of_matrix_lem_60.2 fun i j z => (core_arithmetic_iff_lem_902.1 (a.2 i j z)).ge
theorem abs_le_lem_1308 : CoreArithmeticNs3732 H μ (coeffDef_30 p H μ A) := matrix_linear_iff_of_matrix_lem_60.2 (linear_recurrence_eq_lem_772 (zero_mem _) _)
theorem core_arithmetic_prop_of_abs_lem_28 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (P : MatrixLinearNs1720 p A) (a : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) u) (a' : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) u') (f : CoreArithmeticNs3732 H μ g)
    (e : ConvexMeasureCellNs6 φ (coeffDef_30 p H μ A * u) (coeffDef_30 p H μ A * u') g) : IsMultiplicativeSpectrumPoint H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) g := by
  have e' : coeffDef_30 p H μ A * g = u'⁻¹ * (g.map φ * u) * coeffDef_30 p H μ A := by
    rw [mul_assoc, mul_assoc, ← matrix_eq_zero_lem_106 a, ← e, matrix_eq_zero_lem_106 a', mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 a')]
  have : ∀ N, g.map (mk (span {(p : A) ^ N})) ∈ PolynomialRingsNs1658 H _ (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) := fun N => by
    induction N with
    | zero => exact fun _ _ _ => Ideal.Quotient.eq_zero_iff_mem.2 (by simp)
    | succ N ih =>
      have x : (u'⁻¹ * (g.map φ * u)).map (mk (span {(p : A) ^ N})) ∈ PolynomialRingsNs1658 H _ (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        refine MatrixLinearNs1452.matrix_abs_lt_lem_56 (core_arithmetic_iff_lem_672.2 (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_872 a') _).2) (MatrixLinearNs1452.matrix_abs_lt_lem_56 (S := MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) (fun i j z => ?_) (core_arithmetic_iff_lem_672.2 (polynomial_rings_prop_lem_392 a _).2)
          fun _ x _ => add_mem x) fun _ x _ => add_mem x
        exact Ideal.Quotient.eq_zero_iff_dvd _ _ |>.2 (by simpa using map_dvd φ ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (ih i j z)))
      refine fun i j z => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 ?_
      rcases lt_or_gt_of_ne fun t : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ => z (core_arithmetic_iff_lem_902.2 (by rw [sub_dotProduct, t, sub_self])) with t | t
      · rw [f i j t]; exact dvd_zero _
      obtain ⟨s, hs⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (x i j z)
      obtain ⟨r, hr⟩ : ∃ r, (1 - H.wt j ⬝ᵥ μ).toNat = (1 - H.wt i ⬝ᵥ μ).toNat + r + 1 :=
        Nat.exists_eq_add_of_lt (by have := (abs_le.1 (w i)).2; omega)
      have := congrFun₂ e' i j
      rw [coeffDef_30, diagonal_mul, mul_diagonal, hs, hr] at this
      exact ⟨s * p ^ r, (P.1.pow _).left (this.trans (by ring))⟩
  exact core_arithmetic_iff_lem_672.1 fun i j z => mvpoly_poly_lin_indep_le_lem P fun N => this N i j z
theorem ideal_prime_exists_lem_8 (P : MatrixLinearNs1720 p A) {M : Ideal A} (h : M.IsMaximal) : (p : A) ∈ M := Ideal.mem_sInf.1 (matrix_linear_eq_lem_128 P) ⟨bot_le, h⟩
theorem witt_subspace_eq_lem_2366 (hp : p.Prime) (hc : c < p) (κ : CoreArithmeticNs1482 H c) (σ : B →+* B) (Q : MatrixLinearNs1720 p B) (m : (polynomial_rings_eq_lem_4420 p B).IsMaximal) (j : B →+* A) (P : MatrixLinearNs1720 p A)
    (q : (polynomial_rings_eq_lem_4420 p A).IsPrime) (a : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) g) (o : IsSchemesCurvesMemPred4 H g) {z : CoreArithmeticNs1920 n ℤ} (e : LinearRecurrenceNatNs8 p (k + 1) g (z.map (Int.castRingHom A))) :
    ∃ g' ∈ PolynomialRingsNs1530 H μ σ, LinearRecurrenceNatNs8 p (k + 1) g (g'.map j) := by
  obtain ⟨P₀, s⟩ := schemes_curves_dvd_lem_20 σ Q.1 Q.2
  have γ := (κ.submoduleZmodDef_2 _ (core_arithmetic_eq_of_prime_lem_112 hp hc (matrix_linear_eq_lem_128 P₀))).1
  let τ := j.comp (σ.eqLocus (.id B)).subtype
  have matrixMatrixDef_208 : (z.map (Int.castRingHom _)).map τ = z.map (Int.castRingHom A) := Matrix.ext fun _ _ => map_intCast τ _
  obtain ⟨x, b, e'⟩ := core_arithmetic_exists_lem_868 (Λ := MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) (k := k) (g := z.map (Int.castRingHom _)) γ P₀ ((det_iff_lem_16 (γ.map (mk _))).1 fun t => by
    have := (det_iff_lem_16 ((γ.map τ).map (mk _))).2 (polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 e ▸ polynomial_rings_prop_lem_392 a _) t
    rw [matrix_abs_iff_lem, ← matrixMatrixDef_208, matrix_abs_iff_lem] at this
    rw [matrix_abs_iff_lem]
    exact Matrix.ext fun r r' => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (s _ _ (schemes_curves_dvd_lem (f := j) m q.ne_top P.1 _ _
      ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (congrFun₂ this r r')))))
  have e2 : LinearRecurrenceNatNs8 p (k + 1) g (x.map τ) := polynomial_rings_eq_lem_6474 e (matrixMatrixDef_208 ▸ polynomial_rings_eq_lem_6320 (sum_eq_of_matrix_lem_222 e' τ))
  have : IsLocalRing B := .of_unique_max_ideal ⟨_, m, fun M h =>
    (m.eq_of_le h.ne_top ((Ideal.span_singleton_le_iff_mem _).2 (ideal_prime_exists_lem_8 Q h))).symm⟩
  have v := core_arithmetic_eq_of_prime_lem_112 hp hc (matrix_linear_eq_lem_128 Q)
  obtain ⟨F, _, _, f, hf⟩ := artin_galois_eq_of_prime_lem_122 _ q
  have b' := polynomial_rings_prop_lem_392 b (σ.eqLocus (.id B)).subtype
  refine ⟨_, ⟨core_arithmetic_eq_of_matrix_lem_476 (κ.submoduleZmodDef_2 B v).1 (κ.submoduleZmodDef_2 B v).2 (κ.loc B v _ b'.1 F (f.comp j) ?_) b', Matrix.ext fun r r' => (x r r').2⟩, e2⟩
  have := o.2 F f
  rwa [matrix_eq_zero_lem_114 e2 ((map_natCast f p).symm.trans (hf.ge (Ideal.mem_span_singleton_self _)))] at this
theorem finrank_submodule_matrix_exists_lem (hp : p.Prime) (hc : c < p) (κ : CoreArithmeticNs1482 H c) (P : MatrixLinearNs1720 p A) (a : MatrixLinearNs34 H.L g) {ε : Fin m → A}
    (o : CompleteOrthogonalIdempotents ε) (q : ∀ i, (span {(p : A), 1 - ε i}).IsPrime) : ∃ η : A, η * η = η ∧
      ∀ (F : Type) [Field F] (f : A →+* F), (f η ≠ 0 → g.map f ∈ G H ⊤ ⊤) ∧ ((p : F) = 0 → g.map f ∈ G H ⊤ ⊤ → f η ≠ 0) := by
  classical
  have v := core_arithmetic_eq_of_prime_lem_112 hp hc (matrix_linear_eq_lem_128 P)
  let s := Finset.univ.filter fun i => ∃ (F : Type) (_ : Field F) (f : A →+* F), (p : F) = 0 ∧ f (ε i) ≠ 0 ∧ g.map f ∈ G H ⊤ ⊤
  have t : ∀ {F : Type} [Field F] (f : A →+* F) {i}, f (ε i) ≠ 0 → f (1 - ε i) = 0 := fun f i z =>
    (mul_eq_zero.1 (by rw [← map_mul, (o.idem i).mul_one_sub_self, map_zero])).resolve_left z
  have t' : ∀ {F : Type} [Field F] (f : A →+* F) {i}, f p = 0 → f (1 - ε i) = 0 → span {(p : A), 1 - ε i} ≤ RingHom.ker f :=
    fun f i x y => Ideal.span_le.2 (Set.pair_subset x y)
  refine ⟨∑ i ∈ s, ε i, o.isIdempotentElem_sum, fun F _ f => ⟨fun z => ?_, fun z h e => ?_⟩⟩
  · obtain ⟨i, hi, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum f ε s ▸ z)
    obtain ⟨F₀, _, f₀, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_isPrime f).ne_top
    obtain ⟨F₁, _, _, f₁, rfl⟩ := artin_galois_eq_of_prime_lem_122 M hM.isPrime
    exact κ.mvpoly_poly_ideal_eq_zero_lem_18 v a (RingHom.ker_isPrime f) le (fun _ => id)
      (κ.mvpoly_poly_ideal_eq_zero_lem_18 v a (q i) (t' f₀ ((map_natCast f₀ p).trans x1) (t f₀ core_arithmetic_le_lem_5742)) (t' f₁ (ideal_prime_exists_lem_8 P hM) (le (t f z))) core_arithmetic_le_lem_5916)
  · obtain ⟨i, -, x⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => f (ε i))
      (by rw [← map_sum, o.complete, map_one]; exact one_ne_zero)
    exact x (by rw [← o.mul_sum_of_mem (s := s) (Finset.mem_filter.2 ⟨Finset.mem_univ i, F, _, f, z, x, h⟩), map_mul, e, mul_zero])

end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
