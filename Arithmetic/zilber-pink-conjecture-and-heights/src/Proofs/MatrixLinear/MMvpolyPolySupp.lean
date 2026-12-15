import Proofs.WittSubspace.MMatrixLinearExists
import Proofs.MatrixLinear.AMatrixLinearEventually
import Proofs.MatrixLinear.LMatrixLinearMem
import Proofs.ArtinGalois.ArtinGaloisNs1064NormEq392

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs880.M
open Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.Z.ConvexMeasureSitesNs Filter Topology
open MvPolynomial (eval X aeval aeval_X pderiv)
open NormedSpace (exp)
open Complex (ofReal)
variable {n : ℕ} {D : PolynomialRingsNs280} {Q : MvPolynomial (Fin D.n) ℚ}

lemma mvpoly_poly_supp_le_lem_98 {σ A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B] (f : A →+* B) (x : σ → A) (Q : MvPolynomial σ ℚ) :
    f (aeval x Q) = aeval (f ∘ x) Q := MvPolynomial.comp_aeval_apply x f.toRatAlgHom Q
lemma mvpoly_poly_eq_lem_2388 {F A : Type} [CommRing F] [CommRing A] (f : F →+* A) (g : CoreArithmeticNs1920 n F) (x : IsPolynomialRingsEqPred490 n A) :
    MvPolynomial.eval₂Hom f x ∘ (g.map MvPolynomial.C *ᵥ X) = g.map f *ᵥ x := funext fun i => by simp [mulVec, dotProduct]
lemma mvpoly_poly_eq_lem_578 {F : Type} [Field F] [CharZero F] {g : CoreArithmeticNs1920 D.n F} (h : ∀ Q, MatrixLinearNs92 D Q → ∀ x, aeval (g *ᵥ x) Q = aeval x Q) : IsCoreArithmeticIffPred42 D g := by
  intro Q i A _ _ f x
  have k : ∀ {A : Type} [CommRing A] [Algebra ℚ A] (f : F →+* A) (x : IsPolynomialRingsEqPred490 D.n A), MvPolynomial.eval₂Hom f x
      (aeval (g.map MvPolynomial.C *ᵥ X) Q - aeval X Q) = aeval (g.map f *ᵥ x) Q - aeval x Q := fun f x => by
    rw [map_sub, mvpoly_poly_supp_le_lem_98, mvpoly_poly_supp_le_lem_98, mvpoly_poly_eq_lem_2388]
    exact congrArg (_ - aeval · Q) (funext (MvPolynomial.eval₂Hom_X' f x))
  rw [← sub_eq_zero, ← k, MvPolynomial.funext (q := 0) fun x => (k (RingHom.id F) x).trans (sub_eq_zero.2 (h Q i x)), map_zero]
lemma matrix_linear_prop_lem_1294 {F : Type} [Field F] [CharZero F] {g : CoreArithmeticNs1920 D.n F} (j : F →+* ℂ) (h : ∀ Q, MatrixLinearNs92 D Q → ∀ x, aeval (g.map j *ᵥ x) Q = aeval x Q) :
    IsCoreArithmeticIffPred42 D g := mvpoly_poly_eq_lem_578 fun Q i x => j.injective (by rw [mvpoly_poly_supp_le_lem_98, mvpoly_poly_supp_le_lem_98, sum_eq_lem_322]; exact h Q i _)
lemma sum_prod_eq_lem_184 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (i : Fin n) : f ∘ Pi.single i 1 = Pi.single i 1 :=
  funext fun k => by simp [Pi.single_apply, apply_ite f]
lemma artin_galois_eq_lem_9362 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {g : CoreArithmeticNs1920 D.n R} (h : MatrixLinearNs2814 D.L g) : MatrixLinearNs2814 D.L (g.map f) := fun x => by
  have k : ∀ i, g.map f * ad D.L R' (Pi.single i 1) = ad D.L R' (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg f.mapMatrix (h (Pi.single i 1))
    rwa [map_mul, map_mul, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, sum_eq_lem_322, sum_prod_eq_lem_184] at this
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, k]
lemma has_deriv_deriv_eq_of_mvpoly_poly_lem_2 {σ : Type} [Fintype σ] {u : ℂ → σ → ℂ} {u' : σ → ℂ} {t : ℂ} (h : ∀ o, HasDerivAt (u · o) (u' o) t)
    (Q : MvPolynomial σ ℚ) : HasDerivAt (fun z => aeval (u z) Q) (∑ o, aeval (u t) (pderiv o Q) * u' o) t := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t (a : ℂ)
  | add P Q a b => simpa [add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, aeval_X]
    convert a.fun_mul (h i) using 1
    rw [add_comm, mul_comm _ (u t i)]
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, mul_assoc, apply_ite (aeval (u t))]
lemma has_deriv_eq_lem_90 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ 𝔸] (δ : 𝔸) (Φ : 𝔸 →ₗ[ℂ] ℂ) (t : ℂ) :
    HasDerivAt (fun t : ℂ => Φ (exp (t • δ))) (Φ (δ * exp (t • δ))) t :=
  Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)
variable (D) in
def CoreArithmeticNs2402 (φ : IsPolynomialRingsEqPred490 D.n ℂ → ℂ) : Prop := ∀ x v, φ (exp (ad D.L ℂ x) *ᵥ v) = φ v
open scoped Matrix.Norms.Operator in
lemma cont_has_deriv_mem_of_compact_lem (h : MatrixLinearNs92 D Q) : CoreArithmeticNs2402 D (aeval · Q) := fun x v => by
  have k : ∀ v, ∑ i, aeval v (pderiv i Q) * (ad D.L ℂ x *ᵥ v) i = 0 := fun v => by
    have k : ∀ j, ∑ i, aeval v (pderiv i Q) * (ad D.L ℂ (Pi.single j 1) *ᵥ v) i = 0 := fun j => by
      have := congrArg (aeval v) (h (Pi.single j 1))
      rw [← sum_prod_eq_lem_184 (algebraMap ℚ ℂ), ← matrix_sum_eq_lem_132]
      simpa [mulVec, dotProduct] using this
    rw [pi_eq_sum_univ' x]
    simp only [sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm _ (x _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, k, mul_zero, Finset.sum_const_zero]
  have d1 : ∀ (t : ℂ) i, HasDerivAt (fun t : ℂ => (exp (t • ad D.L ℂ x) *ᵥ v) i) (((ad D.L ℂ x * exp (t • ad D.L ℂ x)) *ᵥ v) i) t :=
    fun t i => has_deriv_eq_lem_90 (ad D.L ℂ x) (LinearMap.proj i ∘ₗ (mulVecBilin ℂ ℂ).flip v) t
  simp only [← mulVec_mulVec] at d1
  have d : ∀ t : ℂ, HasDerivAt (fun t : ℂ => aeval (exp (t • ad D.L ℂ x) *ᵥ v) Q) 0 t := fun t =>
    (has_deriv_deriv_eq_of_mvpoly_poly_lem_2 (u := fun t => exp (t • ad D.L ℂ x) *ᵥ v) (d1 t) Q).congr_deriv (k _)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
lemma CoreArithmeticNs2402.comp {φ} (h : CoreArithmeticNs2402 D φ) {g : CoreArithmeticNs1920 D.n ℂ} (u : IsUnit g) (a : MatrixLinearNs2814 D.L g) : CoreArithmeticNs2402 D fun v => φ (g *ᵥ v) := fun x v => by
  have d := (isUnit_iff_isUnit_det g).1 u
  have := h (g *ᵥ x) (g *ᵥ v)
  rwa [a.matrix_linear_eq_lem_11628 (mul_nonsing_inv g d), Matrix.exp_conj _ _ u, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ d, ← mulVec_mulVec] at this
lemma CoreArithmeticNs2402.linear_recurrence_eq_of_computable_lem {φ} (h : CoreArithmeticNs2402 D φ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (v) : φ ((exp (ad D.L ℝ x)).map ofReal *ᵥ v) = φ v := by rw [N.MatrixLinearNs1484.cont_matrix_eq_lem_16, ← matrix_eq_lem_400, h]
lemma ncard_abs_eventually_lem {k k' : CoreArithmeticNs1920 n ℝ} (e : k * k' = 1) {B : ℝ} (b : ∀ i r s, |(k ^ i) r s| ≤ B ∧ |(k' ^ i) r s| ≤ B) {O : Set (CoreArithmeticNs1920 n ℝ)}
    (o : O ∈ 𝓝 1) : ∃ m, 0 < m ∧ k ^ m ∈ O := by
  have c := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -B) (b := B)
  obtain ⟨a, -, φ, m, t⟩ := (c.prod c).tendsto_subseq (x := fun i => (fun r s => (k ^ i) r s, fun r s => (k' ^ i) r s)) fun i =>
    ⟨fun r _ s _ => abs_le.1 (b i r s).1, fun r _ s _ => abs_le.1 (b i r s).2⟩
  have t1 : Tendsto (fun i => k ^ φ i) atTop (𝓝 (of a.1)) := t.fst_nhds
  have t2 : Tendsto (fun i => k' ^ φ i) atTop (𝓝 (of a.2)) := t.snd_nhds
  have q : ∀ i, k ^ i * k' ^ i = 1 := fun i => pow_mul_pow_eq_one i e
  rw [tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (t1.mul t2) (.of_forall fun i => (q _).symm)] at o
  obtain ⟨i, h⟩ := (((t1.comp (tendsto_add_atTop_nat 1)).mul t2).eventually o).exists
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (m i.lt_succ_self)
  refine ⟨d + 1, d.succ_pos, Set.mem_of_eq_of_mem ?_ h⟩
  rw [Function.comp_apply, show φ (i + 1) = d + 1 + φ i from hd.trans (by omega), pow_add k (d + 1), mul_assoc, q, mul_one]
lemma convex_measure_exists_lem_240 {g : CoreArithmeticNs1920 D.n ℝ} (r : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D g) : ∃ m, 0 < m ∧ ∀ φ, CoreArithmeticNs2402 D φ → ∀ v, φ (g.map ofReal ^ m *ᵥ v) = φ v := by
  obtain ⟨Y, -, e, -⟩ := CoreArithmeticNs3740.A.combinatorics_graph_exists_lem_98 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (r.2 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)
  obtain ⟨k, rk, linear_recurrence_eq_lem_476, rfl⟩ : ∃ k, CombinatoricsGraphNs1064.CoreArithmeticNs1730 D k ∧ k *ᵥ D.y₀ = D.y₀ ∧ g = exp (ad D.L ℝ Y) * k :=
    ⟨_, Z.PolynomialRingsNs1000.det_eq_lem_216 (det_mem_lem_16 D (-Y)) r, by
      rw [← mulVec_mulVec, e, mulVec_mulVec, matrix_linear_eq_lem_11984, mul_eq_one_comm.1 (core_arithmetic_eq_lem_19690 _), one_mulVec], by
      rw [← mul_assoc, matrix_linear_eq_lem_11984, core_arithmetic_eq_lem_19690, one_mul]⟩
  have p : ∀ i, N.MatrixLinearNs34 D (k ^ i) ∧ k ^ i *ᵥ D.y₀ = D.y₀ := fun i => by
    induction i with
    | zero => exact ⟨N.CoreArithmeticNs322.matrix_linear_eq_zero_lem_90, one_mulVec _⟩
    | succ i h => exact ⟨pow_succ k i ▸ N.CoreArithmeticNs322.matrix_linear_eq_lem_2506 h.1 rk.1, by rw [pow_succ, ← mulVec_mulVec, linear_recurrence_eq_lem_476, h.2]⟩
  obtain ⟨B, b⟩ := CombinatoricsGraphNs1064.P.core_arithmetic_le_lem_104 (D := D)
  obtain ⟨m, m0, h⟩ := ncard_abs_eventually_lem (mul_nonsing_inv k rk.1.1) (fun i r s => by
    have := b _ (p i).1 r s
    rwa [(p i).2, ← inv_pow'] at this) (CoreArithmeticNs3740.A.sum_ne_zero_of_abs_lem univ_mem)
  obtain ⟨x, -, h⟩ := h (p m).1
  have a := Z.PolynomialRingsNs1000.det_eq_lem_268 rk.1
  have q : ∀ i φ, CoreArithmeticNs2402 D φ → ∀ v, φ ((exp (ad D.L ℝ Y) * k).map ofReal ^ i *ᵥ v) = φ ((k ^ i).map ofReal *ᵥ v) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro φ f v
      rw [pow_succ', pow_succ', Z.PolynomialRingsNs1000.matrix_eq_lem_2484 k, ← mulVec_mulVec, ← mulVec_mulVec, ← ih _ (f.comp ((isUnit_iff_isUnit_det _).2 a.1) a.2)]
      generalize (exp (ad D.L ℝ Y) * k).map ofReal ^ i *ᵥ v = w
      rw [Z.PolynomialRingsNs1000.matrix_eq_lem_2484, ← mulVec_mulVec, f.linear_recurrence_eq_of_computable_lem]
  exact ⟨m, m0, fun φ f v => by rw [q m φ f, ← h, f.linear_recurrence_eq_of_computable_lem]⟩
lemma matrix_linear_eq_zero_of_mvpoly_poly_lem_34 {σ : Type} (d : ℕ) (w : MvPolynomial σ ℤ) (h : ¬ 3 ∣ d) (k : ∀ i, ∃ b, d ^ i • w = 3 ^ i • b) : w = 0 := by
  ext m
  obtain ⟨b, e⟩ := k (w.coeff m).natAbs
  replace e := (MvPolynomial.coeff_smul m _ w).symm.trans ((congrArg (·.coeff m) e).trans (MvPolynomial.coeff_smul m _ b))
  rw [nsmul_eq_mul, nsmul_eq_mul] at e
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((Nat.isCoprime_iff_coprime.2 ((Nat.prime_three.coprime_iff_not_dvd.2 h).pow _
    _)).dvd_of_dvd_mul_left ⟨_, e⟩) (by rw [Int.natAbs_natCast]; exact Nat.lt_pow_self (by norm_num))
lemma core_arithmetic_exists_lem_600 {Λ : Type} [AddCommGroup Λ] (s : ∀ (d : ℕ) (w : Λ), ¬ 3 ∣ d → (∀ i, ∃ b, d ^ i • w = 3 ^ i • b) → w = 0)
    (t : ∀ w : Λ, 3 • w = 0 → w = 0) (P : Λ) (m : ℕ) :
    0 < m → ∀ N T : AddMonoid.End Λ, T = 1 + 3 • N → (T ^ m) P = P → 3 • N P = 0 := by
  have key : ∀ (d : ℕ) (S : AddMonoid.End Λ) w, ¬ 3 ∣ d → (d : AddMonoid.End Λ) w + 3 • S w = 0 → w = 0 := fun d S w h e =>
    s d w h fun i => ⟨((-S) ^ i) w, by
      rw [AddMonoid.End.natCast_apply] at e
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', mul_smul, ih, smul_comm, ← map_nsmul _ d, eq_neg_of_add_eq_zero_left e, ← smul_neg, map_nsmul, ← mul_smul]
        rfl⟩
  induction m using Nat.strong_induction_on with | _ m ih =>
  rintro m0 N _ rfl h
  by_cases c : 3 ∣ m
  · obtain ⟨e, rfl⟩ := c
    rw [pow_mul] at h
    exact key 1 (N + N * N) _ (by norm_num) (t _ (ih e (by omega) (by omega) (((1 : ℕ) + 3 • (N + N * N)) * 3 • N) _
      (by rw [Nat.cast_one]; noncomm_ring) h))
  obtain ⟨S, e⟩ : ∃ S, (1 + 3 • N) ^ m = 1 + (m + 3 • S) * 3 • N := by
    clear ih m0 h c
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih => exact ih.elim fun S e => ⟨S + N * (m + 3 • S), by rw [pow_succ', e, Nat.cast_succ]; noncomm_ring⟩
  rw [e] at h
  exact key m S _ c (add_eq_left.1 h)
lemma mvpoly_poly_card_le_lem_2 {σ : Type} (Q : MvPolynomial σ ℚ) : ∃ (d : ℕ) (P : MvPolynomial σ ℤ), d ≠ 0 ∧ ∀ v : σ → ℂ, aeval v P = d * aeval v Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, .C a.num, a.den_ne_zero, fun v => by simp [Rat.cast_def, mul_div_cancel₀]⟩
  | add P Q a b =>
    obtain ⟨⟨d, P, d0, a⟩, e, Q, e0, b⟩ := a, b
    exact ⟨d * e, e * P + d * Q, mul_ne_zero d0 e0, fun v => by simp only [map_add, map_mul, map_natCast, a, b, Nat.cast_mul]; ring⟩
  | mul_X P i a =>
    obtain ⟨d, P, d0, a⟩ := a
    exact ⟨d, P * X i, d0, fun v => by simp only [map_mul, aeval_X, a, mul_assoc]⟩
lemma matrix_linear_eq_lem_12228 {γ : matrixLinearDef_768 D.n} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : IsCoreArithmeticIffPred42 D (CoreArithmeticNs3762.matrixMatrixDef_106 γ.1) := matrix_linear_prop_lem_1294 (Rat.castHom ℂ) fun Q i v => by
  obtain ⟨m, m0, h⟩ := convex_measure_exists_lem_240 (Z.PolynomialRingsNs1000.det_eq_lem_310 (((card_abs_eq_lem_4 D 3).1 γ).1 g).1)
  obtain ⟨d, P, d0, e⟩ := mvpoly_poly_card_le_lem_2 Q
  choose G hG using core_arithmetic_mem_lem_1012 g
  let T := aeval (R := ℤ) (γ.1.map MvPolynomial.C *ᵥ X : IsPolynomialRingsEqPred490 D.n (MvPolynomial (Fin D.n) ℤ))
  have t : ∀ P, ∃ P', T P = P + 3 • P' := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨0, by simp⟩
    | add P Q a b => obtain ⟨⟨P', a⟩, Q', b⟩ := a, b; exact ⟨P' + Q', by rw [map_add, a, b, smul_add]; abel⟩
    | mul_X P i a =>
      obtain ⟨P', a⟩ := a
      have : T (X i) = X i + 3 * ∑ j, .C (G i j) * X j := by
        simp only [T, aeval_X, mulVec, dotProduct, map_apply, fun j => sub_eq_iff_eq_add'.1 (hG i j)]
        simp [add_mul, Finset.sum_add_distrib, one_apply, Finset.mul_sum, mul_assoc]
      exact ⟨P' * T (X i) + P * ∑ j, .C (G i j) * X j, by rw [map_mul, a, add_mul, smul_mul_assoc, smul_add, this]; ring⟩
  choose N hN using t
  let N' : AddMonoid.End (MvPolynomial (Fin D.n) ℤ) := AddMonoidHom.mk' N fun a b => smul_right_injective _ three_ne_zero
    (add_left_cancel (a := a + b) ((hN _).symm.trans (by simp only [map_add, hN a, hN b, smul_add]; abel)))
  obtain ⟨T', hT⟩ : ∃ T' : AddMonoid.End (MvPolynomial (Fin D.n) ℤ), ∀ P, T' P = T P := ⟨T.toRingHom.toAddMonoidHom, fun _ => rfl⟩
  have k : ∀ v P, aeval v (T P) = aeval (artinGaloisDef_1108 ℂ γ *ᵥ v) P := fun v P =>
    (MvPolynomial.comp_aeval_apply _ (aeval v) P).trans (congrArg (aeval · P) (mvpoly_poly_eq_lem_2388 (algebraMap ℤ ℂ) _ v))
  have k' : ∀ (i : ℕ) v, aeval v ((T' ^ i) P) = aeval (artinGaloisDef_1108 ℂ γ ^ i *ᵥ v) P := fun i => by
    induction i with
    | zero => simp
    | succ i ih => exact fun v => by rw [pow_succ', pow_succ, ← mulVec_mulVec, ← ih, ← k, ← hT]; rfl
  have z : 3 • N P = 0 := core_arithmetic_exists_lem_600 matrix_linear_eq_zero_of_mvpoly_poly_lem_34 (fun w h => (smul_eq_zero.1 h).resolve_left three_ne_zero) P m m0 N' T'
    (AddMonoidHom.ext fun P => (hT P).trans (hN P)) (MvPolynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective
      (MvPolynomial.funext fun v => by
        rw [MvPolynomial.eval_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def, k', e, e,
          ← show (artinGaloisDef_1108 ℝ γ).map ofReal = artinGaloisDef_1108 ℂ γ from Matrix.ext fun _ _ => Complex.ofReal_intCast _]
        exact congrArg _ (h _ (cont_has_deriv_mem_of_compact_lem i) v)))
  have := k v P
  rw [hN, z, add_zero, e, e] at this
  rw [show (CoreArithmeticNs3762.matrixMatrixDef_106 γ.1).map (Rat.castHom ℂ) = artinGaloisDef_1108 ℂ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 d0) this).symm
lemma matrixDef_8 {T : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} {c : IsPolynomialRingsEqPred490 D.n ℝ} (m : c ∈ D.X) (t : c ∈ T) (h : ∀ y, y ∈ T ↔ ∀ x ∈ T, ad D.L ℝ x *ᵥ y = 0) :
    ∃ a ∈ T, ∀ v, ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ v = 0 → v ∈ T := by
  have cm : ∀ a ∈ T, ∀ b ∈ T, Commute (ad D.L ℝ a) (ad D.L ℝ b) := fun a p b q => sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, (h b).1 q a p, sum_eq_zero_lem_176])
  obtain ⟨a, p, mvpolyPolySumDef_62⟩ := (measure fun a => Module.finrank ℝ (LinearMap.ker (ad D.L ℝ a).mulVecLin)).wf.has_min T ⟨c, t⟩
  have sk : ∀ v, ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ v = 0 → ad D.L ℝ a *ᵥ v = 0 := fun v z => by_contra fun o =>
    ((matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 m)).dotProduct_mulVec_pos o).ne' (by
      rw [star_trivial, matrixMatrixDef_250, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, matrix_eq_lem_1636, mulVec_mulVec _ (ad D.L ℝ a), matrixDef_210,
        ((Commute.one_right _).add_right (((cm a p c t).pow_right 2).smul_right _)).eq, ← mulVec_mulVec, z]
      simp)
  refine ⟨a, p, fun v z => (h v).2 fun b q => ?_⟩
  let f := fun x => LinearMap.toContinuousLinearMap ((ad D.L ℝ x).mulVecLin ∘ₗ (LinearMap.range (ad D.L ℝ a).mulVecLin).subtype)
  have matrix_linear_le_lem_368 : Continuous fun s : ℝ => f a + s • f b := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨s, s1, s0⟩ := ((((matrix_linear_le_lem_368.tendsto' 0 (f a) ((congrArg (f a + ·) (zero_smul ℝ _)).trans (add_zero _))).eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds ((injective_iff_map_eq_zero _).2 (by
      rintro ⟨_, w, rfl⟩ k
      exact Subtype.ext (sk w k))))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have r := add_mem p (T.smul_mem s q)
  have e := Submodule.eq_of_le_of_finrank_le (S₁ := LinearMap.ker (ad D.L ℝ (a + s • b)).mulVecLin) (fun w k =>
    congrArg Subtype.val ((injective_iff_map_eq_zero _).1 s1 ⟨_, w, rfl⟩ (by
      change ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ w + s • ad D.L ℝ b *ᵥ ad D.L ℝ a *ᵥ w = 0
      rw [← smul_mulVec, ← add_mulVec, ← matrix_linear_eq_zero_lem_1314, ← matrix_linear_eq_lem_7480, mulVec_mulVec, (cm _ r a p).eq, ← mulVec_mulVec,
        show ad D.L ℝ (a + s • b) *ᵥ w = 0 from k, mulVec_zero]))) (not_lt.1 (mvpolyPolySumDef_62 _ r))
  have k : ad D.L ℝ (a + s • b) *ᵥ v = 0 := e.ge (sk v z)
  rw [matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, add_mulVec, sk v z, zero_add, smul_mulVec] at k
  exact (smul_eq_zero.1 k).resolve_left s0
lemma matrix_linear_le_lem_378 {𝔱 : MatrixLinearNs1520 D.n} {c : IsPolynomialRingsEqPred490 D.n ℝ} (A : D.ConvexMeasureNs1540 𝔱 c) (h : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) {g : CoreArithmeticNs1920 D.n ℂ} (u : IsUnit g)
    (a : MatrixLinearNs2814 D.L g) (f : ∀ t ∈ 𝔱, g *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 t) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 t)) (Q) (i : MatrixLinearNs92 D Q) (v : IsPolynomialRingsEqPred490 D.n ℂ) : aeval (g *ᵥ v) Q = aeval v Q := by
  have h' : ∀ y, y ∈ matrixLinearDef_666 𝔱 ↔ ∀ x ∈ matrixLinearDef_666 𝔱, ad D.L ℝ x *ᵥ y = 0 := fun y => by
    rw [← matrix_linear_iff_lem_1038, show D.cen 𝔱 = 𝔱 from Submodule.ext fun z => by simp only [matrix_linear_iff_lem_1120, h z, matrix_eq_lem_1910 z, neg_eq_zero]]
  obtain ⟨b, m, r⟩ := matrixDef_8 A.1 A.2.2 h'
  obtain ⟨π, hπ⟩ := (matrixLinearDef_666 𝔱).subtype.exists_leftInverse_of_injective (matrixLinearDef_666 𝔱).ker_subtype
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := matrix_linear_eq_lem_11066 (matrixDef_478 D.L ℝ) (LinearMap.toMatrix' ((matrixLinearDef_666 𝔱).subtype ∘ₗ π)) b
  simp only [LinearMap.toMatrix'_mulVec, ← matrix_linear_eq_lem_13338] at l1 sqrtNormIntegralDef
  have e := sqrtNormIntegralDef.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero _).2 fun w z => by
      replace z := (l1 w).symm.trans z
      have k := congrArg (ad D.L ℝ b *ᵥ ·) z
      simp only [mulVec_add, mulVec_zero] at k
      rw [show ad D.L ℝ b *ᵥ ((matrixLinearDef_666 𝔱).subtype ∘ₗ π) w = 0 from (h' _).1 (π w).2 b m, zero_add, matrix_eq_lem_1910 w, mulVec_neg, neg_eq_zero] at k
      rw [(h' b).1 m w (r w k), add_zero] at z
      exact (congrArg Subtype.val (LinearMap.congr_fun hπ ⟨w, r w k⟩)).symm.trans z)))
  have f' : ∀ t ∈ matrixLinearDef_666 𝔱, g *ᵥ mvpoly_poly_eq_lem_10 t = mvpoly_poly_eq_lem_10 t := fun t k => (submodule_iff_lem_198 (W := LinearMap.eqLocus (g.mulVecLin.restrictScalars ℝ ∘ₗ matrixLinearDef_406 _) (matrixLinearDef_406 _))).2 f k
  have o : ∀ᶠ w in map (fun v => exp (ad D.L ℝ v) *ᵥ (b + ((matrixLinearDef_666 𝔱).subtype ∘ₗ π) v)) (𝓝 0), aeval (g *ᵥ mvpoly_poly_eq_lem_10 w) Q = aeval (mvpoly_poly_eq_lem_10 w) Q :=
    eventually_map.2 (.of_forall fun w => by
      rw [matrix_linear_eq_of_matrix_lem_1158]
      exact (((cont_has_deriv_mem_of_compact_lem i).comp u a).linear_recurrence_eq_of_computable_lem _ _).trans ((congrArg (aeval · Q) (f' _ (add_mem m (π w).2))).trans ((cont_has_deriv_mem_of_compact_lem i).linear_recurrence_eq_of_computable_lem _ _).symm))
  rw [e] at o
  obtain ⟨z, ε, e0, o⟩ : ∃ z, ∃ ε > 0, ∀ w ∈ Metric.ball z ε, aeval (g *ᵥ mvpoly_poly_eq_lem_10 w) Q = aeval (mvpoly_poly_eq_lem_10 w) Q :=
    ⟨_, Metric.eventually_nhds_iff_ball.1 o⟩
  have k : ∀ x : IsPolynomialRingsEqPred490 D.n ℂ, eval x (aeval (g.map MvPolynomial.C *ᵥ X) Q - aeval X Q) = aeval (g *ᵥ x) Q - aeval x Q := fun x => by
    rw [map_sub, mvpoly_poly_supp_le_lem_98, mvpoly_poly_supp_le_lem_98]
    exact congrArg₂ (aeval · Q - aeval · Q) (mvpoly_poly_eq_lem_2388 (RingHom.id ℂ) g x) (funext MvPolynomial.eval_X)
  refine sub_eq_zero.1 ((k v).symm.trans ((congrArg (eval v) (MvPolynomial.funext_set (q := 0) (fun i => ofReal '' Metric.ball (z i) ε)
    (fun i => (infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ e0)).image Complex.ofReal_injective.injOn) fun x hx => ?_)).trans (map_zero _)))
  choose w abelianHeightsDef_260 complexAnalyticDef_38 using fun i => hx i trivial
  rw [k, ← show mvpoly_poly_eq_lem_10 w = x from funext complexAnalyticDef_38, o w ((dist_pi_lt_iff e0).2 abelianHeightsDef_260), sub_self, map_zero]

theorem convex_measure_eq_lem_138 (sum_iff_lem_44 : IsMatrixLinearEqPred1402) : IsLinearRecurrenceMemPred14 := fun D C p hp => ⟨fun _ => matrix_linear_eq_lem_12228, fun 𝔱 c A h => ⟨fun δ i f => matrix_linear_prop_lem_1294 (Rat.castHom ℂ) (matrix_linear_le_lem_378 A h
  (((isUnit_iff_isUnit_det δ).2 (det_mem_lem_28 i)).map (Rat.castHom ℂ).mapMatrix) (artin_galois_eq_lem_9362 _ i.2.2.1) fun t m =>
    (sum_eq_lem_322 (Rat.castHom ℂ) δ t).symm.trans (congrArg _ (f t m))), fun σ w y y' a m k => by
  obtain ⟨b, hb⟩ := witt_subspace_dvd_lem_40 (p := p) m
  have matrixLinearDef_184 := witt_subspace_eq_lem_380 (mk_iff.2 ⟨w, m, hb⟩)
  obtain ⟨e⟩ := ArtinGaloisNs1064.ArtinGaloisNs2094.prime_spectrum_ideal_norm_ideal_le_lem_2 p
  let j := e.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p])
  have ib : IsCoreArithmeticIffPred42 D (matrix_linear_prop_lem_28 b) := matrix_linear_prop_lem_1294 j (matrix_linear_le_lem_378 A h (g := b.map (j.comp PadicInt.Coe.ringHom)) (matrixLinearDef_184.1.map (RingHom.mapMatrix _))
    (artin_galois_eq_lem_9362 _ matrixLinearDef_184.2) fun t ht => by
      obtain ⟨d, T, -, d0, hT, -⟩ := core_arithmetic_exists_lem_586 t t
      have z := sum_iff_lem_44 D C σ c w m T (by
        rw [matrix_eq_lem_1910, matrix_linear_iff_lem_1038.1 ((show D.cen 𝔱 = 𝔱 from Submodule.ext fun z => by
          simp only [matrix_linear_iff_lem_1120, h z, matrix_eq_lem_1910 z, neg_eq_zero]).symm ▸ A.2.2) _ (submodule_iff_lem_144 (hT ▸ 𝔱.smul_mem _ ht)), neg_zero])
      have matrix_linear_mem_lem_1776 : b *ᵥ (Int.castRingHom _ ∘ T) = Int.castRingHom _ ∘ T := funext fun i => PadicInt.ext_of_toZModPow.1 fun l => by
        refine (congrFun (sum_eq_lem_322 (PadicInt.toZModPow l) b _) i).trans ?_
        rw [← matrix_linear_exists_lem_470, hb, show PadicInt.toZModPow l ∘ Int.castRingHom ℤ_[p] ∘ T = Int.castRingHom _ ∘ T from funext fun i =>
          map_intCast _ _, separable_eq_lem_16, ← sum_eq_lem_322]
        exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (z _ i idealSumDef)).symm.trans (map_intCast _ _).symm
      have matrix_linear_ne_zero_lem_38 := (sum_eq_lem_322 (j.comp PadicInt.Coe.ringHom) b _).symm.trans (congrArg _ matrix_linear_mem_lem_1776)
      rw [show j.comp PadicInt.Coe.ringHom ∘ Int.castRingHom ℤ_[p] ∘ T = (d : ℂ) • mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 t) from funext fun i =>
        (map_intCast _ _).trans (by simpa [submoduleDef_248, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26] using congrArg (Rat.cast : ℚ → ℂ) (congrFun hT i)), mulVec_smul] at matrix_linear_ne_zero_lem_38
      exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') matrix_linear_ne_zero_lem_38)
  have ap : ∀ l, ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, matrix_linear_exists_lem_470 l (deriv_coeff_abs_mem_lem β.1 * b) = matrix_linear_exists_lem_470 l a := fun l => by
    obtain ⟨u, k', -⟩ := id k
    obtain ⟨c', v, v1, v2⟩ := (matrixLinearDef_1564 C).tot _ σ y y' u (matrix_linear_mem_of_norm_lem_8 (p := p) (j := l)) (dvd_mul_right _ _) k' c A.1
    obtain ⟨β, g, -, r⟩ := (matrixLinearDef_1564 C).matrix_linear_eq_lem_120 m (one_mem _) ((CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 c).symm ▸ v1 :)
    have := r _ (matrix_linear_mem_of_norm_lem_8 (p := p) (j := l))
    rw [Units.val_one, mul_one] at this
    exact ⟨β, g, by rw [core_arithmetic_eq_lem_17568 k k' matrix_linear_mem_of_norm_lem_8 (dvd_mul_left _ _) (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 v2) this), map_mul, map_mul, matrix_zmod_iff_lem_10,
      core_arithmetic_eq_lem_17568 (mk_iff.2 ⟨w, m, hb⟩) m matrix_linear_mem_of_norm_lem_8 (dvd_mul_left _ 3) artin_galois_eq_lem_6518]⟩
  choose β g r using ap
  have t : Tendsto (fun l => deriv_coeff_abs_mem_lem (β l).1 * b) atTop (𝓝 a) := tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun k' =>
    tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_order.2 ⟨fun _ c => .of_forall fun _ => c.trans_le (norm_nonneg _), fun ε e =>
      (norm_lt_lem_110 e).elim fun l q => (eventually_ge_atTop l).mono fun i c => q _ _ (norm_iff_lem_36 c (r i)) k k'⟩)
  refine mvpoly_poly_eq_lem_578 fun Q i x => ?_
  have c : Continuous fun g : CoreArithmeticNs1920 D.n ℤ_[p] => aeval (matrix_linear_prop_lem_28 g *ᵥ x) Q := by
    simp only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    exact (MvPolynomial.continuous_eval _).comp ((continuous_id.matrix_map continuous_subtype_val).matrix_mulVec continuous_const)
  refine tendsto_nhds_unique_of_eventuallyEq ((c.tendsto a).comp t) tendsto_const_nhds (.of_forall fun l => ?_)
  refine Eq.trans (congrArg (aeval · Q) ?_) ((matrix_linear_eq_lem_12228 (g l) Q i _ (Rat.castHom ℚ_[p]) _).trans (ib Q i _ (RingHom.id _) x))
  rw [mulVec_mulVec]
  exact congrArg (· *ᵥ x) ((Matrix.map_mul (f := PadicInt.Coe.ringHom)).trans (congrArg (· * _) (Matrix.ext fun _ _ =>
    (map_intCast PadicInt.Coe.ringHom _).trans (Rat.cast_intCast _).symm)))⟩⟩

end PureShimura.ArtinGaloisNs880.M
