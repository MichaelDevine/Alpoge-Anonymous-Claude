import Proofs.ArtinGalois.MatrixLinearNs1842ArtinGaloisNs1188
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open Matrix Complex MatrixLinearNs2372 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

section loc
variable {k : Type} [Field k] (v : AbsoluteValue k ℝ) {E : ℝ}
def ArtinGaloisLocNs (E : ℝ) : Prop := 1 ≤ E ∧ ∀ p q, v (p + q) ≤ E * max (v p) (v q)
variable {ν C : Type} [Fintype C] {ρ : ℕ} (row : ν → Fin ρ → k) (wt : ν → ℝ) (Q : Set ν)
def IsMultiplicativeSpectrumPoint (C : Type) [Fintype C] (b : ℝ) (r : Fin ρ → k) : Prop :=
  ∃ (A : C → k) (ι : C → ν), r = ∑ c, A c • row (ι c) ∧ ∀ c, ι c ∈ Q ∧ v (A c) * wt (ι c) ≤ b
def MatrixLinearNs2886 (R : ℝ) : Prop := ∀ I : Fin ρ → ν, (∀ j, I j ∈ Q) → v (Matrix.of fun j => row (I j)).det ≤ R * ∏ j, wt (I j)
variable {v row wt Q}
theorem ArtinGaloisLocNs.add (h : ArtinGaloisLocNs v E) {p q : k} {b : ℝ} (hp : v p ≤ b) (hq : v q ≤ b) : v (p + q) ≤ E * b :=
  (h.2 p q).trans (mul_le_mul_of_nonneg_left (max_le hp hq) (zero_le_one.trans h.1))
theorem ArtinGaloisLocNs.core_arithmetic_prop_lem_8 (h : ArtinGaloisLocNs v E) {ι : Type} (t : Finset ι) (f : ι → k) {b : ℝ} (hb : 0 ≤ b) (hf : ∀ i ∈ t, v (f i) ≤ b) :
    v (∑ i ∈ t, f i) ≤ E ^ t.card * b := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hb
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]
    exact h.add ((hf a (Finset.mem_insert_self _ _)).trans (le_mul_of_one_le_left hb (one_le_pow₀ h.1)))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
theorem IsMultiplicativeSpectrumPoint.mvpoly_poly_eq_lem (c₀ : C) {j : ν} (hj : j ∈ Q) {b : ℝ} (hb : wt j ≤ b) (h0 : 0 ≤ b) : IsMultiplicativeSpectrumPoint v row wt Q C b (row j) := by
  classical
  refine ⟨Pi.single c₀ 1, fun _ => j, by rw [← Finset.sum_smul, Finset.sum_pi_single']; simp, fun c => ⟨hj, ?_⟩⟩
  by_cases e : c = c₀ <;> simp [e, hb, h0]
theorem matrix_det_card_le_lem_2 (h : ArtinGaloisLocNs v E) {R : ℝ} (hR : 0 ≤ R) (hw : ∀ j, 0 ≤ wt j) (hM : MatrixLinearNs2886 v row wt Q R) {b : Fin ρ → ℝ}
    (hb : ∀ j, 0 ≤ b j) {r : Fin ρ → Fin ρ → k} (hr : ∀ j, IsMultiplicativeSpectrumPoint v row wt Q C (b j) (r j)) :
    v (Matrix.of r).det ≤ E ^ Fintype.card (Fin ρ → C) * (R * ∏ j, b j) := by
  classical
  choose A ι e hA using hr
  have e1 : (Matrix.of r).det = ∑ J : Fin ρ → C, (∏ j, A j (J j)) * (Matrix.of fun j => row (ι j (J j))).det := by
    rw [funext e]
    refine ((Matrix.detRowAlternating (R := k) (n := Fin ρ)).toMultilinearMap.map_sum
      (fun j c => A j c • row (ι j c))).trans (Finset.sum_congr rfl fun J _ => ?_)
    exact MultilinearMap.map_smul_univ _ _ _
  rw [e1]
  refine h.core_arithmetic_prop_lem_8 _ _ (mul_nonneg hR (Finset.prod_nonneg fun j _ => hb j)) fun J _ => ?_
  rw [map_mul, map_prod]
  refine (mul_le_mul_of_nonneg_left (hM _ fun j => (hA j _).1) (Finset.prod_nonneg fun j _ => v.nonneg _)).trans ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hR
  gcongr with j
  · exact fun j _ => mul_nonneg (v.nonneg _) (hw _)
  · exact (hA j _).2
theorem witt_subspace_eq_of_fin_place_val_lem_2 (p q : k) : ⨆ i, v (![p, q] i) = max (v p) (v q) :=
  le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩))
    (max_le (le_ciSup (f := fun i => v (![p, q] i)) (Set.finite_range _).bddAbove 0)
      (le_ciSup (f := fun i => v (![p, q] i)) (Set.finite_range _).bddAbove 1))
end loc

theorem artin_galois_exists_of_mvpoly_poly_lem_16 {ι : Type} (P : MvPolynomial ι ℚ) : ∃ (n : ℕ) (Q : Finset ℚ), ∀ (k : Type) [Field k] [Algebra ℚ k]
    (v : AbsoluteValue k ℝ) (E : ℝ) (x : ι → k), ArtinGaloisLocNs v E → (∀ i, v (x i) ≤ E) → (∀ q ∈ Q, v (algebraMap ℚ k q) ≤ E) →
      v (aeval x P) ≤ E ^ n := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨1, {a}, fun k _ _ v E x _ _ h => by rw [MvPolynomial.aeval_C, pow_one]; exact h a (by simp)⟩
  | add p q hp hq =>
    obtain ⟨n, Q, h⟩ := hp
    obtain ⟨n', Q', h'⟩ := hq
    refine ⟨n + n' + 1, Q ∪ Q', fun k _ _ v E x a b c => ?_⟩
    rw [map_add, pow_succ']
    exact a.add ((h k v E x a b fun q hq => c q (by simp [hq])).trans (pow_le_pow_right₀ a.1 (by omega)))
      ((h' k v E x a b fun q hq => c q (by simp [hq])).trans (pow_le_pow_right₀ a.1 (by omega)))
  | mul_X p i hp =>
    obtain ⟨n, Q, h⟩ := hp
    refine ⟨n + 1, Q, fun k _ _ v E x a b c => ?_⟩
    rw [map_mul, map_mul, MvPolynomial.aeval_X, pow_succ]
    exact mul_le_mul (h k v E x a b c) (b i) (v.nonneg _) (pow_nonneg (zero_le_one.trans a.1) _)

theorem witt_subspace_eq_of_mvpoly_poly_lem_66 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B] (f : A →+* B) (x : ι → A)
    (P : MvPolynomial ι ℚ) : f (aeval x P) = aeval (fun i => f (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, RingHom.map_rat_algebraMap]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

instance (𝒰 : Ultrafilter ℕ) : CharZero (Germ (𝒰 : Filter ℕ) ℂ) :=
  charZero_of_injective_ringHom ((Germ.coeRingHom (𝒰 : Filter ℕ)).comp (Pi.constRingHom ℕ ℂ)).injective

variable (S : ArtinGaloisNs1188)
abbrev PolynomialRingsNs1248 := ∀ m, S.k m
def matrixLinearDef_1192 : PolynomialRingsNs1248 S →+* S.G :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun m => (algebraMap (S.k m) ℂ).comp (Pi.evalRingHom _ m))
variable {S}
theorem artin_galois_iff_lem_380 {x y : PolynomialRingsNs1248 S} : matrixLinearDef_1192 S x = matrixLinearDef_1192 S y ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), x m = y m :=
  Germ.coe_eq.trans (eventually_congr (.of_forall fun _ => Subtype.val_injective.eq_iff))
theorem artin_galois_eq_lem_9798 (x : PolynomialRingsNs1248 S) : matrixLinearDef_1192 S x⁻¹ = (matrixLinearDef_1192 S x)⁻¹ := rfl
theorem artin_galois_eq_lem_10302 (x y : PolynomialRingsNs1248 S) : matrixLinearDef_1192 S (x / y) = matrixLinearDef_1192 S x / matrixLinearDef_1192 S y := by rw [div_eq_mul_inv, map_mul, artin_galois_eq_lem_9798, div_eq_mul_inv]
theorem abs_iff_lem_206 (x : PolynomialRingsNs1248 S) (n : ℤ) : matrixLinearDef_1192 S (x ^ n) = matrixLinearDef_1192 S x ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, artin_galois_eq_lem_9798, map_pow]
theorem tendsto_iff_lem_18 {x : PolynomialRingsNs1248 S} : matrixLinearDef_1192 S x ≠ 0 ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), x m ≠ 0 := by
  rw [Ne, ← map_zero (matrixLinearDef_1192 S), artin_galois_iff_lem_380, Ultrafilter.eventually_not]
  rfl
theorem tendsto_iff_lem_4 {z : PolynomialRingsNs1248 S} : matrixLinearDef_1192 S z ∈ S.o ↔ Tendsto (S.ht z) S.𝒰 (𝓝 0) :=
  ⟨fun ⟨x, e, h⟩ => h.congr' (((artin_galois_iff_lem_380 (x := z) (y := x)).1 e).mono fun m hm => by simp only [ArtinGaloisNs1188.ht, hm]),
    fun h => ⟨z, rfl, h⟩⟩
theorem log_height_finrank_eq_lem_70 (h0 : CardStruct) (k : AlgClosureLoc10) [NumberField k] (p q : k) (hq : q ≠ 0) :
    absDef_560 (fun i => (![p, q] i : ℂ)) = Height.logHeight₁ (p / q) / Module.finrank ℚ k :=
  ((h0.1 (Fin 2) _).1 _ ⟨k, inferInstance, ![p, q], 1, one_ne_zero, fun e => hq (congrFun e 1), fun i => (one_mul _).symm,
    by rw [Height.logHeight₁_div_eq_logHeight, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]⟩).1

def core_arithmetic_iff_lem_702 {k ν : Type} [Field k] {ρ : ℕ} (matrixLinearDef_900 : ν → Bool) (ξ : ν → k) (d : Fin ρ → ν → k) (j : ν) (i : Fin ρ) : k :=
  (if matrixLinearDef_900 j then ξ j else 1)⁻¹ * d i j
def IsArtinGaloisLtPred98 {k ν : Type} [Field k] (v : AbsoluteValue k ℝ) (matrixLinearDef_900 : ν → Bool) (ξ : ν → k) (j : ν) : ℝ :=
  if matrixLinearDef_900 j then 1 else max 1 (v (ξ j)) ^ 2
theorem matrix_linear_lt_lem_62 {k ν : Type} [Field k] (v : AbsoluteValue k ℝ) (matrixLinearDef_900 : ν → Bool) (ξ : ν → k) (j : ν) : 0 < IsArtinGaloisLtPred98 v matrixLinearDef_900 ξ j := by
  unfold IsArtinGaloisLtPred98
  split_ifs <;> positivity

theorem artin_galois_prop_of_exp_lem_2 {k ν τ : Type} [Field k] [Fintype ν] [Fintype τ] {ρ a n : ℕ} (ha : 0 < a) (v : AbsoluteValue k ℝ)
    (matrixLinearDef_900 : ν → Bool) (ξ : ν → k) (d : Fin ρ → ν → k) (t : τ → k) {y y' : k} (hy : y' ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (core_arithmetic_eq_lem_15176 : ∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) {Q : Set ν} (hQ : ∀ j ∈ Q, matrixLinearDef_900 j = true → ξ j ≠ 0)
    (h : ∀ E R, ArtinGaloisLocNs v E → (∀ x, v (t x) ≤ E) → 0 ≤ R → MatrixLinearNs2886 v (core_arithmetic_iff_lem_702 matrixLinearDef_900 ξ d) (IsArtinGaloisLtPred98 v matrixLinearDef_900 ξ) Q R →
      v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) :
    ∃ I : Fin ρ → ν, (∀ j, I j ∈ Q) ∧ (Matrix.of fun i j => d i (I j)).det ≠ 0 ∧
      Real.log (max (v y) (v y')) - n * ∑ x, posLog (v (t x)) ≤ a * (Real.log (v (Matrix.of fun i j => d i (I j)).det) -
        ∑ j, if matrixLinearDef_900 (I j) then Real.log (v (ξ (I j))) else 2 * posLog (v (ξ (I j)))) + n * s := by
  have p0 : ∀ x, 0 ≤ posLog (v (t x)) := fun _ => Real.posLog_nonneg
  have p1 : 0 ≤ ∑ x, posLog (v (t x)) := Finset.sum_nonneg fun x _ => p0 x
  have h' := fun R => h (Real.exp (s + ∑ x, posLog (v (t x)))) R ⟨Real.one_le_exp (by linarith), fun p q =>
    (core_arithmetic_eq_lem_15176 p q).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (le_max_of_le_left (v.nonneg _)))⟩
    fun x => (Real.le_exp_log _).trans (Real.exp_le_exp.2 (by
      have a1 := Finset.single_le_sum (fun x _ => p0 x) (Finset.mem_univ x)
      have a2 : Real.log (v (t x)) ≤ posLog (v (t x)) := le_max_right _ _
      linarith))
  have sumDef_200 := v.pos hy
  have polynomial_rings_lt_lem_158 : ∀ I : Fin ρ → ν, 0 < ∏ j, IsArtinGaloisLtPred98 v matrixLinearDef_900 ξ (I j) := fun I => Finset.prod_pos fun j _ => matrix_linear_lt_lem_62 _ _ _ _
  obtain ⟨I, hI, hm⟩ := Set.exists_max_image {I : Fin ρ → ν | ∀ j, I j ∈ Q}
    (fun I => v (Matrix.of fun j => core_arithmetic_iff_lem_702 matrixLinearDef_900 ξ d (I j)).det / ∏ j, IsArtinGaloisLtPred98 v matrixLinearDef_900 ξ (I j)) (Set.toFinite _) (by
      by_contra hn
      have := (h' 0 le_rfl fun I hI => absurd ⟨I, hI⟩ hn).2
      rw [zero_pow ha.ne', mul_zero] at this
      linarith)
  have h1 := h' _ (div_nonneg (v.nonneg _) (polynomial_rings_lt_lem_158 I).le) fun J matrix_eq_zero_lem_168 => (div_le_iff₀ (polynomial_rings_lt_lem_158 J)).1 (hm J matrix_eq_zero_lem_168)
  have e1 : (Matrix.of fun j => core_arithmetic_iff_lem_702 matrixLinearDef_900 ξ d (I j)).det =
      (∏ j, (if matrixLinearDef_900 (I j) then ξ (I j) else 1)⁻¹) * (Matrix.of fun i j => d i (I j)).det := by
    rw [← Matrix.det_transpose]
    exact Matrix.det_mul_row _ (Matrix.of fun i j => d i (I j))
  rw [e1] at h1
  have d0 : (Matrix.of fun i j => d i (I j)).det ≠ 0 := fun e => by
    have := h1.2
    rw [e, mul_zero, map_zero, zero_div, zero_pow ha.ne', mul_zero] at this
    linarith
  have n0 : ∀ j, v (if matrixLinearDef_900 (I j) then ξ (I j) else 1)⁻¹ ≠ 0 := fun j => v.ne_zero (inv_ne_zero (by
    split_ifs with e
    · exact hQ _ (hI j) e
    · exact one_ne_zero))
  refine ⟨I, hI, d0, ?_⟩
  have n1 : ∏ j, v (if matrixLinearDef_900 (I j) then ξ (I j) else 1)⁻¹ ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => n0 j
  have h2 := Real.log_le_log (lt_max_of_lt_right sumDef_200) (max_le h1.1 h1.2)
  rw [map_mul, map_prod, Real.log_mul (by positivity) (pow_ne_zero _ (div_ne_zero (mul_ne_zero n1 (v.ne_zero d0)) (polynomial_rings_lt_lem_158 I).ne')),
    Real.log_pow, Real.log_pow, Real.log_exp, Real.log_div (mul_ne_zero n1 (v.ne_zero d0)) (polynomial_rings_lt_lem_158 I).ne',
    Real.log_mul n1 (v.ne_zero d0), Real.log_prod fun j _ => n0 j, Real.log_prod fun j _ => (matrix_linear_lt_lem_62 _ _ _ _).ne'] at h2
  have e2 : ∑ j, (if matrixLinearDef_900 (I j) then Real.log (v (ξ (I j))) else 2 * posLog (v (ξ (I j)))) =
      ∑ j, Real.log (IsArtinGaloisLtPred98 v matrixLinearDef_900 ξ (I j)) - ∑ j, Real.log (v (if matrixLinearDef_900 (I j) then ξ (I j) else 1)⁻¹) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold IsArtinGaloisLtPred98
    split_ifs <;> simp [Real.posLog_eq_log_max_one (v.nonneg _)]
  rw [e2]
  linarith

theorem sum_eq_lem_140 {τ : Type} [Fintype τ] (n : ℕ) (f : Option τ → ℝ) :
    ∑ b : Option τ, ((b.elim 1 fun _ => -(n : ℤ) : ℤ) : ℝ) * f b = f none - n * ∑ x, f (some x) := by
  simp [Fintype.sum_option, Finset.mul_sum, sub_eq_add_neg]
theorem artin_galois_lt_lem_568 {a b c n ε h : ℝ} (hh : 0 < h) (h1 : a - n * b ≤ ε / 2 * h) (e : c = b / h) (h2 : n * c < ε / 2) :
    a / h < ε := by
  rw [e, ← mul_div_assoc, div_lt_iff₀ hh] at h2
  rw [div_lt_iff₀ hh]
  linarith

theorem artin_galois_prop_lem_1776 (h0 : CardStruct) (h_step_hyp_46592 : IsArtinGaloisMemPred42) (k₀ : Subfield S.G) (hk : ↑k₀ = S.o) {ν τ : Type} [Fintype ν] [Fintype τ]
    {ρ : ℕ} (a n : ℕ) (ha : 0 < a) (ξ : ν → PolynomialRingsNs1248 S) (δ : Fin ρ → Derivation k₀ S.G S.G) (d : Fin ρ → ν → PolynomialRingsNs1248 S)
    (matrixLinearDef_900 : ν → Bool) (schemes_curves_prop_lem_1272 : ℕ → ValuationSubring ℂ → Prop) (w : ℕ → ℝ) (hO : ∀ j, matrixLinearDef_1192 S (ξ j) ∈ S.CoreArithmeticNs16)
    (matrix_linear_mem_lem_1702 : Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range fun j => matrixLinearDef_1192 S (ξ j))) = ρ)
    (hd : ∀ i j, δ i (matrixLinearDef_1192 S (ξ j)) = matrixLinearDef_1192 S (d i j)) (hW : ∀ m, @ConvexMeasureNs1494 (S.k m) (S.sum_exists_of_lin_indep_lem m) (schemes_curves_prop_lem_1272 m) (w m))
    (hw : Tendsto (fun m => w m / S.h m) S.𝒰 (𝓝 0)) (t : τ → PolynomialRingsNs1248 S) (ht : ∀ x, matrixLinearDef_1192 S (t x) ∈ k₀) (y y' : PolynomialRingsNs1248 S)
    (h : ∀ᶠ m in (S.𝒰 : Filter ℕ), y' m ≠ 0 ∧ ∀ v : AbsoluteValue (S.k m) ℝ, ∃ Q : Set ν,
      (∀ j ∈ Q, matrixLinearDef_900 j = true → ξ j m ≠ 0 ∧ ∀ O : ValuationSubring ℂ, (∀ p : S.k m, (p : ℂ) ∈ O ↔ v p ≤ 1) →
        ¬ schemes_curves_prop_lem_1272 m O → v (ξ j m) = 1) ∧ ∀ E R, ArtinGaloisLocNs v E → (∀ x, v (t x m) ≤ E) → 0 ≤ R →
        MatrixLinearNs2886 v (core_arithmetic_iff_lem_702 matrixLinearDef_900 (ξ · m) fun i j => d i j m) (IsArtinGaloisLtPred98 v matrixLinearDef_900 (ξ · m)) Q R →
          v (y m) ≤ E ^ n * R ^ a ∧ v (y' m) ≤ E ^ n * R ^ a) : matrixLinearDef_1192 S y / matrixLinearDef_1192 S y' ∈ k₀ := by
  have key := h_step_hyp_46592 S k₀ ν (Option τ) (fun _ => Fin 2) ρ a n ξ δ d
    (fun m b => b.elim ![y m, y' m] fun x => ![t x m, 1]) (fun b => b.elim 1 fun _ => -n) schemes_curves_prop_lem_1272 w hk.le hO matrix_linear_mem_lem_1702 hd hW hw
    (h.mono fun m hm => ⟨by
      rintro (_ | x) e
      · exact hm.1 (congrFun e 1)
      · exact one_ne_zero (congrFun e 1), fun v s hs core_arithmetic_eq_lem_15176 => by
      obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := hm.2 v
      obtain ⟨I, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := artin_galois_prop_of_exp_lem_2 ha v matrixLinearDef_900 (ξ · m) (fun i j => d i j m) (t · m) hm.1 hs core_arithmetic_eq_lem_15176
        (fun j hj e => (witt_subspace_eq_lem_336 j hj e).1) core_arithmetic_exists_lem_182
      refine ⟨I, fun j => matrixLinearDef_900 (I j), core_arithmetic_le_lem_2850, fun j => witt_subspace_eq_lem_336 _ (core_arithmetic_le_lem_4728 j), le_trans (le_of_eq ?_) core_arithmetic_le_lem_3670⟩
      refine (sum_eq_lem_140 n _).trans (congrArg₂ (fun p q : ℝ => p - n * q) (congrArg Real.log (witt_subspace_eq_of_fin_place_val_lem_2 _ _))
        (Finset.sum_congr rfl fun x _ => (congrArg Real.log (witt_subspace_eq_of_fin_place_val_lem_2 _ _)).trans ?_))
      rw [map_one, max_comm, Real.posLog_eq_log_max_one (v.nonneg _)]⟩)
  rw [← artin_galois_eq_lem_10302, ← SetLike.mem_coe, hk, tendsto_iff_lem_4]
  have t0 : Tendsto (fun m => n * ∑ x, S.ht (t x) m) S.𝒰 (𝓝 0) := by
    have := (tendsto_finset_sum Finset.univ fun x _ => tendsto_iff_lem_4.1 (hk.le (ht x))).const_mul (n : ℝ)
    rwa [Finset.sum_const_zero, mul_zero] at this
  refine tendsto_order.2 ⟨fun b hb => .of_forall fun m => hb.trans_le ?_, fun ε hε => ?_⟩
  · have := S.sum_exists_of_lin_indep_lem m
    exact div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (S.pos m).le
  filter_upwards [key (ε / 2) (by linarith), (tendsto_order.1 t0).2 (ε / 2) (by linarith), h] with m a1 a2 a3
  have := S.sum_exists_of_lin_indep_lem m
  refine lt_of_eq_of_lt (congrArg (· / S.h m) (log_height_finrank_eq_lem_70 h0 _ _ _ a3.1).symm)
    (artin_galois_lt_lem_568 (S.pos m) ((sum_eq_lem_140 n _).ge.trans a1) ?_ a2)
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => congrArg (· / S.h m) ((log_height_finrank_eq_lem_70 h0 _ (t x m) 1 one_ne_zero).trans (by rw [div_one])).symm

end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
