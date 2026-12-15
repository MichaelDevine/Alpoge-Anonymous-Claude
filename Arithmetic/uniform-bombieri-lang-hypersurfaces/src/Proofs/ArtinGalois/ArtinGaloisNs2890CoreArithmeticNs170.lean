import Proofs.AbelianHeights.ArtinGaloisNs2890LogHeightFinrank
import Proofs.MatrixLinear.XCoreArithmeticNs2062
import Proofs.WittSubspace.PolynomialRingsNsPrimeNormIntegralEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (ArtinGaloisStruct14 K N)}
open PolynomialRingsNs (ArtinGaloisStruct462)

def CoreArithmeticNs170 (f : ArtinGaloisNs82 K N e) : Set (ArtinGaloisStruct14 K N) := {x | x ≠ 0 ∧ ∃ (m n : ℕ) (c : K), m < n ∧ f.arithmeticAction^[n] x = c • f.arithmeticAction^[m] x}
section
variable {f : ArtinGaloisNs82 K N e}
theorem artin_galois_mem_lem_516 (n : ℕ) : ∀ x ∈ CoreArithmeticNs170 f, (f.abs_le_lem_10 n).arithmeticAction x ∈ CoreArithmeticNs170 f := fun x ⟨a, i, j, c, b, d⟩ =>
  ⟨ArtinGaloisNs82.polynomial_rings_ne_zero_lem_482 _ a, i, j, c ^ e ^ n, b, by
    rw [ArtinGaloisNs82.abs_eq_lem_86, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm j, add_comm i,
      Function.iterate_add_apply, Function.iterate_add_apply, d, ← ArtinGaloisNs82.abs_eq_lem_86, ArtinGaloisNs82.convex_measure_eq_lem_5700, ArtinGaloisNs82.abs_eq_lem_86]⟩
theorem artin_galois_eq_lem_8264 (n : ℕ) : (f.abs_le_lem_10 n).PolynomialRingsNs4 (CoreArithmeticNs170 f) (CoreArithmeticNs170 f) := fun x a =>
  ⟨1, one_ne_zero, by rw [one_smul]; exact artin_galois_mem_lem_516 n x a⟩
theorem artin_galois_ne_zero_lem_134 : f.PolynomialRingsNs4 (CoreArithmeticNs170 f) (CoreArithmeticNs170 f) := fun x a => by simpa [ArtinGaloisNs82.abs_eq_lem_86] using artin_galois_eq_lem_8264 1 x a
theorem artin_galois_mem_lem_944 {c : K} (h : c ≠ 0) : ∀ x ∈ CoreArithmeticNs170 f, c • x ∈ CoreArithmeticNs170 f := fun x ⟨a, i, j, t, b, d⟩ =>
  ⟨smul_ne_zero h a, i, j, c ^ e ^ j * t / c ^ e ^ i, b, by
    simp only [← ArtinGaloisNs82.abs_eq_lem_86] at d ⊢
    rw [ArtinGaloisNs82.convex_measure_eq_lem_5700, ArtinGaloisNs82.convex_measure_eq_lem_5700, d, smul_smul, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ h)]⟩
theorem artin_galois_eq_lem_636 (u : GL (Fin (N + 1)) K) : CoreArithmeticNs170 (f.conj u u) = (u.1 *ᵥ ·) '' CoreArithmeticNs170 f := by
  have i := mulVec_injective_iff_isUnit.2 u.isUnit
  ext y
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u.isUnit y
  have s := fun n => Function.Semiconj.iterate_right (f := u.1.mulVec) (fun x => (f.matrix_eq_lem_2412 u u x).symm) n x
  refine Iff.trans ?_ i.mem_set_image.symm
  simp only [CoreArithmeticNs170, Set.mem_setOf_eq, ← s, ← mulVec_smul, i.eq_iff, i.ne_iff' (mulVec_zero _)]
theorem MatrixLinearNs2764.matrix_linear_prop_of_mvpoly_poly_lem_16 {p : ArtinGaloisStruct14 K N → Prop} (h : MatrixLinearNs2764 k X p) (u : GL (Fin (N + 1)) K) :
    MatrixLinearNs2764 k ((u.1 *ᵥ ·) '' X) fun y => ∃ x ∈ X, p x ∧ u.1 *ᵥ x = y := by
  obtain ⟨G, m, n, a, b, c⟩ := h
  refine ⟨_, _, (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 u⁻¹).matrix_linear_ne_zero_lem_328 one_pos n, a.aeval _ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 u⁻¹).hom, by omega, ?_⟩
  rintro _ ⟨x, y, rfl⟩ z
  rw [ArtinGaloisNs82.matrix_linear_ne_zero_lem_320, ArtinGaloisNs82.matrix_linear_eq_lem_10858, mulVec_mulVec, u.inv_mul, one_mulVec] at z
  exact ⟨x, y, c x y z, rfl⟩
theorem sum_eq_lem_30 (h : f.PolynomialRingsNs4 X X) (e0 : 0 < e) (s s' : K →+* L) {γ : Fin (N + 1) → MatrixLinearNs70 L N} (a : ∀ i, (γ i).IsHomogeneous m)
    (o : MatrixLinearNs2764 k X fun x => ∃ a : L, a ≠ 0 ∧ ∀ i, eval (s ∘ x) (γ i) = a * s' (x i))
    (g : GeneralPosition (2 * (e * m) + (k + e * k)) X) (i j) : bind₁ (fun l => map s (f.F l)) (γ i) * bind₁ γ (map s' (f.F j)) =
      bind₁ (fun l => map s (f.F l)) (γ j) * bind₁ γ (map s' (f.F i)) := by
  have b := fun i j => ((a i).aeval _ (f.map s).hom).mul (((f.map s').hom j).aeval _ a)
  refine sub_eq_zero.1 (prime_iff_lem_2.1 ((matrix_lt_lem_104 s).2 (g.convex_measure_eq_lem_2 (o.core_arithmetic_eq_lem_264 (h.pull e0 o)))) _ _ ((b i j).sub (b j i))
    (by rw [mul_comm m, two_mul]) ?_)
  rintro _ ⟨x, ⟨-, ⟨t, -, u⟩, c, c0, -, t', -, u'⟩, rfl⟩
  have v : ∀ i, s c ^ m * eval (s ∘ x) (bind₁ (fun l => map s (f.F l)) (γ i)) = t' * (s' c * s' (f.arithmeticAction x i)) := fun i => by
    rw [← map_mul, ← smul_eq_mul c, ← Pi.smul_apply, ← u', matrix_linear_eq_lem_13820, ← matrix_linear_eq_lem_136 (a i)]
    congr 2
    exact funext fun l => (congrArg (s c * ·) (matrix_linear_iff_of_mvpoly_poly_lem_4 _ _ _)).trans (map_mul s _ _).symm
  have w : ∀ i, eval (s ∘ x) (bind₁ γ (map s' (f.F i))) = t ^ e * s' (f.arithmeticAction x i) := fun i => by
    rw [matrix_linear_eq_lem_13820, show (fun i => eval (s ∘ x) (γ i)) = t • s' ∘ x from funext u, matrix_linear_eq_lem_136 ((f.hom i).map s'), matrix_linear_iff_of_mvpoly_poly_lem_4]
    rfl
  refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero m ((map_ne_zero s).2 c0))
  rw [map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, ← mul_assoc, v, v, w, w]
  ring
theorem Frame.linear_recurrence_le_lem {ι : Type} {u : GL (Fin (N + 1)) K} (h : Frame ((u.1 *ᵥ ·) '' X)) (s s' : ι → K →+* L)
    (A : ι → GL (Fin (N + 1)) L) (a : ∀ p, ∀ x ∈ X, ∃ c : L, (A p).1 *ᵥ (s p ∘ x) = c • s' p ∘ x) {x} (b : x ∈ X)
    (x0 : x ≠ 0) : ∃ (c : K) (y : ArtinGaloisStruct14 K N), c ≠ 0 ∧ u.1 *ᵥ x = c • y ∧ ∀ i p, s p (y i) = s' p (y i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ArtinGaloisNs82.matrix_linear_eq_lem_10858 u x ▸ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 u).polynomial_rings_ne_zero_lem_482 x0)
  replace hi : (u.1 *ᵥ x) i ≠ 0 := hi
  refine ⟨_, _, hi, (smul_inv_smul₀ hi _).symm, fun j p => ?_⟩
  have m : ∀ (s : K →+* L) x, s ∘ (u.1 *ᵥ x) = (u.map s).1 *ᵥ (s ∘ x) := fun s x => funext (s.map_mulVec _ x)
  have k : ∀ y ∈ (u.1 *ᵥ ·) '' X, ∃ c : L, (u.map (s' p) * A p * (u.map (s p))⁻¹).1 *ᵥ (s p ∘ y) = c • s' p ∘ y := by
    rintro _ ⟨x, y, rfl⟩
    refine (a p x y).imp fun c w => ?_
    rw [m, m, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, ← mulVec_mulVec, w, mulVec_smul]
  obtain ⟨t, ht⟩ := h.matrixDef_14 _ _ k
  obtain ⟨c, w⟩ := k _ ⟨x, b, rfl⟩
  have t0 : t ≠ 0 := fun z => Units.ne_zero _ (ht.trans (by rw [z, zero_smul]))
  rw [ht, smul_mulVec, one_mulVec] at w
  replace w : ∀ i, t * s p ((u.1 *ᵥ x) i) = c * s' p ((u.1 *ᵥ x) i) := congrFun w
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, map_div₀, map_div₀, ← mul_div_mul_left _ _ t0, w, w,
    mul_div_mul_left _ _ (left_ne_zero_of_mul (w i ▸ mul_ne_zero t0 ((map_ne_zero _).2 hi)))]
variable [NumberField K]
theorem artin_galois_ne_zero_lem_682 (e2 : 2 ≤ e) {C : ℝ} (h : ∀ z, z ≠ 0 → e * ht z ≤ ht (f.arithmeticAction z) + C) : AbelianHeightsNs112 C (CoreArithmeticNs170 f) := by
  rintro x ⟨a, i, j, c, b, d⟩
  refine ⟨a, not_lt.1 fun n => ?_⟩
  have z : ∀ n, f.arithmeticAction^[n] x ≠ 0 := fun n => ArtinGaloisNs82.abs_eq_lem_86 f n x ▸ ArtinGaloisNs82.polynomial_rings_ne_zero_lem_482 _ a
  have s : ∀ n, C < ht (f.arithmeticAction^[n] x) → ht (f.arithmeticAction^[n] x) < ht (f.arithmeticAction^[n + 1] x) := fun n w => by
    rw [Function.iterate_succ_apply']
    linarith [h _ (z n), mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ e by exact_mod_cast e2)
      (show 0 ≤ ht (f.arithmeticAction^[n] x) from log_height_ne_zero_lem_4 _)]
  refine (strictMono_nat_of_lt_succ (fun k => s k (k.rec n fun k w => w.trans (s k w))) b).ne' ?_
  exact (congrArg ht d).trans (log_height_eq_lem_22 _ fun w => z j (by rw [d, w, zero_smul]))
theorem artin_galois_eq_lem_3868 (e2 : 2 ≤ e) : ∃ U : ℕ, AbelianHeightsNs112 U (CoreArithmeticNs170 f) := by
  obtain ⟨C, h⟩ := PolynomialRingsNs.log_height_abs_le_of_mvpoly_poly_lem f.F e f.hom f.matrix_linear_eq_zero_lem_812
  obtain ⟨U, hU⟩ := exists_nat_ge (C / finrank ℚ K)
  refine ⟨U, artin_galois_ne_zero_lem_682 e2 fun z _ => le_trans ?_ (add_le_add_right hU _)⟩
  rw [ht, ht, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (neg_le_sub_iff_le_add.1 (abs_le.1 (h z)).1) (finrank_le_lem_6 K).le
theorem submoduleSubmoduleDef (e2 : 2 ≤ e) {V : ℝ} (o : MatrixLinearNs2764 k (CoreArithmeticNs170 f) fun x => ht x ≤ V)
    (g : GeneralPosition (2 * (ArtinGaloisNs2890.X.coreArithmeticDef_2492 N e + e) + (k + e * k)) (CoreArithmeticNs170 f)) : AbelianHeightsNs112 (IsAbelianHeightsLePred24 N (ArtinGaloisNs2890.X.coreArithmeticDef_2492 N e + e) * (V + 1)) (CoreArithmeticNs170 f) :=
  artin_galois_ne_zero_lem_682 e2 fun _ => abelian_heights_le_of_mvpoly_poly_lem_10 (Y := {x ∈ CoreArithmeticNs170 f | ht x ≤ V}) (fun i => by
      obtain ⟨A, -, w⟩ := ArtinGaloisNs2890.X.matrixCoeffSumDef f (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩)
    (fun _ a => a.2.2) (g.convex_measure_eq_lem_2 (o.core_arithmetic_eq_lem_264 (artin_galois_ne_zero_lem_134.pull (by omega) o))) (fun _ a => ⟨a.1.1, a.2.1⟩) fun _ a => ⟨a.1.1, a.2⟩
end

theorem artin_galois_eq_lem_2038 : IsArtinGaloisEqPred1648 := by
  intro arch ⟨L, k, c, desc⟩ lin matrix_linear_mem_of_mvpoly_poly_lem_134 δ abelianHeightsDef_210
  obtain ⟨coreArithmeticDef_2748, arch⟩ := arch 2 one_le_two
  obtain ⟨artinGaloisDef_1328, κ, lin⟩ := lin δ abelianHeightsDef_210
  obtain ⟨C, hC⟩ : ∃ C, C = IsAbelianHeightsLePred24 2 (ArtinGaloisNs2890.X.coreArithmeticDef_2492 2 δ + δ) := ⟨_, rfl⟩
  obtain ⟨t, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 (650 * (C + 1))⁻¹ (by positivity)
  obtain ⟨b, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 (δ ^ t) (Nat.lt_pow_self abelianHeightsDef_210).le
  obtain ⟨w, hw⟩ : ∃ w, w = c + b + b * c + 2 * C + 4 + coreArithmeticDef_2748 + artinGaloisDef_1328 + κ + 2 * δ ^ t + 2 * (ArtinGaloisNs2890.X.coreArithmeticDef_2492 2 δ + δ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = k + 4 + (1 + (k + 2) * coreArithmeticDef_2748) := ⟨_, rfl⟩
  refine ⟨(δ * w) ^ E, w * E, fun K _ _ f₀ => ?_⟩
  classical
  suffices ¬ GeneralPosition ((δ * w) ^ E * finrank ℚ K ^ (w * E)) (CoreArithmeticNs170 f₀.artinGaloisDef_16) from
    let ⟨G, m, a, b, c, d⟩ := not_not.1 this
    ⟨G, m, a, b, c, fun x y z => by_contra (d x ⟨y, z⟩)⟩
  intro g
  have ex : ∃ (U : ℕ) (u : GL (Fin 3) K), AbelianHeightsNs112 U ((u.1 *ᵥ ·) '' CoreArithmeticNs170 f₀.artinGaloisDef_16) :=
    (artin_galois_eq_lem_3868 abelianHeightsDef_210).imp fun U h => ⟨1, artin_galois_eq_lem_636 (f := f₀.artinGaloisDef_16) 1 ▸ h⟩
  obtain ⟨u₀, lo⟩ := Nat.find_spec ex
  have mvpolyPolySumDef_62 : ∀ (u v : GL (Fin 3) K) (V : ℕ), AbelianHeightsNs112 V ((v.1 *ᵥ ·) '' ((u.1 *ᵥ ·) '' ((u₀.1 *ᵥ ·) '' CoreArithmeticNs170 f₀.artinGaloisDef_16))) →
      Nat.find ex ≤ V := fun u v V h => Nat.find_min' ex ⟨v * (u * u₀), by
    simpa only [Set.image_image, mulVec_mulVec, Units.val_mul] using h⟩
  replace g := g.matrix_linear_prop_of_mvpoly_poly_lem_16 u₀
  generalize Nat.find ex = U at lo mvpolyPolySumDef_62
  rw [← artin_galois_eq_lem_636] at lo mvpolyPolySumDef_62 g
  generalize f₀.artinGaloisDef_16.conj u₀ u₀ = f at lo mvpolyPolySumDef_62 g
  have d1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  obtain ⟨a, a1, a2⟩ : ∃ a, w * finrank ℚ K ^ w ≤ δ ^ a ∧ δ ^ a ≤ δ * (w * finrank ℚ K ^ w) :=
    ⟨_, (Nat.lt_pow_succ_log_self abelianHeightsDef_210 _).le, (pow_succ' _ _).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by rw [hw]; positivity)))⟩
  have le : ∀ x y, x ≤ w → y ≤ w → x * finrank ℚ K ^ y ≤ δ ^ a := fun x y p q =>
    (Nat.mul_le_mul p (Nat.pow_le_pow_right d1 q)).trans a1
  have wittMvpolyPolyDef_78 : w ≤ δ ^ a := by simpa using le w 0 le_rfl w.zero_le
  have F : ∃ F : ArtinGaloisNs82 K 2 (δ ^ a), F.PolynomialRingsNs4 (CoreArithmeticNs170 f) (CoreArithmeticNs170 f) := ⟨_, artin_galois_eq_lem_8264 a⟩
  have F' : ∃ F : ArtinGaloisNs82 K 2 ((δ ^ a) ^ (k + 2)), F.PolynomialRingsNs4 (CoreArithmeticNs170 f) (CoreArithmeticNs170 f) := pow_mul δ a _ ▸ ⟨_, artin_galois_eq_lem_8264 _⟩
  generalize δ ^ a = W at *
  obtain ⟨F, hF⟩ := F
  have CoreArithmeticNs1616 : 1 ≤ W := by omega
  replace g : ∀ n, n ≤ W ^ E → GeneralPosition n (CoreArithmeticNs170 f) := fun n h => g.mono (h.trans ((Nat.pow_le_pow_left a2 E).trans_eq
    (by rw [← mul_assoc, mul_pow, pow_mul]))) subset_rfl
  have up : ∀ x i, x ≤ W → x * W ^ i ≤ W ^ (i + 1) := fun x i h => (Nat.mul_le_mul_right _ h).trans_eq (pow_succ' _ _).symm
  rcases le_total U (W ^ (k + 1)) with hU | hU
  · obtain ⟨F', hF'⟩ := F'
    have lo' : AbelianHeightsNs112 (W ^ (k + 1) : ℕ) (CoreArithmeticNs170 f) := fun x y => ⟨(lo x y).1, (lo x y).2.trans (Nat.cast_le.2 hU)⟩
    refine arch K _ F' _ _ _ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ CoreArithmeticNs1616)) ?_ hF' lo' lo' (g _ ?_)
    · exact_mod_cast up _ _ (by simpa using le coreArithmeticDef_2748 1 (by omega) (by omega))
    · rw [← pow_mul]
      exact (up _ _ (by omega)).trans (Nat.pow_le_pow_right CoreArithmeticNs1616 (by omega))
  have p0 : W ≤ W ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero W
  have p1 := up 4 k (by omega)
  have p2 := up 4 (k + 1) (by omega)
  have core_arithmetic_ne_zero_lem_70 := up 4 (k + 1 + 1) (by omega)
  have matrix_linear_le_lem_512 := (up 4 (k + 1 + 1 + 1) (by omega)).trans (Nat.pow_le_pow_right CoreArithmeticNs1616 (show _ ≤ E by omega))
  obtain ⟨CoreArithmeticNs1748, t1, t2⟩ := desc K W U _ (fun _ => F) (fun _ => CoreArithmeticNs170 f) (le c c (by omega) (by omega))
    (by exact_mod_cast (show W ^ k ≤ U by omega)) (fun _ _ => ⟨le_rfl, Nat.le_self_pow two_ne_zero W, hF⟩) fun _ _ => lo
  replace lin := (lin K ⟨f.F, f.hom, f.matrix_linear_eq_zero_lem_812⟩).resolve_left (not_not.2 (g _ ((le artinGaloisDef_1328 κ (by omega) (by omega)).trans
    (by omega))))
  have : ∀ p : {p : (K →+* ArtinGaloisStruct462) × (K →+* ArtinGaloisStruct462) // CoreArithmeticNs1748 p.1 p.2}, ∃ A : GL (Fin 3) ArtinGaloisStruct462,
      MatrixLinearNs2764 (W ^ k) (CoreArithmeticNs170 f) fun x => ∃ c : ArtinGaloisStruct462, A.1 *ᵥ (p.1.1 ∘ x) = c • p.1.2 ∘ x := fun p => by
    obtain ⟨γ, r, o⟩ := t2 _ _ p.2
    obtain ⟨A, h, e⟩ := lin _ _ _ γ r (by
      obtain ⟨m, -, -, -, m1, log_sum_prod_exists_lem, -⟩ := r
      have := up δ k (by omega)
      have := Nat.mul_le_mul_left δ m1
      exact sum_eq_lem_30 artin_galois_ne_zero_lem_134 (by omega) _ _ log_sum_prod_exists_lem o (g _ (by omega)))
    refine ⟨A, o.mono le_rfl subset_rfl fun x y ⟨r, abelianHeightsDef_526, z⟩ => ?_⟩
    replace z : ∀ i, eval (p.1.1 ∘ x) h * (A.1 *ᵥ (p.1.1 ∘ x)) i = r * p.1.2 (x i) := fun i => by
      rw [← z, e, map_mul, ← ArtinGaloisNs82.matrix_linear_eq_lem_10858]; rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 y.1
    exact ⟨_ * r, funext fun j => ((eq_inv_mul_iff_mul_eq₀ (left_ne_zero_of_mul (z i ▸ mul_ne_zero abelianHeightsDef_526
      ((map_ne_zero _).2 hi)))).2 (z j)).trans (mul_assoc _ _ _).symm⟩
  choose A hA using this
  have matrix_linear_le_lem_2040 := (MatrixLinearNs2764.all Finset.univ fun p _ => hA p).mono (up _ k ((Fintype.card_subtype_le _).trans (by
    simpa [sq, NumberField.Embeddings.card] using le 1 2 (by omega) (by omega)))) subset_rfl fun x _ h p => h p (Finset.mem_univ p)
  obtain ⟨u, fr⟩ := submodule_eq_lem_74 ((g _ (by omega)).convex_measure_eq_lem_2 matrix_linear_le_lem_2040)
  let K₁ : IntermediateField ℚ K := (⨅ p : {p : (K →+* ArtinGaloisStruct462) × (K →+* ArtinGaloisStruct462) // CoreArithmeticNs1748 p.1 p.2},
    p.1.1.eqLocusField p.1.2).toIntermediateField fun q => Subfield.mem_iInf.2 fun p => by
      simp [RingHom.mem_eqLocusField]
  replace t1 := t1 K₁ fun σ σ' h x y => Subfield.mem_iInf.1 y ⟨(σ, σ'), h⟩
  have polynomial_rings_le_lem_1078 : MatrixLinearNs2764 (W ^ (k + 1)) (CoreArithmeticNs170 (f.conj u u)) fun x => ∃ (c : K) (y : ArtinGaloisStruct14 K₁ 2), c ≠ 0 ∧ x = c • algebraMap K₁ K ∘ y :=
    (matrix_linear_le_lem_2040.matrix_linear_prop_of_mvpoly_poly_lem_16 u).mono le_rfl (artin_galois_eq_lem_636 u).le (by
      rintro _ - ⟨x, y, z, rfl⟩
      obtain ⟨c, v, c0, e, h⟩ := fr.linear_recurrence_le_lem _ _ A (fun p x h => h.2 p) ⟨y, z⟩ y.1
      exact ⟨c, fun i => ⟨v i, Subfield.mem_iInf.2 (h i)⟩, c0, e⟩)
  have PolynomialRingsNs994 : (2 * C + 4 : ℝ) ≤ U := by exact_mod_cast (show 2 * C + 4 ≤ U by omega)
  have C0 := C.cast_nonneg (α := ℝ)
  have lo' : AbelianHeightsNs112 (325 * U) (CoreArithmeticNs170 (f.conj u u)) := fun x y => ⟨y.1, by
    obtain ⟨x, z, rfl⟩ := (artin_galois_eq_lem_636 u).le y
    have := abelian_heights_le_lem_638 fr (fun x y => lo x y.1) x
    norm_num at this
    linarith [(lo x z).2]⟩
  replace g := fun n h => (g n h).matrix_linear_prop_of_mvpoly_poly_lem_16 u
  replace mvpolyPolySumDef_62 := mvpolyPolySumDef_62 u
  rw [← artin_galois_eq_lem_636] at g mvpolyPolySumDef_62
  generalize f.conj u u = f' at *
  generalize algebraMap K₁ K = ι at polynomial_rings_le_lem_1078
  have mvpoly_poly_det_exists_lem_2 : finrank ℚ K₁ ≤ finrank ℚ K := LinearMap.finrank_le_finrank_of_injective (f := K₁.val.toLinearMap)
    K₁.val.injective
  have s1 := up (δ ^ t) (k + 1) (by omega)
  obtain ⟨Φ, r, abelianHeightsDef_526, hΦ⟩ := (f'.abs_le_lem_10 t).core_arithmetic_prop_lem_28 ι (X := {y | ∃ (c : K) (z : ArtinGaloisStruct14 K₁ 2), (f'.abs_le_lem_10 t).arithmeticAction (ι ∘ y) = c • ι ∘ z})
    ((matrix_lt_lem_104 ι).1 (((g _ (by omega)).convex_measure_eq_lem_2 (polynomial_rings_le_lem_1078.core_arithmetic_eq_lem_264 ((artin_galois_eq_lem_8264 t).pull (by positivity) polynomial_rings_le_lem_1078))).smul (by
      rintro _ ⟨-, ⟨c, y, c0, rfl⟩, c', c1, -, c'', z, -, e⟩
      rw [ArtinGaloisNs82.convex_measure_eq_lem_5700, smul_smul, ← eq_inv_smul_iff₀ (mul_ne_zero c1 (pow_ne_zero _ c0)), smul_smul] at e
      exact ⟨c⁻¹, inv_ne_zero c0, y, ⟨_, z, e⟩, (inv_smul_smul₀ c0 _).symm⟩))) fun _ h => h
  have lo₁ : AbelianHeightsNs112 (325 * U) {y | ι ∘ y ∈ CoreArithmeticNs170 f'} := fun y h =>
    ⟨fun z => h.1 (by rw [z]; exact funext fun _ => map_zero ι), (log_height_eq_zero_lem_26 ι y).symm.trans_le (lo' _ h).2⟩
  obtain ⟨v, G, m, n, g1, g2, coreArithmeticDef_2204⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 K₁ Φ _ _ _ (by
      have CoreArithmeticNs2152 : (0 : ℝ) < W := by exact_mod_cast CoreArithmeticNs1616
      have witt_subspace_eq_lem_336 : (b * finrank ℚ K₁ ^ b : ℝ) ≤ b * finrank ℚ K ^ b := by gcongr
      have core_arithmetic_exists_lem_182 : (b * finrank ℚ K ^ b : ℝ) ≤ U := by exact_mod_cast (le b b (by omega) (by omega)).trans (p0.trans hU)
      have matrix_linear_ne_zero_lem_334 : (b * finrank ℚ K ^ b * (c * finrank ℚ K ^ c) : ℝ) ≤ W := by
        rw [mul_mul_mul_comm, ← pow_add]; exact_mod_cast le (b * c) (b + c) (by omega) (by omega)
      have core_arithmetic_exists_lem_1208 : (W * W ^ k : ℝ) ≤ U := by rw [← pow_succ']; exact_mod_cast hU
      refine (mul_le_mul_of_nonneg_left (add_le_add_right t1 1) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right witt_subspace_eq_lem_336 (by positivity)).trans ?_)
      rw [mul_add, ← mul_assoc]
      linarith [mul_le_mul_of_nonneg_right matrix_linear_ne_zero_lem_334 (show (0 : ℝ) ≤ U / W + W ^ k by positivity), mul_div_cancel₀ (U : ℝ) CoreArithmeticNs2152.ne'])
    (fun y h => ⟨1, one_ne_zero, by
      change ι ∘ _ ∈ CoreArithmeticNs170 f'
      convert artin_galois_mem_lem_944 abelianHeightsDef_526 _ (artin_galois_mem_lem_516 t _ h) using 1
      rw [one_smul]
      exact funext fun i => (matrix_linear_iff_of_mvpoly_poly_lem_4 _ _ _).symm.trans (by rw [hΦ, map_mul, eval_C]; rfl)⟩) lo₁ lo₁
  have core_arithmetic_le_lem_1400 : MatrixLinearNs2764 (W ^ (k + 1 + 1)) (CoreArithmeticNs170 (f'.conj (v.map ι) (v.map ι))) fun x => ht x ≤ (650 * (C + 1 : ℝ))⁻¹ * (325 * U) :=
    ((polynomial_rings_le_lem_1078.core_arithmetic_eq_lem_264 (q := fun x => eval x (map ι G) ≠ 0) ⟨_, m, (map_ne_zero_iff _ (map_injective ι ι.injective)).2 n,
      g1.map ι, g2, fun _ _ => id⟩).matrix_linear_prop_of_mvpoly_poly_lem_16 (v.map ι)).mono (by omega) (artin_galois_eq_lem_636 _).le (by
      rintro _ - ⟨_, h, ⟨⟨c, y, c0, rfl⟩, z⟩, rfl⟩
      rw [matrix_linear_eq_lem_136 (g1.map ι), matrix_linear_iff_of_mvpoly_poly_lem_4] at z
      rw [mulVec_smul, finrank_lt_lem_86, log_height_eq_lem_22 _ c0, ← show ι ∘ (v.1 *ᵥ y) = (v.map ι).1 *ᵥ (ι ∘ y) from
        funext (ι.map_mulVec _ y), log_height_eq_zero_lem_26]
      exact coreArithmeticDef_2204 y (inv_smul_smul₀ c0 (ι ∘ y) ▸ artin_galois_mem_lem_944 (inv_ne_zero c0) _ h :) ((map_ne_zero ι).1 (right_ne_zero_of_mul z)))
  have s2 := up δ (k + 1 + 1) (by omega)
  have := submoduleSubmoduleDef abelianHeightsDef_210 core_arithmetic_le_lem_1400 (artin_galois_eq_lem_636 (f := f') (v.map ι) ▸ (g _ (by omega)).matrix_linear_prop_of_mvpoly_poly_lem_16 _)
  rw [artin_galois_eq_lem_636, ← hC] at this
  have := mvpolyPolySumDef_62 _ (U - 1) fun x y => ⟨(this x y).1, (this x y).2.trans (by
    have : C * ((650 * (C + 1 : ℝ))⁻¹ * (325 * U)) ≤ U / 2 := by
      rw [mul_left_comm, inv_mul_le_iff₀ (by positivity)]
      linarith
    rw [Nat.cast_pred (by omega)]
    linarith)⟩
  omega

theorem artin_galois_eq_lem_7926 : IsArtinGaloisEqPred238 := by
  intro core_arithmetic_eq_lem_3926 ch sl δ abelianHeightsDef_210
  obtain ⟨c₁, κ, core_arithmetic_eq_lem_3926⟩ := core_arithmetic_eq_lem_3926 δ abelianHeightsDef_210
  obtain ⟨q, c₂, ch⟩ := ch δ abelianHeightsDef_210
  obtain ⟨lam, c₃, l1, sl⟩ := sl q
  refine ⟨c₂ * (c₁ + c₃ + 1) ^ c₂, (κ + c₃) * c₂, fun K _ _ f S h => not_lt.1 fun n => ?_⟩
  have d1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  obtain ⟨G, m, a, b, c, d⟩ := core_arithmetic_eq_lem_3926 K f
  obtain ⟨H₀, hH⟩ := ch K f _ (c₃ * finrank ℚ K ^ c₃) S (not_not.2 ⟨G, m, a, b, c, fun x y z => z (d x y.1 y.2)⟩) h
    (lt_of_le_of_lt (by
      rw [mul_assoc, pow_mul, ← mul_pow, add_mul, add_mul, one_mul]
      gcongr
      exacts [Nat.le_add_right _ _, Nat.le_add_left _ _, Nat.one_le_pow _ _ d1]) n)
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (c₃ * (finrank ℚ K : ℝ) ^ c₃ * max H₀ 1) l1
  obtain ⟨C, hC⟩ := hH T
  obtain ⟨H, -, h1, h2, -⟩ := sl K T C _ (le_max_right H₀ 1) fun ν a x y =>
    ⟨(hC ν a x y).1, (hC ν a x y).2.trans (le_max_left _ _)⟩
  exact (h2.trans_lt hT).not_ge (le_mul_of_one_le_left (by positivity) h1)

end ArtinGaloisNs2890
