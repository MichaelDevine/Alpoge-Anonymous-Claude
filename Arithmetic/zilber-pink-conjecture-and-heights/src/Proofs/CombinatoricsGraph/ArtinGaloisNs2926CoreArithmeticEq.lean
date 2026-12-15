import Proofs.CoreArithmetic.MatrixLinearNs2616WittSubspaceWeight
import Proofs.ComplexAnalytic.LComplexAnalyticExists
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.MatrixLinearNs832 PureShimura.L
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 WittSubspaceNs24)

section
variable {P Q : ∀ p, CoreArithmeticNs226 p → Prop} {p : ℕ} {v : CoreArithmeticNs226 p} {a x : ℂ}
theorem core_arithmetic_eq_of_prime_lem_18 (h : ComplexAnalyticNs6 P) (k : ∀ p v, p.Prime → P p v → Q p v) : ComplexAnalyticNs6 Q :=
  let ⟨K, f, N, a, b⟩ := h; ⟨K, f, N, a, fun p c d V l l' s => k p _ c (b p c d V l l' s)⟩
theorem core_arithmetic_eq_lem_14050 (h : ComplexAnalyticNs6 P) (k : ComplexAnalyticNs6 Q) : ComplexAnalyticNs6 fun p v => P p v ∧ Q p v :=
  let ⟨K, _, M, a, b⟩ := h; let ⟨K', _, N, c, d⟩ := k
  ⟨K ⊔ K', inferInstance, M * N, Nat.mul_pos a c, fun p i j V l l' s =>
    ⟨b p i (mt (·.mul_right N) j) V l l' fun x m => s x (le_sup_left (a := K) m),
      d p i (mt (·.mul_left M) j) V l l' fun x m => s x (le_sup_right (b := K') m)⟩⟩
theorem prime_eq_lem_224 (h : PolynomialRingsNs402 P) : ComplexAnalyticNs6 P := ⟨⊥, inferInstance, h.imp fun _ a => ⟨a.1, fun p c d V l l' _ => a.2 p c d V l l'⟩⟩
theorem combinatorics_graph_lt_lem_456 (N : ℕ) : ComplexAnalyticNs6 fun p _ => N < p :=
  prime_eq_lem_224 ⟨_, N.factorial_pos, fun _ c d _ _ _ => not_le.1 (mt c.dvd_factorial.2 d)⟩
theorem matrix_linear_eq_lem_5428 (K : CoreArithmeticNs2402) (f : FiniteDimensional ℚ K) : ComplexAnalyticNs6 fun p v => ConvexMeasureNs1308 K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
theorem matrix_linear_prop_of_prime_lem_28 {ι : Type} [Finite ι] {P : ι → ∀ p, CoreArithmeticNs226 p → Prop} (h : ∀ i, ComplexAnalyticNs6 (P i)) : ComplexAnalyticNs6 fun p v => ∀ i, P i p v := by
  have k : ∀ s : Finset ι, ComplexAnalyticNs6 fun p v => ∀ i ∈ s, P i p v := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact core_arithmetic_eq_of_prime_lem_18 (combinatorics_graph_lt_lem_456 0) fun _ _ _ _ _ m => absurd m (Finset.notMem_empty _)
    | cons i s _ e => exact core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (h i) e) fun _ _ _ a => (Finset.forall_mem_cons _ _).2 a
  have := Fintype.ofFinite ι
  exact core_arithmetic_eq_of_prime_lem_18 (k .univ) fun _ _ _ a i => a i (Finset.mem_univ i)
theorem witt_subspace_le_of_fin_place_ideal_lem_2 (h : x ∈ v.V) : v.V.valuation x ≤ 1 := (v.V.valuation_le_one_iff x).2 h
theorem val_lt_lem_176 (h : v.V.valuation x ≤ 1) : x ∈ v.V := (v.V.valuation_le_one_iff x).1 h
theorem matrix_linear_le_lem_2338 (h : x ∈ v.V) (k : v.V.valuation a < 1) : v.V.valuation (a * x) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' (witt_subspace_le_of_fin_place_ideal_lem_2 h)).trans_lt k
theorem prime_exists_lem_40 (hp : p.Prime) {k : ℤ} (h : v.V.valuation k < 1) : (p : ℤ) ∣ k := by_contra fun n => by
  obtain ⟨s, t, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 n
  have := v.V.valuation.map_add_lt (matrix_linear_le_lem_2338 (intCast_mem _ s) v.lt) (matrix_linear_le_lem_2338 (intCast_mem _ t) h)
  rw [show (p : ℂ) * s + k * t = 1 by exact_mod_cast (by linear_combination e : (p : ℤ) * s + k * t = 1), map_one] at this
  exact lt_irrefl _ this
theorem val_mem_of_prime_lem (hp : p.Prime) {k : ℤ} (h : ¬ (p : ℤ) ∣ k) : v.V.valuation k = 1 :=
  (witt_subspace_le_of_fin_place_ideal_lem_2 (intCast_mem _ k)).eq_of_not_lt (mt (prime_exists_lem_40 hp) h)
theorem combinatorics_graph_mem_lem_164 (h : IsAlgebraic ℚ a) : ComplexAnalyticNs6 fun _ v => a ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine prime_eq_lem_224 ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V _ l => ?_⟩
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  have := witt_subspace_le_of_fin_place_ideal_lem_2 (v := ⟨V, l⟩) (show algebraMap V ℂ y ∈ V from y.2)
  rw [e, zsmul_eq_mul, map_mul, val_mem_of_prime_lem a (mt Int.natCast_dvd.1 b), one_mul] at this
  exact val_lt_lem_176 this
theorem val_eq_lem_82 (h : IsAlgebraic ℚ a) (n : a ≠ 0) : ComplexAnalyticNs6 fun _ v => v.V.valuation a = 1 :=
  core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (combinatorics_graph_mem_lem_164 h) (combinatorics_graph_mem_lem_164 h.inv)) fun _ v _ k => (witt_subspace_le_of_fin_place_ideal_lem_2 k.1).eq_of_not_lt fun l => by
    have := matrix_linear_le_lem_2338 k.2 l
    rw [mul_inv_cancel₀ n, map_one] at this
    exact lt_irrefl _ this

def ArtinGaloisNs912 (v : CoreArithmeticNs226 p) : Subring ℂ where
  carrier := {x | ∃ k : ℤ, ∃ y ∈ v.V, x = k + p * y}
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  one_mem' := ⟨1, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨k, y, m, rfl⟩ ⟨k', y', m', rfl⟩
    exact ⟨k + k', y + y', add_mem m m', by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨k, y, m, rfl⟩
    exact ⟨-k, -y, neg_mem m, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨k, y, m, rfl⟩ ⟨k', y', m', rfl⟩
    exact ⟨k * k', k * y' + y * (k' + p * y'), add_mem (mul_mem (intCast_mem _ k) m')
      (mul_mem m (add_mem (intCast_mem _ k') (mul_mem (natCast_mem _ p) m'))), by push_cast; ring⟩
theorem prime_val_exists_lem_2 : ArtinGaloisNs912 v ≤ v.V.toSubring := by
  rintro _ ⟨k, y, m, rfl⟩
  exact add_mem (intCast_mem v.V k) (mul_mem (natCast_mem v.V p) m)
theorem combinatorics_graph_exists_of_prime_val_lem (hp : p.Prime) (h : x ∈ ArtinGaloisNs912 v) (l : v.V.valuation x < 1) : ∃ y ∈ v.V, x = p * y := by
  obtain ⟨k, y, m, rfl⟩ := h
  obtain ⟨j, rfl⟩ := prime_exists_lem_40 (v := v) (k := k) hp (by simpa using v.V.valuation.map_sub_lt l (matrix_linear_le_lem_2338 m v.lt))
  exact ⟨j + y, add_mem (intCast_mem _ j) m, by push_cast; ring⟩
theorem combinatorics_graph_ne_zero_of_prime_val_lem (hp : p.Prime) (h : x ∈ ArtinGaloisNs912 v) (l : v.V.valuation x = 1) : x⁻¹ ∈ ArtinGaloisNs912 v := by
  have n : x ≠ 0 := fun e => by simp [e] at l
  obtain ⟨k, y, m, e⟩ := h
  obtain ⟨s, t, b⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 (show ¬ _ ∣ k by
    rintro ⟨j, rfl⟩
    refine (matrix_linear_le_lem_2338 (add_mem (intCast_mem _ j) m) v.lt).ne (Eq.trans (congrArg _ ?_) l)
    rw [e]; push_cast; ring)
  have b' : (s : ℂ) * p + t * k = 1 := by exact_mod_cast b
  refine ⟨t, x⁻¹ * (s - t * y), mul_mem (val_lt_lem_176 (by simp [l])) (sub_mem (intCast_mem _ s) (mul_mem (intCast_mem _ t) m)), ?_⟩
  field_simp
  linear_combination -b' - t * e
theorem val_lt_of_mvpoly_poly_lem_10 (a : v.V) : IsLocalRing.residue v.V a = 0 ↔ v.V.valuation (a : ℂ) < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (v.V.valuation_lt_one_iff a)
theorem matrix_linear_eventually_lem_106 (hp : p.Prime) : CharP (IsLocalRing.ResidueField v.V) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (IsLocalRing.residue v.V) p).symm.trans ((val_lt_of_mvpoly_poly_lem_10 _).2 v.lt))
open Polynomial in
theorem sum_exists_lem_6 (n : ℕ) : ∀ f : ℤ[X], f.natDegree = n → f ≠ 0 → aeval a f = 0 → ∃ g : ℤ[X], aeval a g = 0 ∧ aeval a g.derivative ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f d linear_recurrence_eq_lem_96 z
  by_cases e : aeval a f.derivative = 0
  · have k : f.natDegree ≠ 0 := fun k => by
      rw [eq_C_of_natDegree_eq_zero k] at z linear_recurrence_eq_lem_96
      exact linear_recurrence_eq_lem_96 (by simpa using z)
    exact ih _ (d ▸ natDegree_derivative_lt k) _ rfl (mt derivative_eq_zero.1 k) e
  · exact ⟨f, z, e⟩
open Polynomial IntermediateField in
theorem combinatorics_graph_mem_lem_370 (h : IsAlgebraic ℚ a) : ComplexAnalyticNs6 fun _ v => a ∈ ArtinGaloisNs912 v := by
  obtain ⟨f, linear_recurrence_eq_lem_96, z⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h
  obtain ⟨g, z, n⟩ := sum_exists_lem_6 _ f rfl linear_recurrence_eq_lem_96 z
  have al : IsAlgebraic ℚ (aeval a g.derivative) := mem_algebraicClosure_iff.1 (by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => zsmul_mem (pow_mem (mem_algebraicClosure_iff.2 h) i) _)
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (matrix_linear_eq_lem_5428 ℚ⟮a⟯ (adjoin.finiteDimensional h.isIntegral)) (core_arithmetic_eq_lem_14050 (combinatorics_graph_mem_lem_164 h) (val_eq_lem_82 al n))) fun p v hp ⟨s, m, u⟩ => ?_
  have := Fact.mk hp
  have := matrix_linear_eventually_lem_106 (v := v) hp
  obtain ⟨k, e⟩ := (bot_le (a := (ZMod.castHom (dvd_refl p) _).fieldRange)) ((Subfield.mem_bot_iff_pow_eq_self _ p
    (x := IsLocalRing.residue v.V ⟨a, m⟩)).2 (by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, val_lt_of_mvpoly_poly_lem_10]; exact s a (mem_adjoin_simple_self ℚ a) m))
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
  rw [map_intCast, ← map_intCast (IsLocalRing.residue v.V), ← sub_eq_zero, ← map_sub, val_lt_of_mvpoly_poly_lem_10] at e
  obtain ⟨κ, b⟩ := (g.map (algebraMap ℤ v.V)).binomExpansion ⟨a, m⟩ (k - ⟨a, m⟩)
  have b' := congrArg (v.V.subtype.toIntAlgHom) b
  simp only [derivative_map, eval_map_algebraMap, add_sub_cancel, map_add, map_mul, map_pow, ← aeval_algHom_apply, map_intCast, map_sub] at b'
  change _ = aeval a g + aeval a (derivative g) * (k - a) + κ * (k - a) ^ 2 at b'
  change v.V.valuation (k - a) < 1 at e
  rw [z, show aeval (k : ℂ) g = (eval k g : ℤ) from aeval_algebraMap_apply_eq_algebraMap_eval k g] at b'
  have w : v.V.valuation (aeval a (derivative g) + (k - a) * κ) = 1 :=
    (v.V.valuation.map_add_eq_of_lt_left (u ▸ matrix_linear_le_lem_2338 κ.2 e)).trans u
  obtain ⟨j, c⟩ := prime_exists_lem_40 (v := v) (k := eval k g) hp (by
    refine Eq.trans_lt (congrArg _ ?_) (matrix_linear_le_lem_2338 (val_lt_lem_176 w.le) e)
    rw [b']; ring)
  have n' : aeval a (derivative g) + (k - a) * κ ≠ 0 := fun e => by simp [e] at w
  refine ⟨k, -(j * (aeval a (derivative g) + (k - a) * κ)⁻¹), neg_mem (mul_mem (intCast_mem _ j) (val_lt_lem_176 (by simp [w]))), ?_⟩
  rw [c] at b'
  push_cast at b'
  field_simp
  linear_combination b'
end

section
variable {A : Type} [CommRing A] {S : Subring A} {l m o : Type} {n : ℕ}
def MatrixLinearNs36 (S : Subring A) (M : Matrix l m A) : Prop := ∀ i j, M i j ∈ S
def mvpolyPolyDef_780 (S : Subring A) (x : l → A) : Prop := ∀ i, x i ∈ S
variable {M M' : Matrix l m A} {x : m → A}
theorem MatrixLinearNs36.add (h : MatrixLinearNs36 S M) (k : MatrixLinearNs36 S M') : MatrixLinearNs36 S (M + M') := fun i j => add_mem (h i j) (k i j)
theorem MatrixLinearNs36.core_arithmetic_prop_lem_12 (h : MatrixLinearNs36 S M) (k : MatrixLinearNs36 S M') : MatrixLinearNs36 S (M - M') := fun i j => sub_mem (h i j) (k i j)
theorem MatrixLinearNs36.smul (h : MatrixLinearNs36 S M) {t : A} (k : t ∈ S) : MatrixLinearNs36 S (t • M) := fun i j => mul_mem k (h i j)
theorem MatrixLinearNs36.le {S' : Subring A} (h : MatrixLinearNs36 S M) (k : S ≤ S') : MatrixLinearNs36 S' M := fun i j => k (h i j)
theorem MatrixLinearNs36.ad {L : MatrixMatrixSumStruct n} {x : Fin n → A} (h : mvpolyPolyDef_780 S x) : MatrixLinearNs36 S (ad L A x) := fun i j => by
  rw [PureShimura.ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)
variable [Fintype m]
theorem MatrixLinearNs36.mul {N : Matrix m o A} (h : MatrixLinearNs36 S M) (k : MatrixLinearNs36 S N) : MatrixLinearNs36 S (M * N) := fun i j => sum_mem fun a _ => mul_mem (h i a) (k a j)
theorem MatrixLinearNs36.suppCoeffDef (h : MatrixLinearNs36 S M) (k : mvpolyPolyDef_780 S x) : mvpolyPolyDef_780 S (M *ᵥ x) := fun i => sum_mem fun a _ => mul_mem (h i a) (k a)
variable [DecidableEq m] {M : Matrix m m A}
omit [Fintype m] in
theorem MatrixLinearNs36.mvpoly_poly_eq_lem : MatrixLinearNs36 S (1 : Matrix m m A) := fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem MatrixLinearNs36.det (h : MatrixLinearNs36 S M) : M.det ∈ S := by
  rw [det_apply']; exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)
theorem MatrixLinearNs36.IsSubmoduleMatrixMatrixIffPred (h : MatrixLinearNs36 S M) {t : A} (k : t ∈ S) (e : t * M.det = 1) (b : mvpolyPolyDef_780 S (M *ᵥ x)) : mvpolyPolyDef_780 S x := fun i => by
  have : x = t • cramer M (M *ᵥ x) := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, smul_smul, e, one_mulVec, one_smul]
  rw [this]
  refine mul_mem k (MatrixLinearNs36.det fun a c => ?_)
  rw [updateCol_apply]; split_ifs; exacts [b a, h a c]
end

theorem SchemesCurvesNs32 {ι Y : Type} [Fintype ι] (μ : Y → ι → ℚ) : ∃ (J : Type) (_ : Fintype J) (a : J → Y) (Λ : Matrix J ι ℚ),
    ∀ y, μ y = ∑ j, (Λ *ᵥ μ y) j • μ (a j) := by
  classical
  obtain ⟨b, s, e, i⟩ := exists_linearIndependent ℚ (Set.range μ)
  have := i.finite
  have := Fintype.ofFinite b
  choose a ha using fun j : b => s j.2
  obtain ⟨g, k⟩ := (Fintype.linearCombination ℚ (Subtype.val : b → _)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun c e => funext (Fintype.linearIndependent_iff.1 i c e))
  refine ⟨b, inferInstance, a, LinearMap.toMatrix' g, fun y => ?_⟩
  obtain ⟨c, h⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ (v := (Subtype.val : b → _)) (x := μ y)).1 (by
    rw [Subtype.range_val, e]; exact Submodule.subset_span ⟨y, rfl⟩)
  rw [LinearMap.toMatrix'_mulVec, show g (μ y) = c from h ▸ LinearMap.congr_fun k c]
  simp only [ha, h]
theorem det_sum_prod_eq_lem_2 {n : ℕ} (T q Y r : CoreArithmeticNs1920 n ℂ) : ∃ c : (Fin n → Fin n × Fin n) → ℂ, ∀ B : CoreArithmeticNs1920 n ℂ,
    (T * B * q + Y * B * r).det = ∑ f, c f * ∏ i, B (f i).1 (f i).2 := by
  refine ⟨fun f => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∏ i, (T (σ i) (f i).1 * q (f i).2 i + Y (σ i) (f i).1 * r (f i).2 i), fun B => ?_⟩
  have e : ∀ a b, (T * B * q + Y * B * r) a b = ∑ t : Fin n × Fin n, (T a t.1 * q t.2 b + Y a t.1 * r t.2 b) * B t.1 t.2 := fun a b => by
    simp only [Matrix.add_apply, mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [det_apply', e]
  simp only [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]
  exact Finset.sum_comm
theorem count_2 {F J : Type} [Field F] [Fintype J] (S : Finset F) {k d : ℕ} (Q : J → MvPolynomial (Fin k) F) (h : ∀ j, Q j ≠ 0)
    (b : ∀ j, (Q j).totalDegree ≤ d) (c : Fintype.card J * d < S.card) : ∃ Z : Finset (Option J × (Fin k → F)), Z.card < 2 * S.card ^ k ∧
      ∀ u, (∀ i, u i ∈ S) → (none, u) ∈ Z ∧ ∀ j, MvPolynomial.eval u (Q j) = 0 → (some j, u) ∈ Z := by
  classical
  have s0 : 0 < S.card := (Nat.zero_le _).trans_lt c
  let N := fun j => (Fintype.piFinset fun _ : Fin k => S).filter fun f => MvPolynomial.eval f (Q j) = 0
  have e : ∀ j, (N j).card * S.card ≤ d * S.card ^ k := fun j => by
    have := MvPolynomial.schwartz_zippel_totalDegree (h j) S
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
    exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul_right _ (b j))
  refine ⟨(Fintype.piFinset fun _ => S).image (none, ·) ∪ Finset.univ.biUnion fun j => (N j).image (some j, ·), ?_, fun u m =>
    ⟨by simp [m], fun j z => by simp [N, m, z]⟩⟩
  refine ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le)))).trans_lt ?_
  rw [Fintype.card_piFinset_const, two_mul, add_lt_add_iff_left]
  refine lt_of_mul_lt_mul_right (a := S.card) ?_ s0.le
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => e j).trans_lt ?_
  rw [smul_eq_mul, ← mul_assoc, mul_comm (_ ^ k)]
  exact mul_lt_mul_of_pos_right c (by positivity)

section
variable {D : PolynomialRingsNs280} {p d d' M n : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ} {v : CoreArithmeticNs226 p}
theorem matrix_eq_lem_1324 (A B : CoreArithmeticNs1920 n ℤ) : matrixMatrixDef_106 (A * B) = matrixMatrixDef_106 A * matrixMatrixDef_106 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_eq_lem_350 : matrixMatrixDef_106 (1 : CoreArithmeticNs1920 n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem matrix_eq_lem_362 : Function.Injective (matrixMatrixDef_106 : CoreArithmeticNs1920 n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem matrix_eq_lem_2252 (α β : CoreArithmeticNs1920 n ℚ) : coeff_deg_sum_mem_lem (α * β) = coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_mem_lem_142 : coeff_deg_sum_mem_lem (1 : CoreArithmeticNs1920 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem core_arithmetic_eq_lem_9512 (α β : CoreArithmeticNs1920 D.n ℚ) (y) : mvpoly_poly_eq_lem_4 (α * β) y = mvpoly_poly_eq_lem_4 α (mvpoly_poly_eq_lem_4 β y) := (congrArg (· *ᵥ y) (matrix_eq_lem_2850 α β)).trans (mulVec_mulVec ..).symm
theorem matrix_linear_ne_zero_lem_240 (y) : mvpoly_poly_eq_lem_4 (1 : CoreArithmeticNs1920 D.n ℚ) y = y := (congrArg (· *ᵥ y) matrix_eq_lem_870).trans (one_mulVec y)
theorem sum_mem_lem_286 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) :=
  ⟨L.MatrixLinearNs2814.mul h.1 h'.1, fun y a => Set.mem_of_eq_of_mem (core_arithmetic_eq_lem_9512 α β y) (h.2 _ (h'.2 y a))⟩
theorem coeff_eq_zero_lem_218 : D.Hom D 1 := ⟨fun x => by simp, fun y a => Set.mem_of_eq_of_mem (matrix_linear_ne_zero_lem_240 y) a⟩
theorem artin_galois_iff_lem_806 {α : CoreArithmeticNs1920 n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, matrixMatrixDef_106 A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem complex_analytic_iff_lem_66 : ArtinGaloisNs3002 D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, matrixMatrixDef_106 A = (d : ℚ) • α) ∧
    ∃ A, matrixMatrixDef_106 A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨artin_galois_iff_lem_806.2 h4 i j, artin_galois_iff_lem_806.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, artin_galois_iff_lem_806.1 fun i j => (h4 i j).1, artin_galois_iff_lem_806.1 fun i j => (h4 j i).2⟩
theorem core_arithmetic_eq_lem_13728 (h : ArtinGaloisNs3002 D D d α) : α * α⁻¹ = 1 := (complex_analytic_iff_lem_66.1 h).2.1
theorem core_arithmetic_eq_lem_21856 (h : ArtinGaloisNs3002 D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (core_arithmetic_eq_lem_13728 h)
theorem combinatorics_graph_eq_lem_4208 (h : ArtinGaloisNs3002 D D d α) : α⁻¹⁻¹ = α := inv_eq_right_inv (core_arithmetic_eq_lem_21856 h)
theorem core_arithmetic_eq_lem_25606 (h : ArtinGaloisNs3002 D D d α) : ArtinGaloisNs3002 D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := complex_analytic_iff_lem_66.1 h
  exact ⟨h0, h3, _, h2, h1, core_arithmetic_eq_lem_21856 h, fun i j => ⟨artin_galois_iff_lem_806.2 h5 i j, artin_galois_iff_lem_806.2 h4 j i⟩⟩
theorem complex_analytic_prop_lem_10 (h : ArtinGaloisNs3002 D D d α) (h' : ArtinGaloisNs3002 D D d' β) : ArtinGaloisNs3002 D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := complex_analytic_iff_lem_66.1 h
  obtain ⟨matrixLinearDef_936, g1, g2, coreArithmeticDef_2204, ⟨A', artin_galois_eq_lem_10278⟩, B', artin_galois_eq_lem_1364⟩ := complex_analytic_iff_lem_66.1 h'
  rw [complex_analytic_iff_lem_66, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 matrixLinearDef_936, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], sum_mem_lem_286 h2 g2, sum_mem_lem_286 coreArithmeticDef_2204 h3,
    ⟨A * A', by rw [matrix_eq_lem_1324, h4, artin_galois_eq_lem_10278, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [matrix_eq_lem_1324, h5, artin_galois_eq_lem_1364, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem matrix_iff_lem_14 (h : 0 < d) : ArtinGaloisNs3002 D D d 1 := ⟨h, coeff_eq_zero_lem_218, 1, coeff_eq_zero_lem_218, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem matrix_linear_eq_lem_3484 (h : ArtinGaloisNs3002 D D d α) : coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem α⁻¹ = 1 := by rw [← matrix_eq_lem_2252, core_arithmetic_eq_lem_13728 h, matrix_mem_lem_142]
theorem matrix_eq_lem_1966 (h : ArtinGaloisNs3002 D D d α) : coeff_deg_sum_mem_lem α⁻¹ * coeff_deg_sum_mem_lem α = 1 := by rw [← matrix_eq_lem_2252, core_arithmetic_eq_lem_21856 h, matrix_mem_lem_142]
theorem matrix_eq_lem_2728 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : mvpoly_poly_eq_lem_4 (matrixMatrixDef_106 γ.1) y = arithmeticAction γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem matrix_sum_eq_lem_132 {L : MatrixMatrixSumStruct n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : IsPolynomialRingsEqPred490 n R) : (ad L R x).map f = ad L S (f ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, map_sum]
theorem artin_galois_eq_lem_3544 (h : ArtinGaloisNs3002 D D d α) {A B : CoreArithmeticNs1920 D.n ℤ} (e : matrixMatrixDef_106 A = α) (e' : matrixMatrixDef_106 B = α⁻¹) : ∃ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := complex_analytic_iff_lem_66.1 h
  have i : A * B = 1 := matrix_eq_lem_362 (by rw [matrix_eq_lem_1324, e, e', h1, matrix_eq_lem_350])
  let γ : matrixLinearDef_768 D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, arithmeticAction γ y = mvpoly_poly_eq_lem_4 α y := fun y => e ▸ (matrix_eq_lem_2728 γ y).symm
  have z : ∀ x, matrixMatrixDef_106 (ad D.L ℤ x) = ad D.L ℚ (submoduleDef_248 x) := matrix_sum_eq_lem_132 (Int.castRingHom ℚ)
  refine ⟨γ, ⟨fun x => matrix_eq_lem_362 ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((core_arithmetic_eq_lem_9512 _ _ y).symm.trans (by rw [h1, matrix_linear_ne_zero_lem_240]))⟩⟩, rfl⟩
  rw [matrix_eq_lem_1324, matrix_eq_lem_1324, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem combinatorics_graph_eq_lem_2026 (h : ArtinGaloisNs3002 D D d α) : L.MatrixLinearNs2814 D.L (coeff_deg_sum_mem_lem α) := fun x => by
  have e : ∀ i, coeff_deg_sum_mem_lem α * matrixDef_478 D.L ℂ (Pi.single i 1) = matrixDef_478 D.L ℂ (coeff_deg_sum_mem_lem α *ᵥ Pi.single i 1) * coeff_deg_sum_mem_lem α := fun i => by
    have := congrArg coeff_deg_sum_mem_lem (h.2.1.1 (Pi.single i 1))
    rw [matrix_eq_lem_2252, matrix_eq_lem_2252] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (matrix_sum_eq_lem_132 (Rat.castHom ℂ) _).symm)).trans
      (this.trans (congrArg (· * coeff_deg_sum_mem_lem α) ((matrix_sum_eq_lem_132 (Rat.castHom ℂ) _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
    · simp
  rw [matrix_linear_eq_lem_13338, matrix_linear_eq_lem_13338, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem matrix_prime_coprime_eq_lem (α : CoreArithmeticNs1920 D.n ℚ) (y) : mvpoly_poly_eq_lem_10 (mvpoly_poly_eq_lem_4 α y) = coeff_deg_sum_mem_lem α *ᵥ mvpoly_poly_eq_lem_10 y :=
  (matrix_linear_eq_of_matrix_lem_1158 _ y).trans (congrArg (· *ᵥ mvpoly_poly_eq_lem_10 y) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
theorem combinatorics_graph_eq_of_prime_coprime_lem (hp : p.Prime) (c : d.Coprime p) (h : ArtinGaloisNs3002 D D d α) : MatrixLinearNs36 (ArtinGaloisNs912 v) (coeff_deg_sum_mem_lem α) := fun i j => by
  obtain ⟨d0, -, -, -, ⟨A, e⟩, -⟩ := complex_analytic_iff_lem_66.1 h
  have k := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  have := mul_mem (combinatorics_graph_ne_zero_of_prime_val_lem hp (intCast_mem (ArtinGaloisNs912 v) (d : ℤ)) (val_mem_of_prime_lem hp (mt Int.natCast_dvd_natCast.1
    (hp.coprime_iff_not_dvd.1 c.symm)))) (intCast_mem _ (A i j))
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at k
  rwa [k, Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 d0.ne')] at this
theorem matrix_linear_prop_lem_304 (hp : p.Prime) {α : CoreArithmeticNs1920 n ℚ} (h : MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem α)) (k : ℕ) : (∃ A, matrixMatrixDef_106 A = (p ^ k : ℚ) • α) → ∃ A, matrixMatrixDef_106 A = α := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro ⟨A, e⟩
    have : ∀ i j, (p : ℤ) ∣ A i j := fun i j => prime_exists_lem_40 (v := v) hp (by
      refine Eq.trans_lt (congrArg _ ?_) (matrix_linear_le_lem_2338 (mul_mem (pow_mem (natCast_mem _ p) k) (h i j)) v.lt)
      simpa [pow_succ', mul_assoc] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j))
    choose B b using this
    refine ih ⟨of B, Matrix.ext fun i j => mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) ?_⟩
    simpa [pow_succ', mul_assoc, b] using congrFun₂ e i j
theorem combinatorics_graph_eq_of_coprime_lem_2 (c : M.Coprime p) {A B : CoreArithmeticNs1920 n ℤ} (h : Eqv p M (matrixMatrixDef_106 A) (matrixMatrixDef_106 B)) : MatrixLinearNs774 M A B := fun i j => by
  obtain ⟨k, Z, e⟩ := h
  refine (Nat.isCoprime_iff_coprime.2 (c.pow_right k)).dvd_of_dvd_mul_left ⟨Z i j, ?_⟩
  have := congrFun₂ e i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, map_apply, smul_eq_mul] at this ⊢
  exact_mod_cast this
theorem tensor_liouville_eq_lem_148 {α β : CoreArithmeticNs1920 n ℚ} (h : Eqv p M α β) : Eqv p M β α :=
  let ⟨k, A, e⟩ := h; ⟨k, -A, by rw [← neg_sub, smul_neg, e, ← smul_neg]; exact congrArg _ (map_neg (Int.castRingHom ℚ).mapMatrix A).symm⟩
theorem matrix_eq_lem_2158 (k : ℤ) (A : CoreArithmeticNs1920 n ℤ) : matrixMatrixDef_106 (k • A) = (k : ℚ) • matrixMatrixDef_106 A := Matrix.ext fun i j => Int.cast_mul k (A i j)
theorem tensor_liouville_eq_lem_122 {α β γ : CoreArithmeticNs1920 n ℚ} (h : Eqv p M α β) (h' : Eqv p M β γ) : Eqv p M α γ :=
  let ⟨k, A, e⟩ := h; let ⟨k', A', e'⟩ := h'
  ⟨k + k', (p : ℤ) ^ k' • A + (p : ℤ) ^ k • A', by
    rw [show matrixMatrixDef_106 (_ + _) = matrixMatrixDef_106 _ + matrixMatrixDef_106 _ from map_add (Int.castRingHom ℚ).mapMatrix _ _, matrix_eq_lem_2158, matrix_eq_lem_2158]
    push_cast
    linear_combination (norm := module) (p : ℚ) ^ k' • e + (p : ℚ) ^ k • e'⟩
theorem convex_measure_eq_lem_458 {α β γ : CoreArithmeticNs1920 n ℚ} {j : ℕ} (g : ∃ A, matrixMatrixDef_106 A = ((p ^ j : ℕ) : ℚ) • γ) (h : Eqv p M α β) : Eqv p M (γ * α) (γ * β) :=
  let ⟨k, A, e⟩ := h; let ⟨B, b⟩ := g
  ⟨j + k, B * A, by rw [matrix_eq_lem_1324, b, ← mul_smul_comm, ← e, smul_mul_smul_comm, mul_sub, pow_add, Nat.cast_pow]⟩
theorem combinatorics_graph_eq_lem_4738 {α β γ : CoreArithmeticNs1920 n ℚ} {j : ℕ} (g : ∃ A, matrixMatrixDef_106 A = ((p ^ j : ℕ) : ℚ) • γ) (h : Eqv p M α β) : Eqv p M (α * γ) (β * γ) :=
  let ⟨k, A, e⟩ := h; let ⟨B, b⟩ := g
  ⟨k + j, A * B, by rw [matrix_eq_lem_1324, b, ← smul_mul_assoc, ← e, smul_mul_smul_comm, sub_mul, pow_add, Nat.cast_pow]⟩
theorem combinatorics_graph_eq_lem_1198 {α β : CoreArithmeticNs1920 n ℚ} {N : ℕ} (d : N ∣ M) (h : Eqv p M α β) : Eqv p N α β :=
  let ⟨k, A, e⟩ := h; let ⟨c, b⟩ := d
  ⟨k, (c : ℤ) • A, by rw [e, matrix_eq_lem_2158, smul_smul, b]; push_cast; rfl⟩
theorem artin_galois_le_lem_2804 (hp : p.Prime) (c : M.Coprime p) {j j' : ℕ} (h : ArtinGaloisNs3002 D D (p ^ j) α) (h' : ArtinGaloisNs3002 D D (p ^ j') β) (e : Eqv p M α β)
    (m : MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem (α⁻¹ * β))) (m' : MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem (β⁻¹ * α))) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, β = α * matrixMatrixDef_106 γ.1 := by
  have k := complex_analytic_prop_lem_10 (core_arithmetic_eq_lem_25606 h) h'
  obtain ⟨-, -, -, -, a, b⟩ := complex_analytic_iff_lem_66.1 k
  rw [← pow_add, Nat.cast_pow] at a b
  obtain ⟨A, a⟩ := matrix_linear_prop_lem_304 hp m _ a
  obtain ⟨B, b⟩ := matrix_linear_prop_lem_304 hp (by rwa [Matrix.mul_inv_rev, combinatorics_graph_eq_lem_4208 h]) _ b
  obtain ⟨γ, g, rfl⟩ := artin_galois_eq_lem_3544 k a b
  refine ⟨γ, Subgroup.subset_closure ⟨g, combinatorics_graph_eq_of_coprime_lem_2 c ?_⟩, by rw [a, ← mul_assoc, core_arithmetic_eq_lem_13728 h, one_mul]⟩
  rw [a, matrix_eq_lem_350, ← core_arithmetic_eq_lem_21856 h]
  exact convex_measure_eq_lem_458 (complex_analytic_iff_lem_66.1 h).2.2.2.2.2 (tensor_liouville_eq_lem_148 e)
theorem core_arithmetic_eq_of_coprime_lem (hp : p.Prime) {j : ℕ} (h : ArtinGaloisNs3002 D D (p ^ j) α) (k : MatrixLinearNs36 v.V.toSubring ((p : ℂ) • coeff_deg_sum_mem_lem α)) : ∃ A, matrixMatrixDef_106 A = (p : ℚ) • α :=
  let ⟨A, e⟩ := (complex_analytic_iff_lem_66.1 h).2.2.2.2.1
  matrix_linear_prop_lem_304 hp (fun i j => by simpa using k i j) j ⟨(p : ℤ) • A, by rw [matrix_eq_lem_2158, e, smul_comm]; push_cast; rfl⟩
theorem matrix_eq_lem_2872 {l m : Type} [Finite l] [Finite m] {A : Matrix l m ℂ} (h : MatrixLinearNs36 AlgebraicNumbers.toSubalgebra.toSubring A) : ComplexAnalyticNs6 fun _ v => MatrixLinearNs36 (ArtinGaloisNs912 v) A :=
  matrix_linear_prop_of_prime_lem_28 fun i => matrix_linear_prop_of_prime_lem_28 fun j => combinatorics_graph_mem_lem_370 (mem_algebraicClosure_iff.1 (h i j))
theorem combinatorics_graph_eq_of_matrix_lem_90 {l m : Type} (A : Matrix l m ℚ) : MatrixLinearNs36 AlgebraicNumbers.toSubalgebra.toSubring (A.map Rat.cast) := fun _ _ => SubfieldClass.ratCast_mem AlgebraicNumbers _
end

end PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
