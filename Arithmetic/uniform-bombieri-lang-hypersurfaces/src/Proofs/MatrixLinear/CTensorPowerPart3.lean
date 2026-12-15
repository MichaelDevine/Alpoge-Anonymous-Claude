import Proofs.PolynomialRings.UniformBoundsMatrixLinearNs556
import Proofs.MatrixLinear.CoreArithmeticNs24ConvexMeasureNs1340
import Proofs.ArtinGalois.ArtinGaloisNs1296ArtinGaloisStruct2
import Proofs.ArtinGalois.UniformBoundsSubmodule248
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs1104.C
open IntermediateField Set Submodule UniformBounds MatrixLinearNs2160.MatrixLinearNs718.J
open UniformBounds.MatrixLinearNs176.CoreArithmeticNs24 (ConvexMeasureNs1340)
open Fintype (card)
open DynamicalSetting (ArtinGaloisStruct462)
section
variable {F R ι τ : Type} [Field F] [Field R] [Algebra F R] [Fintype ι] [Fintype τ] {V : Submodule F R}
theorem tensorPower (o : 1 ∈ V) {a b : ℕ} (l : a ≤ b) : V ^ a ≤ V ^ b := pow_le_pow_right' (one_le.2 o) l
theorem prod_eq_lem_2 (o : 1 ∈ V) {y : ι → R} (h : ∀ i, y i ∈ V) {p : ℕ} (α : ι → Fin p) : ∏ i, y i ^ (α i).1 ∈ V ^ (card ι * p) := by
  classical
  have : ∀ s : Finset ι, ∏ i ∈ s, y i ^ (α i).1 ∈ V ^ (s.card * p) := fun s => s.induction_on (by simp) fun a s n q => by
    rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, add_mul, one_mul, add_comm, pow_add]
    exact mul_mem_mul (tensorPower o (α a).2.le (pow_mem_pow _ (h a) _)) q
  exact this _
theorem matrix_linear_le_lem_378 [DecidableEq ι] [DecidableEq τ] {p s j : ℕ} (C : R →+ R) (Z : ι ⊕ τ → R) (gen : ∀ g, ∃ h : (ι ⊕ τ → Fin p) → R, g = ∑ α, h α ^ p * ∏ i, Z i ^ (α i).1)
    (lin : ∀ a b, C (a ^ p * b) = a * C b) {b : R} (one : C b = 1) {B Q G H : Submodule F R} (mvpoly_poly_eq_lem_1986 : 1 ∈ B) (polynomial_rings_eq_lem_4406 : ∀ i, Z (.inl i) ∈ B) (v1 : 1 ∈ V) (v2 : ∀ i, Z (.inr i) ∈ V)
    {q η : R} (q0 : q ≠ 0) (val_fld_3528 : η ≠ 0) (mvpolyPolyMvpolyDef_106 : q ∈ Q) (h_mem_hyp_1502 : η ∈ H) (le : Q * (B ^ (card ι * (2 * s)) * V ^ ((card τ + 2) * s)) ≤ G) (e : p = s * j + (s + 1)) (l : (card τ + 2) * (s + 1) ≤ p)
    {N : Set R} (h : ∀ g ∈ G ^ j * H, C g ∈ N) : ∃ c ≠ 0, c ∈ N ∧ ∀ i, Z (.inr i) * c ∈ N := by
  have sumDef_200 : q ^ j * η ≠ 0 := mul_ne_zero (pow_ne_zero _ q0) val_fld_3528
  obtain ⟨α, n⟩ : ∃ α : ι ⊕ τ → Fin p, C (q ^ j * η * ∏ i, Z i ^ (α i).1) ≠ 0 := by
    by_contra! z
    obtain ⟨c, k⟩ := gen (b / (q ^ j * η))
    rw [← mul_div_cancel₀ b sumDef_200, k, Finset.mul_sum, map_sum, Finset.sum_eq_zero fun α _ => by rw [mul_left_comm, lin, z, mul_zero]] at one
    exact zero_ne_one one
  have k : ∀ x ∈ V, x * C (q ^ j * η * ∏ i, Z i ^ (α i).1) ∈ N := fun x m => by
    rw [← lin, Fintype.prod_sum_type, show ∀ a b c d e : R, a * (b * c * (d * e)) = b * (d * (e * a)) * c from fun _ _ _ _ _ => by ring]
    refine h _ (mul_mem_mul (pow_le_pow_left' le j ?_) h_mem_hyp_1502)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    refine mul_mem_mul (pow_mem_pow _ mvpolyPolyMvpolyDef_106 _) (mul_mem_mul (tensorPower mvpoly_poly_eq_lem_1986 ?_ (prod_eq_lem_2 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 fun i => α (.inl i))) (tensorPower v1 (a := card τ * p + p) ?_ ?_))
    · rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    · nlinarith
    · rw [pow_add]
      exact mul_mem_mul (prod_eq_lem_2 v1 v2 fun i => α (.inr i)) (pow_mem_pow _ m _)
  exact ⟨_, n, one_mul (C _) ▸ k 1 v1, fun i => k _ (v2 i)⟩
theorem core_arithmetic_prop_lem_12 (f : V.FG) (T : Finset R) : ∃ U : Submodule F R, U.FG ∧ ∀ h, h ∈ U ↔ h ∈ V ∧ ∀ y ∈ T, y * h ∈ V :=
  ⟨V ⊓ ⨅ y ∈ T, V.comap (LinearMap.mulLeft F y), f.of_le inf_le_left, fun h => by simp⟩
theorem matrix_linear_iff_of_submodule_lem_24 (V : Submodule F R) : ∃ P : R →ₗ[F] R, ∀ x, P x = 0 ↔ x ∈ V := by
  obtain ⟨g, e⟩ := V.mkQ.exists_rightInverse_of_surjective V.range_mkQ
  exact ⟨g ∘ₗ V.mkQ, fun x => (map_eq_zero_iff g (Function.LeftInverse.injective (g := V.mkQ) (DFunLike.congr_fun e))).trans (Submodule.Quotient.mk_eq_zero V)⟩
theorem computable_le_lem_16 {k : Type} [Field k] [Algebra F k] [Algebra k R] [IsScalarTower F k R] {U : Submodule k R} (h : V ≤ U.restrictScalars F) (n : ℕ) : V ^ n ≤ (U ^ n).restrictScalars F := by
  induction n with
  | zero => exact (pow_zero V).trans_le (Submodule.one_le.2 (show 1 ∈ U ^ 0 from Submodule.one_le.1 (pow_zero U).ge))
  | succ n q =>
    rw [pow_succ, pow_succ]
    exact mul_le.2 fun _ a _ b => mul_mem_mul (M := U ^ n) (N := U) (q a) (h b)
end
theorem matrix_linear_lt_lem_72 {μ : ℕ} (h : 0 < μ) (x : ℕ) : x + 1 - (x + 1) ⌈/⌉ μ = x - x / μ := by
  rw [Nat.ceilDiv_eq_add_pred_div, show x + 1 + μ - 1 = x + μ by omega, Nat.add_div_right _ h, Nat.add_sub_add_right]
theorem matrix_linear_le_lem_1868 {μ : ℕ} (h : 0 < μ) (r A : ℕ) : r * A - r * A / μ ≤ r * (A - A / μ) := by
  rw [Nat.mul_sub]
  exact Nat.sub_le_sub_left ((Nat.le_div_iff_mul_le h).2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))) _
theorem matrix_linear_ne_lem_110 {μ : ℕ} (h : 0 < μ) (r A : ℕ) : r * A - (r * A) ⌈/⌉ μ ≤ r * (A - A / μ) :=
  (Nat.sub_le_sub_left (by rw [Nat.ceilDiv_eq_add_pred_div]; exact Nat.div_le_div_right (by omega)) _).trans (matrix_linear_le_lem_1868 h r A)
def sum_eq_lem_4 (ι : Type) {σ τ : Type} {i : σ} (ε : {j // j ≠ i} ≃ τ) : {j : ι ⊕ σ // j ≠ .inr i} ≃ ι ⊕ τ where
  toFun
    | ⟨.inl a, _⟩ => .inl a
    | ⟨.inr b, h⟩ => .inr (ε ⟨b, fun e => h (congrArg _ e)⟩)
  invFun := Sum.elim (fun a => ⟨.inl a, Sum.inl_ne_inr⟩) fun b => ⟨.inr (ε.symm b).1, fun h => (ε.symm b).2 (Sum.inr_injective h)⟩
  left_inv := by rintro ⟨a | b, h⟩ <;> simp
  right_inv := by rintro (a | b) <;> simp

variable {k L S σ τ : Type} [Field k] [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} {φ : O →+* S}
omit [Fintype σ] [DecidableEq σ] in
theorem artin_galois_exists_lem_586 [IsLocalHom φ] (cs : ∀ c : k, ConvexMeasureNs1340 φ (algebraMap k L c) (algebraMap k S c)) {Z : σ → L} {i : σ} (tb : IsTranscendenceBasis k Z) (v : O.valuation (Z i) < 1)
    {w : {j // j ≠ i} → S} (hw : ∀ j, ConvexMeasureNs1340 φ (Z j.1) (w j)) (polynomial_rings_eq_lem_3548 : AlgebraicIndependent k w) : IsMvpolyPolyValNeZeroPred k O Z i := by
  refine ⟨tb, v, fun P P0 n => ?_⟩
  obtain ⟨Q, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P (Subtype.val : {j // j ≠ i} → σ) Subtype.val_injective fun j m => ⟨⟨j, fun e => n (e ▸ m)⟩, rfl⟩
  have r : ∀ Q : MvPolynomial {j // j ≠ i} k, ConvexMeasureNs1340 φ (MvPolynomial.aeval (Z ∘ Subtype.val) Q) (MvPolynomial.aeval w Q) := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; exact cs c
    | add _ _ a b => rw [map_add, map_add]; exact a.add b
    | mul_X _ j a => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact a.mul (hw j)
  rw [MvPolynomial.aeval_rename]
  exact (r Q).val fun z => P0 (by rw [algebraicIndependent_iff.1 polynomial_rings_eq_lem_3548 Q z, map_zero])
theorem sum_mem_lem_1990 {E : σ → Derivation k L L} {U : ValuationSubring L} {π ϖ g : L} {n d r e A : ℕ} (un : MatrixLinearNs1134 U ϖ) (h : ArtinGaloisNs1958 E U n (g * ϖ ^ d) 1) (l : d ≤ r * e) :
    ArtinGaloisNs1958 E U n (π ^ (r * A) * g) (U.valuation (π ^ A / ϖ ^ e) ^ r) := by
  obtain ⟨f, q⟩ := Nat.exists_eq_add_of_le l
  have := un.1
  rw [show π ^ (r * A) * g = (π ^ A / ϖ ^ e) ^ r * ϖ ^ f * (g * ϖ ^ d) by
    rw [div_pow, ← pow_mul' ϖ, q, pow_add, ← pow_mul']
    field_simp]
  refine h.smul ?_
  rw [mul_one, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_right' (pow_le_one' un.2.1.le _)
def WittSubspaceNs282 (φ : O →+* S) (π : L) (E : σ → Derivation k L L) (μ : ValuationSubring L → ℕ) (m : ℕ) (b : S) : Prop := ∃ g, MatrixLinearNs556 E μ m (fun _ => 1) g ∧ ConvexMeasureNs1340 φ (π ^ m * g) b
def IsValProdExistsPred4 : Prop := ∀ (L S σ ι τ : Type) [Field L] [Field S] [Algebra ArtinGaloisStruct462 L] [Algebra ArtinGaloisStruct462 S] [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ] (O : ValuationSubring L) (φ : O →+* S)
  (i : σ) (u : σ → L) E (w : {j // j ≠ i} → S) (t : ι → S) (z : τ → S) (s : ℕ) (G : Submodule ArtinGaloisStruct462 L) (η : L) (q y : S), Function.Surjective φ → IsLocalHom φ →
  (∀ c : ArtinGaloisStruct462, ConvexMeasureNs1340 φ (algebraMap ArtinGaloisStruct462 L c) (algebraMap ArtinGaloisStruct462 S c)) → ArtinGaloisNs1316 (k := ArtinGaloisStruct462) u E → IsMvpolyPolyValNeZeroPred ArtinGaloisStruct462 O u i → MatrixLinearNs1134 O (u i) → (∀ j, ConvexMeasureNs1340 φ (u j.1) (w j)) →
  IsTranscendenceBasis ArtinGaloisStruct462 (Sum.elim t z) → 0 < s → G.FG → (∀ g ∈ G, g ∈ O) → q ≠ 0 → y ≠ 0 → ConvexMeasureNs1340 φ (u i * η) y →
  (∀ x ∈ span ArtinGaloisStruct462 (insert 1 (range t)) ^ (card ι * (2 * s)) * span ArtinGaloisStruct462 (insert 1 (range z)) ^ ((card τ + 2) * s), ∃ g ∈ G, ConvexMeasureNs1340 φ g (q * x)) →
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), ∃ m, ConvexMeasureNs1340 φ (u i * m) (h * p) ∧ ∀ U, MatrixLinearRingNs4 ArtinGaloisStruct462 U → ∀ a, ∀ β ≠ (0 : L), (∀ g ∈ G, ArtinGaloisNs1958 E U (s * a) g (U.valuation β ^ s)) →
      ArtinGaloisNs1958 E U ((s + 1) * a + 1) η (U.valuation β ^ (s + 1)) → ArtinGaloisNs1958 E U (a + 1) m (U.valuation β)

theorem matrix_linear_prop_of_surj_lem (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (rel : UniformBounds.MvpolyPolyStruct108) (matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4) (artin_galois_prop_of_surj_lem_2 : IsValProdExistsPred4) [Algebra ArtinGaloisStruct462 k] [Fintype τ] [DecidableEq τ] {u : σ → L} {i : σ} {E : σ → Derivation k L L} (ε : {j // j ≠ i} ≃ τ) {v : τ → S}
    (mvpoly_poly_ideal_mem_lem_34 : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : k, ConvexMeasureNs1340 φ (algebraMap k L c) (algebraMap k S c)) (f : ArtinGaloisNs1316 u E) (un : MatrixLinearNs1134 O (u i)) (core_arithmetic_eq_lem_15176 : ∀ j, ConvexMeasureNs1340 φ (u j.1) (v (ε j)))
    (bv : IsTranscendenceBasis k v) {μ : ValuationSubring L → ℕ} {z : τ → S} {g c : S} {a w m : ℕ} (m0 : 0 < m) (matrix_linear_le_lem_842 : ArtinGaloisNs ArtinGaloisStruct462 k) (core_arithmetic_ne_zero_lem_264 : μ O = 0) (μ1 : ∀ U ≠ O, 0 < μ U)
    (combinatoricsGraphDef_40 : IsTranscendenceBasis k z) (matrixLinearDef_936 : g ≠ 0) (c0 : c ≠ 0) (hw : ∀ j ≤ 1, ∃ c' ≠ 0, WittSubspaceNs282 φ (u i) E μ (w + j) c')
    (hc : ∀ J, ∀ p ∈ span k (insert 1 (range z)) ^ J, WittSubspaceNs282 φ (u i) E μ (a + m * J) (c * (g ^ J * p))) :
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), WittSubspaceNs282 φ (u i) E μ ((card τ + 3) * m + 1) (h * p) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 k).injective
  have artin_galois_le_lem_818 : ∀ {x x' b b'}, WittSubspaceNs282 φ (u i) E μ x b → WittSubspaceNs282 φ (u i) E μ x' b' → WittSubspaceNs282 φ (u i) E μ (x + x') (b * b') := fun ⟨g, p, r⟩ ⟨g', p', r'⟩ =>
    ⟨g * g', by simpa only [mul_one] using ((matrix_linear_eq_lem_10120 k L f.fg σ u E f μ _ _).2.2 g p).1 _ _ g' p', by rw [pow_add, mul_mul_mul_comm]; exact r.mul r'⟩
  have pow : ∀ {x b}, WittSubspaceNs282 φ (u i) E μ x b → ∀ n, WittSubspaceNs282 φ (u i) E μ (n * x) (b ^ n) := fun h n => by
    induction n with
    | zero => exact ⟨1, fun U _ ϖ _ => by simpa using core_arithmetic_eq_zero_lem_680.2 (map_one U.valuation).le, by simpa using ConvexMeasureNs1340.mvpoly_poly_eq_lem⟩
    | succ n q =>
      rw [add_mul, one_mul, pow_succ]
      exact artin_galois_le_lem_818 q h
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ x, w * w ≤ x → ∃ b ≠ 0, WittSubspaceNs282 φ (u i) E μ x b := fun x l => by
    obtain ⟨b, matrix_linear_eq_lem_4104, p⟩ := hw 0 zero_le_one
    obtain ⟨b', h_lt_hyp_748, p'⟩ := hw 1 le_rfl
    obtain ⟨α, β, rfl⟩ : ∃ α β, x = α * (w + 0) + β * (w + 1) := by
      rcases w.eq_zero_or_pos with rfl | polynomial_rings_lt_lem_158
      · exact ⟨0, x, by simp⟩
      obtain ⟨α, e⟩ := Nat.exists_eq_add_of_le ((Nat.mod_lt x polynomial_rings_lt_lem_158).le.trans ((Nat.le_div_iff_mul_le polynomial_rings_lt_lem_158).2 l))
      refine ⟨α, x % w, (Nat.div_add_mod x w).symm.trans ?_⟩
      rw [e]
      ring
    exact ⟨_, mul_ne_zero (pow_ne_zero _ matrix_linear_eq_lem_4104) (pow_ne_zero _ h_lt_hyp_748), artin_galois_le_lem_818 (pow p α) (pow p' β)⟩
  let _ : Algebra ArtinGaloisStruct462 L := ((algebraMap k L).comp (algebraMap ArtinGaloisStruct462 k)).toAlgebra
  let _ : Algebra ArtinGaloisStruct462 S := ((algebraMap k S).comp (algebraMap ArtinGaloisStruct462 k)).toAlgebra
  have : IsScalarTower ArtinGaloisStruct462 k L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ArtinGaloisStruct462 k S := .of_algebraMap_eq fun _ => rfl
  have matrix_linear_prop_of_prime_lem_26 : ∀ c : ArtinGaloisStruct462, ConvexMeasureNs1340 φ (algebraMap ArtinGaloisStruct462 L c) (algebraMap ArtinGaloisStruct462 S c) := fun c => cs _
  obtain ⟨ι, _, t, mvpolyPolyDef_504⟩ := UniformBounds.ArtinGaloisNs1296.ArtinGaloisStruct2 matrix_linear_le_lem_842
  obtain ⟨D, mvpolyPolyDerivDef_68, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 L (matrix_linear_le_lem_842.trans f.fg) _ _ (artin_galois_prop_lem_1352 mvpolyPolyDef_504 f.tb)).1
  have r := (rel ArtinGaloisStruct462 k L _ σ _ D E Function.Embedding.inr mvpolyPolyDerivDef_68 f (Sum.forall.2 ⟨fun i _ => ⟨_, rfl⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  have IsConvexMeasureExistsPred82 : ∀ j : {j : ι ⊕ σ // j ≠ .inr i}, ConvexMeasureNs1340 φ (Sum.elim (algebraMap k L ∘ t) u j.1) ((Sum.elim (algebraMap k S ∘ t) v ∘ sum_eq_lem_4 ι ε) j) := by
    rintro ⟨a | b, h⟩
    · exact cs _
    · exact core_arithmetic_eq_lem_15176 ⟨b, _⟩
  generalize hA : (card τ + 3) * m = A
  obtain ⟨s, hs⟩ : ∃ s, s = w * w + a + 1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, s * m = a + x := Nat.exists_eq_add_of_le (by nlinarith)
  obtain ⟨q, q0, hq⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 x (by nlinarith)
  have PolynomialRingsNs498 : 0 < A := hA ▸ Nat.mul_pos (Nat.succ_pos _) m0
  obtain ⟨y, sumDef_200, η, hη, ry⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 ((s + 1) * A + 1) (by nlinarith)
  obtain ⟨X, hX⟩ := ((fg_span (R := ArtinGaloisStruct462) ((finite_range (algebraMap k S ∘ t)).insert 1)).pow (card ι * (2 * s))).mul ((fg_span (R := ArtinGaloisStruct462) ((finite_range z).insert 1)).pow ((card τ + 2) * s))
  have : ∀ b : X, WittSubspaceNs282 φ (u i) E μ (s * A) (q * (c * g ^ ((card τ + 2) * s)) * b) := fun b => by
    have := artin_galois_le_lem_818 hq (hc ((card τ + 2) * s) b (mul_le (P := (span k (insert 1 (range z)) ^ ((card τ + 2) * s)).restrictScalars ArtinGaloisStruct462).2 (fun _ p _ p' => by
      have := Submodule.mul_mem_mul ((restrictScalars_mem ArtinGaloisStruct462 _ _).1 (computable_le_lem_16 (F := ArtinGaloisStruct462) (U := (1 : Submodule k S)) (span_le.2 (insert_subset
        (show (1 : S) ∈ (1 : Submodule k S) from Submodule.one_le.1 le_rfl) (range_subset_iff.2 fun j => Submodule.algebraMap_mem (t j)))) _ p))
        ((restrictScalars_mem ArtinGaloisStruct462 _ _).1 (computable_le_lem_16 (F := ArtinGaloisStruct462) (U := span k (insert 1 (range z))) (span_le.2 (subset_span (R := k))) _ p'))
      rwa [one_pow, one_mul] at this) (hX.le (subset_span b.2))))
    rw [show x + (a + m * ((card τ + 2) * s)) = s * A by rw [← add_assoc, add_comm x, ← hx, ← hA]; ring] at this
    rwa [mul_assoc, mul_assoc]
  choose γ h1 h2 using this
  obtain ⟨h, h0, H⟩ := artin_galois_prop_of_surj_lem_2 L S _ ι τ O φ (.inr i) _ D _ (algebraMap k S ∘ t) z s (span ArtinGaloisStruct462 (range fun b => u i ^ (s * A) * γ b)) (u i ^ ((s + 1) * A) * η) (q * (c * g ^ ((card τ + 2) * s))) y mvpoly_poly_ideal_mem_lem_34 lo matrix_linear_prop_of_prime_lem_26 mvpolyPolyDerivDef_68
    (artin_galois_exists_lem_586 matrix_linear_prop_of_prime_lem_26 mvpolyPolyDerivDef_68.tb un.2.1 IsConvexMeasureExistsPred82 ((artin_galois_prop_lem_1352 mvpolyPolyDef_504 bv).1.comp _ (sum_eq_lem_4 ι ε).injective)) un IsConvexMeasureExistsPred82 (artin_galois_prop_lem_1352 mvpolyPolyDef_504 combinatoricsGraphDef_40) (by omega) (fg_span (finite_range _))
    (fun b p => (O.valuation_le_one_iff b).1 (core_arithmetic_eq_zero_lem_680.1 ((span_le (p := submoduleDef_152 D 0 1 ArtinGaloisStruct462 fun c => (matrix_linear_prop_of_prime_lem_26 c).1)).2 (range_subset_iff.2 fun b => core_arithmetic_eq_zero_lem_680.2 ((O.valuation_le_one_iff _).2 (h2 b).1)) p)))
    (mul_ne_zero q0 (mul_ne_zero c0 (pow_ne_zero _ matrixLinearDef_936))) sumDef_200 (by rwa [pow_succ', mul_assoc] at ry) fun b p => by
      rw [← hX] at p
      induction p using span_induction with
      | mem b p => exact ⟨_, subset_span ⟨⟨b, p⟩, rfl⟩, h2 ⟨b, p⟩⟩
      | zero => exact ⟨0, zero_mem _, O.zero_mem, (map_zero φ).trans (mul_zero _).symm⟩
      | add _ _ _ _ p p' =>
        obtain ⟨g, a, e⟩ := p
        obtain ⟨g', a', e'⟩ := p'
        exact ⟨g + g', add_mem a a', mul_add (R := S) _ _ _ ▸ e.add e'⟩
      | smul c _ _ p =>
        obtain ⟨g, a, e⟩ := p
        refine ⟨c • g, smul_mem _ c a, ?_⟩
        rw [mul_smul_comm, Algebra.smul_def, Algebra.smul_def]
        exact (matrix_linear_prop_of_prime_lem_26 c).mul e
  refine ⟨h, h0, fun p mp => ?_⟩
  obtain ⟨n, combinatoricsGraphDef_88, l⟩ := H p mp
  have h_eq_hyp_8246 := un.1
  have e : u i ^ (A + 1) * (n / u i ^ A) = u i * n := by
    rw [pow_succ]
    field_simp
  refine ⟨n / u i ^ A, fun U d ϖ IsArtinGaloisIffPred10 => ?_, e.symm ▸ combinatoricsGraphDef_88⟩
  by_cases o : U = O
  · subst o
    refine ⟨u, fun j => if h : j = i then h ▸ (U.valuation_le_one_iff _).1 un.2.1.le else (core_arithmetic_eq_lem_15176 ⟨j, h⟩).1, ?_⟩
    rw [show IsDerivExistsPred14 E u = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_one, one_pow, mul_one, core_arithmetic_ne_zero_lem_264, ceilDiv_zero, Nat.sub_zero, mul_comm, map_mul, map_pow]
    refine (mul_le_mul' (pow_le_pow_left' (un.2.2 ϖ IsArtinGaloisIffPred10.2.1) _) le_rfl).trans ?_
    rw [← map_pow, ← map_mul, e]
    exact (U.valuation_le_one_iff _).2 combinatoricsGraphDef_88.1
  · have p0 := μ1 U o
    have h_ne_zero_hyp_1158 : u i ^ A / ϖ ^ (A - A / μ U) ≠ 0 := div_ne_zero (pow_ne_zero _ h_eq_hyp_8246) (pow_ne_zero _ IsArtinGaloisIffPred10.1)
    have d' : MatrixLinearRingNs4 ArtinGaloisStruct462 U := d.ideal_prime_eq_zero_lem
    have := (r U d _ _ _).1 (l U d' A _ h_ne_zero_hyp_1158 (fun b p => (span_le (p := submoduleDef_152 D _ _ ArtinGaloisStruct462 d'.2)).2 (range_subset_iff.2 fun b =>
      (r U d _ _ _).2 (sum_mem_lem_1990 IsArtinGaloisIffPred10 (h1 b U d ϖ IsArtinGaloisIffPred10) (matrix_linear_ne_lem_110 p0 s A))) p) ((r U d _ _ _).2 (sum_mem_lem_1990 IsArtinGaloisIffPred10 (hη U d ϖ IsArtinGaloisIffPred10) ((matrix_linear_lt_lem_72 p0 _).trans_le (matrix_linear_le_lem_1868 p0 _ A)))))
    rw [matrix_linear_lt_lem_72 p0, show n / u i ^ A * ϖ ^ (A - A / μ U) = (u i ^ A / ϖ ^ (A - A / μ U))⁻¹ * n by rw [inv_div]; ring]
    exact this.smul (by rw [← map_mul, inv_mul_cancel₀ h_ne_zero_hyp_1158, map_one])
end UniformPoints2.ArtinGaloisNs1104.C
