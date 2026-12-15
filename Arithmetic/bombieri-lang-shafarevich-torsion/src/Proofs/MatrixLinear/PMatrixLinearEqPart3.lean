import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.ArtinGalois.PAbelianHeights16Part2
import Proofs.PolynomialRings.PolynomialRingsNs568MvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearNs2398MatrixLinearExists
import Proofs.PolynomialRings.PolynomialRingsNs1214CoreArithmeticEq
set_option autoImplicit false

namespace MatrixLinearNs2554.P
end MatrixLinearNs2554.P
namespace CoreArithmeticNs1970.P
open MatrixLinearNs2554 MatrixLinearNs2554.P
variable [MatrixLinearNs16]
open MvPolynomial hiding funext
open ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm PolynomialRingsNs1172.C.PolynomialRingsNs568 Finset
noncomputable section
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
variable {A B : Type} {M e : ℕ}
theorem matrix_linear_eq_lem_5140 [CommRing A] [CommRing B] (φ : A →+* B) (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → A) :
    φ (abelianHeightsDef_16 c x) = abelianHeightsDef_16 (fun μ => φ (c μ)) fun l => φ (x l) := by
  simp only [abelianHeightsDef_16, map_sum, map_mul, apply_ite φ, map_prod, map_pow, map_zero]
theorem matrix_linear_eq_lem_13092 [Field A] [CommRing B] [Algebra A B] (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → B) :
    aeval x (C.matrixLinearDef_1116 c) = abelianHeightsDef_16 (fun μ => algebraMap A B (c μ)) x := by
  simp only [C.matrixLinearDef_1116, abelianHeightsDef_16, ArtinGaloisNs2890.mvpolyPolySumDef_62, map_sum, map_smul, Algebra.smul_def, apply_ite (aeval x), map_prod, map_pow, map_zero, aeval_X,
    map_mul, AlgHom.commutes]
theorem submodule_val_le_lem_2 [Field A] (c : (Fin (M + 1) → Fin (e + 1)) → A) : (C.matrixLinearDef_1116 c).IsHomogeneous e :=
  (homogeneousSubmodule _ A e).sum_mem fun μ _ => (homogeneousSubmodule _ A e).smul_mem _ (ArtinGaloisNs2890.abelian_heights_eq_lem_2062 μ)
theorem val_le_lem_166 [Field A] (O : ValuationSubring A) {c : (Fin (M + 1) → Fin (e + 1)) → A} (h : ∀ μ, c μ ∈ O) (x : Fin (M + 1) → A) :
    O.valuation (abelianHeightsDef_16 c x) ≤ valDef_34 O x ^ e := O.valuation.map_sum_le fun μ _ => by
  rw [map_mul]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h μ))).trans ?_
  split_ifs with q
  · rw [map_prod]
    exact (prod_le_prod fun l _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (CoreArithmeticNs3364.val_exists_lem_64 O x l) _)).trans_eq
      ((prod_pow_eq_pow_sum _ _ _).trans (congrArg _ q))
  · exact (map_zero _).trans_le zero_le
theorem mvpoly_poly_val_exists_lem_12 [Field A] {ι : Type} [Fintype ι] [Nonempty ι] (O : ValuationSubring A) (x : ι → A) : ∃ i, valDef_34 O x = O.valuation (x i) :=
  (exists_mem_eq_sup univ univ_nonempty fun i => O.valuation (x i)).imp fun _ h => h.2

section
variable {σ τ τ' : Type} [Fintype τ] [Fintype τ'] {j m : ℕ} {P Q : MvPolynomial σ ℤ}
def MatrixLinearNs1892 (j m : ℕ) (P : MvPolynomial σ ℤ) : Prop := Bounded2 (T j m) P
theorem polynomial_rings_le_lem_990 {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a + b ≤ T (j + 1) m := tensorLiouvilleDef_134 1 j ((Le.coreArithmeticDef_56 p).add (Le.coreArithmeticDef_56 q))
theorem polynomial_rings_le_lem_4 {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a * b ≤ T (j + 1) m := tensorLiouvilleDef_134 1 j ((Le.coreArithmeticDef_56 p).mul (Le.coreArithmeticDef_56 q))
theorem polynomial_rings_le_lem_446 {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a ^ b ≤ T (j + 2) m := tensorLiouvilleDef_134 2 j ((Le.coreArithmeticDef_56 p).pow (Le.coreArithmeticDef_56 q))
theorem absDef_12 {a : ℕ} (h : a ≤ m + 65536 := by omega) : a ≤ T j m := h.trans (core_arithmetic_le_lem_5336 j _)
theorem MatrixLinearNs1892.up {i : ℕ} (p : MatrixLinearNs1892 j m P) (h : j ≤ i := by omega) : MatrixLinearNs1892 i m P := mvpoly_poly_eq_lem_512 (core_arithmetic_le_lem_3260 h le_rfl) p
theorem mvpoly_poly_eq_lem_344 (i : σ) : MatrixLinearNs1892 j m (X i) := mvpoly_poly_eq_lem_512 absDef_12 (mvpoly_poly_eq_lem_1942 i)
theorem mvpoly_poly_eq_lem_456 : MatrixLinearNs1892 j m (1 : MvPolynomial σ ℤ) := mvpoly_poly_eq_lem_512 zero_le mvpoly_poly_eq_lem_876
theorem MatrixLinearNs1892.mul (p : MatrixLinearNs1892 j m P) (q : MatrixLinearNs1892 j m Q) : MatrixLinearNs1892 (j + 1) m (P * Q) := mvpoly_poly_eq_lem_512 (polynomial_rings_le_lem_990 le_rfl le_rfl) (polynomial_rings_eq_lem_4014 p q)
theorem MatrixLinearNs1892.core_arithmetic_prop_lem_12 (p : MatrixLinearNs1892 j m P) (q : MatrixLinearNs1892 j m Q) : MatrixLinearNs1892 (j + 1) m (P - Q) := mvpoly_poly_eq_lem_512 (polynomial_rings_le_lem_990 le_rfl absDef_12) (polynomial_rings_eq_lem_5084 p q)
theorem MatrixLinearNs1892.pow (p : MatrixLinearNs1892 j m P) {n : ℕ} (h : n ≤ T j m) : MatrixLinearNs1892 (j + 1) m (P ^ n) := mvpoly_poly_eq_lem_512 (polynomial_rings_le_lem_4 h le_rfl) (polynomial_rings_eq_lem_4458 p n)
theorem mvpoly_poly_card_le_lem_12 {f : τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i, MatrixLinearNs1892 j m (f i)) : MatrixLinearNs1892 (j + 1) m (∑ i, f i) :=
  mvpoly_poly_eq_lem_512 (polynomial_rings_le_lem_990 le_rfl h) (sum_prod_prop_of_mvpoly_poly_lem_4 p).1
theorem mvpoly_poly_matrix_le_lem_10 {f : τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i, MatrixLinearNs1892 j m (f i)) : MatrixLinearNs1892 (j + 1) m (∏ i, f i) :=
  mvpoly_poly_eq_lem_512 (polynomial_rings_le_lem_4 h le_rfl) (sum_prod_prop_of_mvpoly_poly_lem_4 p).2
theorem matrix_det_prop_of_mvpoly_poly_lem [DecidableEq τ] {f : τ → τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i l, MatrixLinearNs1892 j m (f i l)) :
    MatrixLinearNs1892 (j + 2) m (Matrix.of f).det := mvpoly_poly_eq_lem_512 (polynomial_rings_le_lem_4 (core_arithmetic_le_lem_1264 h) (polynomial_rings_le_lem_990 le_rfl h)) (det_prop_of_mvpoly_poly_lem_2 p)
theorem abelian_heights_eq_lem_562 {n : ℕ} (h : n ≤ m + 65536 := by omega) : Fintype.card (Fin n) ≤ T j m := (Fintype.card_fin n).trans_le (absDef_12 h)
theorem card_le_lem_778 [DecidableEq τ] (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ → τ') ≤ T (j + 2) m :=
  Fintype.card_fun.trans_le (polynomial_rings_le_lem_446 q p)
theorem card_le_lem_316 (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ × τ') ≤ T (j + 1) m :=
  (Fintype.card_prod _ _).trans_le (polynomial_rings_le_lem_4 p q)
theorem card_sum_eq_lem_42 (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ ⊕ τ') ≤ T (j + 1) m :=
  Fintype.card_sum.trans_le (polynomial_rings_le_lem_990 p q)
theorem card_le_lem_306 (p : Fintype.card τ ≤ T j m) : Fintype.card (Option τ) ≤ T (j + 1) m := Fintype.card_option.trans_le (polynomial_rings_le_lem_990 p absDef_12)
theorem mvpoly_poly_card_le_lem_6 {ρ : Fin 2 → Type} [∀ a, Fintype (ρ a)] (p : ∀ a, Fintype.card (ρ a) ≤ T j m) : Fintype.card (Σ a, ρ a) ≤ T (j + 1) m :=
  (Fintype.card_sigma.trans (Fin.sum_univ_two _)).trans_le (polynomial_rings_le_lem_990 (p 0) (p 1))
theorem matrix_linear_prop_of_mvpoly_poly_lem_38 (h : M ≤ m) (h' : e ≤ m + 9) {c : (Fin (M + 1) → Fin (e + 1)) → MvPolynomial σ ℤ} {x : Fin (M + 1) → MvPolynomial σ ℤ}
    (p : ∀ μ, MatrixLinearNs1892 j m (c μ)) (q : ∀ l, MatrixLinearNs1892 j m (x l)) : MatrixLinearNs1892 (j + 4) m (abelianHeightsDef_16 c x) := mvpoly_poly_card_le_lem_12 (card_le_lem_778 (j := j + 1) abelian_heights_eq_lem_562 abelian_heights_eq_lem_562) fun μ =>
  MatrixLinearNs1892.mul (j := j + 2) (p μ).up (by
    split_ifs
    exacts [mvpoly_poly_matrix_le_lem_10 abelian_heights_eq_lem_562 fun l => (q l).pow (absDef_12 (by have := (μ l).2; omega)), mvpoly_poly_eq_lem_1076])
end

theorem witt_subspace_le_lem_482 {ι ι' : Type} [Fintype ι] [Fintype ι'] (x : ι → ArtinGaloisStruct462) (y : ι' → ArtinGaloisStruct462) :
    affineHeight (fun p : ι × ι' => x p.1 * y p.2) ≤ affineHeight x + affineHeight y := by
  by_cases h : x = 0 ∨ y = 0
  · rw [show (fun p : ι × ι' => x p.1 * y p.2) = fun _ => 0 from funext fun p => by rcases h with rfl | rfl <;> simp, log_height_abs_eq_zero_lem_2]
    exact add_nonneg (witt_subspace_le_lem_930 _) (witt_subspace_le_lem_930 _)
  · exact (witt_subspace_eq_lem_3026 (not_or.1 h).1 (not_or.1 h).2).le
theorem abs_sum_le_lem_146 {ι : Type} [Fintype ι] (d : ℕ) (v : Fin d → ι → ArtinGaloisStruct462) : affineHeight (fun J : Fin d → ι => ∏ s, v s (J s)) ≤ ∑ s, affineHeight (v s) := by
  induction d with
  | zero => exact ((congrArg affineHeight (funext fun J => Fin.prod_univ_zero _)).trans (log_height_abs_eq_zero_lem_2 1)).trans_le (Fin.sum_univ_zero _).ge
  | succ d ih =>
    rw [show (fun J : Fin (d + 1) → ι => ∏ s, v s (J s)) = (fun p : ι × (Fin d → ι) => v 0 p.1 * ∏ s : Fin d, v s.succ (p.2 s)) ∘
      fun J => (J 0, fun s => J s.succ) from funext fun J => Fin.prod_univ_succ _, Fin.sum_univ_succ]
    exact (MatrixLinearNs70.log_height_abs_exists_lem_2 _ _).trans ((witt_subspace_le_lem_482 (v 0) fun J : Fin d → ι => ∏ s : Fin d, v s.succ (J s)).trans
      (add_le_add le_rfl (ih fun s => v s.succ)))
theorem matrix_sum_le_lem_14 {d : ℕ} (b : Fin d → ArtinGaloisStruct462) : affineHeight (fun o : Option (Fin d) => o.elim 1 b) ≤ ∑ s, affineHeight ![1, b s] := by
  refine le_trans (le_of_eq (congrArg affineHeight (funext fun o => ?_))) ((MatrixLinearNs70.log_height_abs_exists_lem_2 _ fun (o : Option (Fin d)) s =>
    if o = some s then 1 else 0).trans (abs_sum_le_lem_146 d fun s => ![1, b s]))
  cases o <;> simp [apply_ite (Matrix.vecCons (1 : ArtinGaloisStruct462) _)]
theorem abs_exists_lem_120 {ι : Type} [Fintype ι] (t : ArtinGaloisStruct462) (x : ι → ArtinGaloisStruct462) : affineHeight (t • x) ≤ affineHeight x := by
  rcases eq_or_ne t 0 with rfl | h
  exacts [(congrArg affineHeight (zero_smul _ _)).trans_le ((log_height_abs_eq_zero_lem_2 0).trans_le (witt_subspace_le_lem_930 x)), (witt_subspace_eq_lem_554 x h).le]

variable {κ δ k j G m : ℕ} {U : ℝ} {D : PolynomialRingsNs2078 M κ δ} (R : MvpolyPolyIdealStruct146 D k j G U)
theorem matrix_linear_mem_lem_2228 {x : MatrixLinearStruct196 M} (h : x ∈ D.P G) {l} (z : x l ≠ 0) : ∃ y : Fin (M + 1) → PolynomialRingsStruct12, y l = 1 ∧ (fun l => (y l : ArtinGaloisStruct462)) ∈ D.P G ∧
    x = x l • fun l => (y l : ArtinGaloisStruct462) := by
  choose q hq using h.2.2.1
  have e : (fun i => ((q i / q l : PolynomialRingsStruct12) : ArtinGaloisStruct462)) = (x l)⁻¹ • x := funext fun i => by
    rw [Pi.smul_apply, hq i, hq l, smul_eq_mul, ← div_eq_inv_mul]; rfl
  refine ⟨fun i => q i / q l, div_self fun c => z (by rw [hq, c]; rfl), ⟨e ▸ smul_ne_zero (inv_ne_zero z) h.1,
    e ▸ ArtinGaloisNs2846.ideal_eq_zero_lem_14 D.hom h.2.1 _, fun i => ⟨_, rfl⟩, ?_⟩, by rw [e, smul_inv_smul₀ z]⟩
  rw [e]
  exact D.polynomial_rings_eq_lem_1114 (inv_ne_zero z) h.2.2.2
theorem abs_le_lem_1310 [CommRing A] [CommRing B] (φ : A →+* B) (b : Fin R.s → A) (ν : ℕ) (x : Fin (M + 1) → A) :
    φ ∘ (fun x l => abelianHeightsDef_16 (b ∘ R.f l) x)^[ν] x = (fun x l => abelianHeightsDef_16 ((φ ∘ b) ∘ R.f l) x)^[ν] (φ ∘ x) :=
  ν.rec rfl fun ν i => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← i]
    exact funext fun _ => matrix_linear_eq_lem_5140 φ _ _
theorem matrix_linear_eq_lem_11250 [CommRing A] [CommRing B] (φ : A →+* B) (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o) :
    φ (matrix_linear_le_lem_32 R w ν v o) = matrix_linear_le_lem_32 R w ν (φ ∘ v) o := by
  simp only [matrix_linear_le_lem_32, map_mul, map_pow, map_prod]
  exact congrArg₂ _ (congrArg (· ^ _) (o.1.rec (map_one φ) fun _ => rfl)) (prod_congr rfl fun i _ =>
    congrArg (· ^ w) (congrFun (abs_le_lem_1310 R φ (v ∘ .inl) ν _) _))
theorem mvpoly_poly_le_lem_16 [CommRing A] [Algebra ℤ A] (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o) : aeval (R := ℤ) v (matrix_linear_le_lem_32 R w ν X o) = matrix_linear_le_lem_32 R w ν v o :=
  (matrix_linear_eq_lem_11250 R (aeval v : MvPolynomial _ ℤ →ₐ[ℤ] A).toRingHom w ν X o).trans (congrArg (matrix_linear_le_lem_32 R w ν · o) (funext (aeval_X v)))
attribute [local irreducible] MatrixLinearNs1892 abelianHeightsDef_16 in
theorem matrix_linear_prop_lem_484 {n w ν : ℕ} (h : M + δ ≤ n) (h' : R.s ≤ n) (q : m ≤ n) (q' : ν ≤ n) (hw : w ≤ T 3 n) (o) :
    MatrixLinearNs1892 (4 * ν + 7) n (matrix_linear_le_lem_32 R (m := m) w ν X o) := by
  obtain ⟨v, e, p⟩ : ∃ v : Fin R.s ⊕ Fin m × Fin (M + 1) → MvPolynomial _ ℤ, X = v ∧ ∀ a l, MatrixLinearNs1892 a n (v l) := ⟨X, rfl, fun _ => mvpoly_poly_eq_lem_344⟩
  have linear_recurrence_eq_lem_486 : ∀ ν i l, MatrixLinearNs1892 (4 * ν + 3) n ((fun x l => abelianHeightsDef_16 (v ∘ .inl ∘ R.f l) x)^[ν] (fun l => v (.inr (i, l))) l) := fun ν i => by
    induction ν with
    | zero => exact fun _ => p _ _
    | succ ν ih =>
      intro l
      rw [Function.iterate_succ_apply']
      exact (matrix_linear_prop_of_mvpoly_poly_lem_38 (c := v ∘ .inl ∘ R.f l) (by omega) (by omega) (fun _ => p _ _) ih).up
  have linear_recurrence_eq_lem_500 : MatrixLinearNs1892 3 n (o.1.elim 1 (v ∘ .inl)) := by
    cases o.1
    exacts [mvpoly_poly_eq_lem_456, p _ _]
  have linear_recurrence_eq_lem_320 : (R.s + 1) * δ ^ ν ≤ T 3 n := polynomial_rings_le_lem_4 (j := 2) absDef_12 (polynomial_rings_le_lem_446 (j := 0) absDef_12 absDef_12)
  have linear_recurrence_eq_lem_844 := mvpoly_poly_matrix_le_lem_10 (τ := Fin m) abelian_heights_eq_lem_562 fun i => (linear_recurrence_eq_lem_486 ν i (o.2 i)).pow (core_arithmetic_le_lem_1264 hw)
  rw [e, matrix_linear_le_lem_32]
  exact (((linear_recurrence_eq_lem_500.pow linear_recurrence_eq_lem_320).up (i := 4 * ν + 3 + 1 + 1)).mul linear_recurrence_eq_lem_844).up
theorem prod_eq_lem_464 [Field A] (O : ValuationSubring A) (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) : valDef_34 O (matrix_linear_le_lem_32 R w ν v) =
    max 1 (valDef_34 O (v ∘ .inl)) ^ ((R.s + 1) * δ ^ ν) * ∏ i, valDef_34 O ((fun x l => abelianHeightsDef_16 (v ∘ .inl ∘ R.f l) x)^[ν] fun l => v (.inr (i, l))) ^ w := by
  rw [← MatrixLinearNs1854.val_abs_eq_lem_2]
  obtain ⟨o, p⟩ := mvpoly_poly_val_exists_lem_12 O fun o : Option (Fin R.s) => o.elim 1 (v ∘ .inl)
  choose J q using fun i => mvpoly_poly_val_exists_lem_12 O ((fun x l => abelianHeightsDef_16 (v ∘ .inl ∘ R.f l) x)^[ν] fun l => v (.inr (i, l)))
  refine le_antisymm (Finset.sup_le fun u _ => ?_) (le_trans (le_of_eq ?_) (CoreArithmeticNs3364.val_exists_lem_64 O _ (o, J))) <;>
    simp only [matrix_linear_le_lem_32, map_mul, map_pow, map_prod]
  · exact mul_le_mul' (pow_le_pow_left' (CoreArithmeticNs3364.val_exists_lem_64 O (fun o : Option (Fin R.s) => o.elim 1 (v ∘ .inl)) u.1) _)
      (prod_le_prod fun i _ => pow_le_pow_left' (CoreArithmeticNs3364.val_exists_lem_64 O _ _) _)
  · rw [p, prod_congr rfl fun i _ => congrArg (· ^ w) (q i)]
theorem matrix_linear_exists_lem_842 {k' G' : ℕ} (ok : D.ConvexMeasureSitesNs2 k' G') {x : MatrixLinearStruct196 M} (ν : ℕ) : ∀ n, x ∈ D.P (δ ^ ν * n) → ∃ c : ArtinGaloisStruct462, ∃ y ∈ D.P n,
    (fun x l => abelianHeightsDef_16 ((fun i => (R.b i : ArtinGaloisStruct462)) ∘ R.f l) x)^[ν] x = c • y := by
  obtain ⟨a, -, sp⟩ := R.sp
  refine ν.rec (fun n h => ⟨1, x, D.norm_sum_le_lem (by simp) h, (one_smul _ _).symm⟩) fun ν ih n h => ?_
  obtain ⟨c, y, p, e⟩ := ih (δ * n) (by rwa [← mul_assoc, ← pow_succ])
  obtain ⟨t, q⟩ := ok.next p
  refine ⟨a * c ^ δ * t⁻¹, _, q, ?_⟩
  rw [Function.iterate_succ_apply', e, smul_smul, inv_mul_cancel_right₀ fun z => q.1 (by rw [z, zero_smul]), mul_smul,
    ← ArtinGaloisNs2846.artin_galois_eq_lem_66 D.artin_galois_eq_lem_1890]
  refine funext fun l => ?_
  have := RingHom.mem_ker.1 (ArtinGaloisNs2846.ideal_eq_zero_lem_14 D.hom p.2.1 c (sp l).1)
  rw [map_sub, map_mul, aeval_C, sub_eq_zero, matrix_linear_eq_lem_13092] at this
  exact this
theorem matrix_linear_eq_of_mvpoly_poly_lem_274 {k' G' : ℕ} (ok : D.ConvexMeasureSitesNs2 k' G') {z : Fin (M + 1) → PolynomialRingsStruct12} (h : (fun l => (z l : ArtinGaloisStruct462)) ∈ D.P m) (O : ValuationSubring PolynomialRingsStruct12)
    (hb : ∀ l, R.b l ∈ O) (ν : ℕ) : valDef_34 O ((fun x l => abelianHeightsDef_16 (R.b ∘ R.f l) x)^[ν] z) = valDef_34 O z ^ δ ^ ν := by
  refine ν.rec (pow_one _).symm fun ν ih => ?_
  obtain ⟨c, y, p, e⟩ := matrix_linear_exists_lem_842 R ok ν 0 (D.norm_sum_le_lem m.zero_le h)
  replace e := (abs_le_lem_1310 R (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462) R.b ν z).trans e
  rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
  generalize (fun x l => abelianHeightsDef_16 (R.b ∘ R.f l) x)^[ν] z = u at e
  refine le_antisymm (Finset.sup_le fun l _ => val_le_lem_166 O (fun _ => hb _) u) ?_
  obtain ⟨i, q⟩ := mvpoly_poly_val_exists_lem_12 O u
  have := RingHom.mem_ker.1 ((e ▸ ArtinGaloisNs2846.ideal_eq_zero_lem_14 D.hom p.2.1 c) (R.sp.choose_spec.2 i).2)
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X, matrix_linear_eq_lem_13092, sub_eq_zero] at this
  replace : u i ^ (R.t + δ) = ∑ l, abelianHeightsDef_16 (R.b ∘ R.c i l) u * abelianHeightsDef_16 (R.b ∘ R.f l) u := (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462).injective (by
    simp only [map_sum, map_mul, map_pow, matrix_linear_eq_lem_5140]; exact this)
  rcases eq_or_ne (valDef_34 O u) 0 with c | c
  · rw [c, zero_pow (by have := D.two; omega)]; exact zero_le
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 c) R.t)
  refine ((pow_add _ _ _).symm.trans ((congrArg (· ^ _) q).trans ((map_pow _ _ _).symm.trans (congrArg _ this)))).trans_le
    (O.valuation.map_sum_le fun l _ => (map_mul _ _ _).trans_le (mul_le_mul' (val_le_lem_166 O (fun _ => hb _) u) ?_))
  exact CoreArithmeticNs3364.val_exists_lem_64 O (fun l => abelianHeightsDef_16 (R.b ∘ R.f l) u) l

end
end CoreArithmeticNs1970.P
