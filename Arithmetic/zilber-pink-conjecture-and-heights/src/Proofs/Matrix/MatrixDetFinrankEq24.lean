import Proofs.Matrix.MatrixSubmoduleLinearMap74
import Proofs.Matrix.MatrixFinrankSubmoduleEq8
import Proofs.Matrix.MatrixDetRingHom31
import Proofs.Matrix.MatrixDetFinrank19
import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.MatrixDetNs37
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S AuxNs1671.L AuxNs6218 Module
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_9036 aux_sym_1179)
open aux_sym_2832 (aux_sym_241 aux_sym_8626 toC auxDef_2505)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_sym_53 {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (E : Submodule K V) : finrank K (E.map f) + finrank K ↥(E ⊓ LinearMap.ker f) = finrank K E := by
  rw [← (f.domRestrict E).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
theorem aux_lem_11293 {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (E : Submodule K V) (h : ∀ x ∈ E, f x = 0 → x = 0) : finrank K (E.map f) = finrank K E := by
  rw [← aux_sym_53 f E, show E ⊓ _ = ⊥ from eq_bot_iff.2 fun x k => h x k.1 k.2, finrank_bot, add_zero]
variable {n g r G : ℕ}
def aux_sym_822 (f : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 G ℚ) : aux_sym_3583 n ℂ →ₗ[ℂ] AuxNs196 G ℂ := Fintype.linearCombination ℂ fun i => toC (f (Pi.single i 1))
theorem eq_of_linear_map_complex_lem_7 (f : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 G ℚ) (φ : ℂ →ₗ[ℚ] ℚ) (μ : aux_sym_3583 n ℂ) : (aux_sym_822 f μ).map φ = f (φ ∘ μ) := by
  rw [pi_eq_sum_univ' (φ ∘ μ), map_sum]
  ext i j
  simp [aux_sym_822, Fintype.linearCombination_apply, Matrix.sum_apply, toC, aux_sym_2832.aux_sym_1764.aux_lem_127]
theorem complex_eq_of_linear_map_lem_2 (φ : ℂ →ₗ[ℚ] ℚ) (x : aux_sym_3583 n ℚ) : φ ∘ aux_decl_221 ℂ x = φ 1 • x := funext fun i => by
  simpa [aux_decl_221, mul_comm] using φ.map_smul (x i) 1
theorem complex_eq_of_linear_map_lem_5 (f : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 G ℚ) (x : aux_sym_3583 n ℚ) : aux_sym_822 f (aux_decl_221 ℂ x) = aux_sym_3042 ℂ (f x) := of_linear_map_lem_17 fun φ => by
  rw [eq_of_linear_map_complex_lem_7, complex_eq_of_linear_map_lem_2, map_smul, ← eq_of_matrix_lem_18, one_smul]
theorem eq_of_linear_map_complex_lem_13 (φ : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : AuxNs196 g ℂ) (v : aux_sym_2832.aux_sym_8656 g r ℂ) (S : aux_sym_2832.AuxNs4330 r ℂ) :
    (aux_sym_241 c a v S).map φ = aux_sym_241 (φ c) (a.map φ) (v.map φ) (S.map φ) := by
  have : (vᵀ * J (Fin g) ℂ).map φ = (v.map φ)ᵀ * J (Fin g) ℚ := by
    rw [show J (Fin g) ℂ = aux_sym_3042 ℂ (J (Fin g) ℚ) from Matrix.ext fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> simp [J, aux_sym_3042, one_apply, apply_ite], aux_sym_6485]; rfl
  rw [aux_sym_241, aux_sym_241, ← this]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective j <;>
    simp [aux_sym_2832.aux_sym_7739, one_apply, apply_ite φ]
theorem aux_lem_4604 {U : aux_sym_5898 n} {V : Submodule ℂ (aux_sym_3583 n ℂ)} (h : ∀ u ∈ U, aux_decl_221 ℂ u ∈ V) : aux_sym_13 U ≤ V :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem aux_sym_3826 {U : aux_sym_5898 n} {u} (h : u ∈ U) : aux_decl_221 ℂ u ∈ aux_sym_13 U := Submodule.subset_span ⟨u, h, rfl⟩
theorem eq_of_complex_lem_600 {x y : aux_sym_3583 n ℂ} (h : I • x = I • y) : x = y := smul_right_injective _ I_ne_zero h
def E (M : aux_sym_5046 n ℂ) : Submodule ℂ (aux_sym_3583 n ℂ) := LinearMap.ker (M + 1).mulVecLin
theorem aux_lem_613 {M : aux_sym_5046 n ℂ} {x} : x ∈ E M ↔ M *ᵥ x = -x := by simp [E, add_eq_zero_iff_eq_neg]
def Q (M : aux_sym_5046 n ℂ) (x : aux_sym_3583 n ℂ) : aux_sym_3583 n ℂ := (2 : ℂ)⁻¹ • (M *ᵥ M *ᵥ x - M *ᵥ x)
def ev (f : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 G ℚ) (T : aux_sym_3628 G) : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3628 G where
  toFun x := aux_sym_9036 T * aux_sym_822 f x * aux_sym_1179 T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem aux_lem_23390 (f : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 G ℚ) (T : aux_sym_3628 G) (x : aux_sym_3583 n ℚ) : ev f T (aux_decl_221 ℂ x) = aux_sym_9036 T * toC (f x) * aux_sym_1179 T :=
  congrArg (fun A : AuxNs196 G ℂ => aux_sym_9036 T * A * aux_sym_1179 T) (complex_eq_of_linear_map_lem_5 f x)
theorem aux_lem_21552 {T : aux_sym_3628 (g + r)} (d : (aux_sym_2832.aux_sym_7649 T).det ≠ 0) : aux_sym_2832.aux_sym_8744 T * aux_sym_2832.aux_sym_8744 T = -1 := by
  have : (fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
    simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_neg]
  rw [aux_sym_2832.aux_sym_8744, mul_assoc, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ d.isUnit, ← mul_assoc (fromBlocks _ _ _ _), this, neg_mul,
    one_mul, mul_neg, mul_nonsing_inv _ d.isUnit]
theorem aux_lem_25856 {T : aux_sym_3628 (g + r)} (d : (aux_sym_2832.aux_sym_7649 T).det ≠ 0) {A : AuxNs196 (g + r) ℂ} (h : aux_sym_2832.aux_sym_8744 T * A = A * aux_sym_2832.aux_sym_8744 T - (2 * I) • A)
    (e : aux_sym_9036 T * A * aux_sym_1179 T = 0) : A = 0 := by
  obtain ⟨h1, h2⟩ := (aux_sym_2832.aux_sym_1764.iff_of_complex_lem_86 T _).1 ((aux_sym_2832.aux_sym_1764.aux_iff_lem_517 d _).2 rfl)
  have a : A * aux_sym_1179 T = aux_sym_1179 T * (A * aux_sym_1179 T).toRows₂ := by
    rw [Matrix.mul_assoc, ← fromRows_toRows (A * aux_sym_1179 T), aux_sym_9036, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at e
    conv_rhs => rw [aux_sym_1179, fromRows_mul, Matrix.one_mul, ← aux_sym_1179, ← e, fromRows_toRows]
  have b : aux_sym_2832.aux_sym_8744 T * (A * aux_sym_1179 T) = I • (A * aux_sym_1179 T) := by rw [a, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_smul, sub_eq_self, Matrix.smul_mul,
    smul_eq_zero_iff_right (by simp)] at b
  have c : aux_sym_2832.aux_sym_8744 T * (A * aux_sym_2832.aux_sym_1764.AuxStruct196 T) = (-3 * I) • (A * aux_sym_2832.aux_sym_1764.AuxStruct196 T) := by
    rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_smul, Matrix.smul_mul, ← sub_smul]; congr 1; ring
  have c' := congrArg (· * (A * aux_sym_2832.aux_sym_1764.AuxStruct196 T)) (aux_lem_21552 d)
  simp only [Matrix.mul_assoc, Matrix.mul_smul, c, smul_smul, Matrix.neg_mul, Matrix.one_mul] at c'
  rw [← neg_one_smul ℂ (A * aux_sym_2832.aux_sym_1764.AuxStruct196 T), ← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_right (by
    rw [show -3 * I * (-3 * I) - -1 = -8 by linear_combination 9 * I_mul_I]; simp)] at c'
  rw [← mul_nonsing_inv_cancel_right _ A d.isUnit, aux_sym_2832.aux_sym_1764.aux_eq_lem_8328, mul_fromCols, b, c', fromCols_zero, zero_mul]

variable {D : aux_sym_2482 n} {μ₀ μ ν : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲) {P : Matrix (Fin B.aux_sym_9779.n) (Fin n) ℚ} {U : aux_sym_5898 n}
theorem aux_eq_lem_5909 (x y : aux_sym_3583 n ℚ) : e.α *ᵥ ad D.L ℚ x *ᵥ y = ad B.D.L ℚ (e.α *ᵥ x) *ᵥ e.α *ᵥ y := by
  rw [mulVec_mulVec, (e.aux_sym_1028 x).2.1, mulVec_mulVec]
theorem aux_eq_zero_lem_1819 {k : ℕ} {x : aux_sym_3583 n ℚ} (h : x ∈ S.G D ℚ (k + 1)) : e.α *ᵥ x = 0 := by
  have o : ∀ j, ∀ u ∈ S.G D ℚ j, (e.α *ᵥ x) ⬝ᵥ aux_sym_9261 B.D.L ℚ *ᵥ e.α *ᵥ u = 0 := fun j u t => by
    have := aux_eq_lem_8861 (L := B.D.L) (e.α *ᵥ D.w) (e.α *ᵥ x) (e.α *ᵥ u)
    rw [← aux_eq_lem_5909, ← aux_eq_lem_5909, show ad D.L ℚ D.w *ᵥ x = _ from h, show ad D.L ℚ D.w *ᵥ u = _ from t, mulVec_smul, mulVec_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, ← add_eq_zero_iff_eq_neg, ← add_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  refine eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_7 B.D.mem) (funext fun i => ?_)
  obtain ⟨u, t⟩ := (Submodule.eq_top_of_finrank_eq (e.inj.1.trans (finrank_fin_fun ℚ).symm)).ge (Submodule.mem_top (x := Pi.single i 1))
  have : (e.α *ᵥ x) ⬝ᵥ aux_sym_9261 B.D.L ℚ *ᵥ e.α *ᵥ u = 0 := by
    rw [← aux_decl_456 (D := D) u]; simp only [mulVec_add, dotProduct_add, o _ _ (aux_lem_419 u), o _ _ (aux_sym_341 u), o _ _ (aux_sym_1112 u), add_zero]
  rwa [show e.α *ᵥ u = _ from t, dotProduct_mulVec, dotProduct_single, mul_one] at this
theorem eq_zero_of_complex_lem_124 {x : aux_sym_3583 n ℂ} (h : aux_sym_822 e.ρ x = 0) (k : aux_sym_3042 ℂ e.α *ᵥ x = 0) : x = 0 := eq_zero_of_linear_map_lem_18 fun φ => e.inj.2.1 _
  (by rw [← eq_of_linear_map_complex_lem_7, h, Matrix.map_zero _ φ.map_zero]) (by rw [← aux_eq_lem_13155, k]; exact funext fun _ => φ.map_zero)
theorem aux_eq_lem_2228 (x y : aux_sym_3583 n ℂ) : aux_sym_822 e.ρ (ad D.L ℂ x *ᵥ y) = aux_sym_822 e.ρ x * aux_sym_822 e.ρ y - aux_sym_822 e.ρ y * aux_sym_822 e.ρ x :=
  aux_lem_4604 (U := ⊤) (V := LinearMap.eqLocus (aux_sym_822 e.ρ ∘ₗ (ad D.L ℂ x).mulVecLin)
    ((LinearMap.mulLeft ℂ (aux_sym_822 e.ρ x) - LinearMap.mulRight ℂ (aux_sym_822 e.ρ x)) ∘ₗ aux_sym_822 e.ρ)) (fun u _ => of_linear_map_lem_17 fun φ => by
      show (aux_sym_822 e.ρ (ad D.L ℂ x *ᵥ _)).map φ = (_ * aux_sym_822 e.ρ _ - aux_sym_822 e.ρ _ * _).map φ
      rw [complex_eq_of_linear_map_lem_5, Matrix.map_sub _ φ.map_sub, aux_sym_6485, aux_eq_lem_4021, eq_of_linear_map_complex_lem_7, eq_of_linear_map_complex_lem_7, ← (e.aux_sym_1028 _).2.2, ← S.aux_eq_lem_3564]
      exact congrArg _ (funext fun i => aux_eq_lem_12763 φ _ u)) (aux_lem_3956.2 fun _ => trivial)
theorem aux_iff_lem_1768 (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) {A} : A ∈ (e.aux_sym_6587 U).1 ↔ ∃ x ∈ U, e.ρ x = A :=
  ⟨fun h => (LieSubalgebra.lieSpan_le (K := ⟨U.map e.ρ, by
    rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
    exact ⟨_, s x a y b, (e.aux_sym_1028 x).2.2 y⟩⟩)).2 (fun _ k => k) h, fun h => LieSubalgebra.subset_lieSpan h⟩
variable (P) in
def H : Matrix (Fin B.E.n) (Fin n) ℚ := of fun i => Sum.elim P e.α (B.e.symm i)
theorem aux_eq_lem_16389 {R : Type} [Field R] (x : aux_sym_3583 n R) : aux_sym_3042 R (H e P) *ᵥ x = aux_sym_2902.aux_sym_297 B.e (aux_sym_3042 R P *ᵥ x) (aux_sym_3042 R e.α *ᵥ x) := funext fun i => by
  obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp only [aux_sym_2902.aux_sym_297, H, aux_sym_3042, mulVec, dotProduct, map_apply, of_apply, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.row] <;> rfl
theorem aux_lem_780 {R : Type} {x x' : aux_sym_3583 B.aux_sym_9779.n R} {y y' : aux_sym_3583 B.D.n R} : aux_sym_2902.aux_sym_297 B.e x y = aux_sym_2902.aux_sym_297 B.e x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨funext fun i => by simpa [aux_sym_2902.aux_sym_297] using congrFun h (B.e (.inl i)), funext fun i => by
    simpa [aux_sym_2902.aux_sym_297] using congrFun h (B.e (.inr i))⟩, fun h => by rw [h.1, h.2]⟩
theorem aux_sym_4828 {R : Type} [Field R] {x : aux_sym_3583 n R} : aux_sym_3042 R (H e P) *ᵥ x = 0 ↔ aux_sym_3042 R P *ᵥ x = 0 ∧ aux_sym_3042 R e.α *ᵥ x = 0 := by
  rw [aux_eq_lem_16389, ← aux_lem_780, show aux_sym_2902.aux_sym_297 B.e (0 : aux_sym_3583 _ R) 0 = 0 from funext fun i => by obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp [aux_sym_2902.aux_sym_297]]
theorem aux_lem_31703 {z : B.P r} : aux_sym_135 (B.aux_decl_311 z) = I • aux_sym_3042 ℂ (H e P) *ᵥ ν ↔ aux_sym_135 (B.π (aux_sym_2832.aux_sym_358 z.1)) = I • aux_sym_3042 ℂ P *ᵥ ν ∧ aux_sym_135 z.2 = I • aux_sym_3042 ℂ e.α *ᵥ ν := by
  rw [← mulVec_smul, ← mulVec_smul, ← mulVec_smul, aux_eq_lem_16389, ← aux_lem_780, show aux_sym_135 (B.aux_decl_311 z) = aux_sym_2902.aux_sym_297 B.e (aux_sym_135 (B.π (aux_sym_2832.aux_sym_358 z.1))) (aux_sym_135 z.2) from
    funext fun i => by obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp [aux_sym_2902.aux_sym_297, aux_decl_311, aux_sym_135]]
variable (a : AuxStruct182)
include a
theorem aux_eq_lem_1108 : ∃ P : Matrix (Fin B.aux_sym_9779.n) (Fin n) ℚ, ∀ x, B.ρ (P *ᵥ x) = aux_sym_8626 (e.ρ x) := by
  choose c h using fun i => (B.aux_sym_10830.2.1 _).1 (aux_lem_24740 a (e.aux_sym_1028 (Pi.single i 1)).1)
  refine ⟨(of c)ᵀ, fun x => ?_⟩
  rw [pi_eq_sum_univ' x]
  ext i j
  simp [mulVec_sum, mulVec_smul, Matrix.sum_apply, show ∀ k, (of c).row k = c k from fun _ => rfl, h, aux_sym_8626]
theorem aux_lem_3931 (m : μ ∈ aux_sym_108 D μ₀ U) : ∃ w ∈ U, e.α *ᵥ w = 0 ∧ ∃ v S, e.ρ w = aux_sym_241 (-1) 0 v S := by
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := (e.pt μ _).1 ⟨m.1, rfl⟩
  obtain ⟨ψ, h⟩ := Module.Projective.exists_dual_eq_one ℚ (show (-1 : ℝ) ≠ 0 by simp)
  let φ : ℂ →ₗ[ℚ] ℚ := ψ ∘ₗ imLm.restrictScalars ℚ
  refine ⟨φ ∘ ((2 * I) • μ), aux_lem_3956.1 ((aux_sym_13 U).smul_mem _ m.2) φ, ?_, ?_⟩
  · rw [← aux_eq_lem_13155, mulVec_smul, mul_smul, show I • aux_sym_3042 ℂ e.α *ᵥ μ = _ from aux_sym_5336.symm]
    exact funext fun i => by simp [φ, aux_sym_135]
  · rw [← eq_of_linear_map_complex_lem_7, map_smul, show (2 * I) • aux_sym_822 e.ρ μ = _ from aux_sym_5555.symm, (a.l.aux_sym_8447 g r _ k.1).2.2.1, eq_of_linear_map_complex_lem_13]
    refine ⟨_, _, congrFun₂ (congrArg₂ aux_sym_241 ?_ (Matrix.ext fun i j => by simp [φ, aux_sym_2832.aux_sym_267])) _ _⟩
    simpa [φ, neg_eq_iff_eq_neg] using h
theorem split (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ aux_sym_108 D μ₀ U) {d} (h : d ∈ U) (k : aux_sym_8626 (e.ρ d) = 0) :
    ∃ d' ∈ U, e.ρ d' = 0 ∧ e.α *ᵥ d' = e.α *ᵥ d := by
  obtain ⟨w, aux_sym_3055, aux_sym_2416, v₀, S₀, aux_sym_9490⟩ := aux_lem_3931 e a m
  obtain ⟨c, b, v, S, -, -, q⟩ := (aux_iff_lem_698 a).1 (e.aux_sym_1028 d).1
  obtain rfl : b = 0 := (aux_eq_lem_15271 a c b v S).symm.trans (q ▸ k)
  have M := (a.l.aux_sym_1008 g r).1 ℚ
  have st : ∀ (t : ℚ), ∀ x ∈ U, ∀ v S, e.ρ x = aux_sym_241 0 0 v S → ∃ y ∈ U, e.α *ᵥ y = e.α *ᵥ x ∧
      e.ρ y = aux_sym_241 0 0 (v + t • v) (S + t • (aux_sym_2832.aux_sym_6869 v₀ v + (2 : ℚ) • S)) := fun t x u v S q =>
    ⟨x + t • ad D.L ℚ w *ᵥ x, add_mem u (U.smul_mem t (s w aux_sym_3055 x u)), by simp only [mulVec_add, mulVec_smul, aux_eq_lem_5909, aux_sym_2416, aux_eq_zero_lem_1359]; simp, by
      rw [map_add, map_smul, (e.aux_sym_1028 w).2.2, q, aux_sym_9490, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [aux_sym_9078.aux_sym_2941]) (by simp [aux_sym_9078.aux_sym_2941]),
        (M _ _ _ _ _ _ _ _ _).1]; simp⟩
  obtain ⟨x, x1, aux_sym_9368, aux_sym_9616⟩ := st (-1) _ (add_mem h (U.smul_mem c aux_sym_3055)) (v + c • v₀) (S + c • S₀) (by
    rw [map_add, map_smul, q, aux_sym_9490, (M _ _ _ _ _ _ _ _ _).1]; simp)
  obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := st (-2⁻¹) x x1 _ _ aux_sym_9616
  refine ⟨y, aux_sym_2778, h_step_28263.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), by
    rw [y2, aux_sym_9368, mulVec_add, mulVec_smul, aux_sym_2416, smul_zero, add_zero]⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show aux_sym_2832.aux_sym_6869 v₀ 0 = 0 by simp [aux_sym_2832.aux_sym_6869], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]
variable (p : ∀ x, B.ρ (P *ᵥ x) = aux_sym_8626 (e.ρ x))
include p
theorem aux_eq_lem_6952 (x : aux_sym_3583 n ℚ) : H e P * ad D.L ℚ x = ad B.E.L ℚ (H e P *ᵥ x) * H e P := aux_eq_lem_4159 fun y => by
  have h := aux_eq_lem_16389 (R := ℚ) e (P := P)
  simp only [eq_of_matrix_lem_130] at h
  rw [← mulVec_mulVec, ← mulVec_mulVec, h, h, h, B.aux_sym_10405.1, aux_eq_lem_5909, show P *ᵥ ad D.L ℚ x *ᵥ y = ad B.aux_sym_9779.L ℚ (P *ᵥ x) *ᵥ P *ᵥ y from
    B.aux_sym_10830.1 (by rw [B.aux_sym_10830.2.2.2.1, p, p, p, (e.aux_sym_1028 x).2.2]; exact aux_sym_3503 a (e.aux_sym_1028 x).1 (e.aux_sym_1028 y).1)]
  simp [aux_sym_2902.aux_sym_3452, aux_sym_2902.aux_sym_297, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_assoc]
theorem complex_eq_lem_627 (x y : aux_sym_3583 n ℂ) : aux_sym_3042 ℂ (H e P) *ᵥ ad D.L ℂ x *ᵥ y = ad B.E.L ℂ (aux_sym_3042 ℂ (H e P) *ᵥ x) *ᵥ aux_sym_3042 ℂ (H e P) *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (of_linear_map_lem_17 fun φ => by rw [aux_eq_lem_4021, aux_sym_6485, S.aux_eq_lem_3564, S.aux_eq_lem_3564, aux_eq_lem_13155, aux_eq_lem_6952 e a p])
omit a in
theorem aux_eq_lem_12813 : (e.aux_sym_6587 U).2 = U.map (H e P).mulVecLin := le_antisymm (Submodule.span_le.2 fun _ ⟨x, u, _, h, k⟩ =>
  ⟨x, u, (aux_eq_lem_16389 e x).trans (by rw [k, B.aux_sym_10830.1 (h.trans (p x).symm)]; rfl)⟩) fun _ ⟨x, u, h⟩ =>
    Submodule.subset_span ⟨x, u, _, p x, h.symm.trans (aux_eq_lem_16389 e x)⟩
theorem aux_eq_lem_78 {T : aux_sym_3628 (g + r)} (k : T ∈ aux_sym_2832.aux_sym_10858 g r) (h : aux_sym_2832.aux_sym_8744 T = (2 * I) • aux_sym_822 e.ρ ν) : aux_sym_135 (B.π (aux_sym_2832.aux_sym_358 T)) = I • aux_sym_3042 ℂ P *ᵥ ν := by
  have := congrArg aux_sym_8626 h
  rw [(a.l.aux_sym_8447 g r _ k).2.2.1, ((a.l.aux_sym_1008 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1, B.aux_sym_10830.2.2.2.2.2 (aux_sym_2832.aux_sym_358 T) k.2, ← map_smul,
    show aux_sym_8626 (aux_sym_822 e.ρ _) = aux_sym_822 B.ρ (aux_sym_3042 ℂ P *ᵥ ((2 * I) • ν)) from of_linear_map_lem_17 fun φ => by rw [eq_of_linear_map_complex_lem_7, aux_eq_lem_13155, p, ← eq_of_linear_map_complex_lem_7]; rfl,
    show aux_sym_2832.aux_sym_267 _ = aux_sym_822 B.ρ ((2 : ℂ) • aux_sym_135 (B.π (aux_sym_2832.aux_sym_358 T))) from Matrix.ext fun i j => by
      simp [aux_sym_2832.aux_sym_267, aux_sym_822, Fintype.linearCombination_apply, Matrix.sum_apply, aux_sym_135, aux_sym_9078.toR, toC, Finset.mul_sum, mul_assoc], ← sub_eq_zero, ← map_sub] at this
  have := eq_zero_of_linear_map_lem_18 fun φ => B.aux_sym_10830.1 ((eq_of_linear_map_complex_lem_7 B.ρ φ _).symm.trans (by rw [this, Matrix.map_zero _ φ.map_zero, map_zero]))
  rwa [mulVec_smul, mul_smul, ← smul_sub, smul_eq_zero_iff_right two_ne_zero, sub_eq_zero] at this
theorem complex_eq_lem_269 (m : μ ∈ aux_sym_94 D μ₀) : e.σ μ ∈ B.X r ∧ aux_sym_2832.aux_sym_8744 (e.σ μ).1 = (2 * I) • aux_sym_822 e.ρ μ ∧ aux_sym_135 (B.aux_decl_311 (e.σ μ)) = I • aux_sym_3042 ℂ (H e P) *ᵥ μ :=
  let ⟨k, aux_sym_5336, aux_sym_5555⟩ := (e.pt μ _).1 ⟨m, rfl⟩; ⟨k, aux_sym_5555, (aux_lem_31703 e).2 ⟨aux_eq_lem_78 e a p k.1 aux_sym_5555, aux_sym_5336⟩⟩
theorem aux_decl_282 {l : B.L r} (m : μ ∈ aux_sym_94 D μ₀) : aux_sym_7570 l (e.σ μ) ↔ (∀ A ∈ l.1, auxDef_2505 A) ∧ B.E.Sub l.2 ∧
    μ ∈ aux_sym_13 (l.1.toSubmodule.comap e.ρ ⊓ l.2.comap (H e P).mulVecLin) := by
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := complex_eq_lem_269 e a p m
  have h1 : aux_sym_2832.aux_sym_8744 (e.σ μ).1 ∈ aux_sym_2832.aux_sym_13 l.1 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, e.ρ (φ ∘ μ) ∈ l.1 := by
    rw [aux_sym_5336, Submodule.smul_mem_iff _ (by simp)]
    exact (aux_sym_2832.aux_sym_1764.aux_sym_1381 (U := l.1.toSubmodule)).trans (forall_congr' fun φ => by rw [eq_of_linear_map_complex_lem_7]; rfl)
  have h2 : B.aux_decl_311 (e.σ μ) ∈ aux_sym_4713 l.2 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, H e P *ᵥ (φ ∘ μ) ∈ l.2 := by
    simp only [← LT.A.aux_lem_1289, aux_sym_5555, Submodule.smul_mem_iff _ I_ne_zero, aux_lem_3956, aux_eq_lem_13155]
  exact ⟨fun h => ⟨h.1.2.1, h.2.2.1, aux_lem_3956.2 fun φ => ⟨h1.1 h.1.2.2 φ, h2.1 h.2.2.2 φ⟩⟩, fun h => ⟨⟨k.1, h.1, h1.2 fun φ =>
    (aux_lem_3956.1 h.2.2 φ).1⟩, (B.aux_sym_10405.2.1 _ _).2 ⟨B.aux_sym_10830.2.2.2.2.1.mapsTo k.1.2, k.2⟩, h.2.1, h2.2 fun φ => (aux_lem_3956.1 h.2.2 φ).2⟩⟩
theorem aux_lem_9887 (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ aux_sym_108 D μ₀ U) : aux_sym_7570 (e.aux_sym_6587 U) (e.σ μ) :=
  (aux_decl_282 e a p m.1).2 ⟨fun A h => let ⟨x, _, k⟩ := (aux_iff_lem_1768 e s).1 h; k ▸ (e.aux_sym_1028 x).1, by
    rw [aux_eq_lem_12813 e p]
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, s x u y v, by simp only [mulVecLin_apply, mulVec_mulVec, aux_eq_lem_6952 e a p]⟩,
  aux_lem_3956.2 fun φ => have u := aux_lem_3956.1 m.2 φ; ⟨(aux_iff_lem_1768 e s).2 ⟨_, u, rfl⟩, (aux_eq_lem_12813 e p).ge ⟨_, u, rfl⟩⟩⟩
omit a p in
theorem aux_lem_7480 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : aux_sym_13 (U.map A.mulVecLin) ≤ (aux_sym_13 U).map (aux_sym_3042 ℂ A).mulVecLin :=
  aux_lem_4604 (by rintro _ ⟨x, u, rfl⟩; exact ⟨_, aux_sym_3826 u, aux_sym_4256 A x⟩)
theorem lift (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ aux_sym_108 D μ₀ U) {z} (h : aux_sym_7570 (e.aux_sym_6587 U) z) :
    z ∈ e.σ '' aux_sym_108 D μ₀ U := by
  obtain ⟨x, x1, aux_sym_9368⟩ := (Submodule.span_le (p := (aux_sym_13 U).map (aux_sym_822 e.ρ))).2 (by
    rintro _ ⟨A, k, rfl⟩
    obtain ⟨x, u, rfl⟩ := (aux_iff_lem_1768 e s).1 k
    exact ⟨_, aux_sym_3826 u, complex_eq_of_linear_map_lem_5 _ x⟩) ((aux_sym_2832.aux_sym_13 _).smul_mem (2 * I)⁻¹ h.1.2.2)
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_lem_7480 _ (aux_eq_lem_12813 e p ▸ (aux_sym_13 _).smul_mem I⁻¹ (LT.A.aux_lem_1289.2 h.2.2.2))
  rw [eq_inv_smul_iff₀ (by simp), eq_comm] at aux_sym_9368 y2
  replace y2 := (aux_lem_31703 e).1 y2
  obtain ⟨k, ⟨aux_sym_5336, aux_sym_5555⟩, aux_sym_3657⟩ := aux_lem_4604 (U := U ⊓ LinearMap.ker P.mulVecLin) (V := ((aux_sym_13 U ⊓ LinearMap.ker (aux_sym_822 e.ρ)).map (aux_sym_3042 ℂ e.α).mulVecLin).comap
    (aux_sym_3042 ℂ e.α).mulVecLin) (fun d u => let ⟨d', b, c, q⟩ := split e a s m u.1 (by rw [← p, show P *ᵥ d = 0 from u.2, map_zero])
      ⟨_, ⟨aux_sym_3826 b, (complex_eq_of_linear_map_lem_5 _ d').trans (c ▸ Matrix.map_zero _ Rat.cast_zero)⟩, (aux_sym_4256 _ d').trans (q ▸ (aux_sym_4256 _ d).symm)⟩)
    (aux_lem_3956.2 fun φ => ⟨aux_lem_3956.1 (sub_mem x1 aux_sym_2778) φ, (aux_eq_lem_13155 φ P _).symm.trans (by
      rw [mulVec_sub, smul_right_injective _ I_ne_zero ((aux_eq_lem_78 e a p h.1.1 aux_sym_9368).symm.trans y2.1), sub_self]
      exact funext fun _ => φ.map_zero)⟩)
  have := (e.pt (x - k) z).2 ⟨⟨h.1.1, ((B.aux_sym_10405.2.1 _ _).1 h.2.1).2⟩, y2.2.trans (congrArg _ (show _ = aux_sym_3042 ℂ e.α *ᵥ _ by
    rw [mulVec_sub, show aux_sym_3042 ℂ e.α *ᵥ k = aux_sym_3042 ℂ e.α *ᵥ _ from aux_sym_3657, mulVec_sub, sub_sub_cancel])),
    aux_sym_9368.trans (congrArg _ (show _ = aux_sym_822 e.ρ _ by rw [map_sub, show aux_sym_822 e.ρ k = 0 from aux_sym_5555, sub_zero]))⟩
  exact ⟨_, ⟨this.1, sub_mem x1 aux_sym_5336⟩, this.2.symm⟩
variable (m : μ ∈ aux_sym_94 D μ₀)
include m
theorem aux_decl_69 (x) : (2 * I) • aux_sym_822 e.ρ (ad D.L ℂ μ *ᵥ x) = aux_sym_2832.aux_sym_8744 (e.σ μ).1 * aux_sym_822 e.ρ x - aux_sym_822 e.ρ x * aux_sym_2832.aux_sym_8744 (e.σ μ).1 := by
  rw [aux_eq_lem_2228, (complex_eq_lem_269 e a p m).2.1, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem aux_decl_116 (x) : ad B.E.L ℂ (aux_sym_135 (B.aux_decl_311 (e.σ μ))) *ᵥ aux_sym_3042 ℂ (H e P) *ᵥ x = I • aux_sym_3042 ℂ (H e P) *ᵥ ad D.L ℂ μ *ᵥ x := by
  rw [complex_eq_lem_627 e a p, (complex_eq_lem_269 e a p m).2.2, aux_sym_8511, smul_mulVec]
theorem top : aux_sym_7570 (e.aux_sym_6587 ⊤) (e.σ μ) := aux_lem_9887 e a p (fun _ _ _ _ => trivial) ⟨m, aux_lem_3956.2 fun _ => trivial⟩
theorem aux_decl_179 : (aux_sym_2832.aux_sym_7649 (e.σ μ).1).det ≠ 0 := (a.l.aux_sym_8447 g r _ (complex_eq_lem_269 e a p m).1.1).1
theorem aux_sym_1323 (x) : Q (ad D.L ℂ μ) x ∈ E (ad D.L ℂ μ) := aux_lem_613.2 (by
  suffices ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x = ad D.L ℂ μ *ᵥ x by rw [Q, mulVec_smul, mulVec_sub, ← smul_neg, neg_sub, this]
  refine sub_eq_zero.1 (eq_zero_of_complex_lem_124 e ?_ ((aux_sym_4828 e (P := P)).1 ?_).2)
  · have := aux_lem_21552 (aux_decl_179 e a p m)
    rw [(complex_eq_lem_269 e a p m).2.1, smul_mul_smul_comm, show 2 * I * (2 * I) = -4 by linear_combination 4 * I_mul_I, neg_smul, neg_inj,
      ← eq_inv_smul_iff₀ (by simp)] at this
    simp only [map_sub, aux_eq_lem_2228, mul_sub, sub_mul, ← mul_assoc, this]
    simp only [mul_assoc, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  · have := congrArg (· *ᵥ aux_sym_3042 ℂ (H e P) *ᵥ x) (complex_eq_lem_155 (connectedComponentIn_subset _ _ (top e a p m).2.1))
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec, aux_decl_116 e a p m, mulVec_smul] at this
    rw [smul_smul, I_mul_I, neg_one_smul, neg_inj] at this
    rw [mulVec_sub, eq_of_complex_lem_600 this, sub_self])
theorem aux_sym_1492 (x) : B.E.pm (B.aux_decl_311 (e.σ μ)) *ᵥ aux_sym_3042 ℂ (H e P) *ᵥ x = aux_sym_3042 ℂ (H e P) *ᵥ Q (ad D.L ℂ μ) x := by
  simp only [Q, AuxStruct54.pm, AuxStruct54.aux_sym_905, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, aux_decl_116 e a p m, mulVec_smul, mulVec_sub, smul_smul, I_mul_I]
  module
theorem aux_sym_4257 (x) : ev e.ρ (e.σ μ).1 (ad D.L ℂ μ *ᵥ x) = -ev e.ρ (e.σ μ).1 x := (smul_right_inj (show 2 * I ≠ 0 by simp)).1 (by
  have d := aux_decl_179 e a p m
  simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, aux_decl_69 e a p m, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, aux_sym_2832.aux_sym_1764.eq_of_det_lem_35 d, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (aux_sym_2832.aux_sym_8744 _), ((aux_sym_2832.aux_sym_1764.iff_of_complex_lem_86 _ _).1 ((aux_sym_2832.aux_sym_1764.aux_iff_lem_517 d _).2 rfl)).1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  module)
theorem aux_decl_150 : B.E.slice (e.aux_sym_6587 ⊤).2 (B.aux_decl_311 (e.σ μ)) = (E (ad D.L ℂ μ)).map (aux_sym_3042 ℂ (H e P)).mulVecLin := by
  rw [aux_eq_lem_12813 e p]
  refine le_antisymm (fun y h => ?_) ?_
  · obtain ⟨x, -, rfl⟩ := aux_lem_7480 _ h.1
    obtain ⟨u, t⟩ := h.2
    refine ⟨_, aux_sym_1323 e a p m x, (aux_sym_1492 e a p m x).symm.trans ?_⟩
    simp only [mulVecLin_apply] at t ⊢
    rw [← t, mulVec_mulVec, aux_eq_lem_10668 (connectedComponentIn_subset _ _ (top e a p m).2.1)]
  · rintro _ ⟨x, h, rfl⟩
    refine ⟨aux_lem_3956.2 fun φ => ⟨_, trivial, (aux_eq_lem_13155 φ _ x).symm⟩, _, (aux_sym_1492 e a p m x).trans (congrArg (aux_sym_3042 ℂ (H e P) *ᵥ ·) ?_)⟩
    simp only [Q, aux_lem_613.1 h, mulVec_neg]; module
theorem e2 : aux_sym_2832.aux_sym_5355 ((e.aux_sym_6587 ⊤).1 ⊓ aux_sym_6 g r) (e.σ μ).1 =
    finrank ℂ ((E (ad D.L ℂ μ) ⊓ LinearMap.ker (aux_sym_3042 ℂ (H e P)).mulVecLin).map (ev e.ρ (e.σ μ).1)) := by
  have s : ∀ x ∈ (⊤ : aux_sym_5898 n), ∀ y ∈ (⊤ : aux_sym_5898 n), ad D.L ℚ x *ᵥ y ∈ (⊤ : aux_sym_5898 n) := fun _ _ _ _ => trivial
  refine congrArg (fun W : Submodule ℂ _ => finrank ℂ W) (le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x h =>
    aux_lem_4604 (U := LinearMap.ker (H e P).mulVecLin) (fun u t => ?_) (aux_lem_3956.2 fun φ => (aux_eq_lem_13155 φ _ x).symm.trans ?_)))
  · rintro _ ⟨A, ⟨u, v⟩, rfl⟩
    obtain ⟨x, -, rfl⟩ := (aux_iff_lem_1768 e s).1 u
    have v := ((aux_iff_lem_347 a).1 v).2
    obtain ⟨y, -, aux_sym_2778, y2⟩ := split e a s ⟨m, aux_lem_3956.2 fun _ => trivial⟩ trivial v
    have t : H e P *ᵥ (x - y) = 0 := (aux_sym_4828 e (R := ℚ)).2 ⟨B.aux_sym_10830.1 (by rw [eq_of_matrix_lem_130, p, map_sub, aux_sym_2778, sub_zero, v, map_zero]), by
      rw [eq_of_matrix_lem_130, mulVec_sub, y2, sub_self]⟩
    refine ⟨_, ⟨aux_sym_1323 e a p m (aux_decl_221 ℂ (x - y)), (aux_sym_1492 e a p m _).symm.trans (by rw [aux_sym_4256, t]; simp [← Pi.zero_def])⟩, ?_⟩
    rw [Q, map_smul, map_sub, aux_sym_4257 e a p m, aux_sym_4257 e a p m, aux_lem_23390, map_sub, aux_sym_2778, sub_zero]
    beta_reduce
    module
  · exact Submodule.subset_span ⟨e.ρ u, ⟨(aux_iff_lem_1768 e s).2 ⟨u, trivial, rfl⟩, (aux_iff_lem_347 a).2 ⟨(e.aux_sym_1028 u).1, by
      rw [← p, show P *ᵥ u = 0 from ((aux_sym_4828 e (R := ℚ)).1 t).1, map_zero]⟩⟩, (aux_lem_23390 _ _ u).symm⟩
  · rw [show aux_sym_3042 ℂ (H e P) *ᵥ x = 0 from h.2]; exact funext fun _ => φ.map_zero
theorem dim (aux_sym_10256 : F.aux_sym_3740) : aux_sym_5355 (e.aux_sym_6587 ⊤) (e.σ μ) = n - (ad D.L ℂ μ + 1).rank := by
  have u : (e.aux_sym_6587 ⊤).2 ≤ Submodule.span ℚ {b | ∃ A ∈ (e.aux_sym_6587 ⊤).1, aux_sym_8626 A = B.ρ fun i => b (B.e (.inl i))} := by
    rw [aux_eq_lem_12813 e p]
    rintro _ ⟨x, -, rfl⟩
    exact Submodule.subset_span ⟨_, (aux_iff_lem_1768 e (U := ⊤) fun _ _ _ _ => trivial).2 ⟨x, trivial, rfl⟩, (p x).symm.trans (congrArg _ (funext fun i => by
      rw [mulVecLin_apply, show H e P *ᵥ x = _ from aux_eq_lem_16389 (R := ℚ) e x]; simp [aux_sym_2902.aux_sym_297, eq_of_matrix_lem_130]))⟩
  have v := aux_lem_11293 (ev e.ρ (e.σ μ).1) (E (ad D.L ℂ μ) ⊓ LinearMap.ker (aux_sym_3042 ℂ (H e P)).mulVecLin) fun x h z => eq_zero_of_complex_lem_124 e (aux_lem_25856 (aux_decl_179 e a p m) (by
    have := aux_decl_69 e a p m x
    rw [aux_lem_613.1 h.1, map_neg, smul_neg] at this
    rw [sub_eq_add_neg, this, add_sub_cancel]) z) ((aux_sym_4828 e).1 h.2).2
  have w := (ad D.L ℂ μ + 1).mulVecLin.finrank_range_add_finrank_ker.trans (finrank_fin_fun ℂ)
  rw [aux_sym_5355, inf_eq_left.2 u, ← (aux_sym_10256 _ _ _ (aux_lem_4423 (top e a p m).2)).2.2.2.2.2.2.1, aux_decl_150 e a p m, ← aux_sym_6, e2 e a p m, v, add_comm, aux_sym_53]
  exact eq_tsub_of_add_eq ((add_comm _ _).trans w)
omit p e m
theorem aux_lem_32795 (x : AuxStruct44) (l1 : finrankDef_40) : AuxNs3028 := by
  intro n D μ₀ m g r B 𝔲 e
  obtain ⟨P, p⟩ := aux_eq_lem_1108 e a
  have M := a.l.aux_sym_1008 g r
  have u0 : ∀ y ∈ D.u, e.α *ᵥ y = 0 := fun y h => aux_eq_zero_lem_1819 e (k := 1) (D.low h)
  refine ⟨dim e a p (mem_connectedComponentIn m) x.aux_sym_10256, ?_, fun U s μ h => ⟨aux_lem_9887 e a p s h, fun k A u => ?_, Set.ext fun z =>
    ((((l1 g r B).2 _ _).1 (aux_lem_9887 e a p s h)).2 z).trans ⟨lift e a p s h, fun ⟨ν, b, c⟩ => c ▸ aux_lem_9887 e a p s b⟩⟩, fun l μ h k u => ?_⟩
  · have z : aux_sym_241 0 0 0 0 = (0 : AuxNs196 (g + r) ℚ) := by simpa using (M.1 ℚ 0 0 (-1) 0 0 0 0 0 0).1.symm
    let f : aux_sym_2832.AuxNs4330 r ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ :=
      { toFun := aux_sym_241 0 0 0
        map_add' := fun S S' => by simpa using (M.1 ℚ         0 0 1 0 0 0 0 S S').1.symm
        map_smul' := fun t S => by simpa [z] using (M.1       ℚ 0 0 t 0 0 0 0 0 S).1.symm }
    rw [← aux_lem_11293 f 𝔲 fun S _ q => ((M.1 ℚ 0 0 0 0 0 0 0      S 0).2.1.1 (q.trans z.symm)).2.2.2, ← aux_lem_11293 e.ρ D.u fun y h q => e.inj.2.1 y q (u0 y h),
      show 𝔲.map f = D.u.map e.ρ from Submodule.ext fun       A => by
        simpa only [Submodule.mem_map, eq_comm, f, LinearMap.coe_mk, AddHom.coe_mk] using (M.2.2.1 𝔲 A).symm.trans (e.aux_sym_4960.2 A)]
  · obtain ⟨y, b, rfl⟩ := (e.aux_sym_4960.2 A).1 u
    exact (aux_iff_lem_1768 e s).2 ⟨y, k b, rfl⟩
  have t := (aux_decl_282 e a p h).1 k
  refine ⟨l.1.toSubmodule.comap e.ρ ⊓ l.2.comap (H e P).mulVecLin, fun y b z c => ⟨show e.ρ _ ∈ l.1 from (e.aux_sym_1028 y).2.2 z ▸ l.1.lie_mem b.1 c.1,
    show H e P *ᵥ _ ∈ l.2 by rw [mulVec_mulVec, aux_eq_lem_6952 e a p, ← mulVec_mulVec]; exact t.2.1 _ b.2 _ c.2⟩, fun y b => ?_,
    Set.ext fun ν => and_congr_right fun c => .symm (((((l1 g r B).2 _ _).1 k).2 _).trans ((aux_decl_282 e a p c).trans
      ⟨fun q => q.2.2, fun q => ⟨t.1, t.2.1, q⟩⟩))⟩
  have c := (e.aux_sym_4960.2 _).2 ⟨y, b, rfl⟩
  obtain ⟨S, -, q⟩ := (M.2.2.1 𝔲 _).1 c
  exact ⟨u c, show H e P *ᵥ y ∈ l.2 from ((aux_sym_4828 e (R := ℚ)).2 ⟨B.aux_sym_10830.1 (by rw [eq_of_matrix_lem_130, p, q, aux_eq_lem_15271 a, map_zero]), u0 y b⟩).symm ▸ zero_mem _⟩

end AuxNs1671.MatrixDetNs37
