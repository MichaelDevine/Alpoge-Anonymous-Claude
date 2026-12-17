import Proofs.MvPolynomial.MvpolyMatrixDetEq68
import Proofs.Matrix.MatrixSubmoduleLinearMap115
import Proofs.Matrix.MatrixDetLinearMapMem3

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.AuxNs5249
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S AuxNs6218
open aux_sym_9078 (aux_sym_6975 AuxNs196 aux_sym_3628 aux_sym_2941 aux_sym_9036 aux_sym_1179)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_8656 AuxNs4330 auxDef_11792 auxDef_12460 auxDef_13014 auxDef_11251 aux_sym_7858 aux_sym_267)

variable {n g r k : ℕ} {D : aux_sym_2482 n} {μ₀ μ x y s s' : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)
theorem aux_sym_294 {P : aux_sym_3583 n ℂ → Prop} (h : ∀ x, P (aux_decl_221 ℂ x)) (a : ∀ x y (t : ℂ), P x → P y → P (x + t • y)) (x : aux_sym_3583 n ℂ) : P x := by
  have z : P 0 := by convert h 0; ext; simp [aux_decl_221]
  rw [pi_eq_sum_univ' x]
  refine Finset.sum_induction _ _ (fun x y p q => by simpa using a x y 1 p q) z fun i _ => ?_
  have := a 0 _ (x i) z (h (Pi.single i 1))
  rw [zero_add] at this
  convert this; ext j; simp [aux_decl_221, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
def aux_sym_4416 : aux_sym_3583 n ℂ →ₗ[ℂ] AuxNs196 (g + r) ℂ := Fintype.linearCombination ℂ fun i => aux_sym_2832.toC (e.ρ (Pi.single i 1))
theorem eq_of_linear_map_complex_lem_21 (φ : ℂ →ₗ[ℚ] ℚ) (x : aux_sym_3583 n ℂ) : (aux_sym_4416 e x).map φ = e.ρ (φ ∘ x) := by
  conv_rhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext a b
  simp [aux_sym_4416, Fintype.linearCombination_apply, Matrix.sum_apply, aux_sym_2832.toC, mul_comm (x _), ← Rat.smul_def, mul_comm (φ _)]
theorem complex_eq_lem_672 (x : aux_sym_3583 n ℚ) : aux_sym_4416 e (aux_decl_221 ℂ x) = aux_sym_3042 ℂ (e.ρ x) := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b; simp [aux_sym_4416, Fintype.linearCombination_apply, Matrix.sum_apply, aux_sym_2832.toC, aux_sym_3042, aux_decl_221]
theorem complex_eq_lem_404 (x y : aux_sym_3583 n ℂ) : aux_sym_4416 e (ad D.L ℂ x *ᵥ y) = aux_sym_4416 e x * aux_sym_4416 e y - aux_sym_4416 e y * aux_sym_4416 e x := by
  induction x using aux_sym_294 with
  | h x =>
    refine of_linear_map_lem_17 fun φ => ?_
    rw [eq_of_linear_map_complex_lem_21, show ad D.L ℂ (aux_decl_221 ℂ x) = aux_sym_3042 ℂ (ad D.L ℚ x) from (aux_eq_lem_10227 (Rat.castHom ℂ) x).symm, aux_eq_lem_13155, (e.aux_sym_1028 x).2.2,
      Matrix.map_sub _ (map_sub φ), complex_eq_lem_672, aux_eq_lem_4021, aux_sym_6485, eq_of_linear_map_complex_lem_21]
  | a x z t p q =>
    rw [aux_sym_5935, aux_sym_8511, add_mulVec, smul_mulVec, map_add, map_smul, p, q, map_add, map_smul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
theorem complex_eq_lem_326 (x : aux_sym_3583 n ℂ) : aux_sym_3042 ℂ e.α * ad D.L ℂ x = ad B.D.L ℂ (aux_sym_3042 ℂ e.α *ᵥ x) * aux_sym_3042 ℂ e.α :=
  of_linear_map_lem_17 fun φ => by rw [aux_eq_lem_4021, aux_sym_6485, S.aux_eq_lem_3564, S.aux_eq_lem_3564, aux_eq_lem_13155, (e.aux_sym_1028 _).2.1]
theorem complex_eq_lem_214 (x y : aux_sym_3583 n ℂ) : aux_sym_3042 ℂ e.α *ᵥ ad D.L ℂ x *ᵥ y = ad B.D.L ℂ (aux_sym_3042 ℂ e.α *ᵥ x) *ᵥ aux_sym_3042 ℂ e.α *ᵥ y := by
  rw [mulVec_mulVec, complex_eq_lem_326, mulVec_mulVec]
theorem aux_lem_31333 (h : aux_sym_4416 e x = 0) (h' : aux_sym_3042 ℂ e.α *ᵥ x = 0) : x = 0 := eq_zero_of_linear_map_lem_18 fun φ => e.inj.2.1 _
  (by rw [← eq_of_linear_map_complex_lem_21, h]; exact Matrix.map_zero _ (map_zero φ)) (by rw [← aux_eq_lem_13155, h']; exact funext fun _ => map_zero φ)
theorem inj (h : aux_sym_4416 e x = aux_sym_4416 e y) (h' : aux_sym_3042 ℂ e.α *ᵥ x = aux_sym_3042 ℂ e.α *ᵥ y) : x = y :=
  sub_eq_zero.1 (aux_lem_31333 e (by rw [map_sub, h, sub_self]) (by rw [mulVec_sub, h', sub_self]))
theorem aux_sym_3067 (x : aux_sym_3583 n ℂ) : aux_sym_2941 (aux_sym_4416 e x) ∧ ∃ c : ℂ, ∀ j, aux_sym_4416 e x *ᵥ aux_sym_2832.low ℂ g j = -c • aux_sym_2832.low ℂ g j := by
  induction x using aux_sym_294 with
  | h x =>
    obtain ⟨a, c, b⟩ := (e.aux_sym_1028 x).1
    rw [complex_eq_lem_672]
    refine ⟨aux_lem_22712 (Rat.castHom ℂ) a, -c, fun j => funext fun i => ?_⟩
    have := congrFun (b j) i
    simp [aux_sym_2832.low, aux_sym_3042, Pi.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp
  | a x z t p q =>
    obtain ⟨p, c, p'⟩ := p
    obtain ⟨q, c', q'⟩ := q
    rw [map_add, map_smul]
    refine ⟨?_, c + t * c', fun j => by rw [add_mulVec, smul_mulVec, p', q']; module⟩
    rw [aux_sym_2941, transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_add_add_comm, ← smul_add,
      show _ + _ = _ from p, show _ + _ = _ from q, smul_zero, add_zero]
theorem matrix_complex_eq_lem_36 : ∃ β : Matrix (Fin n) (Fin B.D.n) ℂ, aux_sym_3042 ℂ e.α * β = 1 :=
  (aux_eq_lem_9693 (e.inj.1.trans (Fintype.card_fin _).symm)).elim fun β b => ⟨aux_sym_3042 ℂ β, by rw [← eq_of_matrix_lem_643, b, aux_eq_lem_9661]⟩
theorem complex_eq_zero_lem_31 (h : x ∈ G D ℂ (k + 1)) : aux_sym_3042 ℂ e.α *ᵥ x = 0 := by
  obtain ⟨β, b⟩ := matrix_complex_eq_lem_36 e
  have key : ∀ j, ∀ u ∈ G D ℂ j, (aux_sym_3042 ℂ e.α *ᵥ x) ⬝ᵥ aux_sym_9261 B.D.L ℂ *ᵥ aux_sym_3042 ℂ e.α *ᵥ u = 0 := fun j u m => by
    have := aux_eq_lem_8861 (L := B.D.L) (aux_sym_3042 ℂ e.α *ᵥ aux_decl_221 ℂ D.w) (aux_sym_3042 ℂ e.α *ᵥ x) (aux_sym_3042 ℂ e.α *ᵥ u)
    rw [← complex_eq_lem_214, ← complex_eq_lem_214, show ad D.L ℂ (aux_decl_221 ℂ D.w) *ᵥ x = _ from h, show ad D.L ℂ (aux_decl_221 ℂ D.w) *ᵥ u = _ from m] at this
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 (by push_cast at this ⊢; linear_combination this)).resolve_left
      (Nat.cast_ne_zero.2 (by omega) : ((k + 1 + j : ℕ) : ℂ) ≠ 0)
  refine eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 B.D.mem) (funext fun i => ?_)
  rw [← single_one_dotProduct i (_ *ᵥ _), aux_eq_lem_3627, ← one_mulVec (Pi.single i 1), ← b, ← mulVec_mulVec, ← aux_decl_456 (D := D) (β *ᵥ _)]
  simp only [mulVec_add, dotProduct_add, key _ _ (aux_lem_419 _), key _ _ (aux_sym_341 _), key _ _ (aux_sym_1112 _), add_zero, Pi.zero_apply]
theorem aux_decl_421 (a : ad D.L ℂ μ *ᵥ x = -x) (h : aux_sym_3042 ℂ e.α *ᵥ x = 0) : AuxNs49 D ℂ *ᵥ x = 0 := by
  rw [← aux_decl_456 (D := D) x, mulVec_add, mulVec_add, complex_eq_zero_lem_31 e (aux_sym_341 x), complex_eq_zero_lem_31 e (aux_sym_1112 x), add_zero, add_zero] at h
  have : ad D.L ℂ (AuxNs49 D ℂ *ᵥ x) * aux_sym_3042 ℂ (AuxNs49 D ℚ) = 0 := of_linear_map_lem_17 fun φ => by
    rw [aux_sym_6485, S.aux_eq_lem_3564, Matrix.map_zero _ (map_zero φ)]
    refine aux_eq_lem_4159 fun v => ?_
    rw [← mulVec_mulVec, zero_mulVec]
    exact e.inj.2.2.2 _ (by rw [← aux_eq_lem_6243, aux_eq_lem_13155]; exact aux_lem_419 _) (by rw [← aux_eq_lem_13155, h]; exact funext fun _ => map_zero φ) _ (aux_lem_419 v)
  rw [aux_eq_lem_6243] at this
  rw [← neg_eq_zero, ← mulVec_neg, ← a, (aux_sym_2134 μ x).1, aux_eq_lem_10312, mulVec_mulVec, this, zero_mulVec, neg_zero]
section
variable (M : auxDef_11792)
include M
theorem aux_sym_187 (x : aux_sym_3583 n ℂ) : ∃ c a v S, aux_sym_2941 a ∧ aux_sym_4416 e x = aux_sym_241 c a v S := by
  obtain ⟨p, c, q⟩ := aux_sym_3067 e x
  obtain ⟨a, v, S, h, -, h'⟩ := ((M g r).2.1 ℂ _ c).1 ⟨p, q⟩
  exact ⟨c, a, v, S, h, h'⟩
theorem aux_sym_637 {c a v S} (p : aux_sym_2941 a) (h : aux_sym_4416 e x = aux_sym_241 c a v S) : aux_sym_4416 e (W D ℂ *ᵥ x) = aux_sym_241 0 0 v ((2 : ℂ) • S) := by
  have : aux_sym_4416 e (aux_decl_221 ℂ D.w) = aux_sym_241 (-1) 0 0 0 := by
    rw [complex_eq_lem_672, e.inj.2.2.1, aux_sym_3042, Matrix.map_neg _ Rat.cast_neg, ← neg_one_smul ℂ, aux_sym_2832.aux_sym_237,
      show Matrix.map _ Rat.cast = _ from aux_eq_lem_12282 (Rat.castHom ℂ) _ _ _ _, aux_eq_lem_11169 _ _ _ _ M]
    simp
  rw [W, complex_eq_lem_404, this, h, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 aux_sym_8210 p]
  simp [aux_sym_6869]
theorem aux_decl_137 (h : x ∈ G D ℂ 1) : ∃ v S, aux_sym_4416 e x = aux_sym_241 0 0 v S := by
  obtain ⟨c, a, v, S, p, q⟩ := aux_sym_187 e M x
  exact ⟨_, _, by rw [← aux_sym_637 e M p q, aux_iff_lem_718.1 h, Nat.cast_one, one_smul]⟩
theorem aux_decl_48 (h : x ∈ G D ℂ 2) : ∃ S, aux_sym_4416 e x = aux_sym_241 0 0 0 S := by
  obtain ⟨c, a, v, S, p, q⟩ := aux_sym_187 e M x
  have b := aux_sym_637 e M p q
  rw [aux_iff_lem_718.1 h, map_smul, Nat.cast_ofNat] at b
  obtain rfl : v = 0 := Matrix.ext fun i j => by
    have := congrFun (congrFun b (aux_sym_7858 g r (.inl i))) (aux_sym_7858 g r (.inr (.inr j)))
    rw [Matrix.smul_apply, q, aux_eq_lem_16263, aux_eq_lem_16263, smul_eq_mul] at this
    rw [Matrix.zero_apply]; linear_combination this
  exact ⟨S, smul_right_injective _ (two_ne_zero' ℂ) (b.trans (by simp [aux_eq_lem_11169 _ _ _ _ M]))⟩
end
theorem aux_sym_3351 (h : μ ∈ aux_sym_94 D μ₀) : (e.σ μ).1 ∈ aux_sym_2832.aux_sym_10858 g r ∧ (e.σ μ).2 ∈ B.D.X ∧ aux_sym_3042 ℂ e.α *ᵥ μ = -I • aux_sym_135 (e.σ μ).2 ∧
    aux_sym_2832.aux_sym_8744 (e.σ μ).1 = (2 * I) • aux_sym_4416 e μ := by
  obtain ⟨a, b, c⟩ := (e.pt μ _).1 ⟨h, rfl⟩
  exact ⟨a.1, a.2, by rw [b, smul_smul]; simp [aux_sym_3042], c⟩
theorem aux_lem_17665 (l : aux_sym_9078.AuxNs382) (h : μ ∈ aux_sym_94 D μ₀) : aux_sym_2941 (aux_sym_267 (aux_sym_9078.aux_sym_822 (aux_sym_2832.aux_sym_358 (e.σ μ).1))) :=
  aux_lem_22712 ofRealHom ((l g).1 _ (aux_sym_3351 e h).1.2).2.1
theorem aux_sym_10340 : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
theorem aux_eq_lem_10648 (h : μ ∈ aux_sym_94 D μ₀) (x : aux_sym_3583 n ℂ) :
    aux_sym_2832.aux_sym_8744 (e.σ μ).1 * aux_sym_4416 e x - aux_sym_4416 e x * aux_sym_2832.aux_sym_8744 (e.σ μ).1 = (2 * I) • aux_sym_4416 e (ad D.L ℂ μ *ᵥ x) := by
  rw [(aux_sym_3351 e h).2.2.2, complex_eq_lem_404, smul_mul_assoc, mul_smul_comm, smul_sub]
def Y (T : aux_sym_3628 (g + r)) : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3628 (g + r) where
  toFun x := aux_sym_9036 T * aux_sym_4416 e x * aux_sym_1179 T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' t x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem aux_sym_8968 (T : aux_sym_3628 (g + r)) (x : aux_sym_3583 n ℂ) : Y e T x = aux_sym_9036 T * aux_sym_4416 e x * aux_sym_1179 T := rfl
section
variable (M : auxDef_11251) (h : μ ∈ aux_sym_94 D μ₀)
include M h
theorem aux_lem_21552 : aux_sym_2832.aux_sym_8744 (e.σ μ).1 * aux_sym_2832.aux_sym_8744 (e.σ μ).1 = -1 := by
  have u := (M g r _ (aux_sym_3351 e h).1).1.isUnit
  have d : (fromBlocks (I • 1) 0 0 (-I • 1) * fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ) = -1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [smul_smul]
  rw [aux_sym_2832.aux_sym_8744, mul_assoc, mul_assoc (aux_sym_2832.aux_sym_7649 _) _ (aux_sym_2832.aux_sym_7649 _)⁻¹, nonsing_inv_mul_cancel_left _ _ u, mul_assoc, ← mul_assoc (fromBlocks _ _ _ _), d,
    neg_mul, one_mul, mul_neg, mul_nonsing_inv _ u]
theorem aux_eq_lem_4713 : aux_sym_2832.aux_sym_8744 (e.σ μ).1 * aux_sym_1179 (e.σ μ).1 = I • aux_sym_1179 (e.σ μ).1 := (((M g r _ (aux_sym_3351 e h).1).2.1 _).2 rfl).1
include e in
theorem split (x : aux_sym_3583 n ℂ) : ∃ x' z, ad D.L ℂ μ *ᵥ x' = -x' ∧ x = x' + (ad D.L ℂ μ + 1) *ᵥ z := by
  have c : ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x = ad D.L ℂ μ *ᵥ x := by
    refine inj e ?_ ?_
    · have q := aux_lem_21552 e M h
      rw [(aux_sym_3351 e h).2.2.2, smul_mul_smul_comm, show 2 * I * (2 * I) = -4 by linear_combination 4 * I_mul_I, neg_smul, neg_inj,
        ← eq_inv_smul_iff₀ (by norm_num)] at q
      simp only [complex_eq_lem_404]
      generalize aux_sym_4416 e μ = X at q ⊢
      generalize aux_sym_4416 e x = Z
      calc _ = X * X * (X * Z) - 3 • (X * X * (Z * X)) + 3 • (X * Z * (X * X)) - Z * X * (X * X) := by noncomm_ring
        _ = _ := by simp only [q, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
    · have q := complex_eq_lem_155 (AuxStruct23.aux_sym_283 (aux_sym_3351 e h).2.1)
      simp only [complex_eq_lem_214, (aux_sym_3351 e h).2.2.1, aux_sym_8511, smul_mulVec, mulVec_smul, smul_smul]
      rw [mulVec_mulVec, mulVec_mulVec, ← pow_three' (ad _ _ _), q, neg_mulVec, smul_neg, ← neg_smul]
      congr 1; linear_combination I * I_mul_I
  refine ⟨(2 : ℂ)⁻¹ • (ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x - ad D.L ℂ μ *ᵥ x), x - (2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ x, ?_, ?_⟩ <;>
    simp only [mulVec_smul, mulVec_sub, add_mulVec, one_mulVec, c] <;> module
theorem complex_eq_zero_lem_47 (z : aux_sym_3583 n ℂ) : Y e (e.σ μ).1 ((ad D.L ℂ μ + 1) *ᵥ z) = 0 := by
  have s : aux_sym_2941 (aux_sym_2832.aux_sym_8744 (e.σ μ).1) := by rw [(aux_sym_3351 e h).2.2.2, ← map_smul]; exact (aux_sym_3067 e _).1
  have l := complex_eq_lem_296 (aux_sym_3351 e h).1.1 s
  rw [aux_eq_lem_4713 e M h, transpose_smul, Matrix.smul_mul, ← complex_eq_lem_189 (aux_sym_3351 e h).1.1] at l
  refine (smul_eq_zero.1 ?_).resolve_left aux_sym_10340
  rw [add_mulVec, one_mulVec, map_add, smul_add, ← map_smul, aux_sym_8968, map_smul, ← aux_eq_lem_10648 e h, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.mul_assoc _ (aux_sym_2832.aux_sym_8744 _), aux_eq_lem_4713 e M h, aux_sym_8968]
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]; module
theorem eq_zero_of_complex_lem_113 (a : ad D.L ℂ μ *ᵥ x = -x) (b : Y e (e.σ μ).1 x = 0) : aux_sym_4416 e x = 0 := by
  have p := aux_eq_lem_10648 e h x
  have q := aux_lem_21552 e M h
  have o := aux_eq_lem_4713 e M h
  have l := complex_eq_lem_296 (aux_sym_3351 e h).1.1 (aux_sym_3067 e x).1
  rw [a, map_neg] at p
  rw [aux_sym_8968] at b
  generalize aux_sym_4416 e x = Z at *
  generalize aux_sym_2832.aux_sym_8744 (e.σ μ).1 = X at *
  have c : X * Z = -I • Z := by
    have : (2 * I) • (X * Z + Z * X) = 0 := by
      calc _ = -(X * ((2 * I) • -Z) + ((2 * I) • -Z) * X) := by
            simp only [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]; module
        _ = Z * (X * X) - X * X * Z := by rw [← p]; noncomm_ring
        _ = 0 := by rw [q]; noncomm_ring
    linear_combination (norm := module) (2 : ℂ)⁻¹ • p + (2 : ℂ)⁻¹ • (smul_eq_zero.1 this).resolve_left aux_sym_10340
  have k : ∀ u, aux_sym_9036 (e.σ μ).1 *ᵥ Z *ᵥ u = 0 → Z *ᵥ u = 0 := fun u => aux_lem_27365 o (by rw [mulVec_mulVec, c, smul_mulVec])
  have z : Z * aux_sym_1179 (e.σ μ).1 = 0 := aux_eq_lem_4159 fun u => by
    rw [← mulVec_mulVec, zero_mulVec]; exact k _ (by rw [mulVec_mulVec, mulVec_mulVec, b, zero_mulVec])
  exact aux_eq_lem_4159 fun u => (k u (by rw [mulVec_mulVec, l, z]; simp)).trans (zero_mulVec u).symm
include e in
theorem aux_decl_131 (M' : auxDef_11792) (l : aux_sym_9078.AuxNs382) (m : s ∈ G D ℂ 2) : ad D.L ℂ μ *ᵥ s = -s := by
  obtain ⟨S, q⟩ := aux_decl_48 e M' m
  refine inj e (smul_right_injective _ aux_sym_10340 ((aux_eq_lem_10648 e h s).symm.trans ?_)) (by rw [complex_eq_lem_214, mulVec_neg, complex_eq_zero_lem_31 e m]; simp)
  rw [(M g r _ (aux_sym_3351 e h).1).2.2.1, q, ((M' g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (aux_lem_17665 e l h) aux_sym_8210]
  beta_reduce
  rw [map_neg, q, smul_neg, ← neg_smul, aux_eq_lem_11169 _ _ _ _ M']
  simp [aux_sym_6869]
end
section
variable {aux_sym_7528 : aux_sym_6671.aux_sym_2504 B.D.L B.D.y₀} (h : μ ∈ aux_sym_94 D μ₀) (f : aux_sym_6671.AuxNs564 B.D.L B.D.y₀ (e.σ μ).2 aux_sym_7528)
include h f
theorem complex_eq_zero_lem_28 : (of aux_sym_7528)ᵀ * aux_sym_9261 B.D.L ℂ * aux_sym_3042 ℂ e.α * (ad D.L ℂ μ + 1) = 0 := by
  have a := congrArg (fun Z => Zᵀ * aux_sym_9261 B.D.L ℂ * aux_sym_3042 ℂ e.α) f.2.1
  simp only [← complex_eq_lem_106, transpose_mul, transpose_smul, Matrix.smul_mul, Matrix.mul_assoc (of aux_sym_7528)ᵀ, aux_eq_lem_351, Matrix.neg_mul,
    Matrix.mul_neg, neg_eq_iff_eq_neg] at a
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc _ _ (ad D.L ℂ μ), complex_eq_lem_326, (aux_sym_3351 e h).2.2.1, aux_sym_8511, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_9261 _ _), a, Matrix.mul_assoc, smul_neg, smul_smul]
  simp
theorem complex_eq_zero_lem_50 (hc : Lie.aux_sym_8163) (a : ad D.L ℂ μ *ᵥ x = -x) (b : ((of aux_sym_7528)ᵀ * aux_sym_9261 B.D.L ℂ * aux_sym_3042 ℂ e.α) *ᵥ x = 0) : aux_sym_3042 ℂ e.α *ᵥ x = 0 := by
  have p := AuxStruct23.complex_eq_of_matrix_lem_80 (AuxStruct23.aux_eq_lem_14501 hc f.1) (AuxStruct23.aux_sym_283 f.1) f.2.1 f.2.2
  have c := complex_eq_lem_214 e μ x
  rw [a, mulVec_neg, (aux_sym_3351 e h).2.2.1, aux_sym_8511, neg_smul, neg_mulVec, neg_inj, smul_mulVec] at c
  rw [← mulVec_mulVec] at b
  generalize aux_sym_3042 ℂ e.α *ᵥ x = z at *
  have d : ad B.D.L ℂ (aux_sym_135 (e.σ μ).2) *ᵥ z = -I • z := by
    conv_rhs => rw [c, smul_smul]
    simp
  have q : ((B.D.aux_sym_68 (e.σ μ).2)ᵀ * aux_sym_9261 B.D.L ℂ) *ᵥ z = 0 := by
    rw [p, transpose_mul, Matrix.mul_assoc, ← mulVec_mulVec, b, mulVec_zero]
  refine eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 B.D.mem) (Eq.trans ?_ q)
  simp only [AuxStruct54.aux_sym_68, AuxStruct54.aux_sym_905, transpose_neg, transpose_smul, transpose_add, pow_two, transpose_mul, neg_mul, smul_mul_assoc, add_mul,
    mul_assoc, aux_eq_lem_351, mul_neg]
  rw [← mul_assoc _ᵀ, aux_eq_lem_351]
  simp only [neg_mul, neg_mulVec, smul_mulVec, add_mulVec, ← mulVec_mulVec, d, mulVec_smul, neg_neg, smul_neg, smul_smul]
  simp only [mul_neg, I_mul_I, neg_neg]; module
end
section
variable {R : Type} [Field R] [CharZero R] {s s' : aux_sym_3583 n R}
theorem aux_sym_4811 (h : s ∈ G D R 2) (v : aux_sym_3583 n R) : ad D.L R s *ᵥ v ∈ G D R 2 := by
  rw [← aux_decl_456 (D := D) v, mulVec_add, mulVec_add, aux_sym_2068 h (aux_sym_341 v), aux_sym_6960 h (aux_sym_1112 v), add_zero, add_zero]; simpa only [add_zero] using aux_lem_12509 h (aux_lem_419 v)
theorem aux_eq_zero_lem_1307 (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : ad D.L R s * ad D.L R s' = 0 :=
  aux_eq_lem_4159 fun v => by rw [← mulVec_mulVec, aux_sym_6960 h (aux_sym_4811 h' v), zero_mulVec]
theorem aux_eq_lem_2291 (h : s ∈ G D R 2) : aux_sym_10576 D.L (1 + ad D.L R s) ∧ (1 + ad D.L R s) * (1 + ad D.L R (-s)) = 1 := ⟨fun x => by
    rw [add_mulVec, one_mulVec, aux_sym_5935, add_mul (ad D.L R x), mul_add (ad D.L R (_ *ᵥ _)), aux_eq_zero_lem_1307 (aux_sym_4811 h x) h, aux_eq_lem_5927]
    noncomm_ring, by
  rw [add_mul, mul_add (ad D.L R s), aux_eq_zero_lem_1307 h (neg_mem h), aux_eq_lem_14178]; noncomm_ring⟩
end
theorem aux_lem_30934 (x : aux_sym_3583 n ℂ) : x = aux_sym_135 (re ∘ x) + I • aux_sym_135 (im ∘ x) := funext fun i => by simp [aux_sym_135, mul_comm I]
theorem eq_of_matrix_lem_941 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (A' : Matrix b c ℝ) : (A * A').map ofReal = A.map ofReal * A'.map ofReal :=
  Matrix.map_mul (f := ofRealHom)
theorem aux_eq_lem_3967 {a : aux_sym_5046 n ℝ} (h : auxDef_4889 D μ₀ a) : aux_sym_10576 D.L (a.map ofReal) ∧ a.map ofReal * a⁻¹.map ofReal = 1 := ⟨fun x => by
    have e : ∀ u, a.map ofReal * ad D.L ℂ (aux_sym_135 u) = ad D.L ℂ (a.map ofReal *ᵥ aux_sym_135 u) * a.map ofReal := fun u => by
      rw [← eq_of_matrix_lem_759, complex_eq_lem_106, complex_eq_lem_106, ← eq_of_matrix_lem_941, ← eq_of_matrix_lem_941, h.2.1]
    rw [aux_lem_30934 x]
    simp only [mulVec_add, mulVec_smul, aux_sym_5935, aux_sym_8511, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, e], by
  rw [← eq_of_matrix_lem_941, mul_nonsing_inv _ h.1.isUnit]; exact Matrix.map_one _ ofReal_zero ofReal_one⟩
theorem complex_eq_lem_599 {c c' : aux_sym_5046 n ℂ} (h : aux_sym_10576 D.L c ∧ c * c' = 1) : (ad D.L ℂ (c *ᵥ μ) + 1).rank = (ad D.L ℂ μ + 1).rank := by
  rw [← rank_mul_eq_right_of_isUnit_det c (ad D.L ℂ μ + 1) (isUnit_det_of_right_inverse h.2),
    ← rank_mul_eq_left_of_isUnit_det c' (c * _) (isUnit_det_of_left_inverse h.2), h.1.aux_eq_lem_13733 h.2, mul_add, add_mul, mul_one, h.2]
theorem aux_sym_332 (aux_sym_1524 : auxDef_11238) (h₀ : μ₀ ∈ aux_sym_8060 D) (h : μ ∈ aux_sym_94 D μ₀) : (ad D.L ℂ μ + 1).rank + aux_sym_3558 D μ₀ = n := by
  obtain ⟨a, s, p, q, rfl⟩ := ((aux_sym_1524 n D μ₀ h₀).2.1 μ h).2.1
  rw [← mulVec_mulVec, complex_eq_lem_599 (aux_eq_lem_3967 p), complex_eq_lem_599 (aux_eq_lem_2291 q), aux_sym_3558, Nat.add_sub_cancel' (rank_le_width _)]
theorem complex_iff_lem_46 (aux_sym_1524 : auxDef_11238) (h₀ : μ₀ ∈ aux_sym_8060 D) {F : aux_sym_2504 D μ₀} (f : AuxNs564 D μ₀ μ F) :
    (of F)ᵀ *ᵥ x = 0 ↔ ∃ z, (ad D.L ℂ μ + 1) *ᵥ z = x := by
  have : LinearMap.range (ad D.L ℂ μ + 1).mulVecLin = LinearMap.ker (of F)ᵀ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨z, rfl⟩
      have := congrArg transpose f.2.1
      rw [transpose_mul, transpose_transpose, transpose_neg] at this
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.mul_add, this, Matrix.mul_one,
        neg_add_cancel, zero_mulVec]
    · have a := (of F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
      have b := aux_sym_332 aux_sym_1524 h₀ f.1
      have c := (rank_transpose (of F)).trans f.2.2
      rw [Module.finrank_fin_fun] at a
      unfold rank at b c
      omega
  exact (SetLike.ext_iff.1 this x).symm
theorem of_complex_lem_661 {c c' : aux_sym_5046 n ℂ} (h : aux_sym_10576 D.L c ∧ c * c' = 1) {F : aux_sym_2504 D μ₀} (f : AuxNs564 D μ₀ μ F) (m : c *ᵥ μ ∈ aux_sym_94 D μ₀) :
    AuxNs564 D μ₀ (c *ᵥ μ) (c'ᵀ * of F :) := by
  refine ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_transpose]; exact isUnit_det_of_left_inverse h.2)).trans f.2.2⟩
  change _ * (c'ᵀ * of F) = -(c'ᵀ * of F)
  rw [h.1.aux_eq_lem_13733 h.2, ← Matrix.mul_assoc, ← transpose_mul, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h.2, one_mul, transpose_mul,
    Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
end AuxNs1671.AuxNs5249
