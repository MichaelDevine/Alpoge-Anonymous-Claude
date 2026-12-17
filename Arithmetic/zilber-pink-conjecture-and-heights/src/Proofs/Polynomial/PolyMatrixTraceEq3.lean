import Proofs.Polynomial.PolyMatrixDetLe6
import Proofs.Matrix.MatrixDetTraceLe5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_463
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2902.aux_sym_5562
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509 aux_lem_31129)
open aux_sym_9078 (matrixDef_73)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_sym_352 aux_decl_110 aux_decl_297)
variable {n : ℕ} {D : AuxStruct54} {U W : aux_sym_5898 D.n} {x y w z : aux_sym_3583 D.n ℝ} {N : ℕ} {v : aux_sym_5046 D.n ℤ} {t : aux_sym_3583 D.n ℤ} {γ : aux_sym_5527 D.n}

theorem trace_eq_lem_80 (A : aux_sym_5046 n ℤ) : (matrixDef_73 A).trace = (A.trace : ℤ) := by simp [trace, matrixDef_73]
theorem aux_le_lem_10267 {A B : aux_sym_5046 n ℤ} {a b : ℝ} (h : ∀ i j, |(A i j : ℝ)| ≤ a) (k : ∀ i j, |(B i j : ℝ)| ≤ b) (i j : Fin n) :
    |((A * B) i j : ℝ)| ≤ Fintype.card (Fin n) * (a * b) := aux_sym_2859.Z.sum_le_lem_22 (h i) fun l => k l j
theorem aux_sym_4960 (h : y ∈ D.X) : (D.aux_sym_6532 y)ᵀ = D.aux_sym_6532 y := (aux_sym_122.aux_lem_24295 h).1
theorem aux_sym_151 (s1 : aux_sym_9078.AuxNs238) (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) : aux_sym_2288 := fun D P P' c hc => by
  obtain ⟨C, H⟩ := aux_sym_352 (κ := Fin D.n) s1 aux_sym_7098 aux_sym_4813 hc
  obtain ⟨p, hp⟩ := Finite.exists_le fun q : Fin D.n × Fin D.n => |(P'.1 q.1 q.2 : ℝ)|
  obtain ⟨p', hp'⟩ := Finite.exists_le fun q : Fin D.n × Fin D.n => |(P⁻¹.1 q.1 q.2 : ℝ)|
  refine ⟨Fintype.card (Fin D.n) * (Fintype.card (Fin D.n) * (p * (C * 2)) * p'),
    fun x x' A B ν ⟨hx, χ, w⟩ ⟨hx', χ', w'⟩ e n0 t i j => ?_⟩
  have b := H _ _ χ χ' (P'⁻¹.1 * A * P.1) (P⁻¹.1 * B * P'.1) (2 * ν) w w' (by positivity) (by
    have c : ∀ (γ : aux_sym_5527 D.n) (Z : aux_sym_5046 D.n ℝ), matrixDef_73 γ.1 * (matrixDef_73 γ⁻¹.1 * Z) = Z := fun γ Z => by
      rw [← mul_assoc, show matrixDef_73 γ.1 * matrixDef_73 γ⁻¹.1 = 1 from (aux_eq_lem_10532 γ).1, one_mul]
    change (matrixDef_73 P.1)ᵀ * _ * matrixDef_73 P.1 * _ = ((matrixDef_73 P'.1)ᵀ * _ * matrixDef_73 P'.1 * _)ᵀ
    simp only [aux_eq_lem_13430, mul_assoc, c]
    simp only [transpose_mul, transpose_transpose, aux_sym_4960 hx', mul_assoc]
    rw [← mul_assoc (D.aux_sym_6532 x), ← e, mul_assoc]) (by
    rw [← aux_eq_lem_13430, trace_eq_lem_80, ← mul_assoc, trace_mul_comm]
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    linarith)
  have := aux_le_lem_10267 (B := P⁻¹.1) (aux_le_lem_10267 (A := P'.1) (fun i j => hp (i, j)) b) (fun i j => hp' (i, j)) i j
  rw [show P'.1 * (P'⁻¹.1 * A * P.1) * P⁻¹.1 = A by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]] at this
  exact this.trans_eq (by ring)

theorem all {W : Submodule ℝ (aux_sym_3583 n ℝ)} (h : ∀ i, aux_sym_8218 (aux_sym_7755 (Pi.single i 1)) ∈ W) (w : aux_sym_3583 n ℝ) : w ∈ W := by
  rw [pi_eq_sum_univ' w]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h i using 1
  funext j; simp only [aux_sym_8218, aux_sym_7755, Pi.single_apply]; split_ifs <;> simp
theorem aux_sym_8374 (v : aux_sym_5046 n ℤ) (a : aux_sym_3583 n ℤ) : matrixDef_73 v *ᵥ aux_sym_8218 (aux_sym_7755 a) = aux_sym_8218 (aux_sym_7755 (v *ᵥ a)) := by
  funext i; simp [matrixDef_73, aux_sym_8218, aux_sym_7755, mulVec, dotProduct]
theorem aux_sym_139 (h : ∀ i, aux_sym_7755 (v *ᵥ Pi.single i 1) ∈ W) (w : aux_sym_3583 D.n ℝ) : matrixDef_73 v *ᵥ w ∈ aux_sym_4713 W :=
  all (W := (aux_sym_4713 W).comap (matrixDef_73 v).mulVecLin) (fun i => by
    rw [Submodule.mem_comap, mulVecLin_apply, aux_sym_8374]; exact aux_sym_7515 (h i)) w
theorem aux_sym_115 (o : D.aux_sym_5787 U y) (m : w ∈ aux_sym_4713 U) (k : ∀ z ∈ aux_sym_4713 U, w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z = 0) : w = 0 := by_contra fun ne => by
  have := (aux_sym_122.aux_lem_24295 o.1).dotProduct_mulVec_pos ne
  rw [star_trivial, aux_lem_31129, k _ (aux_sym_122.aux_mem_lem_1262 o m), neg_zero] at this
  exact this.false
section
variable (p : D.AuxNs244 U N v)
include p
theorem aux_decl_421 : (0 : ℝ) < N := Nat.cast_pos.2 p.1
theorem aux_decl_233 (w : aux_sym_3583 D.n ℝ) : matrixDef_73 v *ᵥ w ∈ aux_sym_4713 U := aux_sym_139 (fun _ => (p.2 _).1) w
theorem aux_decl_287 (w : aux_sym_3583 D.n ℝ) (hz : z ∈ aux_sym_4713 U) : (matrixDef_73 v *ᵥ w) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z = N * (w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z) := by
  rw [eq_comm, ← sub_eq_zero, ← smul_eq_mul, ← smul_dotProduct, ← sub_dotProduct]
  refine all (W := LinearMap.ker ((dotProductBilin ℝ ℝ).flip (aux_sym_9261 D.L ℝ *ᵥ z) ∘ₗ ((N : ℝ) • LinearMap.id - (matrixDef_73 v).mulVecLin)))
    (fun i => ?_) w
  change ((N : ℝ) • aux_sym_8218 _ - matrixDef_73 v *ᵥ _) ⬝ᵥ _ = 0
  rw [aux_sym_8374, show ∀ a b : aux_sym_3583 D.n ℚ, (N : ℝ) • aux_sym_8218 a - aux_sym_8218 b = aux_sym_8218 ((N : ℚ) • a - b) from fun a b => funext fun i => by simp [aux_sym_8218]]
  exact aux_sym_122.aux_lem_7492 (dotProductBilin ℝ ℝ (aux_sym_8218 ((N : ℚ) • aux_sym_7755 (Pi.single i 1) - aux_sym_7755 (v *ᵥ Pi.single i 1))) ∘ₗ (aux_sym_9261 D.L ℝ).mulVecLin) ⊥
    (fun b m => (Submodule.mem_bot ℝ).2 ((aux_sym_122.aux_eq_lem_5730 _ b).trans (by rw [(p.2 _).2 b m, Rat.cast_zero]))) hz
variable (o : D.aux_sym_5787 U y)
include o
theorem aux_sym_838 (m : w ∈ aux_sym_4713 U) : matrixDef_73 v *ᵥ w = (N : ℝ) • w := sub_eq_zero.1 (aux_sym_115 o (sub_mem (aux_decl_233 p w) (Submodule.smul_mem _ _ m))
  fun _ k => by rw [sub_dotProduct, aux_decl_287 p w k, smul_dotProduct, smul_eq_mul, sub_self])
theorem aux_sym_2364 : (matrixDef_73 v)ᵀ * D.aux_sym_6532 y = D.aux_sym_6532 y * matrixDef_73 v := aux_lem_10768 fun a b => by
  have k : ∀ a b, N * (a ⬝ᵥ D.aux_sym_6532 y *ᵥ matrixDef_73 v *ᵥ b) = (matrixDef_73 v *ᵥ a) ⬝ᵥ D.aux_sym_6532 y *ᵥ matrixDef_73 v *ᵥ b := fun a b => by
    rw [aux_lem_31129, aux_lem_31129, aux_decl_287 p a (aux_sym_122.aux_mem_lem_1262 o (aux_decl_233 p b)), mul_neg]
  have s : ∀ a b, a ⬝ᵥ D.aux_sym_6532 y *ᵥ b = b ⬝ᵥ D.aux_sym_6532 y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, aux_sym_4960 o.1, dotProduct_comm]
  refine mul_left_cancel₀ (aux_decl_421 p).ne' ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, k, dotProduct_mulVec a, vecMul_transpose, s _ b, k, s]
theorem aux_sym_7726 : (((v * v).trace : ℤ) : ℝ) ≤ (D.n * N ^ 2 + 1 : ℕ) := by
  have q : matrixDef_73 v * matrixDef_73 v = (N : ℝ) • matrixDef_73 v := Matrix.ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, aux_sym_838 p o (aux_decl_233 p _), smul_mulVec]
  have := aux_decl_110 (P := (N : ℝ)⁻¹ • matrixDef_73 v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ (aux_decl_421 p).ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ (aux_decl_421 p), Fintype.card_fin] at this
  rw [← trace_eq_lem_80, aux_eq_lem_13430, q, trace_smul, smul_eq_mul]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left this (aux_decl_421 p).le]
theorem aux_sym_5684 (h : ∀ i, aux_sym_7755 (v *ᵥ Pi.single i 1) ∈ W) : U ≤ W := fun _ m =>
  aux_iff_lem_1369.1 (((aux_sym_4713 W).smul_mem_iff (aux_decl_421 p).ne').1 (aux_sym_838 p o (aux_sym_7515 m) ▸ aux_sym_139 h _))
end
theorem aux_sym_119 {s C : ℝ} {m : ℕ} (h : s ≤ C * m) : s ≤ (⌈C⌉₊ * m : ℕ) :=
  h.trans (Nat.cast_mul (α := ℝ) _ m ▸ mul_le_mul_of_nonneg_right (Nat.le_ceil C) m.cast_nonneg)
theorem aux_sym_1650 (aux_sym_2767 : auxDef_1901) (P : aux_sym_5527 D.n) {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, ∀ U y N, D.aux_sym_22 P c y → D.aux_sym_5787 U y → D.AuxNs313 U N →
    AuxNs4273 U (C * N ^ 2) ∧ ∃ v, D.AuxNs244 U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  obtain ⟨C, H⟩ := aux_sym_2767 D P c hc
  refine ⟨⌈C⌉₊, fun U y N r o d => ?_⟩
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' := fun i j => aux_sym_119 (m := N ^ 2) ((b i j).trans_eq (by rw [Nat.cast_pow]))
  refine ⟨aux_sym_5684 ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i

theorem aux_lem_313 (a : AuxNs2409 D U t x) : ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 := a.2 _ a.1 (aux_sym_6513 _)
theorem aux_eq_lem_4048 (aux_sym_5791 : F.aux_sym_10759) (o : D.aux_sym_5787 U y) (m : x ∈ D.aux_sym_179 U y) (a : AuxNs2409 D U t x) (b : AuxNs2409 D U t y) : x = y := by
  let Z := U ⊓ Submodule.comap (ad D.L ℚ (aux_sym_7755 t)).mulVecLin ⊥
  have z : ∀ w ∈ Z, ad D.L ℚ (aux_sym_7755 t) *ᵥ w = 0 := fun _ => And.right
  have h : ∀ w ∈ Z, ad D.L ℝ y *ᵥ aux_sym_8218 w = 0 := fun w k => b.2 w k.1 (by rw [aux_eq_lem_10312, z w k, neg_zero])
  have e := ((aux_sym_5791 D ⊥ y (aux_sym_122.aux_lem_18342 o.1)).2.1 Z ⟨o.1, fun u k w l => ⟨o.2.1 u k.1 w l.1, (aux_sym_211 _ _ _).trans (by
      rw [z u k, z w l, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero])⟩, fun w k => by rw [h w k]; exact zero_mem _⟩
    fun _ k => ⟨k.1, aux_sym_122.aux_sym_7129 bot_le k.2⟩).2 (Nat.div_le_div_right (Submodule.finrank_mono fun w k => by
      have := aux_eq_lem_12914 o.1 k.2
      rw [show ad D.L ℝ y *ᵥ w = 0 from aux_sym_10238 (W := ⊥) h w k.1, mulVec_zero, zero_eq_neg] at this
      exact this ▸ zero_mem _))
  refine sub_eq_zero.1 ((aux_lem_31391 (W := ⊥)).2 (fun w (k : w = 0) => k ▸ funext fun _ => Rat.cast_zero)
    (e.ge ⟨m.1, aux_eq_lem_7561.ge ⟨m.2, comap_iff_of_matrix_lem.2 ?_⟩⟩).2)
  rw [← aux_eq_lem_11692, mulVec_sub, aux_eq_lem_10312 _ x, aux_eq_lem_10312 _ y, aux_lem_313 a, aux_lem_313 b, sub_self]
  exact zero_mem _
theorem aux_lem_30875 (h : auxDef_4889 D.L D.y₀ γ) (a : AuxNs2409 D U t x) : AuxNs2409 D (U.map (aux_sym_5088 γ).mulVecLin) (γ.1 *ᵥ t) (aux_sym_47 γ x) := by
  refine ⟨⟨_, a.1, (aux_eq_lem_11509 _ _).symm⟩, ?_⟩
  rintro _ ⟨b, m, rfl⟩ e
  rw [aux_eq_lem_11509] at e
  have e' : ad D.L ℝ x *ᵥ aux_sym_8218 b = 0 := a.2 b m (by
    rw [← one_mulVec (ad D.L ℚ b *ᵥ _), ← (aux_eq_lem_10532 γ).2, ← mulVec_mulVec, (aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 h) b (aux_sym_7755 t)).trans e, mulVec_zero])
  rw [aux_sym_8701, mulVecLin_apply, aux_sym_122.eq_of_matrix_lem_167, aux_sym_122.aux_eq_lem_9447]
  exact (aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 h) x (aux_sym_8218 b)).symm.trans (by rw [e', mulVec_zero])
theorem aux_eq_lem_12043 (h : auxDef_4889 D.L D.y₀ γ) : (matrixDef_73 γ.1)ᵀ * D.aux_sym_6532 (aux_sym_47 γ x) = D.aux_sym_6532 x * matrixDef_73 γ⁻¹.1 := by
  change (aux_sym_7426 ℝ γ)ᵀ * -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L (aux_sym_7426 ℝ γ *ᵥ x)) = -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L x) * aux_sym_7426 ℝ γ⁻¹
  rw [aux_sym_10576.aux_sym_2332 (aux_eq_lem_13218 h) (aux_eq_lem_10532 γ).1, mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, aux_eq_lem_15457 h]
theorem aux_sym_3752 (h : ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0) : (matrixDef_73 (ad D.L ℤ t))ᵀ * D.aux_sym_6532 x = D.aux_sym_6532 x * matrixDef_73 (-ad D.L ℤ t) := by
  have c : Commute (ad D.L ℝ x) (ad D.L ℝ (aux_sym_8218 (aux_sym_7755 t))) := sub_eq_zero.1 (by rw [← aux_eq_lem_5927, h, aux_eq_zero_lem_1359])
  have e : matrixDef_73 (ad D.L ℤ t) = ad D.L ℝ (aux_sym_8218 (aux_sym_7755 t)) := by
    rw [aux_eq_lem_11692, aux_eq_lem_12982]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  rw [show matrixDef_73 (-ad D.L ℤ t) = -matrixDef_73 (ad D.L ℤ t) from Matrix.ext fun _ _ => Int.cast_neg _, e, AuxStruct54.aux_sym_6532, neg_mul_neg, mul_neg,
    ← mul_assoc, aux_eq_lem_351, neg_mul, neg_neg, mul_assoc, mul_assoc,
    ((Commute.one_left _).add_left ((c.pow_left 2).smul_left (2 : ℝ))).eq]

open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
theorem aux_sym_9222 (aux_sym_2767 : auxDef_1901) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_9828 : auxDef_11408) (aux_sym_10448 : aux_sym_5618) (bs : aux_sym_2288) :
    aux_sym_6445 := fun D P P' c hc => by
  obtain ⟨a, ha⟩ := aux_sym_10448 D
  obtain ⟨C1, h1⟩ := aux_sym_1650 aux_sym_2767 P hc
  obtain ⟨aux_sym_2246, h2⟩ := aux_sym_1650 aux_sym_2767 P' hc
  obtain ⟨aux_sym_6164, h3⟩ := bs D P P' c hc
  obtain ⟨aux_sym_8862, h4⟩ := bs D P' P' c hc
  obtain ⟨k, hk⟩ := aux_decl_11 ((2 * (C aux_sym_2246 * .X ^ 2 + C ⌈aux_sym_8862⌉₊ * (.X + 1) + C ⌈aux_sym_6164⌉₊ * (C D.n * (((C C1 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun y U X Y r aux_sym_1530 d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, aux_sym_1860, -⟩ := aux_sym_10256 D U y aux_sym_1530.1
  obtain ⟨N, nb, aux_sym_9322⟩ := (ha (D.aux_sym_5619 U) _ ((ha U _ (h1 U y X r aux_sym_1530.1 d).1).2 ⊥ (show (⊥ : aux_sym_5898 D.n) ≤ _ from bot_le)).2).1 y aux_sym_1860
  obtain ⟨v, aux_sym_2167⟩ := ((aux_sym_10256 D _ y aux_sym_1860).2.1 N).1 aux_sym_9322
  obtain ⟨S, S1, aux_sym_7370⟩ := aux_decl_297 (aux_sym_2246 * X ^ 2 + ⌈aux_sym_8862⌉₊ * (Y + 1) + ⌈aux_sym_6164⌉₊ * (D.n * N ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : aux_sym_3583 D.n ℝ) => ∃ V t, D.aux_sym_5787 V p ∧ D.AuxNs244 V X (of fun i j => d (0, i, j)) ∧
      AuxNs2409 D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (N : ℝ) • p - matrixDef_73 (of fun i j => d (2, i, j)) *ᵥ y ∈ aux_sym_4713 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ ⟨V', t', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩
    obtain rfl := le_antisymm (aux_sym_5684 a2 a1 fun _ => (aux_sym_6691.2 _).1) (aux_sym_5684 aux_sym_6691 aux_sym_8407 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (aux_injective_lem_139 D.mem
      (by rw [aux_eq_lem_12982, aux_eq_lem_12982, aux_sym_6438, aux_sym_9087] : ad D.L ℚ (aux_sym_7755 t) = ad D.L ℚ (aux_sym_7755 t'))) i)
    refine aux_eq_lem_4048 aux_sym_5791 aux_sym_8407 ⟨a1.1, ((aux_sym_4713 V).smul_mem_iff (aux_decl_421 aux_sym_2167).ne').1 ?_⟩ a3 aux_sym_5404
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem aux_sym_6135 aux_sym_7089)
  refine ⟨S, S1.trans (le_trans ?_ (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  · have := X.le_add_right Y
    have := Y.le_add_left X
    have : N ≤ ((C1 * (X + Y) ^ 2 + 2) ^ a + 2) ^ a := nb.trans (by gcongr)
    gcongr
  have g := (((lv D 3).1 γ).1 hγ).1
  have h_step_8300 := ((aux_sym_5791 D U y aux_sym_1530.1).1 x m).1
  have o' := (aux_sym_122.aux_sym_79 lv aux_sym_6849 g h_step_8300).1
  obtain ⟨-, v', h_step_7448, aux_sym_8407⟩ := h2 _ _ X r' o' (aux_sym_122.aux_lem_17073 g d)
  have p' := aux_lem_30875 g pi
  have aux_sym_6691 := h4 _ _ _ _ (Y + 1 : ℕ) r' r' (aux_sym_3752 (aux_lem_313 p')) (by positivity) (by
    have : (γ.1 *ᵥ t) ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ γ.1 *ᵥ t = aux_decl_12 D t t := by
      conv_rhs => rw [aux_decl_12, ← aux_eq_lem_15457 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [neg_mul, trace_neg, ← trace_eq_lem_82, this]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have aux_sym_5404 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * N ^ 2 + 1 : ℕ) r r' (by
    rw [aux_eq_lem_13430, aux_eq_lem_13430, transpose_mul, mul_assoc, aux_eq_lem_12043 g, ← mul_assoc, aux_sym_2364 aux_sym_2167 (aux_sym_10256 D U x h_step_8300).2.2.2.1, ← mul_assoc]
    refine congrArg (· * _) (aux_lem_10768 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, aux_lem_31129, aux_lem_31129, aux_sym_122.aux_eq_lem_5950 aux_sym_1860 m.2 (aux_decl_233 aux_sym_2167 b)]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact aux_sym_7726 aux_sym_2167 aux_sym_1860)
  refine aux_sym_7370 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_step_7448, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(aux_sym_8407 i j).trans (Nat.cast_le.2 (by omega)), (aux_sym_119 (aux_sym_6691 i j)).trans (Nat.cast_le.2 (by omega)),
      (aux_sym_119 (aux_sym_5404 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := aux_sym_838 aux_sym_2167 aux_sym_1860 hz
    rw [mulVec_sub, aux_sym_115 aux_sym_1860 (aux_decl_233 aux_sym_2167 u) fun z k => (aux_decl_287 aux_sym_2167 u k).trans (mul_eq_zero_of_right _
      (((aux_sym_9828 D).2 y aux_sym_1530.1.1).2.2 U ((aux_sym_5655 D U y).2 aux_sym_1530).2.1 u hu z k)), sub_zero] at e
    change (N : ℝ) • matrixDef_73 γ.1 *ᵥ x - matrixDef_73 (γ.1 * v) *ᵥ y ∈ _
    rw [aux_eq_lem_13430, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add]
    exact aux_sym_122.aux_mem_lem_127 (Submodule.smul_mem _ _ (add_mem m.2 hu))

theorem aux_decl_282 {V : aux_sym_5898 D.n} (o : D.aux_sym_5787 U x) (hy : y ∈ D.X) (hm : U ≤ D.aux_decl_364 y) (m : x - y ∈ aux_sym_4713 U) (a : D.aux_sym_7570 V x)
    (b : ∀ u ∈ V, ∀ u' ∈ V, ad D.L ℚ u *ᵥ u' ∈ D.aux_decl_364 x) : D.aux_sym_7570 (U ⊔ V ⊓ aux_sym_6519 D U U) y ∧
      ∀ u ∈ U ⊔ V ⊓ aux_sym_6519 D U U, ∀ u' ∈ U ⊔ V ⊓ aux_sym_6519 D U U, ad D.L ℚ u *ᵥ u' ∈ D.aux_decl_364 y := by
  have key : ∀ W, U ≤ W → (∀ u ∈ V ⊓ aux_sym_6519 D U U, ∀ u' ∈ V ⊓ aux_sym_6519 D U U, ad D.L ℚ u *ᵥ u' ∈ W) →
      ∀ u ∈ U ⊔ V ⊓ aux_sym_6519 D U U, ∀ u' ∈ U ⊔ V ⊓ aux_sym_6519 D U U, ad D.L ℚ u *ᵥ u' ∈ W := fun W l k u p u' p' => by
    obtain ⟨c, hc, e, he, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨c', hc', e', aux_sym_7719, rfl⟩ := Submodule.mem_sup.1 p'
    rw [aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, aux_eq_lem_10312 e c']
    exact add_mem (l (add_mem (o.2.1 c hc c' hc') (aux_iff_lem_523.1 aux_sym_7719.2 c hc)))
      (add_mem (l (neg_mem (aux_iff_lem_523.1 he.2 c' hc'))) (k e he e' aux_sym_7719))
  refine ⟨⟨hy, key _ le_sup_left fun u p u' p' => Submodule.mem_sup_right ⟨a.2.1 u p.1 u' p'.1, aux_iff_lem_523.2 fun c k => ?_⟩, ?_⟩,
    key _ hm fun u p u' p' => (sInf_le ⟨(aux_lem_32166 hy).2.1, ?_⟩ : D.aux_decl_364 x ≤ D.aux_decl_364 y) (b u p.1 u' p'.1)⟩
  · rw [aux_sym_211, aux_eq_lem_10312 u]
    exact add_mem (aux_iff_lem_523.1 p'.2 _ (aux_iff_lem_523.1 p.2 c k)) (neg_mem (aux_iff_lem_523.1 p.2 _ (aux_iff_lem_523.1 p'.2 c k)))
  · rw [← sub_sub_cancel x y]
    refine sub_mem (aux_sym_122.aux_sym_7129 le_sup_right (aux_eq_lem_7561.ge ⟨a.2.2, aux_lem_33201.2 fun φ => aux_iff_lem_523.2 fun c k => ?_⟩))
      (aux_sym_122.aux_sym_7129 le_sup_left m)
    rw [aux_eq_lem_10312, ← aux_eq_lem_3564]
    exact neg_mem (aux_lem_33201.1 (o.2.2 c k) φ)
  · rw [← sub_add_cancel x y]
    exact add_mem (aux_sym_122.aux_sym_7129 hm m) (aux_lem_32166 hy).2.2

theorem aux_sym_7625 (aux_sym_3555 : auxDef_12687) (aux_sym_2767 : auxDef_1901) (lv : F.aux_sym_3085) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_10448 : aux_sym_5618) (aux_sym_9739 : AuxNs81) : aux_sym_9099 := fun D => by
  obtain ⟨c, PP, hc, R⟩ := aux_sym_3555 D
  obtain ⟨a, ha⟩ := aux_sym_10448 D
  choose C1 h1 using fun P : aux_sym_5527 D.n => aux_sym_1650 aux_sym_2767 P hc
  obtain ⟨k, hk⟩ := aux_decl_11 ((((C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun U y x X N₁ o hm m d aux_sym_822 => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R x m.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (aux_sym_122.aux_sym_79 lv aux_sym_6849 g ((aux_sym_5791 D U y o).1 x m).1).1
  have e := (aux_sym_6849 D D _ U y ((lv D 1).2 γ g) o).2.2.2.1
  rw [aux_sym_122.aux_eq_lem_9447] at e
  obtain ⟨V, a1, a2, d'⟩ := (((aux_sym_9739 D).2 x m.1).2 N₁ aux_sym_822).1 γ hγ
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_decl_282 o' (aux_sym_122.aux_sym_7798 g o.1) (e ▸ Submodule.map_mono hm) ((aux_sym_122.aux_sym_79 lv aux_sym_6849 g o).2.1.le ⟨x, m, rfl⟩).2 a1 a2
  have l := Finset.le_sup (f := C1) hP
  have s1 := mono (Y := PP.sup C1 * (X + N₁) ^ 2) (h1 P _ _ X r o' (aux_sym_122.aux_lem_17073 g d)).1 (by gcongr; omega)
  have s2 := mono (Y := PP.sup C1 * (X + N₁) ^ 2) (h1 P _ _ N₁ r (aux_lem_4423 a1) d').1 (by gcongr; omega)
  obtain ⟨N, nb, aux_sym_9054⟩ := (ha _ _ (aux_decl_213 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ (mono s2 (Nat.le_add_left _ _))).2 _
    (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))).1 (Nat.le_add_right _ _)))).1 _ (aux_lem_4423 aux_sym_8407)
  have := (((aux_sym_9739 D).2 _ aux_sym_8407.1).2 N ⟨_, aux_sym_8407, aux_sym_6691, aux_sym_9054⟩).1 γ⁻¹ (inv_mem hγ)
  rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324] at this
  exact ⟨N, this, nb.trans (hk _)⟩

end aux_sym_6671.aux_sym_2902.aux_sym_463
