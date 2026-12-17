import Proofs.Polynomial.PolyMatrixTrace16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_3199 Polynomial
open Lie (aux_sym_1028)
open scoped ComplexOrder
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n}
theorem eq_of_matrix_lem_35 {a b : Type} [Fintype b] (K : Type) [Field K] [CharZero K] (p : Matrix a b ℚ) (x : b → ℚ) :
    aux_sym_7848 K p *ᵥ (fun i => (x i : K)) = fun i => ((p *ᵥ x) i : K) := funext fun i => ((Rat.castHom K).map_mulVec p x i).symm
theorem aux_eq_lem_13213 (K : Type) [Field K] [CharZero K] : aux_sym_9261 D.L K = aux_sym_7848 K (aux_sym_9261 D.L ℚ) := by ext; simp [aux_sym_9261]
theorem of_sum_lem_5 {κ : Type} [Fintype κ] {x x' : κ → aux_sym_3583 D.n ℝ} (m : ∀ j, x j ∈ aux_sym_4713 U ∧ x' j ∈ aux_sym_4713 U) (e : ∀ a ∈ U,
    ∑ j, (aux_sym_8218 a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x' j) • x j = aux_sym_8218 a ∧ ∑ j, (aux_sym_8218 a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x j) • x' j = aux_sym_8218 a) :
    aux_sym_2950 U (fun j => aux_sym_135 (x j)) fun j => aux_sym_135 (x' j) := by
  have : ∀ {x x' : κ → aux_sym_3583 D.n ℝ}, (∀ a ∈ U, ∑ j, (aux_sym_8218 a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x' j) • x j = aux_sym_8218 a) →
      ∀ a ∈ aux_sym_13 U, ∑ j, (a ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ aux_sym_135 (x' j)) • aux_sym_135 (x j) = a := fun {x x'} h a b => by
    have k : ∀ a, (∑ j, ((dotProductBilin ℂ ℂ).flip (aux_sym_9261 D.L ℂ *ᵥ aux_sym_135 (x' j))).smulRight (aux_sym_135 (x j))) a =
      ∑ j, (a ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ aux_sym_135 (x' j)) • aux_sym_135 (x j) := fun a => by simp
    rw [← k]
    refine aux_lem_4604 (W := LinearMap.eqLocus _ LinearMap.id) (fun a b => (k _).trans ?_) b
    conv_rhs => rw [← h a b]
    ext i; simp [complex_eq_lem_278, aux_sym_135, dotProduct, mulVec]
  exact ⟨fun j => ⟨aux_sym_3800.2 (m j).1, aux_sym_3800.2 (m j).2⟩, fun a b => ⟨this (fun a b => (e a b).1) a b, this (fun a b => (e a b).2) a b⟩⟩
theorem aux_eq_lem_8334 (x z : aux_sym_3583 D.n ℝ) : x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_2332 D.L y *ᵥ z = (aux_sym_2332 D.L y *ᵥ x) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z := by
  simp only [aux_eq_lem_1590, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, aux_eq_lem_8861, neg_neg]
theorem aux_mem_lem_1435 (t : D.aux_sym_5787 U y) : ∃ (k : ℕ) (b : Fin k → aux_sym_3583 D.n ℝ), (∀ j, b j ∈ aux_sym_4713 U) ∧
    aux_sym_2950 U (fun j => aux_sym_135 (-(aux_sym_2332 D.L y *ᵥ b j))) fun j => aux_sym_135 (b j) := by
  obtain ⟨B, hB⟩ : ∃ B : LinearMap.BilinForm ℝ (aux_sym_4713 U), ∀ x z, B x z = x.1 ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ -(aux_sym_2332 D.L y *ᵥ z) :=
    ⟨(Matrix.toBilin' (aux_sym_9261 D.L ℝ * -aux_sym_2332 D.L y)).restrict _, fun x z => (Matrix.toBilin'_apply' _ x.1 z.1).trans (by
      rw [← mulVec_mulVec, neg_mulVec])⟩
  obtain ⟨k, b, h⟩ := aux_lem_29729 B (fun x z => by rw [hB, hB, mulVec_neg, mulVec_neg, dotProduct_neg, dotProduct_neg, aux_eq_lem_8334, aux_eq_lem_3627])
    fun x n => by rw [hB, mulVec_neg, dotProduct_neg, neg_pos]; exact aux_lt_lem_951 t.1 fun o => n (Subtype.ext o)
  have e : ∀ a ∈ aux_sym_4713 U, ∑ j, (a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ -(aux_sym_2332 D.L y *ᵥ b j)) • (b j).1 = a := fun a m => by
    simpa only [h, hB, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr ⟨a, m⟩)
  have tt : ∀ x, aux_sym_2332 D.L y *ᵥ aux_sym_2332 D.L y *ᵥ x = x := fun x => by rw [mulVec_mulVec, aux_eq_lem_5418 (aux_mem_lem_2605 t.1).1, one_mulVec]
  refine ⟨k, fun j => b j, fun j => (b j).2, of_sum_lem_5 (fun j => ⟨neg_mem (aux_mem_lem_908 t _ (b j).2), (b j).2⟩) fun a m =>
    ⟨?_, e _ (aux_sym_7515 m)⟩⟩
  simpa only [mulVec_sum, mulVec_smul, tt, mulVec_neg, dotProduct_neg, ← aux_eq_lem_8334, neg_smul, smul_neg] using
    congrArg (aux_sym_2332 D.L y *ᵥ ·) (e _ (aux_mem_lem_908 t _ (aux_sym_7515 m)))
structure aux_sym_1158 (U : aux_sym_5898 D.n) (p k : aux_sym_5046 D.n ℚ) : Prop where
  m : ∀ x, p *ᵥ x ∈ U
  fix : ∀ x ∈ U, p *ᵥ x = x
  ad : ∀ x ∈ U, ∀ z, x ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ p *ᵥ z = x ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ z
  inv : aux_sym_9261 D.L ℚ * k = 1
theorem aux_lem_19172 {p k : aux_sym_5046 D.n ℚ} (h : aux_sym_1158 U p k) :
    aux_sym_2950 U (fun j => aux_sym_135 (aux_sym_8218 (p *ᵥ Pi.single j 1))) fun j => aux_sym_135 (aux_sym_8218 (p *ᵥ k *ᵥ Pi.single j 1)) := by
  have c : ∀ {x x' : Fin D.n → aux_sym_3583 D.n ℚ} {a}, ∑ j, (a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x' j) • x j = a →
      ∑ j, (aux_sym_8218 a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 (x' j)) • aux_sym_8218 (x j) = aux_sym_8218 a := fun e => by
    conv_rhs => rw [← e]
    ext i; simp [aux_eq_lem_13213 ℝ, aux_sym_8218, dotProduct, mulVec]
  refine of_sum_lem_5 (fun j => ⟨aux_sym_7515 (h.m _), aux_sym_7515 (h.m _)⟩) fun a m => ⟨c ?_, c ?_⟩ <;>
    simp only [h.ad a m, ← mulVec_smul, ← mulVec_sum]
  · simp only [mulVec_mulVec, h.inv, one_mulVec, dotProduct_single_one, ← pi_eq_sum_univ', h.fix a m]
  · simp only [aux_eq_lem_3627 a, single_one_dotProduct, ← pi_eq_sum_univ']
    rw [mulVec_mulVec a, mul_eq_one_comm.1 h.inv, one_mulVec, h.fix a m]
theorem submodule_complex_eq_of_matrix_lem {ι : Type} [Fintype ι] {R : aux_sym_3583 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ} {s : Set (aux_sym_3583 D.n ℂ)}
    (h : ∀ x ∈ s, ∀ z ∈ s, R (aux_sym_1028 D.L ℂ x z) = R x * R z - R z * R x) :
    ∀ x ∈ Submodule.span ℂ s, ∀ z ∈ Submodule.span ℂ s, R (aux_sym_1028 D.L ℂ x z) = R x * R z - R z * R x := fun x a z b => by
  induction a using Submodule.span_induction with
  | mem x a =>
    exact LinearMap.eqOn_span' (f := R ∘ₗ (ad D.L ℂ x).mulVecLin)
      (g := (LinearMap.mulLeft ℂ (R x) - LinearMap.mulRight ℂ (R x)) ∘ₗ R) (fun z c => h x a z c) b
  | zero => simp [aux_sym_1028, aux_eq_zero_lem_1359]
  | add _ _ _ _ p q =>
    rw [aux_sym_1028] at p q ⊢; rw [aux_sym_5935, add_mulVec, map_add, map_add, p, q, add_mul, mul_add]; abel
  | smul c _ _ p =>
    rw [aux_sym_1028] at p ⊢; rw [aux_sym_8511, smul_mulVec, map_smul, map_smul, p, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : aux_sym_3583 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ}
theorem aux_lem_8156 (K : Type) [Field K] [CharZero K] {a b : Type} : Function.Injective (aux_sym_7848 (a := a) (b := b) K) :=
  Matrix.map_injective Rat.cast_injective
theorem complex_eq_lem_97 (x : aux_sym_3583 D.n ℚ) : aux_sym_6249 X ℂ (aux_sym_135 (aux_sym_8218 x)) = aux_sym_7848 ℂ (X x) := by rw [complex_eq_lem_441, aux_eq_lem_6151]
theorem complex_eq_lem_52 (r : ∀ x ∈ U, ∀ z ∈ U, X (ad D.L ℚ x *ᵥ z) = X x * X z - X z * X x) :
    ∀ x ∈ aux_sym_13 U, ∀ z ∈ aux_sym_13 U, aux_sym_6249 X ℂ (aux_sym_1028 D.L ℂ x z) = aux_sym_6249 X ℂ x * aux_sym_6249 X ℂ z - aux_sym_6249 X ℂ z * aux_sym_6249 X ℂ x := submodule_complex_eq_of_matrix_lem (by
  rintro _ ⟨x, a, rfl⟩ _ ⟨z, b, rfl⟩
  rw [← complex_eq_lem_619, aux_eq_lem_7051, complex_eq_lem_97, complex_eq_lem_97, complex_eq_lem_97, r x a z b, ← aux_eq_lem_11842, ← aux_eq_lem_11842]; exact Matrix.map_sub _ Rat.cast_sub _ _)
def aux_sym_6769 (n m : ℕ) := n * (aux_decl_57 m * n.factorial ^ 2 * (aux_decl_57 n).factorial) * m.factorial
theorem aux_sym_8755 (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.AuxNs458 U y) (d : D.aux_sym_1508 U = U) {a : aux_sym_3583 D.n ℝ}
    (a1 : a ∈ aux_sym_4713 U) (a2 : ∀ x ∈ aux_sym_4713 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) {p k : aux_sym_5046 D.n ℚ} (h : aux_sym_1158 U p k)
    (r : ∀ x ∈ U, ∀ z ∈ U, X (ad D.L ℚ x *ᵥ z) = X x * X z - X z * X x) {H : Matrix ι ι ℝ} (hp : H.PosDef)
    (hH : ∀ x ∈ aux_sym_4713 U, (aux_sym_6249 X ℝ x)ᵀ * H = -(H * aux_sym_6249 X ℝ (aux_sym_2332 D.L y *ᵥ x))) (Γ : Subring ℚ)
    (u : ∀ a : ℕ, a ≤ aux_sym_6769 D.n (Fintype.card ι) → (a : ℚ)⁻¹ ∈ Γ)
    (m : ∀ j, X (p *ᵥ Pi.single j 1) ∈ Γ.matrix ∧ X (p *ᵥ k *ᵥ Pi.single j 1) ∈ Γ.matrix) :
    ∃ π ∈ Γ.matrix, (∀ x ∈ U, X x * π = 0) ∧ ∀ ψ, (∀ x ∈ U, ψ ᵥ* X x = 0) → ψ ᵥ* π = ψ := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ j, X (p *ᵥ Pi.single j 1) * X (p *ᵥ k *ᵥ Pi.single j 1) := ⟨_, rfl⟩
  have f := aux_lem_19172 h
  have rc := complex_eq_lem_52 r
  have aux_sym_6682 := aux_sym_2353 t.1.2.1
  have c1 : aux_sym_7848 ℂ C = ∑ j, aux_sym_6249 X ℂ (aux_sym_135 (aux_sym_8218 (p *ᵥ Pi.single j 1))) * aux_sym_6249 X ℂ (aux_sym_135 (aux_sym_8218 (p *ᵥ k *ᵥ Pi.single j 1))) := by
    simp only [hC, complex_eq_lem_97, ← aux_eq_lem_11842]; exact map_sum (Rat.castHom ℂ).mapMatrix _ _
  have aux_sym_10624 := complex_eq_lem_97 (X := X)
  replace hH : ∀ x ∈ aux_sym_4713 U, (aux_sym_6249 X ℂ (aux_sym_135 x))ᴴ * aux_sym_5816 H = aux_sym_5816 H * aux_sym_6249 X ℂ (aux_sym_135 (-(aux_sym_2332 D.L y *ᵥ x))) := fun x b => by
    rw [complex_eq_lem_393, complex_eq_lem_393, map_neg]
    exact (congrArg (· * _) (eq_of_matrix_lem_864 (aux_sym_6249 X ℝ x))).trans (by rw [← map_mul, hH x b, ← mul_neg, map_mul]; rfl)
  replace hp := of_matrix_lem_20 hp
  generalize aux_sym_6249 X ℂ = R, aux_sym_5816 H = G at rc c1 aux_sym_10624 hH hp
  obtain ⟨l, b, aux_sym_8407, g⟩ := aux_mem_lem_1435 t.1
  have c2 : G * aux_sym_7848 ℂ C = ∑ j, (R (aux_sym_135 (b j)))ᴴ * G * R (aux_sym_135 (b j)) := by
    rw [c1.trans (f.aux_sym_2220 g ((LinearMap.mul ℂ _).compl₁₂ R R) (A := id) (B := id) (fun _ a => ⟨a, a⟩) aux_eq_lem_3627),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hH _ (aux_sym_8407 j), mul_assoc]; rfl
  have aux_sym_10146 : ∀ v, aux_sym_7848 ℂ C *ᵥ v = 0 → ∀ x ∈ aux_sym_13 U, R x *ᵥ v = 0 := fun v z x e => by
    have : ∑ j, star (R (aux_sym_135 (b j)) *ᵥ v) ⬝ᵥ G *ᵥ R (aux_sym_135 (b j)) *ᵥ v = 0 := by
      simp only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, ← dotProduct_sum, ← sum_mulVec, ← c2]
      rw [← mulVec_mulVec, z, mulVec_zero, dotProduct_zero]
    have o : ∀ j, R (aux_sym_135 (b j)) *ᵥ v = 0 := fun j => by_contra fun n => (hp.dotProduct_mulVec_pos n).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp.posSemidef.dotProduct_mulVec_nonneg _).1 this j (Finset.mem_univ _))
    rw [← (g.e x e).2]
    simp only [map_sum, map_smul, sum_mulVec, smul_mulVec, o, smul_zero, Finset.sum_const_zero]
  have aux_sym_10046 : (aux_sym_7848 ℂ C)ᴴ * G = G * aux_sym_7848 ℂ C := by
    rw [← hp.1.eq, ← conjTranspose_mul, hp.1.eq, c2]
    simp only [conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, hp.1.eq, mul_assoc]
  have aux_sym_4544 : ∀ z ∈ aux_sym_13 U, R z * aux_sym_7848 ℂ C = aux_sym_7848 ℂ C * R z := fun z e => by
    have := f.aux_sym_2220 f ((LinearMap.mul ℂ _).compl₁₂ R R) (A := aux_sym_1028 D.L ℂ z) (B := fun x => -aux_sym_1028 D.L ℂ z x)
      (fun x a => ⟨aux_sym_6682 z e x a, neg_mem (aux_sym_6682 z e x a)⟩) fun a b => by rw [aux_sym_1028, aux_sym_1028, aux_eq_lem_8861, neg_dotProduct, aux_eq_lem_3627]
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', map_neg, rc z e _ (f.m _).1, rc z e _ (f.m _).2, neg_sub, sub_mul,
      mul_sub, mul_assoc, Finset.sum_sub_distrib, sub_left_inj] at this
    simpa only [c1, Finset.mul_sum, Finset.sum_mul, mul_assoc] using this
  have q0 : aux_sym_7848 ℂ (0 : Matrix ι ι ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have col : ∀ {A B w : Matrix ι ι ℚ}, (∀ v, aux_sym_7848 ℂ A *ᵥ v = 0 → aux_sym_7848 ℂ B *ᵥ v = 0) → A * w = 0 → B * w = 0 := fun {A B w} s z =>
    aux_lem_8156 ℂ (ext_of_mulVec_single fun i => by
      rw [aux_eq_lem_11842, ← mulVec_mulVec, s _ (by rw [mulVec_mulVec, ← aux_eq_lem_11842, z, q0, zero_mulVec]), q0, zero_mulVec])
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_9911 (x := C) (fun l v v0 e => by
      obtain ⟨P, p1, p2⟩ := aux_sym_3763 (Module.End.eigenspace (aux_sym_7848 ℂ C).toLin' l)
      have q := aux_sym_8424 p1 p2
      simp only [Module.End.mem_eigenspace_iff, toLin'_apply] at p1 p2
      have st : ∀ x, ∀ z ∈ aux_sym_13 U, R x * P * (R z * P) = R x * R z * P := fun x z e => ext_of_mulVec_single fun i => by
        simp only [← mulVec_mulVec]
        rw [p2 _ (by rw [mulVec_mulVec, ← aux_sym_4544 z e, ← mulVec_mulVec, p1, mulVec_smul])]
      have := aux_sym_1110 fx t d a1 a2 f (R := LinearMap.mulRight ℂ P ∘ₗ R) fun x a z b => by
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, st _ _ a, st _ _ b, rc x a z b, sub_mul]
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, st _ _ (f.m _).2, ← Finset.sum_mul, ← c1] at this
      rw [show aux_sym_7848 ℂ C * P = l • P from ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, p1, smul_mulVec], trace_smul, q] at this
      exact of_complex_lem_401 this (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 ((Submodule.ne_bot_iff _).2
        ⟨v, Module.End.mem_eigenspace_iff.2 e, v0⟩))) (by simpa using Submodule.finrank_le (Module.End.eigenspace (aux_sym_7848 ℂ C).toLin' l)))
    (by positivity) (fun w z => col (A := C * C) (fun v e => by_contra fun n => (hp.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, aux_sym_10046, ← mulVec_mulVec, mulVec_mulVec v, ← aux_eq_lem_11842, e]; simp))
      (by rw [mul_assoc, z])) Γ (hC ▸ sum_mem fun j _ => mul_mem (m j).1 (m j).2) u
  refine ⟨1 - w * C, sub_mem (one_mem _) (mul_mem aux_sym_3055 (hC ▸ sum_mem fun j _ => mul_mem (m j).1 (m j).2)),
    fun x e => col (fun v z => aux_sym_10624 x ▸ aux_sym_10146 v z _ (aux_sym_3800.2 (aux_sym_7515 e))) aux_sym_9490, fun ψ z => ?_⟩
  rw [aux_sym_6257 aux_sym_2416 (by rintro _ rfl; rfl), vecMul_sub, vecMul_one, ← vecMul_vecMul, hC]
  simp only [vecMul_sum, ← vecMul_vecMul, z _ (h.m _), zero_vecMul, Finset.sum_const_zero, sub_zero]

end aux_sym_6671.aux_sym_4958
