import Proofs.IntermediateField.IntermediateFieldDerivationMatrix18
import Proofs.Matrix.MatrixDetTraceEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
variable {n l p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : aux_sym_5046 n A} {x y Z Z' : aux_sym_3583 n A} {S T U : Set (Fin l → ℤ)}

variable (H) in
def aux_sym_5458 (S : Set (Fin l → ℤ)) (g : aux_sym_5046 n A) : Prop := ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ S
variable (H) in
def aux_sym_8288 (S : Set (Fin l → ℤ)) (x : aux_sym_3583 n A) : Prop := ∀ i, x i ≠ 0 → H.wt i ∈ S
theorem aux_sym_5458.mul (a : aux_sym_5458 H S g) (b : aux_sym_5458 H T g') (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) : aux_sym_5458 H U (g * g') := fun i j e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c, g i c * g' c j ≠ 0 from e)
  exact sub_add_sub_cancel (H.wt i) (H.wt c) (H.wt j) ▸ h _ (a _ _ (left_ne_zero_of_mul e)) _ (b _ _ (right_ne_zero_of_mul e))
theorem aux_sym_5458.aux_sym_192 (a : aux_sym_5458 H S g) (b : aux_sym_8288 H T x) (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) : aux_sym_8288 H U (g *ᵥ x) := fun i e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c, g i c * x c ≠ 0 from e)
  exact sub_add_cancel (H.wt i) (H.wt c) ▸ h _ (a _ _ (left_ne_zero_of_mul e)) _ (b _ (right_ne_zero_of_mul e))
theorem aux_sym_5458.add (a : aux_sym_5458 H S g) (b : aux_sym_5458 H S g') : aux_sym_5458 H S (g + g') := fun i j e => by
  by_contra c
  exact e ((congrArg₂ (· + ·) (by_contra fun z => c (a i j z)) (by_contra fun z => c (b i j z))).trans (add_zero 0))
theorem aux_sym_5458.smul (a : aux_sym_5458 H S g) (c : A) : aux_sym_5458 H S (c • g) := fun i j e => a i j (right_ne_zero_of_mul e)
theorem aux_sym_5458.map (a : aux_sym_5458 H S g) (τ : A →+* B) : aux_sym_5458 H S (g.map τ) := fun i j e => a i j fun z => e ((congrArg τ z).trans (map_zero τ))
theorem aux_sym_8288.add (a : aux_sym_8288 H S x) (b : aux_sym_8288 H S y) : aux_sym_8288 H S (x + y) := fun i e => by
  by_contra c
  exact e ((congrArg₂ (· + ·) (by_contra fun z => c (a i z)) (by_contra fun z => c (b i z))).trans (add_zero 0))
theorem aux_sym_8288.smul (a : aux_sym_8288 H S x) (c : A) : aux_sym_8288 H S (c • x) := fun i e => a i (right_ne_zero_of_mul e)
theorem aux_sym_8288.aux_sym_191 (a : aux_sym_8288 H S x) : aux_sym_8288 H S (-x) := fun i e => a i (neg_ne_zero.1 e)
theorem aux_sym_8288.map (a : aux_sym_8288 H S x) (τ : A →+* B) : aux_sym_8288 H S (τ ∘ x) := fun i e => a i fun z => e ((congrArg τ z).trans (map_zero τ))
theorem aux_lem_25459 (h : 0 ∈ S) (d : Fin n → A) : aux_sym_5458 H S (diagonal d) := fun i j e => by
  obtain rfl : i = j := by_contra fun c => e (diagonal_apply_ne d c)
  rwa [sub_self]
theorem sum_eq_lem_148 (x : aux_sym_3583 n A) (i j : Fin n) : ad H.L A x i j = ∑ c, x c * H.L.c c i j := by simp [ad, Matrix.sum_apply]
theorem aux_sym_8288.ad (a : aux_sym_8288 H S x) : aux_sym_5458 H S (ad H.L A x) := fun i j e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum_eq_lem_148 x i j ▸ e)
  rw [H.aux_sym_8744 c j i fun z => e (by rw [z, Int.cast_zero, mul_zero]), add_sub_cancel_right]
  exact a c (left_ne_zero_of_mul e)
theorem aux_sym_5458.aux_lem_114 (M : AddSubmonoid (Fin l → ℤ)) (a : aux_sym_5458 H M g) (r : IsRegular g.det) (b : aux_sym_5458 H S (k * g))
    (h : ∀ s ∈ S, ∀ t ∈ M, s + t ∈ S) : aux_sym_5458 H S k := by
  have m : ∀ q : Polynomial A, aux_sym_5458 H M (Polynomial.aeval g q) := fun q => by
    induction q using Polynomial.induction_on with
    | C c => rw [Polynomial.aeval_C]; exact aux_lem_25459 M.zero_mem _
    | add _ _ u v => rw [map_add]; exact u.add v
    | monomial j c u => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]; exact u.mul a fun _ s _ t => M.add_mem s t
  have e := congrArg (Polynomial.aeval g) (Polynomial.X_mul_divX_add g.charpoly)
  rw [aeval_self_charpoly, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have s := b.mul (m g.charpoly.divX) h
  rw [mul_assoc, eq_neg_of_add_eq_zero_left e, Algebra.algebraMap_eq_smul_one, mul_neg, mul_smul_comm, mul_one] at s
  refine fun i j z => s i j (neg_ne_zero.2 fun c => z (r.left.mul_left_eq_zero_iff.1 ?_))
  rw [det_eq_sign_charpoly_coeff, mul_assoc]
  exact (congrArg _ c).trans (mul_zero _)
theorem aux_sym_5458.aux_decl_130 (M : AddSubmonoid (Fin l → ℤ)) (a : aux_sym_5458 H M g) (u : IsUnit g.det) : aux_sym_5458 H M g⁻¹ :=
  a.aux_lem_114 M u.isRegular (by rw [nonsing_inv_mul _ u]; exact aux_lem_25459 M.zero_mem _) fun _ s _ t => M.add_mem s t
variable (μ) in
def aux_sym_233 : AddSubmonoid (Fin l → ℤ) where
  carrier := {s | 0 ≤ s ⬝ᵥ μ}
  zero_mem' := (zero_dotProduct μ).ge
  add_mem' {a b} s t := (add_nonneg (show 0 ≤ a ⬝ᵥ μ from s) (show 0 ≤ b ⬝ᵥ μ from t)).trans_eq (add_dotProduct _ _ _).symm
theorem aux_iff_lem_1697 : AuxNs6441 H μ g ↔ aux_sym_5458 H (aux_sym_233 μ) g := forall₂_congr fun i j => by
  show _ ↔ (_ → 0 ≤ _ ⬝ᵥ μ)
  rw [sub_dotProduct, sub_nonneg, ← not_lt, not_imp_not]
theorem aux_sym_3805 (a : AuxNs6441 H μ g) (b : AuxNs6441 H μ g') : AuxNs6441 H μ (g * g') :=
  aux_iff_lem_1697.2 ((aux_iff_lem_1697.1 a).mul (aux_iff_lem_1697.1 b) fun _ s _ t => (aux_sym_233 μ).add_mem s t)
theorem aux_lem_100 (a : AuxNs6441 H μ g) (u : IsUnit g.det) : AuxNs6441 H μ g⁻¹ := aux_iff_lem_1697.2 ((aux_iff_lem_1697.1 a).aux_decl_130 _ u)
theorem of_det_lem_7 (a : AuxNs6441 H μ g) (r : IsRegular g.det) (b : AuxNs6441 H μ (k * g)) : AuxNs6441 H μ k :=
  aux_iff_lem_1697.2 ((aux_iff_lem_1697.1 a).aux_lem_114 _ r (aux_iff_lem_1697.1 b) fun _ s _ t => (aux_sym_233 μ).add_mem s t)
theorem aux_decl_667 (a : AuxNs6441 H μ g) (τ : A →+* B) : AuxNs6441 H μ (g.map τ) := fun i j h => (congrArg τ (a i j h)).trans (map_zero τ)
theorem aux_eq_lem_10227 (τ : A →+* B) (v : aux_sym_3583 n A) : ad H.L B (τ ∘ v) = (ad H.L A v).map τ := by
  ext i j; simp [sum_eq_lem_148]
theorem aux_eq_lem_1058 (τ : A →+* B) (G : aux_sym_5046 n A) (v : aux_sym_3583 n A) : G.map τ *ᵥ (τ ∘ v) = τ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec τ G v j).symm
theorem aux_eq_lem_801 (τ : A →+* B) {c : A} (h : ∀ x, c • (g * ad H.L A x) = ad H.L A (g *ᵥ x) * g) (v : aux_sym_3583 n B) :
    τ c • (g.map τ * ad H.L B v) = ad H.L B (g.map τ *ᵥ v) * g.map τ := by
  have q : ∀ i, τ c • (g.map τ * ad H.L B (Pi.single i 1)) = ad H.L B (g.map τ *ᵥ Pi.single i 1) * g.map τ := fun i => by
    rw [show (Pi.single i 1 : aux_sym_3583 n B) = τ ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply, apply_ite τ],
      aux_eq_lem_1058, aux_eq_lem_10227, aux_eq_lem_10227, ← Matrix.map_mul, ← Matrix.map_mul, ← h]
    exact Matrix.ext fun _ _ => (map_mul τ _ _).symm
  rw [pi_eq_sum_univ' v]
  simp only [mulVec_sum, mulVec_smul, L.sum_eq_of_finset_lem_161, L.aux_sym_8511, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Finset.smul_sum, smul_comm (τ c), q]
theorem det_lem_27 (a : auxDef_3608 H Λ g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 a.1.1
theorem aux_lem_28096 : auxDef_3608 H Λ (1 : aux_sym_5046 n A) := ⟨⟨isUnit_one, fun x => by simp⟩, aux_lem_25459 (H := H) (S := Λ) Λ.zero_mem _⟩
theorem aux_lem_31527 (a : auxDef_3608 H Λ g) (b : auxDef_3608 H Λ g') : auxDef_3608 H Λ (g * g') :=
  ⟨⟨a.1.1.mul b.1.1, L.aux_sym_10576.mul a.1.2 b.1.2⟩, aux_sym_5458.mul (H := H) (S := Λ) (T := Λ) (U := Λ) a.2 b.2 fun _ s _ t => Λ.add_mem s t⟩
theorem aux_lem_28887 (a : auxDef_3608 H Λ g) : auxDef_3608 H Λ g⁻¹ := ⟨⟨isUnit_nonsing_inv_iff.2 a.1.1, L.aux_sym_10576.aux_decl_130 a.1.2 (mul_nonsing_inv _ (det_lem_27 a))⟩,
  aux_sym_5458.aux_decl_130 Λ.toAddSubmonoid a.2 (det_lem_27 a)⟩
theorem of_ring_hom_lem_48 (a : auxDef_3608 H Λ g) (τ : A →+* B) : auxDef_3608 H Λ (g.map τ) := ⟨⟨a.1.1.map τ.mapMatrix, fun v => by
  simpa using aux_eq_lem_801 τ (c := 1) (fun x => (one_smul _ _).trans (a.1.2 x)) v⟩, aux_sym_5458.map (H := H) (S := Λ) a.2 τ⟩
theorem aux_lem_25977 (u : IsUnit g.det) (τ : A →+* B) : g⁻¹.map τ = (g.map τ)⁻¹ :=
  (inv_eq_left_inv (by rw [← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ (map_zero τ) (map_one τ)])).symm
theorem eq_of_ring_hom_lem_222 (τ : A →+* B) : (aux_sym_2935 p H μ A).map τ = aux_sym_2935 p H μ B := by
  rw [aux_sym_2935, diagonal_map (map_zero τ)]; simp only [map_pow, map_natCast]; rfl
theorem aux_eq_lem_12943 (r : IsRegular (p : A)) (e : aux_sym_2935 p H μ A * g = aux_sym_2935 p H μ A * g') : g = g' := Matrix.ext fun i j =>
  (r.pow _).left ((diagonal_mul _ g i j).symm.trans ((congrFun₂ e i j).trans (diagonal_mul _ g' i j)))
theorem aux_eq_lem_12856 {c : A} (r : IsRegular c) (e : c • g = c • g') : g = g' := Matrix.ext fun i j => r.left (congrFun₂ e i j)

variable (H μ A) in
structure AuxStruct77 : Prop where
  k : IsUnit (aux_sym_9261 H.L A).det
  aux_sym_843 : IsUnit (6 : A)
  w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1
theorem aux_eq_lem_6327 (τ : A →+* B) : (aux_sym_9261 H.L A).map τ = aux_sym_9261 H.L B := Matrix.ext fun _ _ => map_intCast τ _
theorem aux_decl_173 (s : aux_sym_5566.Std H) : ∃ c, 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧
    ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → AuxStruct77 H μ A := by
  refine ⟨(aux_sym_9261 H.L ℤ).det.natAbs + 6, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (aux_sym_9261 H.L A).det = (aux_sym_9261 H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (aux_eq_lem_6327 _))).symm
  exact ⟨d A ▸ u _ (fun z => s.aux_sym_9261 (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
variable (H μ) in
def aux_sym_6867 (A : Type) [CommRing A] : aux_sym_5046 n A := diagonal fun i => ((H.wt i ⬝ᵥ μ : ℤ) : A)
variable (H μ) in
def AuxNs51 (A : Type) [CommRing A] : aux_sym_5046 n A := diagonal fun i => if H.wt i ⬝ᵥ μ = -1 then 1 else 0
variable (H μ) in
def aux_decl_406 (g : aux_sym_5046 n A) : aux_sym_5046 n A := AuxNs51 H μ A * g * AuxNs51 H μ A + (1 - AuxNs51 H μ A)
theorem AuxStruct26 : AuxNs51 H μ A * AuxNs51 H μ A = AuxNs51 H μ A := by
  rw [AuxNs51, diagonal_mul_diagonal]; congr; ext i; split_ifs <;> simp
theorem aux_sym_5325 (a b c : Fin n → A) (h : ∀ q i j, H.wt i ⬝ᵥ μ = H.wt q ⬝ᵥ μ + H.wt j ⬝ᵥ μ → a i = b q * c j) (x : aux_sym_3583 n A) :
    diagonal a * ad H.L A x = ad H.L A (diagonal b *ᵥ x) * diagonal c := Matrix.ext fun i j => by
  rw [diagonal_mul, mul_diagonal, sum_eq_lem_148, sum_eq_lem_148, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases z : H.L.c q i j = 0
  · simp [z]
  · rw [mulVec_diagonal, h q i j (by rw [H.aux_sym_8744 q j i z, add_dotProduct])]; ring
theorem aux_eq_lem_1297 : (AuxNs51 H (-μ) A)ᵀ * aux_sym_9261 H.L A = aux_sym_9261 H.L A * AuxNs51 H μ A := Matrix.ext fun i j => by
  rw [AuxNs51, AuxNs51, diagonal_transpose, diagonal_mul, mul_diagonal, mul_comm]
  by_cases z : (H.L.c i * H.L.c j).trace = 0
  · simp [aux_sym_9261, z]
  obtain ⟨a, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ a, ∑ b, H.L.c i a b * H.L.c j b a ≠ 0 from z)
  obtain ⟨b, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have e := congrArg (· ⬝ᵥ μ) ((H.aux_sym_8744 i b a (left_ne_zero_of_mul z)).trans (congrArg _ (H.aux_sym_8744 j a b (right_ne_zero_of_mul z))))
  simp only [add_dotProduct] at e
  rw [dotProduct_neg, show -(H.wt i ⬝ᵥ μ) = H.wt j ⬝ᵥ μ by omega]

namespace AuxStruct77
variable (G : AuxStruct77 H μ A)
include G
theorem map (τ : A →+* B) : AuxStruct77 H μ B := ⟨(τ.map_det (aux_sym_9261 H.L A)).trans (congrArg det (aux_eq_lem_6327 τ)) ▸ G.k.map τ, map_ofNat τ 6 ▸ G.aux_sym_843.map τ, G.w⟩
theorem aux_sym_191 : AuxStruct77 H (-μ) A := ⟨G.k, G.aux_sym_843, fun i => by rw [dotProduct_neg, abs_neg]; exact G.w i⟩
theorem aux_sym_105 : Ring.inverse (2 : A) * 2 = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.aux_sym_843))
theorem aux_sym_1099 (h : ∀ y, y ⬝ᵥ aux_sym_9261 H.L A *ᵥ x = 0) : x = 0 := by
  rw [← one_mulVec x, ← nonsing_inv_mul _ G.k, ← mulVec_mulVec, show aux_sym_9261 H.L A *ᵥ x = 0 from
    funext fun i => (single_one_dotProduct i _).symm.trans (h _), mulVec_zero]
theorem inj (e : ad H.L A x = ad H.L A y) : x = y := sub_eq_zero.1 (G.aux_sym_1099 fun z => by
  rw [L.trace_eq_lem_82, L.aux_sym_6328, e, sub_self, mul_zero, trace_zero])
theorem aux_sym_8367 (a : aux_sym_5458 H S (ad H.L A x)) : aux_sym_8288 H S x := by
  classical
  have : (fun c => if H.wt c ∈ S then x c else 0) = x := G.inj (Matrix.ext fun i j => by
    by_cases m : H.wt i - H.wt j ∈ S
    · rw [sum_eq_lem_148, sum_eq_lem_148]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases z : H.L.c c i j = 0
      · simp [z]
      · rw [H.aux_sym_8744 c j i z, add_sub_cancel_right] at m
        simp [m]
    · exact (by_contra fun z => m (aux_sym_8288.ad (fun c e => by_contra fun q => e (by simp [q])) i j z)).trans
        (by_contra fun z => m (a i j (Ne.symm z))))
  exact fun i e => by_contra fun q => e (by rw [← this]; simp [q])
theorem aux_sym_8114 : ∃ h, ad H.L A h = aux_sym_6867 H μ A := by
  obtain ⟨h, e⟩ : ∃ h, aux_sym_9261 H.L A *ᵥ h = fun i => (ad H.L A (Pi.single i 1) * aux_sym_6867 H μ A).trace :=
    ⟨(aux_sym_9261 H.L A)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ G.k, one_mulVec]⟩
  have t : ∀ x, (ad H.L A x * (ad H.L A h - aux_sym_6867 H μ A)).trace = 0 := fun x => by
    rw [mul_sub, trace_sub, ← L.trace_eq_lem_82, e, sub_eq_zero]
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp only [L.sum_eq_of_finset_lem_161, L.aux_sym_8511, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul, dotProduct]
  have d : ∀ x, ad H.L A (aux_sym_6867 H μ A *ᵥ x) = aux_sym_6867 H μ A * ad H.L A x - ad H.L A x * aux_sym_6867 H μ A := fun x => Matrix.ext fun i j => by
    rw [aux_sym_6867, Matrix.sub_apply, diagonal_mul, mul_diagonal, sum_eq_lem_148, sum_eq_lem_148, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases z : H.L.c q i j = 0
    · simp [z]
    · rw [mulVec_diagonal, H.aux_sym_8744 q j i z, add_dotProduct]; push_cast; ring
  refine ⟨h, sub_eq_zero.1 (Matrix.ext_of_mulVec_single fun j => (G.aux_sym_1099 fun y => ?_).trans (zero_mulVec _).symm)⟩
  rw [← t (ad H.L A (Pi.single j 1) *ᵥ y), L.trace_eq_lem_82, sub_mulVec, L.aux_sym_6328, d, L.aux_eq_lem_5927, L.aux_eq_lem_5927]
  simp only [mul_sub, sub_mul, trace_sub, mul_assoc, trace_mul_comm (ad H.L A (Pi.single j 1))]
def h : aux_sym_3583 n A := G.aux_sym_8114.choose
theorem aux_eq_lem_6403 : ad H.L A G.h = aux_sym_6867 H μ A := G.aux_sym_8114.choose_spec
theorem aux_lem_11758 : aux_sym_8288 H {0} G.h := G.aux_sym_8367 (G.aux_eq_lem_6403 ▸ aux_lem_25459 (Set.mem_singleton 0) _)
theorem aux_sym_5682 (τ : A →+* B) (G' : AuxStruct77 H μ B) : τ ∘ G.h = G'.h := G'.inj (by
  rw [aux_eq_lem_10227, aux_eq_lem_6403, aux_eq_lem_6403, aux_sym_6867, diagonal_map (map_zero τ)]; simp only [map_intCast]; rfl)
theorem aux_sym_8210 (a : aux_sym_5458 H {s | s ⬝ᵥ μ < -2} g) : g = 0 := Matrix.ext fun i j => by_contra fun z => by
  have := a i j z; have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  simp only [Set.mem_setOf, sub_dotProduct] at *; omega
omit G in
theorem lo (a : AuxNs1402 H μ Λ Z) : aux_sym_5458 H {s | s ⬝ᵥ μ = -1} (ad H.L A Z) := aux_sym_8288.ad fun i e => (a i e).1
theorem aux_sym_1303 (a : AuxNs1402 H μ Λ Z) (b : AuxNs1402 H μ Λ Z') : ad H.L A Z *ᵥ Z' = 0 := funext fun i => by_contra fun z => by
  have := (lo a).aux_sym_192 (T := {s | s ⬝ᵥ μ = -1}) (U := {s | s ⬝ᵥ μ = -2}) (fun i e => (b i e).1)
    (fun _ s _ t => (add_dotProduct _ _ _).trans (congrArg₂ _ s t)) i z
  have := abs_le.1 (G.w i)
  simp only [Set.mem_setOf] at *; omega
theorem aux_sym_9805 {Z'' : aux_sym_3583 n A} (a : AuxNs1402 H μ Λ Z) (b : AuxNs1402 H μ Λ Z') (c : AuxNs1402 H μ Λ Z'') :
    ad H.L A Z * (ad H.L A Z' * ad H.L A Z'') = 0 := G.aux_sym_8210 ((lo a).mul ((lo b).mul (U := {s | s ⬝ᵥ μ = -2}) (lo c)
  fun _ s _ t => (add_dotProduct _ _ _).trans (congrArg₂ _ s t)) fun _ s _ t =>
    ((add_dotProduct _ _ _).trans (congrArg₂ _ s t)).trans_lt (by norm_num))
theorem aux_lem_32162 (a : AuxNs1402 H μ Λ Z) (b : AuxNs1402 H μ Λ Z') : ex H (Z + Z') = ex H Z * ex H Z' := by
  have c : ad H.L A Z' * ad H.L A Z = ad H.L A Z * ad H.L A Z' := by rw [← sub_eq_zero, ← L.aux_eq_lem_5927, G.aux_sym_1303 b a, L.aux_eq_zero_lem_1359]
  simp only [ex, L.aux_sym_5935, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, c, G.aux_sym_9805 a a b,
    G.aux_sym_9805 a b b, mul_zero, smul_zero, add_zero]
  linear_combination (norm := module) G.aux_sym_105 • (ad H.L A Z * ad H.L A Z')
omit G in
theorem aux_eq_lem_5043 : ex H (0 : aux_sym_3583 n A) = 1 := by simp [ex, L.aux_eq_zero_lem_1359]
theorem aux_eq_lem_14751 (a : AuxNs1402 H μ Λ Z) : ex H (-Z) * ex H Z = 1 := by
  rw [← G.aux_lem_32162 (aux_sym_8288.aux_sym_191 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) a) a, neg_add_cancel, aux_eq_lem_5043]
theorem aux_eq_lem_8174 (τ : A →+* B) (Z : aux_sym_3583 n A) : (ex H Z).map τ = ex H (τ ∘ Z) := by
  have : τ (Ring.inverse 2) = Ring.inverse 2 := by
    linear_combination Ring.inverse 2 * ((congrArg (τ _ * ·) (map_ofNat τ 2)).symm.trans ((map_mul τ _ _).symm.trans
      ((congrArg τ G.aux_sym_105).trans (map_one τ)))) - τ (Ring.inverse 2) * (G.map τ).aux_sym_105
  rw [ex, ex, aux_eq_lem_10227, ← this, sq, sq, ← Matrix.map_mul]
  generalize ad H.L A Z * ad H.L A Z = M
  ext i j
  simp [one_apply, apply_ite τ]
theorem aux_lem_4144 (a : AuxNs1402 H μ Λ Z) : auxDef_3608 H Λ (ex H Z) := by
  have s : aux_sym_5458 H Λ (ad H.L A Z) := aux_sym_8288.ad fun i e => (a i e).2
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (G.aux_eq_lem_14751 a)), fun x => ?_⟩, ((aux_lem_25459 (H := H) (S := Λ) Λ.zero_mem _).add s).add
    (aux_sym_5458.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  have t := G.aux_sym_9805 a a a
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.aux_eq_lem_5927, zero_mulVec, L.aux_eq_zero_lem_1359] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.aux_sym_5935, L.aux_sym_8511, L.aux_eq_lem_5927]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := aux_eq_lem_12856 G.aux_sym_843.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.aux_sym_105 • (a * (b * a) - b * (a * a))
theorem aux_lem_1198 (a : AuxNs1402 H μ Λ Z) (b : AuxNs1402 H μ Λ Z') : ex H Z *ᵥ Z' = Z' := by
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, G.aux_sym_1303 a b, mulVec_zero, smul_zero, add_zero]
theorem aux_eq_lem_10024 (a : AuxNs1402 H μ Λ Z) : ex H Z *ᵥ G.h = G.h + Z := by
  have : ad H.L A Z *ᵥ G.h = Z := by
    rw [L.aux_eq_lem_10312, aux_eq_lem_6403]
    ext i
    by_cases z : Z i = 0
    · simp [aux_sym_6867, mulVec_diagonal, z]
    · simp [aux_sym_6867, mulVec_diagonal, (a i z).1]
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, this, G.aux_sym_1303 a a, smul_zero, add_zero]
end AuxStruct77

end aux_sym_6671.aux_sym_4504.aux_sym_6424
