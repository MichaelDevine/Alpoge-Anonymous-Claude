import Proofs.Matrix.MatrixDetRingHom32
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation3
import Proofs.MvPolynomial.MvpolyMatrixRingHom16
import Proofs.Matrix.MatrixSubmoduleLinearMapEq58
import Proofs.Matrix.MatrixTraceSubmoduleEq14
import Proofs.Matrix.MatrixTraceRingHom4
import Proofs.Matrix.MatrixMod41
import Proofs.Matrix.MatrixSubmoduleLinearMapMem3
import Proofs.Matrix.MatrixSubmoduleLinearMapEq52
import Proofs.Matrix.MatrixTraceSubmoduleEqZero4
import Proofs.MvPolynomial.MvpolyPolyRingHom84
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank9

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_2295
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157
open aux_sym_6671.LT.A (B complex_eq_lem_416 aux_sym_364 aux_sym_10798 aux_eq_lem_1060 aux_sym_1428 aux_eq_lem_14325 aux_eq_lem_12169 aux_lem_1289)
open aux_sym_6671.AuxNs6498.AuxNs6648 (aux_lem_4604 aux_sym_8779 aux_lem_9387 aux_sym_816)
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_sym_3395 aux_eq_lem_11509 aux_injective_lem_79 aux_lt_lem_566 aux_lt_lem_165 aux_sym_8701 AuxNs3698 Pair aux_sym_3505 aux_sym_3452 aux_sym_297 aux_sym_6933)
open aux_sym_6671.aux_sym_2902.AuxStruct26 (aux_eq_lem_7136 aux_eq_lem_12811)
open aux_sym_6671.AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 finrankDef_2 aux_sym_6058 aux_decl_38)
open aux_sym_6671.Top.U (aux_sym_2247)

variable {n m N p : ℕ} {L : MatrixSumStruct n}
section
variable {P : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, aux_sym_360 p → Prop}
theorem aux_lem_24926 (h : aux_sym_3372 P) : aux_sym_1633 fun p v => P p v.V := h.imp fun _ a => ⟨a.1, fun p b c V d _ => a.2 p b c V d⟩
theorem of_prime_lem_76 (h : aux_sym_1633 R) (k : ∀ p v, p.Prime → R p v → R' p v) : aux_sym_1633 R' :=
  h.imp fun _ a => ⟨a.1, fun p b c V d l => k p _ b (a.2 p b c V d l)⟩
theorem aux_lem_22987 (h : aux_sym_1633 R) (k : aux_sym_1633 R') : aux_sym_1633 fun p v => R p v ∧ R' p v := let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l t => ⟨b p i (mt (·.mul_right N) j) V l t, d p i (mt (·.mul_left M) j) V l t⟩⟩
theorem aux_lem_13018 {ι : Type} [Finite ι] {R : ι → ∀ p, aux_sym_360 p → Prop} (h : ∀ i, aux_sym_1633 (R i)) : aux_sym_1633 fun p v => ∀ i, R i p v := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l t i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l t⟩
theorem coprime_lem_3 (h : 0 < N) : aux_sym_1633 fun p _ => N.Coprime p := ⟨N, h, fun _ a b _ _ _ => ((Nat.Prime.coprime_iff_not_dvd a).2 b).symm⟩
theorem eq_of_prime_coprime_lem_2 {v : aux_sym_360 p} (hp : p.Prime) (h : N.Coprime p) : v.V.valuation N = 1 :=
  aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_eq_lem_14526 v.V v.lt hp ((Nat.Prime.coprime_iff_not_dvd hp).1 h.symm)
theorem aux_mem_lem_838 {c : ℂ} (h : IsAlgebraic ℚ c) : aux_sym_1633 fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine of_prime_lem_76 (coprime_lem_3 (Int.natAbs_pos.2 d0)) fun p v a b => ?_
  have := (v.V.valuation_le_one_iff _).2 (aux_sym_9078.aux_sym_6397.aux_lem_19358 v.V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, eq_of_prime_coprime_lem_2 a b, one_mul,
    v.V.valuation_le_one_iff] at this
theorem aux_lem_25320 {ι : Type} [Finite ι] {R : ι → ∀ p, aux_sym_360 p → Prop} (h : ∀ i, aux_sym_298 (R i)) (k : aux_sym_1633 R') {Q : ∀ p, aux_sym_360 p → Prop}
    (q : ∀ p v, p.Prime → (∀ i, R i p v) → R' p v → Q p v) : aux_sym_298 Q := by
  choose K f a using h
  exact ⟨⨆ i, K i, inferInstance, of_prime_lem_76 (aux_lem_22987 (aux_lem_13018 a) k) fun p v b c s =>
    q p v b (fun i => c.1 i fun x t => s x (le_iSup K i t)) c.2⟩
end
theorem aux_eq_lem_12289 (A B : aux_sym_5046 n ℚ) : aux_decl_38 (A * B) = aux_decl_38 A * aux_decl_38 B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem aux_eq_lem_10887 (A B : aux_sym_5046 n ℚ) : aux_decl_38 (A - B) = aux_decl_38 A - aux_decl_38 B := map_sub (Rat.castHom ℂ).mapMatrix A B
theorem aux_eq_lem_8533 : aux_decl_38 (1 : aux_sym_5046 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem complex_mem_of_subring_lem_3 (O : Subring ℂ) (i j : Fin n) : (1 : aux_sym_5046 n ℂ) i j ∈ O := by by_cases q : i = j <;> simp [one_apply, q]
def auxDef_8242 (D : AuxStruct54) (x : aux_sym_3583 D.n ℂ) : Prop := ∀ y ∈ D.X, D.aux_sym_905 y *ᵥ x = 0
theorem aux_sym_7321 {y : aux_sym_3583 n ℂ} (h : ad L ℂ y ^ 3 = -ad L ℂ y) {a b : ℂ} (e : a ^ 2 + b ^ 2 = 2 * b) :
    aux_sym_10576 L (1 + a • ad L ℂ y + b • ad L ℂ y ^ 2) := fun x => by
  have g1 := aux_lem_4387 h x
  have g2 := aux_sym_9415 h x
  simp only [add_mulVec, one_mulVec, smul_mulVec, pow_two, pow_three, ← mulVec_mulVec, aux_sym_5935, aux_sym_8511, aux_eq_lem_5927, mul_assoc] at h g1 g2 ⊢
  generalize ad L ℂ y = A at *
  generalize ad L ℂ x = X at *
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, h, g1, g2, mul_neg]
  match_scalars <;> first | ring1 | linear_combination e | linear_combination -e

theorem aux_sym_2932 (U : aux_sym_5898 n) : ∃ P : aux_sym_5046 n ℤ, ∀ x, aux_sym_3395 P *ᵥ x ∈ U ∧ (x ∈ U → aux_sym_3395 P *ᵥ x = x) := by
  let f : aux_sym_3583 n ℤ →ₗ[ℤ] aux_sym_3583 n ℚ ⧸ U := U.mkQ.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℚ).compLeft (Fin n)
  have k : ∀ a, f.rangeRestrict a = 0 ↔ aux_sym_7755 a ∈ U := fun a => Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero U)
  have : IsAddTorsionFree (aux_sym_3583 n ℚ ⧸ U) := .of_isTorsionFree ℚ _
  obtain ⟨s, e⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun x => ?_⟩
  obtain ⟨d, a, -, d0, q, -⟩ := aux_lt_lem_566 x x
  have d1 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  rw [← U.smul_mem_iff d1, ← U.smul_mem_iff (x := x) d1, ← aux_sym_2902.aux_decl_336 d0, ← mulVec_smul, ← q, ← aux_eq_lem_11509, ← k, ← k,
    LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  exact ⟨sub_eq_zero.2 (LinearMap.congr_fun e _).symm, fun z => by rw [z, map_zero, sub_zero]; rfl⟩

structure AuxNs6176 where
  O : Subring ℂ
  I : AddSubgroup ℂ
  mul : ∀ a ∈ O, ∀ b ∈ I, a * b ∈ I
  le : ∀ a ∈ I, a ∈ O
def aux_sym_9339 (O : Subring ℂ) (π : ℕ) : AuxNs6176 := ⟨O, O.toAddSubgroup.map (AddMonoidHom.mulLeft (π : ℂ)),
  by rintro a u _ ⟨w, v, rfl⟩; exact ⟨a * w, O.mul_mem u v, mul_left_comm _ _ _⟩, by rintro _ ⟨w, v, rfl⟩; exact mul_mem (natCast_mem O π) v⟩
def aux_sym_4537 (V : ValuationSubring ℂ) : AuxNs6176 := ⟨V.toSubring, ⟨⟨⟨{a | V.valuation a < 1}, fun u v => V.valuation.map_add_lt u v⟩, by simp⟩,
  fun u => by simpa using u⟩, fun a u b v => (map_mul V.valuation a b).trans_lt
    ((mul_le_of_le_one_left' ((V.valuation_le_one_iff a).2 u)).trans_lt v), fun a u => (V.valuation_le_one_iff a).1 (le_of_lt u)⟩
def aux_decl_54 (p : ℕ) : Subring ℂ where
  carrier := {a | ∃ (k : ℕ) (z : ℤ), (p : ℂ) ^ k * a = z}
  mul_mem' := fun ⟨k, z, e⟩ ⟨l, w, f⟩ => ⟨k + l, z * w, by rw [Int.cast_mul, ← e, ← f]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := fun ⟨k, z, e⟩ ⟨l, w, f⟩ => ⟨k + l, p ^ l * z + p ^ k * w, by push_cast; rw [← e, ← f]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨k, z, e⟩ => ⟨k, -z, by rw [Int.cast_neg, ← e, mul_neg]⟩
theorem aux_iff_lem_1045 (p0 : p ≠ 0) {α β : aux_sym_5046 n ℚ} : Eqv p N α β ↔ ∀ i j, (aux_decl_38 α - aux_decl_38 β) i j ∈ (aux_sym_9339 (aux_decl_54 p) N).I := by
  have p1 : ∀ k : ℕ, (p : ℂ) ^ k ≠ 0 := fun k => pow_ne_zero k (Nat.cast_ne_zero.2 p0)
  refine ⟨fun ⟨k, A, e⟩ i j => ⟨A i j / p ^ k, ⟨k, _, mul_div_cancel₀ _ (p1 k)⟩, ?_⟩, fun h => ?_⟩
  · show (N : ℂ) * _ = _
    rw [← mul_div_assoc, div_eq_iff (p1 k), mul_comm _ (_ ^ k)]
    simpa using (congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)).symm
  have : ∀ i j, ∃ (k : ℕ) (z : ℤ), (p : ℂ) ^ k * (aux_decl_38 α - aux_decl_38 β) i j = N * z := fun i j =>
    let ⟨w, ⟨k, z, e⟩, f⟩ := h i j; ⟨k, z, by rw [← f, ← e]; exact mul_left_comm _ _ _⟩
  choose k z e using this
  obtain ⟨K, b⟩ := (Set.finite_range fun x : Fin n × Fin n => k x.1 x.2).bddAbove
  refine ⟨K, of fun i j => p ^ (K - k i j) * z i j, Matrix.ext fun i j => Rat.cast_injective (α := ℂ) ?_⟩
  have := congrArg ((p : ℂ) ^ (K - k i j) * ·) (e i j)
  simp only [← mul_assoc, ← pow_add, Nat.sub_add_cancel (b ⟨(i, j), rfl⟩)] at this
  simpa [mul_assoc, mul_left_comm] using this
theorem aux_eq_lem_13895 {k : ℕ} (A : aux_sym_9930 m n ℤ) (A' : aux_sym_9930 n k ℤ) : aux_sym_10798 (A * A') = aux_sym_10798 A * aux_sym_10798 A' := Matrix.map_mul (f := Int.castRingHom ℂ)
theorem aux_eq_lem_10765 (A : aux_sym_5046 n ℤ) : aux_decl_38 (aux_sym_3395 A) = aux_sym_10798 A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_lem_28156 (A : aux_sym_9930 m n ℤ) {x : aux_sym_3583 n ℤ} {z : ℤ} (h : ∀ i, z ∣ x i) (i) : z ∣ (A *ᵥ x) i :=
  show z ∣ ∑ j, A i j * x j from Finset.dvd_sum fun j _ => (h j).mul_left _
theorem aux_sym_4538 {φ : aux_sym_9930 n m ℤ} {δ : aux_sym_5046 n ℚ} {δ₁ : aux_sym_5046 m ℚ} (e : δ * aux_sym_3395 φ = aux_sym_3395 φ * δ₁) : aux_decl_38 δ * aux_sym_10798 φ = aux_sym_10798 φ * aux_decl_38 δ₁ := by
  rw [← show Top.U.aux_sym_3042 ℂ (aux_sym_3395 φ) = aux_sym_10798 φ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact (Top.U.eq_of_matrix_lem_643 δ _).symm.trans ((congrArg (Top.U.aux_sym_3042 ℂ) e).trans (Top.U.eq_of_matrix_lem_643 _ δ₁))
theorem aux_eq_lem_14988 (k : ℤ) (a : aux_sym_3583 n ℤ) : aux_sym_7755 (k • a) = (k : ℚ) • aux_sym_7755 a := funext fun _ => Int.cast_mul _ _
def aux_decl_279 (W : Submodule ℤ (aux_sym_3583 n ℤ)) : aux_sym_5898 n where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∃ a ∈ W, aux_sym_7755 a = (d : ℚ) • x}
  add_mem' := by
    rintro x y ⟨d, d0, a, u, e⟩ ⟨d', d1, a', u', e'⟩
    refine ⟨d * d', mul_pos d0 d1, (d' : ℤ) • a + (d : ℤ) • a', add_mem (W.smul_mem _ u) (W.smul_mem _ u'), ?_⟩
    rw [show aux_sym_7755 ((d' : ℤ) • a + (d : ℤ) • a') = aux_sym_7755 _ + aux_sym_7755 _ from funext fun _ => Int.cast_add _ _, aux_eq_lem_14988, aux_eq_lem_14988, e, e']
    push_cast; module
  zero_mem' := ⟨1, one_pos, 0, zero_mem _, by rw [aux_sym_2902.aux_lem_11929, smul_zero]⟩
  smul_mem' := by
    rintro q x ⟨d, d0, a, u, e⟩
    exact ⟨d * q.den, mul_pos d0 q.den_pos, q.num • a, W.smul_mem _ u, by
      rw [aux_eq_lem_14988, e, smul_smul, smul_smul, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, mul_comm]⟩
theorem complex_eq_lem_183 (a : aux_sym_3583 n ℤ) : aux_sym_10798 (ad L ℤ a) = ad L ℂ (aux_sym_364 a) := aux_sym_2902.eq_of_ring_hom_lem_405 L (Int.castRingHom ℂ) a
theorem aux_eq_lem_2136 (a : aux_sym_3583 n ℤ) : LT.A.aux_decl_38 (aux_sym_7755 a) = aux_sym_364 a := funext fun _ => Rat.cast_intCast _
theorem aux_eq_lem_15824 (a b : aux_sym_3583 n ℤ) : aux_sym_7755 (ad L ℤ a *ᵥ b) = ad L ℚ (aux_sym_7755 a) *ᵥ aux_sym_7755 b :=
  (aux_eq_lem_11509 _ _).trans (congrArg (· *ᵥ aux_sym_7755 b) (aux_sym_2902.eq_of_ring_hom_lem_405 L (Int.castRingHom ℚ) a))

namespace AuxNs6176
variable (J : AuxNs6176) {A : aux_sym_9930 m n ℂ} {x : aux_sym_3583 n ℂ}
theorem aux_sym_2701 (a : ∀ i j, A i j ∈ J.O) (b : ∀ i, x i ∈ J.O) (i : Fin m) : (A *ᵥ x) i ∈ J.O :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => mul_mem (a i j) (b j)
theorem aux_sym_4208 (a : ∀ i j, A i j ∈ J.O) (b : ∀ i, x i ∈ J.I) (i : Fin m) : (A *ᵥ x) i ∈ J.I :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => J.mul _ (a i j) _ (b j)
theorem aux_sym_180 (a : ∀ i j, A i j ∈ J.I) (b : ∀ i, x i ∈ J.O) (i : Fin m) : (A *ᵥ x) i ∈ J.I :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => mul_comm (x j) _ ▸ J.mul _ (b j) _ (a i j)
theorem aux_sym_7654 (A : aux_sym_9930 m n ℤ) (i j) : aux_sym_10798 A i j ∈ J.O := intCast_mem _ _
theorem complex_mem_lem_22 (b : ∀ i, x i ∈ J.O) (i j) : ad L ℂ x i j ∈ J.O := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (b k) (intCast_mem _ _)
theorem complex_mem_lem_25 (b : ∀ i, x i ∈ J.I) (i j) : ad L ℂ x i j ∈ J.I := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => (mul_comm _ _).subst (motive := (· ∈ J.I)) (J.mul _ (intCast_mem _ (L.c k i j)) _ (b k))
variable (hN : (N : ℂ) ∈ J.I)
include hN
theorem aux_sym_3308 {z : ℤ} (h : (N : ℤ) ∣ z) : (z : ℂ) ∈ J.I := by
  obtain ⟨w, rfl⟩ := h
  rw [mul_comm, Int.cast_mul, Int.cast_natCast]; exact J.mul _ (intCast_mem _ w) _ hN
theorem aux_decl_314 {A A' : aux_sym_9930 m n ℤ} (h : aux_sym_2711 N A A') (i j) : (aux_sym_10798 A - aux_sym_10798 A') i j ∈ J.I := by
  have := J.aux_sym_3308 hN (h i j); rwa [Matrix.sub_apply, Int.cast_sub] at this
theorem complex_mem_lem_75 {u : aux_sym_5046 n ℤ} (h : ∀ a, aux_sym_2711 N (u * ad L ℤ a) (ad L ℤ (u *ᵥ a) * u)) (b : ∀ i, x i ∈ J.O) (i j) :
    (aux_sym_10798 u * ad L ℂ x - ad L ℂ (aux_sym_10798 u *ᵥ x) * aux_sym_10798 u) i j ∈ J.I := by
  let F := LinearMap.mulLeft ℂ (aux_sym_10798 u) ∘ₗ aux_sym_5248 L ℂ - LinearMap.mulRight ℂ (aux_sym_10798 u) ∘ₗ aux_sym_5248 L ℂ ∘ₗ (aux_sym_10798 u).mulVecLin
  show F x i j ∈ _
  rw [pi_eq_sum_univ' x, map_sum, Matrix.sum_apply]
  refine sum_mem fun k _ => ?_
  have := J.aux_decl_314 hN (h (Pi.single k 1)) i j
  rw [aux_eq_lem_13895, aux_eq_lem_13895, complex_eq_lem_183, complex_eq_lem_183, aux_sym_1428, aux_eq_lem_14325] at this
  rw [map_smul]
  exact J.mul _ (b k) _ this
end AuxNs6176

variable {D D₁ : AuxStruct54} {c : aux_sym_3583 D.n ℝ} {𝔱 U : aux_sym_5898 D.n}
def aux_sym_8606 (c : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n) (W : Submodule ℤ (aux_sym_3583 D.n ℤ)) : Prop := (∀ x ∈ W, ∀ y ∈ W, ad D.L ℤ x *ᵥ y ∈ W) ∧
  (∀ a, (∀ y ∈ D.X, aux_sym_8701 D y (aux_sym_7755 a)) → a ∈ W) ∧ ∀ U h x, finrankDef_2 c 𝔱 U → aux_sym_7755 h ∈ 𝔱 → aux_sym_7755 x ∈ U → ad D.L ℤ h *ᵥ x ∈ W
def AuxStruct27 (c : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n) (d : ℕ) : Prop := ∀ W, aux_sym_8606 c 𝔱 W → ∀ i, (d : ℤ) • (Pi.single i 1 : aux_sym_3583 D.n ℤ) ∈ W
theorem gen (sp : aux_sym_2902.auxDef_11408) (b : aux_sym_6058 D c 𝔱) : ∃ d, 0 < d ∧ AuxStruct27 c 𝔱 d := by
  let W₀ := sInf {W | aux_sym_8606 c 𝔱 W}
  have g : aux_sym_8606 c 𝔱 W₀ := ⟨fun x u y v => Submodule.mem_sInf.2 fun W k => k.1 x (Submodule.mem_sInf.1 u W k) y
    (Submodule.mem_sInf.1 v W k), fun a u => Submodule.mem_sInf.2 fun W k => k.2.1 a u,
      fun U h x r u v => Submodule.mem_sInf.2 fun W k => k.2.2 U h x r u v⟩
  have w : ∀ W, aux_sym_8606 c 𝔱 W → W₀ ≤ W := fun W k => sInf_le k
  clear_value W₀
  let U' := aux_decl_279 W₀
  have aux_sym_1028 : ∀ {d d' : ℕ} {a a' x x'}, 0 < d → 0 < d' → aux_sym_7755 a = (d : ℚ) • x → aux_sym_7755 a' = (d' : ℚ) • x' → ad D.L ℤ a *ᵥ a' ∈ W₀ →
      ad D.L ℚ x *ᵥ x' ∈ U' := fun d0 d1 e e' u =>
    ⟨_, mul_pos d0 d1, _, u, by rw [aux_eq_lem_15824, e, e', aux_sym_8511, smul_mulVec, mulVec_smul, smul_smul, Nat.cast_mul]⟩
  obtain ⟨⟨U₀, aux_sym_10120, ce, aux_sym_1530⟩, -⟩ := sp D
  have t : ⊤ ≤ U' := aux_sym_10120.sup_eq_top.ge.trans (sup_le ((aux_sym_1530 c b.1.1).1.2 U' (fun x ⟨_, d0, a, u, e⟩ x' ⟨_, d1, a', u', e'⟩ =>
      aux_sym_1028 d0 d1 e e' (g.1 a u a' u')) fun w k => by
    rw [← neg_mem_iff, ← aux_eq_lem_12914 b.1.1 k.2]
    refine Submodule.mem_comap.1 (b.2.2.trans (iSup₂_le (a := (aux_sym_4713 U').comap (ad D.L ℝ c).mulVecLin) fun U r x u =>
      mem_of_submodule_lem_51 (fun h s x s' => aux_sym_7515 ?_) c b.1.2.2 x u) (LinearMap.mem_range_self _ w) :)
    obtain ⟨d, a, a', d0, e, e'⟩ := aux_lt_lem_566 h x
    exact aux_sym_1028 d0 d0 e e' (g.2.2 U a a' r (e ▸ 𝔱.smul_mem _ s) (e' ▸ U.smul_mem _ s'))) fun x u =>
      let ⟨d, a, _, d0, e, _⟩ := aux_lt_lem_566 x x; ⟨d, d0, a, g.2.1 a ((ce _).1 (e ▸ Submodule.smul_mem _ _ u)), e⟩)
  choose d d0 a u e using fun i => t (x := aux_sym_7755 (Pi.single i 1)) trivial
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => d0 i, fun W k i => ?_⟩
  obtain ⟨r, q⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [q, mul_comm, Nat.cast_mul, mul_smul, ← aux_injective_lem_79 ((e i).trans (aux_eq_lem_14988 (d i) _).symm)]
  exact W.smul_mem _ (w W k (u i))

section
variable (b : aux_sym_6058 D c 𝔱) (s : ∀ a ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U)
include b s
theorem aux_decl_456 {W : Submodule ℂ (aux_sym_3583 D.n ℂ)} (h0 : aux_sym_13 𝔱 ≤ W) (h1 : ∀ x ∈ aux_sym_13 U, x ≠ 0 →
    (∀ f : aux_sym_5046 D.n ℂ, (∀ t ∈ aux_sym_13 𝔱, f * ad D.L ℂ t = ad D.L ℂ t * f) → ∃ r : ℂ, r • x = f *ᵥ x) → x ∈ W) : aux_sym_13 U ≤ W := fun y u => by
  obtain ⟨I, _, β, χ, e, k⟩ := MatrixSubmoduleNs17.aux_sym_9191 b.1 b.2.1
  refine LT.aux_lem_40 β fun j d => (k j).elim (@h0 _) fun z => h1 _ (MatrixSubmoduleNs17.aux_sym_357 β (fun i f => (z i f).elim fun t g => ⟨_, _, e t, g,
    fun _ => aux_lem_9387 (fun r r' w w' => aux_eq_lem_12169 (L := D.L) r w ▸ aux_sym_8779.2 (s r r' w w')) t.2⟩) u d) (β.ne_zero j) fun f cm => ?_
  exact Submodule.mem_span_singleton.1 (LT.aux_lem_40 β fun i q => by_contra fun o =>
    (z i fun w => o (w ▸ Submodule.mem_span_singleton_self _)).elim fun t g => g (MatrixSubmoduleNs17.aux_sym_2649 β (e t) (by
      rw [complex_eq_lem_416, mulVec_mulVec, ← cm _ t.2, ← mulVec_mulVec, ← complex_eq_lem_416, e, mulVec_smul]) q).symm)
theorem aux_decl_445 {f : aux_sym_5046 D.n ℂ} (cm : ∀ t ∈ aux_sym_13 𝔱, f * ad D.L ℂ t = ad D.L ℂ t * f) (z : ∀ t ∈ aux_sym_13 𝔱, f *ᵥ t = 0) :
    ∀ x ∈ aux_sym_13 U, f *ᵥ x ∈ aux_sym_13 U :=
  aux_decl_456 b s (W := (aux_sym_13 U).comap f.mulVecLin) (fun t u => (z t u).symm.subst (motive := (· ∈ aux_sym_13 U)) (zero_mem _)) fun _ u _ h =>
    let ⟨r, e⟩ := h f cm; e.subst (motive := (· ∈ aux_sym_13 U)) (Submodule.smul_mem _ r u)
variable {α : aux_sym_5046 D.n ℚ} (h : aux_sym_10576 D.L α) (f : ∀ a ∈ 𝔱, α *ᵥ a = a)
include h f
omit b s in
theorem aux_sym_9281 : ∀ t ∈ aux_sym_13 𝔱, (aux_decl_38 α - 1) *ᵥ t = 0 ∧ (aux_decl_38 α - 1) * ad D.L ℂ t = ad D.L ℂ t * (aux_decl_38 α - 1) := fun t u => by
  have e : aux_decl_38 α *ᵥ t = t := aux_lem_4604 (V := LinearMap.eqLocus (aux_decl_38 α).mulVecLin .id).2 (fun a o => (aux_sym_2247 α a).trans (congrArg _ (f a o))) u
  have : aux_decl_38 α * _ = ad D.L ℂ (aux_decl_38 α *ᵥ t) * aux_decl_38 α := Top.U.aux_sym_10518.aux_decl_221 ℂ h t
  rw [sub_mulVec, e, one_mulVec, sub_self, sub_mul, mul_sub, this, e, one_mul, mul_one]
  exact ⟨rfl, rfl⟩
theorem aux_sym_4428 {x} (u : x ∈ U) : α *ᵥ x ∈ U := by
  have := add_mem (aux_decl_445 b s (fun t u => (aux_sym_9281 h f t u).2) (fun t u => (aux_sym_9281 h f t u).1) _ (aux_sym_8779.2 u)) (aux_sym_8779.2 u)
  rw [sub_mulVec, one_mulVec, sub_add_cancel] at this
  exact aux_sym_8779.1 ((aux_sym_2247 α x).subst (motive := (· ∈ aux_sym_13 U)) this)
end

theorem aux_lem_2095 {v : aux_sym_360 p} (pp : p.Prime) (aux_sym_838 : Nat.Coprime 3 p) (b : aux_sym_6058 D c 𝔱) {δ : aux_sym_5046 D.n ℚ} (t : aux_sym_6522 v c 𝔱 δ) {a} (h : aux_sym_8701 D c a) :
    aux_decl_38 δ *ᵥ LT.A.aux_decl_38 a = LT.A.aux_decl_38 a := by
  obtain ⟨⟨j, -, hm, β, -, -, i, -⟩, f, ⟨k, A, e⟩, ty⟩ := t
  let H := aux_sym_816 (LinearMap.ker (B D.L (aux_sym_135 c)))
  have aux_sym_9827 : aux_sym_13 H ≤ LinearMap.ker (B D.L (aux_sym_135 c)) := aux_lem_4604.2 fun _ u => u
  have s : ∀ t ∈ 𝔱, ∀ x ∈ H, ad D.L ℚ t *ᵥ x ∈ H := fun t u x (w : ad D.L ℂ (aux_sym_135 c) *ᵥ LT.A.aux_decl_38 x = 0) => by
    show B D.L (aux_sym_135 c) (LT.A.aux_decl_38 _) = 0
    rw [aux_eq_lem_12169, complex_eq_lem_416, complex_eq_lem_416, aux_sym_211, w, show ad D.L ℂ (aux_sym_135 c) *ᵥ LT.A.aux_decl_38 t = 0 from MatrixSubmoduleNs17.aux_eq_zero_lem_615 b.2.1 (aux_lem_1289.2 b.1.2.2) (aux_sym_8779.2 u), aux_eq_zero_lem_1359,
      zero_mulVec, mulVec_zero, add_zero]
  obtain ⟨P, hP⟩ := aux_sym_2932 H
  have aux_sym_918 : ∀ x, aux_decl_38 (aux_sym_3395 P) *ᵥ x ∈ aux_sym_13 H := LT.A.aux_sym_6158 fun j => by
    rw [← LT.A.aux_eq_lem_8533]; exact (aux_sym_2247 (aux_sym_3395 P) _).symm.subst (motive := (· ∈ aux_sym_13 H)) (aux_sym_8779.2 (hP _).1)
  have aux_sym_3199 : ∀ x ∈ aux_sym_13 H, aux_decl_38 (aux_sym_3395 P) *ᵥ x = x := aux_lem_4604 (V := LinearMap.eqLocus (aux_decl_38 (aux_sym_3395 P)).mulVecLin .id).2 fun a o =>
    (aux_sym_2247 _ a).trans (congrArg _ ((hP a).2 o))
  have q : ∀ x, aux_decl_38 ((3 : ℚ)⁻¹ • ((δ - 1) * aux_sym_3395 P)) *ᵥ x = (3 : ℂ)⁻¹ • ((aux_decl_38 δ - 1) *ᵥ aux_decl_38 (aux_sym_3395 P) *ᵥ x) := fun x => by
    rw [mulVec_mulVec, ← smul_mulVec, ← aux_eq_lem_8533, ← aux_eq_lem_10887, ← aux_eq_lem_12289]
    exact congrArg (· *ᵥ x) (Matrix.ext fun i j => by simp)
  have F := aux_sym_9281 hm.1 f
  have z := @MatrixSubmoduleNs17.small D ((3 : ℚ)⁻¹ • ((δ - 1) * aux_sym_3395 P)) p (aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728) v pp k (A * P) (by
    rw [smul_comm, ← smul_mul_assoc, e, smul_mul_assoc, smul_smul]; simpa using aux_eq_lem_7136 A P) fun r ⟨x, x0, w⟩ => by
    obtain rfl | aux_sym_6612 := eq_or_ne r 0
    · simp
    rw [q] at w
    have u : x ∈ aux_sym_13 H := (Submodule.smul_mem_iff _ aux_sym_6612).1 (w ▸ Submodule.smul_mem _ _
      (aux_decl_445 b s (fun t u => (F t u).2) (fun t u => (F t u).1) _ (aux_sym_918 x)))
    rw [aux_sym_3199 x u, inv_smul_eq_iff₀ three_ne_zero, sub_mulVec, one_mulVec, sub_eq_iff_eq_add, smul_smul] at w
    replace w : aux_decl_38 δ *ᵥ x = (3 * r + 1) • x := by rw [w, add_smul, one_smul]
    have n1 := MatrixSubmoduleNs17.aux_sym_303 (s := 0) b.1.1 hm.1 i x0 w ((aux_sym_9827 u).trans (zero_smul _ _).symm)
    have aux_sym_6544 := ty x 0 _ x0 (by rw [aux_sym_8511, smul_mulVec, show ad D.L ℂ (aux_sym_135 c) *ᵥ x = 0 from aux_sym_9827 u]; simp) w
    have aux_sym_1186 := norm_sub_le (3 * r + 1) 1
    rw [add_sub_cancel_right, n1, norm_mul, norm_one, Complex.norm_ofNat] at aux_sym_1186
    have aux_sym_9071 := (v.V.valuation_le_one_iff _).2 (sub_mem ((v.V.valuation_le_one_iff _).1 (aux_sym_6544.trans (zpow_zero _)).le) (one_mem _))
    rw [add_sub_cancel_right, map_mul, show v.V.valuation 3 = 1 from eq_of_prime_coprime_lem_2 pp aux_sym_838, one_mul] at aux_sym_9071
    exact ⟨(v.V.valuation_le_one_iff _).1 aux_sym_9071, by linarith⟩
  have := aux_decl_456 b s (W := LinearMap.ker (aux_decl_38 δ - 1).mulVecLin) (fun t u => (F t u).1) (fun x u x0 k => by
    obtain ⟨r, w⟩ := k _ fun t u => (F t u).2
    have := z (b := 3⁻¹ * r) ⟨x, x0, by rw [q, aux_sym_3199 x u, ← w, smul_smul]⟩
    exact w.symm.trans (by rw [(mul_eq_zero.1 this).resolve_left (by norm_num), zero_smul]))
      (aux_sym_8779 (u := a).2 ((LT.A.aux_eq_lem_7569 c (aux_sym_8218 a)).symm.trans ((congrArg aux_sym_135 h).trans (funext fun _ => Complex.ofReal_zero))))
  rwa [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at this

def aux_sym_9224 (D : AuxStruct54) (E : aux_sym_5046 D.n ℂ) : Prop := E * E = E ∧ ∀ x, E * ad D.L ℂ x = ad D.L ℂ (E *ᵥ x) ∧ ad D.L ℂ x * E = ad D.L ℂ (E *ᵥ x)
theorem aux_sym_3763 (D : AuxStruct54) : ∃ E, aux_sym_9224 D E ∧ (∀ x, auxDef_8242 D x ↔ E *ᵥ x = x) ∧ aux_sym_1633 fun _ v => ∀ i j, E i j ∈ v.V := by
  obtain ⟨e, aux_sym_1889, al, -⟩ := aux_sym_2962.AuxNs4467.aux_sym_2 aux_sym_2962.MvpolyPolyNs12.aux_sym_3679 D
  obtain ⟨sq, aux_sym_10896, -⟩ := aux_sym_2962.AuxNs4467.aux_sym_8116 D e aux_sym_1889
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have aux_sym_4538 : ∀ y, r e *ᵥ aux_sym_135 y = aux_sym_135 (e *ᵥ y) := fun y => (eq_of_matrix_lem_759 e y).symm
  replace aux_sym_10896 : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := aux_sym_10896
  refine ⟨1 - r e, ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun x => by
    rw [sub_mul, mul_sub, sub_mulVec, aux_sym_6328, (aux_sym_10896 x).1, (aux_sym_10896 x).2, one_mul, mul_one, one_mulVec]; exact ⟨rfl, rfl⟩⟩, fun x => ?_,
    of_prime_lem_76 (aux_lem_13018 fun i => aux_lem_13018 fun j => aux_mem_lem_838 ((al i j).algHom (Complex.ofRealAm.restrictScalars ℚ))) fun p v _ h i j =>
      sub_mem (complex_mem_of_subring_lem_3 v.V.toSubring i j) (h i j)⟩
  rw [sub_mulVec, one_mulVec, sub_eq_self]
  refine ⟨fun h => aux_eq_zero_lem_300 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
    rw [AuxStruct54.aux_sym_905, ← aux_sym_1889.1 y t, ← aux_sym_4538, ← (aux_sym_10896 _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
  rw [← (aux_sym_10896 x).2, ← mulVec_mulVec, show (Pi.single i 1 : aux_sym_3583 D.n ℂ) = aux_sym_135 (Pi.single i 1) from
    funext fun s => by by_cases q : s = i <;> simp [aux_sym_135, q], aux_sym_4538, zero_mulVec]
  exact Submodule.span_le (p := LinearMap.ker (((B D.L x).restrictScalars ℝ) ∘ₗ (Algebra.linearMap ℝ ℂ).compLeft (Fin D.n))).2
    (fun y t => (aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 (h y t))) (aux_sym_1889.2 _).1

theorem aux_sym_216 (J : AuxNs6176) (b : aux_sym_6058 D c 𝔱) {d : ℕ} (G : AuxStruct27 c 𝔱 d) {u : aux_sym_5046 D.n ℤ} (hN : (N : ℂ) ∈ J.I)
    (wf : ∀ a, aux_sym_2711 N (u * ad D.L ℤ a) (ad D.L ℤ (u *ᵥ a) * u) ∧ ((∀ y ∈ D.X, aux_sym_8701 D y (aux_sym_7755 a)) → ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i))
    {g E : aux_sym_5046 D.n ℂ} (hg : aux_sym_10576 D.L g) (ce : aux_sym_9224 D E) (aux_sym_5086 : ∀ i j, E i j ∈ J.O)
    (fx : ∀ a, (∀ y ∈ D.X, aux_sym_8701 D y (aux_sym_7755 a)) → E *ᵥ aux_sym_364 a = aux_sym_364 a ∧ g *ᵥ aux_sym_364 a = aux_sym_364 a)
    (aux_sym_4565 : ∀ U, finrankDef_2 c 𝔱 U → ∀ x ∈ aux_sym_13 U, (∀ i, x i ∈ J.O) → E *ᵥ x = x → ∀ i, ((g - aux_sym_10798 u) *ᵥ x) i ∈ J.I) (i j) :
    d * ((g - aux_sym_10798 u) * E) i j ∈ J.I := by
  let W : Submodule ℤ (aux_sym_3583 D.n ℤ) := (Submodule.pi .univ fun _ => AddSubgroup.toIntSubmodule J.I).comap
    (((g - aux_sym_10798 u) * E).mulVecLin.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℂ).compLeft _)
  have w : ∀ a, a ∈ W ↔ ∀ i, ((g - aux_sym_10798 u) *ᵥ E *ᵥ aux_sym_364 a) i ∈ J.I := fun a => by
    rw [mulVec_mulVec]; exact ⟨fun h i => h i trivial, fun h i _ => h i⟩
  have o : ∀ a i, (E *ᵥ aux_sym_364 a) i ∈ J.O := fun a => J.aux_sym_2701 aux_sym_5086 fun _ => intCast_mem _ _
  have hE : aux_sym_10576 D.L E := fun x => by rw [← (ce.2 x).2, mul_assoc, ce.1, (ce.2 x).1, (ce.2 x).2]
  have := (w _).1 (G W ⟨fun x r y s => (w _).2 fun i => ?_, fun a r => (w _).2 fun i => ?_, fun U h x r s t => (w _).2
    (aux_sym_4565 U r _ ?_ (o _) (by rw [mulVec_mulVec, ce.1]))⟩ j) i
  · rwa [show aux_sym_364 ((d : ℤ) • Pi.single j 1) = (d : ℂ) • aux_sym_364 (Pi.single j 1) from funext fun _ => by simp [aux_sym_364], aux_eq_lem_14325, mulVec_mulVec,
      mulVec_smul, mulVec_single_one] at this
  · rw [w] at r s
    have h_step_8300 := o x
    have h_step_55211 := o y
    rw [aux_eq_lem_1060, complex_eq_lem_416, hE.aux_sym_1028]
    generalize E *ᵥ aux_sym_364 x = X at *
    generalize E *ᵥ aux_sym_364 y = Y at *
    have gy : ∀ i, (g *ᵥ Y) i ∈ J.O := fun i => by
      simpa [sub_mulVec] using add_mem (J.le _ (s i)) (J.aux_sym_2701 (J.aux_sym_7654 u) h_step_55211 i)
    rw [show (g - aux_sym_10798 u) *ᵥ ad D.L ℂ X *ᵥ Y = ad D.L ℂ ((g - aux_sym_10798 u) *ᵥ X) *ᵥ g *ᵥ Y + ad D.L ℂ (aux_sym_10798 u *ᵥ X) *ᵥ (g - aux_sym_10798 u) *ᵥ Y -
      (aux_sym_10798 u * ad D.L ℂ X - ad D.L ℂ (aux_sym_10798 u *ᵥ X) * aux_sym_10798 u) *ᵥ Y by
        simp only [sub_mulVec, hg.aux_sym_1028, aux_sym_6328, mulVec_sub, ← mulVec_mulVec]; abel]
    exact sub_mem (add_mem (J.aux_sym_180 (J.complex_mem_lem_25 r) gy i) (J.aux_sym_4208 (J.complex_mem_lem_22 (J.aux_sym_2701 (J.aux_sym_7654 u) h_step_8300)) s i)) (J.aux_sym_180 (J.complex_mem_lem_75 hN (fun a => (wf a).1) h_step_8300) h_step_55211 i)
  · rw [(fx a r).1, sub_mulVec, (fx a r).2, ← aux_sym_1428]
    simpa [aux_sym_364] using neg_mem (J.aux_sym_3308 hN ((wf a).2 r i))
  · have k := aux_eq_lem_2136 h ▸ aux_sym_8779.2 s
    rw [aux_eq_lem_1060, complex_eq_lem_416, mulVec_mulVec]
    exact aux_decl_445 b r.2.1 (fun t q => by
      have := (aux_eq_lem_5927 (L := D.L) (aux_sym_364 h) t).symm
      rw [show ad D.L ℂ (aux_sym_364 h) *ᵥ t = 0 from MatrixSubmoduleNs17.aux_eq_zero_lem_615 b.2.1 k q, aux_eq_zero_lem_1359, sub_eq_zero] at this
      rw [mul_assoc, this, ← mul_assoc, (ce.2 t).1, ← (ce.2 t).2, mul_assoc]) (fun t q => by
      rw [← mulVec_mulVec, show ad D.L ℂ (aux_sym_364 h) *ᵥ t = 0 from MatrixSubmoduleNs17.aux_eq_zero_lem_615 b.2.1 k q, mulVec_zero]) _ (aux_eq_lem_2136 x ▸ aux_sym_8779.2 t)

theorem aux_lem_290 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_1771 : aux_sym_2902.aux_sym_9258) {T₁ : AuxNs3698 D₁} {T : AuxNs3698 D} (p : Pair T₁ T) {U : aux_sym_5898 D₁.n} {α : aux_sym_9930 D.n D₁.n ℚ} {y₁ y σ u u₁}
    (aux_sym_1168 : aux_sym_3505 D₁ D U α y₁ y) (m₁ : T₁.AuxNs1714 σ y₁ y₁ u₁) (m : T.AuxNs1714 σ y y u) (hN : 0 < N) {a A} (h : aux_sym_7755 a ∈ U) (q : aux_sym_7755 A = α *ᵥ aux_sym_7755 a) :
    ∃ b A', aux_sym_7755 b ∈ U ∧ aux_sym_7755 A' = α *ᵥ aux_sym_7755 b ∧ (∀ i, (N : ℤ) ∣ (u₁ N *ᵥ a - b) i) ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i := by
  obtain ⟨E, e, P, aux_sym_9551, aux_sym_6129, co⟩ := p
  obtain ⟨G, aux_sym_8744⟩ := (aux_sym_2902.aux_sym_6279.aux_sym_2096 D₁ D E e aux_sym_9551).1 U α
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_2902.aux_sym_6501.of_ring_hom_complex_lem_28 aux_sym_2902.aux_sym_2616 aux_sym_10256 aux_sym_2902.aux_lem_419 aux_sym_2902.k aux_sym_1771 co ((aux_sym_6129 σ _ _ fun N => aux_sym_3452 e (u₁ N) (u N)).2
    ⟨_, _, _, _, _, _, m₁, m, rfl, rfl, fun _ _ => aux_sym_6933⟩) ((((aux_sym_2902.aux_sym_6279.aux_sym_2096 D₁ D E e aux_sym_9551).2.2 _ _ G aux_sym_8744).2.2 _ _).2 aux_sym_1168) N hN (aux_sym_297 e a A)
    ((aux_sym_8744 _).2 ⟨aux_sym_7755 a, h, by rw [← q]; exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [aux_sym_297, aux_sym_7755]⟩)
  obtain ⟨x, aux_sym_8594, hx⟩ := (aux_sym_8744 _).1 aux_sym_8407
  obtain rfl : aux_sym_7755 (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [aux_sym_297])
  exact ⟨_, fun i => b (e (.inr i)), aux_sym_8594, funext fun i => (congrFun hx _).trans (by simp [aux_sym_297]),
    fun i => by simpa [aux_sym_2902.aux_sym_3452, aux_sym_297, mulVec, dotProduct, ← e.sum_comp] using aux_sym_6691 (e (.inl i)),
    fun i => by simpa [aux_sym_2902.aux_sym_3452, aux_sym_297, mulVec, dotProduct, ← e.sum_comp] using aux_sym_6691 (e (.inr i))⟩
theorem aux_eq_lem_899 {α : aux_sym_9930 D.n D₁.n ℚ} {z} (l : Top.aux_sym_10258 D₁ D α z) (y) : ad D.L ℝ (aux_sym_4062 α *ᵥ y + z) * aux_sym_4062 α = aux_sym_4062 α * ad D₁.L ℝ y := by
  rw [aux_sym_5935, Matrix.add_mul, l.aux_sym_5619.1, add_zero]; exact (Top.U.aux_sym_10518.aux_decl_221 ℝ l.lie y).symm
theorem aux_lem_18319 {α : aux_sym_9930 D.n D₁.n ℚ} {z y} {U : aux_sym_5898 D₁.n} (l : Top.aux_sym_10258 D₁ D α z) (t : D₁.AuxNs458 U y) : aux_sym_3505 D₁ D U α y (aux_sym_4062 α *ᵥ y + z) :=
  ⟨t, l.mem y t.1.1, fun x _ => ⟨fun x' _ => by rw [mulVec_mulVec, l.lie, mulVec_mulVec],
    by rw [← eq_of_matrix_lem_481, mulVec_mulVec, aux_eq_lem_899 l, mulVec_mulVec]⟩⟩

end aux_sym_6671.aux_sym_3000.aux_sym_2295
