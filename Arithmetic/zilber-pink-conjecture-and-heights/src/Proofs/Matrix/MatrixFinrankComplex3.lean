import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation42
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe58
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation3

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_6397
open Matrix aux_sym_9078 aux_sym_2832.aux_sym_2594 aux_sym_2832.aux_sym_2594.I
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 auxDef_6)
open aux_sym_2859 (aux_sym_53 aux_sym_529 aux_sym_1065)
variable {g r : ℕ}

def AuxNs149 {κ : Type} [Fintype κ] (k : AuxStruct297) (Z : κ → ℂ) (a b : ℕ) (x : ℂ) : Prop := x ∈ k ∧
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, AuxNs5604 ν t → ν x ≤ t ^ a * aux_sym_225 ν Z ^ b
section
variable {κ : Type} [Fintype κ] {k : AuxStruct297} {Z : κ → ℂ} {a a' b b' : ℕ} {x y : ℂ}
lemma AuxNs149.mul (h : AuxNs149 k Z a b x) (h' : AuxNs149 k Z a' b' y) : AuxNs149 k Z (a + a') (b + b') (x * y) :=
  ⟨mul_mem h.1 h'.1, fun Γ _ ν t p => by
    rw [map_mul, pow_add, pow_add, mul_mul_mul_comm]; exact mul_le_mul' (h.2 Γ ν t p) (h'.2 Γ ν t p)⟩
lemma AuxNs149.aux_sym_196 {n : ℕ} (n0 : n ≠ 0) (hk : ex (1 / n) ∈ k) (e : x ^ n = 1) (h : AuxNs149 k Z a b y) : AuxNs149 k Z a b (x * y) := by
  have : NeZero n := ⟨n0⟩
  obtain ⟨i, -, rfl⟩ := (aux_sym_9078.aux_sym_6397.aux_lem_30912 n0).eq_pow_of_pow_eq_one e
  exact ⟨mul_mem (pow_mem hk i) h.1, fun Γ _ ν t p => by rw [map_mul, eq_of_complex_lem_729 ν n0 e, one_mul]; exact h.2 Γ ν t p⟩
lemma AuxNs149.up (h : AuxNs149 k Z a b x) (le : a ≤ a') : AuxNs149 k Z a' b x :=
  ⟨h.1, fun Γ _ ν t p => (h.2 Γ ν t p).trans (mul_le_mul' (pow_le_pow_right₀ p.1 le) le_rfl)⟩
lemma AuxNs149.aux_sym_39 {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, AuxNs149 k Z a b (f i)) :
    AuxNs149 k Z (a + s.card) b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun Γ _ ν t p => by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine ⟨add_mem (h i).1 ih.1, fun Γ _ ν t p => (p.2 _ _).trans ?_⟩
    rw [← add_assoc, pow_succ', mul_assoc]
    exact mul_le_mul' le_rfl (max_le (((h i).up (Nat.le_add_right _ _)).2 Γ ν t p) (ih.2 Γ ν t p))
lemma AuxNs149.aux_decl_100 {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, AuxNs149 k Z a b (f i)) :
    AuxNs149 k Z (s.card * a) (s.card * b) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun Γ _ ν t p => by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_one_mul, add_one_mul, mul_comm (f i)]
    exact ih.mul (h i)
lemma le_of_complex_lem_105 (h1 : AuxNs474) (aux_sym_5944 : aux_sym_9507 Z) {κ' : Type} [Fintype κ'] {x : κ' → ℂ} {s : ℂ} (s0 : s ≠ 0) (x0 : x ≠ 0)
    (h : ∀ i, AuxNs149 k Z a b (s * x i)) : aux_sym_9152 k x ∧ complexDef_631 x ≤ b * complexDef_631 Z + a := by
  refine ⟨fun i j => by rw [← mul_div_mul_left _ _ s0]; exact div_mem (h i).1 (h j).1, ?_⟩
  obtain ⟨i, -⟩ := Function.ne_iff.1 (complex_ne_zero_lem_8 aux_sym_5944).1
  have : Nonempty κ := ⟨i⟩
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := (h1.2.1 κ Z aux_sym_5944).2 b
  obtain ⟨a1, a2⟩ := (h1.1 κ' κ (s • x) (Z ^ b) a fun Γ _ ν t p => aux_lem_18451 fun i => by
    rw [aux_lem_21317]; exact (h i).2 Γ ν t p).2 aux_sym_7014 (smul_ne_zero s0 x0)
  have := ((h1.2.1 κ' _ a1).1 s⁻¹ (inv_ne_zero s0)).2
  rw [inv_smul_smul₀ s0] at this
  rw [this, ← aux_sym_619]; exact a2
lemma of_complex_lem_357 (h0 : auxDef_6) [FiniteDimensional ℚ k] {v : κ → ℂ} (v0 : v ≠ 0) (h : aux_sym_9152 k v) : aux_sym_9507 v ∧ aux_sym_9507 (aux_sym_638 v) := by
  refine ⟨(h0.1 κ v).2.1.2 ⟨v0, fun i j => aux_sym_6662.aux_sym_299 k (h i j)⟩, (h0.1 _ _).2.1.2 ⟨?_, fun i j =>
    aux_sym_6662.aux_sym_299 k (div_mem (h i.1 i.2) (h j.1 j.2))⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
  exact Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩
lemma le_of_complex_lem_16 (h0 : auxDef_6) {v : κ → ℂ} (h : aux_sym_9507 v) : 0 ≤ complexDef_631 v := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, b⟩ := (h0.1 κ v).1 t ht
  exact a ▸ b
lemma card_le_of_complex_lem (h0 : auxDef_6) (h1 : AuxNs474) {v : κ → ℂ} (h : aux_sym_9507 v) (h' : aux_sym_9507 (aux_sym_638 v)) : complexDef_631 (aux_sym_638 v) ≤ Fintype.card κ * complexDef_631 v := by
  classical
  let s := Finset.univ.filter fun i => v i ≠ 0
  have := (le_of_complex_lem_105 (k := ⊤) (a := 0) (b := s.card) h1 h (s := ∏ i ∈ s, v i)
    (Finset.prod_ne_zero_iff.2 fun i hi => (Finset.mem_filter.1 hi).2) (complex_ne_zero_lem_8 h').1 fun p => ⟨trivial, fun Γ _ ν t _ => by
      by_cases c : v p.2 = 0
      · simp [aux_sym_638, c]
      have m : p.2 ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩
      rw [aux_sym_638, ← Finset.prod_erase_mul s v m, mul_assoc, mul_div_cancel₀ _ c, pow_zero, one_mul,
        ← Finset.card_erase_add_one m, pow_succ, map_mul, map_prod]
      exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ fun i _ => aux_le_lem_4264 ν v i) (aux_le_lem_4264 ν v _)⟩).2
  rw [Nat.cast_zero, add_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) (le_of_complex_lem_16 h0 h))
end

def aux_sym_3597 (x y : aux_sym_6975 g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
lemma aux_eq_lem_9511 (x y z : aux_sym_6975 g → ℝ) : aux_sym_3597 (x + y) z = aux_sym_3597 x z + aux_sym_3597 y z := by simp [aux_sym_3597, add_dotProduct]
lemma aux_eq_lem_4388 (x y z : aux_sym_6975 g → ℝ) : aux_sym_3597 x (y + z) = aux_sym_3597 x y + aux_sym_3597 x z := by simp [aux_sym_3597, mulVec_add, dotProduct_add]
lemma aux_eq_lem_15494 (x y : aux_sym_6975 g → ℝ) : aux_sym_3597 y x = -aux_sym_3597 x y := by
  rw [aux_sym_3597, aux_sym_3597, dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
lemma aux_eq_lem_5098 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
lemma aux_eq_lem_14182 (x y : aux_sym_6975 g → ℝ) : aux_sym_2859.aux_sym_165 (-J (Fin g) ℤ) x y = -aux_sym_3597 x y := by
  rw [aux_sym_2859.aux_sym_165, aux_sym_3597, Matrix.map_neg _ Int.cast_neg, aux_eq_lem_5098, neg_mulVec, dotProduct_neg]
lemma aux_eq_lem_67 (τ : aux_sym_3628 g) (x y : aux_sym_6975 g → ℝ) : aux_sym_117 τ x y = ex ((-aux_sym_3597 x y / 2 : ℝ) : ℂ) * aux_sym_7320.auxDef_4665 τ (x + y) := by
  rw [aux_sym_117]; push_cast; rfl
lemma aux_lem_29558 (τ : aux_sym_3628 g) (x y : aux_sym_6975 g → ℝ) : aux_sym_1065 (-J (Fin g) ℤ) x (aux_sym_7320.auxDef_4665 τ) y = aux_sym_117 τ x y := by
  rw [aux_eq_lem_67, aux_sym_1065, aux_eq_lem_14182, add_comm]; rfl
lemma aux_decl_54 {x : ℂ} {N : ℕ} (a : ℤ) (e : x ^ N = 1) : (x ^ a) ^ N = 1 := by
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, e, _root_.one_zpow]
lemma complex_eq_lem_447 {N : ℕ} (aux_sym_3759 : N ≠ 0) (a b : aux_sym_6975 g → ℤ) : ex ((-aux_sym_3597 (aux_sym_53 N a) (aux_sym_53 N b) / 2 : ℝ) : ℂ) ^ (2 * N ^ 2) = 1 := by
  have := aux_eq_lem_3940 (-J (Fin g) ℤ) N a b
  rw [aux_eq_lem_14182] at this
  change aux_sym_2859.aux_sym_2758 _ ^ _ = 1
  rw [this]
  exact aux_decl_54 _ (Complex.isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)).pow_eq_one
def aux_sym_6386 (S : aux_sym_3628 r) (m : Fin r → ℤ) : ℂ := (fun j => (m j : ℂ)) ⬝ᵥ S *ᵥ fun j => (m j : ℂ)
lemma aux_eq_lem_1836 (S S' : aux_sym_3628 r) (m : Fin r → ℤ) : aux_sym_6386 (S + S') m = aux_sym_6386 S m + aux_sym_6386 S' m := by
  rw [aux_sym_6386, add_mulVec, dotProduct_add]; rfl
lemma complex_eq_lem_558 (S : AuxNs4330 r ℝ) (m : Fin r → ℤ) : aux_sym_6386 (aux_sym_267 S) m = ((aux_sym_529 m ⬝ᵥ S *ᵥ aux_sym_529 m : ℝ) : ℂ) := by
  simp [aux_sym_6386, aux_sym_267, aux_sym_529, dotProduct, mulVec]
lemma aux_eq_lem_811 (b v : aux_sym_2832.aux_sym_8656 g r ℝ) (m : Fin r → ℝ) : m ⬝ᵥ (bᵀ * J (Fin g) ℝ * v) *ᵥ m = aux_sym_3597 (b *ᵥ m) (v *ᵥ m) := by
  rw [aux_sym_3597, ← vecMul_transpose b m, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
lemma aux_eq_lem_5599 (b v : aux_sym_2832.aux_sym_8656 g r ℝ) (m : Fin r → ℝ) : m ⬝ᵥ ((2 : ℝ)⁻¹ • aux_sym_6869 b v) *ᵥ m = -aux_sym_3597 (b *ᵥ m) (v *ᵥ m) := by
  rw [smul_mulVec, dotProduct_smul, aux_sym_6869, sub_mulVec, dotProduct_sub, aux_eq_lem_811, aux_eq_lem_811, aux_eq_lem_15494, smul_eq_mul]; ring
lemma complex_lem_262 (τ : aux_sym_3628 g) (x : aux_sym_6975 g → ℝ) (b v : aux_sym_2832.aux_sym_8656 g r ℝ) (s : aux_sym_3628 r) (m : Fin r → ℤ) :
    aux_sym_117 τ x ((v + b) *ᵥ aux_sym_529 m) * ex (aux_sym_6386 (s + aux_sym_267 ((2 : ℝ)⁻¹ • aux_sym_6869 b v)) m / 2) =
      ex ((-aux_sym_3597 x (b *ᵥ aux_sym_529 m) / 2 : ℝ) : ℂ) * (aux_sym_117 τ (x + b *ᵥ aux_sym_529 m) (v *ᵥ aux_sym_529 m) * ex (aux_sym_6386 s m / 2)) := by
  rw [aux_eq_lem_67, aux_eq_lem_67, add_mulVec, aux_eq_lem_1836, complex_eq_lem_558, aux_eq_lem_5599, aux_eq_lem_4388, aux_eq_lem_9511, add_comm (v *ᵥ aux_sym_529 m), ← add_assoc,
    mul_right_comm, ← aux_sym_9078.aux_sym_6397.aux_lem_32162, mul_right_comm (ex _) (aux_sym_7320.auxDef_4665 _ _), ← mul_assoc, ← aux_sym_9078.aux_sym_6397.aux_lem_32162, ← aux_sym_9078.aux_sym_6397.aux_lem_32162]
  congr 2; push_cast; ring
lemma aux_eq_lem_6210 {κ : Type} [Fintype κ] {D : ℕ} (A : Matrix (aux_sym_6975 g) κ ℤ) {B : Matrix (aux_sym_6975 g) κ ℝ}
    (h : ∀ i j, B i j = A i j / D) (N : ℕ) (a : κ → ℤ) : B *ᵥ aux_sym_53 N a = aux_sym_53 (D * N) (A *ᵥ a) := by
  ext i
  simp only [mulVec, dotProduct, aux_sym_53, h, Int.cast_sum, Int.cast_mul, Nat.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => div_mul_div_comm _ _ _ _
lemma aux_eq_lem_5807 {N N' : ℕ} (h : N ∣ N') (h0 : N' ≠ 0) (a : aux_sym_6975 g → ℤ) : ∃ a', aux_sym_53 N a = aux_sym_53 N' a' := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q • a, by rw [mul_comm, aux_eq_lem_14646 (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0))]⟩

def AuxNs3819 (g M : ℕ) : Prop := 0 < M ∧ ∀ r, (∀ T ∈ aux_sym_10858 g r, co M T ≠ 0) ∧ ∃ c C : ℕ, ∀ (T : aux_sym_3628 (g + r)) k, aux_sym_6662.aux_sym_3755 M T k →
  ∀ (N n : ℕ) (𝓜 : Finset (Fin r → ℤ)), 0 < N → (∀ m ∈ 𝓜, ∑ j, |m j| ≤ n) →
    ∃ (k' : AuxStruct297) (κ : Type) (_ : Fintype κ) (Z : κ → ℂ) (ϑ : ℂ), ϑ ≠ 0 ∧ FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧ aux_sym_9507 Z ∧
      complexDef_631 Z ≤ C + complexDef_631 (aux_sym_638 (co M T)) ∧ ∀ x, ∀ m ∈ 𝓜, AuxNs149 k' Z (c * (n ^ 2 + 1)) (c * (n ^ 2 + 1)) (aux_sym_2124 T (aux_sym_53 N x) m / ϑ)
lemma aux_sym_5600 (E : Ext) (h0 : auxDef_6) (h1 : AuxNs474) (aux_sym_9878 : aux_sym_5841) (aux_sym_10448 : aux_sym_6662.auxDef_1430) (dg : numberFieldFinrankFinsetDef_15) (g : ℕ) : AuxNs1460 (AuxNs3819 g) := by
  refine aux_sym_6662.aux_sym_6693 (aux_sym_6662.aux_lem_9112 (E.b.2.2.2.1 g) (aux_sym_10448 g)) fun M M0 ⟨⟨c₁, 𝒯, G⟩, aux_sym_10448⟩ => ⟨M0, fun r => ?_⟩
  have off := (E.b.2.2.2.2.1 g r M c₁ 𝒯 G).off
  have ne : ∀ T ∈ aux_sym_10858 g r, co M T ≠ 0 := fun T hT => ((off T hT).2 none).elim fun c hc => Function.ne_iff.2 ⟨_, hc⟩
  obtain ⟨e, he⟩ := aux_sym_9878 g
  obtain ⟨c, hc⟩ := dg g r M M0
  obtain ⟨C, hC⟩ := exists_nat_ge (complexDef_631 ![(1 : ℂ), 1 / 2])
  refine ⟨ne, e + c, C, fun T k aux_sym_8905 N n 𝓜 aux_sym_3759 hm => ?_⟩
  have := aux_sym_8905.2.1
  have := aux_sym_6662.aux_sym_1319 k
  obtain ⟨c₀, n0⟩ := (off T aux_sym_8905.1).2 none
  have one : aux_sym_638 (co M T) ((none, c₀), (none, c₀)) = 1 := div_self n0
  rw [(((E.b.2.1 g r).1 T aux_sym_8905.1).2.2.2 M (none, c₀)).2] at n0
  obtain ⟨k', fd, le, aux_sym_6987, z, aux_sym_6589⟩ := hc T k N 𝓜 aux_sym_3759 fun σ f => aux_sym_10448 r T k σ aux_sym_8905 f
  have a2 : aux_sym_9507 ![(1 : ℂ), 1 / 2] := (of_complex_lem_357 (k := k) h0 (Function.ne_iff.2 ⟨0, by simp⟩) fun i j =>
    div_mem (by fin_cases i <;> simp) (by fin_cases j <;> simp)).1
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := h1.2.2 _ _ _ _ a2 (of_complex_lem_357 h0 (ne T aux_sym_8905.1) aux_sym_8905.2.2.2).2
  refine ⟨k', _, inferInstance, _, _, n0, fd, le,
    aux_sym_6987.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))), z, aux_sym_7014, by rw [aux_sym_619]; linarith,
    fun x m h => ⟨aux_sym_6589 c₀ x m h, fun Γ _ ν t p => ?_⟩⟩
  have : Nonempty (Fin 2 × aux_sym_3063 g r M × aux_sym_3063 g r M) := ⟨0, (none, c₀), (none, c₀)⟩
  have b := (aux_le_lem_4264 ν _ 0).trans (he r M G.aux_sym_5190.2.1 M0 T aux_sym_8905.1 c₀ n0 N n x m aux_sym_3759 (hm m h) Γ ν t p)
  rw [aux_lem_21317] at b
  have l := Nat.mul_le_mul_right (n ^ 2 + 1) (Nat.le_add_right e c)
  exact b.trans (mul_le_mul' (pow_le_pow_right₀ p.1 l) (pow_le_pow_right₀
    (le_trans (by simp [one]) (aux_le_lem_4264 ν _ (0, (none, c₀), (none, c₀)))) l))

end aux_sym_2832.aux_sym_6397
