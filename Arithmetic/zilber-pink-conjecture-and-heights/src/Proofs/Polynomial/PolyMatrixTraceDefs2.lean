import Proofs.Matrix.MatrixSubmoduleSubgroupMem2
import Proofs.Matrix.MatrixDetTrace61
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.Complex.ComplexLe4
import Proofs.Scheme.SchemeNumberFieldMvpoly9

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.aux_sym_7646.N
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S AddSubgroup Kronecker
open aux_sym_9078 (aux_sym_6975 aux_sym_2941 AuxNs196 aux_sym_822 aux_sym_345 aux_sym_5458)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_7739 aux_sym_7858 aux_sym_8656 AuxNs4330 aux_sym_358 aux_sym_267 AuxNs3229 aux_decl_405)
open aux_sym_3620 (aux_sym_6058 E Le)
open aux_sym_4729 (aux_sym_4554)
open aux_sym_4729.B (aux_sym_3383 AuxNs643)

class AuxStruct245 (Ω : ℕ) (a : Type) [Fintype a] : Prop where
  le : Fintype.card a ≤ Ω
def aux_sym_1601 {a b : Type} (ν Ω : ℕ) (A : Matrix a b ℚ) : Prop := ∀ x y, aux_sym_4554 (E ν Ω) (A x y)
def aux_sym_5109 (ν Ω : ℕ) (P : ℕ → Prop) : Prop := ∀ M, 0 < M → (E ν Ω).factorial ∣ M → P M
variable {Ω ν ν' : ℕ} [aux_sym_8675 : Fact (aux_sym_6058 Ω)]
section
variable {a b c d : Type} {P Q : ℕ → Prop}
theorem aux_sym_5109.mono (h : aux_sym_5109 ν Ω P) (l : ν ≤ ν' := by omega) : aux_sym_5109 ν' Ω P := fun M o e =>
  h M o ((Nat.factorial_dvd_factorial (aux_sym_3620.aux_le_lem_9176 l Ω)).trans e)
theorem aux_sym_5109.ex (h : aux_sym_5109 ν Ω P) : ∃ M, 0 < M ∧ M ≤ E (ν + 1) Ω ∧ P M :=
  ⟨_, Nat.factorial_pos _, aux_sym_3620.aux_sym_302 aux_sym_8675.1 (Le.aux_lem_357 (.aux_decl_256 le_rfl)), h _ (Nat.factorial_pos _) dvd_rfl⟩
theorem aux_lem_16042 (h : aux_sym_5109 ν Ω P) (h' : aux_sym_5109 ν Ω Q) : aux_sym_5109 ν Ω fun M => P M ∧ Q M := fun M o e => ⟨h M o e, h' M o e⟩
theorem aux_lem_19853 (h : aux_sym_5109 ν Ω P) (i : ∀ M, 0 < M → P M → Q M) : aux_sym_5109 ν Ω Q := fun M o e => i M o (h M o e)
theorem aux_lem_13436 {P : a → ℕ → Prop} (h : ∀ i, aux_sym_5109 ν Ω (P i)) : aux_sym_5109 ν Ω fun M => ∀ i, P i M := fun M o e i => h i M o e
theorem aux_le_lem_115 : 2 ≤ E ν Ω := le_trans (by norm_num) (aux_sym_8675.1.E ν)
namespace aux_sym_1601
variable {A A' : Matrix a b ℚ} {q : ℚ}
theorem aux_sym_41 (h : aux_sym_1601 ν Ω A) : AuxNs643 0 (E ν Ω) A := fun x y => .aux_decl_256 (h x y) le_rfl
theorem mono (h : aux_sym_1601 ν Ω A) (l : ν ≤ ν' := by omega) : aux_sym_1601 ν' Ω A := fun x y => aux_sym_4729.B.aux_lem_31587 (h x y) (aux_sym_3620.aux_le_lem_9176 l Ω)
theorem aux_sym_79 (h : aux_sym_1601 ν Ω A) : aux_sym_1601 ν Ω Aᵀ := fun x y => h y x
theorem aux_sym_191 (h : aux_sym_1601 ν Ω A) : aux_sym_1601 ν Ω (-A) := fun x y => (h.aux_sym_41 x y).aux_sym_191.aux_sym_249 (aux_sym_8675.1.E ν)
theorem aux_sym_256 : aux_sym_1601 ν Ω (0 : Matrix a b ℚ) := fun _ _ => ⟨by simp, one_le_two.trans aux_le_lem_115⟩
theorem aux_sym_62 [DecidableEq a] : aux_sym_1601 ν Ω (1 : Matrix a a ℚ) := fun x y => (AuxNs643.aux_sym_62 (j := 0) x y).aux_sym_249 (aux_sym_8675.1.E ν)
theorem add (h : aux_sym_1601 ν Ω A) (h' : aux_sym_1601 ν Ω A') : aux_sym_1601 (ν + 1) Ω (A + A') := fun x y => (h.aux_sym_41.add h'.aux_sym_41 x y).aux_sym_302 aux_sym_8675.1
theorem aux_sym_60 (h : aux_sym_1601 ν Ω A) (h' : aux_sym_1601 ν Ω A') : aux_sym_1601 (ν + 1) Ω (A - A') := fun x y => (h.aux_sym_41.aux_sym_60 h'.aux_sym_41 x y).aux_sym_302 aux_sym_8675.1
theorem smul (h : aux_sym_4554 (E ν Ω) q) (h' : aux_sym_1601 ν Ω A) : aux_sym_1601 (ν + 1) Ω (q • A) := fun x y => (AuxNs643.smul (.aux_decl_256 h le_rfl) h'.aux_sym_41 x y).aux_sym_302 aux_sym_8675.1
theorem aux_sym_6806 {C : Matrix c d ℚ} (h : aux_sym_1601 ν Ω A) (h' : aux_sym_1601 ν Ω C) : aux_sym_1601 (ν + 1) Ω (A ⊗ₖ C) := fun x y =>
  ((h.aux_sym_41 x.1 y.1).mul (h'.aux_sym_41 x.2 y.2)).aux_sym_302 aux_sym_8675.1
theorem aux_sym_7739 {B : Matrix a d ℚ} {C : Matrix c b ℚ} {Y : Matrix c d ℚ} (h : aux_sym_1601 ν Ω A) (h' : aux_sym_1601 ν Ω B) (k : aux_sym_1601 ν Ω C) (k' : aux_sym_1601 ν Ω Y) :
    aux_sym_1601 ν Ω (fromBlocks A B C Y) := by
  rintro (i | i) (j | j)
  exacts [h i j, h' i j, k i j, k' i j]
theorem aux_sym_6674 {C : Matrix c b ℚ} (h : aux_sym_1601 ν Ω A) (k : aux_sym_1601 ν Ω C) : aux_sym_1601 ν Ω (fromRows A C) := by
  rintro (i | i)
  exacts [h i, k i]
theorem aux_sym_8643 {g : ℕ} : aux_sym_1601 ν Ω (-J (Fin g) ℚ) := aux_sym_191 (aux_sym_7739 aux_sym_256 aux_sym_62.aux_sym_191 aux_sym_62 aux_sym_256)
variable [Fintype b] [AuxStruct245 Ω b]
theorem aux_sym_139 [DecidableEq b] (h : ∀ k i, aux_sym_4554 (E ν Ω) ((A *ᵥ Pi.single k 1) i)) : aux_sym_1601 ν Ω A := fun i k => by
  have := h k i
  rwa [mulVec_single_one] at this
theorem mul {C : Matrix b c ℚ} (h : aux_sym_1601 ν Ω A) (h' : aux_sym_1601 ν Ω C) : aux_sym_1601 (ν + 1) Ω (A * C) := fun x y =>
  (AuxNs643.mul (aux_sym_8675.1.E ν) (aux_sym_3620.aux_sym_8093 ν AuxStruct245.le) h.aux_sym_41 h'.aux_sym_41 x y).aux_sym_302 aux_sym_8675.1
theorem aux_sym_39 {f : b → Matrix a c ℚ} (h : ∀ i, aux_sym_1601 ν Ω (f i)) : aux_sym_1601 (ν + 1) Ω (∑ i, f i) := fun x y =>
  (AuxNs643.aux_sym_39 (aux_sym_8675.1.E ν) (aux_sym_3620.aux_sym_8093 ν AuxStruct245.le) (fun i => (h i).aux_sym_41) x y).aux_sym_302 aux_sym_8675.1
theorem aux_sym_752 {C : Matrix b b ℚ} (h : aux_sym_1601 ν Ω C) : aux_sym_4554 (E (ν + 1) Ω) C.trace :=
  (aux_sym_3383.aux_sym_39 (aux_sym_8675.1.E ν) (.aux_decl_256 (aux_sym_3620.aux_sym_8093 ν AuxStruct245.le)) fun i => h.aux_sym_41 i i).aux_sym_302 aux_sym_8675.1
theorem aux_decl_130 [DecidableEq b] {C : Matrix b b ℚ} (h : aux_sym_1601 ν Ω C) : aux_sym_1601 (ν + 1) Ω C⁻¹ := fun x y =>
  (aux_sym_4729.B.AuxNs3076.aux_lem_736 (aux_sym_8675.1.E ν) (aux_sym_3620.aux_sym_8093 ν AuxStruct245.le) h.aux_sym_41 x y).aux_sym_302 aux_sym_8675.1
theorem aux_decl_248 [Fintype a] [AuxStruct245 Ω a] (h : aux_sym_1601 ν Ω A) : ∃ C : Matrix b a ℚ, A * C * A = A ∧ aux_sym_1601 (ν + 1) Ω C :=
  aux_sym_4729.B.AuxNs3076.aux_sym_378 a b _ A (aux_sym_8675.1.E ν) (aux_sym_3620.aux_sym_8093 ν AuxStruct245.le) (aux_sym_3620.aux_sym_8093 ν AuxStruct245.le) h
end aux_sym_1601
variable [Fintype a] [Fintype b] [Fintype c] [Fintype d]
theorem of_matrix_lem_43 {f : Matrix a b ℚ → Matrix c d ℚ} (l : IsLinearMap ℚ f) {N : ℕ} (hN : 0 < N) (n : N ≤ E ν Ω)
    (s : ∀ X, (∀ ν, aux_sym_1601 ν Ω X) → aux_sym_1601 ν Ω (f X)) : aux_sym_5109 (ν + 1) Ω fun M => ∀ X, AuxStruct101 M X → AuxStruct101 N (f X) := by
  classical
  refine aux_lem_19853 (aux_lem_13436 (P := fun (p : (a × b) × c × d) M => (M : ℚ) * f (single p.1.1 p.1.2 1) p.2.1 p.2.2 ∈ zmultiples (N : ℚ)) fun p M _ o => ?_)
    fun M _ h X x i j => ?_
  · have u := (s (single p.1.1 p.1.2 1) (fun ν x y => (aux_sym_3383.aux_lem_591 (j := 0) _ aux_sym_3383.aux_sym_62).aux_sym_249 (aux_sym_8675.1.E ν)) p.2.1 p.2.2).2
    generalize f (single p.1.1 p.1.2 1) p.2.1 p.2.2 = t at u
    obtain ⟨k, rfl⟩ := (Nat.dvd_factorial (Nat.mul_pos t.den_pos hN) (aux_sym_3620.aux_sym_302 aux_sym_8675.1 (.mul (.aux_decl_256 u) (.aux_decl_256 n)))).trans o
    exact ⟨k * t.num, by simp only [zsmul_eq_mul]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  · rw [show f X = ∑ p, ∑ p', X p p' • f (single p p' 1) by
      conv_lhs => rw [matrix_eq_sum_single X, ← l.mk'_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun p' _ => ?_)
      rw [l.mk'_apply, ← l.map_smul, smul_single, smul_eq_mul, mul_one]]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine sum_mem fun p _ => sum_mem fun p' _ => ?_
    obtain ⟨k, e⟩ := x p p'
    rw [← e, smul_mul_assoc]
    exact zsmul_mem (h ((p, p'), i, j)) k
variable [DecidableEq a] [DecidableEq b] [AuxStruct245 Ω a]
theorem matrix_eq_lem_90 {K e : Matrix a a ℚ} (aux_sym_9204 : aux_sym_1601 ν Ω K) (aux_sym_3644 : aux_sym_1601 ν Ω e) : aux_sym_5109 (ν + 9) Ω fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ), g * g' = 1 → AuxStruct101 M (g - 1) → AuxStruct101 1 g' →
    gᵀ * K * g = K → (aux_sym_3042 ℝ K * θ').PosDef → aux_sym_3042 ℝ e * θ = θ * aux_sym_3042 ℝ e → aux_sym_3042 ℝ e * θ' = θ' * aux_sym_3042 ℝ e → aux_sym_3042 ℝ g * θ = θ' * aux_sym_3042 ℝ g →
      g * e = e * g := by
  obtain ⟨k, hk, kl⟩ : ∃ k : ℕ, 4 * (K⁻¹ * eᵀ * K * e).trace < k ∧ k + 1 ≤ E (ν + 6) Ω := ⟨4 * E (ν + 5) Ω + 1, by
    have := (le_abs_self _).trans (aux_sym_4729.B.aux_le_lem_797 (aux_sym_1601.aux_sym_752 (ν := ν + 4) (((aux_sym_9204.aux_decl_130.mul aux_sym_3644.aux_sym_79.mono).mul aux_sym_9204.mono).mul aux_sym_3644.mono)))
    push_cast; linarith, aux_sym_3620.aux_sym_302 aux_sym_8675.1 (.add (.add (.mul .aux_sym_373 (.aux_decl_256 le_rfl)) .aux_sym_373) .aux_sym_373)⟩
  obtain ⟨N, hN, aux_sym_7762, l⟩ := aux_sym_5109.ex (of_matrix_lem_43 (f := fun X => K⁻¹ * Xᵀ * K) ⟨by simp [mul_add, add_mul], by simp⟩ k.succ_pos kl
    fun X x => (aux_sym_9204.aux_decl_130.mono.mul (x _).aux_sym_79).mul aux_sym_9204.mono)
  refine aux_lem_19853 (of_matrix_lem_43 (f := fun X => X * e - e * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ hN aux_sym_7762
    fun X x => ((x _).mul aux_sym_3644.mono).aux_sym_60 (aux_sym_3644.mono.mul (x _)))
    fun M _ h g g' θ θ' i m m' s p c c' t => ?_
  have i' := mul_eq_one_comm.1 i
  have d : AuxStruct101 N (g * e * g' - e) := by
    convert (h _ m).aux_sym_1372 m' using 1
    linear_combination (norm := noncomm_ring) e * i
  have iR : aux_sym_3042 ℝ g * aux_sym_3042 ℝ g' = 1 := by rw [← eq_of_matrix_lem_643, i, aux_eq_lem_9661]
  have x : aux_sym_3042 ℝ (g * e * g') * θ' = θ' * aux_sym_3042 ℝ (g * e * g') := by
    have := mul_eq_one_comm.1 iR
    rw [eq_of_matrix_lem_643, eq_of_matrix_lem_643, ← mul_assoc, ← mul_assoc, ← t, mul_assoc _ θ, ← c, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [← mul_one θ', ← iR, ← mul_assoc θ', ← t, ← mul_assoc (aux_sym_3042 ℝ g'), ← mul_assoc (aux_sym_3042 ℝ g'), this, one_mul]
  have aux_sym_2730 : g' * K⁻¹ * g'ᵀ = K⁻¹ := (inv_eq_left_inv (by
    conv_lhs => enter [2]; rw [← s]
    rw [mul_assoc, ← mul_assoc g'ᵀ, ← mul_assoc g'ᵀ, ← transpose_mul, i, transpose_one, one_mul, mul_assoc, ← mul_assoc K⁻¹, aux_sym_8819 p,
      one_mul, i'])).symm
  have n : (K⁻¹ * (g * e * g')ᵀ * K * (g * e * g')).trace = (K⁻¹ * eᵀ * K * e).trace := by
    rw [← mul_assoc, trace_mul_comm]
    congr 1
    conv_rhs => rw [← aux_sym_2730]; enter [1, 2]; rw [← s]
    simp only [transpose_mul, mul_assoc]
  generalize hx : g * e * g' = y at d x n
  have n1 := aux_sym_2804 (x := y + e) p (by rw [show aux_sym_3042 ℝ (y + e) = aux_sym_3042 ℝ y + aux_sym_3042 ℝ e from Matrix.ext fun _ _ => Rat.cast_add _ _, add_mul, mul_add, x, c'])
  rcases aux_sym_2804 (x := y - e) p (by rw [show aux_sym_3042 ℝ (y - e) = aux_sym_3042 ℝ y - aux_sym_3042 ℝ e from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mul, mul_sub, x, c'])
    with z | z
  · rw [← mul_one (g * e), ← i', ← mul_assoc, hx, sub_eq_zero.1 z]
  obtain ⟨j, hj⟩ : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ∈ zmultiples (k.succ : ℚ) := sum_mem fun i _ => (l _ d).aux_sym_1372 d.aux_sym_62 i i
  have aux_sym_6544 : 0 ≤ (K⁻¹ * (y + e)ᵀ * K * (y + e)).trace := n1.elim (fun z => by simp [z]) le_of_lt
  have aux_sym_1186 : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ≤ 4 * (K⁻¹ * eᵀ * K * e).trace := by
    simp only [transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub] at aux_sym_6544 ⊢
    linarith
  rw [← hj] at z aux_sym_1186
  simp only [zsmul_eq_mul, Nat.cast_succ] at z aux_sym_1186
  have aux_sym_5270 : (0 : ℚ) < k + 1 := by positivity
  have : (1 : ℚ) ≤ j := by exact_mod_cast (show (0 : ℤ) < j by exact_mod_cast (mul_pos_iff_of_pos_right aux_sym_5270).1 z)
  nlinarith
theorem matrix_eq_lem_113 [AuxStruct245 Ω b] {K : Matrix a a ℚ} (hK : Kᵀ = K) {A : Matrix a b ℚ} (aux_sym_9204 : aux_sym_1601 ν Ω K) (aux_sym_10768 : aux_sym_1601 ν Ω A) :
    aux_sym_5109 (ν + 17) Ω fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ) (t t' : Matrix b b ℝ),
    g * g' = 1 → AuxStruct101 M (g - 1) → AuxStruct101 1 g' → gᵀ * K * g = K → (aux_sym_3042 ℝ K * θ).PosDef → (aux_sym_3042 ℝ K * θ').PosDef → θ * aux_sym_3042 ℝ A = aux_sym_3042 ℝ A * t →
      θ' * aux_sym_3042 ℝ A = aux_sym_3042 ℝ A * t' → aux_sym_3042 ℝ g * θ = θ' * aux_sym_3042 ℝ g → ∃ h : Matrix b b ℚ, g * A = A * h := by
  obtain ⟨C, aux_sym_8766, aux_sym_10798, hC⟩ : ∃ C : Matrix b b ℚ, Cᵀ = C ∧ aux_sym_1601 (ν + 5) Ω C ∧ Aᵀ * K * A * C * (Aᵀ * K * A) = Aᵀ * K * A := by
    obtain ⟨C, h, z⟩ := ((aux_sym_10768.aux_sym_79.mul aux_sym_9204).mul aux_sym_10768.mono).aux_decl_248
    have s : (Aᵀ * K * A)ᵀ = Aᵀ * K * A := by simp [transpose_mul, hK, Matrix.mul_assoc]
    have h' := congrArg transpose h
    rw [transpose_mul, s, transpose_mul, s, ← mul_assoc] at h'
    refine ⟨(2 : ℚ)⁻¹ • (C + Cᵀ), by simp [add_comm], .smul (aux_sym_4729.B.AuxNs3076.aux_lem_7544 ⟨aux_le_lem_115, one_le_two.trans aux_le_lem_115⟩) (z.add z.aux_sym_79), ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h', ← two_smul ℚ, smul_smul]; simp
  have key : ∀ (θ : Matrix a a ℝ) (t : Matrix b b ℝ), (aux_sym_3042 ℝ K * θ).PosDef → θ * aux_sym_3042 ℝ A = aux_sym_3042 ℝ A * t → A * C * Aᵀ * K * A = A ∧
      aux_sym_3042 ℝ (A * C * Aᵀ * K) * θ = θ * aux_sym_3042 ℝ (A * C * Aᵀ * K) := fun θ t p h => by
    have k : aux_sym_3042 ℝ K⁻¹ * aux_sym_3042 ℝ K = 1 := by rw [← eq_of_matrix_lem_643, aux_sym_8819 p, aux_eq_lem_9661]
    have hC := congrArg (aux_sym_3042 ℝ) hC
    have hK := congrArg (aux_sym_3042 ℝ) hK
    have aux_sym_8766 := congrArg (aux_sym_3042 ℝ) aux_sym_8766
    suffices aux_sym_3042 ℝ (A * C * Aᵀ * K * A) = aux_sym_3042 ℝ A ∧ _ from ⟨eq_of_matrix_lem_194 this.1, this.2⟩
    simp only [eq_of_matrix_lem_643, eq_of_matrix_lem_739] at *
    generalize aux_sym_3042 ℝ K = K, aux_sym_3042 ℝ A = A, aux_sym_3042 ℝ C = C, aux_sym_3042 ℝ K⁻¹ = K' at *
    have e1 : A * C * Aᵀ * K * A = A := sub_eq_zero.1 (aux_eq_lem_4159 fun v => by
      by_contra z
      have := p.dotProduct_mulVec_pos (by simpa using z)
      have z0 : (A * C * Aᵀ * K * A - A)ᵀ * K * A = 0 := by
        simpa [transpose_mul, hK, aux_sym_8766, Matrix.mul_assoc, Matrix.sub_mul, sub_eq_zero] using hC
      rw [star_trivial, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, show K * θ * (A * C * Aᵀ * K * A - A) =
        K * A * (t * (C * Aᵀ * K * A - 1)) by simp [Matrix.mul_sub, Matrix.mul_assoc, h, ← Matrix.mul_assoc θ A], ← Matrix.mul_assoc,
        ← Matrix.mul_assoc _ K, z0] at this
      simp at this)
    refine ⟨e1, ?_⟩
    have e2 : θ * (A * C * Aᵀ * K) = A * C * Aᵀ * K * θ * (A * C * Aᵀ * K) := by
      simp only [← Matrix.mul_assoc] at e1 ⊢
      rw [Matrix.mul_assoc _ θ A, h, ← Matrix.mul_assoc _ A t, e1]
    have aux_sym_7858 := congrArg transpose (congrArg (K * ·) e2)
    have s := eq_of_matrix_lem_578 p
    simp only [transpose_mul, hK, aux_sym_8766, transpose_transpose, Matrix.mul_assoc] at aux_sym_7858 s e2 ⊢
    rw [← Matrix.mul_assoc θᵀ, s, Matrix.mul_assoc, ← e2] at aux_sym_7858
    simpa only [← Matrix.mul_assoc, k, Matrix.one_mul] using congrArg (K' * ·) aux_sym_7858
  refine aux_lem_19853 (matrix_eq_lem_90 aux_sym_9204.mono (((aux_sym_10768.mono.mul aux_sym_10798).mul aux_sym_10768.aux_sym_79.mono).mul aux_sym_9204.mono))
    fun M _ h g g' θ θ' t t' i m m' s p p' c c' w => ⟨C * Aᵀ * K * g * A, ?_⟩
  have := congrArg (· * A) (h g g' θ θ' i m m' s p' (key _ _ p c).2 (key _ _ p' c').2 w)
  simp only [Matrix.mul_assoc g, (key _ _ p c).1] at this
  simpa only [Matrix.mul_assoc] using this
end
variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ μ μ' : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)
structure aux_sym_10453 (Ω : ℕ) : Prop where
  ρ : ∀ i ν, aux_sym_1601 ν Ω (e.ρ (Pi.single i 1))
  α : ∀ ν, aux_sym_1601 ν Ω e.α
  w : ∀ ν, aux_sym_1601 ν Ω (of fun i (_ : Unit) => D.w i)
  c : ∀ i, aux_sym_1601 0 Ω ((D.L.c i).map (Int.cast : ℤ → ℚ))
  k : aux_sym_1601 2 Ω (aux_sym_9261 B.D.L ℚ)
theorem sum_eq_lem_186 (v : aux_sym_3583 n ℚ) : e.ρ v = ∑ i, v i • e.ρ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul]
variable {e}
theorem aux_lem_12892 {x} (h : aux_sym_1601 ν Ω (e.ρ x)) : aux_sym_1601 ν Ω (aux_decl_77 e x) ∧ aux_sym_1601 ν Ω (aux_sym_2167 e x) ∧ aux_sym_1601 ν Ω (aux_sym_6886 e x) :=
  ⟨fun i j => h (Sum.map (Fin.castAdd r) (Fin.castAdd r) i) (Sum.map (Fin.castAdd r) (Fin.castAdd r) j),
    fun i j => h (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inr (.inr j))), fun i j => h (aux_sym_7858 g r (.inr (.inl i))) (aux_sym_7858 g r (.inr (.inr j)))⟩
variable [AuxStruct245 Ω (Fin n)] [AuxStruct245 Ω (Fin B.D.n)] [AuxStruct245 Ω (Fin r)] [AuxStruct245 Ω (aux_sym_6975 g)] [AuxStruct245 Ω (aux_sym_6975 (g + r))] [AuxStruct245 Ω (Fin r × Fin n)]
  [AuxStruct245 Ω (aux_sym_6975 g × aux_sym_6975 g ⊕ Fin B.D.n)] [AuxStruct245 Ω (aux_sym_6975 (g + r) × aux_sym_6975 (g + r) ⊕ Fin B.D.n)] (ζ : aux_sym_10453 e Ω)
include ζ
theorem aux_sym_10453.rw {X : aux_sym_5046 n ℚ} (h : aux_sym_1601 ν Ω X) : aux_sym_1601 (ν + 3) Ω (e.ρ (X *ᵥ D.w)) := by
  rw [sum_eq_lem_186]; exact .aux_sym_39 fun i => .smul (h.mul (ζ.w _) i ()) (ζ.ρ i _)
theorem aux_sym_10453.aux_decl_224 (j ν) : aux_sym_1601 ν Ω (aux_decl_224 e j) := .aux_sym_139 fun k i => by rw [aux_lem_8259]; exact (aux_lem_12892 (ζ.ρ k ν)).2.1 i j
theorem aux_sym_10453.aux_decl_362 : aux_sym_1601 2 Ω (AuxNs76 e) := .aux_sym_139 fun k i => by
  rw [aux_eq_lem_10049, ← neg_neg (J _ ℚ)]; exact (aux_lem_12892 (ζ.ρ k 1)).1.mul aux_sym_1601.aux_sym_8643.aux_sym_191 i.2 i.1
theorem aux_sym_10453.aux_decl_233 : aux_sym_1601 4 Ω (aux_sym_918 D ℚ) := by
  have w : aux_sym_1601 2 Ω (W D ℚ) := .aux_sym_39 fun i => .smul (ζ.w 0 i ()) (ζ.c i)
  rw [aux_sym_918, ← one_add_one_eq_two]
  exact w.mono.mul ((aux_sym_1601.aux_sym_62.add .aux_sym_62).aux_sym_60 w)
theorem aux_eq_lem_339 : aux_sym_5109 6 Ω fun M => ∀ β β' δ γ, AuxNs297 e β δ γ → β * β' = 1 → AuxStruct101 M (β - 1) → AuxStruct101 2⁻¹ β' → AuxStruct101 M (δ - 1) → AuxStruct101 1 γ := by
  obtain ⟨l, hl, sl⟩ := (aux_sym_1601.aux_sym_6674 (A := of fun (p : aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) i => e.ρ (Pi.single i 1) p.1 p.2)
    (fun p i => ζ.ρ i 0 p.1 p.2) (ζ.α 0)).aux_decl_248
  generalize hA : fromRows _ e.α = A at hl
  have c : ∀ v, A *ᵥ v = Sum.elim (fun p => e.ρ v p.1 p.2) (e.α *ᵥ v) := fun v => by
    rw [← hA, fromRows_mulVec, sum_eq_lem_186 e v]
    congr 1
    exact funext fun p => by simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]
  have aux_sym_7635 : l * A = 1 := aux_eq_lem_4159 fun v => by
    have : A *ᵥ (l * A) *ᵥ v = A *ᵥ v := by rw [mulVec_mulVec, ← Matrix.mul_assoc, hl]
    rw [c, c] at this
    rw [one_mulVec]
    exact inj e (Matrix.ext fun i j => congrFun this (.inl (i, j))) (funext fun i => congrFun this (.inr i))
  obtain ⟨N, hN, aux_sym_7762, h1⟩ := (of_matrix_lem_43 (ν := 2) (f := fun X : Matrix _ (Fin n) ℚ => l * X) ⟨Matrix.mul_add l, by simp⟩ one_pos
    (one_le_two.trans aux_le_lem_115) fun X x => sl.mul (x _)).ex
  refine aux_lem_19853 (aux_lem_16042 (of_matrix_lem_43 (f := fun X : aux_sym_5046 B.D.n ℚ => X * e.α) ⟨by simp [Matrix.add_mul], by simp⟩ hN (aux_sym_3620.up aux_sym_7762)
    fun X x => (x _).mul (ζ.α _)) (aux_lem_13436 fun k => of_matrix_lem_43
      (f := fun X => X * e.ρ (Pi.single k 1) - e.ρ (Pi.single k 1) * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ (Nat.mul_pos hN two_pos)
        (aux_sym_3620.aux_sym_302 aux_sym_8675.1 (.mul (.aux_decl_256 aux_sym_7762) .aux_sym_373)) fun X x => ((x _).mul (ζ.ρ k _)).aux_sym_60 ((ζ.ρ k _).mul (x _)))) ?_
  rintro M - ⟨h2, h3⟩ β β' δ γ h i p p' q
  suffices AuxStruct101 (1 : ℕ) (γ - 1) by simpa using this.aux_sym_62.add aux_lem_851
  rw [show γ - 1 = l * (A * (γ - 1)) by rw [← Matrix.mul_assoc, aux_sym_7635, Matrix.one_mul]]
  refine h1 _ fun o k => ?_
  have c1 : ∀ v, e.ρ ((γ - 1) *ᵥ v) = ((β - 1) * e.ρ v - e.ρ v * (β - 1)) * β' := fun v => by
    rw [show (β - 1) * e.ρ v - e.ρ v * (β - 1) = (e.ρ (γ *ᵥ v) - e.ρ v) * β by rw [sub_mul (e.ρ _), h.2]; noncomm_ring, mul_assoc, i, mul_one,
      sub_mulVec, one_mulVec, map_sub]
  rw [show (A * (γ - 1) : Matrix _ (Fin n) ℚ) o k = (A *ᵥ (γ - 1) *ᵥ Pi.single k 1) o by rw [mulVec_single_one]; rfl, c, c1, mulVec_mulVec,
    show e.α * (γ - 1) = (δ - 1) * e.α by rw [Matrix.mul_sub, Matrix.sub_mul, h.1]; simp, mulVec_single_one]
  rcases o with o | o
  exacts [((h3 k _ p).mul p').mono 1 (by simp) o.1 o.2, h2 _ q o k]
variable (a : AuxStruct182) (h₀ : μ₀ ∈ aux_sym_8060 D)
include a
theorem aux_decl_600 : ∃ F, AuxNs5709 e F ∧ ∀ j, aux_sym_1601 5 Ω (F j) := by
  obtain ⟨F, hF⟩ := aux_decl_695 e a
  obtain ⟨C, h, s⟩ := aux_sym_1601.aux_decl_248 (A := of fun i (p : Fin r × Fin n) => aux_decl_224 e p.1 i p.2) fun i p => ζ.aux_decl_224 p.1 3 i p.2
  have m : ∀ X : Matrix (Fin r × Fin n) (aux_sym_6975 g) ℚ, (of fun i (p : Fin r × Fin n) => aux_decl_224 e p.1 i p.2) * X = ∑ j, aux_decl_224 e j * of fun k i => X (j, k) i :=
    fun X => by ext; simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have h1 := (m (of fun p i => F p.1 p.2 i)).trans hF.1
  have h2 := h1
  rw [← h, Matrix.mul_assoc, h1, Matrix.mul_one, m] at h2
  refine ⟨F, hF, fun j => ?_⟩
  rw [← Matrix.mul_one (F j), ← h2, Matrix.mul_sum, Finset.sum_eq_single j (fun k _ o => by
    rw [← Matrix.mul_assoc, hF.2.2, if_neg o.symm, Matrix.zero_mul]) (by simp), ← Matrix.mul_assoc, hF.2.2, if_pos rfl]
  exact ζ.aux_decl_233.mul fun k i => s _ _
include h₀
theorem linear_map_eq_lem_36 : aux_sym_5109 19 Ω fun M => ∀ μ ∈ aux_sym_94 D μ₀, ∀ μ' ∈ aux_sym_94 D μ₀, ∀ (γ : aux_sym_5458 g) δ, aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ → aux_sym_9078.AuxNs1940 M γ.1 1 → aux_sym_2711 M δ.1 1 →
    aux_sym_3042 ℝ (aux_sym_345 γ.1) * aux_sym_822 (aux_sym_358 (e.σ μ).1) = aux_sym_822 (aux_sym_358 (e.σ μ').1) * aux_sym_3042 ℝ (aux_sym_345 γ.1) → (e.σ μ').2 = aux_sym_47 δ (e.σ μ).2 → ∀ x,
      (∃ y, aux_decl_77 e y = aux_sym_345 γ.1 * aux_decl_77 e x * (aux_sym_345 γ.1)⁻¹ ∧ e.α *ᵥ y = aux_sym_5088 δ *ᵥ e.α *ᵥ x) ∧ aux_sym_345 γ.1 * aux_sym_2167 e x ∈ LinearMap.range (aux_sym_2167 e) := by
  obtain ⟨F, hF, sF⟩ := aux_decl_600 ζ a
  refine aux_lem_19853 (aux_lem_16042 (matrix_eq_lem_113 (K := fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-aux_sym_9261 B.D.L ℚ)) ?_
    (.aux_sym_7739 (aux_sym_1601.aux_sym_8643.aux_sym_6806 .aux_sym_8643) .aux_sym_256 .aux_sym_256 ζ.k.aux_sym_191) (ζ.aux_decl_362.aux_sym_6674 (ζ.α 2)))
    (aux_lem_13436 fun i => aux_lem_13436 fun j => matrix_eq_lem_90 (ν := 10) .aux_sym_8643 ((ζ.aux_decl_224 i _).mul (sF j).mono))) ?_
  · rw [fromBlocks_transpose, ← kroneckerMap_transpose, transpose_neg, transpose_neg, aux_eq_lem_13520, J_transpose]
    ext (i | i) (j | j) <;> simp
  rintro M - ⟨h, h'⟩ μ m μ' m' γ δ d p q c y x
  have s := ((a.G.f.fld_1768 g).2.1 γ).1
  have s' : (aux_sym_345 γ.1)ᵀ * -J (Fin g) ℚ * aux_sym_345 γ.1 = -J (Fin g) ℚ := by rw [mul_neg, neg_mul, SymplecticGroup.mem_iff'.1 s]
  have p : AuxStruct101 M (aux_sym_345 γ.1 - 1) := of_matrix_lem_380 p
  constructor
  · obtain ⟨u, hu⟩ := h (fromBlocks (aux_sym_345 γ.1 ⊗ₖ aux_sym_345 γ.1) 0 0 (aux_sym_5088 δ)) (fromBlocks (aux_sym_345 γ⁻¹.1 ⊗ₖ aux_sym_345 γ⁻¹.1) 0 0 (aux_sym_5088 δ⁻¹)) _ _ _ _
      (by simp [fromBlocks_multiply, ← mul_kronecker_mul, (aux_eq_lem_13438 γ).1, (aux_lem_692 δ).1, -SymplecticGroup.coe_inv]) (of_matrix_lem_196 p (aux_lem_29562 _) (of_matrix_lem_380 q))
      (.aux_sym_7739 (((aux_lem_29562 _).aux_sym_6806 (aux_lem_29562 _)).mono 1 (by simp)) matrix_lem_98 matrix_lem_98 (aux_lem_29562 _))
      (by simp only [fromBlocks_transpose, ← kroneckerMap_transpose, fromBlocks_multiply, ← mul_kronecker_mul, s', transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [mul_neg, neg_mul, (aux_sym_10627 d).aux_sym_9261 (aux_lem_692 δ).1])
      (aux_eq_lem_12611 e a h₀ m rfl).1 (aux_eq_lem_12611 e a h₀ m' rfl).1 (aux_eq_lem_12611 e a h₀ m rfl).2 (aux_eq_lem_12611 e a h₀ m' rfl).2 (by
        simp only [eq_of_matrix_lem_503, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, c]
        rw [y, aux_sym_47, ← aux_eq_lem_12438, (aux_sym_1714.1 (aux_sym_10627 d)).aux_sym_2332 (g' := aux_sym_3042 ℝ (aux_sym_5088 δ⁻¹)) (by rw [← eq_of_matrix_lem_643, (aux_lem_692 δ).1, aux_eq_lem_9661]), mul_assoc, ← eq_of_matrix_lem_643,
          (aux_lem_692 δ).2, aux_eq_lem_9661, mul_one])
    rw [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hu
    simp only [Matrix.zero_mul, add_zero, zero_add] at hu
    refine ⟨u *ᵥ x, ?_, by rw [mulVec_mulVec, ← hu.2, mulVec_mulVec]⟩
    have := congrArg (· *ᵥ x) hu.1
    simp only [← mulVec_mulVec, aux_eq_lem_10049, kronecker_mulVec_vec, vec_inj] at this
    rw [SymplecticGroup.inv_eq_symplectic_inv _ s]
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ + aux_decl_77 e (u *ᵥ x) * J_squared (Fin g) ℚ
  · obtain ⟨u, hu⟩ := (hF.aux_sym_5505 a).2 fun i j => h' i j _ _ _ _ (aux_eq_lem_13438 γ).1 p (aux_lem_29562 _) s' (aux_lem_11738 e a m') (hF.aux_eq_lem_9485 a h₀ m i j) (hF.aux_eq_lem_9485 a h₀ m' i j) c
    exact ⟨u *ᵥ x, ((aux_sym_9434 e).2 fun j => by rw [mulVec_mulVec, hu, mulVec_mulVec]).symm⟩
theorem aux_eq_lem_5679 : aux_sym_5109 19 Ω fun M => ∀ μ ∈ aux_sym_94 D μ₀, ∀ μ' ∈ aux_sym_94 D μ₀, ∀ (β : aux_sym_5458 (g + r)) δ, AuxNs3229 β → aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ →
    aux_sym_9078.AuxNs1940 M (aux_sym_2832.aux_sym_8626 β.1) 1 → (∀ i j, (M : ℤ) ∣ β.1 (aux_sym_7858 g r (.inl i)) (.inr (Fin.natAdd g j))) → aux_sym_2711 M δ.1 1 →
      e.σ μ' = (aux_sym_9078.aux_sym_47 β.1 (e.σ μ).1, aux_sym_47 δ (e.σ μ).2) → ∃ γ, AuxStruct101 1 γ ∧ AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) γ := by
  refine aux_lem_19853 (aux_lem_16042 (aux_lem_16042 (linear_map_eq_lem_36 ζ a h₀) (aux_eq_lem_339 ζ).mono) (Q := (2 ∣ ·)) fun _ _ => (Nat.dvd_factorial two_pos aux_le_lem_115).trans) ?_
  rintro M - ⟨⟨h, h'⟩, k, hk⟩ μ m μ' m' β δ p d c1 c2 aux_sym_10146 w
  obtain ⟨-, γ, b, c, e1, e2⟩ := (a.l.fld_164 g r).2.2.1 β p
  have s := ((a.G.f.fld_1768 g).2.1 γ).1
  have hb : AuxStruct101 M (b.map (Int.cast : ℤ → ℚ)) := by
    rw [← (congrArg (aux_decl_724 _ _) e2).trans (aux_eq_lem_13456 ..)]
    exact of_matrix_lem_385 (Z := β.1.submatrix _ _) c2
  have hc := aux_lem_29562 c
  generalize b.map (Int.cast : ℤ → ℚ) = b, c.map (Int.cast : ℤ → ℚ) = c at e2 hb hc
  have key := fun (φ : ℂ →ₗ[ℚ] ℚ) t A v S (u : e.ρ (φ ∘ ((2 * I) • μ)) = aux_sym_241 t A v S) (i : aux_sym_2941 A) => aux_decl_453 e a (x := φ ∘ ((2 * I) • μ'))
    ((IsUnit.of_mul_eq_one _ (e2 ▸ (aux_eq_lem_13438 β).1)).mul_right_cancel (.trans (by
      have := congrArg (Matrix.map · φ) (complex_eq_lem_311 a p (aux_sym_653 e m).1.1).2
      simp only [aux_eq_lem_4021, aux_sym_6485, show aux_sym_9078.aux_sym_47 β.1 (e.σ μ).1 = _ from (congrArg Prod.fst w).symm, (aux_sym_653 e m).2.2, (aux_sym_653 e m').2.2, eq_of_matrix_linear_map_lem_5] at this
      rwa [← e2, ← u]) (aux_sym_4629 a s b ((2 : ℚ)⁻¹ • c) t v S i)))
  replace h := h μ m μ' m' γ δ d (e1 ▸ c1) aux_sym_10146 (of_linear_map_lem_17 fun φ => by
    rw [aux_eq_lem_4021, aux_sym_6485, eq_of_linear_map_lem_11 e a m, eq_of_linear_map_lem_11 e a m', show aux_decl_77 e (φ ∘ aux_sym_10170 μ') = _ from (key (φ ∘ₗ reLm.restrictScalars ℚ) _ _ _ _ (aux_sym_198 e a h₀ _)
      (aux_sym_5602 e a _).2.1).1, inv_eq_right_inv (aux_eq_lem_13438 γ).1, mul_assoc, (aux_eq_lem_13438 γ).2, mul_one]; rfl) (congrArg Prod.snd w)
  have r1 : ∀ x, ∀ v ∈ LinearMap.range (aux_sym_2167 e), aux_decl_77 e x * v ∈ LinearMap.range (aux_sym_2167 e) := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨_, by rw [← aux_sym_7835 e a h₀ x (aux_lem_15571 (aux_sym_341 y)).1, (aux_sym_5409 e a y).2.1]⟩
  have r2 : ∀ v ∈ LinearMap.range (aux_sym_2167 e), ∀ v' ∈ LinearMap.range (aux_sym_2167 e), aux_sym_6869 v v' ∈ LinearMap.range (aux_sym_6886 e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, by rw [← aux_sym_4233 e a h₀ (aux_lem_15571 (aux_sym_341 x)).1 (aux_lem_15571 (aux_sym_341 y)).1, (aux_sym_5409 e a y).2.1, (aux_sym_5409 e a x).2.1]⟩
  obtain ⟨φ, q⟩ := aux_lem_9409 e a
  obtain ⟨-, aux_sym_5336, aux_sym_5555⟩ := key φ _ _ _ _ (q μ m _ rfl).1 (by simp [aux_sym_2941])
  simp only [mul_zero, zero_mul, Matrix.zero_mul, sub_zero, one_smul, (aux_lem_25542 _).2.1, smul_zero, mul_one, smul_smul] at aux_sym_5336 aux_sym_5555
  have aux_sym_9404 : b ∈ LinearMap.range (aux_sym_2167 e) := by
    rw [← sub_eq_iff_eq_add'.2 aux_sym_5336]; exact sub_mem ⟨_, rfl⟩ (h _).2
  obtain ⟨z, hz⟩ : (2 : ℚ)⁻¹ • c ∈ LinearMap.range (aux_sym_6886 e) := Submodule.smul_mem _ _ (by
    rw [mul_inv_cancel₀ two_ne_zero, one_smul] at aux_sym_5555
    rw [← sub_eq_iff_eq_add'.2 aux_sym_5555]; exact sub_mem ⟨_, rfl⟩ (add_mem ⟨_, rfl⟩ (r2 _ aux_sym_9404 _ (h _).2)))
  rw [← (aux_sym_5409 e a z).2.2] at hz
  have aux_sym_1112 := aux_sym_1112 (D := D) z
  generalize aux_sym_3199 D ℚ *ᵥ z = z at hz aux_sym_1112
  obtain ⟨u, hu⟩ := aux_lem_30204 e (β := aux_sym_2832.aux_sym_175 (aux_sym_345 γ.1) b 0) (δ := aux_sym_5088 δ) fun x => by
    obtain ⟨⟨y, aux_sym_2778, y2⟩, h_step_28263⟩ := h x
    obtain ⟨v, aux_sym_6589⟩ := add_mem (sub_mem h_step_28263 (r1 y _ aux_sym_9404)) (Submodule.smul_mem _ (-aux_sym_8248 D ℚ x) aux_sym_9404)
    obtain ⟨t, ht⟩ := sub_mem (add_mem (LinearMap.mem_range_self _ x) (r2 _ aux_sym_9404 _ h_step_28263)) (Submodule.smul_mem _ (2 : ℚ)⁻¹ (r2 _ aux_sym_9404 _ (r1 y _ aux_sym_9404)))
    obtain ⟨u, u1, aux_sym_8753⟩ := mk e a (-aux_sym_8248 D ℚ x) y v t
    exact ⟨u, by rw [aux_sym_198 e a h₀ x, aux_sym_4629 a s _ _ _ _ _ (aux_sym_5602 e a x).2.1, u1, aux_sym_6589, ht, aux_sym_2778, smul_zero, add_zero], aux_sym_8753.trans y2⟩
  have aux_sym_7858 : aux_sym_2832.aux_sym_175 1 0 (aux_sym_6886 e z) * aux_sym_2832.aux_sym_175 (aux_sym_345 γ.1) b 0 = aux_sym_345 β.1 := by
    rw [(((a.l.fld_164 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, e2, hz]; simp [aux_sym_6869]
  have aux_sym_7635 : AuxStruct101 2⁻¹ (aux_sym_2832.aux_sym_175 1 (0 : aux_sym_8656 g r ℚ) (aux_sym_6886 e z) - 1) :=
    aux_lem_22816 (by simpa using matrix_lem_98) matrix_lem_98 (by simpa using matrix_lem_98) (by simpa [hz] using hc.aux_sym_10448 2⁻¹)
  have aux_sym_7502 : AuxStruct101 1 (ad D.L ℚ z) := by
    have := e.aux_sym_5846 z aux_sym_1112 fun i j => by
      obtain ⟨k, hk⟩ := aux_sym_7635 i j
      rw [aux_decl_48 e a aux_sym_1112, show aux_sym_241 0 0 0 (aux_sym_6886 e z) i j = (aux_sym_2832.aux_sym_175 1 (0 : aux_sym_8656 g r ℚ) (aux_sym_6886 e z) - 1) i j by
        obtain ⟨i, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective i
        obtain ⟨j, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective j
        rcases i with i | i | i <;> rcases j with j | j | j <;> simp [aux_sym_2832.aux_sym_175, aux_sym_241, aux_sym_7739, one_apply], ← hk]
      simp [mul_left_comm]
    intro i j
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => ⟨(z k).num * D.L.c k i j, by simp [Rat.coe_int_num_of_den_eq_one (this k)]⟩
  refine ⟨_, (aux_lem_851.add aux_sym_7502).aux_sym_1372 (h' _ (aux_sym_345 β⁻¹.1 * aux_sym_2832.aux_sym_175 1 0 (aux_sym_6886 e z)) _ _ hu (mul_eq_one_comm.1 (by rw [mul_assoc, aux_sym_7858, (aux_eq_lem_13438 β).2]))
    (aux_lem_22816 (of_matrix_lem_380 (e1 ▸ c1)) hb ((hb.aux_sym_79.aux_sym_1372 aux_lem_13385).aux_sym_1372 (aux_lem_29562 _)) (matrix_lem_98.aux_sym_60 ((((hb.aux_sym_79.aux_sym_1372 aux_lem_13385).mul hb).aux_sym_10448 _).mono k ?_)))
    ((aux_lem_29562 _).aux_sym_2765 ?_) (of_matrix_lem_380 aux_sym_10146)), by simpa [aux_sym_7858] using (aux_lem_17562 e a h₀ aux_sym_1112).mul hu⟩
  · rw [hk]; push_cast; ring
  · simpa using aux_sym_7635.add (aux_lem_851.mono 2 (by simp))
theorem aux_le_lem_5874 : ∃ N, 0 < N ∧ N ≤ E 23 Ω ∧ ∀ γ : aux_sym_5527 n, auxDef_4889 D μ₀ (γ.1.map Int.cast) → auxDef_4889 D μ₀ (γ⁻¹.1.map Int.cast) → aux_sym_2711 N γ.1 1 →
    ∃ (β : aux_sym_5458 (g + r)) (δ : aux_sym_5527 B.D.n), AuxNs3229 β ∧ aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ ∧ AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) (aux_sym_5088 γ) := by
  obtain ⟨F, hF, sF⟩ := aux_decl_600 ζ a
  obtain ⟨s, hs, aux_sym_9323⟩ := (ζ.α 0).aux_decl_248
  replace hs : e.α * s = 1 := (aux_decl_349 e).elim fun t k => by rw [← Matrix.mul_one (_ * s), ← k, ← Matrix.mul_assoc, hs]
  generalize hK : ∑ j, (aux_decl_224 e j * F j)ᵀ * -J (Fin g) ℚ * (aux_decl_224 e j * F j) = K
  have aux_sym_9204 : aux_sym_1601 9 Ω K := hK ▸ aux_sym_1601.aux_sym_39 fun j => (((ζ.aux_decl_224 j _).mul (sF j)).aux_sym_79.mul .aux_sym_8643).mul ((ζ.aux_decl_224 j _).mul (sF j).mono)
  have pd : ∀ μ ∈ aux_sym_94 D μ₀, (aux_sym_3042 ℝ K * aux_sym_822 (aux_sym_358 (e.σ μ).1)).PosDef := fun μ m => by
    convert sum_lem_263 (aux_lem_11738 e a m) (E := fun j => aux_sym_3042 ℝ (aux_decl_224 e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show aux_sym_3042 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change aux_sym_3042 ℝ _ * _ = _
    rw [eq_of_matrix_lem_643 _ (aux_decl_224 e j * F j), eq_of_matrix_lem_643 _ (-J _ ℚ), eq_of_matrix_lem_739, mul_assoc, hF.aux_eq_lem_9485 a h₀ m]
    simp only [mul_assoc]
  have cm := fun μ (m : μ ∈ aux_sym_94 D μ₀) => aux_sym_10745 (by simp [← hK, transpose_sum, mul_assoc, -transpose_mul, transpose_mul (_ : AuxNs196 g ℚ)])
    (by simp) (pd μ m) (aux_lem_11738 e a m)
  obtain ⟨M, hM, aux_sym_9034, h⟩ := (matrix_eq_lem_90 (ν := 11) aux_sym_9204.mono (aux_sym_9204.aux_decl_130.mul .aux_sym_8643)).ex
  have aux_sym_7392 : IsLinearMap ℚ (aux_sym_9587 e F) := ⟨by simp [aux_sym_9587, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], by simp [aux_sym_9587, Finset.smul_sum]⟩
  obtain ⟨N, hN, aux_sym_7762, ⟨h1, h2⟩, h3, h4⟩ := aux_sym_5109.ex (ν := 22) (aux_lem_16042 (aux_lem_16042 (of_matrix_lem_43 aux_sym_7392 hM aux_sym_9034 fun X x => .aux_sym_39 fun j =>
    ((ζ.aux_decl_224 j _).mul (x _)).mul (sF j).mono) (of_matrix_lem_43 (f := fun X : aux_sym_5046 n ℚ => e.α * X * s)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos (one_le_two.trans aux_le_lem_115) fun X x => ((ζ.α _).mul (x _)).mul aux_sym_9323.mono)) (aux_lem_16042
    (of_matrix_lem_43 (f := fun X : aux_sym_5046 n ℚ => aux_sym_2167 e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos aux_le_lem_115
      fun X x => (aux_lem_12892 (ζ.rw (x 18))).2.1)
    (of_matrix_lem_43 (f := fun X : aux_sym_5046 n ℚ => aux_sym_6886 e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos aux_le_lem_115
      fun X x => (aux_lem_12892 (ζ.rw (x 18))).2.2)))
  refine ⟨N, hN, aux_sym_7762, fun γ A A' c => ?_⟩
  have q := aux_sym_4055 e a h₀ A
  have q' := aux_sym_4055 e a h₀ A'
  obtain ⟨i, i'⟩ := aux_lem_692 γ
  have c : AuxStruct101 N (aux_sym_5088 γ - 1) := of_matrix_lem_380 c
  have c' : AuxStruct101 N (aux_sym_5088 γ⁻¹ - 1) := by simpa [sub_mul, i] using (c.aux_sym_1372 (B := aux_sym_5088 γ⁻¹) (aux_lem_29562 _)).aux_sym_191
  generalize aux_sym_5088 γ = u, aux_sym_5088 γ⁻¹ = u' at q q' i i' c c'
  have m := mem_connectedComponentIn h₀
  replace h1 : ∀ X, AuxStruct101 N (X - 1) → AuxStruct101 M (aux_sym_9587 e F X - 1) ∧ AuxStruct101 1 (aux_sym_9587 e F X) ∧ AuxStruct101 1 (e.α * X * s) := fun X c => by
    have := h1 _ c
    rw [aux_sym_7392.map_sub, show aux_sym_9587 e F 1 = 1 by simpa [aux_sym_9587] using hF.1] at this
    exact ⟨this, by simpa using this.aux_sym_62.add aux_lem_851, by simpa [Matrix.mul_sub, Matrix.sub_mul, hs] using (h2 _ c).aux_sym_62.add aux_lem_851⟩
  have aux_sym_4775 : aux_sym_10170 (aux_sym_3042 ℂ u *ᵥ μ₀) = aux_sym_3042 ℝ u *ᵥ aux_sym_10170 μ₀ := eq_of_linear_map_lem_10 fun φ => by
    rw [aux_eq_lem_13155]
    exact .trans (by rw [mulVec_smul]; rfl) (aux_eq_lem_13155 (φ ∘ₗ reLm.restrictScalars ℚ) u ((2 * I) • μ₀))
  have sp : aux_sym_9587 e F u ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.mem_iff'.2 (by
    have k := hK ▸ hF.aux_sym_8570 a h₀ q
    have k' := mul_eq_one_comm.1 (aux_sym_8819 (pd _ m))
    have := h _ _ _ _ (hF.ext fun y o => by
      rw [Matrix.mul_assoc, (hF.aux_sym_10943 a q' y).2 o, (hF.aux_sym_10943 a q _).2 (q'.hi _ o), mulVec_mulVec, i, one_mulVec, Matrix.one_mul])
      (h1 _ c).1 (h1 _ c').2.1 k (pd _ q.mem) (cm _ m) (cm _ q.mem)
      (of_linear_map_lem_17 fun φ => by rw [aux_eq_lem_4021, aux_sym_6485, eq_of_linear_map_lem_11 e a m, eq_of_linear_map_lem_11 e a q.mem, aux_sym_4775, aux_eq_lem_13155, hF.aux_decl_181 a h₀ q i])
    linear_combination (norm := noncomm_ring) (aux_sym_9587 e F u)ᵀ * K * this + k * K⁻¹ * J (Fin g) ℚ + k' * J (Fin g) ℚ -
      (aux_sym_9587 e F u)ᵀ * k' * J (Fin g) ℚ * aux_sym_9587 e F u)
  have b := (h3 _ c).aux_sym_191
  have d := (h4 _ c).aux_sym_10448 (-2⁻¹)
  rw [sub_mulVec, one_mulVec, map_sub] at b d
  rw [(aux_decl_453 e a (aux_sym_1666 e a)).2.1, sub_zero] at b
  rw [(aux_decl_453 e a (aux_sym_1666 e a)).2.2, sub_zero] at d
  obtain ⟨β, p, e1⟩ := aux_eq_lem_7816 (by simpa using AuxStruct101.add (aux_lem_22816 (h1 _ c).1.aux_sym_62 b.aux_sym_62 ((b.aux_sym_62.aux_sym_79.aux_sym_1372 aux_lem_13385).aux_sym_1372 (h1 _ c).2.1)
      ((d.mono (-1) (by simp)).aux_sym_60 ((((b.aux_sym_79.aux_sym_1372 aux_lem_13385).aux_sym_1372 b.aux_sym_62).aux_sym_10448 _).mono 1 (by simp)))) aux_lem_851)
    ((((a.l.fld_164 g r).1 ℚ).1 _).2 ⟨_, sp, -aux_sym_2167 e (u *ᵥ D.w), -(2 : ℚ)⁻¹ • aux_sym_6886 e (u *ᵥ D.w), (aux_sym_5602 e a _).2.2.smul _, rfl⟩)
  obtain ⟨δ, e2⟩ := aux_eq_lem_15875 (h1 _ c).2.2 (h1 _ c').2.2 (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← q.aux_decl_274 e i hs, Matrix.mul_assoc e.α, i, Matrix.mul_one, hs])
  have R : AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) u := ⟨e2 ▸ q.aux_decl_274 e i hs, e1 ▸ hF.rel a h₀ q i sp⟩
  refine ⟨β, δ, p, aux_lem_11536 (fun x => aux_eq_lem_4159 fun y => ?_) (aux_sym_653 e m).1.2 ?_, R⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← hs]
    simp only [← mulVec_mulVec, ← aux_eq_lem_4675, ← R.aux_decl_274, q.hm.aux_sym_1028]
  · convert (aux_sym_653 e q.mem).1.2 using 1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [aux_sym_47, ← aux_eq_lem_12438, ← mulVec_smul, ← aux_sym_7256 e m, ← aux_sym_7256 e q.mem, aux_sym_4775, mulVec_mulVec, ← eq_of_matrix_lem_643, R.1]
omit ζ a h₀ in
theorem finset_card_le_lem_85 {G F : Type} [Group G] [Finite F] {P Q : G → Prop} (f : ∀ x, P x → F) (h : ∀ x p y q, f x p = f y q → Q (x⁻¹ * y)) :
    ∃ T : Finset G, T.card ≤ Nat.card F ∧ ∀ x, P x → ∃ t ∈ T, Q (t⁻¹ * x) := by
  classical
  have := Fintype.ofFinite F
  choose t p k using fun y : {y // ∃ x p, f x p = y} => y.2
  exact ⟨Finset.univ.image t, Finset.card_image_le.trans ((Fintype.card_subtype_le _).trans Nat.card_eq_fintype_card.ge),
    fun x q => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨_, x, q, rfl⟩), h _ _ _ _ (k _)⟩⟩
omit ζ a h₀ in
theorem zmod_card_eq_lem_6 (n N : ℕ) : Nat.card (aux_sym_5046 n (ZMod N)) = (N ^ n) ^ n := by
  change Nat.card (Fin n → Fin n → ZMod N) = _
  simp [Nat.card_fun]
theorem card_of_finset_lem_11 (x : AuxStruct44) {M c 𝒯} (hM : 0 < M) (G : aux_sym_2832.aux_sym_8606 g M c 𝒯) (aux_sym_3308 : (E 19 Ω).factorial ∣ M) {S : Finset (aux_sym_5458 (g + r))}
    (hS : ∀ γ, AuxNs3229 γ → ∃ γ' ∈ S, AuxNs3229 γ' ∧ γ'⁻¹ * γ ∈ aux_sym_2832.aux_sym_5353 g r M) :
    e.subgroupDef_3 M (aux_decl_973 e M) ∧ AuxNs5875.AuxNs73 D μ₀ (aux_decl_973 e M) ((E 23 Ω ^ n) ^ n * (S.card * (M ^ B.D.n) ^ B.D.n)) := by
  classical
  obtain ⟨N, hN, aux_sym_7762, l⟩ := aux_le_lem_5874 ζ a h₀
  have d := aux_eq_lem_5679 ζ a h₀ M hM aux_sym_3308
  have b := a.b.aux_sym_9596 g r M c 𝒯 G
  have p : ∀ {β}, β ∈ aux_sym_2832.aux_sym_5353 g r M → AuxNs3229 β := fun h => ((b.mem _).1 h).1
  have lv := fun M => (x.lv B.D M).1
  replace d : ∀ μ ∈ aux_sym_94 D μ₀, ∀ μ' ∈ aux_sym_94 D μ₀, ∀ β ∈ aux_sym_2832.aux_sym_5353 g r M, ∀ δ ∈ B.D.aux_sym_5807 M, _ → _ := fun μ m μ' m' β s δ t =>
    d μ m μ' m' β δ (p s) ((lv M δ).1 t).1 (fun i j => (b.aux_sym_6874 β s).1.elim (fun h => .trans ⟨2, by push_cast; ring⟩ (h i j)) fun h => by
      obtain ⟨F, hF, -⟩ := aux_decl_695 e a
      obtain rfl := h.1
      simpa using congrFun (congrFun hF i) i) (b.aux_sym_6874 β s).2 ((lv M δ).1 t).2
  have c1 : ∀ μ ∈ aux_sym_94 D μ₀, ∀ μ' ∈ aux_sym_94 D μ₀, e.σ μ' ∈ AuxNs6218.aux_sym_1032 M {e.σ μ} ↔ ∃ γ ∈ aux_decl_973 e M, μ' = aux_sym_3042 ℂ (aux_sym_5088 γ) *ᵥ μ := fun μ m μ' m' => by
    constructor
    · rintro ⟨β, s, δ, t, _, rfl, w⟩
      obtain ⟨u, i, R⟩ := d μ m μ' m' β s δ t w
      obtain ⟨u', i', R'⟩ := d μ' m' μ m _ (inv_mem s) _ (inv_mem t) (Prod.ext (by
        have q := fun β s => ((a.l.fld_164 g r).2.2.1 β (p s)).1
        simp only [w, (a.G.f.fld_1768 _).1]
        rw [← ((a.l.aux_sym_8447 g r _ (aux_sym_653 e m).1.1).2.2.2 _ (q _ s)).2.2 _ (q _ (inv_mem s)), (aux_eq_lem_13438 β).2, ((a.G.f.fld_1768 _).2.2.1 _).1])
        (by simp only [w, aux_sym_47]; rw [mulVec_mulVec, (aux_eq_lem_10532 δ).2, one_mulVec]))
      have := R.mul R'
      rw [(aux_eq_lem_13438 β).1, (aux_lem_692 δ).1] at this
      obtain ⟨γ, rfl⟩ := aux_eq_lem_15875 i i' this.aux_sym_62
      have v := R.aux_sym_8472 a (p s) ((lv M δ).1 t).1 m
      exact ⟨γ, ⟨β, s, δ, t, R⟩, aux_eq_lem_14818 e m' v.1 (w.trans v.2)⟩
    · rintro ⟨γ, ⟨β, s, δ, t, R⟩, rfl⟩
      exact ⟨β, s, δ, t, _, rfl, (R.aux_sym_8472 a (p s) ((lv M δ).1 t).1 m).2.symm⟩
  refine (fun aux_sym_9982 : AuxNs5875.AuxNs73 D μ₀ (aux_decl_973 e M) _ => ⟨⟨⟨aux_sym_9982.1, aux_sym_9982.2.elim fun T h => ⟨T, T.finite_toSet, h.2⟩⟩, fun γ h => h,
    fun μ m μ' m' => ⟨(c1 μ m μ' m').trans (exists_congr fun γ => and_congr_right fun _ => ?_), ?_, ?_⟩⟩, aux_sym_9982⟩)
    ⟨fun γ ⟨β, s, δ, t, R⟩ => R.aux_decl_416 a (p s) ((lv M δ).1 t).1 (p (inv_mem s)) ((lv M _).1 (inv_mem t)).1, ?_⟩
  · have := NeZero.of_pos hN
    have := NeZero.of_pos hM
    obtain ⟨T, f, h⟩ := finset_card_le_lem_85 (Q := fun γ => ∃ (β : aux_sym_5458 (g + r)) (δ : aux_sym_5527 B.D.n), AuxNs3229 β ∧ aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ ∧
      AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) (aux_sym_5088 γ)) (fun γ _ => aux_sym_7426 (ZMod N) γ) fun γ i γ' i' h => l _ (aux_lem_7113 i i') (by simpa using aux_lem_7113 i' i) (aux_lem_5527 h)
    choose β δ p1 p2 aux_sym_838 using fun (γ : aux_sym_5527 n) (h : ∃ (β : aux_sym_5458 (g + r)) (δ : aux_sym_5527 B.D.n), AuxNs3229 β ∧ aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ ∧
      AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) (aux_sym_5088 γ)) => h
    choose t t1 _ t2 using hS
    have o := fun γ h => (lv 1 _).2 ⟨p2 γ h, fun _ _ => one_dvd _⟩
    obtain ⟨T', f', h'⟩ := finset_card_le_lem_85 (Q := (· ∈ aux_decl_973 e M)) (fun γ h => ((⟨_, t1 _ (p1 γ h)⟩ : S), aux_sym_7426 (ZMod M) (δ γ h))) fun γ i γ' i' h =>
      ⟨(β γ i)⁻¹ * β γ' i', by
        have := mul_mem (inv_mem (t2 _ (p1 γ i))) (t2 _ (p1 γ' i'))
        rwa [show t _ (p1 γ i) = t _ (p1 γ' i') from congrArg (·.1.1) h, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this,
      _, (lv M _).2 ⟨((lv 1 _).1 (mul_mem (inv_mem (o γ i)) (o γ' i'))).1, aux_lem_5527 (congrArg Prod.snd h)⟩, by
        rw [aux_sym_1641, show aux_sym_5088 _ = _ from aux_eq_lem_4990 _ _, show aux_sym_5088 _ = _ from aux_eq_lem_4990 _ _]
        exact ((aux_sym_838 γ i).aux_decl_130 (aux_eq_lem_13438 _).2 (aux_lem_692 _).2 (aux_lem_692 _).1).mul (aux_sym_838 γ' i')⟩
    rw [Nat.card_prod, zmod_card_eq_lem_6, Nat.card_eq_finsetCard] at f'
    refine ⟨T.image₂ (· * ·) T', (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul (f.trans ((zmod_card_eq_lem_6 _ _).trans_le (by gcongr))) f'),
      fun γ i => ?_⟩
    obtain ⟨u, m, k⟩ := h γ i
    obtain ⟨v, m', k'⟩ := h' _ k
    exact ⟨_, Finset.mem_image₂_of_mem m m', by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  · rw [aux_eq_lem_12438]
    refine ⟨fun h => ⟨0, zero_mem _, by rwa [aux_eq_zero_lem_1359, add_zero, mul_one]⟩, fun ⟨s, o, h⟩ => ?_⟩
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) o,
      aux_eq_zero_lem_1359, add_zero, mul_one] at h
  · rintro ⟨β, s, δ, t, z, w, k⟩
    obtain ⟨v, o, m1, rfl⟩ := (complex_iff_lem_72 e a m).1 w
    obtain ⟨γ, i, h⟩ := (c1 _ m1 _ m').1 ⟨β, s, δ, t, _, rfl, k⟩
    exact ⟨γ, i, v, o, by rwa [← mulVec_mulVec, complex_eq_lem_172 e a m h₀ (aux_lem_7323 o), ← aux_eq_lem_12438]⟩
  · rintro ⟨γ, i, v, o, h⟩
    rw [← mulVec_mulVec, complex_eq_lem_172 e a m h₀ (aux_lem_7323 o), ← aux_eq_lem_12438] at h
    obtain ⟨β, s, δ, t, R⟩ := inv_mem i
    have m1 := (R.aux_sym_8472 a (p s) ((lv M δ).1 t).1 m').1
    rw [h, mulVec_mulVec, ← eq_of_matrix_lem_643, (aux_lem_692 γ).2, aux_eq_lem_9661, one_mulVec] at m1
    obtain ⟨β, s, δ, t, _, rfl, k⟩ := (c1 _ m1 _ m').2 ⟨γ, i, h⟩
    exact ⟨β, s, δ, t, _, (complex_iff_lem_72 e a m).2 ⟨v, o, m1, rfl⟩, k⟩
end AuxNs1671.aux_sym_7646.N
namespace AuxNs5875.AuxNs4860
open Matrix aux_sym_6671 AuxNs1671 AuxNs1671.aux_sym_7646 AuxNs1671.aux_sym_7646.N
open aux_sym_4729 (AuxStruct114 AuxNs4330)
open aux_sym_9078 (aux_sym_6975)
open aux_sym_3620 (aux_sym_6058 E Le)
def auxDef_12415 : Prop := ∀ g r M, 0 < M → 2 ∣ M → ∃ G : Finset (aux_sym_9078.aux_sym_5458 (g + r)),
  G.card ≤ (Fintype.card (aux_sym_9078.aux_sym_6119 g M)).factorial * (4 * M) ^ Fintype.card (aux_sym_2832.aux_sym_3063 g r M) ∧
    ∀ γ, aux_sym_2832.AuxNs3229 γ → ∃ γ' ∈ G, aux_sym_2832.AuxNs3229 γ' ∧ γ'⁻¹ * γ ∈ aux_sym_2832.aux_sym_5353 g r M
theorem of_matrix_lem_333 (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) {a b : Type} {A : Matrix a b ℚ} {R : ℕ} (h : AuxNs4330 R A) (ν : ℕ) : N.aux_sym_1601 ν (E 1 R) A := fun i j => by
  obtain ⟨P, p0, p1, p2, aux_sym_838⟩ := h i j
  have := (aux_sym_1298 R (A i j) ⟨P, p0, p1, p2, by
    rw [show ((A i j : ℚ) : ℂ) = (Rat.castHom ℂ).toIntAlgHom (A i j) from rfl, Polynomial.aeval_algHom_apply, aux_sym_838, map_zero]⟩).2.2.2.2.2.2 _ rfl
  exact aux_sym_4729.B.aux_lem_31587 ⟨by have := this.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, this.1⟩ (aux_sym_3620.aux_sym_8093 ν (aux_sym_3620.aux_le_lem_6896 1 R))
theorem aux_sym_4024 (a : AuxStruct182) (x : AuxStruct44) (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) (go : aux_sym_2832.auxDef_13305 9) (cos : auxDef_12415) : auxDef_9058 fun _ D μ₀ _ _ _ _ e => ∀ R, aux_sym_4141 e R → ∀ M, 0 < M →
    (E 20 R).factorial ∣ M → e.subgroupDef_3 M (aux_decl_973 e M) ∧ AuxNs73 D μ₀ (aux_decl_973 e M) (E 25 (R + M)) := by
  rintro n D μ₀ h₀ g r B 𝔲 e R ⟨⟨nR, aux_sym_2847, h_step_54230, -⟩, aux_sym_533, ⟨⟨b, ⟨h_step_54682, h_step_6174⟩, -⟩, -⟩, sα, h_step_24769, -⟩ M hM aux_sym_3308
  replace b : aux_sym_6058 R := b
  have := Fact.mk (b.E 1)
  have g1 : g ≤ R := le_self_add.trans aux_sym_533
  have r1 : r ≤ R := le_add_self.trans aux_sym_533
  have cd : ∀ (a : Type) [Fintype a], Fintype.card a ≤ (R + R) * (R + R) + R → AuxStruct245 (E 1 R) a := fun a _ h =>
    ⟨h.trans (aux_sym_3620.aux_sym_10407 b (.add (.mul (.add (.aux_decl_256 le_rfl) (.aux_decl_256 le_rfl)) (.add (.aux_decl_256 le_rfl) (.aux_decl_256 le_rfl))) (.aux_decl_256 le_rfl)))⟩
  have aux_sym_6736 : R + R ≤ (R + R) * (R + R) := Nat.le_mul_self _
  have := cd (Fin n) (by rw [Fintype.card_fin]; omega)
  have := cd (Fin B.D.n) (by rw [Fintype.card_fin]; omega)
  have := cd (Fin r) (by rw [Fintype.card_fin]; omega)
  have := cd (aux_sym_6975 g) (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have := cd (aux_sym_6975 (g + r)) (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have := cd (Fin r × Fin n) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact le_add_right (Nat.mul_le_mul (by omega) (by omega)))
  have := cd (aux_sym_6975 g × aux_sym_6975 g ⊕ Fin B.D.n) (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; gcongr)
  have := cd (aux_sym_6975 (g + r) × aux_sym_6975 (g + r) ⊕ Fin B.D.n) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) h_step_54682)
  have aux_sym_2279 : ∀ {m} {L : MatrixSumStruct m}, (∀ i j k, |L.c i j k| ≤ R) → ∀ i, N.aux_sym_1601 0 (E 1 R) ((L.c i).map (Int.cast : ℤ → ℚ)) := fun h i j k =>
    aux_sym_4729.B.aux_lem_31587 (aux_sym_4729.B.aux_lem_20228 (h i j k) (lt_of_lt_of_le (by norm_num) b)) (aux_sym_3620.aux_le_lem_6896 1 R)
  rw [← aux_sym_3620.aux_eq_lem_9873 19 1] at aux_sym_3308
  obtain ⟨c, 𝒯, G⟩ := go g M ⟨hM, (Nat.factorial_dvd_factorial (aux_sym_3620.up (aux_sym_3620.aux_le_lem_7464 9 (aux_sym_3620.aux_sym_10407 b (.add (.aux_decl_256 g1) .aux_sym_373))))).trans aux_sym_3308⟩
  obtain ⟨S, cS, hS⟩ := cos g r M hM ((Nat.dvd_factorial two_pos aux_le_lem_115).trans aux_sym_3308)
  obtain ⟨h, i, T, aux_sym_10075, hT⟩ := card_of_finset_lem_11 (e := e) ⟨fun i => of_matrix_lem_333 aux_sym_1298 (h_step_24769 i), of_matrix_lem_333 aux_sym_1298 sα, fun ν i _ => aux_sym_4729.B.aux_lem_31587 (h_step_54230 i) (aux_sym_3620.aux_sym_8093 ν (aux_sym_3620.aux_le_lem_6896 1 R)),
    aux_sym_2279 aux_sym_2847, fun i j => by
      convert ((aux_sym_2279 h_step_6174 i).mul (aux_sym_2279 h_step_6174 j)).aux_sym_752 using 1
      simp [aux_sym_9261, trace, mul_apply]⟩ a h₀ x hM G aux_sym_3308 hS
  refine ⟨h, i, T, aux_sym_10075.trans ?_, hT⟩
  have k : Fintype.card (aux_sym_2832.aux_sym_3063 g r M) ≤ (r * r + 1) * M ^ (g + g) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun]
    simp only [Fintype.card_sum, Fintype.card_fin]
    gcongr
    exact (Fintype.card_subtype_le _).trans (by simp)
  replace cS := cS.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) k))
  rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at cS
  have u : ∀ {y j}, y ≤ R → Le j (E 24 (R + M)) y := fun h => .aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (le_add_right h))
  have m : ∀ {j}, Le j (E 24 (R + M)) M := .aux_decl_256 (aux_sym_3620.aux_sym_8093 _ le_add_self)
  rw [aux_sym_3620.aux_eq_lem_9873]
  exact aux_sym_3620.aux_sym_302 (b.mono le_self_add) (.mul (.pow (.pow (.aux_decl_256 (aux_sym_3620.aux_le_lem_7464 _ le_self_add)) (u nR)) (u nR)) (.mul (.aux_sym_224 cS
    (.mul (.aux_lem_357 (.pow m (.add (u g1) (u g1)))) (.pow (.mul .aux_sym_373 m) (.mul (.add (.mul (u r1) (u r1)) .aux_sym_373) (.pow m (.add (u g1) (u g1)))))))
    (.pow (.pow m (u h_step_54682)) (u h_step_54682))))
theorem aux_lem_6652 (a : AuxStruct182) (x : AuxStruct44) (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) (go : aux_sym_2832.auxDef_13305 9) (cos : auxDef_12415) (F : ℕ → ℕ) (f : AuxStruct114 F) : auxDef_13947 F :=
  fun n D μ₀ h₀ g r B 𝔲 e R s M hM aux_sym_3308 =>
  have b := s.2.2.1.1.1
  let ⟨h, i, T, c, t⟩ := aux_sym_4024 a x aux_sym_1298 go cos n D μ₀ h₀ g r B 𝔲 e R s M hM ((Nat.factorial_dvd_factorial (aux_le_lem_461 (m := 0) f b le_rfl)).trans aux_sym_3308)
  ⟨_, h, i, T, c.trans (aux_le_lem_461 (m := 0) f (le_add_right b) le_rfl), t⟩
end AuxNs5875.AuxNs4860
