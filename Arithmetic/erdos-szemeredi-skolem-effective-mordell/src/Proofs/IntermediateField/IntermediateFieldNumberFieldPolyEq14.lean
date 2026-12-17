module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs6

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

theorem aux_sym_6423.prod_eq_of_sum_lem {s : AuxNs1294} (inf good : Bool) {L : Set s.auxDef_1933}
    {c : Fin (auxDef_6044 s.σ.g 4) → s.auxDef_1933} (hc : ∀ l, c l ∈ L)
    {γ : Fin (auxDef_6044 s.σ.g 4) → Fin (auxDef_6044 s.σ.g 4) → ℕ} (hγ : ∀ l, ∑ a, γ l a < s.σ.auxDef_1669 * s.β.d)
    {i : Fin (auxDef_6044 s.σ.g 4) → ℕ} (hi : ∀ l, i l ≤ s.aux_sym_4591) :
    ∃ t : aux_sym_6423 s, t.infinite = inf ∧ t.good = good ∧ t.lines = L ∧ t.line = c ∧ (∀ l, (t.index l : ℕ) = i l) ∧
      ∀ (K : Type) [CommRing K] (u : auxDef_12251 s.σ.g → K) l,
        ∏ j, u j ^ (t.aux_sym_10904 l j : ℕ) = ∏ a, u (s.auxDef_2542 a) ^ γ l a := by
  let e : Fin (auxDef_6044 s.σ.g 4) → auxDef_12251 s.σ.g → ℕ :=
    fun l j => ∑ a, if j = s.auxDef_2542 a then γ l a else 0
  have he : ∀ l j, e l j < s.σ.auxDef_1669 * s.β.d := fun l j =>
    (Finset.sum_le_sum fun a _ => by split_ifs <;> omega).trans_lt (hγ l)
  refine ⟨{ infinite := inf, good := good, lines := L, line := c
            aux_sym_10904 := fun l j => ⟨e l j, Nat.lt_succ_of_lt (he l j)⟩
            aux_sym_9169 := fun l a j => ⟨e l j + if j = s.auxDef_2542 a then 1 else 0, by
              have := he l j
              show _ < s.σ.auxDef_1669 * s.β.d + 1
              split_ifs <;> omega⟩
            index := fun l => ⟨i l, Nat.lt_succ_of_le (hi l)⟩
            aux_sym_1865 := hc
            fld_1461 := fun _ _ _ => rfl }, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro K _ u l
  show ∏ j, u j ^ (∑ a, if j = s.auxDef_2542 a then γ l a else 0) = _
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [pow_ite]

theorem aux_sym_6423.aux_sym_7249 {s : AuxNs1294} (inf good : Bool) {L : Set s.auxDef_1933}
    {c : Fin (auxDef_6044 s.σ.g 4) → s.auxDef_1933} (hc : ∀ l, c l ∈ L) {γ : Fin (auxDef_6044 s.σ.g 4) → ℕ}
    (hγ : ∀ l, γ l < s.σ.auxDef_1669 * s.β.d) {i : Fin (auxDef_6044 s.σ.g 4) → ℕ} (hi : ∀ l, i l ≤ s.aux_sym_4591) :
    ∃ t : aux_sym_6423 s, t.infinite = inf ∧ t.good = good ∧ t.lines = L ∧ t.line = c ∧ (∀ l, (t.index l : ℕ) = i l) ∧
      ∀ (K : Type) [CommRing K] (u : auxDef_12251 s.σ.g → K) l, ∏ j, u j ^ (t.aux_sym_10904 l j : ℕ) = u (.inr false) ^ γ l := by
  let e : Fin (auxDef_6044 s.σ.g 4) → auxDef_12251 s.σ.g → ℕ := fun l j => if j = .inr false then γ l else 0
  have he : ∀ l j, e l j < s.σ.auxDef_1669 * s.β.d := fun l j => by
    have := hγ l
    show (if j = .inr false then γ l else 0) < _
    split_ifs <;> omega
  refine ⟨{ infinite := inf, good := good, lines := L, line := c
            aux_sym_10904 := fun l j => ⟨e l j, Nat.lt_succ_of_lt (he l j)⟩
            aux_sym_9169 := fun l a j => ⟨e l j + if j = s.auxDef_2542 a then 1 else 0, by
              have := he l j
              show _ < s.σ.auxDef_1669 * s.β.d + 1
              split_ifs <;> omega⟩
            index := fun l => ⟨i l, Nat.lt_succ_of_le (hi l)⟩
            aux_sym_1865 := hc
            fld_1461 := fun _ _ _ => rfl }, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro K _ u l
  show ∏ j, u j ^ (if j = .inr false then γ l else 0) = _
  simp [pow_ite]

theorem AuxNs1294.aux_le_lem_1918 (s : AuxNs1294) :
    s.σ.auxDef_1669 * s.β.d * (4 * s.aux_decl_836) ≤ s.aux_sym_4591 ∧
      4 * s.aux_decl_836 + s.σ.auxDef_1669 * s.β.d ≤ s.aux_sym_4591 ∧
      s.σ.auxDef_1669 * s.β.d * ((8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836) ≤ s.aux_sym_4591 := by
  have hk : 1 ≤ Fintype.card (auxDef_12251 s.σ.g) := by
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  have hP : 8 ≤ s.σ.auxDef_1669 := by
    have := s.σ.two_le
    unfold AuxNs38.auxDef_1669
    omega
  have hy : 1 ≤ s.aux_decl_836 := by
    have : 1 ≤ s.σ.auxDef_1669 ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold AuxNs1294.aux_decl_836
    omega
  have hW : 4 * s.aux_decl_836 ≤ (8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836 := Nat.mul_le_mul_right _ (by omega)
  show s.σ.auxDef_1669 * s.β.d * (4 * s.aux_decl_836) ≤ Fintype.card (auxDef_12251 s.σ.g) * (s.σ.auxDef_1669 * s.β.d + 1) *
      ((8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836) ∧
    4 * s.aux_decl_836 + s.σ.auxDef_1669 * s.β.d ≤ Fintype.card (auxDef_12251 s.σ.g) * (s.σ.auxDef_1669 * s.β.d + 1) *
      ((8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836) ∧
    s.σ.auxDef_1669 * s.β.d * ((8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836) ≤
      Fintype.card (auxDef_12251 s.σ.g) * (s.σ.auxDef_1669 * s.β.d + 1) * ((8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836)
  generalize (8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836 = W at hW ⊢
  generalize s.σ.auxDef_1669 * s.β.d = x
  generalize s.aux_decl_836 = y at hy hW ⊢
  generalize Fintype.card (auxDef_12251 s.σ.g) = k at hk ⊢
  have h1 : (x + 1) * W ≤ k * (x + 1) * W := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ hk
  have h2 : x * W ≤ (x + 1) * W := Nat.mul_le_mul_right W (Nat.le_succ x)
  have h3 : x * (4 * y) ≤ x * W := Nat.mul_le_mul_left x hW
  have h4 : (x + 1) * (4 * y) ≤ (x + 1) * W := Nat.mul_le_mul_left (x + 1) hW
  have h5 : x ≤ x * (4 * y) := Nat.le_mul_of_pos_right x (by omega)
  refine ⟨by omega, ?_, by omega⟩
  have : (x + 1) * (4 * y) = x * (4 * y) + 4 * y := by ring
  omega

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} (C : AuxNs3311 la X e) {f : auxDef_13761 s.σ.g → X.K}

theorem coeff_prod_eq_lem_6 (hf : ∀ i, f i ∈ X.aux_sym_4787 i.1.1) (t : aux_sym_6423 s) (sc : auxDef_12251 s.σ.g → X.F)
    (l a : Fin (auxDef_6044 s.σ.g 4)) :
    C.matrixCoeffProdDef f t sc l a = ((C.aux_sym_288 (t.line l)).polyTraceDef
      ((C.aux_sym_288 (t.line l)).triv 4 (f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.aux_decl_524 f (t.line l) c) ^ (t.aux_sym_10904 l c : ℕ))).coeff (t.index l) * sc (s.auxDef_2542 a) := by
  have aux_sym_8200 : ∏ c, (sc c • C.aux_decl_524 f (t.line l) c) ^ (t.aux_sym_9169 l a c : ℕ) =
      sc (s.auxDef_2542 a) • ((C.aux_sym_288 (t.line l)).triv 4 (f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.aux_decl_524 f (t.line l) c) ^ (t.aux_sym_10904 l c : ℕ)) := by
    simp_rw [t.fld_1461, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_comm, smul_mul_assoc]
    rfl
  have hreg : (C.aux_sym_288 (t.line l)).AuxNs19 ((C.aux_sym_288 (t.line l)).triv 4 (f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩) *
      ∏ c, (sc c • C.aux_decl_524 f (t.line l) c) ^ (t.aux_sym_10904 l c : ℕ)) :=
    ((C.aux_lem_7610 hf (t.line l) (s.auxDef_2542 a)).mul
      (Frame.sum_prod_lem_13 (fun c => (C.aux_lem_7610 hf (t.line l) c).smul (sc c)) _)).1
  show ((C.aux_sym_288 (t.line l)).polyTraceDef (∏ c, (sc c • C.aux_decl_524 f (t.line l) c) ^ (t.aux_sym_9169 l a c : ℕ))).coeff
    (t.index l) = _
  rw [aux_sym_8200, Frame.aux_eq_lem_1512 hreg, coeff_smul, smul_eq_mul, mul_comm]

theorem eq_of_matrix_coeff_lem (hf : ∀ i, f i ∈ X.aux_sym_4787 i.1.1) (t : aux_sym_6423 s) {sc : auxDef_12251 s.σ.g → X.F}
    (aux_sym_9897 : ∀ a, sc (s.auxDef_2542 a) ≠ 0) {M : Matrix (Fin (auxDef_6044 s.σ.g 4)) (Fin (auxDef_6044 s.σ.g 4)) X.F}
    (hM : M * (Matrix.of fun l a => ((C.aux_sym_288 (t.line l)).polyTraceDef
      ((C.aux_sym_288 (t.line l)).triv 4 (f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.aux_decl_524 f (t.line l) c) ^ (t.aux_sym_10904 l c : ℕ))).coeff (t.index l)) = 1) :
    ∃ N, N * C.matrixCoeffProdDef f t sc = 1 ∧ ∀ a j, sc (s.auxDef_2542 a) * N a j = M a j := by
  have h_step_50472 : C.matrixCoeffProdDef f t sc = (Matrix.of fun l a => ((C.aux_sym_288 (t.line l)).polyTraceDef
      ((C.aux_sym_288 (t.line l)).triv 4 (f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.aux_decl_524 f (t.line l) c) ^ (t.aux_sym_10904 l c : ℕ))).coeff (t.index l) :
        Matrix (Fin (auxDef_6044 s.σ.g 4)) (Fin (auxDef_6044 s.σ.g 4)) X.F) *
      Matrix.diagonal fun a => sc (s.auxDef_2542 a) := by
    ext l a
    rw [Matrix.mul_diagonal, C.coeff_prod_eq_lem_6 hf]
    rfl
  refine ⟨Matrix.diagonal (fun a => (sc (s.auxDef_2542 a))⁻¹) * M, ?_, fun a j => ?_⟩
  · rw [h_step_50472, Matrix.mul_assoc, ← Matrix.mul_assoc M]
    erw [hM]
    rw [Matrix.one_mul, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (aux_sym_9897 a)
  · rw [Matrix.diagonal_mul, ← mul_assoc, mul_inv_cancel₀ (aux_sym_9897 a), one_mul]

end AuxNs3311

end aux_sym_5167.aux_sym_3096
