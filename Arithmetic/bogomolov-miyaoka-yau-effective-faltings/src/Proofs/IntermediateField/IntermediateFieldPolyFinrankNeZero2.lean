module
public import Proofs.IntermediateField.IntermediateFieldPolyRingHomLt
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq5

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [aux_sym_6047 k L]
variable {A : aux_sym_4569 k L} {s : Fin 3 → L} {G : k[X][Y]}

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem AuxStruct170.aux_sym_356 (h : AuxStruct170 A s) : s 0 ≠ 0 ∧ s 1 ≠ 0 := by
  have ht := h.transcendental
  refine ⟨fun e => ht ?_, fun e => ht ?_⟩ <;> simp [auxDef_2065, e, isAlgebraic_zero]

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem aux_eq_lem_1485 (D : aux_sym_4569 k L) (P : aux_sym_360 k L) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem aux_eq_lem_13889 {D : aux_sym_4569 k L} {s₀ : L} {P : aux_sym_360 k L} (h : AuxNs2323 D s₀ P) :
    P.aux_sym_61 s₀ = -D P := by
  rw [aux_sym_360.aux_sym_61, h, WithZero.log_exp]

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem aux_lem_2604 {D : aux_sym_4569 k L} {s₀ : L} {P : aux_sym_360 k L} (hs : s₀ ≠ 0)
    (h : P.aux_sym_61 s₀ = -D P) : AuxNs2323 D s₀ P := by
  rw [AuxNs2323, P.aux_eq_lem_12141 hs, h, neg_neg]

private theorem aux_eq_lem_5617 {s₀ s₁ : L} (h₀ : s₀ ≠ 0) (h₁ : s₁ ≠ 0) (m : ℕ) :
    aux_sym_3308 k (s₁ / s₀ ^ m) = aux_sym_3308 k s₁ - (m : ℤ) • aux_sym_3308 k s₀ := by
  rw [div_eq_mul_inv, aux_lem_28156 h₁ (inv_ne_zero (pow_ne_zero _ h₀)), ← zpow_natCast, ← zpow_neg,
    aux_eq_lem_4976, neg_smul, sub_eq_add_neg]

theorem aux_eq_lem_4105 {s₀ s₁ : L} (h₀ : s₀ ∈ aux_sym_2217 A) (h₁ : s₁ ∈ aux_sym_2217 A) (h_step_43780 : s₀ ≠ 0) (h_step_34968 : s₁ ≠ 0)
    (h_step_31574 : ∀ P, AuxNs2323 A s₀ P ∨ AuxNs2323 A s₁ P) : (aux_sym_3308 k (s₁ / s₀))⁻ = aux_sym_3308 k s₀ + A := by
  ext P
  have e := aux_eq_lem_5617 (k := k) h_step_43780 h_step_34968 1
  rw [pow_one] at e
  have a := (aux_iff_lem_1910 h_step_43780).1 h₀ P
  have b := (aux_iff_lem_1910 h_step_34968).1 h₁ P
  rw [aux_eq_lem_1485, e, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, aux_eq_lem_1001,
    aux_eq_lem_1001]
  rcases h_step_31574 P with c | c <;> have := aux_eq_lem_13889 c <;> simp <;> omega

theorem AuxStruct170.aux_sym_8112 (h : AuxStruct170 A s) : (aux_sym_3308 k (auxDef_2065 s))⁻ = aux_sym_3308 k (s 0) + A :=
  aux_eq_lem_4105 (h.mem 0) (h.mem 1) h.aux_sym_356.1 h.aux_sym_356.2 h.free

theorem AuxStruct170.finrank_eq_lem (h : AuxStruct170 A s) : (finrank k⟮auxDef_2065 s⟯ L : ℤ) = A.degree := by
  rw [← finrank_eq_lem_58 h.transcendental, h.aux_sym_8112, map_add, aux_lem_19154, zero_add]

theorem AuxStruct170.aux_iff_lem_1540 (h : AuxStruct170 A s) (P : aux_sym_360 k L) :
    P.1 (auxDef_2065 s) ≤ 1 ↔ AuxNs2323 A (s 0) P := by
  have e := congrArg (· P) h.aux_sym_8112
  simp only [aux_eq_lem_1485, Finsupp.add_apply, aux_eq_lem_1001] at e
  rw [← aux_sym_360.aux_lem_29087]
  constructor
  · intro hx
    exact aux_lem_2604 h.aux_sym_356.1 (by omega)
  · intro hx
    have := aux_eq_lem_13889 hx
    omega

theorem AuxStruct170.aux_iff_lem_296 (h : AuxStruct170 A s) (m : ℕ) (w : L) :
    w ∈ aux_sym_2217 ((m : ℤ) • A) ↔ w / s 0 ^ m ∈ aux_sym_2217 ((m : ℤ) • (aux_sym_3308 k (auxDef_2065 s))⁻) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [zero_div, Submodule.zero_mem]
  rw [aux_iff_lem_1617 hw, aux_iff_lem_1617 (div_ne_zero hw (pow_ne_zero _ h.aux_sym_356.1)),
    aux_eq_lem_5617 h.aux_sym_356.1 hw, h.aux_sym_8112, smul_add]
  abel_nf

theorem AuxStruct170.aux_mem_lem_1952 (h : AuxStruct170 A s) : auxDef_13601 s ∈ aux_sym_2217 (aux_sym_3308 k (auxDef_2065 s))⁻ := by
  simpa [auxDef_13601] using (h.aux_iff_lem_296 1 (s 2)).1 (by simpa using h.mem 2)

theorem AuxStruct170.aux_exists_lem_545 (h : AuxStruct170 A s) (hn : (A.degree : k) ≠ 0) :
    ∃ G, AuxNs5568 A s G := by
  have hsep : auxDef_12956 k (auxDef_2065 s) := of_finrank_lem_13 h.transcendental
    h.aux_sym_5582 (by rwa [← Int.cast_natCast, h.finrank_eq_lem])
  obtain ⟨G, hG, hd⟩ := poly_exists_lem_5 hsep h.aux_sym_5582 h.aux_mem_lem_1952
  exact ⟨G, h, hG, hd, hsep⟩

theorem AuxNs5568.poly_eq_lem_2 (h : AuxNs5568 A s G) : (G.natDegree : ℤ) = A.degree := by
  rw [h.aux_sym_3472.natDegree_eq, h.finrank_eq_lem]

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem AuxNs5568.aux_ne_zero_lem_223 (h : AuxNs5568 A s G) : polyDef_216 s G ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ h.aux_sym_356.1) (h.aux_sym_3472.aux_iff_lem_940.2 h.aux_sym_4098)

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem AuxNs5568.poly_eq_lem_22 (h : AuxNs5568 A s G) :
    polyDef_216 s G = s 0 * aux_decl_932 (G.natDegree - 1) (derivative G) (s 0) (s 1) (s 2) := by
  rw [h.fld_1937.aux_lem_224.aux_lem_15212 h.aux_sym_356.1, polyDef_216, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel h.aux_sym_3472.poly_lt_lem]
  rfl

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem aux_mem_lem_446 {u : L} (hu : u ∈ aux_sym_2217 A) (i : ℕ) : u ^ i ∈ aux_sym_2217 ((i : ℤ) • A) := by
  induction i with
  | zero => simpa using exp_iff_lem_10.2 fun P => by simp
  | succ i ih => simpa [pow_succ, add_smul] using aux_mem_lem_1376 ih hu

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem mem_of_poly_lem_10 {w u v : L} (hw : w ∈ aux_sym_2217 A) (hu : u ∈ aux_sym_2217 A) (aux_sym_6589 : v ∈ aux_sym_2217 A) (d : ℕ)
    (q : k[X][Y]) : aux_decl_932 d q w u v ∈ aux_sym_2217 ((d : ℤ) • A) := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  simp only [Finset.mem_range] at hi hj
  rw [mul_assoc, mul_assoc, ← Algebra.smul_def, ← mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  have e : (i : ℤ) • A + (j : ℤ) • A + ((d - i - j : ℕ) : ℤ) • A = (d : ℤ) • A := by
    rw [← add_smul, ← add_smul]
    congr 1
    omega
  exact e ▸ aux_mem_lem_1376 (aux_mem_lem_1376 (aux_mem_lem_446 hu i) (aux_mem_lem_446 aux_sym_6589 j)) (aux_mem_lem_446 hw _)

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem AuxNs5568.poly_mem_lem_16 (h : AuxNs5568 A s G) :
    polyDef_216 s G ∈ aux_sym_2217 ((G.natDegree : ℤ) • A) := by
  have e : A + ((G.natDegree - 1 : ℕ) : ℤ) • A = (G.natDegree : ℤ) • A := by
    have := h.aux_sym_3472.poly_lt_lem
    rw [show ((G.natDegree : ℕ) : ℤ) = 1 + ((G.natDegree - 1 : ℕ) : ℤ) by omega, add_smul, one_smul]
  rw [h.poly_eq_lem_22, ← e]
  exact aux_mem_lem_1376 (h.mem 0) (mem_of_poly_lem_10 (h.mem 0) (h.mem 1) (h.mem 2) _ _)

theorem AuxNs5568.poly_iff_lem_4 (h : AuxNs5568 A s G) (P : aux_sym_360 k L) :
    AuxNs2323 ((G.natDegree : ℤ) • A) (polyDef_216 s G) P ↔ AuxNs6688 (auxDef_2065 s) (auxDef_13601 s) G P := by
  set n := G.natDegree
  set gy := aevalAeval (auxDef_2065 s) (auxDef_13601 s) (derivative G)
  have hn := h.aux_sym_3472.poly_lt_lem
  have h0 := h.aux_sym_356.1
  have hg : gy ≠ 0 := h.aux_sym_3472.aux_iff_lem_940.2 h.aux_sym_4098
  have h_step_52989 : s 0 ^ (n - 1) * gy ∈ aux_sym_2217 (((n - 1 : ℕ) : ℤ) • A) := by
    have := mem_of_poly_lem_10 (h.mem 0) (h.mem 1) (h.mem 2) (n - 1) (derivative G)
    rwa [h.fld_1937.aux_lem_224.aux_lem_15212 h0] at this
  have b₀ := (aux_iff_lem_1910 h0).1 (h.mem 0) P
  have b₁ := (aux_iff_lem_1910 (mul_ne_zero (pow_ne_zero _ h0) hg)).1 h_step_52989 P
  have o₁ : P.aux_sym_61 (s 0 ^ (n - 1) * gy) = ((n - 1 : ℕ) : ℤ) * P.aux_sym_61 (s 0) + P.aux_sym_61 gy := by
    rw [P.aux_lem_136 (pow_ne_zero _ h0) hg, ← zpow_natCast, P.aux_eq_lem_11419]
  have o : P.aux_sym_61 (polyDef_216 s G) = (n : ℤ) * P.aux_sym_61 (s 0) + P.aux_sym_61 gy := by
    rw [polyDef_216, P.aux_lem_136 (pow_ne_zero _ h0) hg, ← zpow_natCast, P.aux_eq_lem_11419]
  have hgy : P.1 gy = 1 ↔ P.aux_sym_61 gy = 0 := by
    rw [P.aux_eq_lem_12141 hg, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]
  rw [AuxNs6688, h.aux_iff_lem_1540, hgy]
  simp only [Finsupp.smul_apply, smul_eq_mul] at b₁ ⊢
  have cn : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  rw [cn] at o₁ b₁
  constructor
  · intro hx
    have e := aux_eq_lem_13889 hx
    simp only [Finsupp.smul_apply, smul_eq_mul] at e
    have a₀ : P.aux_sym_61 (s 0) = -A P := by nlinarith
    refine ⟨aux_lem_2604 h0 a₀, ?_⟩
    rw [a₀] at o o₁
    linarith
  · rintro ⟨hx, hy⟩
    refine aux_lem_2604 (h.aux_ne_zero_lem_223) ?_
    rw [o, aux_eq_lem_13889 hx, hy]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    ring

theorem AuxNs5568.poly_lt_lem_5 (h : AuxNs5568 A s G) {m : ℕ} {w : L}
    (hw : w ∈ aux_sym_2217 ((m : ℤ) • A)) :
    ∃ q : k[X][Y], q.degree < G.natDegree ∧ AuxNs5989 (m + G.natDegree - 1) q ∧
      w * aux_decl_932 (G.natDegree - 1) (derivative G) (s 0) (s 1) (s 2) =
        aux_decl_932 (m + G.natDegree - 1) q (s 0) (s 1) (s 2) := by
  have h0 := h.aux_sym_356.1
  obtain ⟨q, hq, hd, e⟩ := h.aux_sym_3472.poly_lt_lem_7 h.fld_1937 h.aux_sym_4098
    ((h.aux_iff_lem_296 m w).1 hw)
  refine ⟨q, hq, hd, ?_⟩
  rw [h.fld_1937.aux_lem_224.aux_lem_15212 h0, hd.aux_lem_15212 h0, ← auxDef_2065, ← auxDef_13601, ← e,
    Nat.add_sub_assoc h.aux_sym_3472.poly_lt_lem, pow_add]
  field_simp

end aux_sym_5167.aux_sym_3096
