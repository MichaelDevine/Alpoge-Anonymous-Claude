module
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleLe3

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [aux_sym_6047 k L]
variable {A : aux_sym_4569 k L} {n : ℕ}

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem aux_mem_lem_933 {w : L} (hw : w ∈ aux_sym_2217 A) (j : ℕ) : w ^ j ∈ aux_sym_2217 ((j : ℤ) • A) := by
  induction j with
  | zero => simp [exp_iff_lem_10]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact aux_mem_lem_1376 ih hw

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem prod_mem_lem_17 {io : Type} {e : io → L} (he : ∀ a, e a ∈ aux_sym_2217 A) (d : io →₀ ℕ) :
    d.prod (fun a j => e a ^ j) ∈ aux_sym_2217 ((d.degree : ℤ) • A) := by
  refine Finsupp.induction d (by simp [exp_iff_lem_10]) fun a b f _ _ ih => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), map_add,
    Nat.cast_add, add_smul, Finsupp.degree_single]
  simpa using aux_mem_lem_1376 (aux_mem_lem_933 (he a) b) ih

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem aux_le_lem_3818 {io : Type} {e : io → L} (he : ∀ a, e a ∈ aux_sym_2217 A) (m : ℕ) :
    submoduleDef_18 k e m ≤ aux_sym_2217 ((m : ℤ) • A) := by
  rw [submoduleDef_18, MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  change MvPolynomial.aeval e (MvPolynomial.monomial d 1) ∈ aux_sym_2217 _
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, ← (hd : d.degree = m)]
  exact prod_mem_lem_17 he d

private theorem AuxNs5568.poly_eq_lem_162 {s : Fin 3 → L} {G : k[X][Y]}
    (h : AuxNs5568 A s G) (hn : 1 ≤ G.natDegree) {m : ℕ} {w : L} (hw : w ∈ aux_sym_2217 ((m : ℤ) • A)) :
    ∃ q : k[X][Y], AuxNs5989 (m + G.natDegree) q ∧
      w * polyDef_216 s G = aux_decl_932 (m + G.natDegree) q (s 0) (s 1) (s 2) := by
  obtain ⟨q, -, hq, he⟩ := h.poly_lt_lem_5 hw
  have h0 := h.toAuxStruct170.aux_sym_356.1
  have hq' := hq.mono (Nat.sub_le (m + G.natDegree) 1)
  refine ⟨q, hq', ?_⟩
  rw [h.poly_eq_lem_22, mul_left_comm, he, hq.aux_lem_15212 h0, hq'.aux_lem_15212 h0, ← mul_assoc,
    ← pow_succ', Nat.sub_add_cancel (by omega)]

private theorem eq_of_poly_lem_223 {s s' : Fin 3 → L} {G G' : k[X][Y]}
    (h : AuxNs5568 A s G) (h' : AuxNs5568 A s' G') (hA : A.degree = n)
    (hg : 2 * aux_sym_2928 k L + 1 ≤ n)
    (hcov : ∀ P, AuxNs6688 (auxDef_2065 s) (auxDef_13601 s) G P ∨ AuxNs6688 (auxDef_2065 s') (auxDef_13601 s') G' P)
    {j m : ℕ} (hm : 2 * j * n + 1 ≤ m) {w : L} (hw : w ∈ aux_sym_2217 ((m : ℤ) • A)) :
    ∃ al ∈ aux_sym_2217 (((m - j * n : ℕ) : ℤ) • A), ∃ h_step_41827 ∈ aux_sym_2217 (((m - j * n : ℕ) : ℤ) • A),
      w = polyDef_216 s G ^ j * al + polyDef_216 s' G' ^ j * h_step_41827 := by
  have aux_sym_5406 {t : Fin 3 → L} {F : k[X][Y]} (ht : AuxNs5568 A t F) :
      F.natDegree = n ∧ polyDef_216 t F ^ j ∈ aux_sym_2217 (((j * n : ℕ) : ℤ) • A) ∧
        ∀ P, AuxNs6688 (auxDef_2065 t) (auxDef_13601 t) F P →
          AuxNs2323 (((j * n : ℕ) : ℤ) • A) (polyDef_216 t F ^ j) P := by
    have hF : F.natDegree = n := by have := ht.poly_eq_lem_2; omega
    refine ⟨hF, ?_, fun P hP => ?_⟩
    · have := aux_mem_lem_933 ht.poly_mem_lem_16 j
      rwa [smul_smul, hF, ← Nat.cast_mul] at this
    · have := ((ht.poly_iff_lem_4 P).2 hP).pow j
      rwa [smul_smul, hF, ← Nat.cast_mul] at this
  obtain ⟨-, hH, h_step_39941⟩ := aux_sym_5406 h
  obtain ⟨-, h_step_47210, h_step_51873⟩ := aux_sym_5406 h'
  have hg' : (2 * aux_sym_2928 k L + 1 : ℤ) ≤ n := by exact_mod_cast hg
  have hm' : (2 * j * n + 1 : ℤ) ≤ m := by exact_mod_cast hm
  have aux_sym_8921 : 2 * (aux_sym_2928 k L : ℤ) - 1 ≤
      ((m : ℤ) • A - ((j * n : ℕ) : ℤ) • A - ((j * n : ℕ) : ℤ) • A).degree := by
    simp only [map_sub, map_zsmul, hA, smul_eq_mul]
    push_cast
    nlinarith
  have hD : (m : ℤ) • A - ((j * n : ℕ) : ℤ) • A = ((m - j * n : ℕ) : ℤ) • A := by
    rw [← sub_smul, Nat.cast_sub (by nlinarith)]
  obtain ⟨_, ⟨al, aux_sym_8854, rfl⟩, _, ⟨h_step_41827, h_step_18938, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((linear_map_eq_lem_52 hH h_step_47210 (pow_ne_zero _ h.aux_ne_zero_lem_223)
      (pow_ne_zero _ h'.aux_ne_zero_lem_223) (fun P => (hcov P).imp (h_step_39941 P) (h_step_51873 P)) aux_sym_8921).le hw)
  rw [hD] at aux_sym_8854 h_step_18938
  exact ⟨al, aux_sym_8854, h_step_41827, h_step_18938, rfl⟩

theorem aux_lem_3018 {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : AuxNs5568 A s G)
    (h' : AuxNs5568 A s' G') (hA : A.degree = n) (hg : 2 * aux_sym_2928 k L + 1 ≤ n)
    (hcov : ∀ P, AuxNs6688 (auxDef_2065 s) (auxDef_13601 s) G P ∨ AuxNs6688 (auxDef_2065 s') (auxDef_13601 s') G' P) {m : ℕ}
    (hm : 4 * n + 1 ≤ m) {w : L} (hw : w ∈ aux_sym_2217 ((m : ℤ) • A)) :
    ∃ q q' : k[X][Y], AuxNs5989 (m - n) q ∧ AuxNs5989 (m - n) q' ∧
      w = aux_decl_932 (m - n) q (s 0) (s 1) (s 2) * polyDef_216 s G +
        aux_decl_932 (m - n) q' (s' 0) (s' 1) (s' 2) * polyDef_216 s' G' := by
  obtain ⟨al, aux_sym_8854, h_step_41827, h_step_18938, rfl⟩ := eq_of_poly_lem_223 h h' hA hg hcov (j := 2) (by omega) hw
  have hN : G.natDegree = n := by have := h.poly_eq_lem_2; omega
  have hN' : G'.natDegree = n := by have := h'.poly_eq_lem_2; omega
  obtain ⟨q, hq, he⟩ := h.poly_eq_lem_162 (by omega) aux_sym_8854
  obtain ⟨q', hq', aux_sym_7719⟩ := h'.poly_eq_lem_162 (by omega) h_step_18938
  rw [hN, show m - 2 * n + n = m - n by omega] at hq he
  rw [hN', show m - 2 * n + n = m - n by omega] at hq' aux_sym_7719
  refine ⟨q, q', hq, hq', ?_⟩
  rw [← he, ← aux_sym_7719]
  ring

theorem poly_eq_lem_187 {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : AuxNs5568 A s G)
    (h' : AuxNs5568 A s' G') (hA : A.degree = n) (hg : 2 * aux_sym_2928 k L + 1 ≤ n)
    (hcov : ∀ P, AuxNs6688 (auxDef_2065 s) (auxDef_13601 s) G P ∨ AuxNs6688 (auxDef_2065 s') (auxDef_13601 s') G' P) {m : ℕ}
    (hm : 2 * n + 1 ≤ m) {w : L} (hw : w ∈ aux_sym_2217 ((m : ℤ) • A)) :
    ∃ q q' : k[X][Y], AuxNs5989 m q ∧ AuxNs5989 m q' ∧
      w = aux_decl_932 m q (s 0) (s 1) (s 2) + aux_decl_932 m q' (s' 0) (s' 1) (s' 2) := by
  obtain ⟨al, aux_sym_8854, h_step_41827, h_step_18938, rfl⟩ := eq_of_poly_lem_223 h h' hA hg hcov (j := 1) (by omega) hw
  have hN : G.natDegree = n := by have := h.poly_eq_lem_2; omega
  have hN' : G'.natDegree = n := by have := h'.poly_eq_lem_2; omega
  obtain ⟨q, hq, he⟩ := h.poly_eq_lem_162 (by omega) aux_sym_8854
  obtain ⟨q', hq', aux_sym_7719⟩ := h'.poly_eq_lem_162 (by omega) h_step_18938
  rw [hN, show m - 1 * n + n = m by omega] at hq he
  rw [hN', show m - 1 * n + n = m by omega] at hq' aux_sym_7719
  refine ⟨q, q', hq, hq', ?_⟩
  rw [← he, ← aux_sym_7719]
  ring

theorem eq_of_submodule_lem_10 {io : Type} [Fintype io] {e : io → L} (hA : A.degree = n)
    (hg : 2 * aux_sym_2928 k L + 1 ≤ n) (hc : AuxNs2901 k (8 * n ^ 4))
    (he : Submodule.span k (Set.range e) = aux_sym_2217 A) {m : ℕ} (hm : 2 * n + 1 ≤ m) :
    submoduleDef_18 k e m = aux_sym_2217 ((m : ℤ) • A) := by
  have aux_sym_7719 : ∀ a, e a ∈ aux_sym_2217 A := fun a => by
    rw [← he]
    exact Submodule.subset_span ⟨a, rfl⟩
  refine le_antisymm (aux_le_lem_3818 aux_sym_7719 m) fun w hw => ?_
  obtain ⟨la, la', G, G', h, h', -, -, hcov⟩ := poly_aeval_le_of_submodule_lem (e := e) hA hg hc le_rfl he
  obtain ⟨q, q', -, -, rfl⟩ := poly_eq_lem_187 h h' hA hg hcov hm hw
  have hmem (la : Fin 3 → io → Fin (8 * n ^ 4 + 1)) (i : Fin 3) :
      auxDef_11738 e la i ∈ submoduleDef_18 k e 1 := by
    rw [submodule_eq_lem_32]
    exact submodule_mem_lem_5 e (la i)
  exact add_mem (mem_of_poly_lem_16 (hmem la 0) (hmem la 1) (hmem la 2) m q)
    (mem_of_poly_lem_16 (hmem la' 0) (hmem la' 1) (hmem la' 2) m q')

theorem eq_of_submodule_lem_49 {io : Type} [Fintype io] {e : io → L} (hA : A.degree = n)
    (hg : 2 * aux_sym_2928 k L + 1 ≤ n) (hc : AuxNs2901 k (8 * n ^ 4))
    (he : Submodule.span k (Set.range e) = aux_sym_2217 A) {u v N : ℕ} {U V : L}
    (hU : U ∈ aux_sym_2217 ((u : ℤ) • A)) (hV : V ∈ aux_sym_2217 ((v : ℤ) • A)) (h_step_23455 : U ≠ 0) (hV0 : V ≠ 0)
    (h_step_31574 : ∀ P, AuxNs2323 ((u : ℤ) • A) U P ∨ AuxNs2323 ((v : ℤ) • A) V P)
    (hN : u + v + 2 * n + 1 ≤ N) {w : L} (hw : w ∈ aux_sym_2217 ((N : ℤ) • A)) :
    ∃ b ∈ submoduleDef_18 k e (N - u), ∃ b' ∈ submoduleDef_18 k e (N - v), w = b * U + b' * V := by
  have hg' : (2 * aux_sym_2928 k L + 1 : ℤ) ≤ n := by exact_mod_cast hg
  have hN' : (u + v + 2 * n + 1 : ℤ) ≤ N := by exact_mod_cast hN
  have aux_sym_8921 : 2 * (aux_sym_2928 k L : ℤ) - 1 ≤ ((N : ℤ) • A - (u : ℤ) • A - (v : ℤ) • A).degree := by
    simp only [map_sub, map_zsmul, hA, smul_eq_mul]
    nlinarith
  obtain ⟨_, ⟨b, hb, rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 ((linear_map_eq_lem_52 hU hV h_step_23455 hV0 h_step_31574 aux_sym_8921).le hw)
  have hsub (t : ℕ) (ht : t ≤ N) : (N : ℤ) • A - (t : ℤ) • A = ((N - t : ℕ) : ℤ) • A := by
    rw [← sub_smul, Nat.cast_sub ht]
  rw [hsub u (by omega)] at hb
  rw [hsub v (by omega)] at hb'
  refine ⟨b, ?_, b', ?_, by simp only [LinearMap.mulLeft_apply]; ring⟩
  · rwa [eq_of_submodule_lem_10 hA hg hc he (by omega)]
  · rwa [eq_of_submodule_lem_10 hA hg hc he (by omega)]

end aux_sym_5167.aux_sym_3096
