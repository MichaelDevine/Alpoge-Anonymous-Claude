module
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleMem
public import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq3
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq17

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [aux_sym_6047 k L]
variable {io : Type} [Fintype io] {A : aux_sym_4569 k L} {n c : ℕ} {e : io → L}

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem poly_coeff_le_lem_23 {G : k[X][Y]} {d : ℕ} (h : AuxNs5989 d G) (j : ℕ) :
    (G.coeff j).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    by_contra aux_sym_8036
    have := h i j aux_sym_8036
    omega

private theorem aeval_eval_le_of_poly_lem (P : aux_sym_360 k L) {x : L} (hx : P.1 x ≤ 1) (N : k[X]) :
    P.1 (aeval x N) ≤ 1 ∧ P.ev (aeval x N) = N.eval (P.ev x) := by
  induction N using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, eval_C]
    exact ⟨alg_hom_le_lem_19 P a, P.aux_sym_4299 (by simp)⟩
  | add p q hp hq =>
    rw [map_add, eval_add]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [P.aux_sym_3258 hp.1 hq.1, hp.2, hq.2]⟩
  | monomial m a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' h.1 hx), by rw [P.aux_sym_3137 h.1 hx, h.2]⟩

private theorem aux_le_lem_9522 (hA : A.degree = n) (hg : 2 * aux_sym_2928 k L + 1 ≤ n)
    (P : aux_sym_360 k L) : ¬aux_sym_2217 A ≤ aux_sym_2217 (A - aux_sym_283 P) := by
  intro h
  have h₁ := aux_eq_lem_11697 (D := A) (by omega)
  have h₂ := aux_eq_lem_11697 (D := A - aux_sym_283 P) (by rw [map_sub, Finsupp.degree_single]; omega)
  have hle : A - aux_sym_283 P ≤ A := sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)
  rw [aux_sym_284, le_antisymm (aux_le_lem_9854 hle) h, ← aux_sym_284, map_sub, Finsupp.degree_single] at h₂
  omega

private theorem mem_of_submodule_finset_lem_2 (hA : A.degree = n) (hg : 2 * aux_sym_2928 k L + 1 ≤ n)
    (hc : AuxNs2901 k c) (he : Submodule.span k (Set.range e) = aux_sym_2217 A) (T : Finset (aux_sym_360 k L))
    (hT : T.card ≤ c) : ∃ la : io → Fin (c + 1), ∀ P ∈ T, AuxNs2323 A (sumDef_201 e la) P := by
  obtain ⟨la, hla⟩ := mem_of_submodule_finset_lem_3 hc e T hT (fun P => aux_sym_2217 (A - aux_sym_283 P)) fun P _ => by
    rw [he]
    exact aux_le_lem_9522 hA hg P
  exact ⟨la, fun P hP => (aux_iff_lem_812 (he ▸ submodule_mem_lem_5 e la)).2 (hla P hP)⟩

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem aux_eq_lem_15901 (h_step_18558 la₁ la₂ : io → Fin (c + 1)) :
    auxDef_11738 e ![h_step_18558, la₁, la₂] = ![sumDef_201 e h_step_18558, sumDef_201 e la₁, sumDef_201 e la₂] := by
  funext i
  fin_cases i <;> rfl

theorem poly_mem_of_submodule_finset_lem {n₀ : ℕ} (hA : A.degree = n) (hg : 2 * aux_sym_2928 k L + 1 ≤ n)
    (hc : AuxNs2901 k c) (hn₀ : 1 ≤ n₀) (aux_sym_7077 : n₀ * n + n ≤ c)
    (he : Submodule.span k (Set.range e) = aux_sym_2217 A) (T : Finset (aux_sym_360 k L)) (hcard : T.card ≤ n₀) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G : k[X][Y]), AuxNs5568 A (auxDef_11738 e la) G ∧
      ∀ P ∈ T, AuxNs6688 (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) G P := by
  classical
  obtain ⟨T', hT', h_step_24792, hsub⟩ :
      ∃ T' : Finset (aux_sym_360 k L), T'.Nonempty ∧ T'.card ≤ n₀ ∧ T ⊆ T' := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · obtain ⟨P⟩ := (h_step_27901 (k := k) (F := L)).nonempty
      exact ⟨{P}, Finset.singleton_nonempty P, by simpa using hn₀, Finset.empty_subset _⟩
    · exact ⟨T, hT, hcard, subset_rfl⟩
  have h_step_13477 : n₀ ≤ c := by nlinarith
  obtain ⟨h_step_18558, h_step_51168⟩ := mem_of_submodule_finset_lem_2 hA hg hc he T' (h_step_24792.trans h_step_13477)
  obtain ⟨la₁, la₂, G, hG, h_step_52168⟩ := poly_mem_of_submodule_finset_lem_2 hA hg hc aux_sym_7077 he T' hT' h_step_24792
    (he ▸ submodule_mem_lem_5 e h_step_18558) h_step_51168
  refine ⟨![h_step_18558, la₁, la₂], G, by rw [aux_eq_lem_15901]; exact hG, fun P hP => ?_⟩
  rw [aux_eq_lem_15901]
  exact h_step_52168 P (hsub hP)

theorem poly_le_of_submodule_lem (hA : A.degree = n) (hg : 2 * aux_sym_2928 k L + 1 ≤ n)
    (hc : AuxNs2901 k c) (aux_sym_7077 : 8 * n ^ 4 ≤ c) (he : Submodule.span k (Set.range e) = aux_sym_2217 A) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G : k[X][Y]), AuxNs5568 A (auxDef_11738 e la) G ∧
      ∀ P, P.aux_sym_61 (auxDef_11738 e la 0) + A P ≤ 1 := by
  classical
  have hn : 1 ≤ n := by omega
  have aux_sym_4030 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_step_43846 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_step_24143 : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 4)
  obtain ⟨la, G, hG, -⟩ := poly_mem_of_submodule_finset_lem (c := 2 * n) (n₀ := 1) (T := ∅) hA hg
    (hc.mono (by omega)) le_rfl (by omega) he (by simp)
  have h_step_49339 : G.natDegree = n := by have := hG.poly_eq_lem_2; omega
  have aux_sym_6804 := hG.aux_sym_3472.poly_ne_zero_lem_13 hG.aux_sym_4098
  have h_step_52726 : (polyDef_142 G.natDegree G).natDegree ≤ 2 * n ^ 2 := by
    rw [← h_step_49339]
    exact poly_le_of_coeff_lem_12 (poly_coeff_le_lem_23 hG.fld_1937)
  obtain ⟨a, ha⟩ : ∃ a : Fin (2 * n ^ 2 + 1), (polyDef_142 G.natDegree G).eval (-((a : ℕ) : k)) ≠ 0 := by
    by_contra! H
    have hinj := (hc.mono (by omega : 2 * n ^ 2 ≤ c)).aux_injective_lem_2
    have hsub : (Finset.univ.image fun a : Fin (2 * n ^ 2 + 1) => -((a : ℕ) : k)) ⊆
        (polyDef_142 G.natDegree G).roots.toFinset := fun r hr => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr
      exact Multiset.mem_toFinset.2 ((mem_roots aux_sym_6804).2 (H a))
    have h₁ := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ fun a b h => hinj (neg_injective h), Finset.card_univ,
      Fintype.card_fin] at h₁
    have h₂ := (Multiset.toFinset_card_le _).trans (card_roots' (polyDef_142 G.natDegree G))
    omega
  set s := auxDef_11738 e la with hs
  set b : k := ((a : ℕ) : k) with hb
  obtain ⟨hs0, -⟩ := hG.aux_sym_356
  have aux_sym_7917 : ∀ i, (la 1 i : ℕ) + a * la 0 i < c + 1 := fun i => by
    have h₁ := (la 1 i).isLt
    have h₀ := (la 0 i).isLt
    have hlt := a.isLt
    calc (la 1 i : ℕ) + a * la 0 i ≤ 2 * n + 2 * n ^ 2 * (2 * n) := by gcongr <;> omega
      _ < c + 1 := by nlinarith
  let h_step_18558 : io → Fin (c + 1) := fun i => ⟨la 1 i + a * la 0 i, aux_sym_7917 i⟩
  have hs₀ : sumDef_201 e h_step_18558 = (auxDef_2065 s + algebraMap k L b) * s 0 := by
    rw [add_mul, auxDef_2065, div_mul_cancel₀ _ hs0]
    simp only [sumDef_201, h_step_18558, hs, auxDef_11738, hb, map_natCast, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have hxb : auxDef_2065 s + algebraMap k L b ≠ 0 := fun h =>
    alg_hom_iff_lem_7.1 hG.transcendental ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩
  have aux_sym_8036 : sumDef_201 e h_step_18558 ≠ 0 := by rw [hs₀]; exact mul_ne_zero hxb hs0
  have hbound : ∀ P : aux_sym_360 k L, P.aux_sym_61 (sumDef_201 e h_step_18558) + A P ≤ 1 := by
    intro P
    by_cases h0 : AuxNs2323 A (s 0) P
    · have hx : P.1 (auxDef_2065 s) ≤ 1 := (hG.aux_iff_lem_1540 P).2 h0
      have hxa : P.aux_sym_61 (auxDef_2065 s + algebraMap k L b) ≤ 1 := by
        by_cases hlt : P.1 (auxDef_2065 s + algebraMap k L b) < 1
        · have aux_sym_398 : P.ev (auxDef_2065 s) = -b := P.aux_sym_4299 (by rwa [map_neg, sub_neg_eq_add])
          have h_step_33668 := aeval_eval_le_of_poly_lem P hx (polyDef_142 G.natDegree G)
          have h_step_21100 : P.1 (aeval (auxDef_2065 s) (polyDef_142 G.natDegree G)) = 1 := by
            refine le_antisymm h_step_33668.1 (not_lt.1 fun hlt' => ha ?_)
            rw [← aux_sym_398, ← h_step_33668.2]
            exact (P.aux_iff_lem_914 h_step_33668.1).2 hlt'
          have h1 := (hG.aux_sym_3472.of_poly_aeval_lem_19 hx h_step_21100).alg_hom_eq_of_poly_lem_5 hG.aux_sym_3472.monic
            hG.aux_sym_3472.aeval_eq_zero hG.aux_sym_3472.aux_sym_5582
          rw [aux_sym_398, map_neg, sub_neg_eq_add] at h1
          exact h1.le
        · have h₁ : 0 ≤ P.aux_sym_61 (auxDef_2065 s + algebraMap k L b) :=
            (P.aux_lem_29087 _).2 (P.1.map_add_le hx (alg_hom_le_lem_19 P b))
          have h₂ : ¬0 < P.aux_sym_61 (auxDef_2065 s + algebraMap k L b) := fun h => hlt ((P.aux_lem_281 hxb).1 h)
          omega
      rw [hs₀, P.aux_lem_136 hxb hs0, (aux_iff_lem_1670 hs0).1 h0]
      omega
    · have h1 : AuxNs2323 A (s 1) P := (hG.free P).resolve_left h0
      have hlt : P.1 (algebraMap k L b * s 0) < P.1 (s 1) := by
        rw [map_mul, h1]
        exact (mul_le_of_le_one_left' (alg_hom_le_lem_19 P b)).trans_lt
          (lt_of_le_of_ne (exp_iff_lem_10.1 (hG.mem 0) P) h0)
      have hex : AuxNs2323 A (sumDef_201 e h_step_18558) P := by
        rw [hs₀, add_mul, auxDef_2065, div_mul_cancel₀ _ hs0, AuxNs2323,
          P.1.map_add_eq_of_lt_left hlt]
        exact h1
      rw [(aux_iff_lem_1670 aux_sym_8036).1 hex]
      omega
  obtain ⟨Z, -, aux_sym_5944⟩ := finset_card_iff_lem_9 (he ▸ submodule_mem_lem_5 e h_step_18558) aux_sym_8036
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_notMem_finset Z
  obtain ⟨la₁, la₂, G', hG', -⟩ := poly_mem_of_submodule_finset_lem_2 (n₀ := 1) hA hg hc (by omega) he {P₀}
    (Finset.singleton_nonempty _) (by simp) (he ▸ submodule_mem_lem_5 e h_step_18558) fun P hP => by
      rw [Finset.mem_singleton.1 hP]
      by_contra h
      exact hP₀ ((aux_sym_5944 P₀).2 h)
  exact ⟨![h_step_18558, la₁, la₂], G', by rw [aux_eq_lem_15901]; exact hG', hbound⟩

theorem AuxNs5568.poly_aeval_le_of_submodule_lem_2 {s : Fin 3 → L} {G : k[X][Y]} (h : AuxNs5568 A s G)
    (hA : A.degree = n) (hg : 2 * aux_sym_2928 k L + 1 ≤ n) (hc : AuxNs2901 k c) (aux_sym_7077 : 8 * n ^ 4 ≤ c)
    (he : Submodule.span k (Set.range e) = aux_sym_2217 A) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G' : k[X][Y]), AuxNs5568 A (auxDef_11738 e la) G' ∧
      ∀ P : aux_sym_360 k L, (P.1 (auxDef_2065 s) ≤ 1 ∧ P.1 (aeval (auxDef_2065 s) (polyDef_142 n G)) = 1) ∨
        AuxNs6688 (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) G' P := by
  classical
  have hn : 1 ≤ n := by omega
  have h_step_43846 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_step_24143 : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 4)
  have h_step_49339 : G.natDegree = n := by have := h.poly_eq_lem_2; omega
  have aux_sym_6804 : polyDef_142 n G ≠ 0 := h_step_49339 ▸ h.aux_sym_3472.poly_ne_zero_lem_13 h.aux_sym_4098
  have h_step_52726 : (polyDef_142 n G).natDegree ≤ 2 * n ^ 2 :=
    poly_le_of_coeff_lem_12 (h_step_49339 ▸ poly_coeff_le_lem_23 h.fld_1937)
  obtain ⟨hs0, -⟩ := h.aux_sym_356
  obtain ⟨Z₀, h_step_50784, h_step_52625⟩ := finset_card_iff_lem_9 (h.mem 0) hs0
  have h_step_28710 : ∀ r : k, ∃ Z : Finset (aux_sym_360 k L), Z.card ≤ n ∧
      ∀ P, P.1 (auxDef_2065 s) ≤ 1 → P.1 (auxDef_2065 s - algebraMap k L r) < 1 → P ∈ Z := by
    intro r
    have hfac : s 1 - algebraMap k L r * s 0 = (auxDef_2065 s - algebraMap k L r) * s 0 := by
      rw [sub_mul, auxDef_2065, div_mul_cancel₀ _ hs0]
    have hmem : s 1 - algebraMap k L r * s 0 ∈ aux_sym_2217 A := by
      rw [← Algebra.smul_def]
      exact sub_mem (h.mem 1) (Submodule.smul_mem _ r (h.mem 0))
    have hxr : auxDef_2065 s - algebraMap k L r ≠ 0 := fun h' =>
      alg_hom_iff_lem_7.1 h.transcendental ⟨r, (sub_eq_zero.1 h').symm⟩
    obtain ⟨Z, aux_sym_5944, hZ'⟩ := finset_card_iff_lem_9 hmem (by rw [hfac]; exact mul_ne_zero hxr hs0)
    refine ⟨Z, by omega, fun P hx hlt => (hZ' P).2 fun hex => hlt.ne ?_⟩
    rw [AuxNs2323, hfac, map_mul, (h.aux_iff_lem_1540 P).1 hx] at hex
    exact mul_right_cancel₀ WithZero.exp_ne_zero (hex.trans (one_mul _).symm)
  choose aux_sym_5085 h_step_28710 using h_step_28710
  let T := Z₀ ∪ (polyDef_142 n G).roots.toFinset.biUnion aux_sym_5085
  have hT : T.card ≤ 2 * n ^ 3 + n :=
    calc T.card ≤ Z₀.card + ((polyDef_142 n G).roots.toFinset.biUnion aux_sym_5085).card :=
          Finset.card_union_le _ _
      _ ≤ n + (polyDef_142 n G).roots.toFinset.card * n :=
          add_le_add (by omega) (Finset.card_biUnion_le_card_mul _ _ _ fun r _ => (h_step_28710 r).1)
      _ ≤ n + 2 * n ^ 2 * n := by
          gcongr
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h_step_52726)
      _ = 2 * n ^ 3 + n := by ring
  obtain ⟨la, G', hG', h_step_52168⟩ := poly_mem_of_submodule_finset_lem (n₀ := 2 * n ^ 3 + n) hA hg hc (by omega)
    (by nlinarith) he T hT
  refine ⟨la, G', hG', fun P => ?_⟩
  by_cases hP : P ∈ T
  · exact Or.inr (h_step_52168 P hP)
  · have h0 : AuxNs2323 A (s 0) P := by
      by_contra h0
      exact hP (Finset.mem_union_left _ ((h_step_52625 P).2 h0))
    have hx := (h.aux_iff_lem_1540 P).2 h0
    have aux_sym_398 := aeval_eval_le_of_poly_lem P hx (polyDef_142 n G)
    refine Or.inl ⟨hx, le_antisymm aux_sym_398.1 (not_lt.1 fun hlt => hP ?_)⟩
    have hr : (polyDef_142 n G).eval (P.ev (auxDef_2065 s)) = 0 := aux_sym_398.2 ▸ (P.aux_iff_lem_914 aux_sym_398.1).2 hlt
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_,
      Multiset.mem_toFinset.2 ((mem_roots aux_sym_6804).2 hr), (h_step_28710 _).2 P hx (P.aux_lem_12156 hx)⟩)

theorem poly_aeval_le_of_submodule_lem (hA : A.degree = n) (hg : 2 * aux_sym_2928 k L + 1 ≤ n) (hc : AuxNs2901 k c)
    (aux_sym_7077 : 8 * n ^ 4 ≤ c) (he : Submodule.span k (Set.range e) = aux_sym_2217 A) :
    ∃ (la la' : Fin 3 → io → Fin (c + 1)) (G G' : k[X][Y]), AuxNs5568 A (auxDef_11738 e la) G ∧
      AuxNs5568 A (auxDef_11738 e la') G' ∧ (∀ P, P.aux_sym_61 (auxDef_11738 e la 0) + A P ≤ 1) ∧
      (∀ P : aux_sym_360 k L, (P.1 (auxDef_2065 (auxDef_11738 e la)) ≤ 1 ∧
          P.1 (aeval (auxDef_2065 (auxDef_11738 e la)) (polyDef_142 n G)) = 1) ∨
        AuxNs6688 (auxDef_2065 (auxDef_11738 e la')) (auxDef_13601 (auxDef_11738 e la')) G' P) ∧
      ∀ P, AuxNs6688 (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) G P ∨
        AuxNs6688 (auxDef_2065 (auxDef_11738 e la')) (auxDef_13601 (auxDef_11738 e la')) G' P := by
  obtain ⟨la, G, hG, aux_sym_10215⟩ := poly_le_of_submodule_lem hA hg hc aux_sym_7077 he
  obtain ⟨la', G', hG', h_step_20624⟩ := hG.poly_aeval_le_of_submodule_lem_2 hA hg hc aux_sym_7077 he
  have h_step_49339 : G.natDegree = n := by have := hG.poly_eq_lem_2; omega
  refine ⟨la, la', G, G', hG, hG', aux_sym_10215, h_step_20624, fun P => (h_step_20624 P).imp_left fun hP => ?_⟩
  exact hG.aux_sym_3472.of_poly_aeval_lem_19 hP.1 (by rw [h_step_49339]; exact hP.2)

end aux_sym_5167.aux_sym_3096
