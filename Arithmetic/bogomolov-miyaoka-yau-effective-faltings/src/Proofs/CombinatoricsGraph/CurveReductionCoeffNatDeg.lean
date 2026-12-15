module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisExists
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart25
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart6

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [CoreArithmeticNs2252 k L]
variable {io : Type} [Fintype io] {A : CoreArithmeticNs1746 k L} {n c : ℕ} {e : io → L}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
private theorem coeff_nat_deg_le_lem_46 {G : k[X][Y]} {d : ℕ} (h : ArtinGaloisNs2758 d G) (j : ℕ) :
    (G.coeff j).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    by_contra coeff_ne_zero_of_val_lem
    have := h i j coeff_ne_zero_of_val_lem
    omega

private theorem combinatorics_graph_le_lem_2004 (P : CoreArithmeticNs226 k L) {x : L} (hx : P.1 x ≤ 1) (N : k[X]) :
    P.1 (aeval x N) ≤ 1 ∧ P.ev (aeval x N) = N.eval (P.ev x) := by
  induction N using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, eval_C]
    exact ⟨abs_le_lem_1042 P a, P.mvpoly_poly_eq_lem_994 (by simp)⟩
  | add p q hp hq =>
    rw [map_add, eval_add]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [P.matrix_linear_eq_lem_3936 hp.1 hq.1, hp.2, hq.2]⟩
  | monomial m a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' h.1 hx), by rw [P.matrix_linear_prop_lem_644 h.1 hx, h.2]⟩

private theorem combinatorics_graph_le_of_deg_lem_2 (hA : A.degree = n) (hg : 2 * genus k L + 1 ≤ n)
    (P : CoreArithmeticNs226 k L) : ¬matrixDef_200 A ≤ matrixDef_200 (A - IsConvexMeasureExistsPred2 P) := by
  intro h
  have h₁ := deg_eq_lem_80 (D := A) (by omega)
  have h₂ := deg_eq_lem_80 (D := A - IsConvexMeasureExistsPred2 P) (by rw [map_sub, Finsupp.degree_single]; omega)
  have hle : A - IsConvexMeasureExistsPred2 P ≤ A := sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)
  rw [tensorLiouvilleDef_12, le_antisymm (artin_galois_le_lem_3462 hle) h, ← tensorLiouvilleDef_12, map_sub, Finsupp.degree_single] at h₂
  omega

private theorem combinatorics_graph_mem_of_submodule_card_lem (hA : A.degree = n) (hg : 2 * genus k L + 1 ≤ n)
    (hc : ArtinGaloisNs1268 k c) (he : Submodule.span k (Set.range e) = matrixDef_200 A) (T : Finset (CoreArithmeticNs226 k L))
    (hT : T.card ≤ c) : ∃ la : io → Fin (c + 1), ∀ P ∈ T, ArtinGaloisNs998 A (submoduleSumDef e la) P := by
  obtain ⟨la, hla⟩ := artin_galois_mem_of_submodule_card_lem hc e T hT (fun P => matrixDef_200 (A - IsConvexMeasureExistsPred2 P)) fun P _ => by
    rw [he]
    exact combinatorics_graph_le_of_deg_lem_2 hA hg P
  exact ⟨la, fun P hP => (artin_galois_iff_lem_298 (he ▸ submodule_mem_lem_32 e la)).2 (hla P hP)⟩

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
private theorem combinatorics_graph_eq_lem_6110 (h_step_hyp_20980 la₁ la₂ : io → Fin (c + 1)) :
    artinGaloisDef_1340 e ![h_step_hyp_20980, la₁, la₂] = ![submoduleSumDef e h_step_hyp_20980, submoduleSumDef e la₁, submoduleSumDef e la₂] := by
  funext i
  fin_cases i <;> rfl

theorem combinatorics_graph_exists_of_submodule_card_lem {n₀ : ℕ} (hA : A.degree = n) (hg : 2 * genus k L + 1 ≤ n)
    (hc : ArtinGaloisNs1268 k c) (hn₀ : 1 ≤ n₀) (core_arithmetic_mem_lem_832 : n₀ * n + n ≤ c)
    (he : Submodule.span k (Set.range e) = matrixDef_200 A) (T : Finset (CoreArithmeticNs226 k L)) (hcard : T.card ≤ n₀) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G : k[X][Y]), ArtinGaloisNs2528 A (artinGaloisDef_1340 e la) G ∧
      ∀ P ∈ T, ArtinGaloisNs3078 (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) G P := by
  classical
  obtain ⟨T', hT', h_card_le_hyp_198, hsub⟩ :
      ∃ T' : Finset (CoreArithmeticNs226 k L), T'.Nonempty ∧ T'.card ≤ n₀ ∧ T ⊆ T' := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · obtain ⟨P⟩ := (h_step_hyp_31634 (k := k) (F := L)).nonempty
      exact ⟨{P}, Finset.singleton_nonempty P, by simpa using hn₀, Finset.empty_subset _⟩
    · exact ⟨T, hT, hcard, subset_rfl⟩
  have h_le_hyp_3716 : n₀ ≤ c := by nlinarith
  obtain ⟨h_step_hyp_20980, h_step_hyp_57814⟩ := combinatorics_graph_mem_of_submodule_card_lem hA hg hc he T' (h_card_le_hyp_198.trans h_le_hyp_3716)
  obtain ⟨la₁, la₂, G, hG, h_step_hyp_58940⟩ := artin_galois_exists_of_submodule_card_lem hA hg hc core_arithmetic_mem_lem_832 he T' hT' h_card_le_hyp_198
    (he ▸ submodule_mem_lem_32 e h_step_hyp_20980) h_step_hyp_57814
  refine ⟨![h_step_hyp_20980, la₁, la₂], G, by rw [combinatorics_graph_eq_lem_6110]; exact hG, fun P hP => ?_⟩
  rw [combinatorics_graph_eq_lem_6110]
  exact h_step_hyp_58940 P (hsub hP)

theorem combinatorics_graph_exists_of_submodule_deg_lem (hA : A.degree = n) (hg : 2 * genus k L + 1 ≤ n)
    (hc : ArtinGaloisNs1268 k c) (core_arithmetic_mem_lem_832 : 8 * n ^ 4 ≤ c) (he : Submodule.span k (Set.range e) = matrixDef_200 A) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G : k[X][Y]), ArtinGaloisNs2528 A (artinGaloisDef_1340 e la) G ∧
      ∀ P, P.nat_deg_exists_lem (artinGaloisDef_1340 e la 0) + A P ≤ 1 := by
  classical
  have hn : 1 ≤ n := by omega
  have complex_analytic_lt_lem_12 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_le_hyp_12202 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_step_hyp_27294 : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 4)
  obtain ⟨la, G, hG, -⟩ := combinatorics_graph_exists_of_submodule_card_lem (c := 2 * n) (n₀ := 1) (T := ∅) hA hg
    (hc.mono (by omega)) le_rfl (by omega) he (by simp)
  have h_step_hyp_55716 : G.natDegree = n := by have := hG.coeff_nat_deg_eq_lem; omega
  have val_fld_4070 := hG.CombinatoricsGraphNs350.nat_deg_ne_zero_lem_16 hG.IsMvpolyPolyExistsPred114
  have h_nat_deg_le_hyp_108 : (derivDef_84 G.natDegree G).natDegree ≤ 2 * n ^ 2 := by
    rw [← h_step_hyp_55716]
    exact nat_deg_le_of_coeff_lem_16 (coeff_nat_deg_le_lem_46 hG.nat_deg_fld_2)
  obtain ⟨a, ha⟩ : ∃ a : Fin (2 * n ^ 2 + 1), (derivDef_84 G.natDegree G).eval (-((a : ℕ) : k)) ≠ 0 := by
    by_contra! H
    have hinj := (hc.mono (by omega : 2 * n ^ 2 ≤ c)).inj_exists_lem
    have hsub : (Finset.univ.image fun a : Fin (2 * n ^ 2 + 1) => -((a : ℕ) : k)) ⊆
        (derivDef_84 G.natDegree G).roots.toFinset := fun r hr => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr
      exact Multiset.mem_toFinset.2 ((mem_roots val_fld_4070).2 (H a))
    have h₁ := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ fun a b h => hinj (neg_injective h), Finset.card_univ,
      Fintype.card_fin] at h₁
    have h₂ := (Multiset.toFinset_card_le _).trans (card_roots' (derivDef_84 G.natDegree G))
    omega
  set s := artinGaloisDef_1340 e la with hs
  set b : k := ((a : ℕ) : k) with hb
  obtain ⟨hs0, -⟩ := hG.matrix_linear_ne_zero_lem_18
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ i, (la 1 i : ℕ) + a * la 0 i < c + 1 := fun i => by
    have h₁ := (la 1 i).isLt
    have h₀ := (la 0 i).isLt
    have hlt := a.isLt
    calc (la 1 i : ℕ) + a * la 0 i ≤ 2 * n + 2 * n ^ 2 * (2 * n) := by gcongr <;> omega
      _ < c + 1 := by nlinarith
  let h_step_hyp_20980 : io → Fin (c + 1) := fun i => ⟨la 1 i + a * la 0 i, supp_coeff_le_of_mvpoly_poly_lem_80 i⟩
  have hs₀ : submoduleSumDef e h_step_hyp_20980 = (artinGaloisDef_278 s + algebraMap k L b) * s 0 := by
    rw [add_mul, artinGaloisDef_278, div_mul_cancel₀ _ hs0]
    simp only [submoduleSumDef, h_step_hyp_20980, hs, artinGaloisDef_1340, hb, map_natCast, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have hxb : artinGaloisDef_278 s + algebraMap k L b ≠ 0 := fun h =>
    artin_galois_iff_lem_116.1 hG.transcendental ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩
  have coeff_ne_zero_of_val_lem : submoduleSumDef e h_step_hyp_20980 ≠ 0 := by rw [hs₀]; exact mul_ne_zero hxb hs0
  have hbound : ∀ P : CoreArithmeticNs226 k L, P.nat_deg_exists_lem (submoduleSumDef e h_step_hyp_20980) + A P ≤ 1 := by
    intro P
    by_cases h0 : ArtinGaloisNs998 A (s 0) P
    · have hx : P.1 (artinGaloisDef_278 s) ≤ 1 := (hG.artin_galois_iff_lem_610 P).2 h0
      have hxa : P.nat_deg_exists_lem (artinGaloisDef_278 s + algebraMap k L b) ≤ 1 := by
        by_cases hlt : P.1 (artinGaloisDef_278 s + algebraMap k L b) < 1
        · have matrix_linear_eq_of_mvpoly_poly_lem_12 : P.ev (artinGaloisDef_278 s) = -b := P.mvpoly_poly_eq_lem_994 (by rwa [map_neg, sub_neg_eq_add])
          have h_step_hyp_38134 := combinatorics_graph_le_lem_2004 P hx (derivDef_84 G.natDegree G)
          have h_abs_le_hyp_118 : P.1 (aeval (artinGaloisDef_278 s) (derivDef_84 G.natDegree G)) = 1 := by
            refine le_antisymm h_step_hyp_38134.1 (not_lt.1 fun hlt' => ha ?_)
            rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← h_step_hyp_38134.2]
            exact (P.artin_galois_iff_lem_356 h_step_hyp_38134.1).2 hlt'
          have h1 := (hG.CombinatoricsGraphNs350.artin_galois_prop_of_nat_deg_lem_24 hx h_abs_le_hyp_118).artin_galois_eq_lem_3420 hG.CombinatoricsGraphNs350.monic
            hG.CombinatoricsGraphNs350.aeval_eq_zero hG.CombinatoricsGraphNs350.artin_galois_eq_lem_5068
          rw [matrix_linear_eq_of_mvpoly_poly_lem_12, map_neg, sub_neg_eq_add] at h1
          exact h1.le
        · have h₁ : 0 ≤ P.nat_deg_exists_lem (artinGaloisDef_278 s + algebraMap k L b) :=
            (P.val_eq_zero_lem_16 _).2 (P.1.map_add_le hx (abs_le_lem_1042 P b))
          have h₂ : ¬0 < P.nat_deg_exists_lem (artinGaloisDef_278 s + algebraMap k L b) := fun h => hlt ((P.val_lt_lem_2 hxb).1 h)
          omega
      rw [hs₀, P.artin_galois_ne_zero_lem_4 hxb hs0, (artin_galois_iff_lem_682 hs0).1 h0]
      omega
    · have h1 : ArtinGaloisNs998 A (s 1) P := (hG.free P).resolve_left h0
      have hlt : P.1 (algebraMap k L b * s 0) < P.1 (s 1) := by
        rw [map_mul, h1]
        exact (mul_le_of_le_one_left' (abs_le_lem_1042 P b)).trans_lt
          (lt_of_le_of_ne (artin_galois_iff_lem_392.1 (hG.mem 0) P) h0)
      have hex : ArtinGaloisNs998 A (submoduleSumDef e h_step_hyp_20980) P := by
        rw [hs₀, add_mul, artinGaloisDef_278, div_mul_cancel₀ _ hs0, ArtinGaloisNs998,
          P.1.map_add_eq_of_lt_left hlt]
        exact h1
      rw [(artin_galois_iff_lem_682 coeff_ne_zero_of_val_lem).1 hex]
      omega
  obtain ⟨Z, -, IsConvexMeasureExistsPred82⟩ := card_deg_iff_lem_4 (he ▸ submodule_mem_lem_32 e h_step_hyp_20980) coeff_ne_zero_of_val_lem
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_notMem_finset Z
  obtain ⟨la₁, la₂, G', hG', -⟩ := artin_galois_exists_of_submodule_card_lem (n₀ := 1) hA hg hc (by omega) he {P₀}
    (Finset.singleton_nonempty _) (by simp) (he ▸ submodule_mem_lem_32 e h_step_hyp_20980) fun P hP => by
      rw [Finset.mem_singleton.1 hP]
      by_contra h
      exact hP₀ ((IsConvexMeasureExistsPred82 P₀).2 h)
  exact ⟨![h_step_hyp_20980, la₁, la₂], G', by rw [combinatorics_graph_eq_lem_6110]; exact hG', hbound⟩

theorem ArtinGaloisNs2528.combinatorics_graph_le_of_submodule_deg_lem {s : Fin 3 → L} {G : k[X][Y]} (h : ArtinGaloisNs2528 A s G)
    (hA : A.degree = n) (hg : 2 * genus k L + 1 ≤ n) (hc : ArtinGaloisNs1268 k c) (core_arithmetic_mem_lem_832 : 8 * n ^ 4 ≤ c)
    (he : Submodule.span k (Set.range e) = matrixDef_200 A) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G' : k[X][Y]), ArtinGaloisNs2528 A (artinGaloisDef_1340 e la) G' ∧
      ∀ P : CoreArithmeticNs226 k L, (P.1 (artinGaloisDef_278 s) ≤ 1 ∧ P.1 (aeval (artinGaloisDef_278 s) (derivDef_84 n G)) = 1) ∨
        ArtinGaloisNs3078 (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) G' P := by
  classical
  have hn : 1 ≤ n := by omega
  have h_le_hyp_12202 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_step_hyp_27294 : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 4)
  have h_step_hyp_55716 : G.natDegree = n := by have := h.coeff_nat_deg_eq_lem; omega
  have val_fld_4070 : derivDef_84 n G ≠ 0 := h_step_hyp_55716 ▸ h.CombinatoricsGraphNs350.nat_deg_ne_zero_lem_16 h.IsMvpolyPolyExistsPred114
  have h_nat_deg_le_hyp_108 : (derivDef_84 n G).natDegree ≤ 2 * n ^ 2 :=
    nat_deg_le_of_coeff_lem_16 (h_step_hyp_55716 ▸ coeff_nat_deg_le_lem_46 h.nat_deg_fld_2)
  obtain ⟨hs0, -⟩ := h.matrix_linear_ne_zero_lem_18
  obtain ⟨Z₀, h_le_hyp_14048, h_step_hyp_59482⟩ := card_deg_iff_lem_4 (h.mem 0) hs0
  have h_step_hyp_32580 : ∀ r : k, ∃ Z : Finset (CoreArithmeticNs226 k L), Z.card ≤ n ∧
      ∀ P, P.1 (artinGaloisDef_278 s) ≤ 1 → P.1 (artinGaloisDef_278 s - algebraMap k L r) < 1 → P ∈ Z := by
    intro r
    have hfac : s 1 - algebraMap k L r * s 0 = (artinGaloisDef_278 s - algebraMap k L r) * s 0 := by
      rw [sub_mul, artinGaloisDef_278, div_mul_cancel₀ _ hs0]
    have hmem : s 1 - algebraMap k L r * s 0 ∈ matrixDef_200 A := by
      rw [← Algebra.smul_def]
      exact sub_mem (h.mem 1) (Submodule.smul_mem _ r (h.mem 0))
    have hxr : artinGaloisDef_278 s - algebraMap k L r ≠ 0 := fun h' =>
      artin_galois_iff_lem_116.1 h.transcendental ⟨r, (sub_eq_zero.1 h').symm⟩
    obtain ⟨Z, IsConvexMeasureExistsPred82, hZ'⟩ := card_deg_iff_lem_4 hmem (by rw [hfac]; exact mul_ne_zero hxr hs0)
    refine ⟨Z, by omega, fun P hx hlt => (hZ' P).2 fun hex => hlt.ne ?_⟩
    rw [ArtinGaloisNs998, hfac, map_mul, (h.artin_galois_iff_lem_610 P).1 hx] at hex
    exact mul_right_cancel₀ WithZero.exp_ne_zero (hex.trans (one_mul _).symm)
  choose CoreArithmeticNs1934 h_step_hyp_32580 using h_step_hyp_32580
  let T := Z₀ ∪ (derivDef_84 n G).roots.toFinset.biUnion CoreArithmeticNs1934
  have hT : T.card ≤ 2 * n ^ 3 + n :=
    calc T.card ≤ Z₀.card + ((derivDef_84 n G).roots.toFinset.biUnion CoreArithmeticNs1934).card :=
          Finset.card_union_le _ _
      _ ≤ n + (derivDef_84 n G).roots.toFinset.card * n :=
          add_le_add (by omega) (Finset.card_biUnion_le_card_mul _ _ _ fun r _ => (h_step_hyp_32580 r).1)
      _ ≤ n + 2 * n ^ 2 * n := by
          gcongr
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h_nat_deg_le_hyp_108)
      _ = 2 * n ^ 3 + n := by ring
  obtain ⟨la, G', hG', h_step_hyp_58940⟩ := combinatorics_graph_exists_of_submodule_card_lem (n₀ := 2 * n ^ 3 + n) hA hg hc (by omega)
    (by nlinarith) he T hT
  refine ⟨la, G', hG', fun P => ?_⟩
  by_cases hP : P ∈ T
  · exact Or.inr (h_step_hyp_58940 P hP)
  · have h0 : ArtinGaloisNs998 A (s 0) P := by
      by_contra h0
      exact hP (Finset.mem_union_left _ ((h_step_hyp_59482 P).2 h0))
    have hx := (h.artin_galois_iff_lem_610 P).2 h0
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := combinatorics_graph_le_lem_2004 P hx (derivDef_84 n G)
    refine Or.inl ⟨hx, le_antisymm matrix_linear_eq_of_mvpoly_poly_lem_12.1 (not_lt.1 fun hlt => hP ?_)⟩
    have hr : (derivDef_84 n G).eval (P.ev (artinGaloisDef_278 s)) = 0 := matrix_linear_eq_of_mvpoly_poly_lem_12.2 ▸ (P.artin_galois_iff_lem_356 matrix_linear_eq_of_mvpoly_poly_lem_12.1).2 hlt
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_,
      Multiset.mem_toFinset.2 ((mem_roots val_fld_4070).2 hr), (h_step_hyp_32580 _).2 P hx (P.schemes_curves_le_lem_178 hx)⟩)

theorem combinatorics_graph_exists_of_submodule_deg_lem_2 (hA : A.degree = n) (hg : 2 * genus k L + 1 ≤ n) (hc : ArtinGaloisNs1268 k c)
    (core_arithmetic_mem_lem_832 : 8 * n ^ 4 ≤ c) (he : Submodule.span k (Set.range e) = matrixDef_200 A) :
    ∃ (la la' : Fin 3 → io → Fin (c + 1)) (G G' : k[X][Y]), ArtinGaloisNs2528 A (artinGaloisDef_1340 e la) G ∧
      ArtinGaloisNs2528 A (artinGaloisDef_1340 e la') G' ∧ (∀ P, P.nat_deg_exists_lem (artinGaloisDef_1340 e la 0) + A P ≤ 1) ∧
      (∀ P : CoreArithmeticNs226 k L, (P.1 (artinGaloisDef_278 (artinGaloisDef_1340 e la)) ≤ 1 ∧
          P.1 (aeval (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (derivDef_84 n G)) = 1) ∨
        ArtinGaloisNs3078 (artinGaloisDef_278 (artinGaloisDef_1340 e la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) G' P) ∧
      ∀ P, ArtinGaloisNs3078 (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) G P ∨
        ArtinGaloisNs3078 (artinGaloisDef_278 (artinGaloisDef_1340 e la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) G' P := by
  obtain ⟨la, G, hG, mvpoly_poly_log_height_exists_lem_14⟩ := combinatorics_graph_exists_of_submodule_deg_lem hA hg hc core_arithmetic_mem_lem_832 he
  obtain ⟨la', G', hG', h_step_hyp_23306⟩ := hG.combinatorics_graph_le_of_submodule_deg_lem hA hg hc core_arithmetic_mem_lem_832 he
  have h_step_hyp_55716 : G.natDegree = n := by have := hG.coeff_nat_deg_eq_lem; omega
  refine ⟨la, la', G, G', hG, hG', mvpoly_poly_log_height_exists_lem_14, h_step_hyp_23306, fun P => (h_step_hyp_23306 P).imp_left fun hP => ?_⟩
  exact hG.CombinatoricsGraphNs350.artin_galois_prop_of_nat_deg_lem_24 hP.1 (by rw [h_step_hyp_55716]; exact hP.2)

end Arithmetic2.CurveReduction
