import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace MatrixLinearNs1826

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}


theorem log_iff_lem_14 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y ↔ y ≤ x := by
  unfold matrixLinearDef_900
  rw [neg_le_neg_iff, Real.log_le_log_iff (by exact_mod_cast hy) (by exact_mod_cast hx)]
  exact_mod_cast Iff.rfl

theorem artin_galois_eq_of_sum_lem_26 {r : ℕ} (v : Fin r → Ω) : ∑ i, v i • (1 : Matrix (Fin r) (Fin r) Ω) i = v := by
  ext j
  simp [Finset.sum_apply, Matrix.one_apply]

theorem matrix_linear_le_lem_480 (s δ J : ℝ) (hδ : 0 < δ) (matrix_eq_zero_lem_168 : -s < J) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ s + q * J ∧ s + q * J ≤ max 0 s + δ := by
  by_cases hs : 0 ≤ s
  · exact ⟨0, le_rfl, zero_le_one, by simpa using hs, by simp [hs, hδ.le]⟩
  replace hs := not_le.1 hs
  have h_lt_hyp_1466 : 0 < J := by linarith
  have ha : -s / J < min 1 ((-s + δ) / J) := by
    refine lt_min ?_ ?_
    · rw [div_lt_one h_lt_hyp_1466]; exact matrix_eq_zero_lem_168
    · exact div_lt_div_of_pos_right (by linarith) h_lt_hyp_1466
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := exists_rat_btwn ha
  have h1 : -s < q * J := by rwa [div_lt_iff₀ h_lt_hyp_1466] at polynomial_rings_eq_lem_774
  have h2 : (q : ℝ) * J < -s + δ := by
    have := (lt_min_iff.1 norm_le_lem_540).2
    rwa [lt_div_iff₀ h_lt_hyp_1466] at this
  have h0 : (0 : ℝ) < q := lt_trans (div_pos (by linarith) h_lt_hyp_1466) polynomial_rings_eq_lem_774
  refine ⟨q, by exact_mod_cast h0.le, by exact_mod_cast (lt_min_iff.1 norm_le_lem_540).1.le, by linarith, ?_⟩
  rw [max_eq_left hs.le]
  linarith

theorem submodule_iff_lem_2 (c : L) : t - algebraMap L Ω c ∈ (CoreArithmeticNs172.IsWittSubspaceLePred2 : CoreArithmeticNs172 L t).1 := by
  have h := (⊥ : IntermediateField L⟮t⟯ Ω).algebraMap_mem
    ((⟨t, IntermediateField.mem_adjoin_simple_self L t⟩ : L⟮t⟯) - ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩)
  simp only [map_sub] at h
  exact h

theorem matrix_linear_eq_lem_12534 (b : ArtinGaloisDefsNs6 L t) {c c' : L} (h : b.1 (t - algebraMap L Ω c) < 1)
    (h' : b.1 (t - algebraMap L Ω c') < 1) : c = c' := by
  by_contra coeff_ne_zero_of_val_lem
  have e := b.core_arithmetic_le_lem_50 (sub_ne_zero.2 (Ne.symm coeff_ne_zero_of_val_lem))
  have : b.1 (algebraMap L Ω (c' - c)) < 1 := by
    have : algebraMap L Ω (c' - c) = (t - algebraMap L Ω c) - (t - algebraMap L Ω c') := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (b.1.map_sub _ _) (max_lt h h')
  exact absurd e this.ne

theorem matrix_linear_lt_of_card_lem_2 (hB : CoreArithmeticValuesNs L t) (mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t) {p : ArtinGaloisDefsNs6 L t → Prop} (hp : WittSubspaceNs266 p) (J : ℕ) :
    ∃ T : Finset L, T.card = J ∧ ∀ c ∈ T, ∀ b : ArtinGaloisDefsNs6 L t, b.1 (t - algebraMap L Ω c) < 1 → p b := by
  obtain ⟨s, hs⟩ := mvpolyPolySumDef_62.finite CoreArithmeticNs172.IsWittSubspaceLePred2 p hp
  have hfin : {c : L | ∃ b' ∈ s, b'.1 (t - algebraMap L Ω c) < 1}.Finite := by
    have h1 : (⋃ b' ∈ (s : Set (ArtinGaloisDefsNs6 L t)), {c : L | b'.1 (t - algebraMap L Ω c) < 1}).Finite :=
      s.finite_toSet.biUnion fun b' _ => Set.Subsingleton.finite fun c hc c' hc' => matrix_linear_eq_lem_12534 b' hc hc'
    refine h1.subset ?_
    rintro c ⟨b', hb', h⟩
    exact Set.mem_biUnion hb' h
  have := hB.char
  have : Infinite L := CharZero.infinite L
  obtain ⟨T, hT, hc⟩ := hfin.infinite_compl.exists_subset_card_eq J
  refine ⟨T, hc, fun c h_card_hyp_30 b hb => (hs b).resolve_right ?_⟩
  rintro ⟨b', hb', e⟩
  exact hT h_card_hyp_30 ⟨b', hb', by rwa [← e _ (submodule_iff_lem_2 c)]⟩



def polynomial_rings_eq_lem_76 (t : Ω) (T : Finset L) : Ω := ∏ c ∈ T, (t - algebraMap L Ω c)

theorem matrix_linear_exists_lem_860 (hB : CoreArithmeticValuesNs L t) (T : Finset L) : polynomial_rings_eq_lem_76 t T ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun c _ => sub_ne_zero.2 fun h => hB.trans ?_
  rw [h]
  exact isAlgebraic_algebraMap c

theorem matrix_linear_exists_lem_1116 (b : ArtinGaloisDefsNs6 L t) (T : Finset L) (h : b.1 (polynomial_rings_eq_lem_76 t T) < 1) : ∃ c ∈ T,
    b.1 (t - algebraMap L Ω c) < 1 ∧ b.1 (polynomial_rings_eq_lem_76 t T) = b.1 (t - algebraMap L Ω c) ∧ b.1 t ≤ 1 := by
  obtain ⟨c, hc, hlt⟩ : ∃ c ∈ T, b.1 (t - algebraMap L Ω c) < 1 := by
    by_contra hn
    push Not at hn
    refine absurd h (not_lt.2 ?_)
    rw [polynomial_rings_eq_lem_76, map_prod]
    exact Finset.one_le_prod hn
  refine ⟨c, hc, hlt, ?_, ?_⟩
  · rw [polynomial_rings_eq_lem_76, map_prod, ← Finset.mul_prod_erase T _ hc, Finset.prod_eq_one, mul_one]
    intro c' hc'
    have coeff_ne_zero_of_val_lem : c ≠ c' := (Finset.ne_of_mem_erase hc').symm
    have e : t - algebraMap L Ω c' = (t - algebraMap L Ω c) + algebraMap L Ω (c - c') := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right, b.core_arithmetic_le_lem_50 (sub_ne_zero.2 coeff_ne_zero_of_val_lem)]
    rwa [b.core_arithmetic_le_lem_50 (sub_ne_zero.2 coeff_ne_zero_of_val_lem)]
  · have e := b.1.map_add (t - algebraMap L Ω c) (algebraMap L Ω c)
    rw [sub_add_cancel] at e
    exact e.trans (max_le hlt.le (b.artin_galois_exists_lem_4 c))

theorem zmod_eq_lem_268 (b : ArtinGaloisDefsNs6 L t) (T : Finset L) :
    matrixLinearDef_900 (b.1 (polynomial_rings_eq_lem_76 t T)) - T.card * matrixLinearDef_900 (max 1 (b.1 t)) = if b.1 (polynomial_rings_eq_lem_76 t T) < 1 then matrixLinearDef_900 (b.1 (polynomial_rings_eq_lem_76 t T)) else 0 := by
  split_ifs with h
  · obtain ⟨c, -, -, -, ht⟩ := matrix_linear_exists_lem_1116 b T h
    simp [max_eq_left ht, matrix_linear_eq_zero_lem_146]
  by_cases ht : b.1 t ≤ 1
  · have hle : b.1 (polynomial_rings_eq_lem_76 t T) ≤ 1 := by
      rw [polynomial_rings_eq_lem_76, map_prod]
      exact Finset.prod_le_one fun c _ => b.1.map_sub_le ht (b.artin_galois_exists_lem_4 c)
    have e : b.1 (polynomial_rings_eq_lem_76 t T) = 1 := le_antisymm hle (not_lt.1 h)
    simp [e, max_eq_left ht, matrix_linear_eq_zero_lem_146]
  · push Not at ht
    have e : b.1 (polynomial_rings_eq_lem_76 t T) = b.1 t ^ T.card := by
      rw [polynomial_rings_eq_lem_76, map_prod, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun c _ => Valuation.map_sub_eq_of_lt_left _ ?_
      exact lt_of_le_of_lt (b.artin_galois_exists_lem_4 c) ht
    rw [e, card_eq_lem_550, max_eq_right ht.le]
    ring



variable {r : ℕ}

theorem matrix_le_of_submodule_lem (k : ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) {ν : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0}
    (hν : MatrixLinearLocalNs ν (⊤ : Submodule Ω (Fin r → Ω))) (κ : Fin r → Ω) :
    WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => MatrixLinearNs1310 b.1 (ν b) (1 : Matrix (Fin r) (Fin r) Ω) ∧ ∀ i, b.1 (κ i) ≤ 1 := by
  have dl := k.val_fld_1726.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  have mvpoly_poly_submodule_exists_lem_6 : Submodule.span Ω (Set.range (1 : Matrix (Fin r) (Fin r) Ω)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    rw [← artin_galois_eq_of_sum_lem_26 v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent Ω (1 : Matrix (Fin r) (Fin r) Ω) := by
    have e : (1 : Matrix (Fin r) (Fin r) Ω) = ⇑(Pi.basisFun Ω (Fin r)) := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e]
    exact (Pi.basisFun Ω (Fin r)).linearIndependent
  have h1 := (dl.basis ν r (1 : Matrix (Fin r) (Fin r) Ω) (by rw [mvpoly_poly_submodule_exists_lem_6]; exact hν) hli).2.2.2
  have h2 := artin_galois_ne_zero_lem_380 (k.artin_galois_eq_lem_4804 hB) (Finset.univ.image κ)
  exact matrix_linear_eq_lem_9138 ((k.artin_galois_eq_lem_4804 hB).both _ _ h1 h2) fun b hb =>
    ⟨hb.1, fun i => (hb.2 (κ i) (Finset.mem_image_of_mem κ (Finset.mem_univ i))).1⟩

theorem polynomial_rings_ne_zero_lem_2 (hB : CoreArithmeticValuesNs L t) (π : Ω) (q : ℚ) : ∃ u : Ω, u ^ q.den = π ^ q.num.toNat := by
  have := hB.closed
  exact IsAlgClosed.exists_pow_nat_eq _ q.den_pos

theorem matrix_linear_ne_zero_lem_818 {π u : Ω} {q : ℚ} (hπ : π ≠ 0) (hu : u ^ q.den = π ^ q.num.toNat) : u ≠ 0 := by
  rintro rfl
  rw [zero_pow q.den_pos.ne'] at hu
  exact pow_ne_zero _ hπ hu.symm

theorem matrix_linear_eq_lem_6552 {b : Valuation Ω ℝ≥0} {π u : Ω} {q : ℚ} (hq : 0 ≤ q) (hu : u ^ q.den = π ^ q.num.toNat) :
    matrixLinearDef_900 (b u) = q * matrixLinearDef_900 (b π) := by
  have h := congrArg (fun x => matrixLinearDef_900 (b x)) hu
  simp only [map_pow, card_eq_lem_550] at h
  have hn : ((q.num.toNat : ℕ) : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
  rw [hn] at h
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd.ne']
  linarith

theorem norm_sum_le_lem_58 {b : Valuation Ω ℝ≥0} {π u : Ω} {q : ℚ} (polynomial_rings_eq_lem_1442 : 0 ≤ q) (polynomial_rings_eq_lem_774 : q ≤ 1) (hπ : π ≠ 0)
    (hu : u ^ q.den = π ^ q.num.toNat) (h : b π < 1) : b u ≤ 1 ∧ b π ≤ b u := by
  have e := matrix_linear_eq_lem_6552 (b := b) polynomial_rings_eq_lem_1442 hu
  have h_lt_hyp_790 : 0 < b π := zero_lt_iff.2 ((Valuation.ne_zero_iff b).2 hπ)
  have pu : 0 < b u := zero_lt_iff.2 ((Valuation.ne_zero_iff b).2 (matrix_linear_ne_zero_lem_818 hπ hu))
  have convexMeasureDef_642 : 0 ≤ matrixLinearDef_900 (b π) := by
    rw [← matrix_linear_eq_zero_lem_146]
    exact (log_iff_lem_14 one_pos h_lt_hyp_790).2 h.le
  have h_step_hyp_41626 : (q : ℝ) ≤ 1 := by exact_mod_cast polynomial_rings_eq_lem_774
  have h_step_hyp_23164 : (0 : ℝ) ≤ q := by exact_mod_cast polynomial_rings_eq_lem_1442
  constructor
  · refine (log_iff_lem_14 one_pos pu).1 ?_
    rw [matrix_linear_eq_zero_lem_146, e]
    exact mul_nonneg h_step_hyp_23164 convexMeasureDef_642
  · refine (log_iff_lem_14 pu h_lt_hyp_790).1 ?_
    rw [e]
    exact mul_le_of_le_one_left convexMeasureDef_642 h_step_hyp_41626

def IsMatrixLinearLtPred32 (ν : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0) (π : Ω) (u : Fin r → Ω) : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0 :=
  fun b v => if b.1 π < 1 then Finset.univ.sup fun i => b.1 (u i * v i) else ν b v

theorem matrix_linear_eq_lem_6422 {ν : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0} {π : Ω} {u : Fin r → Ω} {b : ArtinGaloisDefsNs6 L t} (h : b.1 π < 1)
    (v : Fin r → Ω) : IsMatrixLinearLtPred32 ν π u b v = Finset.univ.sup fun i => b.1 (u i * v i) := by
  simp [IsMatrixLinearLtPred32, h]

theorem matrix_linear_eq_lem_4216 {ν : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0} {π : Ω} {u : Fin r → Ω} {b : ArtinGaloisDefsNs6 L t} (h : ¬b.1 π < 1)
    (v : Fin r → Ω) : IsMatrixLinearLtPred32 ν π u b v = ν b v := by
  simp [IsMatrixLinearLtPred32, h]

theorem matrix_eq_lem_1624 (b : Valuation Ω ℝ≥0) {u : Fin r → Ω} (hu : ∀ i, u i ≠ 0) :
    MatrixLinearNs1310 b (fun v : Fin r → Ω => Finset.univ.sup fun i => b (u i * v i)) (Matrix.diagonal fun i => (u i)⁻¹) := by
  intro a
  have e : ∑ i, a i • (Matrix.diagonal fun i => (u i)⁻¹) i = fun j => a j * (u j)⁻¹ := by
    ext j
    simp [Finset.sum_apply, Matrix.diagonal_apply]
  simp only [e]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_inv_cancel₀ (hu i), mul_one]

theorem submodule_matrix_eq_lem_28 {u : Fin r → Ω} (hu : ∀ i, u i ≠ 0) :
    Submodule.span Ω (Set.range (Matrix.diagonal fun i => (u i)⁻¹)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have e : ∑ i, (v i * u i) • (Matrix.diagonal fun i => (u i)⁻¹) i = v := by
    ext j
    simp [Finset.sum_apply, Matrix.diagonal_apply, hu j]
  rw [← e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end MatrixLinearNs1826

open MatrixLinearNs1826

theorem matrix_linear_eq_lem_9844 : IsMatrixLinearEqPred1418 := by
  intro k abs_exists_lem_148 h_eq_hyp_688 L Ω _ _ _ t hB r ν hν κ ε hκ hε
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hB
  have hI := mvpolyPolySumDef_62.val_fld_2324
  have hA := mvpolyPolySumDef_62.both
  obtain ⟨s, hs⟩ : ∃ s : Fin r → ℝ, ∀ i, s i = matrix_linear_eq_lem_192 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i :=
    ⟨_, fun _ => rfl⟩
  have prop_fld_1244 : 0 < ε / (r + 1) := by positivity
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : ℕ, ∀ i, -s i < J := by
    refine ⟨⌈∑ i, |s i|⌉₊ + 1, fun i => ?_⟩
    have h1 : -s i ≤ ∑ j, |s j| := (neg_le_abs (s i)).trans
      (Finset.single_le_sum (f := fun j => |s j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    push_cast
    linarith [Nat.le_ceil (∑ j, |s j|)]
  choose q polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774 h_le_hyp_1534 h_le_hyp_8886 using fun i => matrix_linear_le_lem_480 (s i) (ε / (r + 1)) J prop_fld_1244 (matrix_eq_zero_lem_168 i)
  obtain ⟨T, h_eq_hyp_6846, hT⟩ := matrix_linear_lt_of_card_lem_2 hB mvpolyPolySumDef_62 (matrix_le_of_submodule_lem k hB hν κ) J
  have nat_deg_lt_fld_2 : polynomial_rings_eq_lem_76 t T ≠ 0 := matrix_linear_exists_lem_860 hB T
  choose u hu using fun i => polynomial_rings_ne_zero_lem_2 hB (polynomial_rings_eq_lem_76 t T) (q i)
  have hu0 : ∀ i, u i ≠ 0 := fun i => matrix_linear_ne_zero_lem_818 nat_deg_lt_fld_2 (hu i)
  have absDef_164 : ∀ b : ArtinGaloisDefsNs6 L t, b.1 (polynomial_rings_eq_lem_76 t T) < 1 →
      (MatrixLinearNs1310 b.1 (ν b) (1 : Matrix (Fin r) (Fin r) Ω) ∧ ∀ i, b.1 (κ i) ≤ 1) ∧
        ∃ c ∈ T, b.1 (t - algebraMap L Ω c) < 1 ∧ b.1 (polynomial_rings_eq_lem_76 t T) = b.1 (t - algebraMap L Ω c) := by
    intro b h
    obtain ⟨c, hc, hlt, he, -⟩ := matrix_linear_exists_lem_1116 b T h
    exact ⟨hT c hc b hlt, c, hc, hlt, he⟩
  have hle : IsMatrixLinearLtPred32 ν (polynomial_rings_eq_lem_76 t T) u ≤ ν := by
    intro b v
    by_cases h : b.1 (polynomial_rings_eq_lem_76 t T) < 1
    · have h_step_hyp_2712 := (absDef_164 b h).1.1 v
      rw [artin_galois_eq_of_sum_lem_26] at h_step_hyp_2712
      rw [matrix_linear_eq_lem_6422 h, h_step_hyp_2712]
      refine Finset.sup_mono_fun fun i _ => ?_
      rw [map_mul]
      exact mul_le_of_le_one_left (by positivity) (norm_sum_le_lem_58 (polynomial_rings_eq_lem_1442 i) (polynomial_rings_eq_lem_774 i) nat_deg_lt_fld_2 (hu i) h).1
    · rw [matrix_linear_eq_lem_4216 h]
  have combinatoricsGraphDef_90 : MatrixLinearLocalNs (IsMatrixLinearLtPred32 ν (polynomial_rings_eq_lem_76 t T) u) (⊤ : Submodule Ω (Fin r → Ω)) := by
    obtain ⟨hl, N, r', e, artin_galois_eq_lem_7136, core_arithmetic_eq_of_has_deriv_lem_2, hae⟩ := hν
    obtain ⟨N', hNN, hA', -⟩ := mvpolyPolySumDef_62.level N
      (insert (polynomial_rings_eq_lem_76 t T) ((Finset.univ.image fun p : Fin r' × Fin r => e p.1 p.2) ∪ Finset.univ.image u))
    have fix : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (x : Ω), x ∈ N'.1 → γ x = x := fun γ x hx => γ.commutes ⟨x, hx⟩
    refine ⟨fun b => ?_, N', r', e, artin_galois_eq_lem_7136, ?_, ?_⟩
    · by_cases h : b.1 (polynomial_rings_eq_lem_76 t T) < 1
      · exact ⟨r, _, submodule_matrix_eq_lem_28 hu0, (matrix_eq_lem_1624 b.1 hu0).congr fun v _ => (matrix_linear_eq_lem_6422 h v).symm⟩
      · exact (hl b).congr fun v _ => (matrix_linear_eq_lem_4216 h v).symm
    · intro γ b b' h_cont_hyp_126 a
      have h_step_hyp_10142 : γ (polynomial_rings_eq_lem_76 t T) = polynomial_rings_eq_lem_76 t T := fix γ _ (hA' _ (Finset.mem_insert_self _ _))
      have matrixLinearDef_580 : ∀ i, γ (u i) = u i := fun i => fix γ _ (hA' _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))))
      have matrix_det_deriv_eq_lem_18 : ∀ i j, γ (e i j) = e i j := fun i j => fix γ _ (hA' _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p : Fin r' × Fin r => e p.1 p.2)
          (Finset.mem_univ (i, j))))))
      have hb : b'.1 (polynomial_rings_eq_lem_76 t T) = b.1 (polynomial_rings_eq_lem_76 t T) := by rw [h_cont_hyp_126, h_step_hyp_10142]
      by_cases h : b.1 (polynomial_rings_eq_lem_76 t T) < 1
      · rw [matrix_linear_eq_lem_6422 h, matrix_linear_eq_lem_6422 (hb ▸ h)]
        refine Finset.sup_congr rfl fun i _ => ?_
        have key : γ ((∑ j, a j • e j) i) = (∑ j, γ (a j) • e j) i := by
          simp [Finset.sum_apply, map_sum, map_mul, matrix_det_deriv_eq_lem_18]
        rw [h_cont_hyp_126, map_mul, matrixLinearDef_580, key]
      · rw [matrix_linear_eq_lem_4216 h, matrix_linear_eq_lem_4216 (by rwa [hb])]
        exact core_arithmetic_eq_of_has_deriv_lem_2 (sum_le_lem_4 hNN γ) b b' h_cont_hyp_126 a
    · obtain ⟨a, ha, hp⟩ := hA _ _ hae (⟨polynomial_rings_eq_lem_76 t T, nat_deg_lt_fld_2, fun b hb => hb⟩ : WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => b.1 (polynomial_rings_eq_lem_76 t T) = 1)
      refine ⟨a, ha, fun b hb => (hp b hb).1.congr fun v _ => (matrix_linear_eq_lem_4216 ?_ v).symm⟩
      rw [(hp b hb).2]
      exact lt_irrefl 1
  have diff_on_diff_exists_lem_8 : IsMatrixExistsPred56 (IsMatrixLinearLtPred32 ν (polynomial_rings_eq_lem_76 t T) u) κ := by
    obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := hκ
    refine ⟨Z ∪ T, fun b => ?_⟩
    by_cases h : b.1 (polynomial_rings_eq_lem_76 t T) < 1
    · obtain ⟨⟨-, h_le_hyp_2576⟩, c, hc, -, he⟩ := absDef_164 b h
      refine ⟨c, Finset.mem_union_right _ hc, fun v core_arithmetic_eq_lem_15176 => ?_⟩
      rw [matrix_linear_eq_lem_6422 h, Finset.sup_le_iff] at core_arithmetic_eq_lem_15176
      rw [dotProduct, Finset.sum_mul]
      refine Valuation.map_sum_le _ fun i _ => ?_
      have h2 := (norm_sum_le_lem_58 (polynomial_rings_eq_lem_1442 i) (polynomial_rings_eq_lem_774 i) nat_deg_lt_fld_2 (hu i) h).2
      have h_eq_hyp_7176 := core_arithmetic_eq_lem_15176 i (Finset.mem_univ i)
      rw [map_mul] at h_eq_hyp_7176
      rw [map_mul, map_mul, ← he]
      calc b.1 (κ i) * b.1 (v i) * b.1 (polynomial_rings_eq_lem_76 t T) ≤ 1 * b.1 (v i) * b.1 (u i) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (h_le_hyp_2576 i) (by positivity)) h2 (by positivity) (by positivity)
        _ = b.1 (u i) * b.1 (v i) := by ring
        _ ≤ 1 := h_eq_hyp_7176
    · obtain ⟨c, hc, h_exp_le_hyp_16⟩ := IsConvexMeasureExistsPred82 b
      exact ⟨c, Finset.mem_union_left _ hc, fun v core_arithmetic_eq_lem_15176 => h_exp_le_hyp_16 v (by rwa [matrix_linear_eq_lem_4216 h] at core_arithmetic_eq_lem_15176)⟩
  obtain ⟨⟨m, hm⟩, -, hdiag⟩ := h_eq_hyp_688 L Ω t hB r ν hν 1 (by simp)
  obtain ⟨-, hsum', h_step_hyp_36732⟩ := h_eq_hyp_688 L Ω t hB r (IsMatrixLinearLtPred32 ν (polynomial_rings_eq_lem_76 t T) u) combinatoricsGraphDef_90 1 (by simp)
  let m₀ : ArtinGaloisDefsNs6 L t → Matrix (Fin r) (Fin r) Ω := fun b => if b.1 (polynomial_rings_eq_lem_76 t T) < 1 then 1 else m b
  let m₁ : ArtinGaloisDefsNs6 L t → Matrix (Fin r) (Fin r) Ω := fun b =>
    if b.1 (polynomial_rings_eq_lem_76 t T) < 1 then Matrix.diagonal (fun i => (u i)⁻¹) else m b
  have val_fld_2864 : CoreArithmeticNs1322 ν 1 m₀ := by
    intro b
    by_cases h : b.1 (polynomial_rings_eq_lem_76 t T) < 1
    · simp only [m₀, h, ite_true, Matrix.mul_one]
      exact ⟨fun i j hij => Matrix.one_apply_ne (ne_of_lt hij), (absDef_164 b h).1.1⟩
    · simp only [m₀, h, ite_false]
      exact hm b
  have val_fld_5822 : CoreArithmeticNs1322 (IsMatrixLinearLtPred32 ν (polynomial_rings_eq_lem_76 t T) u) 1 m₁ := by
    intro b
    by_cases h : b.1 (polynomial_rings_eq_lem_76 t T) < 1
    · simp only [m₁, h, ite_true, Matrix.mul_one]
      exact ⟨fun i j hij => Matrix.diagonal_apply_ne _ (ne_of_lt hij),
        (matrix_eq_lem_1624 b.1 hu0).congr fun v _ => (matrix_linear_eq_lem_6422 h v).symm⟩
    · simp only [m₁, h, ite_false]
      exact ⟨(hm b).1, (hm b).2.congr fun v _ => (matrix_linear_eq_lem_4216 h v).symm⟩
  have convexMeasureDef_662 := abs_exists_lem_148.val_fld_4148 L Ω t hB
  have hP := mvpolyPolySumDef_62.product (polynomial_rings_eq_lem_76 t T) nat_deg_lt_fld_2
  let φ : ArtinGaloisDefsNs6 L t → ℝ := fun b => matrixLinearDef_900 (b.1 (polynomial_rings_eq_lem_76 t T)) - T.card * matrixLinearDef_900 (max 1 (b.1 t))
  have h_surj_hyp_32 : ConvexMeasureNs18 φ := ConvexMeasureNs18.map₂ hA (fun x y => x - T.card * y) (by simp) hP.1 convexMeasureDef_662.1
  have h_measurable_hyp_72 : integrable_integral_eq_of_tendsto_lem φ = J := by
    have det_eq_lem_132 : ConvexMeasureNs18 ((T.card : ℝ) • fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (max 1 (b.1 t))) :=
      ConvexMeasureNs18.map₂ hA (fun x _ => T.card * x) (by simp) convexMeasureDef_662.1 convexMeasureDef_662.1
    have e1 : φ = (fun b => matrixLinearDef_900 (b.1 (polynomial_rings_eq_lem_76 t T))) - (T.card : ℝ) • (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (max 1 (b.1 t))) := by
      funext b
      simp [φ]
    rw [e1, hI.core_arithmetic_prop_lem_12 hA hP.1 det_eq_lem_132, hI.smul _ _ convexMeasureDef_662.1, hP.2, convexMeasureDef_662.2.1, h_eq_hyp_6846]
    ring
  have core_arithmetic_exists_lem_630 : ∀ i, matrix_linear_eq_lem_192 (Ω := Ω) (IsMatrixLinearLtPred32 ν (polynomial_rings_eq_lem_76 t T) u) (1 : Matrix (Fin r) (Fin r) Ω) i = s i + q i * J := by
    intro i
    obtain ⟨-, hs0, hm0⟩ := hdiag m₀ val_fld_2864 i
    obtain ⟨-, -, hm1⟩ := h_step_hyp_36732 m₁ val_fld_5822 i
    have hqs : ConvexMeasureNs18 ((q i : ℝ) • φ) := ConvexMeasureNs18.map₂ hA (fun x _ => q i * x) (by simp) h_surj_hyp_32 h_surj_hyp_32
    have matrix_linear_exists_lem_288 : (fun b : ArtinGaloisDefsNs6 L t => -matrixLinearDef_900 (b.1 (m₁ b i i))) = (fun b => -matrixLinearDef_900 (b.1 (m₀ b i i))) + (q i : ℝ) • φ := by
      funext b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m₀, m₁, φ]
      rw [zmod_eq_lem_268 b T]
      by_cases h : b.1 (polynomial_rings_eq_lem_76 t T) < 1
      · simp only [h, ite_true, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, map_one, matrix_linear_eq_zero_lem_146, map_inv₀, log_le_lem_40,
          matrix_linear_eq_lem_6552 (b := b.1) (polynomial_rings_eq_lem_1442 i) (hu i)]
        ring
      · simp only [h, ite_false]
        ring
    rw [← hm1, matrix_linear_exists_lem_288, hI.add _ _ hs0 hqs, hI.smul _ _ h_surj_hyp_32, hm0, h_measurable_hyp_72, hs]
  refine ⟨IsMatrixLinearLtPred32 ν (polynomial_rings_eq_lem_76 t T) u, combinatoricsGraphDef_90, hle, diff_on_diff_exists_lem_8, fun i => ?_, ?_⟩
  · rw [core_arithmetic_exists_lem_630 i]
    exact h_le_hyp_1534 i
  · rw [← hsum']
    simp only [core_arithmetic_exists_lem_630]
    have hr : (r : ℝ) * (ε / (r + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc ∑ i, (s i + q i * J) ≤ ∑ i, (max 0 (s i) + ε / (r + 1)) :=
          Finset.sum_le_sum fun i _ => h_le_hyp_8886 i
      _ = ∑ i, max 0 (s i) + r * (ε / (r + 1)) := by
          rw [Finset.sum_add_distrib]
          simp
      _ ≤ ∑ i, max 0 (matrix_linear_eq_lem_192 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i) + ε := by
          simp only [hs]
          linarith

end Arithmetic2.Parshin.ArtinGaloisNs2
