import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting WittSubspaceNs2
open scoped Classical

namespace WittSubspaceNs316

variable {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] {X : Frame ArtinGaloisStruct462 K} {s : ℕ} {b : Fin s → ArtinGaloisStruct462}

def log_eventually_lem_8 (X : Frame ArtinGaloisStruct462 K) (b : Fin s → ArtinGaloisStruct462) (Q : Place ArtinGaloisStruct462 K) (v : AbsoluteValue ArtinGaloisStruct462 ℝ) : ℝ :=
  Real.log (max 1 (⨆ l, v (Q.val X.x - b l)⁻¹))

theorem sum_ne_zero_of_abs_lem (hs : 2 ≤ s) (Q : Place ArtinGaloisStruct462 K) (h : Q.val X.x ∉ Set.range b) (v : AbsoluteValue ArtinGaloisStruct462 ℝ) :
    0 < ⨅ l, v (Q.val X.x - b l) ∧ -log_eventually_lem_8 X b Q v ≤ Real.log (⨅ l, v (Q.val X.x - b l)) := by
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  obtain ⟨l, hl⟩ := exists_eq_ciInf_of_finite (f := fun l => v (Q.val X.x - b l))
  have h0 : 0 < v (Q.val X.x - b l) := v.pos (sub_ne_zero.2 fun e => h ⟨l, e.symm⟩)
  rw [← hl]
  refine ⟨h0, ?_⟩
  rw [neg_le, ← Real.log_inv, ← map_inv₀]
  refine Real.log_le_log (by rw [map_inv₀]; positivity) (le_max_of_le_right ?_)
  exact le_ciSup (f := fun l => v (Q.val X.x - b l)⁻¹) (Finite.bddAbove_range _) l

theorem sum_mem_of_val_lem (hs : 2 ≤ s) {r m : ℕ} (f : Fin r → K) (Q : Fin r → Place ArtinGaloisStruct462 K) (h : ∀ j, (Q j).val X.x ∉ Set.range b)
    (hD : (Matrix.of fun i j => (Q j).val (f i)).det ≠ 0) (v : AbsoluteValue ArtinGaloisStruct462 ℝ) {a c : ℝ} (ha : 0 < a)
    (hc : a * wittSubspaceDef_946 v X b m f Q ≤ c) : Real.log a ≤ Real.log c -
      Real.log (v (Matrix.of fun i j => (Q j).val (f i)).det) + m * ∑ j, log_eventually_lem_8 X b (Q j) v := by
  have h1 := fun j => sum_ne_zero_of_abs_lem hs (Q j) (h j) v
  have h2 : 0 < ∏ j, (⨅ l, v ((Q j).val X.x - b l)) ^ m := Finset.prod_pos fun j _ => pow_pos (h1 j).1 m
  have h3 := Real.log_le_log (mul_pos ha (mul_pos (v.pos hD) h2)) hc
  rw [Real.log_mul ha.ne' (mul_pos (v.pos hD) h2).ne', Real.log_mul (v.pos hD).ne' h2.ne',
    Real.log_prod fun j _ => (pow_pos (h1 j).1 m).ne'] at h3
  have h4 : ∑ j, -(m * log_eventually_lem_8 X b (Q j) v) ≤ ∑ j, Real.log ((⨅ l, v ((Q j).val X.x - b l)) ^ m) :=
    Finset.sum_le_sum fun j _ => by
      rw [Real.log_pow, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (h1 j).2 m.cast_nonneg
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h4
  linarith

theorem matrix_det_eq_lem_270 {E : Type} [Field E] [Algebra E ArtinGaloisStruct462] {r : ℕ} (γ : Matrix (Fin r) (Fin r) E) :
    (Matrix.of fun i j => up (γ i j)).det = up γ.det := ((algebraMap E ArtinGaloisStruct462).map_det γ).symm

end WittSubspaceNs316

open WittSubspaceNs316

theorem witt_subspace_eq_lem_1922 : IsWittSubspaceEqPred1214 := by
  intro c pl ch dl matrixLinearDef_1292 fn F K _ _ _ _ _ _ n P X s N₀ m b hP hm
  obtain ⟨A, hA, hinf⟩ := ch.inf N₀ (m * 2) (by omega)
  obtain ⟨hfin, hQ⟩ := matrixLinearDef_1292 N₀ (m * N₀ ^ 2 + N₀) m K X s b hP.branch hP.le le_rfl hm
  obtain ⟨H, hH⟩ := (hfin.image fun Q => ht fun l => (Q.val X.x - b l)⁻¹).bddAbove
  have hs := hP.branch.two
  set k : ℕ := N₀ ^ 2 * m + 1 with hk
  refine ⟨Real.log (finrank ArtinGaloisStruct462 (X.R m 0)).factorial + finrank ArtinGaloisStruct462 (X.R m 0) *
    (A + k * Real.log N₀.factorial + m * H), ?_⟩
  intro E _ _ _ C j hj log_height_finrank_le_lem_62 r f γ γ' hf
  have hr : finrank ArtinGaloisStruct462 (X.R m 0) = r := by
    rw [← hf.basis.2, finrank_span_eq_card hf.basis.1, Fintype.card_fin]
  rw [hr]
  have hmem : ∀ i, f i ∈ X.R m 0 := fun i => hf.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hsum : ∀ a : Fin r → ArtinGaloisStruct462, ∑ i, a i • f i ∈ X.R m 0 := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)
  obtain ⟨Q, hQ, hD⟩ := hQ r f hf.basis.1 hmem
  set D := (Matrix.of fun i j => (Q j).val (f i)).det with h_step_hyp_47186
  obtain ⟨E', _, _, _, hE, IsConvexMeasureExistsPred82⟩ := (pl.plain E).2.1
    (insert D (Finset.univ.image fun x : Fin r × Fin s => ((Q x.1).val X.x - b x.2)⁻¹))
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨B⟩ := pl.below E E' T hE
  have IsSumExistsPred28 : ∀ j, (Q j).suppSumProdDef 0 X.x := fun j => (hQ j).1.1
  have core_arithmetic_le_lem_4728 : ∀ v, Real.log (B.inf v (γ (B.inf v)).det) ≤ Real.log r.factorial + r * A - Real.log (T.inf v D) +
      m * ∑ j, log_eventually_lem_8 X b (Q j) (T.inf v) := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    have h := (dl K X s b hP.branch (T.inf v) m r f (Matrix.of fun i j => up (γ (B.inf v) i j)) (Real.exp A) hm
      (Real.exp_pos _).le hmem ?_ Q IsSumExistsPred28).1
    · rw [matrix_det_eq_lem_270, B.inf_eq] at h
      have h' := sum_mem_of_val_lem hs f Q (fun j => (hQ j).2) hD _ (InfinitePlace.pos_iff.2 (hf.inf _).1) h
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h'
    intro i y hy ρ hρ hb
    simp only [Matrix.of_apply]
    set φ := ∑ j, up (γ (B.inf v) i j) • f j with hφ
    have h1 : φ ∈ Set.range j := by
      choose g hg using hf.mem
      refine ⟨∑ l, algebraMap E _ (γ (B.inf v) i l) * g l, ?_⟩
      simp only [map_sum, map_mul, hj.1, hg, hφ, Algebra.smul_def]
    have h2 := (fn E K C j hj F n P X σ m log_height_finrank_le_lem_62 hP.rat φ h1
      ((hf.inf _).2 i σ fun a => by rw [← hσ, B.inf_eq])).2 hm
    have h3 := hinf F K n P X X s b σ hP _ ((ch.form K X).2.1 m 2 φ (hsum _)) h2 y hy ρ hρ fun l => hσ _ ▸ hb l
    have h4 : y.suppSumProdDef 0 φ := (ch.eq K X s b hP.branch m φ (hsum _) y hy fun ⟨l, hl⟩ => by
      have := hb l
      rw [hl, sub_self, map_zero] at this
      exact absurd hρ this.not_gt).1
    rw [X.hD, one_pow, mul_one, sq, y.artin_galois_mem_lem_24 c.val_eq_lem_308 c.artinGaloisDef_482 c.val_fld_270 c.val_fld_4816 h4 h4, map_mul, norm_mul,
      ← hσ, pow_mul] at h3
    have h5 : 1 ≤ Real.exp A := Real.one_le_exp hA
    have core_arithmetic_eq_lem_23628 : 0 ≤ T.inf v (y.val φ) * ρ ^ m := by positivity
    nlinarith
  have core_arithmetic_le_lem_2850 : ∀ v, B.t v * Real.log (B.fin v (γ' (B.fin v)).det) ≤ -(r * k * Real.log (v (N₀.factorial : ℕ))) -
      Real.log (T.fin v D) + m * ∑ j, log_eventually_lem_8 X b (Q j) (T.fin v) := by
    intro v
    have h0 : 0 < T.fin v (N₀.factorial : ℕ) := (T.fin v).pos (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
    have core_arithmetic_eq_lem_15176 : T.fin v (N₀.factorial : ℕ) = v (N₀.factorial : ℕ) := by
      rw [← T.mvpoly_poly_exists_lem_152, up, map_natCast (algebraMap E' ArtinGaloisStruct462)]
    obtain ⟨v', h1, h2⟩ := pl.root E (T.fin v) (B.fin v) ⟨hT.fin v, B.t v, one_pos.trans_le (B.pos v), B.mvpoly_poly_exists_lem_152 v⟩
    have h := (dl K X s b hP.branch (T.fin v) m r f (Matrix.of fun i j => up (γ' (B.fin v) i j))
      (T.fin v (N₀.factorial : ℕ) ^ k)⁻¹ hm (by positivity) hmem ?_ Q IsSumExistsPred28).2 (hT.fin v)
    · rw [matrix_det_eq_lem_270, B.mvpoly_poly_exists_lem_152] at h
      have hp := FinitePlace.pos_iff (w := B.fin v).2 (hf.fin (B.fin v)).1
      have h' := sum_mem_of_val_lem hs f Q (fun j => (hQ j).2) hD _ (Real.rpow_pos_of_pos hp _) h
      rwa [Real.log_rpow hp, Real.log_pow, Real.log_inv, Real.log_pow, core_arithmetic_eq_lem_15176, mul_neg, ← mul_assoc] at h'
    intro i y hy ρ hρ hb
    have h3 := ch.fin K X s b hP.branch (T.fin v) N₀ m (hT.fin v) (le_self_add.trans hP.le) _
      (hsum fun l => up (γ' (B.fin v) i l)) (fun V hV => by
        obtain ⟨a, ha, u, -, hu⟩ := (hf.fin _).2 i v' V h1 fun a => (hV a).trans (h2 a).symm
        exact ⟨a, ha, u, hu⟩) y hy ρ hρ hb
    rw [← one_div, le_div_iff₀' (by positivity)]
    exact h3
  obtain ⟨D', hD'⟩ := IsConvexMeasureExistsPred82 D (Finset.mem_insert_self _ _)
  have hD0 : D' ≠ 0 := fun e => hD (by rw [← hD', e, up, map_zero])
  have s1 := (pl.sum E' T Unit (fun _ => D) fun _ => ⟨D', hD'⟩).1 fun e => hD (congrFun e ())
  simp only [ciSup_const] at s1
  have s1' : 0 ≤ finrank ℚ E' * height_2 fun _ : Unit => D := by
    rw [← hD', ← pl.rel E' Unit fun _ => D']
    exact Height.logHeight_nonneg _
  have s2 := fun j => (pl.sum E' T _ (fun l => ((Q j).val X.x - b l)⁻¹) fun l =>
    IsConvexMeasureExistsPred82 _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩))).2
  have witt_subspace_eq_lem_2272 := (pl.plain E').2.2.2.2 _ N₀.factorial_ne_zero
  have u1 : (Function.support fun l : FinitePlace E => Real.log (l (γ' l).det)).Finite :=
    hf.unit.subset fun l hl e => hl (by simp only [e, Real.log_one])
  have core_arithmetic_eq_lem_20322 : (Function.support fun v => B.t v * Real.log (B.fin v (γ' (B.fin v)).det)).Finite :=
    (u1.biUnion fun l _ => B.fibre l).subset fun v core_arithmetic_eq_lem_15176 =>
      Set.mem_biUnion (x := B.fin v) (right_ne_zero_of_mul core_arithmetic_eq_lem_15176) rfl
  obtain ⟨S, hS⟩ := (((core_arithmetic_eq_lem_20322.union s1.1).union witt_subspace_eq_lem_2272.1).union (Set.finite_iUnion fun j => (s2 j).1)).exists_finset_coe
  have e1 := B.inf_place_fld_2 fun l => Real.log (l (γ l).det)
  have e2 := B.finrank_sum_eq_of_fin_place_lem _ u1
  have matrix_linear_eq_lem_9940 := s1.2
  have matrix_linear_eq_lem_662 := witt_subspace_eq_lem_2272.2
  have matrix_linear_eq_lem_8308 : ∀ j, ∑ v, v.mult * log_eventually_lem_8 X b (Q j) (T.inf v) + ∑ v ∈ S, log_eventually_lem_8 X b (Q j) (T.fin v) ≤ finrank ℚ E' * H := by
    intro j
    have := (s2 j).2
    rw [Ext.matrix_linear_eq_lem_60, finsum_eq_sum_of_support_subset (s := S) _
      (hS ▸ fun _ h => Or.inr (Set.mem_iUnion.2 ⟨j, h⟩))] at this
    exact this.trans_le (mul_le_mul_of_nonneg_left (hH ⟨Q j, (hQ j).1, rfl⟩) (Nat.cast_nonneg _))
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inl h)))] at e2
  rw [Ext.matrix_linear_eq_lem_60, finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inr h)))] at matrix_linear_eq_lem_9940
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inr h))] at matrix_linear_eq_lem_662
  have mvpolyPolyDef_950 := Finset.sum_le_sum (s := Finset.univ) fun v _ => mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_4728 v) (Nat.cast_nonneg v.mult)
  have core_arithmetic_eq_lem_9840 := Finset.sum_le_sum (s := S) fun v _ => core_arithmetic_le_lem_2850 v
  have prop_fld_68 := Finset.sum_le_sum (s := Finset.univ) fun j _ => matrix_linear_eq_lem_8308 j
  have prop_fld_1064 : ∑ v : InfinitePlace E', (v.mult : ℝ) = finrank ℚ E' := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h_eq_hyp_8928 : ∑ v : InfinitePlace E', (v.mult : ℝ) * (m * ∑ j, log_eventually_lem_8 X b (Q j) (T.inf v)) =
      m * ∑ j, ∑ v : InfinitePlace E', v.mult * log_eventually_lem_8 X b (Q j) (T.inf v) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum]; ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, prop_fld_1064, h_eq_hyp_8928] at mvpolyPolyDef_950
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, matrix_linear_eq_lem_662] at core_arithmetic_eq_lem_9840
  rw [Finset.sum_comm] at core_arithmetic_eq_lem_9840
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at prop_fld_68
  have h_eq_hyp_8372 := mul_le_mul_of_nonneg_left prop_fld_68 (Nat.cast_nonneg (α := ℝ) m)
  have p1 : (0 : ℝ) < finrank ℚ E' := Nat.cast_pos.2 finrank_pos
  refine le_of_mul_le_mul_left ?_ p1
  rw [WittSubspaceNs2.convex_measure_eq_lem_7024, mul_add, ← e1, ← e2, ← mul_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  nlinarith

end Arithmetic2.Parshin.WittSubspaceLawsNs2
