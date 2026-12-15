module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticMatrix
public import Proofs.CoreArithmetic.TensorLiouvilleNs164CoreArithmeticNs3032Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164
open Flat (PolynomialRingsNs1990)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem log_exp_card_le_lem_20 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → EuclideanPlaneR2) (hG : 0 < G) {v : ℝ} (core_arithmetic_eq_lem_15176 : PolynomialRingsNs1990 y ≤ v) :
    (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  unfold CoreArithmeticNs3752.ex
  split_ifs
  · positivity
  · rw [CoreArithmeticNs3752.log_card_eq_lem_20 F M y]
    gcongr
    all_goals exact Real.log_natCast_nonneg _

theorem exp_eq_zero_lem_4 (a : CoreArithmeticNs3752) (c : EuclideanPlaneR2) : (a.shift c).ex F G = a.ex F G := by
  unfold CoreArithmeticNs3752.ex
  change (if a.T = 0 then _ else _) = _
  split_ifs with h
  · rfl
  · rw [CoreArithmeticNs3752.combinatorics_graph_eq_lem_92 F a h c]

theorem sum_eq_lem_466 (t u : TensorLiouvilleTellNs A) (z : ∀ v, (mvpoly_poly_eq_lem_28 s t u).X v) :
    (mvpoly_poly_eq_lem_28 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp [mvpoly_poly_eq_lem_28, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, ite_mul, sum_ite_eq]

theorem log_card_eq_lem_42 {t u : TensorLiouvilleTellNs A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0)
    (z : ∀ v, (mvpoly_poly_eq_lem_28 s t u).X v) :
    (mvpoly_poly_eq_lem_28 s t u).witt_subspace_eq_lem_40 z = t.polynomial_rings_lt_lem_158 + u.polynomial_rings_lt_lem_158 - s * Real.log (Fintype.card A) := by
  rw [CoreArithmeticNs3752.witt_subspace_eq_lem_40, sum_eq_zero fun v _ => ?_]
  · simp only [mvpoly_poly_eq_lem_28, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up]; ring
  · rcases v with l | l
    exacts [ht l _, hu l _]

open Classical in
def tensorLiouvilleDef_128 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : TensorLiouvilleTellNs M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  polynomial_rings_lt_lem_158 := c

theorem core_arithmetic_eq_lem_19524 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    CoreArithmeticNs3032 (tensorLiouvilleDef_128 M q c) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ _ h => if_neg h, fun _ _ => rfl⟩

private theorem log_card_prop_lem_6 {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ)
    (q' : Q' → ℝ) (c c' : ℝ) : (mvpoly_poly_eq_lem_28 s (tensorLiouvilleDef_128 M q c) (tensorLiouvilleDef_128 M q' c')).TensorLiouvilleNs146
      ((CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M (mvpoly_poly_eq_lem_28 s (tensorLiouvilleDef_128 M q c) (tensorLiouvilleDef_128 M q' c')).y).up
        (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem id (fun _ => rfl) (fun _ _ => 1)
    (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
  · have D := core_arithmetic_eq_lem_19524 M q c
    have D' := core_arithmetic_eq_lem_19524 M q' c'
    rw [sum_eq_lem_466]
    simp only [CoreArithmeticNs3752.up, CoreArithmeticNs3752.tensor_liouville_prop_lem_2, prod_const_one, one_mul]
    split_ifs with hz
    · set prop_fld_754 : M := z (.inl none)
      rw [sum_eq_single prop_fld_754, show (fun l => z (.inl l)) = fun _ => prop_fld_754 from
          funext fun l => hz (.inl l) (.inl none),
        show (fun l => z (.inr l)) = fun _ => prop_fld_754 from funext fun l => hz (.inr l) (.inl none),
        D.one, D'.one, one_mul]
      · exact fun ω _ h => by
          rw [D.zero ω (fun l => z (.inl l)) fun e => h (congrFun e none).symm, zero_mul]
      · simp
    · refine sum_eq_zero fun ω _ => ?_
      by_cases h1 : (fun l => z (.inl l)) = fun _ => ω
      · by_cases h2 : (fun l => z (.inr l)) = fun _ => ω
        · exact (hz (by rintro (u | u) (v | v) <;> simp only [id, congrFun h1, congrFun h2])).elim
        · rw [D'.zero ω _ h2, mul_zero]
      · rw [D.zero ω _ h1, zero_mul]
  · rw [log_card_eq_lem_42 (t := tensorLiouvilleDef_128 M q c) (u := tensorLiouvilleDef_128 M q' c') (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs3752.up, CoreArithmeticNs3752.tensor_liouville_prop_lem_2]
    exact le_rfl

private theorem core_arithmetic_mem_lem_140 {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : EuclideanPlaneR2) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  obtain ⟨h0, h1⟩ := h
  rcases eq_or_lt_of_le (h0.trans h1) with hα | hα
  · obtain rfl : a = 0 := le_antisymm (h1.trans hα.symm.le) h0
    exact left_mem_segment ℝ _ _
  · refine ⟨1 - a / α, a / α, by rw [sub_nonneg, div_le_one hα]; exact h1,
      div_nonneg h0 hα.le, by ring, ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring

theorem log_exp_card_le_lem_4 {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q']
    {q : Q → ℝ} {q' : Q' → ℝ} {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ)
    (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s) (hG : 0 < G) :
    (mvpoly_poly_eq_lem_28 s (tensorLiouvilleDef_128 M q (-(γ / 2 * Real.log (Fintype.card M))))
        (tensorLiouvilleDef_128 M q' (-(α / 2 * Real.log (Fintype.card M))))).ex F G ≤
      Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  have hV : PolynomialRingsNs1990 (mvpoly_poly_eq_lem_28 s (tensorLiouvilleDef_128 M q (-(γ / 2 * Real.log (Fintype.card M))))
      (tensorLiouvilleDef_128 M q' (-(α / 2 * Real.log (Fintype.card M))))).y ≤
      s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    set P : Fin 4 → EuclideanPlaneR2 := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
    have hS (i j) : segment ℝ (P i) (P j) ⊆ convexHull ℝ (Set.range P) :=
      segment_subset_convexHull ⟨i, rfl⟩ ⟨j, rfl⟩
    refine (convex_measure_le_lem_1976 _ P fun v => ?_).trans ?_
    · rcases v with (_ | p) | (_ | p) <;> [convert hS 2 3 (core_arithmetic_mem_lem_140 ⟨le_rfl, hγ⟩ s) using 1;
        convert hS 2 3 (core_arithmetic_mem_lem_140 (hq p) s) using 1;
        convert hS 0 1 (core_arithmetic_mem_lem_140 ⟨le_rfl, hα⟩ 0) using 1;
        exact hS 0 1 (core_arithmetic_mem_lem_140 (hq' p) 0)] <;>
        ext i <;> fin_cases i <;> simp [mvpoly_poly_eq_lem_28, core_arithmetic_eq_of_matrix_zmod_lem, tensorLiouvilleDef_128, CoreArithmeticNs3752.up]
    · rw [hP, convex_measure_eq_lem_4750 hα hγ hs.le]
      have h1 := (convex_measure_le_lem_810 (x := 0 - 0) hs).2
      have h2 := (convex_measure_le_lem_810 (x := α - γ) hs).2
      have h3 : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by
        field_simp; ring
      have h4 : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
      linarith
  refine (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (log_card_prop_lem_6 q q' _ _) hG).trans ?_
  rw [CoreArithmeticNs3752.exp_eq_zero_lem]
  refine (mul_le_mul_of_nonneg_left (log_exp_card_le_lem_20 F M _ hG hV) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

open Classical in
def coreArithmeticDef_2542 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → EuclideanPlaneR2) (c : ℝ) : TensorLiouvilleTellNs Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  polynomial_rings_lt_lem_158 := c

private theorem core_arithmetic_le_of_norm_lem_24 {V : Type} [Fintype V] (y : V → EuclideanPlaneR2) (c : EuclideanPlaneR2) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R) : PolynomialRingsNs1990 (fun v => y v + c) ≤ Real.pi * R := by
  rw [integrable_abs_eq_zero_lem]
  refine (convex_measure_le_lem_110 y (fun _ => 0) hR fun v => ?_).trans ?_
  · rw [dist_zero_right]; exact h v
  · rw [convex_measure_eq_zero_lem_996, zero_add]

theorem norm_le_lem_54 {M Q : Type} [Fintype M] [Fintype Q] {q : Q → EuclideanPlaneR2} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (l) : ‖(coreArithmeticDef_2542 M q c).d l‖ ≤ R := by
  rcases l with _ | p
  · simpa [coreArithmeticDef_2542] using hR
  · exact hq p

theorem log_exp_le_of_norm_lem_16 {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → EuclideanPlaneR2} {R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) :
    (mvpoly_poly_eq_lem_28 s (coreArithmeticDef_2542 M q c) (coreArithmeticDef_2542 M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  classical
  have hd := norm_le_lem_54 (M := M) hR hq c
  have h1 : PolynomialRingsNs1990 (fun l => (coreArithmeticDef_2542 M q c).d l + !₂[0, s]) ≤ Real.pi * R := core_arithmetic_le_of_norm_lem_24 _ _ hR hd
  have h2 : PolynomialRingsNs1990 (coreArithmeticDef_2542 M q c).d ≤ Real.pi * R := by simpa using core_arithmetic_le_of_norm_lem_24 _ 0 hR hd
  have h_step_hyp_6472 : (mvpoly_poly_eq_lem_28 s (coreArithmeticDef_2542 M q c) (coreArithmeticDef_2542 M q c)).TensorLiouvilleNs146
      (((CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M fun l => (coreArithmeticDef_2542 M q c).d l + !₂[0, s]).mul (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M (coreArithmeticDef_2542 M q c).d)).up
        (2 * c)) := by
    refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem id (fun _ => rfl) (fun _ _ => 1)
      (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
    · rw [sum_eq_lem_466, Fintype.sum_unique]
      simp only [prod_const_one, one_mul]
      rfl
    · rw [log_card_eq_lem_42 (t := coreArithmeticDef_2542 M q c) (u := coreArithmeticDef_2542 M q c) (fun _ _ => rfl) (fun _ _ => rfl), CoreArithmeticNs3752.witt_subspace_eq_lem_40,
        sum_eq_zero fun v _ => ?_]
      · simp [coreArithmeticDef_2542, CoreArithmeticNs3752.up, CoreArithmeticNs3752.mul, CoreArithmeticNs3752.tensor_liouville_prop_lem_2] <;> linarith
      · rcases v <;> rfl
  refine (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F h_step_hyp_6472 hG).trans ?_
  rw [CoreArithmeticNs3752.exp_eq_zero_lem, CoreArithmeticNs3752.exp_eq_zero_lem_6]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (log_exp_card_le_lem_20 F M _ hG h1) (log_exp_card_le_lem_20 F M _ hG h2)
    (CoreArithmeticNs3752.exp_ne_zero_lem_4 F G _) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem core_arithmetic_eq_lem_5140 (e : B ≃ A) (t u : TensorLiouvilleTellNs A) :
    (mvpoly_poly_eq_lem_28 s (t.tensorLiouvilleDef_10 e) (u.tensorLiouvilleDef_10 e)).ex F G = (mvpoly_poly_eq_lem_28 s t u).ex F G := by
  rw [← tensor_liouville_eq_lem_484 F s G (t.tensorLiouvilleDef_10 e) (u.tensorLiouvilleDef_10 e), ← tensor_liouville_eq_lem_484 F s G t u]
  exact tensor_liouville_eq_of_matrix_lem_24 F e s G (fun _ => t) (fun _ => u) 1

private theorem core_arithmetic_eq_lem_11250 {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, TensorLiouvilleTellNs (M i)}
    {ψ : ∀ i, M i → ∀ l, (e i).X l} (h : ∀ i, CoreArithmeticNs3032 (e i) (ψ i)) :
    (TensorLiouvilleTellNs.coreArithmeticDef_34 e).TensorLiouvilleNs146 (((e 0).mul (TensorLiouvilleTellNs.coreArithmeticDef_34 fun i : Fin q => e i.succ)).tensorLiouvilleDef_10
      (Fin.consEquiv M).symm) := by
  refine core_arithmetic_prop_lem_2426 (CoreArithmeticNs3032.coreArithmeticDef_34 h) ((CoreArithmeticNs3032.mul (h 0) (CoreArithmeticNs3032.coreArithmeticDef_34 fun i => h i.succ)).tensorLiouvilleDef_10 _) ?_ ?_
    (Fin.sum_univ_succ _).le
  · rintro ⟨i, l⟩
    right
    revert l
    exact Fin.cases (fun l => ⟨Sum.inl l, rfl⟩) (fun j l => ⟨Sum.inr ⟨j, l⟩, rfl⟩) i
  · rintro ⟨i, l⟩ β β' H
    revert l
    exact Fin.cases (fun l H => H (Sum.inl l) rfl) (fun j l H => H (Sum.inr ⟨j, l⟩) rfl) i

theorem prod_le_lem_258 (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, TensorLiouvilleTellNs (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, CoreArithmeticNs3032 (t i) (ψ i)) (hu : ∀ i, CoreArithmeticNs3032 (u i) (ψ' i)) :
    (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.coreArithmeticDef_34 t) (TensorLiouvilleTellNs.coreArithmeticDef_34 u)).ex F G ≤ ∏ i, (mvpoly_poly_eq_lem_28 s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    haveI : Nonempty (∀ i : Fin 0, M i) := ⟨fun i => i.elim0⟩
    have hp : ∀ {e : ∀ i, TensorLiouvilleTellNs (M i)} {φ : ∀ i, M i → ∀ l, (e i).X l},
        (∀ i, CoreArithmeticNs3032 (e i) (φ i)) → (TensorLiouvilleTellNs.coreArithmeticDef_34 e).TensorLiouvilleNs146 (TensorLiouvilleTellNs.polynomialRingsDef_20 _) := fun h =>
      core_arithmetic_prop_lem_2426 (CoreArithmeticNs3032.coreArithmeticDef_34 h) (CoreArithmeticNs3032.polynomialRingsDef_20 _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [TensorLiouvilleTellNs.coreArithmeticDef_34, TensorLiouvilleTellNs.polynomialRingsDef_20])
    rw [Fin.prod_univ_zero]
    exact (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (matrix_eq_lem_876 (hp ht) (hp hu)) hG).trans (tensor_liouville_eq_lem_458 F hs G).le
  | succ q ih =>
    rw [Fin.prod_univ_succ]
    refine (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (matrix_eq_lem_876 (core_arithmetic_eq_lem_11250 ht) (core_arithmetic_eq_lem_11250 hu)) hG).trans ?_
    rw [core_arithmetic_eq_lem_5140 F (Fin.consEquiv M).symm, core_arithmetic_eq_lem_12244 F s G]
    exact mul_le_mul_of_nonneg_left (ih (ht := fun i => ht i.succ) (hu := fun i => hu i.succ))
      (CoreArithmeticNs3752.exp_ne_zero_lem_4 F G _)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164
