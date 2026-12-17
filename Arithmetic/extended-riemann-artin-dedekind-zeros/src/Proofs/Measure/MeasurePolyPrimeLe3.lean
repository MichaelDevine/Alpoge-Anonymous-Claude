module
public import Proofs.Measure.MeasurePolyMatrixDefs9
public import Proofs.Measure.MeasurePolyPrimeLt
import Proofs.Measure.MeasurePrimeEventually6

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → aux_sym_6424 M) (s : OnePoint K)

private theorem aux_le_lem_1999 {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 2 * (n * (ε / (2 * (n + 1)))) ≤ ε := by
  have h : (0 : ℝ) < 2 * (n + 1) := by positivity
  have e := div_mul_cancel₀ ε h.ne'
  nlinarith [div_pos hε h]

theorem sum_le_lem_277 {V : aux_sym_6424 M} (h : aux_sym_6129 V (aux_sym_10283 p N z s) ≤ ∑ v ∈ N, aux_sym_6129 V (z v)) (a : ℝ) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 (V.step a)) (aux_sym_10283 p N z s) ≤ ∑ v ∈ N, aux_sym_6129 (aux_sym_6440.aux_sym_294 (V.step a)) (z v) :=
  aux_sym_6440.sum_le_of_finset_lem_68 N (fun _ => AuxNs3785.sum_le_lem_50 p N z s _) (sum_eq_lem_879 p N z s) h a
theorem eq_of_sum_lem_12 (C : M.AuxNs3039)
    (h : ∀ j, aux_sym_6129 (aux_sym_6440.aux_sym_294 (C.c j)) (aux_sym_10283 p N z s) ≤ ∑ v ∈ N, aux_sym_6129 (aux_sym_6440.aux_sym_294 (C.c j)) (z v)) :
    C.aux_decl_612 (aux_sym_10283 p N z s) = aux_sym_10283 p N (fun v => C.aux_decl_612 (z v)) s := by
  obtain ⟨ρ, hρ⟩ := aux_iff_lem_1713 C
  have hm : ∀ x : M.F, (C.aux_decl_612 x).aux_sym_181 = x.aux_sym_181 := fun x => aux_sym_6440.aux_eq_lem_4859 _ _ _ x
  refine aux_sym_6440.aux_eq_lem_3528 (fun a => AuxNs3785.le_of_sum_lem_34 p N z s (fun j : Fin C.n => C.c j.castSucc) ρ
    (C.auxDef_13070 Unit) hρ (fun j => h j.castSucc) _ (fun _ _ => rfl) a) ?_
  simp only [hm, sum_eq_lem_879, le_refl]
theorem dist_le_lem_289 {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : AuxNs420 M, aux_sym_3844.aux_sym_6360 O ≤ δ →
    dist (aux_sym_10283 p N (fun v => aux_decl_647 ⊤ O le_top (z v)) s) (aux_decl_647 ⊤ O le_top (aux_sym_10283 p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := AuxNs3785.aux_lem_29105 N z (ε := ε / 4) (by positivity)
  set B := 2 * (N.card * (A : ℝ)) * (2 * ∑ v ∈ N, aux_sym_2804 ((z v).aux_decl_133 A))
  have hB : 0 ≤ B := by have := Finset.sum_nonneg fun v (_ : v ∈ N) => aux_sym_6881 ((z v).aux_decl_133 A); positivity
  refine ⟨(ε ^ 2 / (4 * (B + 1))) ^ 2, by positivity, fun O hO => ?_⟩
  have hr : √(aux_sym_3844.aux_sym_6360 O) ≤ ε ^ 2 / (4 * (B + 1)) :=
    (Real.sqrt_le_sqrt hO).trans_eq (Real.sqrt_sq (by positivity))
  have hq : B * (ε ^ 2 / (4 * (B + 1))) ≤ (ε / 2) ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ε]
  have hmid := (AuxNs3785.dist_card_le_lem_2 p N (fun v => (z v).aux_decl_133 A) s A.coe_nonneg
    (fun v _ => aux_sym_6440.of_nnreal_lem_371 (z v) A) O).trans ((mul_le_mul_of_nonneg_left hr hB).trans hq)
  rw [pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero] at hmid
  have h1 := (dist_sum_le_lem_6 p N (fun v => aux_decl_647 ⊤ O le_top (z v)) (fun v => aux_decl_647 ⊤ O le_top ((z v).aux_decl_133 A)) s).trans
    (Finset.sum_le_sum fun v _ => dist_le_lem_251 ⊤ O le_top (z v) ((z v).aux_decl_133 A))
  have h3 := (dist_le_lem_251 ⊤ O le_top _ _).trans (dist_sum_le_lem_6 p N (fun v => (z v).aux_decl_133 A) z s)
  simp only [dist_comm ((z _).aux_decl_133 A)] at h3
  linarith [dist_triangle4 (aux_sym_10283 p N (fun v => aux_decl_647 ⊤ O le_top (z v)) s)
    (aux_sym_10283 p N (fun v => aux_decl_647 ⊤ O le_top ((z v).aux_decl_133 A)) s) (aux_decl_647 ⊤ O le_top (aux_sym_10283 p N (fun v => (z v).aux_decl_133 A) s))
    (aux_decl_647 ⊤ O le_top (aux_sym_10283 p N z s)), dist_comm (aux_sym_10283 p N (fun v => aux_decl_647 ⊤ O le_top ((z v).aux_decl_133 A)) s)
    (aux_decl_647 ⊤ O le_top (aux_sym_10283 p N (fun v => (z v).aux_decl_133 A) s))]
theorem dist_card_le_of_nnreal_lem_3 (A : ℝ≥0) : dist (aux_sym_10283 p N z s) ((aux_sym_10283 p N z s).aux_decl_133 (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).aux_decl_133 A) := by
  have hw : (aux_sym_10283 p N (fun v => (z v).aux_decl_133 A) s).AuxNs381 ((N.card * A : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    exact AuxNs3785.card_lem_114 p N _ s fun v _ => aux_sym_6440.of_nnreal_lem_371 (z v) A
  exact (aux_sym_6440.dist_le_of_nnreal_lem_60 hw).trans (by gcongr; exact dist_sum_le_lem_6 p N z _ s)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → aux_sym_3844.{0} K} {M' : aux_sym_3844.{0} K} (U : aux_sym_3844.AuxNs398 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).aux_sym_127 ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem aux_lem_633 (hx : ∀ v ∈ N, AuxNs2532 𝒰 (x v)) : AuxNs2532 𝒰 fun i => aux_sym_10283 p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := eventually_filter_le_of_finset_lem_3 N hx (ε := ε / (2 * (N.card + 1))) (by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (dist_card_le_of_nnreal_lem_3 p N _ s A).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi) zero_le_two).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact aux_le_lem_1999 hε _
theorem aux_lem_20426 (hx : ∀ v ∈ N, AuxNs2532 𝒰 (x v)) (y : OnePoint K → aux_sym_6424 M') (hy : ∀ v ∈ N, AuxNs2594 U (x v) (y v)) :
    AuxNs2594 U (fun i => aux_sym_10283 p N (fun v => x v i) s) (aux_sym_10283 p N y s) := by
  obtain ⟨L, hL⟩ := AuxNs2532.aux_exists_lem_240 U hC (aux_lem_633 p N s hC x hx)
  suffices e : L = aux_sym_10283 p N y s from e ▸ hL
  refine eq_of_forall_dist_le fun ε hε => ?_
  set δ := ε / (2 * (N.card + 1))
  obtain ⟨e, R, w, hw, h_step_42453⟩ := AuxNs3785.aux_lem_14989 p N hC hx (ε := δ) (by positivity)
  have hc : ((p : ℝ≥0) ^ e)⁻¹ ≠ 0 := inv_ne_zero
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have h_step_28585 : ∀ v, AuxNs2532 𝒰 (w v) := fun v => of_nnreal_lem_67 fun i => AuxNs3785.aux_lem_3694 (hw v i)
  have h_step_28142 : ∀ v, AuxNs2532 𝒰 fun i => ((p : ℝ≥0) ^ e)⁻¹ • w v i := fun v =>
    of_nnreal_lem_67 (R := ((p : ℝ≥0) ^ e)⁻¹ * R) fun i => by
      rw [NNReal.coe_mul]; exact (AuxNs3785.aux_lem_3694 (hw v i)).smul _
  choose y' hy' using fun v => AuxNs2532.aux_exists_lem_240 U hC (h_step_28585 v)
  have d1 : dist L (aux_sym_10283 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) ≤ N.card * δ := by
    refine AuxNs2594.aux_le_lem_87 hC (aux_lem_633 p N s hC x hx) (aux_lem_633 p N s hC _ fun v _ => h_step_28142 v) hL
      (AuxNs3785.nnreal_lem_52 p N s (fun v _ i => hw v i) (fun v _ => hy' v) e) (h_step_42453.mono fun i hi => ?_)
    refine (dist_sum_le_lem_6 p N _ _ s).trans ((Finset.sum_le_sum hi).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have d2 : dist (aux_sym_10283 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) (aux_sym_10283 p N y s) ≤ N.card * δ := by
    refine (dist_sum_le_lem_6 p N _ _ s).trans
      ((Finset.sum_le_sum fun v aux_sym_6589 => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [dist_comm]
    exact AuxNs2594.aux_le_lem_87 hC (hx v aux_sym_6589) (h_step_28142 v) (hy v aux_sym_6589) ((hy' v).smul hc) (h_step_42453.mono fun i hi => hi v aux_sym_6589)
  linarith [dist_triangle L (aux_sym_10283 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) (aux_sym_10283 p N y s),
    aux_le_lem_1999 hε N.card]
omit hC [Infinite K] in
theorem _root_.aux_sym_4249.aux_sym_10033.aux_iff_lem_2037 {x : ∀ i, (M i).F} (hx : aux_sym_6440.AuxNs2532 𝒰 x) (y : M'.F) : AuxNs2594 U x y ↔ y = U.aux_decl_25 x := by
  have h : AuxNs2594 U x (U.aux_decl_25 x) := i_inf_iff_lem_2.2 fun a => (U.auxDef_7650 Unit).aux_sym_3316 hx a
  exact ⟨fun h' => h'.aux_lem_392 h, fun e => e ▸ h⟩
theorem aux_eq_lem_14147 (hx : ∀ v ∈ N, aux_sym_6440.AuxNs2532 𝒰 (x v)) :
    aux_sym_10283 p N (fun v => U.aux_decl_25 (x v)) s = U.aux_decl_25 fun i => aux_sym_10283 p N (fun v => x v i) s :=
  (aux_iff_lem_2037 U (aux_lem_633 p N s hC x hx) _).1
    (aux_lem_20426 p N s U hC x hx _ fun v aux_sym_6589 => (aux_iff_lem_2037 U (hx v aux_sym_6589) _).2 rfl)
end Ultra
theorem of_sum_lem_30 {I : Type} {𝒰 : Ultrafilter I} (C : I → M.AuxNs3039) {M' : aux_sym_3844.{0} K}
    (U : aux_sym_3844.AuxNs398 𝒰 (fun i => (C i).aux_sym_8744) M') {V : aux_sym_6424 M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : aux_sym_6129 V (aux_sym_10283 p N z s) ≤ ∑ v ∈ N, aux_sym_6129 V (z v)) :
    (U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_4638 (aux_sym_10283 p N z s) =
      aux_sym_10283 p N (fun v => (U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_4638 (z v)) s := by
  have hgr : ∀ i, (C i).aux_sym_10573.aux_sym_4638 (aux_sym_10283 p N z s) = aux_sym_10283 p N (fun v => (C i).aux_sym_10573.aux_sym_4638 (z v)) s := fun i =>
    eq_of_sum_lem_12 p N z s (C i) fun j => by
      rcases hC i j with hj | hj | ⟨t, hj⟩ <;> rw [hj]
      · simp only [aux_sym_6440.aux_eq_lem_4633, sum_eq_lem_879, le_refl]
      · simp only [aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076, Finset.sum_const_zero, le_refl]
      · exact sum_le_lem_277 p N z s h t
  have h_step_42243 : ∀ i, (C i).aux_sym_8744.aux_sym_127 ≤ M.aux_sym_127 := fun i => by
    have hlg := (C i).aux_sym_10573.aux_sym_6370 Unit ⊤; rw [(C i).aux_sym_10573.aux_sym_6579 Unit] at hlg; exact hlg.le
  rw [aux_sym_3844.AuxNs398.aux_eq_lem_12887 U _ (aux_sym_10283 p N z s), funext hgr, ← aux_eq_lem_14147 p N s U h_step_42243 (fun v i => (C i).aux_sym_10573.aux_sym_4638 (z v))
    fun v _ => aux_sym_3844.AuxNs398.aux_lem_33129 (𝒰 := 𝒰) (fun i => (C i).aux_sym_10573) (z v)]
  exact aux_eq_lem_12947 p N _ _ s fun v _ => (aux_sym_3844.AuxNs398.aux_eq_lem_12887 U _ (z v)).symm
end aux_sym_4249.aux_sym_1256
