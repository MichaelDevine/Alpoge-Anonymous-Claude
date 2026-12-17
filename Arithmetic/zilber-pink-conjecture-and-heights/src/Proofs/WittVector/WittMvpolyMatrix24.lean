import Proofs.WittVector.WittMvpolyMatrix38
import Proofs.WittVector.WittMvpolyPoly89

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs306.aux_sym_8188
open aux_sym_5167.E.AuxNs306

open aux_sym_6310 aux_sym_6310.WittMvpolyNs27 in
theorem aux_lem_5853 : auxDef_12046 := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := aux_ne_zero_lem_853 (A := aux_sym_87 n m) (C := Option (Fin q) × auxDef_12854 p n m l c T)
    (k := k) (fun a => a.wt (aux_sym_6277 p)) (fun cc => aux_sym_5807 p n m l c T cc.2) hx0 hx1
    (by rw [ennreal_nnreal_le_lem_43]; simpa [aux_sym_127] using hx)
    (fun cc a' => aux_decl_68 p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => le_of_witt_matrix_lem _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * aux_decl_68 p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * aux_decl_68 p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨aux_decl_80 u, aux_ne_zero_lem_347 hu0, aux_le_lem_1059 u, ?_, fun b i => aux_lem_30840 (hsome b) i,
    fun b e i0 i => mvpoly_of_witt_matrix_lem_2 (B' b) e i0 i (aux_lem_16412 (hsome b) i),
    fun b e i0 => aux_lem_6988 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := eq_of_mvpoly_lem_88 (aux_le_lem_1059 u) hd
  have aux_sym_10764 : ∀ i, a.wt (aux_sym_6729 p i) ≤ (l + c) * T := fun i => by
    have := aux_lem_30840 hnone i (aux_sym_240 a) (by rwa [aux_sym_324, aux_eq_lem_5603])
    rwa [finsupp_eq_lem_157] at this
  rw [finsupp_eq_lem_157, sum_eq_lem_634]
  calc ∑ i, a.wt (aux_sym_6729 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => aux_sym_10764 i
    _ = n * ((l + c) * T) := by simp

open aux_sym_4249.AuxNs4096.aux_sym_9450 in
theorem aux_lem_26480 : auxDef_7841 := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (AuxNs2445.matrixDef_78 (WittVector p K))
  obtain ⟨Q, rfl⟩ := AuxNs2445.aux_lem_1187 hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have aux_sym_4786 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), aux_iff_lem_707.2 ⟨fun i => aux_sym_6919.2 fun a ha => ?_, ?_⟩⟩
  · have aux_sym_10764 := hP.up 0 i
    rw [show AuxNs2445.matrixDef_78 (WittVector p K) 0 = 1 from rfl, aux_sym_6310.aux_sym_324, aux_sym_6310.aux_eq_lem_5603] at aux_sym_10764
    have hinj : Function.Injective fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := aux_sym_10764 _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [AuxNs2445.finsupp_lem_56, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he aux_sym_3326
    refine aux_iff_lem_488.2 fun I a ha => ?_
    have h := AuxNs2445.le_of_witt_lem hP v (Nat.not_dvd_of_pos_of_lt he (aux_sym_3326.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg aux_sym_4786 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [AuxNs2445.aux_eq_lem_14175, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end aux_sym_5167.E.AuxNs306.aux_sym_8188
