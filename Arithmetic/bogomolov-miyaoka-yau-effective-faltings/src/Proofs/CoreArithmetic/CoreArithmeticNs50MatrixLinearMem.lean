import Proofs.ArtinGalois.ArtinGaloisNs2294Cont14

namespace Arithmetic2.CoreArithmeticNs50
namespace ArtinGaloisNs2294
open ArtinGaloisNs1868.V IsLocalRing
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U : ValuationSubring L} {f x y : L}

theorem matrix_linear_mem_lem_400 {φ : L} (h : φ ∈ ({f, f⁻¹} : Set L)) (hU : φ ∈ U) : gen W.toSubring {φ} ≤ core_arithmetic_eq_lem_236 W f U := fun x hx =>
  Subring.subset_closure ⟨φ, h, hU, 1, one_mem _, map_one _, by
    rw [one_mul]; exact isIntegral_algebraMap (x := (⟨x, hx⟩ : gen W.toSubring {φ}))⟩

theorem witt_subspace_mem_lem_512 (h : f ∈ U) : f ∈ core_arithmetic_eq_lem_236 W f U := matrix_linear_mem_lem_400 (.inl rfl) h (witt_subspace_mem_lem_370 rfl)

theorem core_arithmetic_mem_lem_272 (h : f⁻¹ ∈ U) : f⁻¹ ∈ core_arithmetic_eq_lem_236 W f U := matrix_linear_mem_lem_400 (.inr rfl) h (witt_subspace_mem_lem_370 rfl)

theorem artin_galois_mem_lem_718 (a : W) : algebraMap K L a ∈ core_arithmetic_eq_lem_236 W f U := (U.mem_or_inv_mem f).elim
  (fun h => matrix_linear_mem_lem_400 (.inl rfl) h (core_arithmetic_iff_lem_466 a.2)) fun h => matrix_linear_mem_lem_400 (.inr rfl) h (core_arithmetic_iff_lem_466 a.2)

theorem core_arithmetic_eq_lem_21780 (a : W) : tot_deg_sum_prod_exists_lem W (x - algebraMap K L a) = tot_deg_sum_prod_exists_lem W x := by
  ext V
  have m := (V.above a).2 a.2
  refine ⟨fun h => ⟨by simpa using add_mem h.1 m, fun b => ?_⟩, fun h => ⟨sub_mem h.1 m, fun b => ?_⟩⟩
  · simpa using h.2 (b - a)
  · simpa [sub_sub] using h.2 (a + b)

theorem val_abs_iff_lem_2 : U.valuation x⁻¹ < 1 ↔ x = 0 ∨ x ∉ U := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  · rw [← U.valuation_le_one_iff, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using x0))]
    simp only [x0, false_or, not_le]

variable [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] (h : CoreArithmeticStruct162) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem exp_le_of_measurable_lem (hf : Transcendental K f) (hU : WittSubspaceWeightNs2 W U) (hx : ∀ U', WittSubspaceWeightNs2 W U' → core_arithmetic_eq_lem_236 W f U = core_arithmetic_eq_lem_236 W f U' → x ∈ U') :
    x ∈ core_arithmetic_eq_lem_236 W f U := by
  obtain ⟨_, _, -, hb, hQ⟩ := h.basic K L W hW
  by_cases m : ConvexMeasureNs1152 K U f
  · rw [(h.val_fld_5898 K L W hW f hf U hU).2.2.2.2.2.1 m]
    exact hx U hU rfl
  exact h.locality K L W hW f hf U hU m x (fun b _ e => (((hb b).2 x).2.1.1 (hx _ (hb b).1 e.symm)).1)
    fun Q e => (((hQ Q).2 x).2.1.1 (hx _ (hQ Q).1 e.symm)).1

theorem shift (hf : Transcendental K f) (hU : WittSubspaceWeightNs2 W U) (a : W) (hx : x ∈ core_arithmetic_eq_lem_236 W f U ∨ x⁻¹ ∈ core_arithmetic_eq_lem_236 W f U) :
    x + algebraMap K L a ∈ core_arithmetic_eq_lem_236 W f U ∨ (x + algebraMap K L a)⁻¹ ∈ core_arithmetic_eq_lem_236 W f U := by
  obtain ⟨-, -, le, inv, -⟩ := h.val_fld_5898 K L W hW f hf U hU
  by_cases m : x ∈ core_arithmetic_eq_lem_236 W f U
  · exact .inl (add_mem m (artin_galois_mem_lem_718 a))
  have m' := hx.resolve_left m
  have x0 : x ≠ 0 := fun e => m (e ▸ zero_mem _)
  have l : U.valuation x⁻¹ < 1 := ((U.valuation_le_one_iff _).2 (le m')).lt_of_ne fun e => m (inv_inv x ▸ inv _ m' e)
  have := inv _ (add_mem (one_mem _) (mul_mem m' (artin_galois_mem_lem_718 a))) (U.valuation.map_one_add_of_lt (by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le l ((U.valuation_le_one_iff _).2 ((hU _).2 a.2))))
  refine .inr ?_
  convert mul_mem m' this using 1
  rw [← mul_inv, mul_add, mul_one, mul_inv_cancel_left₀ x0]

theorem core_arithmetic_subset_lem_68 (a : ∀ U, WittSubspaceWeightNs2 W U → x ∈ U ∨ y ∈ U) : tot_deg_sum_prod_exists_lem W x ⊆ tot_deg_sum_prod_exists_lem W (x + y) := fun V m => by
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hV V
  have t := (mv x).1 m
  obtain ⟨P, hP⟩ := prime_spectrum_ideal_prop_lem (t := (V.zmodZmodDef x)⁻¹) (fun e => t (IsAlgebraic.inv_iff.1 e)) 0
  have x0 : V.zmodZmodDef x ≠ 0 := fun e => t (e ▸ isAlgebraic_zero)
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using x0))] at hP
  obtain ⟨hy, le⟩ := ((hb ⟨V, P⟩).2 y).2.1.1 ((a _ (hb ⟨V, P⟩).1).resolve_left fun e =>
    hP.not_ge (((hb ⟨V, P⟩).2 x).2.1.1 e).2)
  have e : P.1 (V.zmodZmodDef x + V.zmodZmodDef y) = P.1 (V.zmodZmodDef x) := P.1.map_add_eq_of_lt_left (le.trans_lt hP)
  refine (mv _).2 ?_
  rw [V.zmod_le_lem_42 m.1 hy]
  exact artin_galois_eq_lem_4078 P (fun z => by rw [← e, z, map_zero] at hP; exact not_lt_zero hP) (e ▸ hP.ne')

theorem core_arithmetic_eq_lem_3418 (a : ∀ U, WittSubspaceWeightNs2 W U → x ∈ U ∨ y ∈ U) : tot_deg_sum_prod_exists_lem W (x + y) = tot_deg_sum_prod_exists_lem W x ∪ tot_deg_sum_prod_exists_lem W y := by
  refine Set.Subset.antisymm (fun V m => ?_) (Set.union_subset (core_arithmetic_subset_lem_68 h hW a)
    (add_comm x y ▸ core_arithmetic_subset_lem_68 h hW fun U hU => (a U hU).symm))
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hV V
  have : x ∈ V.V ∧ y ∈ V.V := (a _ V.above).elim (fun e => ⟨e, by simpa using sub_mem m.1 e⟩)
    fun e => ⟨by simpa using sub_mem m.1 e, e⟩
  have t := (mv _).1 m
  rw [V.zmod_le_lem_42 this.1 this.2] at t
  by_contra n
  exact t ((not_not.1 fun e => n (.inl ((mv _).2 e))).add (not_not.1 fun e => n (.inr ((mv _).2 e))))

theorem log_eventually_lem_8 (hf : Transcendental K f) (e : x + y = f) (a : ∀ U, WittSubspaceWeightNs2 W U → x ∈ U ∨ y ∈ U) (hU : WittSubspaceWeightNs2 W U)
    (hx : x ∈ U) (hy : y ∉ U) {U' : ValuationSubring L} (hU' : WittSubspaceWeightNs2 W U') (c : core_arithmetic_eq_lem_236 W f U = core_arithmetic_eq_lem_236 W f U') : y ∉ U' := by
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun z => hf (z ▸ isAlgebraic_zero)
  have sum_exists_of_lin_indep_lem : f ∉ U := fun m => hy (by simpa [← e] using sub_mem m hx)
  have i : f⁻¹ ∈ core_arithmetic_eq_lem_236 W f U := core_arithmetic_mem_lem_272 ((U.mem_or_inv_mem f).resolve_left sum_exists_of_lin_indep_lem)
  have dom := (h.val_fld_5898 K L W hW f hf U hU).2.2.2.2.2.2.2.1
  have l : U.valuation f⁻¹ < 1 := val_abs_iff_lem_2.2 (.inr sum_exists_of_lin_indep_lem)
  have q : x * f⁻¹ = 1 - y * f⁻¹ := by rw [eq_sub_iff_add_eq, ← add_mul, e, mul_inv_cancel₀ linear_recurrence_eq_lem_96]
  have m : x * f⁻¹ ∈ core_arithmetic_eq_lem_236 W f U := exp_le_of_measurable_lem h hW hf hU fun U' hU' c => by
    have := ((dom U' hU').1 c _ i).1
    exact (a U' hU').elim (mul_mem · this) fun m => q ▸ sub_mem (one_mem _) (mul_mem m this)
  have l' := ((dom U' hU').1 c _ m).2 (by
    rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le l ((U.valuation_le_one_iff _).2 hx))
  intro m'
  rw [q, U'.valuation.map_one_sub_of_lt (by
    rw [map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le (((dom U' hU').1 c _ i).2 l) ((U'.valuation_le_one_iff _).2 m'))] at l'
  exact l'.false

theorem complex_analytic_mem_lem_4 (hf : Transcendental K f) (e : x + y = f) (a : ∀ U, WittSubspaceWeightNs2 W U → x ∈ U ∨ y ∈ U) (hU : WittSubspaceWeightNs2 W U) :
    x ∈ core_arithmetic_eq_lem_236 W f U ∨ x⁻¹ ∈ core_arithmetic_eq_lem_236 W f U := by
  by_cases hx : x ∈ U
  · refine .inl (exp_le_of_measurable_lem h hW hf hU fun U' hU' c => ?_)
    by_cases hy : y ∈ U
    · have : f ∈ U' := (h.val_fld_5898 K L W hW f hf U' hU').2.2.1 (c ▸ witt_subspace_mem_lem_512 (e ▸ add_mem hx hy))
      exact (a U' hU').elim id fun m => by simpa [← e] using sub_mem this m
    · exact (a U' hU').resolve_right (log_eventually_lem_8 h hW hf e a hU hx hy hU' c)
  · exact .inr (exp_le_of_measurable_lem h hW hf hU fun U' hU' c => (U'.mem_or_inv_mem x).resolve_left (log_eventually_lem_8 h hW hf
      ((add_comm _ _).trans e) (fun U hU => (a U hU).symm) hU ((a U hU).resolve_left hx) hx hU' c))

theorem IsCoreArithmeticEqPred2 (hx : Transcendental K x) (hy : Transcendental K y) : ∃ f, Transcendental K f ∧
    tot_deg_sum_prod_exists_lem W f = tot_deg_sum_prod_exists_lem W x ∪ tot_deg_sum_prod_exists_lem W y ∧ ∀ U, WittSubspaceWeightNs2 W U → (x ∈ core_arithmetic_eq_lem_236 W f U ∨ x⁻¹ ∈ core_arithmetic_eq_lem_236 W f U) ∧
      (y ∈ core_arithmetic_eq_lem_236 W f U ∨ y⁻¹ ∈ core_arithmetic_eq_lem_236 W f U) := by
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨c, hc⟩ := artin_galois_exists_lem_6 (W := W) (σ := Fin 2) (matrix_linear_eq_of_finrank_lem (K := K) x y)
  have a : ∀ U, WittSubspaceWeightNs2 W U → (x - algebraMap K L (c 0))⁻¹ ∈ U ∨ (y - algebraMap K L (c 1))⁻¹ ∈ U := fun U hU => by
    have := hc U hU
    rw [Fin.exists_fin_two] at this
    refine this.imp ?_ ?_ <;>
      exact fun l => (U.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ l)
  have s : ∀ z, Transcendental K z → ∀ b : W, tot_deg_sum_prod_exists_lem W (z - algebraMap K L b)⁻¹ = tot_deg_sum_prod_exists_lem W z := fun z hz b =>
    (h.closure K L W hW _ fun e => hz (by simpa using e.add (isAlgebraic_algebraMap (b : K)))).2.2.1.trans
      (core_arithmetic_eq_lem_21780 b)
  have e := core_arithmetic_eq_lem_3418 h hW a
  rw [s x hx, s y hy] at e
  obtain ⟨V, m⟩ := (h.closure K L W hW x hx).2.1
  have t := ((hV V).2.2.2 _ (e.ge (.inl m))).1
  refine ⟨_, t, e, fun U hU => ⟨?_, ?_⟩⟩
  · simpa using shift h hW t hU (c 0) (x := x - algebraMap K L (c 0))
      (by simpa using (complex_analytic_mem_lem_4 h hW t rfl a hU).symm)
  · simpa using shift h hW t hU (c 1) (x := y - algebraMap K L (c 1))
      (by simpa using (complex_analytic_mem_lem_4 h hW t (add_comm _ _) (fun U hU => (a U hU).symm) hU).symm)

end ArtinGaloisNs2294
open ArtinGaloisNs2294

theorem abs_eq_lem_352 (h : CoreArithmeticStruct162) : CoreArithmeticNs202 := by
  intro K L _ _ _ _ _ _ W hW s ne
  induction ne using Finset.Nonempty.cons_induction with
  | singleton x =>
    refine fun t => ⟨x, t x (by simp), by simp, fun U hU y hy => ?_⟩
    rw [Finset.mem_singleton.1 hy]
    exact (U.mem_or_inv_mem x).imp witt_subspace_mem_lem_512 core_arithmetic_mem_lem_272
  | cons x s n ne ih =>
    intro t
    obtain ⟨y, hy, e, m⟩ := ih fun z hz => t z (Finset.mem_cons_of_mem hz)
    obtain ⟨f, hf, e', m'⟩ := IsCoreArithmeticEqPred2 h hW (t x (Finset.mem_cons_self _ _)) hy
    refine ⟨f, hf, by rw [e', e]; simp [Set.iUnion_or, Set.iUnion_union_distrib], fun U hU z hz => ?_⟩
    rcases Finset.mem_cons.1 hz with rfl | hz
    · exact (m' U hU).1
    · have := ((h.val_fld_5898 K L W hW f hf U hU).2.2.2.2.2.2.2.2 y hy (m' U hU).2).1
      exact (m U hU z hz).imp (this ·) (this ·)

end Arithmetic2.CoreArithmeticNs50
