module
public import Proofs.CoreArithmetic.FieldZmod370
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
namespace CoreArithmeticNs2578
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {m : ℕ}

theorem combinatorics_graph_eq_lem_3650 (v v' : O) : zmodDef_370 b m (v + v') = zmodDef_370 b m v + zmodDef_370 b m v' := by
  funext j
  simp [zmodDef_370]

theorem zmod_eq_zero_lem_72 (w : O) : zmodDef_370 b m ((m : ℤ) • w) = 0 := by
  funext j
  simp only [zmodDef_370, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem zmod_eq_lem_198 [NeZero m] (x : convexMeasureDef_696 D m) : zmodDef_370 b m (core_arithmetic_iff_lem_206 b x) = x := by
  funext j
  simp only [zmodDef_370, core_arithmetic_iff_lem_206]
  rw [Module.Basis.repr_sum_self]
  simp

theorem core_arithmetic_eq_lem_20684 {v v' : O} (h : zmodDef_370 b m v = zmodDef_370 b m v') :
    ∃ w : O, v = v' + (m : ℤ) • w := by
  have hd : ∀ j, (m : ℤ) ∣ b.repr v j - b.repr v' j := fun j =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h j).symm
  refine ⟨∑ j, ((b.repr v j - b.repr v' j) / m) • b j, b.repr.injective (Finsupp.ext fun j => ?_)⟩
  simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_sum_self]
  rw [Int.mul_ediv_cancel' (hd j)]
  ring

theorem combinatorics_graph_eq_lem_3872 (t : O) {v v' : O} (h : zmodDef_370 b m v = zmodDef_370 b m v') :
    zmodDef_370 b m (t * v) = zmodDef_370 b m (t * v') := by
  obtain ⟨w, rfl⟩ := core_arithmetic_eq_lem_20684 b h
  rw [mul_add, mul_smul_comm, combinatorics_graph_eq_lem_3650, zmod_eq_zero_lem_72, add_zero]

def core_arithmetic_eq_lem_146 (t : O) (x : convexMeasureDef_696 D m) : convexMeasureDef_696 D m := zmodDef_370 b m (t * core_arithmetic_iff_lem_206 b x)

theorem core_arithmetic_eq_lem_1194 [NeZero m] {v l t v' : O} (h : v = l + t * v') :
    zmodDef_370 b m v = zmodDef_370 b m l + core_arithmetic_eq_lem_146 b t (zmodDef_370 b m v') := by
  rw [h, combinatorics_graph_eq_lem_3650]
  unfold core_arithmetic_eq_lem_146
  rw [combinatorics_graph_eq_lem_3872 b t (zmod_eq_lem_198 b (zmodDef_370 b m v')).symm]

theorem sum_exists_lem_124 {ι : Type} (s : Finset ι) (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, card_abs_prod_le_lem (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, ConvexMeasureNs72.abs_eq_zero_lem_78 (fun ω h => by simp at h)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := A i) (C := fun ω => ∃ i ∈ s, A i ω) ?_) (by linarith)
    intro ω h1 h2 h3
    obtain ⟨i', hi', h⟩ := h3
    rcases Finset.mem_insert.mp hi' with rfl | hi'
    · exact h1 h
    · exact h2 ⟨i', hi', h⟩

variable (n k : ℕ) (a : ℕ → O)

def zmodAbsZmodDef_2 (g : ℕ → convexMeasureDef_696 D m) : ℕ → convexMeasureDef_696 D m
  | 0 => g n
  | d + 1 => if k < n - (d + 1) then g (n - (d + 1)) + core_arithmetic_eq_lem_146 b (a (n - (d + 1))) (zmodAbsZmodDef_2 g d)
      else g (n - (d + 1))

def coreArithmeticDef_2058 (g : ℕ → convexMeasureDef_696 D m) (j : ℕ) : convexMeasureDef_696 D m := zmodAbsZmodDef_2 b n k a g (n - j)

theorem core_arithmetic_lt_lem_38 (g : ℕ → convexMeasureDef_696 D m) : coreArithmeticDef_2058 b n k a g n = g n := by
  simp [coreArithmeticDef_2058, zmodAbsZmodDef_2]

theorem core_arithmetic_eq_lem_7790 (g : ℕ → convexMeasureDef_696 D m) {j : ℕ} (hkj : k < j) (hjn : j < n) :
    coreArithmeticDef_2058 b n k a g j = g j + core_arithmetic_eq_lem_146 b (a j) (coreArithmeticDef_2058 b n k a g (j + 1)) := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [coreArithmeticDef_2058, e1, zmodAbsZmodDef_2, e2, ite_eq_left hkj]
  rfl

theorem core_arithmetic_eq_lem_21076 (g : ℕ → convexMeasureDef_696 D m) {j : ℕ} (hkj : ¬ k < j) (hjn : j < n) : coreArithmeticDef_2058 b n k a g j = g j := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [coreArithmeticDef_2058, e1, zmodAbsZmodDef_2, e2, ite_eq_right hkj]

def IsCoreArithmeticLtPred62 (g : Fin (n + 1) → convexMeasureDef_696 D m) (j : ℕ) : convexMeasureDef_696 D m := if h : j < n + 1 then g ⟨j, h⟩ else 0

theorem core_arithmetic_eq_lem_5582 (g : Fin (n + 1) → convexMeasureDef_696 D m) {j : ℕ} (hj : j < n + 1) : IsCoreArithmeticLtPred62 n g j = g ⟨j, hj⟩ := by
  simp [IsCoreArithmeticLtPred62, hj]

def det_eq_lem_342 (g : Fin (n + 1) → convexMeasureDef_696 D m) : Fin (n + 1) → convexMeasureDef_696 D m := fun j => coreArithmeticDef_2058 b n k a (IsCoreArithmeticLtPred62 n g) j

def IsZmodZmodLePred2 (e : Fin (n + 1) → convexMeasureDef_696 D m) : Fin (n + 1) → convexMeasureDef_696 D m := fun j =>
  if k < (j : ℕ) ∧ (j : ℕ) < n then e j - core_arithmetic_eq_lem_146 b (a j) (IsCoreArithmeticLtPred62 n e (j + 1)) else e j

theorem core_arithmetic_eq_of_zmod_lem_40 (g : Fin (n + 1) → convexMeasureDef_696 D m) : IsZmodZmodLePred2 b n k a (det_eq_lem_342 b n k a g) = g := by
  funext ⟨j, hj⟩
  simp only [IsZmodZmodLePred2, det_eq_lem_342, Fin.val_mk]
  split_ifs with h
  · have h1 : IsCoreArithmeticLtPred62 n (det_eq_lem_342 b n k a g) (j + 1) = coreArithmeticDef_2058 b n k a (IsCoreArithmeticLtPred62 n g) (j + 1) := by
      rw [core_arithmetic_eq_lem_5582 n _ (show j + 1 < n + 1 by omega)]
      rfl
    rw [h1, core_arithmetic_eq_lem_7790 b n k a _ h.1 h.2, core_arithmetic_eq_lem_5582 n g hj, add_sub_cancel_right]
  · by_cases hjn : j < n
    · rw [core_arithmetic_eq_lem_21076 b n k a _ (fun hk => h ⟨hk, hjn⟩) hjn, core_arithmetic_eq_lem_5582 n g hj]
    · obtain rfl : j = n := by omega
      rw [core_arithmetic_lt_lem_38, core_arithmetic_eq_lem_5582 _    g hj]

theorem inj_eq_lem_244 : Function.Injective (det_eq_lem_342 b n k a (m := m)) :=
  Function.LeftInverse.injective (core_arithmetic_eq_of_zmod_lem_40 b n k a)

def IsBijNePred [NeZero m] : (Fin (n + 1) → convexMeasureDef_696 D m) ≃ (Fin (n + 1) → convexMeasureDef_696 D m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inj_eq_lem_244 b n k a))

theorem core_arithmetic_exists_lem_354 [NeZero m] (hk : k ≤ n) (ℓ H : ℕ → towerBound → O) {F : towerBound → (Fin (n + 1) → convexMeasureDef_696 D m)}
    (hF : MatrixLinearNs1134 F) (ε : Fin (n + 1) → ℝ)
    (h_eq_hyp_8116 : ∀ j : Fin (n + 1), card_abs_prod_le_lem (fun ω => F ω j ≠ zmodDef_370 b m (ℓ j ω)) ≤ ε j) {w : ℝ} (hw : 0 ≤ w)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n → card_abs_prod_le_lem (fun ω => H j ω ≠ ℓ j ω + a j * H (j + 1) ω) ≤ w) :
    ∃ E : towerBound → (Fin (n + 1) → convexMeasureDef_696 D m), MatrixLinearNs1134 E ∧
      card_abs_prod_le_lem (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ zmodDef_370 b m (H j ω)) ≤ ∑ j, ε j + n * w := by
  refine ⟨fun ω => IsBijNePred b n k a (F ω), CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hF _, ?_⟩
  have key : ∀ ω, (∀ j : Fin (n + 1), F ω j = zmodDef_370 b m (ℓ j ω)) →
      (∀ j ∈ Finset.Ioo k n, H j ω = ℓ j ω + a j * H (j + 1) ω) →
      ∀ d j, n - j = d → j < n + 1 → j ≠ k → coreArithmeticDef_2058 b n k a (IsCoreArithmeticLtPred62 n (F ω)) j = zmodDef_370 b m (H j ω) := by
    intro ω hF' hC d
    induction d with
    | zero =>
      intro j hd hj hjk
      have matrix_linear_eq_lem_14132 : k < n := by omega
      rw [show j = n by omega, core_arithmetic_lt_lem_38, htop matrix_linear_eq_lem_14132, core_arithmetic_eq_lem_5582 n _ (Nat.lt_succ_self n)]
      exact hF' ⟨n, Nat.lt_succ_self n⟩
    | succ d ih =>
      intro j hd hj hjk
      have hjn : j < n := by omega
      have h_le_hyp_7938 : IsCoreArithmeticLtPred62 n (F ω) j = zmodDef_370 b m (ℓ j ω) := by
        rw [core_arithmetic_eq_lem_5582 n _ hj]
        exact hF' ⟨j, hj⟩
      by_cases hkj : k < j
      · rw [core_arithmetic_eq_lem_7790 b n k a _ hkj hjn, ih (j + 1) (by omega) (by omega) (by omega), h_le_hyp_7938]
        exact (core_arithmetic_eq_lem_1194 b (hC j (Finset.mem_Ioo.mpr ⟨hkj, hjn⟩))).symm
      · rw [core_arithmetic_eq_lem_21076 b n k a _ hkj hjn, h_le_hyp_7938, polynomial_rings_le_of_mvpoly_poly_lem_152 j (by omega)]
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ IsBijNePred b n k a (F ω) j ≠ zmodDef_370 b m (H j ω)) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), F ω j ≠ zmodDef_370 b m (ℓ j ω)) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a j * H (j + 1) ω) := by
    rintro ω ⟨j, hjk, coeff_ne_zero_of_val_lem⟩
    by_contra hc
    push_neg at hc
    exact coeff_ne_zero_of_val_lem (key ω (fun j => hc.1 j (Finset.mem_univ _)) hc.2 _ j rfl j.2 hjk)
  refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 hsub) (le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 (fun ω h1 h2 h => h.elim h1 h2)) ?_)
  refine add_le_add ?_ ?_
  · exact le_trans (sum_exists_lem_124 Finset.univ (fun j ω => F ω j ≠ zmodDef_370 b m (ℓ j ω)))
      (Finset.sum_le_sum fun j _ => h_eq_hyp_8116 j)
  · refine le_trans (sum_exists_lem_124 (Finset.Ioo k n) (fun j ω => H j ω ≠ ℓ j ω + a j * H (j + 1) ω))
      (le_trans (Finset.sum_le_sum fun j hj =>
        hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2) ?_)
    rw [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul]
    gcongr
    exact_mod_cast (by omega : n - k - 1 ≤ n)

end CoreArithmeticNs2578
end AnalyticZeroFree.Field
