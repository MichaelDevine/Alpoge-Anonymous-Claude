module

public import Proofs.CoreArithmetic.CoreArithmeticNs1106OneTensorLiouvilleEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1106CoreArithmeticTendsto

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1106
open CoreArithmeticNs170 CoreArithmeticNs170.Sub CoreArithmeticNs1212
variable {C R : Type} {r r' : PolynomialRingsNs2058 C R} (ρ : CoreArithmeticNs1212 r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem core_arithmetic_le_lem_2230 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem abs_le_lem_1646 (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem abs_eq_lem_430 (x : Tag C) (a : ι → Tag C) : ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (core_arithmetic_le_lem_2230 ρ (fun o : Option ι => o.elim x a) none)
    (Finset.sup_le fun i _ => core_arithmetic_le_lem_2230 ρ (fun o : Option ι => o.elim x a) (some i)))
  rintro (_ | i) -
  exacts [le_sup_left, le_sup_of_le_right (core_arithmetic_le_lem_2230 ρ a i)]

theorem abs_eq_lem_1516 (x : Tag R) (b : κ → Tag R) : ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b := by
  refine le_antisymm (le_inf (abs_le_lem_1646 ρ (fun o : Option κ => o.elim x b) none)
    (Finset.le_inf fun k _ => abs_le_lem_1646 ρ (fun o : Option κ => o.elim x b) (some k))) (Finset.le_inf ?_)
  rintro (_ | k) -
  exacts [inf_le_left, inf_le_of_right_le (abs_le_lem_1646 ρ b k)]

theorem core_arithmetic_eq_lem_13462 (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [high]
theorem matrix_eq_lem_2284 (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [low]

theorem tensor_liouville_le_lem_50 {u u₀ : C} (h : r.MatrixStruct16 u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have le := ENNReal.coe_le_coe.2 (h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c)
  rw [← tensor_liouville_eq_lem_50 ρ, ← tensor_liouville_eq_lem_50 ρ, abs_eq_lem_430, abs_eq_lem_430, core_arithmetic_eq_lem_13462, sup_idem] at le
  have fin : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ∞ := by
    rw [← core_arithmetic_eq_lem_13462, tensor_liouville_eq_lem_50]; exact ENNReal.coe_ne_top
  rw [← ρ.M.matrix_linear_eq_lem_12718, sup_assoc, ρ.M.rel_add (le_sup_right : _ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right,
    ρ.M.matrix_linear_eq_lem_12718, ρ.M.matrix_linear_eq_lem_12718] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right fin).1 (le.trans_eq (zero_add _).symm)))

theorem tensor_liouville_le_lem_54 {τ t₀ : R} (h : r.CoreArithmeticNs898 τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have le := ENNReal.coe_le_coe.2 (h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c)
  rw [← tensor_liouville_eq_lem_50 ρ, ← tensor_liouville_eq_lem_50 ρ, abs_eq_lem_1516, abs_eq_lem_1516, matrix_eq_lem_2284, inf_idem] at le
  have fin : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ∞ := by
    rw [← matrix_eq_lem_2284, tensor_liouville_eq_lem_50]; exact ENNReal.coe_ne_top
  rw [inf_comm, core_arithmetic_eq_lem_25410, inf_comm] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_left fin).1 (le.trans_eq (add_zero _).symm)))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem core_arithmetic_ne_of_prime_lem_2 (x : Tag C) : ρ.M.rel (ρ.U x ⊔ ρ.K k₀) (ρ.K k₀) ≠ ∞ := by
  rw [ρ.M.matrix_linear_eq_lem_12718, matrix_eq_lem_2910]; exact ENNReal.coe_ne_top

private theorem deriv_exists_of_mvpoly_poly_lem_14 : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧ ρ.M.rel (t.inf id) G ≤ ε :=
  core_arithmetic_le_lem_1810 ρ.M _ (ρ.K k₀) _ ⟨0, le_rfl, rfl⟩ (fun _ ⟨_, _, e⟩ => e ▸ le_sup_right) (core_arithmetic_ne_of_prime_lem_2 ρ k₀ _)

theorem abs_exists_lem_32 : IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) := by
  have h := (deriv_exists_of_mvpoly_poly_lem_14 ρ k₀ γ c b).imp fun _ => And.left
  rw [core_arithmetic_prop_lem_2, dite_eq_left h]
  exact h.choose_spec

theorem convex_measure_le_lem_4042 {y : ℝ} (hy : 0 ≤ y) : ρ.core_arithmetic_prop_lem_2 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (abs_exists_lem_32 ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem matrix_linear_eq_zero_lem_1060 {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) : A ≤ ρ.core_arithmetic_prop_lem_2 k₀ γ c b :=
  (abs_exists_lem_32 ρ k₀ γ c b).2 fun _ ⟨y, hy, e⟩ => e ▸ h y hy

theorem tensor_liouville_le_lem_214 {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, sum_ne_zero_of_abs_lem⟩ := deriv_exists_of_mvpoly_poly_lem_14 ρ k₀ γ c b
  obtain ⟨t, ht, le⟩ := sum_ne_zero_of_abs_lem ε hε
  choose! y hy e using ht
  refine ⟨t.image y, fun _ h => ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 h
    exact hy hA
  · rw [(abs_exists_lem_32 ρ k₀ γ c b).unique hG]
    exact (ρ.M.convex_measure_le_lem_2076 (Finset.le_inf fun A hA => (inf_le (mem_image_of_mem y hA)).trans (e hA).ge) G).trans le

theorem tensor_liouville_le_lem_94 {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.core_arithmetic_prop_lem_2 k₀ γ c b ≤ ρ.core_arithmetic_prop_lem_2 k₀ γ c' b' :=
  matrix_linear_eq_zero_lem_1060 ρ k₀ γ c' b' fun y hy => (convex_measure_le_lem_4042 ρ k₀ γ c b hy).trans <| sup_le_sup_right
    (ρ.mono_fld_14 (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, sub_le_sub hc (mul_le_mul_of_nonneg_left hb hy)⟩)) _

theorem exp_eq_lem_82 (h : r.HasHasseSchmidtDerivationKernel) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) = ENNReal.ofReal ((Real.exp δ - 1) * r.mvpoly_poly_eq_lem k₀ x) := by
  have le : ρ.U x ≤ ρ.U (x.up δ) := ρ.mono_fld_14 ⟨rfl, le_add_of_nonneg_right hδ⟩
  have add := ρ.M.rel_add (le_sup_right : ρ.K k₀ ≤ ρ.U x ⊔ ρ.K k₀) (sup_le_sup_right le _)
  rw [ρ.M.matrix_linear_eq_lem_12718, ρ.M.matrix_linear_eq_lem_12718, matrix_eq_lem_2910, matrix_eq_lem_2910] at add
  have shift : (r.N (fun _ : Unit => k₀) (fun _ : Unit => x.up δ) 1 : ℝ) = Real.exp δ * r.mvpoly_poly_eq_lem k₀ x :=
    h.col (fun _ : Unit => k₀) (fun _ : Unit => x) 1 δ
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top add.symm, sub_mul, one_mul, ← shift, CoreArithmeticNs760.mvpoly_poly_eq_lem,
    ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

theorem abs_exists_lem_446 (h : r.HasHasseSchmidtDerivationKernel) : IsGLB {A | ∃ b' < b, A = ρ.core_arithmetic_prop_lem_2 k₀ γ c b'} (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) := by
  refine ⟨fun _ ⟨b', hb, e⟩ => e ▸ tensor_liouville_le_lem_94 ρ k₀ γ le_rfl hb.le, fun G hG => matrix_linear_eq_zero_lem_1060 ρ k₀ γ c b fun y hy => ?_⟩
  let x : Tag C := ⟨γ y, c - y * b⟩
  have lim : Tendsto (fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.mvpoly_poly_eq_lem k₀ x)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.mvpoly_poly_eq_lem k₀ x) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ρ.M.strict (le_zero_iff.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun η hη => ?_)))
  have hη : 0 < η := hη
  rw [← exp_eq_lem_82 ρ k₀ h x (mul_nonneg hy hη.le)]
  refine ρ.M.convex_measure_le_lem_2076 ((hG ⟨b - η, sub_lt_self b hη, rfl⟩).trans ((convex_measure_le_lem_4042 ρ k₀ γ c _ hy).trans_eq ?_)) _
  rw [show x.up (y * η) = ⟨γ y, c - y * (b - η)⟩ from Tag.ext rfl (by simp only [Tag.up, x]; ring)]

variable (ρ' : CoreArithmeticNs1212 r')

theorem core_arithmetic_eq_lem_11978 (x : Tag C) :
    CoreArithmeticNs262 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  have h := CoreArithmeticNs262.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → _)
    (Matrix.of fun (_ : Unit) _ => 1) 0 (1 : Matrix Unit Unit ℚ)
  simpa [matrix_eq_lem_2192, matrix_eq_lem_208, matrix_mem_lem_262, matrix_eq_lem_2284] using h

theorem core_arithmetic_eq_lem_6004 {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) : CoreArithmeticNs262 ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton y => simpa only [inf_singleton] using core_arithmetic_eq_lem_11978 ρ k₀ ρ' (x y)
  | cons y Y hy _ ih => simpa only [inf_cons] using (core_arithmetic_eq_lem_11978 ρ k₀ ρ' (x y)).inf ih

private theorem tendsto_eq_lem_320 {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) ≤ ε n)
    (h_step_hyp_5020 : ∀ n, Y n ⊆ Z n) (IsConvexMeasureExistsPred82 : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) +
      ρ.M.rel (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le) fun n => ?_
  rw [ρ.M.convex_measure_eq_zero_lem_766 (Finset.le_inf fun y hy => convex_measure_le_lem_4042 ρ k₀ γ c b (IsConvexMeasureExistsPred82 n y hy)), add_zero]
  exact (ρ.M.convex_measure_le_lem_2076 (inf_mono (h_step_hyp_5020 n)) _).trans (hY n)

theorem tensor_liouville_eq_lem_736 : CoreArithmeticNs262 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) (ρ'.core_arithmetic_prop_lem_2 k₀ γ c b) := by
  have pos : ∀ n : ℕ, (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hY sum_ne_zero_of_abs_lem using fun n => tensor_liouville_le_lem_214 ρ k₀ γ c b (pos n)
  choose Y' hY' mvpoly_poly_val_iff_lem_2 using fun n => tensor_liouville_le_lem_214 ρ' k₀ γ c b (pos n)
  have IsConvexMeasureExistsPred82 : ∀ n, ∀ y ∈ insert 0 (Y n ∪ Y' n), (0 : ℝ) ≤ y := fun n y hy => by
    rcases mem_insert.1 hy with rfl | hy
    exacts [le_rfl, (mem_union.1 hy).elim (hY n y) (hY' n y)]
  exact .lim (fun n => core_arithmetic_eq_lem_6004 ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) fun y => ⟨γ y, c - y * b⟩)
    (tendsto_eq_lem_320 ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero sum_ne_zero_of_abs_lem
      (fun _ => subset_union_left.trans (subset_insert _ _)) IsConvexMeasureExistsPred82)
    (tendsto_eq_lem_320 ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero mvpoly_poly_val_iff_lem_2
      (fun _ => subset_union_right.trans (subset_insert _ _)) IsConvexMeasureExistsPred82)
end cut

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1106
