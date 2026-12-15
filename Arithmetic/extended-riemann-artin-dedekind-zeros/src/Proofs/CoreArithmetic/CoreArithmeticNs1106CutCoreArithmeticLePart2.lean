module

public import Proofs.CoreArithmetic.CoreArithmeticNs1106OneTensorLiouvilleEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1106CoreArithmeticLe

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1106
open CoreArithmeticNs170 CoreArithmeticNs170.Sub CoreArithmeticNs1212
variable {C R : Type} {r r' : PolynomialRingsNs2058 C R} (ρ : CoreArithmeticNs1212 r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem core_arithmetic_le_lem_2230 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem abs_le_lem_1646 (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem abs_eq_lem_430 (x : Tag C) (a : ι → Tag C) :
    ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a :=
  eq_of_forall_ge_iff fun z => by simp [CoreArithmeticNs1212.high, Option.forall]

theorem abs_eq_lem_1516 (x : Tag R) (b : κ → Tag R) :
    ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b :=
  eq_of_forall_le_iff fun z => by simp [CoreArithmeticNs1212.low, Option.forall]

theorem core_arithmetic_eq_lem_13462 (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [CoreArithmeticNs1212.high]
theorem matrix_eq_lem_2284 (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [CoreArithmeticNs1212.low]

theorem tensor_liouville_le_lem_50 {u u₀ : C} (h : r.MatrixStruct16 u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have e := fun v => tensor_liouville_eq_lem_50 ρ (fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨u₀, c⟩) b
  simp only [abs_eq_lem_430, core_arithmetic_eq_lem_13462] at e
  have hu0 := e u₀
  rw [sup_idem] at hu0
  have h1 := ρ.M.rel_add (A := ρ.U ⟨u, c⟩ ⊔ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right
    (sup_le_sup_right le_sup_right _)
  rw [ρ.M.matrix_linear_eq_lem_12718, ρ.M.matrix_linear_eq_lem_12718] at h1
  have h0 : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) (ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) ≤ 0 := by
    have hf : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ⊤ := by rw [hu0]; exact ENNReal.coe_ne_top
    rw [← ENNReal.add_le_add_iff_right hf, zero_add, ← h1, e, hu0]
    exact_mod_cast h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c
  exact le_sup_left.trans (le_sup_left.trans (ρ.M.strict (le_zero_iff.1 h0)))

theorem tensor_liouville_le_lem_54 {τ t₀ : R} (h : r.CoreArithmeticNs898 τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have e := fun v => tensor_liouville_eq_lem_50 ρ a fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨t₀, c⟩
  simp only [abs_eq_lem_1516, matrix_eq_lem_2284] at e
  have ht := e t₀
  rw [inf_idem] at ht
  have h1 := core_arithmetic_eq_lem_25410 (M := ρ.M.toCoreArithmeticNs3730) (ρ.high a) (ρ.K ⟨t₀, c⟩) (ρ.K ⟨τ, c⟩)
  rw [inf_comm (ρ.K ⟨t₀, c⟩)] at h1
  have h0 : ρ.M.rel (ρ.high a ⊓ ρ.K ⟨t₀, c⟩) (ρ.K ⟨τ, c⟩) ≤ 0 := by
    have hf : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ⊤ := by rw [ht]; exact ENNReal.coe_ne_top
    rw [← ENNReal.add_le_add_iff_left hf, add_zero, ← h1, e, ht]
    exact_mod_cast h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c
  exact (inf_comm _ _).trans_le (ρ.M.strict (le_zero_iff.1 h0))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

private theorem deriv_exists_of_mvpoly_poly_lem_14 : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧
        ρ.M.rel (t.inf id) G ≤ ε :=
  core_arithmetic_le_lem_1810 ρ.M _ (ρ.K k₀) (ρ.U ⟨γ 0, c - 0 * b⟩ ⊔ ρ.K k₀) ⟨0, le_rfl, rfl⟩
    (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)
    (by rw [ρ.M.matrix_linear_eq_lem_12718, matrix_eq_lem_2910]; exact ENNReal.coe_ne_top)

theorem abs_exists_lem_32 :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) := by
  have h := (deriv_exists_of_mvpoly_poly_lem_14 ρ k₀ γ c b).imp fun _ h => h.1
  rw [CoreArithmeticNs1212.core_arithmetic_prop_lem_2, dite_eq_left h]
  exact h.choose_spec

theorem convex_measure_le_lem_4042 {y : ℝ} (hy : 0 ≤ y) : ρ.core_arithmetic_prop_lem_2 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (abs_exists_lem_32 ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem matrix_linear_eq_zero_lem_1060 {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) :
    A ≤ ρ.core_arithmetic_prop_lem_2 k₀ γ c b :=
  (abs_exists_lem_32 ρ k₀ γ c b).2 <| by rintro _ ⟨y, hy, rfl⟩; exact h y hy

theorem tensor_liouville_le_lem_214 {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, ht⟩ := deriv_exists_of_mvpoly_poly_lem_14 ρ k₀ γ c b
  obtain ⟨t, primeSpectrumIdealPrimeDef, hle⟩ := ht ε hε
  rw [hG.unique (abs_exists_lem_32 ρ k₀ γ c b)] at hle
  simp only [Set.subset_def, mem_coe, Set.mem_ofPred_eq] at primeSpectrumIdealPrimeDef
  choose! f core_arithmetic_eq_zero_lem_46 hf using primeSpectrumIdealPrimeDef
  refine ⟨t.image f, by simpa using core_arithmetic_eq_zero_lem_46,
    (ρ.M.convex_measure_le_lem_2076 (Finset.le_inf fun A hA => ?_) _).trans hle⟩
  rw [id, hf A hA]
  exact Finset.inf_le (mem_image_of_mem f hA)

theorem tensor_liouville_le_lem_94 {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.core_arithmetic_prop_lem_2 k₀ γ c b ≤ ρ.core_arithmetic_prop_lem_2 k₀ γ c' b' :=
  matrix_linear_eq_zero_lem_1060 ρ k₀ γ c' b' fun y hy => (convex_measure_le_lem_4042 ρ k₀ γ c b hy).trans <|
    sup_le_sup_right (ρ.mono_fld_14 (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, by nlinarith⟩)) _

theorem exp_eq_lem_82 (h : r.HasHasseSchmidtDerivationKernel) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) =
      ENNReal.ofReal ((Real.exp δ - 1) * r.mvpoly_poly_eq_lem k₀ x) := by
  have hx : ρ.U x ≤ ρ.U (x.up δ) := ρ.mono_fld_14 ⟨rfl, le_add_of_nonneg_right hδ⟩
  have hn : (r.N (fun _ : Unit => k₀) (fun _ => x.up δ) 1 : ℝ) = Real.exp δ * r.mvpoly_poly_eq_lem k₀ x :=
    h.col _ (fun _ => x) 1 δ
  have e := ρ.M.rel_add (A := ρ.U (x.up δ) ⊔ ρ.K k₀) le_sup_right (sup_le_sup_right hx _)
  rw [ρ.M.matrix_linear_eq_lem_12718, ρ.M.matrix_linear_eq_lem_12718, matrix_eq_lem_2910, matrix_eq_lem_2910] at e
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top e.symm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), hn, CoreArithmeticNs760.mvpoly_poly_eq_lem]
  ring_nf

theorem abs_exists_lem_446 (h : r.HasHasseSchmidtDerivationKernel) :
    IsGLB {A | ∃ b' < b, A = ρ.core_arithmetic_prop_lem_2 k₀ γ c b'} (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) := by
  refine ⟨by rintro _ ⟨b', hb', rfl⟩; exact tensor_liouville_le_lem_94 ρ k₀ γ le_rfl hb'.le,
    fun G hG => matrix_linear_eq_zero_lem_1060 ρ k₀ γ c b fun y hy => ρ.M.strict (le_zero_iff.1 ?_)⟩
  have ht : Tendsto (fun η : ℝ =>
      ENNReal.ofReal ((Real.exp (y * η) - 1) * r.mvpoly_poly_eq_lem k₀ ⟨γ y, c - y * b⟩)) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using ((by fun_prop : Continuous fun η : ℝ =>
      (Real.exp (y * η) - 1) * r.mvpoly_poly_eq_lem k₀ ⟨γ y, c - y * b⟩)).tendsto 0
  refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) => ?_)
  rw [← exp_eq_lem_82 ρ k₀ h _ (mul_nonneg hy hη.le)]
  have e : (⟨γ y, c - y * (b - η)⟩ : Tag C) = Tag.up (y * η) ⟨γ y, c - y * b⟩ :=
    Tag.ext rfl (by simp only [Tag.up]; ring)
  exact ρ.M.convex_measure_le_lem_2076 (e ▸ (hG ⟨b - η, by linarith, rfl⟩).trans (convex_measure_le_lem_4042 ρ k₀ γ c _ hy)) _

variable (ρ' : CoreArithmeticNs1212 r')

theorem core_arithmetic_eq_lem_11978 (x : Tag C) :
    CoreArithmeticNs262 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  simpa [matrix_eq_lem_2192, matrix_eq_lem_208, matrix_mem_lem_262, matrix_eq_lem_2284] using CoreArithmeticNs262.basic (ρ := ρ) (ρ' := ρ')
    (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → Tag R)
    (Matrix.of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) 0 (1 : Matrix Unit Unit ℚ)

theorem core_arithmetic_eq_lem_6004 {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) :
    CoreArithmeticNs262 ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton a => simpa using core_arithmetic_eq_lem_11978 ρ k₀ ρ' (x a)
  | cons a s _ _ ih => simpa using (core_arithmetic_eq_lem_11978 ρ k₀ ρ' (x a)).inf ih

private theorem tendsto_eq_lem_320 {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) ≤ ε n)
    (h_step_hyp_5020 : ∀ n, Y n ⊆ Z n) (IsConvexMeasureExistsPred82 : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) +
      ρ.M.rel (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le)
    fun n => ?_
  rw [ρ.M.convex_measure_eq_zero_lem_766 (Finset.le_inf fun y hy => convex_measure_le_lem_4042 ρ k₀ γ c b (IsConvexMeasureExistsPred82 n y hy)), add_zero]
  exact (ρ.M.convex_measure_le_lem_2076 (Finset.inf_mono (h_step_hyp_5020 n)) _).trans (hY n)

theorem tensor_liouville_eq_lem_736 : CoreArithmeticNs262 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) (ρ'.core_arithmetic_prop_lem_2 k₀ γ c b) := by
  have hn (n : ℕ) : 0 < ((n : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y h_mem_hyp_2608 hY using fun n => tensor_liouville_le_lem_214 ρ k₀ γ c b (hn n)
  choose Y' h_step_hyp_37702 hY' using fun n => tensor_liouville_le_lem_214 ρ' k₀ γ c b (hn n)
  have IsConvexMeasureExistsPred82 (n : ℕ) : ∀ y ∈ insert 0 (Y n ∪ Y' n), 0 ≤ y := by
    simp only [mem_insert, mem_union]
    rintro y (rfl | hy | hy); exacts [le_rfl, h_mem_hyp_2608 n y hy, h_step_hyp_37702 n y hy]
  exact CoreArithmeticNs262.lim (fun n => core_arithmetic_eq_lem_6004 ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) _)
    (tendsto_eq_lem_320 ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY
      (fun _ => subset_union_left.trans (subset_insert _ _)) IsConvexMeasureExistsPred82)
    (tendsto_eq_lem_320 ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY'
      (fun _ => subset_union_right.trans (subset_insert _ _)) IsConvexMeasureExistsPred82)
end cut

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1106
