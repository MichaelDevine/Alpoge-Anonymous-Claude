module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiSumEq1286

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs558
variable {S C R ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {𝒜 : S → Type}
  [∀ σ, Fintype (𝒜 σ)] (F : Flat) {𝒰 : Filter S} {s : ℝ}

omit [∀ σ, Fintype (𝒜 σ)] in
theorem exp_le_lem_170 {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} (hu : CombinatoricsGraphNs74 𝒰 u) (c : ι → C) :
    ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧ ∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ := by
  have h0 (σ i) : 0 ≤ (u (c i) σ).sum_mem_of_ideal_lem_10 := Real.iSup_nonneg fun _ => norm_nonneg _
  refine ⟨fun σ => ∑ i, (u (c i) σ).sum_mem_of_ideal_lem_10, by simpa using tendsto_finsetSum univ fun i _ => hu (c i),
    fun σ => sum_nonneg fun i _ => h0 σ i, fun σ i l => ?_⟩
  exact (le_ciSup (f := fun l => ‖(u (c i) σ).d l‖) (Finite.bddAbove_range _) l).trans
    (single_le_sum (fun i _ => h0 σ i) (mem_univ i))

omit [∀ σ, Fintype (𝒜 σ)] in
theorem tendsto_norm_le_lem {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} (hu : CombinatoricsGraphNs74 𝒰 u) (ht : CombinatoricsGraphNs74 𝒰 t)
    (c : ι → C) (r : κ → R) : ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧
      (∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ) ∧ ∀ σ k l, ‖(t (r k) σ).d l‖ ≤ ρ σ := by
  obtain ⟨ρ, h, h0, hρ⟩ := exp_le_lem_170 hu c
  obtain ⟨ρ', h', h_deriv_hyp_28, h_le_hyp_10960⟩ := exp_le_lem_170 ht r
  exact ⟨fun σ => ρ σ + ρ' σ, by simpa using h.add h', fun σ => add_nonneg (h0 σ) (h_deriv_hyp_28 σ),
    fun σ i l => (hρ σ i l).trans (le_add_of_nonneg_right (h_deriv_hyp_28 σ)),
    fun σ k l => (h_le_hyp_10960 σ k l).trans (le_add_of_nonneg_left (h0 σ))⟩

theorem tendsto_exp_eq_lem_2 {f ρ : S → ℝ} {x : ℝ} (hf : Tendsto f 𝒰 (𝓝 x)) (h : Tendsto ρ 𝒰 (𝓝 0)) (c : ℝ) :
    Tendsto (fun σ => f σ * Real.exp (Real.pi * ρ σ * c / s)) 𝒰 (𝓝 x) := by
  simpa using hf.mul (((h.const_mul Real.pi).mul_const c).div_const s).rexp

theorem tendsto_eq_lem_284 (hs : 0 < s) {P : S → CoreArithmeticNs3752} {x : ℝ} (hP : Tendsto (fun σ => (P σ).ex F s) 𝒰 (𝓝 x))
    {ρ : S → ℝ} (h : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ) :
    Tendsto (fun σ => (P σ).ex F (s + 4 * ρ σ)) 𝒰 (𝓝 x) := by
  have hG : Tendsto (fun σ => s / (s + 4 * ρ σ)) 𝒰 (𝓝 1) := by
    simpa [hs.ne', Pi.div_def] using
      (tendsto_const_nhds (x := s)).div ((h.const_mul 4).const_add s) (by simpa using hs.ne')
  have := hP.rpow hG (Or.inr one_pos)
  rw [Real.rpow_one] at this
  exact this.congr fun σ => (CoreArithmeticNs3752.exp_eq_zero_lem_2 F hs (by linarith [h0 σ]) _).symm

variable (s) (u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)) (t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ))

def log_exp_le_of_norm_lem_12 (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (σ : S) : CoreArithmeticNs3752 :=
  poly_exists_lem_16 s (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h)) m

variable (𝒰) in
def MatrixLinearNs2860 (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (x : ℝ) : Prop :=
  Tendsto (fun σ => (log_exp_le_of_norm_lem_12 s u t b a m σ).ex F s) 𝒰 (𝓝 x)

variable {F s u t} {b : κ → Tag R} {a : ι → Tag C} {m m' : Matrix κ ι ℚ} {x y z : ℝ}

theorem abs_eventually_of_matrix_lem (hs : 0 < s) (hu : CombinatoricsGraphNs74 𝒰 u) (ht : CombinatoricsGraphNs74 𝒰 t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in 𝒰, (mvpoly_poly_eq_lem_28 s (t r σ) (u c σ)).ex F s ≤ B) (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) : ∃ B : ℝ, ∀ᶠ σ in 𝒰, |(log_exp_le_of_norm_lem_12 s u t b a m σ).ex F s| ≤ B := by
  choose B hB using hb
  obtain ⟨ρ, h, h0, hρ, h_le_hyp_10960⟩ := tendsto_norm_le_lem hu ht (fun i => (a i).c) fun k => (b k).c
  have h2 : 0 < 2 * s := by linarith
  refine ⟨(∑ k, ∑ i, Real.exp ((-(s * (b k).h) + s * (a i).h) / (2 * s)) * B (a i).c (b k).c ^ (s / (2 * s))) ^
    (2 * s / s), ?_⟩
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < s / 4 by linarith),
    eventually_all.2 fun k => eventually_all.2 fun i => hB (a i).c (b k).c] with σ hσ hσ'
  have hle := sum_le_of_matrix_norm_lem_6 F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
    (fun i => (u (a i).c σ).up (s * (a i).h)) hs.le m (h0 σ) (h_le_hyp_10960 σ) (hρ σ) (by linarith) h2
  rw [abs_of_nonneg (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..), CoreArithmeticNs3752.exp_eq_zero_lem_2 F h2 hs]
  refine Real.rpow_le_rpow (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..) (hle.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_))
    (div_pos h2 hs).le
  rw [exp_eq_lem_140, CoreArithmeticNs3752.exp_eq_zero_lem_2 F hs h2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..) (hσ' k i) (div_pos hs h2).le)
    (Real.exp_pos _).le

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem core_arithmetic_prop_lem_1274 (e : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)) (σ : S) {c c' : C} (h : c = c') {x x' : ℝ} (hx : x ≤ x') :
    ((e c σ).up x).TensorLiouvilleNs146 ((e c' σ).up x') :=
  h ▸ ((TensorLiouvilleTellNs.Loc.core_arithmetic_eq_lem_114 _).up hx).IsAbsExistsPred156 (TensorLiouvilleTellNs.CoreArithmeticNs14.core_arithmetic_eq_lem_114 (e c σ))

variable [𝒰.NeBot]

theorem MatrixLinearNs2860.suppSumDef (hs : 0 < s) (hu : CombinatoricsGraphNs74 𝒰 u) {a' : ι' → Tag C} {q : Matrix ι ι' ℚ}
    (hq : ∀ i i', q i i' ≠ 0 → a' i' ≤ a i) (h : MatrixLinearNs2860 F 𝒰 s u t b a m x) (h' : MatrixLinearNs2860 F 𝒰 s u t b a' (m * q) y) :
    y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := exp_le_lem_170 hu fun i => (a i).c
  exact le_of_tendsto_of_tendsto' h' (tendsto_exp_eq_lem_2 h hρ _) fun σ => log_exp_le_of_matrix_norm_lem F _ _ _ m q
    (fun i i' e => core_arithmetic_prop_lem_1274 u σ (hq i i' e).1 (mul_le_mul_of_nonneg_left (hq i i' e).2 hs.le)) (h0 σ) (hd σ) hs

theorem MatrixLinearNs2860.row (hs : 0 < s) (ht : CombinatoricsGraphNs74 𝒰 t) {b' : κ' → Tag R} {p : Matrix κ' κ ℚ}
    (hp : ∀ k' k, p k' k ≠ 0 → b k ≤ b' k') (h : MatrixLinearNs2860 F 𝒰 s u t b a m x) (h' : MatrixLinearNs2860 F 𝒰 s u t b' a (p * m) y) :
    y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := exp_le_lem_170 ht fun k => (b k).c
  exact le_of_tendsto_of_tendsto' h' (tendsto_exp_eq_lem_2 h hρ _) fun σ => log_exp_le_of_matrix_norm_lem_4 F _ _ _ m p
    (fun k' k e => core_arithmetic_prop_lem_1274 t σ (hp k' k e).1.symm (neg_le_neg (mul_le_mul_of_nonneg_left (hp k' k e).2 hs.le)))
    (h0 σ) (hd σ) hs

theorem MatrixLinearNs2860.add (hs : 0 < s) (hu : CombinatoricsGraphNs74 𝒰 u) (ht : CombinatoricsGraphNs74 𝒰 t) (h : MatrixLinearNs2860 F 𝒰 s u t b a m x)
    (h' : MatrixLinearNs2860 F 𝒰 s u t b a m' y) (h'' : MatrixLinearNs2860 F 𝒰 s u t b a (m + m') z) : z ≤ x + y := by
  obtain ⟨ρ, hρ, h0, hd, hd'⟩ := tendsto_norm_le_lem hu ht (fun i => (a i).c) fun k => (b k).c
  refine le_of_tendsto_of_tendsto' (tendsto_eq_lem_284 F hs h'' hρ h0)
    ((tendsto_eq_lem_284 F hs h hρ h0).add (tendsto_eq_lem_284 F hs h' hρ h0)) fun σ => ?_
  have := sum_le_of_matrix_norm_lem_2 F (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h))
    hs.le (fun j : Bool => cond j m m') (h0 σ) (hd' σ) (hd σ) le_rfl (by linarith [h0 σ])
  rwa [Fintype.sum_bool, Fintype.sum_bool] at this

theorem MatrixLinearNs2860.log_card_sum_le_lem (hs : 0 < s) (ρ : κ → Bool) (γ : ι → Bool) (hm : ∀ k i, m k i ≠ 0 → ρ k = γ i)
    (h : MatrixLinearNs2860 F 𝒰 s u t b a (fun k i => if ρ k = true then m k i else 0) x)
    (h' : MatrixLinearNs2860 F 𝒰 s u t b a (fun k i => if ρ k = false then m k i else 0) y) (h'' : MatrixLinearNs2860 F 𝒰 s u t b a m z) :
    x + y ≤ z := by
  refine le_of_tendsto_of_tendsto' (Tendsto.add h h') h'' fun σ => ?_
  have := sum_le_of_matrix_lem_54 F (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h))
    m ρ γ hm hs
  rwa [Fintype.sum_bool] at this

theorem MatrixLinearNs2860.submoduleDef_10 (hs : 0 < s) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (hm : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (h : MatrixLinearNs2860 F 𝒰 s u t b a (fun k i => if ρ k + γ i = e then m k i else 0) x) (h' : MatrixLinearNs2860 F 𝒰 s u t b a m y) :
    x ≤ y :=
  le_of_tendsto_of_tendsto' h h' fun _ => tensor_liouville_le_of_matrix_lem_10 F _ _ m ρ γ e hm hs

theorem MatrixLinearNs2860.shift (hs : 0 < s) (c d : ℝ) (h : MatrixLinearNs2860 F 𝒰 s u t b a m x)
    (h' : MatrixLinearNs2860 F 𝒰 s u t (Tag.up d ∘ b) (Tag.up c ∘ a) m y) : y = Real.exp (c - d) * x := by
  refine tendsto_nhds_unique h' ((h.const_mul _).congr fun σ => ?_)
  have e : (-(s * d) + s * c) / s = c - d := by field_simp; ring
  rw [log_exp_le_of_norm_lem_12, ← e, ← exp_eq_of_matrix_lem_6]
  simp only [log_exp_le_of_norm_lem_12, TensorLiouvilleTellNs.up, Function.comp, Tag.up, mul_add, neg_add, add_assoc]

open Classical in
private def IsCoreArithmeticExistsPred526 (f : ι → ι') : Matrix ι ι' ℚ := fun i i' => if f i = i' then 1 else 0

omit [Fintype ι] [Fintype ι'] in
private theorem matrix_exists_lem_312 {f : ι → ι'} {i i'} (h : IsCoreArithmeticExistsPred526 f i i' ≠ 0) : f i = i' := not_not.1 fun e => h (ite_eq_right e)

theorem core_arithmetic_prop_of_matrix_lem_104 (hs : 0 < s) (hu : CombinatoricsGraphNs74 𝒰 u) (ht : CombinatoricsGraphNs74 𝒰 t)
    (N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → Tag R) → (ι → Tag C) → Matrix κ ι ℚ → ℝ≥0)
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      MatrixLinearNs2860 F 𝒰 s u t b a m (N b a m)) : ∃ r : PolynomialRingsNs2058 C R, TensorLiouvilleNs54 F 𝒰 s u t r ∧ r.HasHasseSchmidtDerivationKernel := by
  have sub {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ' → Tag R) (a : ι' → Tag C)
      (m : Matrix κ' ι' ℚ) (f : κ → κ') (e : ι → ι') : (N (b ∘ f) (a ∘ e) (m.submatrix f e) : ℝ) ≤ N b a m := by
    have h : m.submatrix f e = IsCoreArithmeticExistsPred526 f * m * (IsCoreArithmeticExistsPred526 e).transpose := by
      classical
      ext k i
      simp [Matrix.mul_apply, IsCoreArithmeticExistsPred526]
    rw [h]
    exact (MatrixLinearNs2860.suppSumDef hs hu (fun _ _ h => (congrArg a (matrix_exists_lem_312 h)).le) (hN ..) (hN ..)).trans
      (MatrixLinearNs2860.row hs ht (fun _ _ h => (congrArg b (matrix_exists_lem_312 h)).ge) (hN ..) (hN ..))
  have ext {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ' → Tag R) (a : ι' → Tag C)
      (m : Matrix κ ι ℚ) (f : κ → κ') (e : ι → ι') :
      (N b a ((IsCoreArithmeticExistsPred526 f).transpose * m * IsCoreArithmeticExistsPred526 e) : ℝ) ≤ N (b ∘ f) (a ∘ e) m :=
    (MatrixLinearNs2860.suppSumDef hs hu (fun _ _ h => (congrArg a (matrix_exists_lem_312 h)).ge) (hN ..) (hN ..)).trans
      (MatrixLinearNs2860.row hs ht (fun _ _ h => (congrArg b (matrix_exists_lem_312 h)).le) (hN ..) (hN ..))
  refine ⟨⟨N, fun b a => ?_, fun b a a' m q h => MatrixLinearNs2860.suppSumDef hs hu h (hN ..) (hN ..),
    fun b b' a m p h => MatrixLinearNs2860.row hs ht h (hN ..) (hN ..), @fun ι ι' κ κ' _ _ _ _ b b' a a' m m' w => ?_⟩, hN,
    fun b a m c => ?_, fun b a m c => ?_⟩
  · exact NNReal.coe_injective (tendsto_nhds_unique (hN b a 0)
      (tendsto_const_nhds.congr fun _ => (matrix_norm_sum_eq_zero_lem F _ _).symm))
  · have lower : (N b a m : ℝ) + N b' a' m' ≤ N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks m 0 0 m') := by
      refine le_trans (add_le_add ?_ ?_) (MatrixLinearNs2860.log_card_sum_le_lem hs Sum.isLeft Sum.isLeft ?_ (hN ..) (hN ..) (hN ..))
      · exact sub (Sum.elim b b') (Sum.elim a a')
          (fun k i => if k.isLeft = true then Matrix.fromBlocks m 0 0 m' k i else 0) Sum.inl Sum.inl
      · exact sub (Sum.elim b b') (Sum.elim a a')
          (fun k i => if k.isLeft = false then Matrix.fromBlocks m 0 0 m' k i else 0) Sum.inr Sum.inr
      · rintro (k | k) (i | i) <;> simp
    have upper : (N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks m 0 0 m') : ℝ) ≤ N b a m + N b' a' m' := by
      have e : Matrix.fromBlocks m 0 0 m' =
          (IsCoreArithmeticExistsPred526 (ι' := κ ⊕ κ') Sum.inl).transpose * m * IsCoreArithmeticExistsPred526 (ι' := ι ⊕ ι') Sum.inl +
          (IsCoreArithmeticExistsPred526 (ι' := κ ⊕ κ') Sum.inr).transpose * m' * IsCoreArithmeticExistsPred526 (ι' := ι ⊕ ι') Sum.inr := by
        classical
        ext (k | k) (i | i) <;> simp [Matrix.mul_apply, IsCoreArithmeticExistsPred526]
      rw [e]
      exact (MatrixLinearNs2860.add hs hu ht (hN ..) (hN ..) (hN ..)).trans (add_le_add (ext ..) (ext ..))
    refine ⟨NNReal.coe_injective (le_antisymm upper lower), lower.trans (MatrixLinearNs2860.submoduleDef_10 hs
      (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1) 1 ?_ ?_ (hN ..))⟩
    · rintro (k | k) (i | i) <;> simp
    · refine (congrArg (MatrixLinearNs2860 F 𝒰 s u t _ _ · _) ?_).mp (hN _ _ (Matrix.fromBlocks m 0 0 m'))
      ext (k | k) (i | i) <;> simp
  · have e : Tag.up 0 ∘ b = b := funext fun k => Tag.ext rfl (add_zero _)
    simpa using MatrixLinearNs2860.shift hs c 0 (hN b a m) (e.symm ▸ hN b (Tag.up c ∘ a) m)
  · have e : Tag.up 0 ∘ a = a := funext fun k => Tag.ext rfl (add_zero _)
    simpa using MatrixLinearNs2860.shift hs 0 c (hN b a m) (e.symm ▸ hN (Tag.up c ∘ b) a m)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs558
