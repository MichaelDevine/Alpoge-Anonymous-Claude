module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTellTensorLiouville14
public import Proofs.CoreArithmetic.TensorLiouvilleNs164LogExpCard

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M] [Fintype Q]
  [Fintype ι] [Fintype κ]

def coreArithmeticDef_1230 (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def coreArithmeticDef_1870 (N' M : Type) [Fintype N'] [Fintype M] (q : Q → EuclideanPlaneR2) (δ : ℝ) : TensorLiouvilleTellNs (N' × Unit) :=
  (TensorLiouvilleTellNs.polynomialRingsDef_20 N').mul (coreArithmeticDef_2542 M q δ)

def CoreArithmeticNs150 (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlaneR2) (δ : ℝ) (e' : TensorLiouvilleTellNs B) (e : TensorLiouvilleTellNs A) : Prop :=
  (push (e'.mul (TensorLiouvilleTellNs.polynomialRingsDef_20 N)) (coreArithmeticDef_1230 φ)).TensorLiouvilleNs146 (e.mul (coreArithmeticDef_1870 N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem inj_exists_lem_18 {φ : B × N → A × N'} (hφ : Function.Injective φ) : Function.Injective (coreArithmeticDef_1230 φ) :=
  fun _ _ h => hφ (Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h))

omit [Fintype A] [Fintype B] in
theorem core_arithmetic_prop_of_inj_lem_52 {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → EuclideanPlaneR2) {δ : ℝ}
    {e' : TensorLiouvilleTellNs B} {e : TensorLiouvilleTellNs A} {ψ' ψ} (matrix_linear_eq_zero_lem_1192 : CoreArithmeticNs3032 e' ψ') (he : CoreArithmeticNs3032 e ψ)
    (h_step_hyp_2540 : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (val_fld_5684 : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.polynomial_rings_lt_lem_158 ≤ e.polynomial_rings_lt_lem_158 + δ) : CoreArithmeticNs150 φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (coreArithmeticDef_1870 N' M q δ)).X l := fun β =>
    Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have h_step_hyp_9372 : ∀ β β', (∀ l, (e.mul (coreArithmeticDef_1870 N' M q δ)).d l = 0 → χ β l = χ β' l) → β = β' := fun β β' h =>
    hφ (Prod.ext (h_step_hyp_2540 _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine core_arithmetic_prop_of_inj_lem_10 (inj_exists_lem_18 hφ) (matrix_linear_eq_zero_lem_1192.mul (CoreArithmeticNs3032.polynomialRingsDef_20 N)) χ ?_ (fun β => ?_) (fun α x β h h₀ => ⟨β, ?_⟩)
    ?_ ?_ ?_
  · rintro (l | l | l) x
    exacts [he.wt l x, rfl, rfl]
  · have h₃ : (coreArithmeticDef_2542 M q δ).T () (fun _ => c β) = 1 := ite_eq_left fun _ _ => rfl
    exact (congrArg₂ (· * ·) (he.one _)
      ((congrArg₂ (· * ·) ((CoreArithmeticNs3032.polynomialRingsDef_20 N').one (φ β).2) h₃).trans (mul_one 1))).trans (mul_one 1)
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.1 h₂
    have h₁ := he.core_arithmetic_exists_lem_542 h₁
    have h₂ := (CoreArithmeticNs3032.polynomialRingsDef_20 N').core_arithmetic_exists_lem_542 h₂
    have h₃ : ∀ u v, x (.inr (.inr u)) = x (.inr (.inr v)) := by_contra fun H => h₃ (ite_eq_right H)
    have hα : α.1 = (φ β).1 := h_step_hyp_2540 _ _ fun l hl => (congrFun h₁ l).symm.trans (h₀ (.inl l) hl)
    refine ⟨Prod.ext hα (Prod.ext ((congrFun h₂ ()).symm.trans (h₀ (.inr (.inl ())) rfl)) rfl), funext ?_⟩
    rintro (l | l | l)
    · exact (congrFun h₁ l).trans (by rw [hα])
    · exact h₀ _ rfl
    · exact (h₃ l none).trans (h₀ (.inr (.inr none)) rfl)
  · rintro (l | l)
    · exact (val_fld_5684 l).imp_right fun h => ⟨.inr (.inr (some _)), h.1.choose_spec⟩
    · exact .inl rfl
  · rintro (l | l) β β' h
    · rcases val_fld_5684 l with h₀ | ⟨⟨p, hp⟩, h₀⟩
      · rw [h_step_hyp_9372 β β' fun l' hl' => h l' (hl'.trans h₀.symm)]
      · exact h₀ β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · rw [h_step_hyp_9372 β β' h]
  · change e'.polynomial_rings_lt_lem_158 + 0 ≤ e.polynomial_rings_lt_lem_158 + (0 + δ)
    rwa [add_zero, zero_add]

theorem norm_eq_zero_lem_22 (A : Type) [Fintype A] : (TensorLiouvilleTellNs.polynomialRingsDef_20 A).sum_mem_of_ideal_lem_10 = 0 := by simp [TensorLiouvilleTellNs.sum_mem_of_ideal_lem_10, TensorLiouvilleTellNs.polynomialRingsDef_20]

private theorem core_arithmetic_le_of_norm_lem_12 {q : Q → EuclideanPlaneR2} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (δ : ℝ) :
    (coreArithmeticDef_1870 N' M q δ).sum_mem_of_ideal_lem_10 ≤ R := by
  rw [coreArithmeticDef_1870, TensorLiouvilleTellNs.abs_eq_lem_838, norm_eq_zero_lem_22]
  exact max_le hR (Real.iSup_le (norm_le_lem_54 hR hq δ) hR)

theorem core_arithmetic_prop_of_inj_norm_lem (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlaneR2} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → TensorLiouvilleTellNs B} {a' : ι → TensorLiouvilleTellNs B} {b : κ → TensorLiouvilleTellNs A} {a : ι → TensorLiouvilleTellNs A} (hb : ∀ k, CoreArithmeticNs150 φ M q δ (b' k) (b k))
    (ha : ∀ i, CoreArithmeticNs150 φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).sum_mem_of_ideal_lem_10 ≤ R) (ra' : ∀ i, (a' i).sum_mem_of_ideal_lem_10 ≤ R)
    (IsCoreArithmeticEqPred2272 : ∀ k, (b k).sum_mem_of_ideal_lem_10 ≤ R) (mvpoly_poly_tot_deg_exists_lem_18 : ∀ i, (a i).sum_mem_of_ideal_lem_10 ≤ R) (m : Matrix κ ι ℚ) :
    (poly_exists_lem_16 1 b' a' m).ex F 1 ≤ (poly_exists_lem_16 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) + 2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  have up := (core_arithmetic_prop_of_matrix_lem_118 F (s := 1) one_pos b' a' m (fun _ : Unit => TensorLiouvilleTellNs.polynomialRingsDef_20 N) (fun _ : Unit => TensorLiouvilleTellNs.polynomialRingsDef_20 N) 1
    hR rb' ra' (fun _ => (norm_eq_zero_lem_22 N).trans_le hR) fun _ => (norm_eq_zero_lem_22 N).trans_le hR).1
  have down := (core_arithmetic_prop_of_matrix_lem_118 F (s := 1) one_pos b a m (fun _ : Unit => coreArithmeticDef_1870 N' M q δ)
    (fun _ : Unit => coreArithmeticDef_1870 N' M q δ) 1 hR IsCoreArithmeticEqPred2272 mvpoly_poly_tot_deg_exists_lem_18 (fun _ => core_arithmetic_le_of_norm_lem_12 hR hq δ) fun _ => core_arithmetic_le_of_norm_lem_12 hR hq δ).2
  have mid := CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (s := 1) (fun k : κ × Unit => hb k.1) (fun i : ι × Unit => ha i.1)
    (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) one_pos
  have cat : (mvpoly_poly_eq_lem_28 1 (coreArithmeticDef_1870 N' M q δ) (coreArithmeticDef_1870 N' M q δ)).ex F 1 ≤
      Real.exp ((2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) / 1) := by
    rw [coreArithmeticDef_1870, core_arithmetic_eq_lem_12244, tensor_liouville_eq_lem_458 F zero_le_one, one_mul]
    exact log_exp_le_of_norm_lem_16 F hR hq δ one_pos
  rw [tensor_liouville_eq_lem_484, tensor_liouville_eq_lem_458 F zero_le_one, mul_one, log_exp_eq_of_matrix_inj_lem F (inj_exists_lem_18 hφ)] at up
  rw [tensor_liouville_eq_lem_484] at down
  refine up.trans ((mul_le_mul_of_nonneg_left (mid.trans (down.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cat (CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _)) (Real.exp_pos _).le))) (Real.exp_pos _).le).trans_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_unique, mul_one, one_mul, div_one, Nat.cast_mul, Real.exp_add]
  ring

def MatrixLinearExpansionNs (R : ℝ) (e' e : TensorLiouvilleTellNs A) : Prop := ∃ f, e'.TensorLiouvilleTellNs4 R f ∧ f.TensorLiouvilleTellNs2 e

theorem MatrixLinearExpansionNs.up {R : ℝ} {e' e : TensorLiouvilleTellNs A} (h : MatrixLinearExpansionNs R e' e) (c : ℝ) : MatrixLinearExpansionNs R (e'.up c) (e.up c) :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.up c, h₂.up c⟩

theorem MatrixLinearExpansionNs.mul {R : ℝ} {e' e : TensorLiouvilleTellNs A} {f' f : TensorLiouvilleTellNs B} (h : MatrixLinearExpansionNs R e' e) (h' : MatrixLinearExpansionNs R f' f) :
    MatrixLinearExpansionNs R (e'.mul f') (e.mul f) :=
  let ⟨_, h₁, h₂⟩ := h
  let ⟨_, h₁', h₂'⟩ := h'
  ⟨_, h₁.mul h₁', h₂.mul h₂'⟩

def IsInjNormExistsPred2 (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlaneR2) (δ R : ℝ) (e' : TensorLiouvilleTellNs B) (e : TensorLiouvilleTellNs A) : Prop :=
  ∃ f' f, e'.TensorLiouvilleNs146 f' ∧ CoreArithmeticNs150 φ M q δ f' f ∧ MatrixLinearExpansionNs R f e ∧ f'.sum_mem_of_ideal_lem_10 ≤ R ∧ f.sum_mem_of_ideal_lem_10 ≤ R

theorem core_arithmetic_prop_of_matrix_log_lem_2 (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlaneR2} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → TensorLiouvilleTellNs B} {a' : ι → TensorLiouvilleTellNs B} {b : κ → TensorLiouvilleTellNs A} {a : ι → TensorLiouvilleTellNs A} (hb : ∀ k, IsInjNormExistsPred2 φ M q δ R (b' k) (b k))
    (ha : ∀ i, IsInjNormExistsPred2 φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤ D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (poly_exists_lem_16 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) * (poly_exists_lem_16 1 b a m).ex F 1 := by
  choose b₁ b₂ hb₁ hb₂ h_ideal_exists_hyp h_step_hyp_24404 h_step_hyp_12082 using hb
  choose a₁ a₂ ha₁ ha₂ ha₃ h_step_hyp_7610 h_step_hyp_43816 using ha
  choose b₃ h_ideal_exists_hyp h_ne_zero_hyp_388 using h_ideal_exists_hyp
  choose a₃ ha₃ h_eq_zero_hyp_52 using ha₃
  have h₁ := CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (s := 1) hb₁ ha₁ m) one_pos
  have h₂ := core_arithmetic_prop_of_inj_norm_lem F hφ hR hq hb₂ ha₂ h_step_hyp_24404 h_step_hyp_7610 h_step_hyp_12082 h_step_hyp_43816 m
  have h₃ := log_exp_le_of_matrix_lem_4 F (s := 1) one_pos hR h_ideal_exists_hyp ha₃ m
  have h₄ := tensor_liouville_le_of_matrix_lem_2 F (s := 1) one_pos h_ne_zero_hyp_388 h_eq_zero_hyp_52 m
  refine h₁.trans (h₂.trans ((mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul_of_nonneg_right h₄
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_))
  rw [mul_assoc, mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _)
  have := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ 2 * Real.pi * R)
  linarith

omit [Fintype A] [Fintype B] in
theorem inj_eq_lem_560 {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧ ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  choose f hf using fun x => Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin lo).trans_le (h x))
  choose ω hω using fun (β : B × Fin lo) => (hS _ _).1 (mem_coe.1 (hf β.1 ⟨β.2, rfl⟩))
  refine ⟨fun β => (ω β, f β.1 β.2), ?_, hω⟩
  rintro ⟨x, r⟩ ⟨x', r'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : x = x' := (hω (x, r)).symm.trans (by rw [h₁, h₂]; exact hω (x', r'))
  exact Prod.ext rfl ((f x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem inj_eq_lem_88 {m hi : ℕ} (τ : Fin m → A → B) (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧ ∀ β, (φ β).1 = τ β.2 β.1 := by
  have f : ∀ x, S x ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using h x)).some
  have key : ∀ x x' c c', x = x' → f x c = f x' c' → c.1 = c'.1 := by
    rintro x _ c c' rfl H
    rw [(f x).injective H]
  refine ⟨fun β => (τ β.2 β.1, f _ ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_, fun _ => rfl⟩
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : c = c' := key _ _ _ _ h₁ h₂
  exact Prod.ext (hτ c h₁) rfl

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164
