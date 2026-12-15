module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTellTensorLiouville14Part2
public import Proofs.CoreArithmetic.TensorLiouvilleNs164LogExpCardPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M]
  [Fintype Q] [Fintype ι] [Fintype κ]

def coreArithmeticDef_1230 (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def coreArithmeticDef_1870 (N' M : Type) [Fintype N'] [Fintype M] (q : Q → EuclideanPlaneR2) (δ : ℝ) : TensorLiouvilleTellNs (N' × Unit) :=
  (TensorLiouvilleTellNs.polynomialRingsDef_20 N').mul (coreArithmeticDef_2542 M q δ)

def CoreArithmeticNs150 (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlaneR2) (δ : ℝ) (e' : TensorLiouvilleTellNs B)
    (e : TensorLiouvilleTellNs A) : Prop :=
  (push (e'.mul (TensorLiouvilleTellNs.polynomialRingsDef_20 N)) (coreArithmeticDef_1230 φ)).TensorLiouvilleNs146 (e.mul (coreArithmeticDef_1870 N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem inj_exists_lem_18 {φ : B × N → A × N'} (hφ : Function.Injective φ) :
    Function.Injective (coreArithmeticDef_1230 φ) := by
  intro β β' h
  simp only [coreArithmeticDef_1230, Prod.mk.injEq] at h
  exact hφ (Prod.ext h.1 h.2.1)

omit [Fintype A] [Fintype B] in
theorem core_arithmetic_prop_of_inj_lem_52 {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → EuclideanPlaneR2)
    {δ : ℝ}
    {e' : TensorLiouvilleTellNs B} {e : TensorLiouvilleTellNs A} {ψ' ψ} (matrix_linear_eq_zero_lem_1192 : CoreArithmeticNs3032 e' ψ') (he : CoreArithmeticNs3032 e ψ)
    (h_step_hyp_2540 : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (val_fld_5684 : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.polynomial_rings_lt_lem_158 ≤ e.polynomial_rings_lt_lem_158 + δ) : CoreArithmeticNs150 φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (coreArithmeticDef_1870 N' M q δ)).X l :=
    fun β => Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have h_step_hyp_9372 : ∀ β β', (∀ l, (e.mul (coreArithmeticDef_1870 N' M q δ)).d l = 0 → χ β l = χ β' l) →
      β = β' :=
    fun β β' h => hφ (Prod.ext (h_step_hyp_2540 _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine core_arithmetic_prop_of_inj_lem_10 (inj_exists_lem_18 hφ) (matrix_linear_eq_zero_lem_1192.mul (CoreArithmeticNs3032.polynomialRingsDef_20 N)) χ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (l | ⟨⟩ | o) x
    exacts [he.wt l x, rfl, rfl]
  · intro β
    simp [χ, coreArithmeticDef_1230, coreArithmeticDef_1870, TensorLiouvilleTellNs.mul, he.one, TensorLiouvilleTellNs.polynomialRingsDef_20, coreArithmeticDef_2542]
  · rintro ⟨α, n', ⟨⟩⟩ x' β₀ hx h0
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hx
    obtain ⟨h₃, h₄⟩ := mul_ne_zero_iff.1 h₂
    have hψ := he.core_arithmetic_exists_lem_542 h₁
    have hn := congrFun ((CoreArithmeticNs3032.polynomialRingsDef_20 N').core_arithmetic_exists_lem_542 h₃) ()
    have hu : ∀ u v : Option Q, @Eq M (x' (.inr (.inr u))) (x' (.inr (.inr v))) := by
      simpa [coreArithmeticDef_2542] using h₄
    have hα : α = (φ β₀).1 :=
      h_step_hyp_2540 _ _ fun l hl => (congrFun hψ l).symm.trans (h0 (.inl l) hl)
    have hn' : n' = (φ β₀).2 := hn.symm.trans (h0 (.inr (.inl ())) rfl)
    subst hα hn'
    refine ⟨β₀, rfl, funext ?_⟩
    rintro (l | ⟨⟩ | o)
    · exact congrFun hψ l
    · exact h0 _ rfl
    · exact (hu o none).trans (h0 (.inr (.inr none)) rfl)
  · rintro (l | ⟨⟩)
    · rcases val_fld_5684 l with hl | ⟨⟨p, hp⟩, -⟩
      exacts [.inl hl, .inr ⟨.inr (.inr (some p)), hp⟩]
    · exact .inl rfl
  · rintro (l | ⟨⟩) β β' h
    · rcases val_fld_5684 l with hl | ⟨⟨p, hp⟩, hl⟩
      · obtain rfl := h_step_hyp_9372 β β' fun l' hl' => h l' (hl'.trans hl.symm)
        rfl
      · exact hl β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · obtain rfl := h_step_hyp_9372 β β' h
      rfl
  · simpa [coreArithmeticDef_1870, TensorLiouvilleTellNs.mul, TensorLiouvilleTellNs.polynomialRingsDef_20, coreArithmeticDef_2542] using hw

theorem norm_eq_zero_lem_22 (A : Type) [Fintype A] : (TensorLiouvilleTellNs.polynomialRingsDef_20 A).sum_mem_of_ideal_lem_10 = 0 := by
  simp [TensorLiouvilleTellNs.sum_mem_of_ideal_lem_10, TensorLiouvilleTellNs.polynomialRingsDef_20]

private theorem core_arithmetic_le_of_norm_lem_12 {q : Q → EuclideanPlaneR2} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (δ : ℝ) :
    (coreArithmeticDef_1870 N' M q δ).sum_mem_of_ideal_lem_10 ≤ R := by
  rw [coreArithmeticDef_1870, TensorLiouvilleTellNs.abs_eq_lem_838, norm_eq_zero_lem_22]
  exact max_le hR (Real.iSup_le (norm_le_lem_54 hR hq δ) hR)

theorem core_arithmetic_prop_of_inj_norm_lem (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlaneR2} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → TensorLiouvilleTellNs B} {a' : ι → TensorLiouvilleTellNs B} {b : κ → TensorLiouvilleTellNs A}
    {a : ι → TensorLiouvilleTellNs A} (hb : ∀ k, CoreArithmeticNs150 φ M q δ (b' k) (b k))
    (ha : ∀ i, CoreArithmeticNs150 φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).sum_mem_of_ideal_lem_10 ≤ R)
    (ra' : ∀ i, (a' i).sum_mem_of_ideal_lem_10 ≤ R)
    (IsCoreArithmeticEqPred2272 : ∀ k, (b k).sum_mem_of_ideal_lem_10 ≤ R) (mvpoly_poly_tot_deg_exists_lem_18 : ∀ i, (a i).sum_mem_of_ideal_lem_10 ≤ R) (m : Matrix κ ι ℚ) :
    (poly_exists_lem_16 1 b' a' m).ex F 1 ≤ (poly_exists_lem_16 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) +
        2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  classical
  have hN : ∀ _ : Unit, (TensorLiouvilleTellNs.polynomialRingsDef_20 N).sum_mem_of_ideal_lem_10 ≤ R := fun _ => (norm_eq_zero_lem_22 N).trans_le hR
  have hP : ∀ _ : Unit, (coreArithmeticDef_1870 N' M q δ).sum_mem_of_ideal_lem_10 ≤ R := fun _ => core_arithmetic_le_of_norm_lem_12 hR hq δ
  have hp : (poly_exists_lem_16 1 (fun _ : Unit => coreArithmeticDef_1870 N' M q δ) (fun _ : Unit => coreArithmeticDef_1870 N' M q δ)
      1).ex F 1 ≤
      Real.exp (2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) := by
    rw [tensor_liouville_eq_lem_484, coreArithmeticDef_1870, core_arithmetic_eq_lem_12244, tensor_liouville_eq_lem_458 F zero_le_one, one_mul]
    exact (log_exp_le_of_norm_lem_16 F (s := 1) (M := M) hR hq δ one_pos).trans_eq (by simp)
  obtain ⟨h1, -⟩ := core_arithmetic_prop_of_matrix_lem_118 F one_pos b' a' m (fun _ : Unit => TensorLiouvilleTellNs.polynomialRingsDef_20 N)
    (fun _ : Unit => TensorLiouvilleTellNs.polynomialRingsDef_20 N) 1 hR rb' ra' hN hN
  obtain ⟨-, h2⟩ := core_arithmetic_prop_of_matrix_lem_118 F one_pos b a m (fun _ : Unit => coreArithmeticDef_1870 N' M q δ)
    (fun _ : Unit => coreArithmeticDef_1870 N' M q δ) 1 hR IsCoreArithmeticEqPred2272 mvpoly_poly_tot_deg_exists_lem_18 hP hP
  rw [tensor_liouville_eq_lem_484, tensor_liouville_eq_lem_458 F zero_le_one, mul_one,
    log_exp_eq_of_matrix_inj_lem F (inj_exists_lem_18 hφ)] at h1
  have h3 := CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (s := 1) (fun k : κ × Unit => hb k.1)
    (fun i : ι × Unit => ha i.1) (Matrix.kroneckerMap (· * ·) m 1)) one_pos
  refine (h1.trans (mul_le_mul_of_nonneg_left (h3.trans (h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (CoreArithmeticNs3752.exp_ne_zero_lem_4 F 1 _)) (Real.exp_pos _).le)))
    (Real.exp_pos _).le)).trans_eq ?_
  simp [Real.exp_add]
  ring

def MatrixLinearExpansionNs (R : ℝ) (e' e : TensorLiouvilleTellNs A) : Prop := ∃ f, e'.TensorLiouvilleTellNs4 R f ∧ f.TensorLiouvilleTellNs2 e

theorem MatrixLinearExpansionNs.up {R : ℝ} {e' e : TensorLiouvilleTellNs A} (h : MatrixLinearExpansionNs R e' e) (c : ℝ) :
    MatrixLinearExpansionNs R (e'.up c) (e.up c) :=
  let ⟨f, h₁, h₂⟩ := h
  ⟨f.up c, h₁.up c, h₂.up c⟩

theorem MatrixLinearExpansionNs.mul {R : ℝ} {e' e : TensorLiouvilleTellNs A} {f' f : TensorLiouvilleTellNs B} (h : MatrixLinearExpansionNs R e' e) (h' : MatrixLinearExpansionNs R f' f) :
    MatrixLinearExpansionNs R (e'.mul f') (e.mul f) :=
  let ⟨g, h₁, h₂⟩ := h
  let ⟨g', h₁', h₂'⟩ := h'
  ⟨g.mul g', h₁.mul h₁', h₂.mul h₂'⟩

def IsInjNormExistsPred2 (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlaneR2) (δ R : ℝ) (e' : TensorLiouvilleTellNs B)
    (e : TensorLiouvilleTellNs A) : Prop :=
  ∃ f' f, e'.TensorLiouvilleNs146 f' ∧ CoreArithmeticNs150 φ M q δ f' f ∧ MatrixLinearExpansionNs R f e ∧ f'.sum_mem_of_ideal_lem_10 ≤ R ∧ f.sum_mem_of_ideal_lem_10 ≤ R

theorem core_arithmetic_prop_of_matrix_log_lem_2 (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlaneR2} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → TensorLiouvilleTellNs B} {a' : ι → TensorLiouvilleTellNs B} {b : κ → TensorLiouvilleTellNs A}
    {a : ι → TensorLiouvilleTellNs A} (hb : ∀ k, IsInjNormExistsPred2 φ M q δ R (b' k) (b k))
    (ha : ∀ i, IsInjNormExistsPred2 φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤
      D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (poly_exists_lem_16 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) *
        (poly_exists_lem_16 1 b a m).ex F 1 := by
  choose h_step_hyp_35278 fb hb1 hb2 h_mem_hyp_4052 h_step_hyp_38566 h_le_hyp_14844 using hb
  choose fa' fa polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 polynomial_rings_eq_lem_5864 ha4 h_le_hyp_13106 using ha
  choose gb h_step_hyp_34224 h_le_hyp_9744 using h_mem_hyp_4052
  choose ga h_step_hyp_38414 h_le_hyp_9924 using polynomial_rings_eq_lem_5864
  have e1 := CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (s := 1) hb1 polynomial_rings_lt_lem_106 m) one_pos
  have e2 := core_arithmetic_prop_of_inj_norm_lem F hφ hR hq hb2 matrix_linear_eq_lem_2406 h_step_hyp_38566 ha4 h_le_hyp_14844 h_le_hyp_13106 m
  have matrix_linear_eq_lem_9940 := log_exp_le_of_matrix_lem_4 F (s := 1) one_pos hR h_step_hyp_34224 h_step_hyp_38414 m
  have matrix_linear_eq_lem_662 := tensor_liouville_le_of_matrix_lem_2 F (s := 1) one_pos h_le_hyp_9744 h_le_hyp_9924 m
  refine (e1.trans (e2.trans (mul_le_mul_of_nonneg_right (matrix_linear_eq_lem_9940.trans
    (mul_le_mul_of_nonneg_right matrix_linear_eq_lem_662 (Real.exp_pos _).le)) (Real.exp_pos _).le))).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (CoreArithmeticNs3752.exp_ne_zero_lem_4 F 1 _)).trans_eq
    (mul_comm _ _)
  linarith [mul_le_mul_of_nonneg_left hμ (mul_nonneg Real.two_pi_pos.le hR)]

omit [Fintype A] [Fintype B] in
theorem inj_eq_lem_560 {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧
      ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  classical
  choose g hg using fun x => Function.Embedding.exists_of_card_le_finset (α := Fin lo) (s := S x)
    (by simpa using h x)
  choose ω hω using fun x i => (hS x (g x i)).1 (hg x ⟨i, rfl⟩)
  refine ⟨fun β => (ω β.1 β.2, g β.1 β.2), ?_, fun β => hω β.1 β.2⟩
  rintro ⟨x, i⟩ ⟨x', i'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : x = x' := by rw [← hω x i, ← hω x' i', h₁, h₂]
  exact Prod.ext rfl ((g x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem inj_eq_lem_88 {m hi : ℕ} (τ : Fin m → A → B)
    (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x)
    (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧
      ∀ β, (φ β).1 = τ β.2 β.1 := by
  classical
  have em : ∀ x, {c // c ∈ S x} ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa using h x)).some
  refine ⟨fun β => (τ β.2 β.1, em (τ β.2 β.1) ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_,
    fun _ => rfl⟩
  have key : ∀ x y (_ : x = y) (u : {c // c ∈ S x}) (v : {c // c ∈ S y}), em x u = em y v →
      (u : Fin m) = v := by
    rintro x _ rfl u v huv
    exact congrArg Subtype.val ((em x).injective huv)
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : c = c' := key _ _ h₁ _ _ h₂
  exact Prod.ext (hτ c h₁) rfl

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164
