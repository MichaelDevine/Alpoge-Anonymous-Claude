module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Trunc
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeZmodZmodLt

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace ArtinGaloisNs2200
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs884

variable (L : CoreArithmeticNs884)
theorem convex_measure_le_lem_1328 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

theorem zmod_eq_lem_860 (e : ℕ) : NeZero ((L.q₀ : ℕ) ^ e) := ⟨pow_ne_zero _ L.q₀.2.ne_zero⟩

theorem convex_measure_eq_of_zmod_lem_636 {m : ℕ} [NeZero m] {Y : towerBound → ZMod m} (h : MatrixLinearNs1134 Y) : Loc (core_arithmetic_iff_lem_206 Y) :=
  h.1.comp fun z => (z.val : ℤ)

theorem convex_measure_eq_lem_5464 {Γ : Type} {m : ℕ} {V : towerBound → ℤ} {Z : towerBound → Γ} (h : IsConvexMeasureEqPred184 V Z) : IsConvexMeasureEqPred184 (matrixLinearDef_666 m V) Z :=
  fun ω ω' e => by simp only [matrixLinearDef_666, h ω ω' e]

theorem convex_measure_prop_lem_572 {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {V : towerBound → ℤ} (hV : MatrixLinearNs1134 (matrixLinearDef_666 m V)) :
    MatrixLinearNs1134 (matrixLinearDef_666 m' V) := by
  subst h
  exact hV

theorem convex_measure_eq_lem_4084 {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {V : towerBound → ℤ} (hV : core_arithmetic_iff_lem_206 (matrixLinearDef_666 m V) = V) :
    core_arithmetic_iff_lem_206 (matrixLinearDef_666 m' V) = V := by
  subst h
  exact hV

abbrev CoreArithmeticNs2822 : Type :=
  ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod ((L.q₀ : ℕ) ^ L.b₀) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₁) × (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))

def core_arithmetic_le_lem_36 (ω : towerBound) : (CoreArithmeticNs2822 L) := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.CoreArithmeticNs286 j ω, L.MatrixLinearNs332 j ω))

abbrev ZmodStruct30 (k : ℕ) : Type :=
  (a : {i : Fin L.n // (i : ℕ) < k}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀))

abbrev ZmodStruct56 (k : ℕ) : Type :=
  ((a : {i : Fin L.n // k < (i : ℕ)}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀))) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁)

def low (k : ℕ) (ω : towerBound) : (ZmodStruct30 L) k := fun a => L.X a.1 ω

def high (k : ℕ) (ω : towerBound) : (ZmodStruct56 L) k := (fun a => L.X a.1 ω, L.Z ω, L.R ω)

def proj (k : ℕ) (hk : k < L.n) : (CoreArithmeticNs2822 L) →+ ZMod (L.CoreArithmeticNs3984 k) × (ZmodStruct30 L) k × (ZmodStruct56 L) k where
  toFun t := (t.1 ⟨k, hk⟩, fun a => t.1 a.1, (fun a => t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem surj_ne_lem (k : ℕ) (hk : k < L.n) : Function.Surjective ((proj L) k hk) := by
  rintro ⟨x, linear_recurrence_eq_lem_96, f1, z, r⟩
  refine ⟨(Function.update (fun i : Fin L.n => if h : (i : ℕ) < k then linear_recurrence_eq_lem_96 ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    have coeff_ne_zero_of_val_lem : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    simp [Function.update_of_ne coeff_ne_zero_of_val_lem, a.2]
  · funext a
    have coeff_ne_zero_of_val_lem : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    have h2 : ¬ ((a.1 : ℕ) < k) := by have := a.2; omega
    simp [Function.update_of_ne coeff_ne_zero_of_val_lem, h2, a.2]

theorem artin_galois_eq_lem_598 (k : ℕ) (hk : k < L.n) :
    MatrixLinearNs1134 (fun ω => (L.X k ω, (low L) k ω, (high L) k ω)) :=
  L.deriv_norm_eventually_lem.comp (convex_measure_prop_of_surj_lem_8 ((proj L) k hk) ((surj_ne_lem L) k hk))

theorem core_arithmetic_lt_lem_724 {a : ℕ} (ha : a < L.n) : MatrixLinearNs1134 (L.X a) := by
  let f : (CoreArithmeticNs2822 L) →+ ZMod (L.CoreArithmeticNs3984 a) :=
    { toFun := fun t => t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine L.deriv_norm_eventually_lem.comp (convex_measure_prop_of_surj_lem_8 f fun x => ⟨(Function.update (0 : (k : Fin L.n) →
    ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem core_arithmetic_eq_lem_18450 : MatrixLinearNs1134 L.R := by
  let f : (CoreArithmeticNs2822 L) →+ ZMod ((L.q₀ : ℕ) ^ L.b₁) :=
    { toFun := fun t => t.2.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact L.deriv_norm_eventually_lem.comp (convex_measure_prop_of_surj_lem_8 f fun x => ⟨(0, 0, x, 0), rfl⟩)

theorem exp_le_lem_394 {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {Lp : ℕ} {t : TowerConstants g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.MatrixLinearNs364 c sc g t G₀ e₀ ε₀) {e : ℕ} (he : e ≤ (L.n + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁)) :
    (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have hq : (0 : ℝ) < (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.pos
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (L.q₀ : ℕ) := Real.log_nonneg (by exact_mod_cast L.q₀.2.one_lt.le)
  have h1 : (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) = Real.exp (e * Real.log (L.q₀ : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
    push_cast
    rfl
  rw [h1, Real.exp_le_exp]
  have matrix_linear_eq_zero_lem_1192 : (e : ℝ) ≤ ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) := by exact_mod_cast he
  nlinarith [hF.size_le]

theorem card_le_lem_76 (k : ℕ) :
    Fintype.card ((ZmodStruct30 L) k) ≤ (L.q₀ : ℕ) ^ ((L.b + 2 * L.b * L.n + L.b₀) * L.n) := by
  rw [Fintype.card_pi, pow_mul]
  simp only [ZMod.card]
  have hq : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  calc ∏ a : {i : Fin L.n // (i : ℕ) < k}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀)
      ≤ ∏ _a : {i : Fin L.n // (i : ℕ) < k}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀) :=
        Finset.prod_le_prod fun a _ => Nat.pow_le_pow_right L.q₀.2.pos (by gcongr; omega)
    _ = ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀)) ^ Fintype.card {i : Fin L.n // (i : ℕ) < k} := by
        simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ L.q₀.2.pos)
        ((Fintype.card_subtype_le _).trans (by simp))

theorem card_le_lem_754 (k : ℕ) :
    Fintype.card ((ZmodStruct56 L) k) ≤ (L.q₀ : ℕ) ^ ((L.b + 2 * L.b * L.n + L.b₀) * L.n + L.b₀ + L.b₁) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, pow_add, pow_add, pow_mul]
  simp only [ZMod.card]
  have hq : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  rw [mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  calc ∏ a : {i : Fin L.n // k < (i : ℕ)}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀)
      ≤ ∏ _a : {i : Fin L.n // k < (i : ℕ)}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀) :=
        Finset.prod_le_prod fun a _ => Nat.pow_le_pow_right L.q₀.2.pos (by gcongr; omega)
    _ = ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀)) ^ Fintype.card {i : Fin L.n // k < (i : ℕ)} := by
        simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ L.q₀.2.pos)
        ((Fintype.card_subtype_le _).trans (by simp))

def IsArtinGaloisLtPred2 (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) : Fin (L.n + 1) :=
  ⟨Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β, by
    rcases β with a | b
    · have := a.2; simp only [Sum.elim_inl]; omega
    · have := b.2; simp only [Sum.elim_inr]; omega⟩

theorem abs_ne_lem_18 (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) : (((IsArtinGaloisLtPred2 L) k hk β : Fin (L.n + 1)) : ℕ) ≠ k := by
  rcases β with a | b
  · have := a.2; simp only [IsArtinGaloisLtPred2, Sum.elim_inl]; omega
  · simp only [IsArtinGaloisLtPred2, Sum.elim_inr]; omega

theorem inj_eq_lem_216 (k : ℕ) (hk : k < L.n) : Function.Injective ((IsArtinGaloisLtPred2 L) k hk) := by
  intro β β' h
  have h' := congrArg Fin.val h
  rcases β with a | b <;> rcases β' with a' | b' <;> simp only [IsArtinGaloisLtPred2, Sum.elim_inl, Sum.elim_inr] at h'
  · exact congrArg Sum.inl (Fin.ext h')
  · have := a.2; omega
  · have := a'.2; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

theorem zmod_prop_lem_42 (k : ℕ) (hk : k < L.n) {Q : Fin k ⊕ Fin (L.n - k) → ℕ} [∀ β, NeZero (Q β)]
    (U : ∀ β, towerBound → ZMod (Q β)) (hyb : ℕ → towerBound → ℤ) (hU : ∀ β, core_arithmetic_iff_lem_206 (U β) = hyb (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β))
    (m : ℕ) [NeZero m] (E : towerBound → Fin (L.n + 1) → ZMod m) (hE : MatrixLinearNs1134 E) {r : ℝ}
    (hpr : card_abs_prod_le_lem (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ matrixLinearDef_666 m (hyb j) ω) ≤ r) :
    ∃ E' : Fin k ⊕ Fin (L.n - k) → towerBound → ZMod m, MatrixLinearNs1134 (fun ω β => E' β ω) ∧
      ∀ β, card_abs_prod_le_lem (fun ω => E' β ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (U β)) ω) ≤ r := by
  refine ⟨fun β ω => E ω ((IsArtinGaloisLtPred2 L) k hk β), ?_, fun β => ?_⟩
  · let f : (Fin (L.n + 1) → ZMod m) →+ (Fin k ⊕ Fin (L.n - k) → ZMod m) :=
      { toFun := fun t => t ∘ (IsArtinGaloisLtPred2 L) k hk, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact hE.comp (convex_measure_prop_of_surj_lem_8 f ((inj_eq_lem_216 L) k hk).surjective_comp_right)
  · refine le_trans (convex_measure_le_lem_1328 fun ω h => ⟨(IsArtinGaloisLtPred2 L) k hk β, (abs_ne_lem_18 L) k hk β, ?_⟩) hpr
    rw [hU β] at h
    exact h

def absZmodDef_18 (k : ℕ) : Fin k ⊕ Fin (L.n - k) → ℕ :=
  Sum.elim (fun a => L.CoreArithmeticNs3984 a) (fun b => L.M (k + 1 + b))

def absZmodDef_2 (k : ℕ) : (β : Fin k ⊕ Fin (L.n - k)) → towerBound → ZMod ((absZmodDef_18 L) k β)
  | .inl a => L.X a
  | .inr b => matrixLinearDef_666 _ (L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1 + b))

theorem abs_lt_lem_520 (k : ℕ) (β : Fin k ⊕ Fin (L.n - k)) : NeZero ((absZmodDef_18 L) k β) := by
  rcases β with a | b
  · exact (zmod_eq_lem_860 L) _
  · exact (zmod_eq_lem_860 L) _

theorem combinatorics_graph_eq_lem_5984 (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) :
    core_arithmetic_iff_lem_206 ((absZmodDef_2 L) k β) = L.IsCoreArithmeticLtPred26 k (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β) := by
  rcases β with a | b
  · exact (ite_eq_left_of_eq_true _ _ (eq_true a.2)).symm
  · have := b.2
    have e : L.IsCoreArithmeticLtPred26 k (k + 1 + b) = L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1 + b) := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
    simp only [absZmodDef_2, Sum.elim_inr, e]
    exact L.core_arithmetic_le_lem_558 (by omega)

def IsAbsZmodLtPred (k : ℕ) : Fin k ⊕ Fin (L.n - k) → ℕ :=
  Sum.elim (fun a => L.CoreArithmeticNs3984 a) (fun b => if k + 1 + b < L.n then L.CoreArithmeticNs3984 (k + 1 + b) else (L.q₀ : ℕ) ^ L.b₁)

def absZmodDef_38 (c : ℤ) (k : ℕ) : (β : Fin k ⊕ Fin (L.n - k)) → towerBound → ZMod ((IsAbsZmodLtPred L) k β)
  | .inl a => L.X a
  | .inr b => matrixLinearDef_666 _ (L.IsCoreArithmeticLtPred8 c k (k + 1 + b))

theorem abs_eq_lem_384 (k : ℕ) (β : Fin k ⊕ Fin (L.n - k)) : NeZero ((IsAbsZmodLtPred L) k β) := by
  rcases β with a | b
  · exact (zmod_eq_lem_860 L) _
  · simp only [IsAbsZmodLtPred, Sum.elim_inr]
    split_ifs
    · exact (zmod_eq_lem_860 L) _
    · exact (zmod_eq_lem_860 L) _

theorem convex_measure_eq_zero_lem_646 : matrixLinearDef_666 ((L.q₀ : ℕ) ^ L.b₁) (core_arithmetic_iff_lem_206 L.R) = L.R := by
  funext ω
  simp [matrixLinearDef_666, core_arithmetic_iff_lem_206]

theorem combinatorics_graph_eq_lem_5888 {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) :
    core_arithmetic_iff_lem_206 ((absZmodDef_38 L) c k β) = L.IsCoreArithmeticLtPred8 c k (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β) := by
  rcases β with a | b
  · exact (ite_eq_left_of_eq_true _ _ (eq_true a.2)).symm
  · have := b.2
    have := (abs_eq_lem_384 L) k (.inr b)
    simp only [absZmodDef_38, Sum.elim_inr]
    by_cases h : k + 1 + b < L.n
    · have e : L.IsCoreArithmeticLtPred8 c k (k + 1 + (b : ℕ)) = L.small (L.coreArithmeticDef_1846 c) (k + 1 + b) := by
        simp only [IsCoreArithmeticLtPred8]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      rw [e]
      exact convex_measure_eq_lem_4084 (by simp [IsAbsZmodLtPred, h]) (L.core_arithmetic_eq_lem_14672 hc h)
    · have e : L.IsCoreArithmeticLtPred8 c k (k + 1 + (b : ℕ)) = core_arithmetic_iff_lem_206 L.R := by
        simp only [IsCoreArithmeticLtPred8]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      rw [e]
      refine convex_measure_eq_lem_4084 (m := (L.q₀ : ℕ) ^ L.b₁) (by simp [IsAbsZmodLtPred, h]) ?_
      rw [(convex_measure_eq_zero_lem_646 L)]


theorem combinatorics_graph_eq_lem_5954 (c : ℤ) {k j : ℕ} (h1 : k < j) (h2 : j < L.n) :
    L.IsCoreArithmeticLtPred8 c k j = L.small (L.coreArithmeticDef_1846 c) j := by
  simp only [IsCoreArithmeticLtPred8]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem combinatorics_graph_eq_lem_2982 (c : ℤ) {k : ℕ} (hk : k < L.n) : L.IsCoreArithmeticLtPred8 c k L.n = core_arithmetic_iff_lem_206 L.R := by
  unfold IsCoreArithmeticLtPred8
  simp [show ¬ (L.n < k) by omega]

theorem convex_measure_le_lem_3324 {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {Lp : ℕ} {t : TowerConstants g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.MatrixLinearNs364 c sc g t G₀ e₀ ε₀) {e e' : ℕ} (h : e + L.b ≤ e') :
    (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * sc.T ^ c ≤ (((L.q₀ : ℕ) ^ e' : ℕ) : ℝ) := by
  calc (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * sc.T ^ c ≤ (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * (L.u : ℝ) :=
        mul_le_mul_of_nonneg_left hF.card_le_fld_26 (by positivity)
    _ = (((L.q₀ : ℕ) ^ (e + L.b) : ℕ) : ℝ) := by simp [u, pow_add]
    _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right L.q₀.2.pos h

theorem exp_le_lem_10 {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {Lp : ℕ} {t : TowerConstants g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.MatrixLinearNs364 c sc g t G₀ e₀ ε₀) {e : ℕ} (h1 : L.b₁ ≤ e) (h2 : e ≤ 2 * L.b * L.n + L.b + L.b₀) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ∧
      (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ Real.exp sc.T := by
  refine ⟨hF.prop_fld_1504.trans ?_, (exp_le_lem_394 L) hF (by nlinarith)⟩
  push_cast
  exact pow_le_pow_right₀ (by exact_mod_cast L.q₀.2.one_lt.le) h1

theorem convex_measure_le_of_prime_lem_34 {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {Lp : ℕ} {t : TowerConstants g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.MatrixLinearNs364 c sc g t G₀ e₀ ε₀) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    2 * ((L.n : ℝ) + 1) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / L.B₀ + 2 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) /
      ((L.q₀ : ℕ) : ℝ) ^ L.b₁ + ((L.n : ℝ) + 1) / L.u ≤ sc.τ / 4 := by
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.one_lt.le
  have hqb : (0 : ℝ) < ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  have hB : ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ (L.B₀ : ℝ) := by
    simp only [B₀]
    push_cast
    exact pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by have := L.prop_fld_2184; omega)
  have hx : 0 ≤ ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  have h := hF.artin_galois_ne_lem_14 P hP
  have hu := hF.card_le_fld_20
  rw [mul_div_assoc] at h hu
  have hn : (0 : ℝ) ≤ L.n := by positivity
  have h1 : 2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / L.B₀ ≤
      2 * ((L.n : ℝ) + 1) * (((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hqb hB
  simp only [Nat.cast_pow] at h1 hu ⊢
  rw [mul_div_assoc 2 (((P : ℕ) : ℝ) ^ sc.n)]
  nlinarith [mul_nonneg hn hx]

end ArtinGaloisNs2200
end AnalyticZeroFree
