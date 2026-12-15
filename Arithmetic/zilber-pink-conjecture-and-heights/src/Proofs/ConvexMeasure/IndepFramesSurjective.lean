module

public import Proofs.ConvexMeasure.MatrixLinearNs370Zmod30Part3

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Indep
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Indep (mono symm)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Indep
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_mem_lem_294 bij_zmod_eq_lem_2 convex_measure_eq_zero_lem_840 convex_measure_eq_lem_5106 zmod_eq_lem_752 convex_measure_iff_lem_316)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

section ConvexMeasureNs240

variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → towerBound → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem MatrixLinearNs1134.surjective {Z : towerBound → Γ} (h : MatrixLinearNs1134 Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have h0 := h.2 c
  simp [card_abs_prod_le_lem, not_exists.1 hc] at h0
  exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne' h0.symm

omit [Fintype τ] [DecidableEq τ] in
theorem MatrixLinearNs1134.convex_measure_eq_lem_3554 {Z Z' : towerBound → Γ} (h : MatrixLinearNs1134 Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') :
    MatrixLinearNs1134 Z' := by
  have hs := h.surjective
  let f : Γ → Γ := fun c => Z' (hs c).choose
  have hf : ∀ ω, f (Z ω) = Z' ω := fun ω => (e _ _).1 (hs (Z ω)).choose_spec
  have hinj : Function.Injective f := fun a b hab => by
    simpa only [(hs a).choose_spec, (hs b).choose_spec] using (e _ _).2 hab
  simpa [hf] using CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.ofBijective f hinj.bijective_of_finite)

theorem convex_measure_eq_lem_2132 (he : MatrixLinearNs1134 fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 he (Equiv.piEquivPiSubtypeProd P fun _ => Γ)

theorem core_arithmetic_eq_of_zmod_lem_44 (he : MatrixLinearNs1134 fun ω a => e a ω) (P : τ → Prop) {Z : towerBound → Δ} {Z' : towerBound → Θ}
    (IsConvexMeasureExistsPred82 : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact Indep.mono (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_2132 he P)).2.2
    (fun ω ω' hw => IsConvexMeasureExistsPred82 ω ω' fun a ha => congrFun hw ⟨a, ha⟩)
    fun ω ω' hw => hZ' ω ω' fun a ha => congrFun hw ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem prime_integral_eq_lem {E₁ E₂ : towerBound → Γ} : (MatrixLinearNs1134 fun ω α => ![E₁, E₂] α ω) ↔ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) := by
  refine ⟨fun h => CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (finTwoArrowEquiv Γ).symm using 2 with ω
  simp [funext_iff, Fin.forall_fin_two]

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense]

theorem convex_measure_eq_lem_6542 (he : MatrixLinearNs1134 fun ω a => e a ω) (s : Finset τ) {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') :
    IsMvpolyPolyIdealEqZeroPred12 W Z = core_arithmetic_prop_lem_1546 s fun a => IsMvpolyPolyIdealEqZeroPred12 W (e a) := by
  classical
  obtain ⟨𝒦, hK, hx, -⟩ := convex_measure_mem_lem_294 (convex_measure_iff_lem_316.1 he).2 (x := fun a => IsMvpolyPolyIdealEqZeroPred12 W (e a))
    fun a => ⟨convex_measure_eq_lem_3042 ((convex_measure_iff_lem_316.1 he).1 a).1, convex_measure_eq_lem_6708 ((convex_measure_iff_lem_316.1 he).1 a).1⟩
  induction s using Finset.induction_on generalizing Δ with
  | empty =>
    rw [convex_measure_eq_zero_lem_840 (by simp), convex_measure_eq_lem_5488 (Z' := fun _ : towerBound => ())
      (fun ω ω' _ => (IsConvexMeasureExistsPred82 ω ω').2 (by simp)) (fun _ _ _ => rfl), convex_measure_eq_zero_lem_312]
  | insert a s ha ih =>
    rw [convex_measure_eq_lem_5106 hK ha fun i _ => hx i, ← ih (Z := fun ω (b : s) => e b ω)
      (fun ω ω' => by simp [funext_iff]), ← (convex_measure_eq_zero_lem_1022 (core_arithmetic_eq_of_zmod_lem_44 he (· = a) (Z := e a)
      (Z' := fun ω (b : s) => e b ω) (fun ω ω' h => h a rfl)
      fun ω ω' h => funext fun b => h b (by rintro rfl; exact ha b.2))).1]
    exact convex_measure_eq_lem_5488 (fun ω ω' h => by simp_all [funext_iff]) fun ω ω' h => by simp_all

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem convex_measure_eq_zero_lem_106 {Z : towerBound → Δ} {Z' : towerBound → Θ} (h : Indep Z Z') {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) :
    tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Z Z')) = tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W Z) ∧ tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W Z') = 0 := by
  refine ⟨?_, by rw [convex_measure_eq_lem_500]; exact convex_measure_eq_zero_lem_192 (Indep.symm h) (convex_measure_eq_lem_3042 h.2.1) (convex_measure_eq_lem_6708 h.2.1) hy⟩
  obtain ⟨-, hip, -⟩ := convex_measure_eq_lem_7626 (Indep.symm h) (x := IsMvpolyPolyIdealEqZeroPred12 W Z') (x' := 0) (y := IsMvpolyPolyIdealEqZeroPred12 W Z) (y' := y)
    (convex_measure_eq_lem_3042 h.2.1) (fun _ _ => by rw [convex_measure_eq_lem_500, convex_measure_eq_zero_lem_128])
    (by simpa using convex_measure_eq_lem_3042 h.2.1) (convex_measure_eq_lem_6708 h.2.1) (fun g _ => convex_measure_eq_zero_lem_972 g) (convex_measure_eq_lem_6708 h.1) hy
  rw [convex_measure_eq_lem_5090 0 y, convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, zero_add] at hip
  rw [(convex_measure_eq_zero_lem_1022 h).1, convex_measure_eq_lem_5090, convex_measure_eq_lem_500, hip, convex_measure_eq_lem_500]

end ConvexMeasureNs240

section Frames

variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

private theorem abs_iff_lem_106 (p a b : ℕ) :
    ∀ i : ℕ, a % p ^ i = b % p ^ i ↔ ∀ k < i, a / p ^ k % p = b / p ^ k % p
  | 0 => by simp [Nat.mod_one]
  | i + 1 => by
    have hd := pow_dvd_pow p i.le_succ
    rw [Nat.forall_lt_succ_right, ← abs_iff_lem_106 p a b i]
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => by rw [Nat.mod_pow_succ, Nat.mod_pow_succ, h1, h2]⟩
    · rw [← Nat.mod_mod_of_dvd a hd, h, Nat.mod_mod_of_dvd b hd]
    · rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self b, ← pow_succ, h]

theorem convex_measure_iff_of_zmod_lem_2 {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    zmodZmodDef p i x = zmodZmodDef p i y ↔ ∀ k < i, zmodZmodDef_58 p k x = zmodZmodDef_58 p k y := by
  simp only [zmodZmodDef, zmodZmodDef_58, ZMod.natCast_eq_natCast_iff']
  exact abs_iff_lem_106 p x.val y.val i

def IsBijZmodZmodLtPred (a : σ → ZMod (p ^ n)) (E : σ → towerBound → ZMod (p ^ n)) : towerBound → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (bij_zmod_eq_lem_2 n)).symm fun i : Fin n => zmodZmodDef_18 i a E ω

theorem convex_measure_eq_of_zmod_lem_206 (a : σ → ZMod (p ^ n)) (E : σ → towerBound → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    zmodZmodDef_58 p i ∘ IsBijZmodZmodLtPred a E = zmodZmodDef_18 i a E :=
  funext fun ω => congrFun ((Equiv.ofBijective _ (bij_zmod_eq_lem_2 (p := p) n)).apply_symm_apply
    (fun j : Fin n => zmodZmodDef_18 j a E ω)) ⟨i, hi⟩

def ConvexMeasureFramesNs2 (E L : σ → towerBound → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, zmodZmodDef p i (E α ω) = zmodZmodDef p i (E α ω')) ↔ ∀ α, zmodZmodDef p i (L α ω) = zmodZmodDef p i (L α ω')

variable [DecidableEq σ] {E L : σ → towerBound → ZMod (p ^ n)}

omit [Fintype σ] [DecidableEq σ] in
theorem ConvexMeasureFramesNs2.card_eq_lem_12 (h : ConvexMeasureFramesNs2 E L) (ω ω' : towerBound) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [zmod_le_lem_66, funext_iff] using h n le_rfl ω ω'

theorem ConvexMeasureFramesNs2.deriv_norm_eventually_lem (h : ConvexMeasureFramesNs2 E L) (hE : MatrixLinearNs1134 fun ω α => E α ω) : MatrixLinearNs1134 fun ω α => L α ω :=
  hE.convex_measure_eq_lem_3554 h.card_eq_lem_12

theorem convex_measure_eq_of_matrix_zmod_lem (E : σ → towerBound → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    ConvexMeasureFramesNs2 E fun α => matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).mapMatrix g
  have key : ∀ ω, (fun α => zmodZmodDef p i (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E ω)) = M.mulVec fun β => zmodZmodDef p i (E β ω) := by
    intro ω; funext α
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, zmod_eq_lem_752 hi, map_sum, map_mul, M, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Matrix.map_apply]
  beta_reduce
  rw [← funext_iff, ← funext_iff, key, key, (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff]

theorem zmod_eq_lem_938 (x : ZMod (p ^ (n + 1))) :
    zmodZmodDef_58 p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, zmodZmodDef_58, pow_zero, Nat.div_one]

theorem convex_measure_eq_of_matrix_zmod_lem_2 (E : σ → towerBound → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))}
    (hg : IsUnit g) :
    ConvexMeasureFramesNs2 E fun α => IsBijZmodZmodLtPred (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)).mapMatrix g
  have key : ∀ k < n + 1, ∀ ω,
      (fun α => zmodZmodDef_58 p k (IsBijZmodZmodLtPred (g α) E ω)) = M.mulVec fun β => zmodZmodDef_58 p k (E β ω) := by
    intro k hk ω; funext α
    rw [← Function.comp_apply (f := zmodZmodDef_58 p k), convex_measure_eq_of_zmod_lem_206 _ _ hk]
    simp only [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.mulVec, dotProduct, M, RingHom.mapMatrix_apply, Matrix.map_apply,
      Function.comp, zmod_eq_lem_938]
  have hk : ∀ k < i, ((∀ α, zmodZmodDef_58 p k (IsBijZmodZmodLtPred (g α) E ω) = zmodZmodDef_58 p k (IsBijZmodZmodLtPred (g α) E ω')) ↔
      ∀ β, zmodZmodDef_58 p k (E β ω) = zmodZmodDef_58 p k (E β ω')) := fun k hki => by
    rw [← funext_iff, ← funext_iff, key k (hki.trans_le hi), key k (hki.trans_le hi)]
    exact (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff
  beta_reduce
  simp only [convex_measure_iff_of_zmod_lem_2 hi]
  exact ⟨fun hE α k hki => (hk k hki).2 (fun β => hE β k hki) α,
    fun hL α k hki => (hk k hki).1 (fun β => hL β k hki) α⟩

theorem combinatorics_graph_lt_lem_636 (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    MatrixLinearNs1134 fun ω (a : σ × Fin n) => (zmodZmodDef_58 p a.2 ∘ E a.1) ω :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE ((Equiv.piCongrRight fun _ =>
    Equiv.ofBijective _ (bij_zmod_eq_lem_2 (p := p) n)).trans (Equiv.curry _ _ _).symm)

end Frames

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
