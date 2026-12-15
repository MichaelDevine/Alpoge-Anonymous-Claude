module

public import Proofs.ConvexMeasure.MatrixLinearNs370Zmod30
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart13

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

section ConvexMeasureNs240
variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → towerBound → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem MatrixLinearNs1134.surjective {Z : towerBound → Γ} (h : MatrixLinearNs1134 Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have : Nonempty Γ := ⟨c⟩
  have e := h.2 c
  rw [card_abs_prod_le_lem, Set.eq_empty_of_forall_notMem (s := {ω | Z ω = c}) fun ω hω => hc ⟨ω, hω⟩, measureReal_empty] at e
  exact (one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne e

omit [Fintype τ] [DecidableEq τ] in
theorem MatrixLinearNs1134.convex_measure_eq_lem_3554 {Z Z' : towerBound → Γ} (h : MatrixLinearNs1134 Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : MatrixLinearNs1134 Z' := by
  obtain ⟨r, hr⟩ := h.surjective.hasRightInverse
  have inj : Function.Injective (Z' ∘ r) := fun a b hab => by rw [← hr a, ← hr b]; exact (e _ _).2 hab
  have : Z' = Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj) ∘ Z :=
    funext fun ω => (e _ _).1 (hr (Z ω)).symm
  rw [this]
  exact h.comp (convex_measure_eq_lem_4216 _)

theorem convex_measure_eq_lem_2132 (he : MatrixLinearNs1134 fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  he.comp (convex_measure_eq_lem_4216 (Equiv.piEquivPiSubtypeProd P fun _ => Γ))

theorem core_arithmetic_eq_of_zmod_lem_44 (he : MatrixLinearNs1134 fun ω a => e a ω) (P : τ → Prop) {Z : towerBound → Δ} {Z' : towerBound → Θ}
    (IsConvexMeasureExistsPred82 : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_2132 he P)).2.2.mono (fun ω ω' h => IsConvexMeasureExistsPred82 ω ω' fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => hZ' ω ω' fun a ha => congrFun h ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem prime_integral_eq_lem {E₁ E₂ : towerBound → Γ} : (MatrixLinearNs1134 fun ω α => ![E₁, E₂] α ω) ↔ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) := by
  refine ⟨fun h => h.comp (convex_measure_eq_lem_4216 (finTwoArrowEquiv Γ)), fun h => ?_⟩
  convert h.comp (convex_measure_eq_lem_4216 (finTwoArrowEquiv Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense]
theorem convex_measure_eq_lem_6542 (he : MatrixLinearNs1134 fun ω a => e a ω) (s : Finset τ) {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') : IsMvpolyPolyIdealEqZeroPred12 W Z = core_arithmetic_prop_lem_1546 s fun a => IsMvpolyPolyIdealEqZeroPred12 W (e a) := by
  obtain ⟨deriv_norm_eventually_lem, ind⟩ := convex_measure_iff_lem_316.1 he
  obtain ⟨𝒦, flat, mem, -⟩ := convex_measure_mem_lem_294 (W := W) ind fun a => ⟨convex_measure_eq_lem_3042 (deriv_norm_eventually_lem a).1, convex_measure_eq_lem_6708 (deriv_norm_eventually_lem a).1⟩
  have key : IsMvpolyPolyIdealEqZeroPred12 W (fun ω (a : s) => e a ω) = core_arithmetic_prop_lem_1546 s fun a => IsMvpolyPolyIdealEqZeroPred12 W (e a) := by
    clear IsConvexMeasureExistsPred82
    induction s using Finset.induction_on with
    | empty =>
      rw [convex_measure_eq_zero_lem_830, ← convex_measure_eq_zero_lem_312 (W := W) ()]
      exact convex_measure_eq_lem_5488 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    | insert a s ha ih =>
      rw [convex_measure_eq_lem_5106 flat ha fun b _ => mem b, ← ih, ← (convex_measure_eq_zero_lem_1022 (core_arithmetic_eq_of_zmod_lem_44 he (· = a) (fun _ _ h => h a rfl)
        fun _ _ h => funext fun b : s => h b fun hb => ha (hb ▸ b.2))).1]
      refine convex_measure_eq_lem_5488 (fun ω ω' h => funext fun b => ?_) fun ω ω' h => Prod.ext
        (congrFun h ⟨a, Finset.mem_insert_self a s⟩) (funext fun b => congrFun h ⟨b, Finset.mem_insert_of_mem b.2⟩)
      rcases Finset.mem_insert.1 b.2 with hb | hb
      · rw [hb]; exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨b, hb⟩
  rw [← key]
  exact convex_measure_eq_lem_5488 (fun ω ω' h => (IsConvexMeasureExistsPred82 ω ω').2 fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => funext fun a => (IsConvexMeasureExistsPred82 ω ω').1 h a a.2

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem convex_measure_eq_zero_lem_106 {Z : towerBound → Δ} {Z' : towerBound → Θ} (h : Indep Z Z') {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) :
    tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Z Z')) = tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W Z) ∧ tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W Z') = 0 := by
  have zero : ConvexMeasureConeNs14 (0 : W.M.F) := fun u _ => (convex_measure_eq_zero_lem_578 u).le
  have prod := (convex_measure_eq_lem_7626 h.symm (convex_measure_eq_lem_3042 h.2.1) zero (by simpa using convex_measure_eq_lem_3042 h.2.1) (convex_measure_eq_lem_6708 h.2.1)
    (closed_abs_eq_lem_2 Z').1.zero (convex_measure_eq_lem_6708 h.1) hy).2.1
  refine ⟨?_, by rw [convex_measure_eq_lem_500, convex_measure_eq_zero_lem_192 h.symm (convex_measure_eq_lem_3042 h.2.1) (convex_measure_eq_lem_6708 h.2.1) hy]⟩
  rw [(convex_measure_eq_zero_lem_1022 h).1, convex_measure_eq_lem_5090, convex_measure_eq_lem_500, convex_measure_eq_lem_500 y]
  simpa using prod
end ConvexMeasureNs240

section Frames
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

theorem convex_measure_iff_of_zmod_lem_2 {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    zmodZmodDef p i x = zmodZmodDef p i y ↔ ∀ k < i, zmodZmodDef_58 p k x = zmodZmodDef_58 p k y := by
  refine ⟨fun h k hk => by rw [← zmod_eq_lem_558 hk hi, h, zmod_eq_lem_558 hk hi], fun h => (bij_zmod_eq_lem_2 i).1 ?_⟩
  funext k
  simp only [zmod_eq_lem_558 k.2 hi, h k k.2]

def IsBijZmodZmodLtPred (a : σ → ZMod (p ^ n)) (E : σ → towerBound → ZMod (p ^ n)) : towerBound → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (bij_zmod_eq_lem_2 n)).symm fun i : Fin n => zmodZmodDef_18 i a E ω
theorem convex_measure_eq_of_zmod_lem_206 (a : σ → ZMod (p ^ n)) (E : σ → towerBound → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    zmodZmodDef_58 p i ∘ IsBijZmodZmodLtPred a E = zmodZmodDef_18 i a E := funext fun ω =>
  congrFun ((Equiv.ofBijective _ (bij_zmod_eq_lem_2 n)).apply_symm_apply fun i : Fin n => zmodZmodDef_18 i a E ω) ⟨i, hi⟩

def ConvexMeasureFramesNs2 (E L : σ → towerBound → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, zmodZmodDef p i (E α ω) = zmodZmodDef p i (E α ω')) ↔ ∀ α, zmodZmodDef p i (L α ω) = zmodZmodDef p i (L α ω')

variable [DecidableEq σ] {E L : σ → towerBound → ZMod (p ^ n)}
omit [Fintype σ] [DecidableEq σ] in
theorem ConvexMeasureFramesNs2.card_eq_lem_12 (h : ConvexMeasureFramesNs2 E L) (ω ω' : towerBound) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [zmod_le_lem_66, funext_iff] using h n le_rfl ω ω'
theorem ConvexMeasureFramesNs2.deriv_norm_eventually_lem (h : ConvexMeasureFramesNs2 E L) (hE : MatrixLinearNs1134 fun ω α => E α ω) : MatrixLinearNs1134 fun ω α => L α ω := hE.convex_measure_eq_lem_3554 h.card_eq_lem_12

private theorem sum_iff_of_matrix_lem {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : Matrix σ σ R} (hg : IsUnit g)
    (x y : σ → S) : (∀ α, x α = y α) ↔ ∀ α, ∑ β, φ (g α β) * x β = ∑ β, φ (g α β) * y β :=
  ⟨fun h α => by simp only [h], fun h => congrFun
    (Matrix.mulVec_injective_of_isUnit (hg.map φ.mapMatrix) (funext h))⟩

theorem convex_measure_eq_of_matrix_zmod_lem (E : σ → towerBound → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    ConvexMeasureFramesNs2 E fun α => matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E := fun i hi ω ω' => by
  simpa only [zmod_eq_lem_752 hi, matrix_linear_prop_of_mvpoly_poly_lem_16, map_sum, map_mul] using sum_iff_of_matrix_lem (ZMod.castHom (pow_dvd_pow p hi) _) hg _ _

theorem zmod_eq_lem_938 (x : ZMod (p ^ (n + 1))) :
    zmodZmodDef_58 p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  simp [zmodZmodDef_58]

theorem convex_measure_eq_of_matrix_zmod_lem_2 (E : σ → towerBound → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) :
    ConvexMeasureFramesNs2 E fun α => IsBijZmodZmodLtPred (g α) E := fun i hi ω ω' => by
  simp only [convex_measure_iff_of_zmod_lem_2 hi]
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun k => ?_
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun hk => ?_
  have dg := fun α ω => congrFun (convex_measure_eq_of_zmod_lem_206 (g α) E (hk.trans_le hi)) ω
  simp only [Function.comp_apply] at dg
  simpa only [dg, zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, zmod_eq_lem_938, Function.comp_apply] using sum_iff_of_matrix_lem _ hg _ _

theorem combinatorics_graph_lt_lem_636 (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    MatrixLinearNs1134 fun ω (a : σ × Fin n) => (zmodZmodDef_58 p a.2 ∘ E a.1) ω :=
  hE.comp (convex_measure_eq_lem_4216 ((Equiv.arrowCongr (Equiv.refl σ) (Equiv.ofBijective _ (bij_zmod_eq_lem_2 n))).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))
end Frames

end PlacedTensorLiouville.MatrixLinearNs370
