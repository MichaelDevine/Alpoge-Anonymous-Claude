module

public import Proofs.CombinatoricsGraph.MatrixLinearNs2036PolynomialRingsLe
public import Proofs.ConvexMeasure.MatrixLinearNs370FlatConvexMeasureFlatPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036 (ConvexMeasureFlatNs2 convex_measure_eq_lem_5068 convex_measure_eq_lem_4064)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036.ConvexMeasureFlatNs2
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036.ConvexMeasureFlatNs2 (map)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036.ConvexMeasureFlatNs2
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_prop_of_surj_lem_8 matrix_linear_prop_of_matrix_zmod_lem_10 convex_measure_iff_lem_316)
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

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

namespace MatrixLinearNs2036
open _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036

def IsConvexMeasureExistsPred2 (G : ConvexMeasureNs1340 W j) (c : Prop) [Decidable c] : ConvexMeasureNs1340 W (j + 1) :=
  fun L => if c then convexMeasureDef_394 G L else G.up (j + 1) L

theorem matrix_linear_mem_lem_286 (G : ConvexMeasureNs1340 W j) (g : MatrixLinearNs806 p j) (s : Finset ℕ) (d : ℕ) :
    submoduleZmodDef G g s d = core_arithmetic_prop_lem_1546 (Finset.range d) fun l => IsConvexMeasureExistsPred2 G (l ∈ s) (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) := rfl

theorem matrix_linear_eq_lem_11336 (G : ConvexMeasureNs1340 W j) {c : Prop} [Decidable c] (hc : c) : IsConvexMeasureExistsPred2 G c = convexMeasureDef_394 G :=
  funext fun _ => by simp [IsConvexMeasureExistsPred2, hc]

theorem matrix_linear_eq_lem_232 (G : ConvexMeasureNs1340 W j) {c : Prop} [Decidable c] (hc : ¬c) : IsConvexMeasureExistsPred2 G c = G.up (j + 1) :=
  funext fun _ => by simp [IsConvexMeasureExistsPred2, hc]

theorem matrix_linear_eq_lem_2208 (g : MatrixLinearNs806 p j) (l : ℕ) : MatrixLinearNs1134 (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) := submodule_zmod_eq_lem_20 (matrix_linear_ne_zero_lem_426 g l)

theorem lin_indep_zmod_eq_lem_8 (g : MatrixLinearNs806 p j) (s : Finset ℕ) : CombinatoricsGraphNs454 fun i : s => artinGaloisDef_1418 (matrix_linear_exists_lem g i) :=
  (convex_measure_iff_lem_316.1 (matrix_linear_eq_lem_5946 g (Function.Embedding.subtype (· ∈ s)))).2

theorem matrix_linear_eq_lem_2936 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → towerBound → Γ}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) : CombinatoricsGraphNs454 fun i : (Finset.univ : Finset σ) => E i := by
  obtain ⟨hloc, hpr⟩ := (convex_measure_iff_lem_316.1 hE).2
  refine ⟨fun i => hloc i, fun c => ?_⟩
  convert hpr fun α => c ⟨α, Finset.mem_univ α⟩ using 1
  · congr 1; funext ω
    exact propext ⟨fun hc α => hc ⟨α, Finset.mem_univ α⟩, fun hc i => hc i⟩
  · exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ => rfl

theorem prime_integral_eq_lem {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ]
    {E : σ → towerBound → Γ} (hE : MatrixLinearNs1134 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E a) (E b)) :=
  hE.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom _ b))
    fun ⟨u, v⟩ => ⟨Function.update (fun _ => v) a u, by simp [Function.update_of_ne hab.symm]⟩)

theorem matrix_linear_eq_lem_8256 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → towerBound → Γ}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    MatrixLinearNs1134 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  let F : (σ → Γ) → (σ → Γ) := fun v => Function.update v a (φ v)
  have hF : Function.Injective F := fun v w hvw => by
    have coeff_ne_zero_of_val_lem : ∀ i, i ≠ a → v i = w i := fun i hi => by
      simpa [F, Function.update_of_ne hi] using congrFun hvw i
    funext i
    by_cases hi : i = a
    · subst hi; exact hφ v w coeff_ne_zero_of_val_lem (by simpa [F] using congrFun hvw i)
    · exact coeff_ne_zero_of_val_lem i hi
  convert hE.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective F (Finite.injective_iff_bijective.1 hF)))
    using 2 with ω
  funext α; by_cases hα : α = a <;> simp [F, hα]

private theorem witt_subspace_le_of_ideal_lem_4 {Γ : Type} [Fintype Γ] [CommRing Γ] {x y : (towerBound → Γ) → W.M.F} (hxy : Le x y)
    {L L' : towerBound → Γ} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) (k : ℕ) :
    CoreArithmeticNs3666.box (x fun ω => L ω + k * L' ω) (y L') = CoreArithmeticNs3666.box (x L) (y L') := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => L ω + k * L' ω) L') := hL.comp (convex_measure_eq_lem_4216
      (⟨fun v : Γ × Γ => (v.1 + k * v.2, v.2), fun v : Γ × Γ => (v.1 - k * v.2, v.2),
        fun v => by simp, fun v => by simp⟩ : Γ × Γ ≃ Γ × Γ))
    rw [← ih, ← hxy _ _ hu]
    congr 2; funext ω; push_cast; ring

theorem sum_mem_lem_1086 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) :
    sum_eq_lem_32 q ι (∑ β, c β • a β) = matrix_linear_prop_of_mvpoly_poly_lem_16 c fun β => sum_eq_lem_32 q ι (a β) := by
  funext ω
  simp only [sum_eq_lem_32, matrix_linear_prop_of_mvpoly_poly_lem_16]
  rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by simp [mul_assoc]

theorem matrix_linear_eq_of_matrix_lem_90 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R)
    (E : σ → towerBound → R) (a : σ) (r : σ → R) :
    (fun α => matrix_linear_prop_of_mvpoly_poly_lem_16 (M.updateRow a r α) E) = Function.update (fun α => matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) E) a (matrix_linear_prop_of_mvpoly_poly_lem_16 r E) := by
  funext α; by_cases hα : α = a <;> simp [hα]

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : towerBound → ZMod (p ^ (j + 1))}

include h hG

theorem zmod_eq_lem_508 : ConvexMeasureStruct116 (IsConvexMeasureExistsPred2 G c) :=
  if hc : c then matrix_linear_eq_lem_11336 G hc ▸ hG.convex_measure_eq_lem_4822 h else matrix_linear_eq_lem_232 G hc ▸ (hG.zmod_lt_lem_36 h (Nat.le_succ j)).1

theorem matrix_linear_eq_of_zmod_lem_140 (β : (ZMod (p ^ (j + 1)))ˣ) (hL : MatrixLinearNs1134 L) :
    IsConvexMeasureExistsPred2 G c (fun ω => β * L ω) = IsConvexMeasureExistsPred2 G c L :=
  if hc : c then matrix_linear_eq_lem_11336 G hc ▸ hG.convex_measure_eq_of_zmod_lem_456 h β hL
  else matrix_linear_eq_lem_232 G hc ▸ (hG.zmod_lt_lem_36 h (Nat.le_succ j)).2.2.2.1 β L hL

theorem tot_deg_le_lem_52 (hc : c → c') : Le (IsConvexMeasureExistsPred2 G c) (IsConvexMeasureExistsPred2 G c') := by
  by_cases h1 : c
  · rw [matrix_linear_eq_lem_11336 G h1, matrix_linear_eq_lem_11336 G (hc h1)]; exact hG.convex_measure_eq_lem_6112 h
  · rw [matrix_linear_eq_lem_232 G h1]
    by_cases h2 : c'
    · rw [matrix_linear_eq_lem_11336 G h2]; exact hG.val_fld_1738
    · rw [matrix_linear_eq_lem_232 G h2]; exact (hG.zmod_lt_lem_36 h (Nat.le_succ j)).2.1

theorem matrix_linear_eq_lem_412 : Le (IsConvexMeasureExistsPred2 G c) (IsMvpolyPolyIdealEqZeroPred12 W) :=
  if hc : c then matrix_linear_eq_lem_11336 G hc ▸ hG.zmod_eq_lem_384 h else matrix_linear_eq_lem_232 G hc ▸ (hG.zmod_lt_lem_36 h (Nat.le_succ j)).2.2.1

theorem matrix_linear_eq_lem_2006 (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    IsConvexMeasureExistsPred2 G c (fun ω => L ω + p * L' ω) ⊞₂ IsConvexMeasureExistsPred2 G c' L' = IsConvexMeasureExistsPred2 G c L ⊞₂ IsConvexMeasureExistsPred2 G c' L' := by
  by_cases hc : c
  · by_cases hd : c'
    · exact witt_subspace_le_of_ideal_lem_4 (tot_deg_le_lem_52 h hG (fun _ => hd)) hL p
    · rw [matrix_linear_eq_lem_11336 G hc, matrix_linear_eq_lem_232 G hd]; exact hG.convex_measure_eq_of_zmod_lem_124 h hL
  · exact witt_subspace_le_of_ideal_lem_4 (tot_deg_le_lem_52 h hG (fun e => absurd e hc)) hL p

theorem artin_galois_mem_lem_414 (hL : MatrixLinearNs1134 L) : ConvexMeasureConeNs14 (IsConvexMeasureExistsPred2 G c L) ∧ ConvexMeasureConeNs2 L (IsConvexMeasureExistsPred2 G c L) :=
  ⟨(zmod_eq_lem_508 h hG).coreArithmeticDef_824 L hL, fun g hg => by rw [(zmod_eq_lem_508 h hG).eqv g L hL, hg]⟩

theorem matrix_linear_mem_of_zmod_lem {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 fun ω α => E α ω) {a b : σ} (hab : a ≠ b)
    (m : ZMod (p ^ (j + 1)))
    (e : IsConvexMeasureExistsPred2 G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ IsConvexMeasureExistsPred2 G (b ∈ s) (E b) =
      IsConvexMeasureExistsPred2 G (a ∈ s) (E a) ⊞₂ IsConvexMeasureExistsPred2 G (b ∈ s) (E b))
    {E' : σ → towerBound → ZMod (p ^ (j + 1))}
    (h_exp_le_hyp_114 : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    MatrixLinearNs1134 (fun ω α => E' α ω) ∧
      core_arithmetic_prop_lem_1546 Finset.univ (fun α => IsConvexMeasureExistsPred2 G (α ∈ s) (E' α)) =
        core_arithmetic_prop_lem_1546 Finset.univ fun α => IsConvexMeasureExistsPred2 G (α ∈ s) (E α) := by
  have hU : MatrixLinearNs1134 (fun ω α => E' α ω) := h_exp_le_hyp_114 ▸ matrix_linear_eq_lem_8256 hE a (fun v => v a + m * v b)
    fun v w coeff_ne_zero_of_val_lem hvw => add_right_cancel (coeff_ne_zero_of_val_lem b hab.symm ▸ hvw)
  refine ⟨hU, ?_⟩
  have fl : ∀ {F : σ → towerBound → _}, (MatrixLinearNs1134 fun ω α => F α ω) →
      ConvexMeasureFlatNs2 Finset.univ fun α => IsConvexMeasureExistsPred2 G (α ∈ s) (F α) := fun hF =>
    convex_measure_eq_lem_4064 (matrix_linear_eq_lem_2936 hF) fun i _ => artin_galois_mem_lem_414 h hG ((convex_measure_iff_lem_316.1 hF).1 i)
  rw [(fl hU).convex_measure_eq_lem_3348 (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (fl hE).convex_measure_eq_lem_3348 (Finset.mem_univ a) (Finset.mem_univ b) hab]
  subst h_exp_le_hyp_114
  simp only [Function.update_self, Function.update_of_ne hab.symm]
  rw [e]; congr 1
  exact convex_measure_eq_lem_5068 fun i hi => by simp at hi; simp [Function.update_of_ne hi.2]

theorem matrix_linear_mem_of_matrix_zmod_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, zmodZmodDef_58 p 0 (M a b) = 0) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun α => IsConvexMeasureExistsPred2 G (α ∈ s) (matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) E)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => IsConvexMeasureExistsPred2 G (α ∈ s) (E α) := by
  have polynomial_rings_eq_lem_3152 : ∀ a b, matrix_linear_prop_of_mvpoly_poly_lem_16 (a + b) E = fun ω => matrix_linear_prop_of_mvpoly_poly_lem_16 a E ω + matrix_linear_prop_of_mvpoly_poly_lem_16 b E ω :=
    fun a b => funext fun ω => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, add_mul, Finset.sum_add_distrib]
  have matrix_linear_eq_lem_4900 : ∀ t (a : σ → _), matrix_linear_prop_of_mvpoly_poly_lem_16 (t • a) E = fun ω => t * matrix_linear_prop_of_mvpoly_poly_lem_16 a E ω :=
    fun t a => funext fun ω => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.mul_sum, mul_assoc]
  have pre : ∀ (g : Matrix σ σ _) l r (φ : (σ → _) → _)
      (hφ : ∀ v w, (∀ i ≠ l, v i = w i) → φ v = φ w → v l = w l)
      (hw : ∀ ω, φ (fun β => matrix_linear_prop_of_mvpoly_poly_lem_16 (g.updateRow l r β) E ω) = matrix_linear_prop_of_mvpoly_poly_lem_16 (g l) E ω),
      (MatrixLinearNs1134 fun ω α => matrix_linear_prop_of_mvpoly_poly_lem_16 (g.updateRow l r α) E ω) → MatrixLinearNs1134 fun ω α => matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E ω := by
    intro g l r φ hφ hw hn
    convert matrix_linear_eq_lem_8256 hn l φ hφ using 2 with ω
    funext α; by_cases hα : α = l <;> simp [hα, hw, Matrix.updateRow_ne]
  have val_fld_5000 : MatrixLinearNs1134 fun ω α => matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) E ω := by
    convert hE.comp (convex_measure_eq_lem_4216 (Matrix.toLinearEquiv' M hM.invertible).toEquiv) using 1
    rfl
  refine matrix_linear_prop_of_matrix_zmod_lem_10 s (fun g => (MatrixLinearNs1134 fun ω α => matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E ω) →
      core_arithmetic_prop_lem_1546 Finset.univ (fun α => IsConvexMeasureExistsPred2 G (α ∈ s) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)) =
        core_arithmetic_prop_lem_1546 Finset.univ fun α => IsConvexMeasureExistsPred2 G (α ∈ s) (E α))
    (fun _ => convex_measure_eq_lem_5068 fun α _ => by
      rw [show matrix_linear_prop_of_mvpoly_poly_lem_16 ((1 : Matrix σ σ _) α) E = E α from
        funext fun ω => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply]])
    ?_ ?_ ?_ M hM hs val_fld_5000
  · intro g l β ih hn
    have hp : MatrixLinearNs1134 fun ω α => matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E ω :=
      pre g l _ (fun v => ↑β⁻¹ * v l)
        (fun v w _ hvw => (Units.mul_right_inj β⁻¹).1 hvw) (fun ω => by simp [matrix_linear_eq_lem_4900]) hn
    rw [← ih hp]
    refine convex_measure_eq_lem_5068 fun α _ => ?_
    by_cases hα : α = l
    · subst hα; rw [Matrix.updateRow_self, matrix_linear_eq_lem_4900]; exact matrix_linear_eq_of_zmod_lem_140 h hG β ((convex_measure_iff_lem_316.1 hp).1 α)
    · rw [Matrix.updateRow_ne hα]
  · intro g l l' hll' h_mem_hyp_1784 ih hn
    have hp : MatrixLinearNs1134 fun ω α => matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E ω :=
      pre g l _ (fun v => v l - v l') (fun v w core_arithmetic_eq_lem_15176 hvw => sub_left_inj.1 (core_arithmetic_eq_lem_15176 l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, polynomial_rings_eq_lem_3152]) hn
    rw [← ih hp]
    refine (matrix_linear_mem_of_zmod_lem h hG s hp hll' 1 ?_ ?_).2
    · have hle := tot_deg_le_lem_52 h hG (G := G) (c := l ∈ s) (c' := l' ∈ s) (by tauto)
      simpa using hle _ _ (prime_integral_eq_lem hp hll')
    · funext α; by_cases hα : α = l <;> simp [hα, polynomial_rings_eq_lem_3152, Matrix.updateRow_ne]
  · intro g l l' hll' ih hn
    have hp : MatrixLinearNs1134 fun ω α => matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E ω :=
      pre g l _ (fun v => v l - p * v l')
        (fun v w core_arithmetic_eq_lem_15176 hvw => sub_left_inj.1 (core_arithmetic_eq_lem_15176 l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, polynomial_rings_eq_lem_3152, matrix_linear_eq_lem_4900]) hn
    rw [← ih hp]
    refine (matrix_linear_mem_of_zmod_lem h hG s hp hll' p (matrix_linear_eq_lem_2006 h hG (prime_integral_eq_lem hp hll')) ?_).2
    funext α; by_cases hα : α = l <;> simp [hα, polynomial_rings_eq_lem_3152, matrix_linear_eq_lem_4900, Matrix.updateRow_ne]

theorem matrix_linear_eq_lem_14068 (g : MatrixLinearNs806 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    ConvexMeasureFlatNs2 s fun l => IsConvexMeasureExistsPred2 G (c l) (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) :=
  convex_measure_eq_lem_4064 (lin_indep_zmod_eq_lem_8 g s) fun i _ => artin_galois_mem_lem_414 h hG (matrix_linear_eq_lem_2208 g i)

theorem matrix_linear_mem_lem_100 (g : MatrixLinearNs806 p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    submoduleZmodDef G g s d = core_arithmetic_prop_lem_1546 Finset.univ fun α : Fin d => IsConvexMeasureExistsPred2 G ((π α : ℕ) ∈ s) (artinGaloisDef_1418 (matrix_linear_exists_lem g (π α))) := by
  have hfl : ConvexMeasureFlatNs2 Finset.univ fun α : Fin d => IsConvexMeasureExistsPred2 G ((α : ℕ) ∈ s) (artinGaloisDef_1418 (matrix_linear_exists_lem g α)) :=
    convex_measure_eq_lem_4064 (matrix_linear_eq_lem_2936 (matrix_linear_eq_lem_5946 g Fin.valEmbedding)) fun i _ => artin_galois_mem_lem_414 h hG (matrix_linear_eq_lem_2208 g i)
  have hr : Finset.range d = (Finset.univ : Finset (Fin d)).map Fin.valEmbedding := by ext; simp
  rw [matrix_linear_mem_lem_286, hr, ConvexMeasureFlatNs2.map _ (matrix_linear_eq_lem_14068 h hG g _ (· ∈ s))]
  have e := ConvexMeasureFlatNs2.map (s := Finset.univ)
    (u := fun α : Fin d => IsConvexMeasureExistsPred2 G ((α : ℕ) ∈ s) (artinGaloisDef_1418 (matrix_linear_exists_lem g α)))
    π.toEmbedding (by rw [Finset.map_univ_equiv]; exact hfl)
  rwa [Finset.map_univ_equiv] at e

theorem matrix_linear_eq_of_submodule_zmod_lem_2 {g g' : MatrixLinearNs806 p j} {s s' : Finset ℕ} {d : ℕ} {ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)}
    (ha : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) (ha' : CombinatoricsGraphNs42 g' s' d ComplexAnalyticNs18) : submoduleZmodDef G g' s' d = submoduleZmodDef G g s d := by
  obtain ⟨π, M, hM, hπ, hb, hfr⟩ := matrix_exists_lem_84 ha ha'
  have hU := matrix_linear_eq_lem_5946 g (Fin.valEmbedding (n := d))
  rw [matrix_linear_mem_lem_100 h hG g' s' π, matrix_linear_mem_lem_100 h hG g s (Equiv.refl _)]
  have key := matrix_linear_mem_of_matrix_zmod_lem_2 h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) hU hM
    (fun a ha b hb' => hb a b (Finset.mem_filter.1 ha).2
      fun h' => hb' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
  refine (convex_measure_eq_lem_5068 fun α _ => ?_).trans (key.trans (convex_measure_eq_lem_5068 fun α _ => ?_))
  · rw [hfr α]; simp only [artinGaloisDef_1418, sum_mem_lem_1086]; simp [IsConvexMeasureExistsPred2, hπ α]
  · simp [IsConvexMeasureExistsPred2]; congr

end MatrixLinearNs2036

open MatrixLinearNs2036

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {d : ℕ}

include h hG

theorem matrix_linear_exists_lem_874 {g : MatrixLinearNs806 p j} {s} (ha : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) : zmodZmodDef_114 G ComplexAnalyticNs18 d = submoduleZmodDef G g s d := by
  rw [zmodZmodDef_114, dite_cond_eq_true (eq_true ⟨(g, s), ha⟩)]
  exact MatrixLinearNs2036.matrix_linear_eq_of_submodule_zmod_lem_2 h hG ha
    (Exists.choose_spec (p := fun subsetLogPrice : MatrixLinearNs806 p j × Finset ℕ => CombinatoricsGraphNs42 subsetLogPrice.1 subsetLogPrice.2 d ComplexAnalyticNs18) ⟨(g, s), ha⟩)

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
