module

public import Proofs.CombinatoricsGraph.MatrixLinearNs370PolynomialRingsLe
public import Proofs.ConvexMeasure.MatrixLinearNs370FlatConvexMeasureFlat

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

namespace MatrixLinearNs2036
def IsConvexMeasureExistsPred2 (G : ConvexMeasureNs1340 W j) (c : Prop) [Decidable c] : ConvexMeasureNs1340 W (j + 1) := fun L => if c then convexMeasureDef_394 G L else G.up (j + 1) L
theorem matrix_linear_mem_lem_286 (G : ConvexMeasureNs1340 W j) (g : MatrixLinearNs806 p j) (s : Finset ℕ) (d : ℕ) :
    submoduleZmodDef G g s d = core_arithmetic_prop_lem_1546 (Finset.range d) fun l => IsConvexMeasureExistsPred2 G (l ∈ s) (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) := rfl
theorem matrix_linear_eq_lem_11336 (G : ConvexMeasureNs1340 W j) {c : Prop} [Decidable c] (hc : c) : IsConvexMeasureExistsPred2 G c = convexMeasureDef_394 G := funext fun _ => ite_eq_left hc
theorem matrix_linear_eq_lem_232 (G : ConvexMeasureNs1340 W j) {c : Prop} [Decidable c] (hc : ¬c) : IsConvexMeasureExistsPred2 G c = G.up (j + 1) :=
  funext fun _ => ite_eq_right hc

theorem matrix_linear_eq_lem_2208 (g : MatrixLinearNs806 p j) (l : ℕ) : MatrixLinearNs1134 (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) := submodule_zmod_eq_lem_20 (matrix_linear_ne_zero_lem_426 g l)
theorem lin_indep_zmod_eq_lem_8 (g : MatrixLinearNs806 p j) (s : Finset ℕ) : CombinatoricsGraphNs454 fun i : s => artinGaloisDef_1418 (matrix_linear_exists_lem g i) :=
  (convex_measure_iff_lem_316.1 (matrix_linear_eq_lem_5946 g (Function.Embedding.subtype (· ∈ s)))).2
theorem matrix_linear_eq_lem_2936 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → towerBound → Γ}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) : CombinatoricsGraphNs454 fun i : (Finset.univ : Finset σ) => E i :=
  (convex_measure_iff_lem_316.1 (hE.comp (convex_measure_eq_lem_4216 (Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    (Equiv.refl Γ))))).2
theorem prime_integral_eq_lem {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ] {E : σ → towerBound → Γ}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E a) (E b)) :=
  hE.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom (fun _ => Γ) b))
    fun x => ⟨Function.update (fun _ => x.2) a x.1, by simp [hab.symm]⟩)
theorem matrix_linear_eq_lem_8256 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → towerBound → Γ}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    MatrixLinearNs1134 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj))) using 3 with ω α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

theorem sum_mem_lem_1086 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q) (a : σ → ℕ →₀ ZMod q) :
    sum_eq_lem_32 q ι (∑ β, c β • a β) = matrix_linear_prop_of_mvpoly_poly_lem_16 c fun β => sum_eq_lem_32 q ι (a β) := by
  classical
  funext ω
  rw [matrix_linear_prop_of_mvpoly_poly_lem_16]
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simp [sum_eq_lem_32]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, zmod_eq_lem_1160, norm_eq_lem_112, ← ih]
theorem matrix_linear_eq_of_matrix_lem_90 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R) (E : σ → towerBound → R)
    (a : σ) (r : σ → R) :
    (fun α => matrix_linear_prop_of_mvpoly_poly_lem_16 (M.updateRow a r α) E) = Function.update (fun α => matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) E) a (matrix_linear_prop_of_mvpoly_poly_lem_16 r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : towerBound → ZMod (p ^ (j + 1))}
include h hG
theorem zmod_eq_lem_508 : ConvexMeasureStruct116 (IsConvexMeasureExistsPred2 G c) := by
  by_cases hc : c
  exacts [matrix_linear_eq_lem_11336 G hc ▸ hG.convex_measure_eq_lem_4822 h, matrix_linear_eq_lem_232 G hc ▸ (hG.zmod_lt_lem_36 h j.le_succ).1]
theorem matrix_linear_eq_of_zmod_lem_140 (β : (ZMod (p ^ (j + 1)))ˣ) (hL : MatrixLinearNs1134 L) : IsConvexMeasureExistsPred2 G c (fun ω => β * L ω) = IsConvexMeasureExistsPred2 G c L := by
  by_cases hc : c
  exacts [matrix_linear_eq_lem_11336 G hc ▸ hG.convex_measure_eq_of_zmod_lem_456 h β hL, matrix_linear_eq_lem_232 G hc ▸ (hG.zmod_lt_lem_36 h j.le_succ).2.2.2.1 β L hL]
theorem tot_deg_le_lem_52 (hc : c → c') : Le (IsConvexMeasureExistsPred2 G c) (IsConvexMeasureExistsPred2 G c') := by
  by_cases h₁ : c
  · rw [matrix_linear_eq_lem_11336 G h₁, matrix_linear_eq_lem_11336 G (hc h₁)]
    exact hG.convex_measure_eq_lem_6112 h
  by_cases h₂ : c'
  · rw [matrix_linear_eq_lem_232 G h₁, matrix_linear_eq_lem_11336 G h₂]
    exact hG.val_fld_1738
  · rw [matrix_linear_eq_lem_232 G h₁, matrix_linear_eq_lem_232 G h₂]
    exact (hG.zmod_lt_lem_36 h j.le_succ).2.1
theorem matrix_linear_eq_lem_412 : Le (IsConvexMeasureExistsPred2 G c) (IsMvpolyPolyIdealEqZeroPred12 W) := by
  by_cases hc : c
  exacts [matrix_linear_eq_lem_11336 G hc ▸ hG.zmod_eq_lem_384 h, matrix_linear_eq_lem_232 G hc ▸ (hG.zmod_lt_lem_36 h j.le_succ).2.2.1]
theorem matrix_linear_eq_lem_2006 (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    IsConvexMeasureExistsPred2 G c (fun ω => L ω + p * L' ω) ⊞₂ IsConvexMeasureExistsPred2 G c' L' = IsConvexMeasureExistsPred2 G c L ⊞₂ IsConvexMeasureExistsPred2 G c' L' := by
  by_cases hc : c → c'
  · simpa only [nsmul_eq_mul] using (tot_deg_le_lem_52 h hG hc).polynomial_rings_eq_zero_lem_4 (zmod_eq_lem_508 h hG).eqv (zmod_eq_lem_508 h hG).eqv p hL
  · rw [matrix_linear_eq_lem_11336 G (Classical.not_imp.1 hc).1, matrix_linear_eq_lem_232 G (Classical.not_imp.1 hc).2]
    exact hG.convex_measure_eq_of_zmod_lem_124 h hL
theorem artin_galois_mem_lem_414 (hL : MatrixLinearNs1134 L) : ConvexMeasureConeNs14 (IsConvexMeasureExistsPred2 G c L) ∧ ConvexMeasureConeNs2 L (IsConvexMeasureExistsPred2 G c L) := ⟨(zmod_eq_lem_508 h hG).coreArithmeticDef_824 L hL, (zmod_eq_lem_508 h hG).eqv.polynomial_rings_exists_lem hL⟩

theorem matrix_linear_mem_of_zmod_lem {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → towerBound → ZMod (p ^ (j + 1))}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) (m : ZMod (p ^ (j + 1)))
    (e : IsConvexMeasureExistsPred2 G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ IsConvexMeasureExistsPred2 G (b ∈ s) (E b) = IsConvexMeasureExistsPred2 G (a ∈ s) (E a) ⊞₂ IsConvexMeasureExistsPred2 G (b ∈ s) (E b))
    {E' : σ → towerBound → ZMod (p ^ (j + 1))} (h_exp_le_hyp_114 : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    MatrixLinearNs1134 (fun ω α => E' α ω) ∧
      core_arithmetic_prop_lem_1546 Finset.univ (fun α => IsConvexMeasureExistsPred2 G (α ∈ s) (E' α)) = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsConvexMeasureExistsPred2 G (α ∈ s) (E α) := by
  have u : MatrixLinearNs1134 fun ω α => E' α ω :=
    h_exp_le_hyp_114 ▸ matrix_linear_eq_lem_8256 hE a (fun v => v a + m * v b) fun v w off e => by simpa [off b hab.symm] using e
  have flat : ∀ {E : σ → towerBound → ZMod (p ^ (j + 1))}, MatrixLinearNs1134 (fun ω α => E α ω) →
      ConvexMeasureFlatNs2 Finset.univ fun α => IsConvexMeasureExistsPred2 G (α ∈ s) (E α) := fun hE =>
    convex_measure_eq_lem_4064 (matrix_linear_eq_lem_2936 hE) fun α _ => artin_galois_mem_lem_414 h hG ((convex_measure_iff_lem_316.1 hE).1 α)
  refine ⟨u, ?_⟩
  rw [(flat u).convex_measure_eq_lem_3348 (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (flat hE).convex_measure_eq_lem_3348 (Finset.mem_univ a) (Finset.mem_univ b) hab, h_exp_le_hyp_114, Function.update_self,
    Function.update_of_ne hab.symm, e]
  refine congrArg _ (convex_measure_eq_lem_5068 fun α hα => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]

theorem matrix_linear_mem_of_matrix_zmod_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → towerBound → ZMod (p ^ (j + 1))}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, zmodZmodDef_58 p 0 (M a b) = 0) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun α => IsConvexMeasureExistsPred2 G (α ∈ s) (matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) E)) = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsConvexMeasureExistsPred2 G (α ∈ s) (E α) := by
  refine (matrix_linear_prop_of_matrix_zmod_lem_10 s (fun M => MatrixLinearNs1134 (fun ω α => matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) E ω) ∧
    core_arithmetic_prop_lem_1546 Finset.univ (fun α => IsConvexMeasureExistsPred2 G (α ∈ s) (matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) E)) = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsConvexMeasureExistsPred2 G (α ∈ s) (E α))
    ?_ ?_ ?_ ?_ M hM hs).2
  · have one : ∀ α, matrix_linear_prop_of_mvpoly_poly_lem_16 ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α => by
      funext ω
      simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply]
    simpa only [one] using ⟨hE, trivial⟩
  · rintro M a β ⟨u, e⟩
    have row : matrix_linear_prop_of_mvpoly_poly_lem_16 ((β : ZMod (p ^ (j + 1))) • M a) E = fun ω => β * matrix_linear_prop_of_mvpoly_poly_lem_16 (M a) E ω := by
      funext ω
      simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.mul_sum, mul_assoc]
    have matrix_eq_lem_724 := matrix_linear_eq_of_matrix_lem_90 M E a ((β : ZMod (p ^ (j + 1))) • M a)
    rw [row] at matrix_eq_lem_724
    refine ⟨?_, Eq.trans (convex_measure_eq_lem_5068 fun α _ => ?_) e⟩
    · simpa only [← matrix_eq_lem_724] using matrix_linear_eq_lem_8256 u a (fun v => β * v a) fun v w _ e => by simpa using e
    · rw [congrFun matrix_eq_lem_724 α]
      rcases eq_or_ne α a with rfl | hα
      · rw [Function.update_self, matrix_linear_eq_of_zmod_lem_140 h hG β ((convex_measure_iff_lem_316.1 u).1 α)]
      · rw [Function.update_of_ne hα]
  · rintro M a b hab hs ⟨u, e⟩
    have := matrix_linear_mem_of_zmod_lem h hG s u hab 1 (by simpa only [one_mul] using tot_deg_le_lem_52 h hG (by tauto) _ _ (prime_integral_eq_lem u hab))
      ((matrix_linear_eq_of_matrix_lem_90 M E a (M a + M b)).trans (congrArg _ (by
        funext ω
        simp [matrix_linear_prop_of_mvpoly_poly_lem_16, add_mul, Finset.sum_add_distrib])))
    exact ⟨this.1, this.2.trans e⟩
  · rintro M a b hab ⟨u, e⟩
    have := matrix_linear_mem_of_zmod_lem h hG s u hab p (matrix_linear_eq_lem_2006 h hG (prime_integral_eq_lem u hab))
      ((matrix_linear_eq_of_matrix_lem_90 M E a (M a + (p : ZMod (p ^ (j + 1))) • M b)).trans (congrArg _ (by
        funext ω
        simp [matrix_linear_prop_of_mvpoly_poly_lem_16, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])))
    exact ⟨this.1, this.2.trans e⟩

theorem matrix_linear_eq_lem_14068 (g : MatrixLinearNs806 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    ConvexMeasureFlatNs2 s fun l => IsConvexMeasureExistsPred2 G (c l) (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) :=
  convex_measure_eq_lem_4064 (Z := fun l => artinGaloisDef_1418 (matrix_linear_exists_lem g l)) (lin_indep_zmod_eq_lem_8 g s) fun l _ => artin_galois_mem_lem_414 h hG (matrix_linear_eq_lem_2208 g l)

theorem matrix_linear_mem_lem_100 (g : MatrixLinearNs806 p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    submoduleZmodDef G g s d = core_arithmetic_prop_lem_1546 Finset.univ fun α : Fin d => IsConvexMeasureExistsPred2 G ((π α : ℕ) ∈ s) (artinGaloisDef_1418 (matrix_linear_exists_lem g (π α))) := by
  have e : Finset.univ.map (π.toEmbedding.trans Fin.valEmbedding) = Finset.range d := by
    rw [← Finset.map_map, Finset.map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [matrix_linear_mem_lem_286, ← e]
  exact ConvexMeasureFlatNs2.map _ (matrix_linear_eq_lem_14068 h hG g _ _)

theorem matrix_linear_eq_of_submodule_zmod_lem_2 {g g' : MatrixLinearNs806 p j} {s s' : Finset ℕ} {d : ℕ} {ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)}
    (ha : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) (ha' : CombinatoricsGraphNs42 g' s' d ComplexAnalyticNs18) : submoduleZmodDef G g' s' d = submoduleZmodDef G g s d := by
  obtain ⟨π, M, hM, hπ, hs, row⟩ := matrix_exists_lem_84 ha ha'
  have := matrix_linear_mem_of_matrix_zmod_lem_2 h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) (matrix_linear_eq_lem_5946 g Fin.valEmbedding) hM
    fun a ha b hb => hs a b (by simpa using ha) (by simpa using hb)
  rw [matrix_linear_mem_lem_100 h hG g' s' π, matrix_linear_mem_lem_100 h hG g s 1]
  refine (convex_measure_eq_lem_5068 fun α _ => ?_).trans (this.trans (convex_measure_eq_lem_5068 fun α _ => ?_))
  · simp only [IsConvexMeasureExistsPred2, hπ, row, artinGaloisDef_1418, sum_mem_lem_1086, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  · exact if_congr (by simp) rfl rfl
end MatrixLinearNs2036
open MatrixLinearNs2036

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {d : ℕ}
include h hG
theorem matrix_linear_exists_lem_874 {g : MatrixLinearNs806 p j} {s} (ha : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) : zmodZmodDef_114 G ComplexAnalyticNs18 d = submoduleZmodDef G g s d := by
  have ex : ∃ subsetLogPrice : MatrixLinearNs806 p j × Finset ℕ, CombinatoricsGraphNs42 subsetLogPrice.1 subsetLogPrice.2 d ComplexAnalyticNs18 := ⟨(g, s), ha⟩
  rw [zmodZmodDef_114, dite_eq_left ex]
  exact matrix_linear_eq_of_submodule_zmod_lem_2 h hG ha ex.choose_spec

end PlacedTensorLiouville.MatrixLinearNs370
