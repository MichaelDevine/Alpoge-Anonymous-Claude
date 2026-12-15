module
public import Proofs.ConvexMeasure.MatrixLinearNs370SplitSumExists22Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370CoeffSum16Part2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570

section General
variable {k : Type} [Field k] [DecidableEq k]

theorem matrix_linear_eq_of_coprime_lem_18 (γ : GL (Fin 2) k) {N : Finset (OnePoint k)} (hN : ∀ v ∈ N, γ • v ∈ N)
    (hγ : ∀ v ∈ N, γ • γ • v = v) {a : ℕ} (ha : Even a) {f g : k[X]} (h : IsCoprime f g)
    (hpos : 0 < convexMeasureDef_200 (fun _ => a) N f g) (s : OnePoint k) : γ • coeffDef_78 f g (γ • s) = coeffDef_78 f g s := by
  obtain ⟨hB, matrix_linear_eq_of_cont_lem_18, core_arithmetic_le_lem_4344⟩ := coprime_eq_lem_6 γ (fun _ => a) N id (γ • ·) h
  obtain ⟨hF, diffOnDiffProdDef, zmodDef_286⟩ := coprime_eq_lem_26 γ (fun _ => a) N id (γ • ·) hB
  have back : sumDef_72 (fun _ => a) N (fun v => γ • id v) (γ • ·) f g = convexMeasureDef_200 (fun _ => a) N f g := by
    unfold convexMeasureDef_200 sumDef_72
    congr 1
    exact Finset.sum_nbij' (γ • ·) (γ • ·) hN hN hγ hγ fun _ _ => rfl
  have key : ∀ {F G : k[X]}, sumDef_72 (fun _ => a) N id (fun v => γ • γ • v) F G = convexMeasureDef_200 (fun _ => a) N F G :=
    fun {F G} => by
      unfold convexMeasureDef_200 sumDef_72
      congr 1
      exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by simp only [id, hγ v core_arithmetic_eq_lem_15176]
  have pos := hpos
  rw [← back, ← matrix_linear_eq_of_cont_lem_18, ← diffOnDiffProdDef, key] at pos
  rw [congrFun (convex_measure_eq_of_coprime_lem_2 h hF (convex_measure_eq_of_coprime_lem (fun _ => ha) h hF hpos pos)) s, zmodDef_286, core_arithmetic_le_lem_4344]

def matrixDetDef (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of]
    intro h
    exact h2 (mul_self_eq_zero.1 (by linear_combination -h)))

omit [DecidableEq k] in
private theorem matrix_ne_zero_lem_52 (h2 : (2 : k) ≠ 0) : (matrixDetDef h2 : Matrix (Fin 2) (Fin 2) k) = !![4, -12; 1, -4] :=
  rfl

theorem matrix_linear_eq_lem_9286 (h2 : (2 : k) ≠ 0) {s t : k} (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    matrixDetDef h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := by rwa [← sub_eq_add_neg, sub_ne_zero]
  simp [OnePoint.smul_some_eq_ite, matrix_ne_zero_lem_52, hs']
  rw [div_eq_iff hs']
  linear_combination e

theorem matrix_linear_eq_lem_6672 (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : matrixDetDef h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty => simp [matrix_ne_zero_lem_52, OnePoint.smul_infty_eq_ite] at hs
  | coe x =>
    have hx : x + -4 ≠ 0 := fun hx => by simp [matrix_ne_zero_lem_52, OnePoint.smul_some_eq_ite, hx] at hs
    simp [matrix_ne_zero_lem_52, OnePoint.smul_some_eq_ite, hx] at hs
    have e := (div_eq_iff hx).1 hs
    have : (x - 6) * (x - 2) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by rw [sub_eq_zero.1 h])
    · exact .inr (by rw [sub_eq_zero.1 h])

theorem matrix_linear_ne_zero_lem_820 (h2 : (2 : k) ≠ 0) : matrixDetDef h2 • ((0 : k) : OnePoint k) = (3 : k) :=
  matrix_linear_eq_lem_9286 h2 (fun h => h2 (mul_self_eq_zero.1 (by linear_combination -h))) (by ring)

theorem matrix_linear_eq_lem_10574 (h2 : (2 : k) ≠ 0) : matrixDetDef h2 • ((3 : k) : OnePoint k) = (0 : k) :=
  matrix_linear_eq_lem_9286 h2 (fun h => h2 (by linear_combination -2 * h)) (by ring)

theorem matrix_linear_ne_zero_lem_340 (h2 : (2 : k) ≠ 0) : matrixDetDef h2 • ((2 : k) : OnePoint k) = (2 : k) :=
  matrix_linear_eq_lem_9286 h2 (fun h => h2 (by linear_combination -h)) (by ring)

theorem prime_zmod_iff_lem (h2 : (2 : k) ≠ 0) : matrixDetDef h2 • ((6 : k) : OnePoint k) = (6 : k) :=
  matrix_linear_eq_lem_9286 h2 (fun h => h2 (by linear_combination h)) (by ring)
end General

variable {p : ℕ} [Fact p.Prime]

theorem zmod_iff_lem_30 {v : OnePoint (ZMod p)} :
    v ∈ zmodDef_28 p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  show v ∈ ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩ ↔ _
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩

theorem zmod_ne_zero_lem_138 (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h')
  omega

theorem zmod_eq_of_coprime_lem_10 (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < convexMeasureDef_200 (fun _ => a) (zmodDef_28 p) f g) :
    coeffDef_78 f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      coeffDef_78 f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 := zmod_ne_zero_lem_138 hp
  have hN : ∀ v ∈ zmodDef_28 p, matrixDetDef h2 • v ∈ zmodDef_28 p ∧ matrixDetDef h2 • matrixDetDef h2 • v = v := fun v core_arithmetic_eq_lem_15176 => by
    rcases zmod_iff_lem_30.1 core_arithmetic_eq_lem_15176 with rfl | rfl | rfl <;>
      simp [zmod_iff_lem_30, matrix_linear_ne_zero_lem_820, matrix_linear_ne_zero_lem_340, matrix_linear_eq_lem_10574]
  refine matrix_linear_eq_lem_6672 h2 ?_
  have := matrix_linear_eq_of_coprime_lem_18 (matrixDetDef h2) (fun v core_arithmetic_eq_lem_15176 => (hN v core_arithmetic_eq_lem_15176).1) (fun v core_arithmetic_eq_lem_15176 => (hN v core_arithmetic_eq_lem_15176).2) ha h hpos (6 : ZMod p)
  rwa [prime_zmod_iff_lem] at this

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570
