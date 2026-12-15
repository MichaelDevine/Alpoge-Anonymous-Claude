module

public import Proofs.ConvexMeasure.MatrixLinearNs370SplitSumExists22
public import Proofs.ConvexMeasure.MatrixLinearNs370CoeffSum16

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
  obtain ⟨h₁, e₁, v₁⟩ := coprime_eq_lem_6 γ (fun _ => a) N id (fun v => γ • v) h
  obtain ⟨h₂, e₂, v₂⟩ := coprime_eq_lem_26 γ (fun _ => a) N id (fun v => γ • v) h₁
  set f₁ := coeffSumDef_16 γ (natDegDef_16 f g) f
  set g₁ := coeffSumDef_16 γ (natDegDef_16 f g) g
  set f₂ := C (γ 1 0) * g₁ + C (γ 1 1) * f₁
  set g₂ := C (γ 0 0) * g₁ + C (γ 0 1) * f₁
  have e₃ : convexMeasureDef_200 (fun _ => a) N f₂ g₂ = sumDef_72 (fun _ => a) N id (fun v => γ • γ • v) f₂ g₂ := by
    simp only [convexMeasureDef_200, sumDef_72, id]
    congr 1
    exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [hγ v core_arithmetic_eq_lem_15176]
  have e₄ : sumDef_72 (fun _ => a) N (fun v => γ • id v) (fun v => γ • v) f g = convexMeasureDef_200 (fun _ => a) N f g := by
    simp only [convexMeasureDef_200, sumDef_72, id]
    congr 1
    exact Finset.sum_nbij' (fun v => γ • v) (fun v => γ • v) hN hN hγ hγ fun _ _ => rfl
  have e : convexMeasureDef_200 (fun _ => a) N f₂ g₂ = convexMeasureDef_200 (fun _ => a) N f g := by rw [e₃, e₂, e₁, e₄]
  have h_step_hyp_50286 := convex_measure_eq_of_coprime_lem_2 h₂ h (convex_measure_eq_of_coprime_lem (fun _ => ha) h₂ h (e ▸ hpos) hpos)
  rw [← v₁, ← v₂, h_step_hyp_50286]

def matrixDetDef (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of, show (4 : k) * -4 - -12 * 1 = -(2 * 2) by ring]
    exact neg_ne_zero.2 (mul_ne_zero h2 h2))

theorem matrix_linear_eq_lem_9286 (h2 : (2 : k) ≠ 0) {s t : k} (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    matrixDetDef h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := fun e => hs (by linear_combination e)
  rw [OnePoint.smul_some_eq_ite]
  simp only [matrixDetDef, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, hs', ite_false]
  rw [OnePoint.coe_eq_coe, div_eq_iff hs']
  linear_combination e

theorem matrix_linear_eq_lem_6672 (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : matrixDetDef h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite] at hs
    simp [matrixDetDef] at hs
  | coe s =>
    rw [OnePoint.smul_some_eq_ite] at hs
    simp only [matrixDetDef, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hs
    split_ifs at hs with h0
    · exact absurd hs (OnePoint.infty_ne_coe s)
    rw [OnePoint.coe_eq_coe, div_eq_iff h0] at hs
    have : (s - 6) * (s - 2) = 0 := by linear_combination -hs
    rcases mul_eq_zero.1 this with e | e
    · exact Or.inl (by rw [sub_eq_zero.1 e])
    · exact Or.inr (by rw [sub_eq_zero.1 e])

theorem matrix_linear_ne_zero_lem_820 (h2 : (2 : k) ≠ 0) : matrixDetDef h2 • ((0 : k) : OnePoint k) = (3 : k) :=
  matrix_linear_eq_lem_9286 h2 (fun e => mul_ne_zero h2 h2 (by linear_combination -e)) (by ring)

theorem matrix_linear_eq_lem_10574 (h2 : (2 : k) ≠ 0) : matrixDetDef h2 • ((3 : k) : OnePoint k) = (0 : k) :=
  matrix_linear_eq_lem_9286 h2 (fun e => one_ne_zero (α := k) (by linear_combination -e)) (by ring)

theorem matrix_linear_ne_zero_lem_340 (h2 : (2 : k) ≠ 0) : matrixDetDef h2 • ((2 : k) : OnePoint k) = (2 : k) :=
  matrix_linear_eq_lem_9286 h2 (fun e => h2 (by linear_combination -e)) (by ring)

theorem prime_zmod_iff_lem (h2 : (2 : k) ≠ 0) : matrixDetDef h2 • ((6 : k) : OnePoint k) = (6 : k) :=
  matrix_linear_eq_lem_9286 h2 (fun e => h2 (by linear_combination e)) (by ring)
end General

variable {p : ℕ} [Fact p.Prime]

theorem zmod_iff_lem_30 {v : OnePoint (ZMod p)} :
    v ∈ zmodDef_28 p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  simp only [zmodDef_28, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl) <;> simp

theorem zmod_ne_zero_lem_138 (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro e
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e))
  omega

theorem zmod_eq_of_coprime_lem_10 (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < convexMeasureDef_200 (fun _ => a) (zmodDef_28 p) f g) :
    coeffDef_78 f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      coeffDef_78 f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 := zmod_ne_zero_lem_138 hp
  have hN : ∀ v ∈ zmodDef_28 p, matrixDetDef h2 • v ∈ zmodDef_28 p ∧ matrixDetDef h2 • matrixDetDef h2 • v = v := by
    intro v core_arithmetic_eq_lem_15176
    rcases zmod_iff_lem_30.1 core_arithmetic_eq_lem_15176 with rfl | rfl | rfl <;> simp [zmod_iff_lem_30, matrix_linear_ne_zero_lem_820, matrix_linear_ne_zero_lem_340, matrix_linear_eq_lem_10574]
  have := matrix_linear_eq_of_coprime_lem_18 (matrixDetDef h2) (fun v core_arithmetic_eq_lem_15176 => (hN v core_arithmetic_eq_lem_15176).1) (fun v core_arithmetic_eq_lem_15176 => (hN v core_arithmetic_eq_lem_15176).2) ha h hpos (6 : ZMod p)
  rw [prime_zmod_iff_lem] at this
  exact matrix_linear_eq_lem_6672 h2 this

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570
