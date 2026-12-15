import Proofs.SchemesCurves.TorsionPointsDiffDerivNorm

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CoreArithmeticNs1996
open AbelianSetting CategoryTheory MonObj Matrix

variable {α : Type} [Fintype α] [DecidableEq α]

def val_lt_lem_128 (v : GL α ℤ) (a : Matrix α α ℤ) : Matrix α α ℤ := v.1 * a * v⁻¹.1

theorem matrix_eq_lem_866 (v : GL α ℤ) (a : Matrix α α ℤ) : v⁻¹.1 * val_lt_lem_128 v a * v.1 = a := by
  simp only [val_lt_lem_128, Matrix.mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, Matrix.mul_one]

theorem matrix_eq_lem_366 (v : GL α ℤ) (a : Matrix α α ℤ) : val_lt_lem_128 v (v⁻¹.1 * a * v.1) = a := by
  simp only [val_lt_lem_128, Matrix.mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left, Matrix.mul_one]

theorem matrix_eq_lem_942 (v : GL α ℤ) (a b : Matrix α α ℤ) : val_lt_lem_128 v (a * b) = val_lt_lem_128 v a * val_lt_lem_128 v b := by
  simp only [val_lt_lem_128, Matrix.mul_assoc, Units.inv_mul_cancel_left]

theorem matrix_zmod_eq_lem_36 (v : GL α ℤ) (a b : Matrix α α ℤ) : val_lt_lem_128 v (a + b) = val_lt_lem_128 v a + val_lt_lem_128 v b := by
  simp only [val_lt_lem_128, Matrix.mul_add, Matrix.add_mul]

theorem wittSubspaceDef_20 {a b : Matrix α α ℤ} (h : ∀ n : ℕ+, ∀ p : α → ZMod n, IsAbsPropPred2 (ZMod n) a *ᵥ p = IsAbsPropPred2 (ZMod n) b *ᵥ p) :
    a = b := by
  ext x y
  let n : ℕ+ := ⟨(b x y - a x y).natAbs + 1, Nat.succ_pos _⟩
  have h2 := congrFun (h n (Pi.single y 1)) x
  simp only [mulVec_single_one, IsAbsPropPred2, col_apply, map_apply] at h2
  have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub (a x y) (b x y) (n : ℕ)).1 h2
  have h4 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h3 (by
    rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
  omega

variable {F : Type} [Field F] {i : F →+* Algebraic2} {G : IsDiffDerivNormLePred F} {t : IsPolynomialRingsExistsPred124 α (PolynomialRingsNs1702 i G)}

theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (ht : IsMatrixInjIffPred t) {f : G ⟶ G} {a b : Matrix α α ℤ} (ha : CombinatoricsGraphNs978 t t f a) (hb : CombinatoricsGraphNs978 t t f b) :
    a = b :=
  wittSubspaceDef_20 fun n p => Multiplicative.ofAdd.injective ((ht n).1 ((ha n p).symm.trans (hb n p)))

theorem comp {f f' : G ⟶ G} {a b : Matrix α α ℤ} (ha : CombinatoricsGraphNs978 t t f a) (hb : CombinatoricsGraphNs978 t t f' b) :
    CombinatoricsGraphNs978 t t (f ≫ f') (b * a) := by
  intro n p
  have e : (f ≫ f').hom.hom = f.hom.hom ≫ f'.hom.hom := rfl
  rw [e, ← Category.assoc, ha n p, hb n, matrix_eq_lem_372, ← mulVec_mulVec]

theorem add {f f' f'' : G ⟶ G} {a b : Matrix α α ℤ} (ha : CombinatoricsGraphNs978 t t f a) (hb : CombinatoricsGraphNs978 t t f' b)
    (h : f''.hom.hom = f.hom.hom * f'.hom.hom) : CombinatoricsGraphNs978 t t f'' (a + b) := by
  intro n p
  rw [h, MonObj.comp_mul, ha n p, hb n p, ← map_mul (t n), matrix_eq_lem_586, add_mulVec, ofAdd_add]

end TorsionPoints.P.CoreArithmeticNs1996

open TorsionPoints.P.CoreArithmeticNs1996 in
theorem TorsionPoints.P.tendsto_eq_lem_376 : TorsionPoints.MatrixStruct92 := by
  intro F α _ _ _ i G t U v O ht D hO
  have h_eq_hyp_5218 : ∀ a : O, ∃ f, CombinatoricsGraphNs978 t t f (val_lt_lem_128 v a) := fun a => D.mor _ ((hO a).1 a.2)
  let φ : O → (G ⟶ G) := fun a => (h_eq_hyp_5218 a).choose
  have hφ : ∀ a : O, CombinatoricsGraphNs978 t t (φ a) (val_lt_lem_128 v a) := fun a => (h_eq_hyp_5218 a).choose_spec
  have inj : Function.Injective φ := by
    intro a b h
    have h1 : val_lt_lem_128 v a = val_lt_lem_128 v b := matrix_linear_eq_of_mvpoly_poly_lem_8 ht (hφ a) (by rw [h]; exact hφ b)
    apply Subtype.ext
    rw [← matrix_eq_lem_866 v a, h1, matrix_eq_lem_866]
  have surj : Function.Surjective φ := by
    intro f
    obtain ⟨a, ha, hf, -⟩ := D.mat f
    have hm : v⁻¹.1 * a * v.1 ∈ O := (hO _).2 (by
      show val_lt_lem_128 v (v⁻¹.1 * a * v.1) ∈ U
      rw [matrix_eq_lem_366]; exact ha)
    refine ⟨⟨v⁻¹.1 * a * v.1, hm⟩, ?_⟩
    have h2 := hφ ⟨v⁻¹.1 * a * v.1, hm⟩
    rw [show val_lt_lem_128 v ((⟨v⁻¹.1 * a * v.1, hm⟩ : O) : Matrix α α ℤ) = a from matrix_eq_lem_366 v a] at h2
    exact D.ext _ _ a h2 hf
  let e := Equiv.ofBijective φ ⟨inj, surj⟩
  have he : ∀ x, e x = φ x := fun _ => rfl
  refine ⟨e, fun a b => ⟨?_, ?_⟩⟩
  · rw [he, he, he]
    apply D.ext _ _ (val_lt_lem_128 v ((a * b : O) : Matrix α α ℤ)) (hφ _)
    rw [Subring.coe_mul, matrix_eq_lem_942]
    exact comp (hφ b) (hφ a)
  · rw [he, he, he]
    obtain ⟨f'', hf''⟩ := D.add (φ a) (φ b)
    have h5 : φ (a + b) = f'' := D.ext _ _ _ (hφ (a + b)) (by
      rw [Subring.coe_add, matrix_zmod_eq_lem_36]; exact add (hφ a) (hφ b) hf'')
    rw [h5, hf'']
