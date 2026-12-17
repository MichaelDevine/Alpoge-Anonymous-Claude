import Proofs.Complex.RingHomAlgHomComplex
import Proofs.Scheme.SchemeMvpolyIdeal3

namespace AuxNs4304.AuxNs98.AuxNs6242

open AuxNs2092.K aux_sym_1701 SchemeGaloisNs CategoryTheory

variable {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {m g k : ℕ} {c : AuxNs6103 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))}

private abbrev aux_sym_271 (c : AuxNs6103 A.X (Fin m)) : AuxStruct9 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private theorem eq_of_complex_lem_897 (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, Complex.exp_add]

private theorem eq_of_complex_lem_1035 (t : ℂ) : ex t * ex (-t) = 1 := by
  rw [← eq_of_complex_lem_897, add_neg_cancel, ex, mul_zero, Complex.exp_zero]

private theorem aux_eq_lem_1821 : ex 0 = 1 := by rw [ex, mul_zero, Complex.exp_zero]

private theorem aux_eq_lem_4206 (t : ℂ) : ex (4 * t) = ex t ^ 4 := by
  rw [show (4 : ℂ) * t = t + t + t + t by ring]
  simp only [eq_of_complex_lem_897]
  ring

private theorem aux_eq_lem_2536 (a b : V (Fin g)) : sym a b = -sym b a := by simp [sym, dotProduct_comm]

private theorem aux_eq_lem_12726 (a b : V (Fin g)) : sym (-a) (-b) = sym a b := by simp [sym]

theorem aux_ne_zero_lem_216 (Z : AuxNs6204 c u k) (a : V (Fin g)) : (fun i => Z.form i a) ≠ 0 := by
  obtain ⟨j, -, hj, -⟩ := Z.aux_sym_9165 a
  intro h
  exact hj.ne_zero (congrFun h j)

theorem eq_of_complex_lem_902 (Z : AuxNs6204 c u k) {a b : V (Fin g)} {κ : ℂ} (h : ∀ i, Z.form i a = κ * Z.form i b) :
    Z.cover a = Z.cover b := by
  have aux_sym_6518 : κ ≠ 0 := by
    rintro rfl
    exact aux_ne_zero_lem_216 Z a (funext fun i => by simpa using h i)
  have hb : (aux_sym_271 c).aux_sym_6738 (Z.cover b).aux_decl_92 fun i => Z.form i a :=
    (AuxStruct9.aux_sym_6738.smul (aux_sym_271 c) (Z.aux_sym_9165 b)).2 ⟨Units.mk0 κ aux_sym_6518, funext fun i => by
      simp [h i, Units.smul_def]⟩
  exact aux_sym_3628.ext (congrArg (·.left) (AuxStruct9.aux_sym_6738.ext (aux_sym_271 c) (P := (Z.cover a).hom) (Q := (Z.cover b).hom)
    (Z.aux_sym_9165 a) hb))

theorem complex_ne_zero_lem_35 (Z : AuxNs6204 c u k) {σ : RingAut ℂ} {a a' : V (Fin g)}
    (h : Z.AuxNs3684 σ a a') : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i, σ (Z.form i a) = κ * Z.form i a' := by
  have k₁ := AuxStruct9.aux_sym_6738.map (aux_sym_271 c) (σ : ℂ →+* ℂ) (Z.aux_sym_9165 a)
  have k₂ : (aux_sym_271 c).aux_sym_6738 (Z.cover a').aux_decl_92 fun i => (σ : ℂ →+* ℂ) (Z.form i a) := by
    unfold AuxNs6204.AuxNs3684 at h
    rw [h]
    exact k₁
  obtain ⟨κ, hκ⟩ := (AuxStruct9.aux_sym_6738.smul (aux_sym_271 c) (Z.aux_sym_9165 a')).1 k₂
  exact ⟨κ, κ.ne_zero, fun i => by simpa [Units.smul_def] using congrFun hκ i⟩

private theorem aux_lem_32335 (Z : AuxNs6204 c u k) {l : V (Fin g)} {χ : ℂ} (hχ : ∀ i, aux_sym_79 1 l (Z.form i) = χ • Z.form i)
    (i : Fin m) (x : V (Fin g)) : Z.form i (x + l) = χ * ex (sym x l) * Z.form i x := by
  have e₁ := congrFun (hχ i) x
  simp only [aux_sym_79, Complex.ofReal_one, one_mul, Pi.smul_apply, smul_eq_mul] at e₁
  rw [aux_eq_lem_2536 l x, Complex.ofReal_neg] at e₁
  have e₂ := eq_of_complex_lem_1035 (sym x l : ℂ)
  linear_combination ex (sym x l : ℂ) * e₁ - Z.form i (x + l) * e₂

theorem aux_eq_lem_11749 (Z : AuxNs6204 c u k) {l : V (Fin g)} (hl : Z.cover l = 0) (i : Fin 4 → Fin m) (a : V (Fin g)) :
    Z.aux_decl_263 i (a + l) = ex (4 * sym a l) * Z.aux_decl_263 i a := by
  obtain ⟨χ, hχ⟩ := Z.periodic l hl
  obtain ⟨χ', hχ'⟩ := Z.periodic (-l) (by rw [map_neg, hl, neg_zero])
  have one : χ * χ' = 1 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (aux_ne_zero_lem_216 Z 0)
    have e₁ := aux_lem_32335 Z hχ' j l
    have e₂ := aux_lem_32335 Z hχ j 0
    rw [add_neg_cancel] at e₁
    rw [zero_add] at e₂
    have s₁ : sym l (-l) = 0 := by
      unfold sym
      rw [Prod.snd_neg, Prod.fst_neg, dotProduct_neg, dotProduct_neg, dotProduct_comm l.2 l.1]
      ring
    have s₂ : sym (0 : V (Fin g)) l = 0 := by simp [sym]
    rw [s₁, Complex.ofReal_zero, aux_eq_lem_1821] at e₁
    rw [s₂, Complex.ofReal_zero, aux_eq_lem_1821] at e₂
    have : (χ * χ' - 1) * Z.form j 0 = 0 := by linear_combination -e₁ - χ' * e₂
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hj)
  have fa (x : Fin m) : Z.form x (a + l) = χ * ex (sym a l) * Z.form x a := aux_lem_32335 Z hχ x a
  have fb (x : Fin m) : Z.form x (-(a + l)) = χ' * ex (sym a l) * Z.form x (-a) := by
    rw [neg_add, aux_lem_32335 Z hχ' x (-a), aux_eq_lem_12726]
  simp only [AuxNs6204.aux_decl_263, fa, fb, aux_eq_lem_4206]
  linear_combination (χ * χ' + 1) * ex (sym a l) ^ 4 * (Z.form (i 0) a * Z.form (i 1) (-a) *
    (Z.form (i 2) a * Z.form (i 3) (-a))) * one

theorem aux_ne_zero_lem_521 (Z : AuxNs6204 c u k) (a : V (Fin g)) : ∃ i, Z.aux_decl_263 i a ≠ 0 := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 (aux_ne_zero_lem_216 Z a)
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 (aux_ne_zero_lem_216 Z (-a))
  refine ⟨![i₀, i₁, i₀, i₁], ?_⟩
  simp only [AuxNs6204.aux_decl_263, Matrix.cons_val] at *
  simp_all

theorem eq_of_complex_lem_190 (Z : AuxNs6204 c u k) {a b : V (Fin g)} {μ : ℂ}
    (h : ∀ i, Z.aux_decl_263 i a = μ * Z.aux_decl_263 i b) : Z.cover a = Z.cover b := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 (aux_ne_zero_lem_216 Z b)
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 (aux_ne_zero_lem_216 Z (-b))
  have hx (x : Fin m) : Z.form x a * (Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a)) =
      μ * (Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b)) * Z.form x b := by
    have := h ![x, i₁, i₀, i₁]
    simp only [AuxNs6204.aux_decl_263, Matrix.cons_val] at this
    linear_combination this
  have β₀ : Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b) ≠ 0 := by simp_all
  have μ₀ : μ ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := aux_ne_zero_lem_521 Z a
    exact hi (by simpa using h i)
  have α₀ : Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a) ≠ 0 := by
    refine right_ne_zero_of_mul (a := Z.form i₀ a) fun q => ?_
    rw [hx i₀] at q
    simp_all
  refine eq_of_complex_lem_902 Z (κ := μ * (Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b)) /
    (Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a))) fun x => ?_
  rw [div_mul_eq_mul_div, eq_div_iff α₀]
  exact hx x

end AuxNs4304.AuxNs98.AuxNs6242
