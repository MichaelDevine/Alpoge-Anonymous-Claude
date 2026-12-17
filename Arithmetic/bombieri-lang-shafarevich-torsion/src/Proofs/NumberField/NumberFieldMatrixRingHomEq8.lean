import Proofs.NumberField.NumberFieldMatrixRingHom3
import Proofs.Matrix.MatrixTraceRingHom2
import Proofs.Matrix.MatrixDetEuclidean
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix3

namespace AuxNs4304

open Matrix SchemeGaloisNs

section AuxNs6666
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' : Matrix κ κ ℝ} {E a : Matrix κ κ ℤ} {k k' : ℕ}

omit [DecidableEq κ] in
private theorem aux_eq_lem_6163 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem AuxNs1974.aux_decl_258 (h : AuxNs1974 j' E k) (unit : IsUnit a) (linear : AuxNs246 j j' a) :
    AuxNs1974 j (aᵀ * E * a) k := by
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  obtain ⟨E', h_step_42058⟩ := h.exponent
  refine ⟨by simp [h.alternating, mul_assoc], ?_, b * E' * bᵀ, ?_⟩
  · have real : IsUnit (a.map ((↑) : ℤ → ℝ)) := unit.map (Int.castRingHom ℝ).mapMatrix
    have pos := h.positive.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit real)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← show _ = _ from linear, transpose_mul,
      mul_assoc jᵀ, mul_assoc jᵀ, ← transpose_map, ← aux_eq_lem_6163, ← aux_eq_lem_6163] at pos
  · calc _ = b * (E' * (a * b)ᵀ * E) * a := by simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [right, transpose_one, mul_one, h_step_42058, mul_smul_comm, smul_mul_assoc, mul_one, left]

omit [DecidableEq κ] in
private theorem AuxNs3118.aux_decl_258 {r r' : Matrix κ κ AuxNs1836} {c : AuxNs1836} (h : AuxNs3118 r' c E E)
    (ha : AuxNs2408 r r' a a) : AuxNs3118 r c (aᵀ * E * a) (aᵀ * E * a) := by
  unfold AuxNs3118 AuxNs2408 at *
  rw [aux_eq_lem_6163, aux_eq_lem_6163, transpose_map]
  calc _ = (a.map (↑) * r)ᵀ * E.map (↑) * (a.map (↑) * r) := by simp only [transpose_mul, mul_assoc]
    _ = (a.map (↑))ᵀ * (r'ᵀ * E.map (↑) * r') * a.map (↑) := by simp only [← ha, transpose_mul, mul_assoc]
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]

end AuxNs6666

open CategoryTheory

private theorem aux_lem_19085 {K : AuxStruct297} {A B : AuxNs4256 K} {f : A.X ⟶ B.X} {φ : AuxStruct92 A →+ AuxStruct92 B}
    (h : ∀ P, (φ P).hom = P.hom ≫ f) : auxDef_9168 φ :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by rw [Category.assoc, Over.w, Limits.pullback.condition], fun P s h₁ _ => by
    rw [← Category.assoc, h₁]
    exact congrArg CommaMorphism.left (h P)⟩

theorem AuxNs6453.matrix_lem_41 {K : AuxStruct297} [NumberField K] {A B : AuxNs4256 K} (h : AuxNs6453 A B) {e : aux_sym_4014 →+* ℂ} {g : ℕ}
    (F : AuxNs4899 A e g) (F' : AuxNs4899 B e g) : ∃ a : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, IsUnit a ∧
      AuxNs246 F.complex F'.complex a ∧ ∀ s, AuxNs2408 (F.law s) (F'.law s) a a := by
  obtain ⟨f, φ, hφ⟩ := h
  have left : Function.LeftInverse (fun P : AuxStruct92 B => (Additive.ofMul (P.hom ≫ f.inv) : AuxStruct92 A)) φ := fun P =>
    congrArg Additive.ofMul ((congrArg (· ≫ f.inv) (hφ P)).trans (by
      rw [Category.assoc, f.hom_inv_id]
      exact Category.comp_id _))
  have right : Function.RightInverse (fun P : AuxStruct92 B => (Additive.ofMul (P.hom ≫ f.inv) : AuxStruct92 A)) φ := fun P => by
    refine Additive.toMul.injective ((hφ _).trans ?_)
    change (P.hom ≫ f.inv) ≫ f.hom = P.hom
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  obtain ⟨a, la, ha⟩ := F.aux_exists_lem_142 F' (aux_lem_19085 hφ)
  obtain ⟨b, -, hb⟩ := F'.aux_exists_lem_142 F (aux_lem_19085 (φ := φ.inverse _ left right) fun _ => rfl)
  have h₁ : F.matrixDef_175 F (AddMonoidHom.id _) (b * a) := fun q => by
    rw [aux_eq_lem_6163, ← mulVec_mulVec, ← hb, ← ha]
    exact (left _).symm
  have h₂ : F.matrixDef_175 F (AddMonoidHom.id _) 1 := fun q => by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl
  have one := (AuxNs4899.aux_iff_lem_2012 h₁ h₂ 1).2 fun _ _ => rfl
  rw [AuxNs2408, map_one, one_mul, mul_one] at one
  refine ⟨a, IsUnit.of_mul_eq_one_right b (AuxNs1836.aux_lem_266 one), la, fun s =>
    (AuxNs4899.aux_iff_lem_2012 ha ha s).2 fun N m => Additive.toMul.injective (Eq.trans ?_ (hφ _).symm)⟩
  change schemeRingHomDef_32 _ (ring_hom_alg_hom_eq_lem_40 s) ≫ (φ _).hom = (schemeRingHomDef_32 _ (ring_hom_alg_hom_eq_lem_40 s) ≫ aux_sym_3628.hom _) ≫ f.hom
  rw [hφ, Category.assoc]

def auxDef_14082 (t : ℕ) : ℕ := auxDef_3189 t + t.factorial * (t.factorial * auxDef_3189 t + 1) ^ t

theorem computable_lem_541 : Computable auxDef_14082 := by
  have h := computable_lem_670
  have f : Computable fun t : ℕ => t.factorial := aux_sym_9224.aux_sym_7783.aux_decl_18 .id
  exact aux_sym_9224.aux_sym_7783.add h (aux_sym_9224.aux_sym_7783.mul f (aux_sym_9224.aux_sym_7783.pow (aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.mul f h) (.const 1)) .id))

private theorem of_matrix_lem_101 {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {X Y : Matrix κ κ ℤ} {m n : ℕ}
    (hX : (jᵀ * X.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (m • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef) (le : m ≤ n) :
    (jᵀ * (n • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [succ_nsmul, add_sub_right_comm, Matrix.map_add _ Int.cast_add, mul_add]
    exact ih.add hX.posSemidef

theorem AuxNs6453.matrix_lem_108 {K : AuxStruct297} [NumberField K] {A B : AuxNs4256 K} (iso : AuxNs6453 A B) {e : aux_sym_4014 →+* ℂ}
    {g t : ℕ} (F : AuxNs4899 A e g) (F' : AuxNs4899 B e g) {χ : AuxNs181 K →* AuxNs1836}
    {E E' : Matrix (AuxNs257 g) (AuxNs257 g) ℤ} (ht : 2 * g ≤ t) (dual : AuxNs1000 F.complex t.factorial)
    (hE : AuxNs1974 F.complex E t.factorial) (h_step_42058 : AuxNs1974 F'.complex E' t.factorial)
    (inv : ∀ s, AuxNs3118 (F.law s) (χ s) E E) (inv' : ∀ s, AuxNs3118 (F'.law s) (χ s) E' E') :
    ∃ a : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, IsUnit a ∧ AuxNs246 F.complex F'.complex a ∧
      (∀ s, AuxNs2408 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (auxDef_14082 t • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
        (F.complexᵀ * (auxDef_14082 t • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨a, unit, la, aux_sym_741⟩ := iso.matrix_lem_41 F F'
  have card : Fintype.card (AuxNs257 g) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨u, unit', aux_sym_6587, aux_sym_1945, small⟩ := matrix_card_le_lem_13 _ _ F.complex F.law χ E (aᵀ * E' * a) t card dual hE
    (h_step_42058.aux_decl_258 unit la) inv (fun s => (inv' s).aux_decl_258 (aux_sym_741 s)) fun s a ha => (aux_lem_28313 K A A e g F F a ha).1 s
  have linear : AuxNs246 F.complex F'.complex (a * u) := by
    unfold AuxNs246 at *
    rw [aux_eq_lem_6163, mul_assoc, aux_sym_6587, ← mul_assoc, la, mul_assoc]
  have pos := (h_step_42058.aux_decl_258 (unit.mul unit') linear).positive
  rw [show uᵀ * (aᵀ * E' * a) * u = (a * u)ᵀ * E' * (a * u) by simp only [transpose_mul, mul_assoc]] at small
  refine ⟨a * u, unit.mul unit', linear, fun s => ?_, of_matrix_lem_101 hE.positive small le_self_add,
    of_matrix_lem_101 pos (hE.aux_lem_430 t.factorial_ne_zero pos small card) le_add_self⟩
  rw [AuxNs2408, aux_eq_lem_6163, ← mul_assoc, aux_sym_741 s, mul_assoc, aux_sym_1945 s, mul_assoc]

theorem of_computable_lem_66 {β : ℕ → ℕ} (hβ : Computable β) (b : computableDef_148 β) : matrixComputableDef β := by
  obtain ⟨H, hH, b⟩ := b
  refine ⟨fun n k => auxDef_14082 (H n + k + 2 * β n), computable_lem_541.comp (by fun_prop),
    fun n k K _ A e g F hb hg hK good B F' χ E E' _ hE h_step_42058 inv inv' iso => ?_⟩
  have d : k.factorial ∣ (H n + k + 2 * β n).factorial := Nat.factorial_dvd_factorial (by omega)
  exact (iso.matrix_lem_108 F F' (by omega) ((b n K A e g F hb hg hK good).1.aux_sym_339
    (Nat.factorial_dvd_factorial (by omega))) (hE.aux_sym_339 d) (h_step_42058.aux_sym_339 d) inv inv').imp
      fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end AuxNs4304
