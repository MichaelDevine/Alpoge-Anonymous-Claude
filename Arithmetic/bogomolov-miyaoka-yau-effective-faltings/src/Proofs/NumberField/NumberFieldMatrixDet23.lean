import Proofs.Matrix.MatrixTraceFinrank11
import Proofs.NumberField.NumberFieldMvpolyMatrix79
import Proofs.NumberField.NumberFieldMatrixFinrankNeZero4

namespace AuxNs4304

open Matrix Finset

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem of_matrix_det_lem_17 {A : Matrix κ κ ℝ} (hA : A.PosDef) (d : 1 ≤ A.det)
    {c : ℝ} (c₁ : 1 ≤ c)
    (h : (c • (1 : Matrix κ κ ℝ) - A).PosSemidef) {t : ℕ} (ht : Fintype.card κ ≤ t) :
      (c ^ t • A - 1).PosSemidef := by
  have up (i) : hA.1.eigenvalues i ≤ c := by
    have := h.dotProduct_mulVec_nonneg (hA.1.eigenvectorBasis i)
    have n : (hA.1.eigenvectorBasis i : κ → ℝ) ⬝ᵥ hA.1.eigenvectorBasis i = 1 := by
      have := real_inner_self_eq_norm_sq (hA.1.eigenvectorBasis i)
      rwa [hA.1.eigenvectorBasis.norm_eq_one i, one_pow, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] at this
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, hA.1.mulVec_eigenvectorBasis, ← sub_smul,
      dotProduct_smul, n,
      smul_eq_mul, mul_one] at this
    linarith
  have low (i) : 1 ≤ c ^ t * hA.1.eigenvalues i := by
    rw [hA.1.det_eq_prod_eigenvalues, ← prod_erase_mul _ _ (mem_univ i)] at d
    refine d.trans (mul_le_mul_of_nonneg_right ((prod_le_prod₀ (fun j _ =>
      (hA.eigenvalues_pos j).le)
      fun j _ => up j).trans ?_) (hA.eigenvalues_pos i).le)
    rw [prod_const]
    exact pow_le_pow_right₀ c₁ ((card_le_univ _).trans ht)
  have e : c ^ t • A - 1 = (hA.1.eigenvectorUnitary : Matrix κ κ ℝ) * diagonal (fun i =>
    c ^ t * hA.1.eigenvalues i - 1) *
      (hA.1.eigenvectorUnitary : Matrix κ κ ℝ)ᴴ := by
    conv_lhs => rw [hA.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [show (diagonal fun i =>
      c ^ t * hA.1.eigenvalues i - 1) = c ^ t • diagonal hA.1.eigenvalues - 1 by
      ext i j
      by_cases o : i = j <;> simp [o], Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hA.1.eigenvectorUnitary.2, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [e]
  exact (PosSemidef.diagonal fun i => sub_nonneg.2 (low i)).mul_mul_conjTranspose_same _

open scoped MatrixOrder in
theorem AuxNs1974.aux_lem_430 {j : Matrix κ κ ℝ} {E E₁ : Matrix κ κ ℤ} {k H t : ℕ}
    (hE : AuxNs1974 j E k)
    (k₀ : k ≠ 0) (h₁ : (jᵀ * E₁.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (H • E - E₁).map ((↑) : ℤ →
      ℝ)).PosSemidef)
    (ht : Fintype.card κ ≤ t) :
      (jᵀ * ((k * (k * H + 1) ^ t) • E₁ - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨E', h_step_42058⟩ := hE.exponent
  obtain ⟨U, hU, e⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hE.positive.isStrictlyPositive
  have cast (a : ℕ) (X Y : Matrix κ κ ℤ) : jᵀ * (a • X - Y).map ((↑) : ℤ → ℝ) =
      (a : ℝ) • (jᵀ * X.map (↑)) - jᵀ * Y.map (↑) := by
    rw [← Matrix.mul_smul, ← Matrix.mul_sub]
    congr 1
    ext
    simp only [map_apply, Matrix.sub_apply, Matrix.smul_apply]
    simp
  rw [cast] at h ⊢
  have k₁ : (0 : ℝ) < k := Nat.cast_pos.2 k₀.bot_lt
  have d : (k : ℝ) ^ Fintype.card κ * (jᵀ * E₁.map ((↑) : ℤ → ℝ)).det = (E' * E₁).det *
    (jᵀ * E.map ((↑) : ℤ → ℝ)).det := by
    have := congrArg (fun X => ((X.det : ℤ) : ℝ)) h_step_42058
    simp only [det_mul, det_smul, det_one, Int.cast_mul, mul_one, Int.cast_pow, Int.cast_natCast,
      ← Nat.cast_smul_eq_nsmul ℤ, ← Int.cast_det] at this ⊢
    rw [← this]
    ring
  have d₁ : (1 : ℝ) ≤ (E' * E₁).det := by
    exact_mod_cast Int.cast_pos (R := ℝ).1 ((mul_pos_iff_of_pos_right hE.positive.det_pos).1
      (d ▸ mul_pos (pow_pos k₁ _) h₁.det_pos))
  have hP := hE.positive
  generalize jᵀ * E.map ((↑) : ℤ → ℝ) = P at h d e hP ⊢
  generalize jᵀ * E₁.map ((↑) : ℤ → ℝ) = Q at h d h₁ ⊢
  obtain ⟨U, rfl⟩ := hU
  have one : (U⁻¹).1ᴴ * P * (U⁻¹).1 = 1 := by
    rw [e, star_eq_conjTranspose, ← Matrix.mul_assoc, ← conjTranspose_mul, Units.mul_inv,
      conjTranspose_one,
      Matrix.one_mul, Units.mul_inv]
  have back (X : Matrix κ κ ℝ) : U.1ᴴ * ((U⁻¹).1ᴴ * X * (U⁻¹).1) * U.1 = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, Units.inv_mul,
      conjTranspose_one, Matrix.one_mul,
      Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have A := (h₁.smul k₁).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (U⁻¹).isUnit)
  have key := of_matrix_det_lem_17 A (c := (k * H + 1 : ℕ)) (t := t) (by
    have := congrArg det one
    rw [det_mul, det_mul, det_one] at this
    rw [det_mul, det_mul, det_smul, d]
    nlinarith) (Nat.one_le_cast.2 (Nat.le_add_left _ _)) (by
    convert (((h.smul k₁.le).add hP.posSemidef).conjTranspose_mul_mul_same (U⁻¹).1) using 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub,
      smul_smul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_smul, one_smul, one]
    abel) ht
  convert key.conjTranspose_mul_mul_same U.1 using 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, back, e,
    star_eq_conjTranspose,
    smul_smul, Nat.cast_mul, Nat.cast_pow, mul_comm]

end AuxNs4304

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25
namespace AuxNs4304

open CategoryTheory in
theorem AuxNs5676.aux_lem_7345 {K : intermediateFieldDef_13} {x : listDef_93} {A B : SchemeStruct7 K}
    (h : AuxNs5676 x B) (i : AuxNs6453 A B) :
    AuxNs5676 x A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨p, q, c, origin, points⟩ := h
  have mor : ∀ P : algHomDef_172 A, (φ P).schemeRingHomDef = P.schemeRingHomDef ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨p, q, AuxNs6103.aux_sym_254 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [AuxNs6103.iff_of_scheme_lem_21 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (AuxNs6103.iff_of_scheme_lem_21 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.aux_sym_4280 ≫ f.inv), (AuxNs6103.iff_of_scheme_lem_21 c f _ y).2 ?_⟩
    have : P.schemeRingHomDef = ((P.aux_sym_4280 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25
namespace AuxNs4304

open Matrix

section AuxNs6666
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' : Matrix κ κ ℝ} {E a : Matrix κ κ ℤ}
    {k k' : ℕ}

omit [DecidableEq κ] in
private theorem eq_of_matrix_lem_283 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem AuxNs1974.aux_decl_258 (h : AuxNs1974 j' E k) (unit : IsUnit a)
    (linear : AuxNs246 j j' a) :
    AuxNs1974 j (aᵀ * E * a) k := by
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  obtain ⟨E', h_step_42058⟩ := h.exponent
  refine ⟨by simp [h.alternating, mul_assoc], ?_, b * E' * bᵀ, ?_⟩
  · have real : IsUnit (a.map ((↑) : ℤ → ℝ)) := unit.map (Int.castRingHom ℝ).mapMatrix
    have pos := h.positive.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit real)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul,
      ← show _ = _ from linear, transpose_mul,
      mul_assoc jᵀ, mul_assoc jᵀ, ← transpose_map, ← eq_of_matrix_lem_283, ← eq_of_matrix_lem_283] at pos
  · calc _ = b * (E' * (a * b)ᵀ * E) * a := by simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [right, transpose_one, mul_one, h_step_42058, mul_smul_comm, smul_mul_assoc, mul_one,
        left]

omit [DecidableEq κ] in
private theorem AuxNs3118.aux_decl_258 {r r' : Matrix κ κ AuxNs1836} {c : AuxNs1836}
    (h : AuxNs3118 r' c E E)
    (ha : AuxNs2408 r r' a a) : AuxNs3118 r c (aᵀ * E * a) (aᵀ * E * a) := by
  unfold AuxNs3118 AuxNs2408 at *
  rw [eq_of_matrix_lem_283, eq_of_matrix_lem_283, transpose_map]
  calc _ = (a.map (↑) * r)ᵀ * E.map (↑) * (a.map (↑) * r) := by simp only [transpose_mul, mul_assoc]
    _ = (a.map (↑))ᵀ * (r'ᵀ * E.map (↑) * r') * a.map (↑) := by
      simp only [← ha, transpose_mul, mul_assoc]
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]

end AuxNs6666

open CategoryTheory

private theorem aux_lem_19085 {K : intermediateFieldDef_13} {A B : SchemeStruct7 K} {f : A.X ⟶ B.X}
    {φ : algHomDef_172 A →+ algHomDef_172 B}
    (h : ∀ P, (φ P).aux_sym_4280 = P.aux_sym_4280 ≫ f) : auxDef_9168 φ :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by
    rw [Category.assoc, Over.w, Limits.pullback.condition], fun P s h₁ _ => by
    rw [← Category.assoc, h₁]
    exact congrArg CommaMorphism.left (h P)⟩

theorem AuxNs6453.matrix_lem_41 {K : intermediateFieldDef_13} [NumberField K] {A B : SchemeStruct7 K}
    (h : AuxNs6453 A B) {e : aux_sym_7787 →+* ℂ} {g : ℕ}
    (F : AuxNs4899 A e g) (F' : AuxNs4899 B e g) : ∃ a : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, IsUnit a ∧
      AuxNs246 F.complex F'.complex a ∧ ∀ s, AuxNs2408 (F.law s) (F'.law s) a a := by
  obtain ⟨f, φ, hφ⟩ := h
  have left : Function.LeftInverse (fun P : algHomDef_172 B =>
    (Additive.ofMul (P.aux_sym_4280 ≫ f.inv) : algHomDef_172 A)) φ := fun P =>
    congrArg Additive.ofMul ((congrArg (· ≫ f.inv) (hφ P)).trans (by
      rw [Category.assoc, f.hom_inv_id]
      exact Category.comp_id _))
  have right : Function.RightInverse (fun P : algHomDef_172 B =>
    (Additive.ofMul (P.aux_sym_4280 ≫ f.inv) : algHomDef_172 A)) φ := fun P => by
    refine Additive.toMul.injective ((hφ _).trans ?_)
    change (P.aux_sym_4280 ≫ f.inv) ≫ f.hom = P.aux_sym_4280
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  obtain ⟨a, la, ha⟩ := F.aux_exists_lem_142 F' (aux_lem_19085 hφ)
  obtain ⟨b, -, hb⟩ :=
    F'.aux_exists_lem_142 F (aux_lem_19085 (φ := φ.inverse _ left right) fun _ => rfl)
  have h₁ : F.matrixDef_175 F (AddMonoidHom.id _) (b * a) := fun q => by
    rw [eq_of_matrix_lem_283, ← mulVec_mulVec, ← hb, ← ha]
    exact (left _).symm
  have h₂ : F.matrixDef_175 F (AddMonoidHom.id _) 1 := fun q => by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl
  have one := (AuxNs4899.aux_iff_lem_2012 h₁ h₂ 1).2 fun _ _ => rfl
  rw [AuxNs2408, map_one, one_mul, mul_one] at one
  refine ⟨a, IsUnit.of_mul_eq_one_right b (AuxNs1836.aux_lem_266 one), la, fun s =>
    (AuxNs4899.aux_iff_lem_2012 ha ha s).2 fun N m =>
      Additive.toMul.injective (Eq.trans ?_ (hφ _).symm)⟩
  change schemeRingHomDef_12 _ (ring_hom_alg_hom_eq_lem s) ≫ (φ _).aux_sym_4280 =
    (schemeRingHomDef_12 _ (ring_hom_alg_hom_eq_lem s) ≫ AuxNs3789.aux_sym_4280 _) ≫ f.hom
  rw [hφ, Category.assoc]

theorem computable_lem_541 : Computable auxDef_14082 := by
  have h := computable_lem_670
  have f : Computable fun t : ℕ => t.factorial := ComputableListNs.computable_lem_802 .id
  exact ComputableListNs.computable_lem_674 h (ComputableListNs.computable_lem_804 f
    (ComputableListNs.computable_lem_321 (ComputableListNs.computable_lem_674
    (ComputableListNs.computable_lem_804 f h) (.const 1)) .id))

private theorem of_matrix_lem_101 {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ}
    {X Y : Matrix κ κ ℤ} {m n : ℕ}
    (hX : (jᵀ * X.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (m • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef)
      (le : m ≤ n) :
    (jᵀ * (n • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [succ_nsmul, add_sub_right_comm, Matrix.map_add _ Int.cast_add, mul_add]
    exact ih.add hX.posSemidef

theorem AuxNs6453.matrix_lem_108 {K : intermediateFieldDef_13} [NumberField K] {A B : SchemeStruct7 K}
    (iso : AuxNs6453 A B) {e : aux_sym_7787 →+* ℂ}
    {g t : ℕ} (F : AuxNs4899 A e g) (F' : AuxNs4899 B e g) {χ : auxDef_1946 K →* AuxNs1836}
    {E E' : Matrix (AuxNs257 g) (AuxNs257 g) ℤ} (ht : 2 * g ≤ t) (dual : AuxNs1000 F.complex t.factorial)
    (hE : AuxNs1974 F.complex E t.factorial) (h_step_42058 : AuxNs1974 F'.complex E' t.factorial)
    (inv : ∀ s, AuxNs3118 (F.law s) (χ s) E E) (inv' : ∀ s,
      AuxNs3118 (F'.law s) (χ s) E' E') :
    ∃ a : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, IsUnit a ∧ AuxNs246 F.complex F'.complex a ∧
      (∀ s, AuxNs2408 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (auxDef_14082 t • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
        (F.complexᵀ * (auxDef_14082 t • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨a, unit, la, aux_sym_741⟩ := iso.matrix_lem_41 F F'
  have card : Fintype.card (AuxNs257 g) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨u, unit', aux_sym_6587, aux_sym_1945, small⟩ :=
    matrix_card_le_lem_13 _ _ F.complex F.law χ E (aᵀ * E' * a) t card dual hE
    (h_step_42058.aux_decl_258 unit la) inv (fun s => (inv' s).aux_decl_258 (aux_sym_741 s)) fun s a ha =>
      (aux_lem_28313 K A A e g F F a ha).1 s
  have linear : AuxNs246 F.complex F'.complex (a * u) := by
    unfold AuxNs246 at *
    rw [eq_of_matrix_lem_283, mul_assoc, aux_sym_6587, ← mul_assoc, la, mul_assoc]
  have pos := (h_step_42058.aux_decl_258 (unit.mul unit') linear).positive
  rw [show uᵀ * (aᵀ * E' * a) * u = (a * u)ᵀ * E' * (a * u) by
    simp only [transpose_mul, mul_assoc]] at small
  refine ⟨a * u, unit.mul unit', linear, fun s => ?_, of_matrix_lem_101 hE.positive small le_self_add,
    of_matrix_lem_101 pos (hE.aux_lem_430 t.factorial_ne_zero pos small card) le_add_self⟩
  rw [AuxNs2408, eq_of_matrix_lem_283, ← mul_assoc, aux_sym_741 s, mul_assoc, aux_sym_1945 s, mul_assoc]

end AuxNs4304

end

section

namespace AuxNs4304

variable {β D S : ℕ → ℕ}

theorem aux_lem_18263 (h : ∀ n, numberFieldFinrankRingHomDef_20 (β n) n fun F => AuxNs1000 F.complex (D n).factorial) :
    AuxNs2785 β fun n k => auxDef_14082 (D n + k + 2 * β n) := by
  intro n k K _ A e g F hb hg hK good B F' χ E E' _ hE h_step_42058 inv inv' iso
  have d : k.factorial ∣ (D n + k + 2 * β n).factorial :=
    Nat.factorial_dvd_factorial (le_add_right le_add_self)
  exact iso.matrix_lem_108 F F' (le_add_left (Nat.mul_le_mul_left 2 hg))
    ((h n K A e g F hb hg hK good).aux_sym_339
    (Nat.factorial_dvd_factorial (le_add_right le_self_add))) (hE.aux_sym_339 d) (h_step_42058.aux_sym_339 d) inv inv'

namespace AuxNs237

theorem aux_lem_24111 (s : ∀ n, AuxNs1695 (β n) n (S n)) :
    AuxNs2785 β fun n k => auxDef_11887 (β n) (S n) k :=
  aux_lem_18263 (D := fun n => auxDef_3089 (S n + 16 * β n)) fun n K _ A e g F hb hg hK good =>
    ((s n).aux_exists_lem_239 le_rfl K A e g F hb hg hK good).1

end AuxNs237

end AuxNs4304

end
