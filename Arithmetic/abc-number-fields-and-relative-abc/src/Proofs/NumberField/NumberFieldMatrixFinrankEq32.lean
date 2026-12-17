import Proofs.NumberField.NumberFieldMatrixFinrank42
import Proofs.Matrix.MatrixSubmoduleFinsetEq3
import Proofs.Matrix.MatrixDetSubmoduleEq7

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

namespace AuxNs5864

section h_step_5349
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]

theorem eq_of_matrix_lem_711 [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    aux_sym_47 W (aux_sym_9362 R (matrixDef_199 n t)) y = fun p => aux_sym_47 W (aux_sym_9362 R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [aux_sym_9294, aux_sym_9294, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [aux_sym_9362, matrixDef_199, Ne.symm hc]) (by simp)]
  simp [aux_sym_9362, matrixDef_199]

theorem aux_eq_lem_13540 (f : κ → ι) : matrixDef_199 n (aux_sym_10991 ℤ f) = aux_sym_10991 ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixDef_199, aux_sym_10991, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]

theorem aux_eq_lem_13901 (e : ι ≃ κ) : matrixDef_199 n (aux_sym_2775 ℤ e) = aux_sym_2775 ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixDef_199, aux_sym_2775, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end h_step_5349

section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}

theorem eq_of_matrix_lem_702 (t : Matrix κ ι ℤ) : aux_decl_46 b (aux_sym_9362 𝔽 t) = aux_sym_9362 ℚ (matrixDef_199 n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [aux_decl_46, aux_sym_9362, Matrix.of_apply, Matrix.map_apply, matrixDef_199]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]

theorem aux_sym_4279 (R : Type) [CommRing R] (f : κ → ι) : aux_sym_9362 R (aux_sym_10991 ℤ f) = aux_sym_10991 R f := aux_sym_10754 (Int.castRingHom R) f

theorem aux_eq_lem_14830 (R : Type) [CommRing R] (e : ι ≃ κ) : aux_sym_9362 R (aux_sym_2775 ℤ e) = aux_sym_2775 R e := by
  funext k i; simp [aux_sym_9362, aux_sym_2775, apply_ite (Int.cast : ℤ → R)]

theorem aux_lem_7946 (f : κ → ι) : aux_decl_46 b (aux_sym_10991 𝔽 f) = aux_sym_10991 ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← aux_sym_4279, eq_of_matrix_lem_702, aux_eq_lem_13540, aux_sym_4279]

end Regular

section Stable
variable {A : aux_sym_279} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : aux_sym_3844.{0} 𝔽} (st : AuxNs4089 b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem aux_lem_7366 (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.aux_sym_6126 S') =
      aux_sym_279.aux_decl_290 (Equiv.sumProdDistrib ι κ n).symm (aux_sym_279.aux_decl_764 (st.e ι S) (st.e κ S')) := by
  have h : (S.aux_sym_6126 S' : N.Sub (ι ⊕ κ)) = S.aux_sym_254 (aux_sym_10991 𝔽 Sum.inl) ⊓ S'.aux_sym_254 (aux_sym_10991 𝔽 Sum.inr) :=
    AuxStruct26.Sub.aux_eq_lem_16641 fun x => by
      simp only [AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_iff_lem_49, AuxStruct26.Sub.iff_of_matrix_lem, aux_eq_lem_8387]; rfl
  rw [h, map_inf, st.comap, st.comap, aux_lem_7946, aux_lem_7946]
  refine AuxStruct26.Sub.aux_eq_lem_16641 fun x => ?_
  simp only [AuxStruct26.Sub.aux_iff_lem_49, AuxStruct26.Sub.iff_of_matrix_lem, aux_eq_lem_8387, AuxNs5324.aux_iff_lem_1709, AuxStruct26.Sub.aux_iff_lem_1132]
  rfl

end Stable

theorem aux_eq_lem_8037 {A : aux_sym_279} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.aux_sym_358 (aux_sym_2340 (ι × n) (κ × n)) (aux_sym_279.aux_decl_290 (Equiv.sumProdDistrib ι κ n) X) = A.aux_sym_358 (matrixDef_199 n (aux_sym_2340 ι κ)) X := by
  have h : (matrixDef_199 n (aux_sym_2340 ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm =
      aux_sym_2340 (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [matrixDef_199, aux_sym_2340, eq_comm]
    · simp [matrixDef_199, aux_sym_2340]
  rw [← h]
  exact AuxNs5466.eq_of_matrix_lem_182 _ _ _ _

section AuxNs4519
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

theorem eq_of_matrix_lem_165 [Nonempty n] (g : Matrix κ ι ℤ) : aux_sym_109 (matrixDef_199 n g) = aux_sym_109 g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [matrixDef_199, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (matrixDef_199 n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [matrixDef_199]

omit [Fintype κ] in
theorem matrix_eq_lem_46 (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrixDef_199 n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixDef_199, ite_mul]

omit [Fintype κ] in
theorem matrix_injective_lem_25 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixDef_199 n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← matrix_eq_lem_46, ← matrix_eq_lem_46, h]
  exact congrFun (hg h') i

theorem card_eq_of_matrix_lem_2 (g : Matrix κ ι ℤ) : matrixLogFinsetDef (matrixDef_199 n g) = Fintype.card n * matrixLogFinsetDef g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => matrixDef_199 n g (k, a) q ≠ 0).card =
      (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixDef_199]
    · intro i h
      simp_all [matrixDef_199]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixDef_199]
    · intro i _
      rfl
  unfold matrixLogFinsetDef
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end AuxNs4519

section AuxNs6888
variable {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : AuxNs4244 A 𝔽} (aux_sym_8134 : NumberFieldMatrixFinrankStruct (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include aux_sym_8134

theorem ne_of_matrix_lem_4 (d : AuxNs273 A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.AuxNs457 S) : B.auxDef_10820 t S ≠ ∞ := by
  have h := d.summable (matrixDef_199 (Fin (finrank ℚ 𝔽)) t) (aux_sym_8134.st.e ι S) (aux_sym_8134.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.auxDef_10820 (matrixDef_199 (Fin (finrank ℚ 𝔽)) t) (aux_sym_8134.st.e ι S) = finrank ℚ 𝔽 * B.auxDef_10820 t S := by
    simp only [aux_sym_279.auxDef_10820, ← aux_sym_8134.tau, AuxNs4244.auxDef_10820, ← ENNReal.tsum_mul_left]
    congr 1
    funext ℓ
    ring
  intro htop
  rw [e, htop, ENNReal.mul_top hd] at h
  exact h rfl
end AuxNs6888

section Integral
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽))
  {ι κ : Type} [Fintype ι]

def aux_sym_5832 (g : Matrix κ ι (𝓞 𝔽)) : Matrix (κ × n) (ι × n) ℤ :=
  Matrix.of fun k i => Algebra.leftMulMatrix ω (g k.1 i.1) k.2 i.2

omit [Fintype ι] [DecidableEq n] in
theorem aux_eq_lem_6228 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]

omit [Fintype ι] in
theorem eq_of_matrix_lem_38 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    aux_decl_46 b (aux_sym_137 g) = aux_sym_9362 ℚ (aux_sym_5832 ω g) := by
  funext k i
  simp only [aux_decl_46, aux_sym_137, aux_sym_9362, aux_sym_5832, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp,
    aux_eq_lem_6228 ω hb]

omit [NumberField 𝔽] in
theorem matrix_sum_eq_lem_13 (g : Matrix κ ι (𝓞 𝔽)) (v : ι × n → ℤ) (k : κ) (a : n) :
    (aux_sym_5832 ω g).mulVec v (k, a) = ω.repr (g.mulVec (fun i => ∑ c, v (i, c) • ω c) k) a := by
  have aux_sym_6589 : ∀ i, ⇑(ω.repr (∑ c, v (i, c) • ω c)) = fun c => v (i, c) := fun i => ω.repr_sum_self _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr ω (g k i) (∑ c, v (i, c) • ω c)) a
  rw [aux_sym_6589] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, aux_sym_5832]

omit [NumberField 𝔽] in
theorem matrix_injective_lem_20 {g : Matrix κ ι (𝓞 𝔽)} (hg : Function.Injective g.mulVec) :
    Function.Injective (aux_sym_5832 ω g).mulVec := by
  intro v w h
  have hu : (fun i => ∑ c, v (i, c) • ω c) = fun i => ∑ c, w (i, c) • ω c := by
    apply hg
    funext k
    apply ω.repr.injective
    ext a
    rw [← matrix_sum_eq_lem_13, ← matrix_sum_eq_lem_13, h]
  funext ⟨i, c⟩
  have := congrArg (fun x => ω.repr x c) (congrFun hu i)
  simpa only [ω.repr_sum_self] using this
end Integral

section Bounds

theorem card_le_of_matrix_lem_2 {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    matrixLogFinsetDef g ≤ Fintype.card κ * Real.log (1 + Fintype.card ι) := by
  classical
  unfold matrixLogFinsetDef
  calc _ ≤ ∑ _k : κ, Real.log (1 + Fintype.card ι) := Finset.sum_le_sum fun k _ =>
        Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Finset.card_le_univ _)
    _ = _ := by simp

theorem aux_le_lem_7573 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (x : 𝓞 𝔽) : 0 ≤ aux_sym_2211 x :=
  Real.log_nonneg (le_max_left _ _)

theorem aux_le_lem_5758 (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : 0 ≤ numberFieldFinrankLogDef_102 𝔽 := by
  have h : (1 : ℝ) ≤ |(discr 𝔽 : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero 𝔽)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (good : FinrankExpStruct 𝔽 ω)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include good

end Bounds

section Main
variable {A : aux_sym_279} (d : AuxNs273 A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : AuxNs4244 A 𝔽} (good : FinrankExpStruct 𝔽 ω) (aux_sym_8134 : NumberFieldMatrixFinrankStruct (ω := ω) B)

theorem finrank_lt_lem_4 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

end Main

end AuxNs5864

end aux_sym_5167.aux_sym_10058
