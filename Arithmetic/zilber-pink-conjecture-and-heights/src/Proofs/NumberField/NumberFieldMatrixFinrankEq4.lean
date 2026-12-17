import Proofs.NumberField.NumberFieldMatrixFinrank17
import Proofs.Matrix.MatrixSubmoduleLinearMapEq23
import Proofs.Matrix.MatrixDetSubmoduleEq23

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

theorem aux_eq_lem_7145 (e : ι ≃ κ) : aux_decl_46 b (aux_sym_2775 𝔽 e) = aux_sym_2775 ℚ (e.prodCongr (Equiv.refl n)) := by
  rw [← aux_eq_lem_14830, eq_of_matrix_lem_702, aux_eq_lem_13901, aux_eq_lem_14830]
end Regular

section Stable
variable {A : aux_sym_279} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : aux_sym_3844.{0} 𝔽} (st : AuxNs4089 b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem eq_of_matrix_lem_706 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (aux_sym_9362 𝔽 t)) = aux_sym_279.aux_sym_4418 (matrixDef_199 n t) (st.e ι S) := by
  rw [st.map, eq_of_matrix_lem_702]

theorem aux_eq_lem_15605 (e : ι ≃ κ) (S : N.Sub ι) :
    st.e κ (S.map (aux_sym_2775 𝔽 e)) = aux_sym_279.aux_decl_290 (e.prodCongr (Equiv.refl n)) (st.e ι S) := by
  rw [st.map, aux_eq_lem_7145]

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

theorem aux_eq_lem_15393 (S : N.Sub (ι ⊕ κ)) :
    st.e κ (S.aux_sym_254 (aux_sym_9362 𝔽 (aux_sym_8832 ι κ))) = aux_sym_279.flat (aux_sym_279.aux_decl_290 (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.comap, eq_of_matrix_lem_702]
  refine AuxStruct26.Sub.aux_eq_lem_16641 fun y => ?_
  simp only [AuxStruct26.Sub.iff_of_matrix_lem, eq_of_matrix_lem_711, AuxNs5324.aux_eq_lem_13923, AuxNs5324.aux_iff_lem_1709]
  refine Iff.of_eq (congrArg (fun z => z ∈ (st.e (ι ⊕ κ) S).1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

theorem aux_eq_lem_541 (S : N.Sub (ι ⊕ κ)) :
    st.e ι (S.map (aux_sym_9362 𝔽 (aux_sym_2340 ι κ))) = aux_sym_279.aux_sym_8652 (aux_sym_279.aux_decl_290 (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.map, eq_of_matrix_lem_702]
  refine AuxStruct26.Sub.aux_eq_lem_16641 fun y => ?_
  rw [AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.aux_sym_206]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), AuxNs5324.aux_iff_lem_1709.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [eq_of_matrix_lem_711, AuxNs5324.aux_eq_lem_11123]
  · rintro ⟨x, hx, rfl⟩
    rw [AuxNs5324.aux_iff_lem_1709] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [eq_of_matrix_lem_711, AuxNs5324.aux_eq_lem_11123]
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

theorem finrank_eq_of_matrix_lem_3 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.aux_sym_358 (matrixDef_199 (Fin (finrank ℚ 𝔽)) t) (aux_sym_8134.st.e ι S) = finrank ℚ 𝔽 * B.aux_sym_358 t S := by
  simp only [aux_sym_279.aux_sym_358, aux_sym_279.eq_of_matrix_lem_838, ← aux_sym_8134.tau, ENNReal.toReal_mul, ENNReal.toReal_natCast, AuxNs4244.aux_sym_358,
    ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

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

omit [Fintype ι] [Fintype κ] in
theorem exp_le_of_matrix_finrank_lem (g : Matrix κ ι (𝓞 𝔽)) (k : κ × Fin (finrank ℚ 𝔽)) (i : ι × Fin (finrank ℚ 𝔽)) :
    |(aux_sym_5832 ω g k i : ℝ)| ≤ finrankExpLogDef 𝔽 ^ 2 * Real.exp (numberFieldFinrankLogDef_102 𝔽) * Real.exp (aux_sym_2211 (g k.1 i.1)) := by
  simp only [aux_sym_5832, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul]
  refine (good.fld_2188 _ _).trans ?_
  have h1 : house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) ≤ house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽) := by
    push_cast
    exact house_mul_le _ _
  have h2 := good.aux_sym_7599 i.2
  have h3 : house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) ≤ Real.exp (aux_sym_2211 (g k.1 i.1)) := by
    rw [aux_sym_2211, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have hB : 0 ≤ finrankExpLogDef 𝔽 := (Real.exp_pos _).le
  calc finrankExpLogDef 𝔽 * house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽)
      ≤ finrankExpLogDef 𝔽 * (house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽)) :=
        mul_le_mul_of_nonneg_left h1 hB
    _ ≤ finrankExpLogDef 𝔽 * (Real.exp (aux_sym_2211 (g k.1 i.1)) * (finrankExpLogDef 𝔽 * Real.exp (numberFieldFinrankLogDef_102 𝔽))) := by
        gcongr
        exact house_nonneg _
    _ = _ := by ring

theorem log_le_of_matrix_lem_7 [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 𝔽)) (c : ℝ) (hc : ∀ k i, aux_sym_2211 (g k i) ≤ c) :
    Real.log (aux_sym_109 (aux_sym_5832 ω g)) ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + numberFieldFinrankLogDef_102 𝔽 := by
  have hD : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (aux_le_lem_7573 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + numberFieldFinrankLogDef_102 𝔽 := by
    have := aux_le_lem_5758 𝔽
    positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × Fin (finrank ℚ 𝔽)) × (ι × Fin (finrank ℚ 𝔽)) => (aux_sym_5832 ω g p.1 p.2).natAbs)
  rw [aux_sym_109, hp]
  rcases Nat.eq_zero_or_pos (aux_sym_5832 ω g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (exp_le_of_matrix_finrank_lem good g p.1 p.2).trans ?_
  rw [finrankExpLogDef, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [hc p.1.1 p.2.1])
end Bounds

section Main
variable {A : aux_sym_279} (d : AuxNs273 A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : AuxNs4244 A 𝔽} (good : FinrankExpStruct 𝔽 ω) (aux_sym_8134 : NumberFieldMatrixFinrankStruct (ω := ω) B)

theorem finrank_lt_lem_4 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

include aux_sym_8134 in
theorem eq_of_matrix_lem_817 {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) :
    aux_sym_8134.st.e ι (S.map (aux_sym_137 g)) = aux_sym_279.aux_sym_4418 (aux_sym_5832 ω g) (aux_sym_8134.st.e ι S) := by
  rw [aux_sym_8134.st.map, eq_of_matrix_lem_38 ω aux_sym_8134.b_eq]

include d good aux_sym_8134 in
theorem finrank_log_le_of_matrix_lem_3 {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) (c : ℝ) (hS : B.AuxNs457 S)
    (hg : Function.Injective g.mulVec) (hc : ∀ k i, aux_sym_2211 (g k i) ≤ c) :
    d.deg (aux_sym_8134.st.e ι S) / finrank ℚ 𝔽 - Fintype.card ι * (c + aux_sym_9469 𝔽 + Real.log (1 + Fintype.card ι)) ≤
      d.deg (aux_sym_8134.st.e ι (S.map (aux_sym_137 g))) / finrank ℚ 𝔽 := by
  have hD := finrank_lt_lem_4 (𝔽 := 𝔽)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (aux_sym_137 g) : B.M.Sub ι) = S := AuxStruct26.Sub.aux_eq_lem_16641 fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set X := aux_sym_8134.st.e ι S
  set D : ℝ := (finrank ℚ 𝔽 : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ 𝔽)) ^ 2
  have hX := aux_sym_8134.word ι S hS
  have h := d.aux_sym_4418 (aux_sym_5832 ω g) X hX (matrix_injective_lem_20 ω hg)
  rw [← eq_of_matrix_lem_817 aux_sym_8134] at h
  have h_step_13495 := AuxNs5466.aux_le_lem_8962 (aux_sym_5832 ω g) hX
  have hlg : aux_sym_3844.aux_sym_6360 X ≤ m * D := by
    refine (aux_sym_3844.aux_sym_4351.monotone le_top).trans_eq ?_
    rw [aux_sym_3844.aux_eq_lem_930, A.mass, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_step_46413 : 0 ≤ Real.log (aux_sym_109 (aux_sym_5832 ω g)) := Real.log_natCast_nonneg _
  have aux_sym_5417 := log_le_of_matrix_lem_7 good g c hc
  have aux_sym_6613 := card_le_of_matrix_lem_2 (aux_sym_5832 ω g)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at aux_sym_6613
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := 𝔽))
  have hsplit : Real.log (1 + m * D) ≤ Real.log (1 + m) + Real.log D := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hs : Real.log D ≤ s := by nlinarith [sq_nonneg (Real.log D + 1 / 2)]
  have aux_sym_8200 : aux_sym_3844.aux_sym_6360 X * Real.log (aux_sym_109 (aux_sym_5832 ω g)) ≤
      m * D * (c + 8 * s + numberFieldFinrankLogDef_102 𝔽) :=
    mul_le_mul hlg aux_sym_5417 h_step_46413 (by positivity)
  have h_step_23288 : 0 ≤ m * D := by positivity
  have h_step_45622 : matrixLogFinsetDef (aux_sym_5832 ω g) ≤ m * D * (Real.log (1 + m) + s) := by
    have h2 : Real.log (1 + m) + Real.log D ≤ Real.log (1 + m) + s := by linarith
    exact aux_sym_6613.trans (mul_le_mul_of_nonneg_left (hsplit.trans h2) h_step_23288)
  rw [div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
  unfold aux_sym_9469
  nlinarith

include d good aux_sym_8134 in
def finrankFinsetDef : NumberFieldMatrixLogStruct d B where
  deg S := d.deg (aux_sym_8134.st.e _ S) / finrank ℚ 𝔽
  summable t S hS := ne_of_matrix_lem_4 aux_sym_8134 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (aux_sym_8134.word _ S hS)) (Nat.cast_nonneg _)
  aux_sym_6126 S S' hS hS' := by
    rw [aux_lem_7366 aux_sym_8134.st, d.reindex _ _ (aux_sym_279.aux_lem_33532 (aux_sym_8134.word _ S hS) (aux_sym_8134.word _ S' hS')),
      d.aux_sym_6126 _ _ (aux_sym_8134.word _ S hS) (aux_sym_8134.word _ S' hS'), add_div]
  reindex e S hS := by
    rw [aux_eq_lem_15605 aux_sym_8134.st, d.reindex _ _ (aux_sym_8134.word _ S hS)]
  act g := fun S hS => by
    rw [aux_sym_8134.act, d.act _ _ (aux_sym_8134.word _ S hS)]
  aux_sym_4418 g S hS hg := by
    have hD := finrank_lt_lem_4 (𝔽 := 𝔽)
    have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
    have h := d.aux_sym_4418 (matrixDef_199 (Fin (finrank ℚ 𝔽)) g) (aux_sym_8134.st.e _ S) (aux_sym_8134.word _ S hS) (matrix_injective_lem_25 hg)
    rw [← eq_of_matrix_lem_706 aux_sym_8134.st, eq_of_matrix_lem_165, card_eq_of_matrix_lem_2, finrank_eq_of_matrix_lem_3 aux_sym_8134, aux_sym_8134.st.aux_sym_6360, Fintype.card_fin] at h
    rw [div_add' _ _ _ hD.ne', div_sub' hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  cut S hS := by
    have hD := finrank_lt_lem_4 (𝔽 := 𝔽)
    have hX := aux_sym_8134.word _ S hS
    have h := d.cut _ (aux_sym_279.of_matrix_lem_316 (aux_sym_2775 ℚ (Equiv.sumProdDistrib _ _ (Fin (finrank ℚ 𝔽)))) hX)
    rw [d.reindex _ _ hX, aux_eq_lem_8037, finrank_eq_of_matrix_lem_3 aux_sym_8134, ← aux_eq_lem_15393 aux_sym_8134.st, ← aux_eq_lem_541 aux_sym_8134.st] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  matrix_fld_5 g S c hS hg hc := finrank_log_le_of_matrix_lem_3 d good aux_sym_8134 g S c hS hg hc
  fld_1886 U hU := by
    rw [aux_sym_8134.aux_sym_2495, AuxNs5324.sum_eq_lem_175 d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(finrank_lt_lem_4 (𝔽 := 𝔽)).ne']
end Main

end AuxNs5864

theorem aux_lem_16174 : numberFieldFinrankDef_45 := fun _A d h_step_11374 _ _ _ω _B good aux_sym_8134 =>
  ⟨AuxNs5864.finrankFinsetDef d good aux_sym_8134⟩

end aux_sym_5167.aux_sym_10058
