import Proofs.Matrix.MatrixDetTraceDefs4

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.S
open Matrix aux_sym_6671 aux_sym_6671.L
open aux_sym_9078 (aux_sym_6975 AuxNs196 aux_sym_2941)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_8656 AuxNs4330 auxDef_11792)
variable {n g r : ℕ} {D : aux_sym_2482 n} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R']

variable (D R) in
def AuxNs30 (χ : aux_sym_3583 n ℚ) : aux_sym_5046 n R := -((aux_sym_918 D R)ᵀ * (of fun a => aux_decl_221 R χ ᵥ* (D.L.c a).map Int.cast) * aux_sym_918 D R)
theorem aux_eq_lem_6858 (χ : aux_sym_3583 n ℚ) : aux_sym_3042 R (AuxNs30 D ℚ χ) = AuxNs30 D R χ := by
  rw [AuxNs30, AuxNs30, ← aux_eq_lem_4477 (R := R)]; ext; simp [aux_sym_3042, mul_apply, vecMul, dotProduct, aux_decl_221]
theorem aux_eq_lem_6191 (χ : aux_sym_3583 n ℚ) (u v : aux_sym_3583 n R) : u ⬝ᵥ AuxNs30 D R χ *ᵥ v = -(aux_decl_221 R χ ⬝ᵥ ad D.L R (aux_sym_918 D R *ᵥ u) *ᵥ aux_sym_918 D R *ᵥ v) := by
  rw [AuxNs30, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad, sum_mulVec,
    dotProduct_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, dotProduct_smul, dotProduct_mulVec]; rfl)
theorem aux_sym_6333 (f : R →+* R') : (J (Fin g) R).map f = J (Fin g) R' := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
theorem eq_of_ring_hom_lem_295 (f : R →+* R') (i j) : f (J (Fin g) R i j) = J (Fin g) R' i j := congrFun (congrFun (aux_sym_6333 f) i) j
theorem aux_eq_lem_12282 (f : R →+* R') (c : R) (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (S : AuxNs4330 r R) :
    (aux_sym_241 c a v S).map f = aux_sym_241 (f c) (a.map f) (v.map f) (S.map f) := by
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective j <;>
    simp [aux_sym_241, aux_sym_2832.aux_sym_7739, eq_of_ring_hom_lem_295, mul_apply, one_apply, apply_ite f]
theorem aux_eq_lem_7659 (f : R →+* R') (p q : aux_sym_8656 g r R) : (aux_sym_6869 p q).map f = aux_sym_6869 (p.map f) (q.map f) := by
  ext; simp [aux_sym_6869, eq_of_ring_hom_lem_295, mul_apply]
theorem aux_lem_6188 (x : aux_sym_3583 n R) : aux_sym_8248 D R (AuxNs49 D R *ᵥ x) = aux_sym_8248 D R x := by
  conv_rhs => rw [← aux_decl_456 (D := D) x, aux_sym_8248, add_dotProduct, add_dotProduct, ← aux_sym_8248, ← aux_sym_8248, ← aux_sym_8248, aux_eq_zero_lem_767 (aux_sym_341 x), aux_eq_zero_lem_767 (aux_sym_1112 x), add_zero, add_zero]

structure aux_sym_9860 (D : aux_sym_2482 n) (g r : ℕ) where
  χ : Fin r → aux_sym_3583 n ℚ
  E : Fin r → Matrix (aux_sym_6975 g) (Fin n) ℚ
  F : Fin r → Matrix (Fin n) (aux_sym_6975 g) ℚ
  one : ∑ j, E j * F j = 1
  aux_sym_7073 : ∀ i j, F i * E j = if i = j then aux_sym_918 D ℚ else 0
  aux_sym_4243 : ∀ i j, (E i)ᵀ * J (Fin g) ℚ * E j = if i = j then AuxNs30 D ℚ (χ j) else 0
theorem aux_eq_lem_14881 {J₀ : aux_sym_3583 n ℝ} (h : AuxNs94 D J₀) (χ : Fin r → aux_sym_3583 n ℚ) (p : ∀ j, aux_sym_7951 D J₀ (aux_decl_221 ℝ (χ j))) :
    ∃ g, ∃ k : aux_sym_9860 D g r, k.χ = χ := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → aux_sym_3583 n ℚ) →ₗ[ℚ] (Fin r → aux_sym_3583 n ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = ∑ j, u j ⬝ᵥ AuxNs30 D ℚ (χ j) *ᵥ v j :=
    ⟨∑ j, (toLinearMap₂' ℚ (AuxNs30 D ℚ (χ j))).compl₁₂ (.proj j) (.proj j), fun u v => by simp [toLinearMap₂'_apply']⟩
  have sg : ∀ j v, Pi.single j (aux_sym_918 D ℚ *ᵥ v) ∈ Submodule.pi Set.univ fun _ : Fin r => G D ℚ 1 := fun j v i _ => by
    by_cases e : i = j <;> simp [e, aux_sym_341]
  obtain ⟨g, b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := eq_zero_of_submodule_linear_map_lem_3 B (fun u v => by
      simp only [hB, aux_eq_lem_6191, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [aux_eq_lem_10312, dotProduct_neg])
    (Submodule.pi Set.univ fun _ => G D ℚ 1) fun v m q => funext fun j => by_contra fun z => by
      have e : AuxNs30 D ℚ (χ j) *ᵥ v j = 0 := dotProduct_self_eq_zero.1 (by
        have := q _ (sg j (AuxNs30 D ℚ (χ j) *ᵥ v j))
        rw [hB, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same, aux_eq_lem_6191, (aux_lem_15571 (aux_sym_341 _)).2.1] at this
        rwa [aux_eq_lem_6191])
      have m' : aux_decl_221 ℝ (v j) ∈ G D ℝ 1 := aux_sym_5801 (Rat.castHom ℝ) (m j trivial)
      have := aux_eq_lem_6191 (D := D) (χ j) (ad D.L ℝ J₀ *ᵥ aux_decl_221 ℝ (v j)) (aux_decl_221 ℝ (v j))
      rw [← aux_eq_lem_6858, aux_sym_4256, e, (aux_lem_15571 m').2.1, (aux_lem_15571 (aux_lem_12509 (j := 0) h.1 m')).2.1, aux_eq_lem_10312 (_ *ᵥ _), dotProduct_neg, neg_neg] at this
      exact (p j _ m' fun c => z (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))).ne (.trans (by simp [dotProduct]) this)
  obtain ⟨F, f1, f2, aux_sym_2616⟩ : ∃ F : Fin r → Matrix (Fin n) (aux_sym_6975 g) ℚ, (∀ j c, F j *ᵥ c ∈ G D ℚ 1) ∧
      (∀ z k, B (b k) z = (∑ j, (F j)ᵀ *ᵥ AuxNs30 D ℚ (χ j) *ᵥ z j) k) ∧ ∑ j, (F j)ᵀ * (AuxNs30 D ℚ (χ j) * F j) = J (Fin g) ℚ :=
    ⟨fun j => of fun a i => b i j a, fun j c => by
      rw [mulVec_eq_sum]; exact sum_mem fun i _ => Submodule.smul_mem _ (c i) (aux_sym_8407 i j trivial) |> (op_smul_eq_smul (c i) (b i j) ▸ ·),
      fun z k => by rw [hB, Finset.sum_apply]; rfl, Matrix.ext fun i k => by rw [← aux_sym_6691, hB, Matrix.sum_apply]; rfl⟩
  have p1 : ∀ j, AuxNs30 D ℚ (χ j) * aux_sym_918 D ℚ = AuxNs30 D ℚ (χ j) ∧ (aux_sym_918 D ℚ)ᵀ * AuxNs30 D ℚ (χ j) = AuxNs30 D ℚ (χ j) := fun j =>
    ⟨aux_lem_10768 fun u v => by rw [← mulVec_mulVec, aux_eq_lem_6191, aux_eq_lem_6191, (aux_lem_15571 (aux_sym_341 _)).2.1], aux_lem_10768 fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, aux_eq_lem_6191, aux_eq_lem_6191, (aux_lem_15571 (aux_sym_341 _)).2.1]⟩
  have aux_sym_4775 : ∀ M : Matrix (aux_sym_6975 g) (Fin n) ℚ, J (Fin g) ℚ * (-J (Fin g) ℚ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, mul_neg, J_squared, neg_neg, Matrix.one_mul]
  have aux_sym_7073 : ∀ i j, F i * (-J (Fin g) ℚ * ((F j)ᵀ * AuxNs30 D ℚ (χ j))) = if i = j then aux_sym_918 D ℚ else 0 := fun i j => aux_eq_lem_4159 fun v => by
    have := congrFun (aux_sym_5404 ((fun i => F i *ᵥ (-J (Fin g) ℚ * ((F j)ᵀ * AuxNs30 D ℚ (χ j))) *ᵥ v) - Pi.single j (aux_sym_918 D ℚ *ᵥ v))
      (sub_mem (fun i _ => f1 i _) (sg j v)) fun k => by
        rw [map_sub, f2, f2, Finset.sum_eq_single j (f := fun i => (F i)ᵀ *ᵥ _ *ᵥ Pi.single (M := fun _ => aux_sym_3583 n ℚ) j _ i)
          (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same]
        simp only [mulVec_mulVec (_ *ᵥ v)]
        rw [← sum_mulVec, aux_sym_2616, mulVec_mulVec, aux_sym_4775, mulVec_mulVec, Matrix.mul_assoc, (p1 j).1, sub_self]) i
    refine (mulVec_mulVec _ _ _).symm.trans ((sub_eq_zero.1 this).trans ?_)
    by_cases e : i = j <;> simp [e]
  refine ⟨g, ⟨χ, fun j => -J (Fin g) ℚ * ((F j)ᵀ * AuxNs30 D ℚ (χ j)), F, ?_, aux_sym_7073, fun i j => ?_⟩, rfl⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, aux_sym_2616, neg_mul, J_squared, neg_neg]
  · rw [Matrix.mul_assoc, aux_sym_4775, ← Matrix.mul_assoc, ← transpose_mul, aux_sym_7073]
    by_cases e : i = j <;> simp [e, eq_comm (a := j), p1]

namespace aux_sym_9860
variable (k : aux_sym_9860 D g r) {x y : aux_sym_3583 n R} {i j : Fin r}
theorem aux_decl_369 (u : aux_sym_6975 g → R) : ∑ j, aux_sym_3042 R (k.E j) *ᵥ aux_sym_3042 R (k.F j) *ᵥ u = u := by
  have := congrArg (Rat.castHom R).mapMatrix k.one
  rw [map_sum, map_one] at this
  simp only [mulVec_mulVec, ← eq_of_matrix_lem_643]
  rw [← sum_mulVec]
  exact (congrArg (· *ᵥ u) this).trans (one_mulVec u)
theorem aux_eq_lem_12591 (x : aux_sym_3583 n R) : aux_sym_3042 R (k.F i) *ᵥ aux_sym_3042 R (k.E j) *ᵥ x = if i = j then aux_sym_918 D R *ᵥ x else 0 := by
  rw [mulVec_mulVec, ← eq_of_matrix_lem_643, k.aux_sym_7073]
  split_ifs
  exacts [by rw [aux_eq_lem_4477], by simp [aux_sym_3042]]
theorem aux_eq_lem_16030 (x y : aux_sym_3583 n R) : (aux_sym_3042 R (k.E i) *ᵥ x) ⬝ᵥ J (Fin g) R *ᵥ aux_sym_3042 R (k.E j) *ᵥ y =
    if i = j then -(aux_decl_221 R (k.χ j) ⬝ᵥ ad D.L R (aux_sym_918 D R *ᵥ x) *ᵥ aux_sym_918 D R *ᵥ y) else 0 := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← aux_sym_6333 (Rat.castHom R)]
  change x ⬝ᵥ (aux_sym_3042 R (k.E i)ᵀ * aux_sym_3042 R _ * _) *ᵥ y = _
  rw [← eq_of_matrix_lem_643, ← eq_of_matrix_lem_643, k.aux_sym_4243]
  split_ifs
  exacts [by rw [aux_eq_lem_6858, aux_eq_lem_6191], by simp [aux_sym_3042]]
theorem aux_sym_2418 (x : aux_sym_3583 n R) : aux_sym_3042 R (k.E j) *ᵥ aux_sym_918 D R *ᵥ x = aux_sym_3042 R (k.E j) *ᵥ x := by
  rw [← k.aux_decl_369 (_ *ᵥ x), Finset.sum_eq_single j (fun i _ e => by simp [k.aux_eq_lem_12591, e, -mulVec_mulVec]) (by simp), k.aux_eq_lem_12591, ite_eq_left rfl]
theorem aux_sym_6514 (u : aux_sym_6975 g → R) : aux_sym_3042 R (k.F j) *ᵥ u ∈ G D R 1 := by
  rw [← k.aux_decl_369 u, mulVec_sum]
  exact sum_mem fun i _ => by rw [k.aux_eq_lem_12591]; split_ifs; exacts [aux_sym_341 _, zero_mem _]
theorem ext1 {M N : AuxNs196 g R} (h : ∀ j, ∀ v ∈ G D R 1, M *ᵥ aux_sym_3042 R (k.E j) *ᵥ v = N *ᵥ aux_sym_3042 R (k.E j) *ᵥ v) : M = N := aux_eq_lem_4159 fun u => by
  rw [← k.aux_decl_369 u, mulVec_sum, mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => h j _ (k.aux_sym_6514 u)
section
variable (R)
def a : aux_sym_3583 n R →ₗ[R] AuxNs196 g R where
  toFun x := ∑ j, aux_sym_3042 R (k.E j) * ad D.L R x * aux_sym_3042 R (k.F j) - aux_sym_8248 D R x • 1
  map_add' x y := by simp only [aux_sym_5935, aux_sym_8248, add_dotProduct, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, add_smul]; abel
  map_smul' c x := by simp [aux_sym_8511, aux_sym_8248, smul_sub, Finset.smul_sum, mul_smul]
def v : aux_sym_3583 n R →ₗ[R] aux_sym_8656 g r R where
  toFun x := of fun i j => (aux_sym_3042 R (k.E j) *ᵥ x) i
  map_add' x y := by ext; simp [mulVec_add]
  map_smul' c x := by ext; simp [mulVec_smul]
def s : aux_sym_3583 n R →ₗ[R] AuxNs4330 r R where
  toFun x := diagonal fun j => 2 * aux_decl_221 R (k.χ j) ⬝ᵥ aux_sym_3199 D R *ᵥ x
  map_add' x y := by simp [mulVec_add, mul_add]
  map_smul' c x := by ext; simp [mulVec_smul, diagonal_apply, mul_left_comm]
def ρ₀ (x : aux_sym_3583 n R) : AuxNs196 (g + r) R := aux_sym_241 (-aux_sym_8248 D R x) (k.a R x) (k.v R x) (k.s R x)
end
theorem aux_sym_378 (M : auxDef_11792) (x y : aux_sym_3583 n R) (t : R) : k.ρ₀ R (x + t • y) = k.ρ₀ R x + t • k.ρ₀ R y := by
  simp only [ρ₀, ((M g r).1 R _ _ _ _ _ _ _ _ _).1, map_add, map_smul, aux_sym_8248, add_dotProduct, smul_dotProduct, smul_eq_mul, neg_add, mul_neg]
variable (R) in
def ρ (M : auxDef_11792) : aux_sym_3583 n R →ₗ[R] AuxNs196 (g + r) R where
  toFun := k.ρ₀ R
  map_add' x y := by simpa using k.aux_sym_378 M x y 1
  map_smul' c x := by simpa [show k.ρ₀ R 0 = 0 by simpa using k.aux_sym_378 M 0 0 (1 : R)] using k.aux_sym_378 M 0 x c
theorem aux_sym_8030 (x : aux_sym_3583 n R) (h : y ∈ G D R 1) :
    k.a R x *ᵥ aux_sym_3042 R (k.E j) *ᵥ y = aux_sym_3042 R (k.E j) *ᵥ ad D.L R (AuxNs49 D R *ᵥ x) *ᵥ y - aux_sym_8248 D R x • aux_sym_3042 R (k.E j) *ᵥ y := by
  change (_ - _ : AuxNs196 g R) *ᵥ _ = _
  rw [sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_single j (fun i _ e => by
    rw [← mulVec_mulVec, k.aux_eq_lem_12591, ite_eq_right e, mulVec_zero]) (by simp), ← mulVec_mulVec, k.aux_eq_lem_12591, ite_eq_left rfl, ← mulVec_mulVec,
    (aux_lem_15571 h).2.1, ← k.aux_sym_2418, (aux_sym_2134 x y).2.1, (aux_lem_15571 h).1, (aux_lem_15571 h).2.1, mulVec_zero, add_zero]
theorem aux_decl_275 (x : aux_sym_3583 n R) : k.a R (AuxNs49 D R *ᵥ x) = k.a R x := k.ext1 fun _ _ h => by rw [k.aux_sym_8030 _ h, k.aux_sym_8030 _ h, aux_lem_6188, (aux_eq_zero_lem_1977 (aux_lem_419 x)).1]
theorem aux_decl_395 (x : aux_sym_3583 n R) : k.v R (aux_sym_918 D R *ᵥ x) = k.v R x := Matrix.ext fun i _ => congrFun (k.aux_sym_2418 x) i
theorem aux_decl_131 (x : aux_sym_3583 n R) : k.s R (aux_sym_3199 D R *ᵥ x) = k.s R x := congrArg diagonal (by rw [(aux_sym_8228 (aux_sym_1112 x)).2.2])
theorem aux_lem_30172 (w : aux_sym_3053 D) (x : aux_sym_3583 n R) : aux_sym_2941 (k.a R x) := k.ext1 fun j y h => dotProduct_eq _ _ fun u => by
  rw [← k.aux_decl_369 u, dotProduct_sum, zero_mulVec, zero_dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  have m := k.aux_sym_6514 (j := i) u
  rw [dotProduct_comm, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_mulVec, vecMul_transpose, k.aux_sym_8030 _ h,
    k.aux_sym_8030 _ m]
  have := congrArg (aux_decl_221 R (k.χ j) ⬝ᵥ ·) ((aux_sym_211 _ _ _).symm.trans (aux_eq_lem_7754 w (AuxNs49 D R *ᵥ x) (aux_lem_12509 m h)))
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_add, k.aux_eq_lem_16030, aux_lem_6188,
    (aux_lem_15571 h).2.1, (aux_lem_15571 m).2.1, (aux_lem_15571 (aux_lem_12509 (aux_lem_419 x) h)).2.1, (aux_lem_15571 (aux_lem_12509 (aux_lem_419 x) m)).2.1, smul_eq_mul] at this ⊢
  split_ifs
  exacts [by linear_combination -this, by simp]
theorem aux_eq_lem_4042 (x y : aux_sym_3583 n R) : k.a R (ad D.L R x *ᵥ y) = k.a R x * k.a R y - k.a R y * k.a R x := k.ext1 fun j u h => by
  simp only [sub_mulVec, ← mulVec_mulVec, k.aux_sym_8030 _ h, mulVec_sub, mulVec_smul, k.aux_sym_8030 _ (aux_lem_12509 (aux_lem_419 _) h), aux_eq_zero_lem_352, (aux_sym_2134 x y).1, aux_eq_lem_5927]
  module
theorem aux_lem_9634 (x y : aux_sym_3583 n R) : k.v R (ad D.L R x *ᵥ y) =
    k.a R x * k.v R y - k.a R y * k.v R x + -aux_sym_8248 D R y • k.v R x - -aux_sym_8248 D R x • k.v R y := Matrix.ext fun i j => congrFun (show
      aux_sym_3042 R (k.E j) *ᵥ ad D.L R x *ᵥ y = k.a R x *ᵥ aux_sym_3042 R (k.E j) *ᵥ y - k.a R y *ᵥ aux_sym_3042 R (k.E j) *ᵥ x + -aux_sym_8248 D R y • aux_sym_3042 R (k.E j) *ᵥ x -
        -aux_sym_8248 D R x • aux_sym_3042 R (k.E j) *ᵥ y by
    rw [← k.aux_sym_2418, ← k.aux_sym_2418 x, ← k.aux_sym_2418 y, k.aux_sym_8030 _ (aux_sym_341 _), k.aux_sym_8030 _ (aux_sym_341 _), (aux_sym_2134 x y).2.1, aux_eq_lem_10312 (aux_sym_918 D R *ᵥ x), mulVec_add, mulVec_neg]
    module) i
theorem aux_lem_16305 (w : aux_sym_3053 D) (x y : aux_sym_3583 n R) : k.s R (ad D.L R x *ᵥ y) =
    aux_sym_6869 (k.v R x) (k.v R y) + (2 * -aux_sym_8248 D R y) • k.s R x - (2 * -aux_sym_8248 D R x) • k.s R y := Matrix.ext fun i j => by
  have e : ∀ x y, ((k.v R x)ᵀ * J (Fin g) R * k.v R y) i j = _ := fun x y =>
    (congrFun (congrFun (Matrix.mul_assoc _ _ _) i) j).trans (k.aux_eq_lem_16030 x y)
  simp only [aux_sym_6869, s, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, e, LinearMap.coe_mk, AddHom.coe_mk, diagonal_apply,
    (aux_sym_2134 x y).2.2, aux_eq_lem_10312 (aux_sym_3199 D R *ᵥ x), aux_eq_lem_10312 (aux_sym_918 D R *ᵥ y), aux_eq_lem_7754 w _ (aux_sym_1112 _), aux_lem_6188, dotProduct_add, dotProduct_neg, dotProduct_smul,
    smul_eq_mul]
  split_ifs with c
  exacts [by subst c; ring, by simp]
theorem aux_eq_lem_2228 (M : auxDef_11792) (w : aux_sym_3053 D) (x y : aux_sym_3583 n R) : k.ρ R M (ad D.L R x *ᵥ y) = k.ρ R M x * k.ρ R M y - k.ρ R M y * k.ρ R M x := by
  refine Eq.trans ?_ (((M g r).1 R _ _ 0 _ _ _ _ _ _).2.2.2.2 (k.aux_lem_30172 w x) (k.aux_lem_30172 w y)).symm
  rw [← k.aux_eq_lem_4042, ← k.aux_lem_9634, ← k.aux_lem_16305 w, ← neg_zero, ← aux_eq_zero_lem_352 (D := D) x y]; rfl
variable (f : R →+* R')
theorem aux_lem_20448 (x : aux_sym_3583 n R) : (k.a R x).map f = k.a R' (f ∘ x) := by
  change f.mapMatrix (_ - _) = _ - _
  rw [map_sub, map_sum, ← aux_eq_lem_4965]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [← eq_of_ring_hom_lem_161 f, ← eq_of_ring_hom_lem_161 f, ← aux_eq_lem_10227, ← Matrix.map_mul, ← Matrix.map_mul]; rfl
  · ext; simp [one_apply, apply_ite f]
theorem aux_eq_lem_11887 (x : aux_sym_3583 n R) : (k.v R x).map f = k.v R' (f ∘ x) :=
  Matrix.ext fun i j => (f.map_mulVec _ x i).trans (by rw [eq_of_ring_hom_lem_161]; rfl)
theorem aux_eq_lem_5415 (x : aux_sym_3583 n R) : (k.s R x).map f = k.s R' (f ∘ x) := (diagonal_map f.map_zero).trans (congrArg diagonal (funext fun j => by
  rw [map_mul, map_ofNat, f.map_dotProduct, eq_of_ring_hom_lem_252, ← aux_eq_lem_9379 f, ← funext (f.map_mulVec _ x)]; rfl))
theorem sum_eq_lem_586 (M : auxDef_11792) (x : aux_sym_3583 n R) : ∑ i, x i • aux_sym_3042 R (k.ρ ℚ M (Pi.single i 1)) = k.ρ R M x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← show Rat.castHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun j => by by_cases e : j = i <;> simp [e]]
  exact congrArg _ ((aux_eq_lem_12282 (Rat.castHom R) _ _ _ _).trans (by rw [map_neg, aux_eq_lem_4965, aux_lem_20448, aux_eq_lem_11887, aux_eq_lem_5415]; rfl))
end aux_sym_9860
end AuxNs1671.S
