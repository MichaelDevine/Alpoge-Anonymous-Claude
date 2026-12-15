import Proofs.MatrixLinear.PolynomialRingsNs106LinearBox
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal

section Linear
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem matrix_linear_mem_of_submodule_lem_96 {U : Submodule k V} {U' : Submodule k V'} {u : V} {q : V'} (hu : u ∈ U) (hq : q ∈ U') :
    u ⊗ₜ[k] q ∈ box U U' := Submodule.apply_mem_map₂ (TensorProduct.mk k V V') hu hq

theorem matrix_linear_prop_of_submodule_lem_96 {U : Submodule k V} {U' : Submodule k V'} {p : V ⊗[k] V' → Prop}
    (tmul : ∀ u ∈ U, ∀ q ∈ U', p (u ⊗ₜ[k] q)) (add : ∀ s t, p s → p t → p (s + t)) {s : V ⊗[k] V'}
    (hs : s ∈ box U U') : p s := by
  refine Submodule.iSup_induction _ (motive := p) hs ?_ ?_ add
  · rintro u _ ⟨q, hq, rfl⟩
    exact tmul u u.2 q hq
  · simpa using tmul 0 U.zero_mem 0 U'.zero_mem

theorem matrix_linear_subset_lem_60 {U W : Submodule k V} {U' W' : Submodule k V'} (h : U ≤ W) (h' : U' ≤ W') : box U U' ≤ box W W' :=
  Submodule.map₂_le_map₂ h h'

theorem submodule_abs_mem_lem_24 (s : V ⊗[k] V') : s ∈ box (⊤ : Submodule k V) (⊤ : Submodule k V') := by
  induction s using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul u q => exact matrix_linear_mem_of_submodule_lem_96 trivial trivial
  | add s t hs ht => exact Submodule.add_mem _ hs ht

theorem matrix_linear_mem_lem_266 {A : Set V} {A' : Set V'} {u : V} {q : V'} (hu : u ∈ A) (hq : q ∈ A') :
    u ⊗ₜ[k] q ∈ sums k A A' := AddSubgroup.subset_closure ⟨u, hu, q, hq, rfl⟩

theorem matrix_linear_prop_lem_1414 {A : Set V} {A' : Set V'} {p : V ⊗[k] V' → Prop}
    (tmul : ∀ u ∈ A, ∀ q ∈ A', p (u ⊗ₜ[k] q)) (zero : p 0) (add : ∀ s t, p s → p t → p (s + t))
    (neg : ∀ s, p s → p (-s)) {s : V ⊗[k] V'} (hs : s ∈ sums k A A') : p s := by
  induction hs using AddSubgroup.closure_induction with
  | mem _ h => obtain ⟨u, hu, q, hq, rfl⟩ := h; exact tmul u hu q hq
  | zero => exact zero
  | add s t _ _ hs ht => exact add s t hs ht
  | neg s _ hs => exact neg s hs

theorem matrix_linear_eq_zero_lem_1150 {A B : Set V} {A' B' : Set V'} (h : A ⊆ B) (h' : A' ⊆ B') : sums k A A' ≤ sums k B B' :=
  AddSubgroup.closure_mono (Set.image2_subset h h')

variable {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}

theorem matrix_linear_eq_zero_lem_134 (h : MatrixLinearNs1310 b ν e) : ν 0 = 0 := by
  have := h 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero] at this
  rw [this]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) zero_le

theorem matrix_linear_eq_lem_1930 (h : MatrixLinearNs1310 b ν e) (c : k) (l : Fin r) : ν (c • e l) = b c := by
  classical
  have := h (Pi.single l c)
  rw [Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp), Pi.single_eq_same] at this
  rw [this]
  refine le_antisymm (Finset.sup_le fun m _ => ?_) ?_
  · by_cases hm : m = l
    · subst hm; simp
    · simp [hm]
  · simpa using Finset.le_sup (f := fun m => b ((Pi.single l c : Fin r → k) m)) (Finset.mem_univ l)

theorem sum_le_lem_1328 (h : MatrixLinearNs1310 b ν e) (l : Fin r) : ν (e l) = 1 := by simpa using matrix_linear_eq_lem_1930 h 1 l

theorem sum_le_lem_1456 (h : MatrixLinearNs1310 b ν e) (a : Fin r → k) (l : Fin r) : b (a l) ≤ ν (∑ m, a m • e m) := by
  rw [h a]
  exact Finset.le_sup (f := fun m => b (a m)) (Finset.mem_univ l)

theorem lin_indep_eq_lem_92 (h : MatrixLinearNs1310 b ν e) : LinearIndependent k e := by
  rw [Fintype.linearIndependent_iff]
  intro a ha l
  have := sum_le_lem_1456 h a l
  rw [ha, matrix_linear_eq_zero_lem_134 h] at this
  simpa using this

end Linear

theorem artin_galois_le_lem_1172 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y := by
  unfold matrixLinearDef_900
  rw [NNReal.coe_mul, Real.log_mul (by simpa using hx) (by simpa using hy)]
  ring

theorem card_eq_lem_550 (x : ℝ≥0) (n : ℕ) : matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x := by
  unfold matrixLinearDef_900
  rw [NNReal.coe_pow, Real.log_pow]
  ring

theorem log_eq_zero_lem_40 {x y : ℝ≥0} (hx : x ≠ 0) (h : x ≤ y) : matrixLinearDef_900 y ≤ matrixLinearDef_900 x :=
  neg_le_neg (Real.log_le_log (by simpa using pos_iff_ne_zero.2 hx) (by exact_mod_cast h))

theorem matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 1 = 0 := by simp [matrixLinearDef_900]

theorem matrix_le_lem_220 {x : ℝ≥0} (h : x ≤ 1) : 0 ≤ matrixLinearDef_900 x :=
  neg_nonneg.2 (Real.log_nonpos x.2 (by exact_mod_cast h))

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem matrix_linear_eq_lem_5928 (D : Derivation k F F) (i : ℕ) (u q : F) : artinGaloisDef_1108 D i (u ⊗ₜ[k] q) = u * D^[i] q := by
  simp [artinGaloisDef_1108, Module.End.pow_apply]

theorem abs_iff_lem_26 (D : Derivation k F F) (i : ℕ) (f : F) (s : F ⊗[k] F) : artinGaloisDef_1108 D i (f • s) = f * artinGaloisDef_1108 D i s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul u q => rw [smul_tmul', matrix_linear_eq_lem_5928, matrix_linear_eq_lem_5928, smul_eq_mul, mul_assoc]
  | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, mul_add]

theorem mvpoly_poly_submodule_eq_zero_lem {D : Derivation k F F} {i : ℕ} {s : F ⊗[k] F} : s ∈ matrix_det_eq_lem_252 D i ↔ ∀ j < i, artinGaloisDef_1108 D j s = 0 := by
  simp [matrix_det_eq_lem_252, Submodule.mem_iInf]

theorem polynomial_rings_le_of_mvpoly_poly_lem_182 (D : Derivation k F F) : matrix_det_eq_lem_252 D 0 = ⊤ := by
  ext s
  simp [mvpoly_poly_submodule_eq_zero_lem]

theorem submodule_le_lem_148 (D : Derivation k F F) (i : ℕ) : matrix_det_eq_lem_252 D (i + 1) = matrix_det_eq_lem_252 D i ⊓ LinearMap.ker (artinGaloisDef_1108 D i) := by
  ext s
  simp only [mvpoly_poly_submodule_eq_zero_lem, Submodule.mem_inf, LinearMap.mem_ker, Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun h => ⟨fun j hj => h j (Or.inl hj), h i (Or.inr rfl)⟩,
    fun h j hj => hj.elim (h.1 j) fun e => e ▸ h.2⟩

theorem mvpoly_poly_le_lem_170 (D : Derivation k F F) {i j : ℕ} (h : i ≤ j) : matrix_det_eq_lem_252 D j ≤ matrix_det_eq_lem_252 D i :=
  fun _ hs => mvpoly_poly_submodule_eq_zero_lem.2 fun m hm => mvpoly_poly_submodule_eq_zero_lem.1 hs m (hm.trans_le h)

theorem matrix_linear_mem_lem_360 {D : Derivation k F F} {i : ℕ} (f : F) {s : F ⊗[k] F} (hs : s ∈ matrix_det_eq_lem_252 D i) : f • s ∈ matrix_det_eq_lem_252 D i :=
  mvpoly_poly_submodule_eq_zero_lem.2 fun j hj => by rw [abs_iff_lem_26, mvpoly_poly_submodule_eq_zero_lem.1 hs j hj, mul_zero]

theorem submodule_abs_mem_lem_40 (f : F) (s : F ⊗[k] F) : f • s = f ⊗ₜ[k] (1 : F) * s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul u q => simp [smul_tmul']
  | add s t hs ht => rw [smul_add, mul_add, hs, ht]

theorem matrix_linear_mem_lem_1666 {U U' W W' : Submodule k F} {u u' : F} (h : ∀ f ∈ U, u * f ∈ W) (h' : ∀ f ∈ U', u' * f ∈ W')
    {s : F ⊗[k] F} (hs : s ∈ box U U') : u ⊗ₜ[k] u' * s ∈ box W W' := by
  refine matrix_linear_prop_of_submodule_lem_96 (p := fun s => u ⊗ₜ[k] u' * s ∈ box W W') (fun f hf q hq => ?_) (fun s t hs ht => ?_) hs
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact matrix_linear_mem_of_submodule_lem_96 (h f hf) (h' q hq)
  · rw [mul_add]
    exact Submodule.add_mem _ hs ht

theorem matrix_linear_mem_of_submodule_lem_98 {U U' W : Submodule k F} {u : F} (h : ∀ f ∈ U, u * f ∈ W) {s : F ⊗[k] F} (hs : s ∈ box U U') :
    u • s ∈ box W U' := by
  rw [submodule_abs_mem_lem_40]
  exact matrix_linear_mem_lem_1666 h (fun f hf => by simpa using hf) hs

theorem matrix_linear_mem_lem_126 {A A' B B' : Set F} {u u' : F} (h : ∀ f ∈ A, u * f ∈ B) (h' : ∀ f ∈ A', u' * f ∈ B')
    {s : F ⊗[k] F} (hs : s ∈ sums k A A') : u ⊗ₜ[k] u' * s ∈ sums k B B' := by
  refine matrix_linear_prop_lem_1414 (p := fun s => u ⊗ₜ[k] u' * s ∈ sums k B B') (fun f hf q hq => ?_) ?_ (fun s t hs ht => ?_)
    (fun s hs => ?_) hs
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact matrix_linear_mem_lem_266 (h f hf) (h' q hq)
  · simp
  · rw [mul_add]
    exact AddSubgroup.add_mem _ hs ht
  · rw [mul_neg]
    exact AddSubgroup.neg_mem _ hs

theorem witt_subspace_le_lem_1044 (E E' : SchemesCurvesNs8 k F) : (E + E').deg_ne_lem = E.deg_ne_lem + E'.deg_ne_lem :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem polynomial_rings_eq_lem_1690 (P : Place k F) (n : ℤ) : SchemesCurvesNs8.deg_ne_lem (Finsupp.single P n) = n := Finsupp.sum_single_index rfl

noncomputable def matrixLinearDef_742 : SchemesCurvesNs8 k F →+ ℤ := AddMonoidHom.mk' SchemesCurvesNs8.deg_ne_lem witt_subspace_le_lem_1044

theorem prime_supp_sum_eq_zero_lem : SchemesCurvesNs8.deg_ne_lem (0 : SchemesCurvesNs8 k F) = 0 := map_zero (matrixLinearDef_742 (k := k) (F := F))

theorem matrix_linear_eq_lem_5160 (E : SchemesCurvesNs8 k F) : (-E).deg_ne_lem = -E.deg_ne_lem := map_neg matrixLinearDef_742 E

theorem tot_deg_le_of_mvpoly_poly_lem_258 (E E' : SchemesCurvesNs8 k F) : (E - E').deg_ne_lem = E.deg_ne_lem - E'.deg_ne_lem := map_sub matrixLinearDef_742 E E'

theorem matrix_linear_eq_lem_10116 (n : ℤ) (E : SchemesCurvesNs8 k F) : (n • E).deg_ne_lem = n * E.deg_ne_lem := map_zsmul matrixLinearDef_742 n E

theorem artin_galois_eq_lem_1044 {P P' : Place k F} (h : P.R = P'.R) : P = P' := by
  cases P
  cases P'
  congr

theorem matrix_linear_eq_lem_294 (D : Derivation k F F) : ConvexMeasureNs256 (0 : Derivation ℤ k k) (D.restrictScalars ℤ) := fun c => by
  simp

namespace MatrixLinearLinearNs
variable {X : Frame k F} (Q : MatrixLinearLinearNs X)

theorem matrix_linear_eq_lem_6696 (u q : F) : Q.ι (u ⊗ₜ[k] q) = algebraMap Q.Φ Q.G (Q.i u) * Q.j q := rfl

theorem matrix_linear_eq_lem_180 (f : F) (s : F ⊗[k] F) : Q.ι (f • s) = Q.i f • Q.ι s := by
  rw [submodule_abs_mem_lem_40, map_mul, matrix_linear_eq_lem_6696, map_one, mul_one, Algebra.smul_def]

end MatrixLinearLinearNs

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
