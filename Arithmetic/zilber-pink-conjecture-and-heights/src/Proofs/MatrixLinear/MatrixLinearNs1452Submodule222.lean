import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLinearNs2206
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
variable {ν ρ : Fin l → ℤ} {Λ : ArtinGaloisFramesNs l} {S S' S'' : Set (Fin l → ℤ)} {g g' u : CoreArithmeticNs1920 n R} {y h d : IsPolynomialRingsEqPred490 n R} {k : ℕ}

variable (H R) in
def submoduleDef_222 (S : Set (Fin l → ℤ)) : Submodule R (IsPolynomialRingsEqPred490 n R) where
  carrier := {y | ∀ i, H.wt i ∉ S → y i = 0}
  add_mem' := fun a b i h => by rw [Pi.add_apply, a i h, b i h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ a i h => by rw [Pi.smul_apply, a i h, smul_zero]
variable (H R) in
def CoreArithmeticNs2718 (S : Set (Fin l → ℤ)) : Submonoid (CoreArithmeticNs1920 n R) where
  carrier := {g | ∀ y ∈ submoduleDef_222 H R S, g *ᵥ y ∈ submoduleDef_222 H R S}
  one_mem' := fun y a => by rwa [one_mulVec]
  mul_mem' := fun a b y c => by rw [← mulVec_mulVec]; exact a _ (b y c)
theorem matrix_linear_eq_zero_lem_206 {b} (e : H.wt b ∈ S) : Pi.single b (1 : R) ∈ submoduleDef_222 H R S := fun _ f => Pi.single_eq_of_ne (fun g => f (by rwa [g])) _
theorem sum_iff_lem_60 (e : ∀ a b, H.wt a ∉ S' → H.wt b ∈ S → g a b = 0) (hy : y ∈ submoduleDef_222 H R S) : g *ᵥ y ∈ submoduleDef_222 H R S' := fun a f =>
  show ∑ b, g a b * y b = 0 from Finset.sum_eq_zero fun b _ => (em _).elim (fun c => mul_eq_zero_of_left (e a b f c) _) fun c => mul_eq_zero_of_right _ (hy b c)
theorem polynomial_rings_iff_lem_564 : g ∈ CoreArithmeticNs2718 H R S ↔ ∀ a b, H.wt a ∉ S → H.wt b ∈ S → g a b = 0 :=
  ⟨fun e a b c f => by simpa using e _ (matrix_linear_eq_zero_lem_206 f) a c, fun e _ => sum_iff_lem_60 e⟩
theorem matrix_linear_exists_lem_472 (hg : g ∈ PolynomialRingsNs1658 H R S) (hy : y ∈ submoduleDef_222 H R S') (e : ∀ v ∈ S, ∀ w ∈ S', v + w ∈ S'') : g *ᵥ y ∈ submoduleDef_222 H R S'' :=
  sum_iff_lem_60 (fun a b c f => hg a b fun t => c (sub_add_cancel (H.wt a) _ ▸ e _ t _ f)) hy
theorem matrix_linear_exists_lem_592 (S) (y : IsPolynomialRingsEqPred490 n R) : ∃ v ∈ submoduleDef_222 H R S, v - y ∈ submoduleDef_222 H R Sᶜ ∧ ∀ S', y ∈ submoduleDef_222 H R S' → v ∈ submoduleDef_222 H R S' := by
  classical
  exact ⟨fun i => if H.wt i ∈ S then y i else 0, fun i a => if_neg a, fun i a => by simp [not_not.1 a], fun S' a i b => by simp [a i b]⟩
theorem matrix_linear_eq_zero_lem_742 (a : y ∈ submoduleDef_222 H R S) (b : y ∈ submoduleDef_222 H R Sᶜ) : y = 0 := funext fun i => (em _).elim (fun c => b i (not_not.2 c)) (a i)
def IsAbsLtPred38 (ν : Fin l → ℤ) : Set (Fin l → ℤ) := {v | 0 < v ⬝ᵥ ν}
def ArtinGaloisNs2926 (ν : Fin l → ℤ) : AddSubmonoid (Fin l → ℤ) where
  carrier := {v | 0 ≤ v ⬝ᵥ ν}
  zero_mem' := (zero_dotProduct ν).ge
  add_mem' := fun {a b} c e => (add_nonneg c e).trans_eq (add_dotProduct a b ν).symm
theorem matrix_linear_le_lem_1716 (hg : g ∈ PolynomialRingsNs1658 H R (ArtinGaloisNs2926 ν)) : g ∈ CoreArithmeticNs2718 H R (IsAbsLtPred38 ν) ∧ g ∈ CoreArithmeticNs2718 H R (IsAbsLtPred38 (-ν))ᶜ :=
  ⟨fun _ a => matrix_linear_exists_lem_472 hg a fun v b w c => (add_pos_of_nonneg_of_pos b c).trans_eq (add_dotProduct v w ν).symm,
    fun _ a => matrix_linear_exists_lem_472 hg a fun v b w c => by
      have : 0 ≤ v ⬝ᵥ ν := b
      simp only [IsAbsLtPred38, Set.mem_compl_iff, Set.mem_setOf_eq, dotProduct_neg, add_dotProduct] at c ⊢; omega⟩
theorem ArtinGaloisNs636.matrix_linear_eq_zero_lem_226 (γ : ArtinGaloisNs636 H R) {A : Subring R} (hu : u ∈ CoreArithmeticNs3786 H Λ A ν) : u ∈ PolynomialRingsNs1658 H R (ArtinGaloisNs2926 ν) := (γ.matrix_linear_le_lem_968 (fun _ _ a => a.2.le) hu).2

theorem convexMeasureDef_372 (hy : y ∈ submoduleDef_222 H R S) {a} (e : -H.wt a ∉ S) : (matrix_linear_mem_lem_2370 H.L R *ᵥ y) a = 0 := by
  rw [← single_one_dotProduct a (_ *ᵥ _), matrix_linear_eq_lem_12614]
  exact Finset.sum_eq_zero fun b _ => matrix_abs_lt_lem_56 (S'' := {0}ᶜ) (matrix_linear_eq_zero_lem_1540 (S := {H.wt a}) rfl) (submodule_eq_zero_lem_20 hy)
    (by rintro _ rfl w c f; exact e (eq_neg_of_add_eq_zero_right f ▸ c)) b b (by simp)
theorem ArtinGaloisNs636.core_arithmetic_eq_of_tendsto_lem (γ : ArtinGaloisNs636 H R) (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (s : ∀ w, w ∈ S' ↔ -w ∉ S) (k : g' ∈ CoreArithmeticNs2718 H R S') : g ∈ CoreArithmeticNs2718 H R S := fun y hy => by
  obtain ⟨v, v1, v2, -⟩ := matrix_linear_exists_lem_592 (H := H) S (g *ᵥ y)
  rwa [← sub_eq_zero.1 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.matrix_linear_mem_lem_2370) (a₂ := 0) (funext fun a => ?_) : v - g *ᵥ y = 0)]
  rw [mulVec_zero, Pi.zero_apply]
  by_cases f : -H.wt a ∈ S
  · exact convexMeasureDef_372 v2 (not_not.2 f)
  rw [mulVec_sub, Pi.sub_apply, convexMeasureDef_372 v1 f, zero_sub, neg_eq_zero, ← single_one_dotProduct a (_ *ᵥ _), ← one_mulVec (Pi.single a (1 : R)), ← e,
    ← mulVec_mulVec, ← vecMul_transpose g, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hm.matrix_linear_mem_lem_2370 e]
  exact Finset.sum_eq_zero fun b _ => (em _).elim (fun c => mul_eq_zero_of_right _ (convexMeasureDef_372 hy ((s _).1 c)))
    fun c => mul_eq_zero_of_left (k _ (matrix_linear_eq_zero_lem_206 ((s _).2 f)) b c) _

theorem ArtinGaloisNs636.matrix_linear_exists_lem_532 (γ : ArtinGaloisNs636 H R) (hy : y ∈ submoduleDef_222 H R (convex_measure_le_lem_54 Λ ν k)) : ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ ν, u - 1 - ad H.L R y ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 Λ ν (k + 1)) := by
  classical
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  let s := Finset.univ.filter fun i => H.wt i ∈ convex_measure_le_lem_54 Λ ν 0
  have h1 : ∀ i ∈ s.toList, H.wt i ∈ convex_measure_le_lem_54 Λ ν 0 := by simp [s]
  have := (γ.matrix_linear_mem_lem_1590 hS h1 0 hy).2
  rw [zero_add, show F H s.toList (0 : IsPolynomialRingsEqPred490 n R) = 1 by simp [F, matrix_linear_ne_zero_lem_14], ← List.sum_toFinset _ s.nodup_toList,
    Finset.sum_subset (Finset.subset_univ _) fun i _ c => by
      rw [hy i fun a => c (by simpa [s] using ⟨a.1, (Int.natCast_nonneg k).trans_lt a.2⟩), zero_smul], ← matrix_linear_eq_lem_11628] at this
  exact ⟨_, γ.matrix_linear_iff_lem_258.2 (γ.matrix_linear_exists_lem_102 hS h1 y).1, this⟩
theorem ArtinGaloisNs636.val_exists_lem_92 (γ : ArtinGaloisNs636 H R) (hd : ad H.L R h = diagonal d) (h0 : h ∈ submoduleDef_222 H R {0}) (hu : ∀ a, H.wt a ∈ convex_measure_le_lem_54 Λ ν 0 → IsUnit (d a))
    (hy : y - h ∈ submoduleDef_222 H R (convex_measure_le_lem_54 Λ ν 0)) : ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ ν, u *ᵥ y = h := by
  have : ∀ k, ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ ν, u *ᵥ y - h ∈ submoduleDef_222 H R (convex_measure_le_lem_54 Λ ν k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, by rwa [one_mulVec]⟩
    | succ k ih =>
      obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w, u *ᵥ y = h + w := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hw, add_sub_cancel_left] at core_arithmetic_eq_lem_20322
      obtain ⟨t, t1, t2⟩ := γ.matrix_linear_exists_lem_532 (y := fun a => Ring.inverse (d a) * w a) fun a b => mul_eq_zero_of_right _ (core_arithmetic_eq_lem_20322 a b)
      refine ⟨_, mul_mem t1 u1, ?_⟩
      convert add_mem (matrix_linear_exists_lem_472 t2 h0 (by rintro v a _ rfl; rwa [add_zero])) (matrix_linear_exists_lem_472 (γ.matrix_linear_iff_lem_258.1 t1).2 core_arithmetic_eq_lem_20322 fun v a z b =>
        (⟨add_mem a.1 b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩ : _ ∈ convex_measure_le_lem_54 Λ ν (k + 1))) using 1
      rw [← mulVec_mulVec, hw, sub_mulVec _ (ad _ _ _), matrix_eq_lem_1910, hd, show diagonal d *ᵥ _ = w from funext fun a => ?_]
      · simp only [sub_mulVec, one_mulVec, mulVec_add]; abel
      by_cases f : H.wt a ∈ convex_measure_le_lem_54 Λ ν k
      · rw [mulVec_diagonal, Ring.mul_inverse_cancel_left _ _ (hu a ⟨f.1, (Int.natCast_nonneg k).trans_lt f.2⟩)]
      · simp [mulVec_diagonal, core_arithmetic_eq_lem_20322 a f]
  obtain ⟨k, hk⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ ν).toNat
  exact (this k).imp fun u a => ⟨a.1, sub_eq_zero.1 (funext fun b => a.2 b fun c => by have := c.2; have := hk b; omega)⟩
theorem MatrixLinearNs2206.matrixDef_8 (γ : MatrixLinearNs2206 H R) : ∃ h d : IsPolynomialRingsEqPred490 n R, ad H.L R h = diagonal d ∧ h ∈ submoduleDef_222 H R {0} ∧ (∀ a, H.wt a ≠ 0 → IsUnit (d a)) ∧
    ∀ a b, H.wt a ≠ H.wt b → IsUnit (d a - d b) := by
  obtain ⟨μ, hμ⟩ := γ.sep
  obtain ⟨h, e⟩ := γ.tot_deg_ne_zero_lem_2 (core_arithmetic_eq_zero_lem_442 fun k => (μ k : R))
  refine ⟨h, fun a => ((H.wt a ⬝ᵥ μ : ℤ) : R), by simp [← e, matrix_linear_le_lem_12, dotProduct], fun _ => γ.coreArithmeticDef_100 (e ▸ core_arithmetic_mem_lem_682 _), fun a f => ?_,
    fun a b f => by simpa using hμ a b f⟩
  obtain ⟨b, _, _, c⟩ := γ.submodule_eq_lem_354.matrix_linear_exists_lem_1036 f
  have := hμ a b fun t => by have := c.core_arithmetic_eq_lem_9840; rw [← t, c.two] at this; omega
  rw [c.mvpoly_poly_eq_lem_14, neg_dotProduct, sub_neg_eq_add, ← two_mul, Int.cast_mul] at this
  exact isUnit_of_mul_isUnit_right this
theorem MatrixLinearNs2206.matrix_linear_eq_lem_192 (γ : MatrixLinearNs2206 H R) (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (hs : g ∈ PolynomialRingsNs1658 H R Λ)
    (artin_galois_eq_of_matrix_lem : ∀ v, ∃ y ∈ submoduleDef_222 H R (IsAbsLtPred38 ν)ᶜ, g *ᵥ y - v ∈ submoduleDef_222 H R (IsAbsLtPred38 ν)) (inj : ∀ y ∈ submoduleDef_222 H R (IsAbsLtPred38 ν)ᶜ, g *ᵥ y ∈ submoduleDef_222 H R (IsAbsLtPred38 ν) → y = 0) :
    ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ ν, ∃ u' ∈ CoreArithmeticNs3786 H Λ ⊤ ν, u * u' = 1 ∧ u * g ∈ CoreArithmeticNs2718 H R (IsAbsLtPred38 ν)ᶜ ∧ g' * u' ∈ CoreArithmeticNs2718 H R (IsAbsLtPred38 ν)ᶜ := by
  obtain ⟨h, d, hd, h0, d1, d2⟩ := γ.matrixDef_8
  obtain ⟨sumDef_200, a1, a2⟩ := artin_galois_eq_of_matrix_lem h
  obtain ⟨y, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_exists_lem_592 (H := H) Λ sumDef_200
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := γ.val_exists_lem_92 (y := g *ᵥ y) (Λ := Λ) (ν := ν) hd h0 (fun a f => d1 a (matrix_linear_ne_zero_lem_148 f)) fun a f => by
    by_cases t : H.wt a ∈ Λ
    · rw [← sub_add_cancel y sumDef_200, mulVec_add, add_sub_assoc, Pi.add_apply, a2 a fun c => f ⟨t, c⟩, add_zero]
      exact matrix_linear_exists_lem_472 (S'' := (Λ : Set _)ᶜ) hs polynomial_rings_eq_lem_4406 (fun v c w p q => p ((add_mem_cancel_left c).1 q)) a (not_not.2 t)
    · rw [Pi.sub_apply, matrix_linear_exists_lem_472 hs mvpoly_poly_eq_lem_1986 (fun _ p _ q => add_mem p q) a t, h0 a fun c => t (c ▸ zero_mem Λ), sub_zero]
  obtain ⟨u', wittMvpolyPolyDef_84, u4, h_lt_hyp_1872⟩ := γ.combinatorics_graph_eq_lem_2150 u1
  have e1 : g' * u' * (u * g) = 1 := by rw [mul_assoc, ← mul_assoc u', h_lt_hyp_1872, one_mul, mul_eq_one_comm.1 e]
  have h_inj_hyp_44 : ∀ y ∈ submoduleDef_222 H R (IsAbsLtPred38 ν)ᶜ, (u * g) *ᵥ y ∈ submoduleDef_222 H R (IsAbsLtPred38 ν) → y = 0 := fun y a b => inj y a (by
    have := (matrix_linear_le_lem_1716 (γ.matrix_linear_eq_zero_lem_226 wittMvpolyPolyDef_84)).1 _ b
    rwa [mulVec_mulVec, ← mul_assoc, h_lt_hyp_1872, one_mul] at this)
  have k : g' * u' ∈ CoreArithmeticNs2718 H R (IsAbsLtPred38 ν)ᶜ := polynomial_rings_iff_lem_564.2 fun a b p q => by
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := artin_galois_eq_of_matrix_lem (u' *ᵥ Pi.single b 1)
    replace matrix_linear_ne_zero_lem_38 := (matrix_linear_le_lem_1716 (γ.matrix_linear_eq_zero_lem_226 u1)).1 _ matrix_linear_ne_zero_lem_38
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, u4, one_mulVec] at matrix_linear_ne_zero_lem_38
    have matrix_linear_mem_lem_616 : ∀ s, ((u * g) *ᵥ (ad H.L R y *ᵥ z - d b • z)) s = (d s - d b) * ((u * g) *ᵥ z - Pi.single b 1 : IsPolynomialRingsEqPred490 n R) s := fun s => by
      rw [mulVec_sub, ((γ.matrix_linear_iff_lem_258.1 u1).1.mul hm).matrix_linear_le_of_matrix_lem_2, ← mulVec_mulVec y, core_arithmetic_eq_lem_20322, hd, mulVec_smul]
      generalize (u * g) *ᵥ z = t
      by_cases f : s = b <;> simp [f, mulVec_diagonal, sub_mul]
    rw [h_inj_hyp_44 _ (sub_mem (matrix_linear_exists_lem_472 (submodule_eq_zero_lem_20 (polynomial_rings_eq_lem_3516 _ a1)) matrix_linear_mem_lem_1776 fun v p w q => by
      simp only [IsAbsLtPred38, Set.mem_compl_iff, Set.mem_setOf_eq, add_dotProduct] at p q ⊢; omega) (Submodule.smul_mem _ _ matrix_linear_mem_lem_1776))
      fun s f => by rw [matrix_linear_mem_lem_616, matrix_linear_ne_zero_lem_38 s f, mul_zero], mulVec_zero] at matrix_linear_mem_lem_616
    have := congrArg ((g' * u') *ᵥ ·) (sub_eq_zero.1 (matrix_linear_eq_zero_lem_742 matrix_linear_ne_zero_lem_38 fun s f =>
      (d2 s b fun t => f (t ▸ q)).mul_right_eq_zero.1 (matrix_linear_mem_lem_616 s).symm))
    simp only [mulVec_mulVec, e1, one_mulVec] at this
    simpa [matrix_linear_mem_lem_1776 a p] using (congrFun this a).symm
  refine ⟨u, u1, u', wittMvpolyPolyDef_84, u4, fun z a => ?_, k⟩
  obtain ⟨v, v1, v2, -⟩ := matrix_linear_exists_lem_592 (H := H) (IsAbsLtPred38 ν)ᶜ ((u * g) *ᵥ z)
  rwa [← sub_eq_zero.1 (h_inj_hyp_44 _ (sub_mem (k v v1) a) (by
    rwa [mulVec_sub, mulVec_mulVec, mul_eq_one_comm.1 e1, one_mulVec, ← compl_compl (IsAbsLtPred38 ν)])), mulVec_mulVec, mul_eq_one_comm.1 e1, one_mulVec]

theorem sum_eq_lem_2646 (f : Fin n → R) (e : ∀ b, H.wt b ∈ IsAbsLtPred38 (-ν) → f b = 0) : ∑ b, f b = ∑ b : {b // 0 ≤ H.wt b ⬝ᵥ ν}, f b := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b => 0 ≤ H.wt b ⬝ᵥ ν) f,
    Finset.sum_eq_zero fun (b : {b // ¬0 ≤ H.wt b ⬝ᵥ ν}) _ => e b (by simpa [IsAbsLtPred38] using b.2), add_zero]
theorem absDef {v : Fin l → ℤ} : v ∉ IsAbsLtPred38 (-ν) ↔ 0 ≤ v ⬝ᵥ ν := by simp [IsAbsLtPred38]
theorem coeff_eq_zero_lem_26 (e : g ∈ CoreArithmeticNs2718 H R (IsAbsLtPred38 (-ν)) ∨ g' ∈ CoreArithmeticNs2718 H R (IsAbsLtPred38 (-ν))ᶜ) : lead H ν (g * g') = lead H ν g * lead H ν g' := by
  rw [lead, lead, lead, ← det_mul]
  exact congrArg _ (Matrix.ext fun a b => sum_eq_lem_2646 _ fun c f => e.elim (fun e => mul_eq_zero_of_left (polynomial_rings_iff_lem_564.1 e _ _ (absDef.2 a.2) f) _)
    fun e => mul_eq_zero_of_right _ (polynomial_rings_iff_lem_564.1 e _ _ (not_not.2 f) (absDef.2 b.2)))
theorem mvpoly_poly_le_lem_306 : lead H ν (1 : CoreArithmeticNs1920 n R) = 1 := by rw [lead, submatrix_one _ Subtype.val_injective, det_one]
theorem matrix_eq_lem_2896 (e : g * g' = 1) (f : g ∈ CoreArithmeticNs2718 H R (IsAbsLtPred38 (-ν)) ∨ g ∈ CoreArithmeticNs2718 H R (IsAbsLtPred38 (-ν))ᶜ) : IsUnit (lead H ν g) :=
  f.elim (fun f => IsUnit.of_mul_eq_one _ (by rw [← coeff_eq_zero_lem_26 (Or.inl f), e, mvpoly_poly_le_lem_306]))
    fun f => IsUnit.of_mul_eq_one_right _ (by rw [← coeff_eq_zero_lem_26 (Or.inr f), mul_eq_one_comm.1 e, mvpoly_poly_le_lem_306])
theorem polynomial_rings_prop_of_mvpoly_poly_lem_858 {R' : Type} [CommRing R'] (φ : R →+* R') (g : CoreArithmeticNs1920 n R) : φ (lead H ν g) = lead H ν (φ.mapMatrix g) :=
  φ.map_det _
theorem MatrixLinearNs2206.matrix_linear_mem_of_mvpoly_poly_lem_134 (γ : MatrixLinearNs2206 H R) (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (hs : g ∈ PolynomialRingsNs1658 H R Λ) (hs' : g' ∈ PolynomialRingsNs1658 H R Λ) (hl : IsUnit (lead H ν g)) :
    ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ (-ν), ∃ u' ∈ CoreArithmeticNs3786 H Λ ⊤ ν, ∃ m, Lie.MatrixLinearNs34 H.L m ∧ g = u * m * u' ∧
      ∀ a b, (H.wt a ⬝ᵥ ν).sign ≠ (H.wt b ⬝ᵥ ν).sign → m a b = 0 := by
  have l1 := (isUnit_iff_isUnit_det _).2 hl
  have sqrtNormIntegralDef : ∀ y ∈ submoduleDef_222 H R (IsAbsLtPred38 (-ν))ᶜ, ∀ a : {b // 0 ≤ H.wt b ⬝ᵥ ν}, (g *ᵥ y) a = (g.submatrix (fun i : {b // 0 ≤ H.wt b ⬝ᵥ ν} => i.1)
      (fun i : {b // 0 ≤ H.wt b ⬝ᵥ ν} => i.1) *ᵥ fun b => y b) a := fun y p a => sum_eq_lem_2646 _ fun b f => mul_eq_zero_of_right _ (p b (not_not.2 f))
  obtain ⟨u, u1, u', core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := γ.matrix_linear_eq_lem_192 (ν := -ν) hm e hs (fun v => by
      obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 l1 fun b => v b
      have p : (fun b => if f : 0 ≤ H.wt b ⬝ᵥ ν then y ⟨b, f⟩ else 0) ∈ submoduleDef_222 H R (IsAbsLtPred38 (-ν))ᶜ := fun b f => dif_neg (mt absDef.2 f)
      refine ⟨_, p, fun a f => sub_eq_zero.2 ((sqrtNormIntegralDef _ p ⟨a, absDef.1 f⟩).trans ?_)⟩
      rw [show (fun b : {b // 0 ≤ H.wt b ⬝ᵥ ν} => _) = y from funext fun b => dif_pos b.2]
      exact congrFun hy _)
    fun y p q => matrix_linear_eq_zero_lem_742 (fun a f => congrFun (mulVec_injective_of_isUnit l1 (a₁ := fun b => y b) (a₂ := 0) (funext fun b => by
      rw [← sqrtNormIntegralDef y p, mulVec_zero]; exact q b (absDef.2 b.2))) ⟨a, absDef.1 f⟩) p
  have m1 := (γ.matrix_linear_iff_lem_258.1 u1).1.mul hm
  have e1 : u * g * (g' * u') = 1 := by rw [mul_assoc, ← mul_assoc g, e, one_mul, wittMvpolyPolyDef_84]
  have e2 := mul_eq_one_comm.1 e1
  have linear_recurrence_eq_lem_320 := γ.core_arithmetic_eq_of_tendsto_lem (S := IsAbsLtPred38 ν) m1 e1 (by simp [IsAbsLtPred38]) linear_recurrence_eq_lem_500
  have linear_recurrence_eq_lem_844 := γ.core_arithmetic_eq_of_tendsto_lem (S := IsAbsLtPred38 ν) (m1.core_arithmetic_eq_lem_90 e1) e2 (by simp [IsAbsLtPred38]) linear_recurrence_eq_lem_486
  obtain ⟨w, abelianHeightsDef_260, w', complexAnalyticDef_38, complexAnalyticDef_128, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := γ.matrix_linear_eq_lem_192 (ν := ν) (Λ := Λ) (m1.core_arithmetic_eq_lem_90 e1) e2
    (matrix_abs_lt_lem_56 hs' (γ.matrix_linear_le_lem_1216 (matrix_linear_le_lem_2096 core_arithmetic_eq_lem_20322)).2 fun _ a _ b => add_mem a b) (fun v => by
      obtain ⟨y, a, b, -⟩ := matrix_linear_exists_lem_592 (H := H) (IsAbsLtPred38 ν)ᶜ ((u * g) *ᵥ v)
      have := linear_recurrence_eq_lem_844 _ (compl_compl (IsAbsLtPred38 ν) ▸ b)
      exact ⟨y, a, by rwa [mulVec_sub, mulVec_mulVec, e2, one_mulVec] at this⟩)
    fun y p q => matrix_linear_eq_zero_lem_742 (by have := linear_recurrence_eq_lem_320 _ q; rwa [mulVec_mulVec, e1, one_mulVec] at this) p
  have log_sum_prod_exists_lem := m1.mul (γ.matrix_linear_iff_lem_258.1 complexAnalyticDef_38).1
  have complexAnalyticDef_66 := mul_eq_one_comm.1 complexAnalyticDef_128
  have matrix_linear_eq_lem_9940 : u * g * w' * (w * (g' * u')) = 1 := by rw [mul_assoc, ← mul_assoc w', complexAnalyticDef_66, one_mul, e1]
  refine ⟨u', core_arithmetic_eq_lem_20322, w, abelianHeightsDef_260, _, ⟨IsUnit.of_mul_eq_one _ matrix_linear_eq_lem_9940, log_sum_prod_exists_lem⟩, by
    rw [mul_assoc, mul_assoc, complexAnalyticDef_66, mul_one, ← mul_assoc, mul_eq_one_comm.1 wittMvpolyPolyDef_84, one_mul], fun a b f => by_contra fun t => f ?_⟩
  have q := fun {S} (k : _ ∈ CoreArithmeticNs2718 H R S) (p : H.wt b ∈ S) => (by_contra fun c => t (polynomial_rings_iff_lem_564.1 k a b c p) : H.wt a ∈ S)
  have witt_subspace_eq_lem_336 := q core_arithmetic_le_of_matrix_zmod_lem
  have core_arithmetic_exists_lem_182 := q (γ.core_arithmetic_eq_of_tendsto_lem (S := IsAbsLtPred38 (-ν)) log_sum_prod_exists_lem matrix_linear_eq_lem_9940 (by simp [IsAbsLtPred38]) linear_recurrence_eq_lem_372)
  have matrix_linear_ne_zero_lem_334 := q (mul_mem linear_recurrence_eq_lem_320 (matrix_linear_le_lem_1716 (γ.matrix_linear_eq_zero_lem_226 complexAnalyticDef_38)).1)
  have core_arithmetic_exists_lem_1208 := q (mul_mem linear_recurrence_eq_lem_486 (matrix_linear_le_lem_1716 (γ.matrix_linear_eq_zero_lem_226 complexAnalyticDef_38)).2)
  simp only [IsAbsLtPred38, Set.mem_compl_iff, Set.mem_setOf_eq, dotProduct_neg] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208
  rcases lt_trichotomy (H.wt b ⬝ᵥ ν) 0 with c | c | c
  · rw [Int.sign_eq_neg_one_of_neg c, Int.sign_eq_neg_one_of_neg (by omega)]
  · rw [c, show H.wt a ⬝ᵥ ν = 0 by omega]
  · rw [Int.sign_eq_one_of_pos c, Int.sign_eq_one_of_pos (matrix_linear_ne_zero_lem_334 c)]
theorem ArtinGaloisNs636.matrix_linear_prop_lem_1956 (γ : ArtinGaloisNs636 H R) {A : Subring R} {u' m : CoreArithmeticNs1920 n R} (hu : u ∈ CoreArithmeticNs3786 H Λ A (-ν)) (hu' : u' ∈ CoreArithmeticNs3786 H Λ A ν) (hm : IsUnit m)
    (e : ∀ a b, (H.wt a ⬝ᵥ ν).sign ≠ (H.wt b ⬝ᵥ ν).sign → m a b = 0) : IsUnit (lead H ν (u * m * u')) := by
  have linear_recurrence_eq_lem_486 := (matrix_linear_le_lem_1716 (γ.matrix_linear_eq_zero_lem_226 hu)).1
  have linear_recurrence_eq_lem_500 := (matrix_linear_le_lem_1716 (γ.matrix_linear_eq_zero_lem_226 hu')).2
  rw [coeff_eq_zero_lem_26 (Or.inr linear_recurrence_eq_lem_500), coeff_eq_zero_lem_26 (Or.inl linear_recurrence_eq_lem_486)]
  exact ((matrix_eq_lem_2896 (γ.combinatorics_graph_eq_lem_2150 hu).choose_spec.2.1 (Or.inl linear_recurrence_eq_lem_486)).mul (matrix_eq_lem_2896 hm.exists_right_inv.choose_spec (Or.inl
    (polynomial_rings_iff_lem_564.2 fun a b p q => e a b fun t => (absDef.1 p).not_gt (Int.sign_eq_neg_one_iff_neg.1 (t.trans
      (Int.sign_eq_neg_one_of_neg (by simpa [IsAbsLtPred38] using q)))))))).mul (matrix_eq_lem_2896 (γ.combinatorics_graph_eq_lem_2150 hu').choose_spec.2.1 (Or.inr linear_recurrence_eq_lem_500))

theorem matrix_sum_eq_zero_lem_14 (hy : y ∈ submoduleDef_222 H R {0}) : ad H.L R y = diagonal fun a => ∑ i, y i * H.L.c i a a := by
  ext a b
  by_cases e : a = b
  · simp [e, ad, Matrix.sum_apply]
  rw [diagonal_apply_ne _ e, ad, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => (em (H.wt i = 0)).elim (fun f => ?_) fun f => by simp [hy i f]
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 (H.matrix_linear_eq_lem_7380 i b f)
  simp [show H.L.c i a b = 0 by simpa [deriv_coeff_nat_deg_eq_lem_10, e] using (congrFun hz a).symm]
theorem ArtinGaloisNs636.matrix_exists_lem_254 (γ : ArtinGaloisNs636 H R) (hu : u ∈ CoreArithmeticNs3786 H Λ ⊤ ν) (hy : y ∈ submoduleDef_222 H R {0}) {a} (e : H.wt a = 0) : (u *ᵥ y) a = y a := by
  simpa [sub_mulVec, sub_eq_zero] using matrix_linear_exists_lem_472 (γ.matrix_linear_iff_lem_258.1 hu).2 hy (by rintro v b _ rfl; rwa [add_zero]) a fun c => matrix_linear_ne_zero_lem_148 c e
theorem MatrixLinearNs2206.polynomial_rings_prop_of_mvpoly_poly_lem_702 (γ : MatrixLinearNs2206 H R) {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (r : ∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0)
    (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (hs : g ∈ PolynomialRingsNs1658 H R Λ) (hs' : g' ∈ PolynomialRingsNs1658 H R Λ) (h1 : φ.mapMatrix g = 1) :
    ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ (-ρ), ∃ u' ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, ∃ m, Lie.MatrixLinearNs34 H.L m ∧ g = u * m * u' ∧ m ∈ PolynomialRingsNs1658 H R {0} := by
  obtain ⟨u, u1, w, abelianHeightsDef_260, m, m1, rfl, log_sum_prod_exists_lem⟩ := γ.matrix_linear_mem_of_mvpoly_poly_lem_134 (ν := ρ) hm e hs hs' (isUnit_of_map_unit φ _ (by rw [polynomial_rings_prop_of_mvpoly_poly_lem_858, h1, mvpoly_poly_le_lem_306]; exact isUnit_one))
  refine ⟨u, u1, w, abelianHeightsDef_260, m, m1, rfl, fun a b f => ?_⟩
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.matrixDef_8
  obtain ⟨w', complexAnalyticDef_38, complexAnalyticDef_128, -⟩ := γ.combinatorics_graph_eq_lem_2150 abelianHeightsDef_260
  have h2 : m *ᵥ h ∈ submoduleDef_222 H R {0} := sum_iff_lem_60 (fun a b p q => log_sum_prod_exists_lem a b (by simpa [show H.wt b = 0 from q] using r a p)) h0
  have h3 : ∀ i, φ ((m *ᵥ h) i) = φ (h i) := fun i => (em (H.wt i = 0)).elim (fun c => by
    rw [← γ.matrix_exists_lem_254 u1 h2 c, ← γ.matrix_exists_lem_254 complexAnalyticDef_38 h0 c, mulVec_mulVec, ← mul_one (u * m), ← complexAnalyticDef_128, ← mul_assoc, ← mulVec_mulVec,
      φ.map_mulVec, ← φ.mapMatrix_apply, h1, one_mulVec, Function.comp]) fun c => by rw [h2 i c, h0 i c]
  have h4 := congrFun₂ (m1.2 h) a b
  rw [matrix_sum_eq_zero_lem_14 h2, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at h4
  refine (isUnit_of_map_unit φ _ ?_).mul_right_eq_zero.1 h4
  convert (d2 a b (sub_ne_zero.1 f)).map φ using 1
  simp only [map_sub, congrFun (diagonal_injective (hd.symm.trans (matrix_sum_eq_zero_lem_14 h0))) a, map_sum, map_mul, h3]

end PureShimura.MatrixLinearNs1452
