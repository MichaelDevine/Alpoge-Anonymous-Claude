import Proofs.MatrixLinear.MatrixLinearNs1342Comp

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1342
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IsMvpolyPolyEqPred104 r} {s : Finset (IsMvpolyPolyEqPred104 r)} {col I : Finset (Fin r)} {i : Fin r}

theorem matrix_linear_iff_of_matrix_lem_58 {π : ℤ} {p : s} : p ∈ CoreArithmeticNs3786 s I π ↔ Even (IsPolynomialRingsIffPred48 I p.1 + π) := by simp [CoreArithmeticNs3786]
theorem matrix_linear_eq_lem_10446 (π : ℤ) : absMeasurableDef (CoreArithmeticNs3786 s I π) = diagonal fun p : s => -(-1 : ℂ) ^ (IsPolynomialRingsIffPred48 I p.1 + π) := congrArg _ (funext fun p => by
  simp only [matrix_linear_iff_of_matrix_lem_58]
  split_ifs with h
  exacts [by rw [h.neg_one_zpow], by rw [(Int.not_even_iff_odd.1 h).neg_one_zpow, neg_neg]])
theorem matrix_eq_lem_1894 (π : ℤ) : absMeasurableDef (CoreArithmeticNs3786 s I π) * zmodDef_102 A ϖ s col v = (-1 : ℂ) ^ IsPolynomialRingsIffPred48 I v • (zmodDef_102 A ϖ s col v * absMeasurableDef (CoreArithmeticNs3786 s I π)) := by
  rw [matrix_linear_eq_lem_10446, ← Matrix.mul_smul, ← diagonal_smul]
  refine mvpoly_poly_tot_deg_le_lem fun p q e => ?_
  rw [Pi.smul_apply, e, matrix_linear_mem_lem_666, smul_eq_mul, mul_neg, ← zpow_add₀ (by norm_num)]
  exact congrArg _ (polynomial_rings_le_lem_8 ⟨-IsPolynomialRingsIffPred48 I v, by ring⟩)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : Finset ι)
theorem matrix_linear_lt_lem_176 : absMeasurableDef U * absMeasurableDef U = 1 := by
  rw [absMeasurableDef, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun p => by split_ifs <;> simp)
theorem matrix_linear_iff_lem_760 : (absMeasurableDef U)ᴴ = absMeasurableDef U := by
  rw [absMeasurableDef, diagonal_conjTranspose]
  exact congrArg _ (funext fun p => by simp [apply_ite star])
theorem matrix_linear_iff_lem_754 {C : CombinatoricsGraphNs978 ι} (h : idealSumDef U * C = C * idealSumDef U) {p q : ι} (n : C p q ≠ 0) : p ∈ U ↔ q ∈ U := by
  have := congrFun₂ h p q
  simp only [idealSumDef, diagonal_mul, mul_diagonal] at this
  grind
end
theorem matrix_linear_prop_lem_752 {C : CombinatoricsGraphNs978 s} (a : ∀ v, ArtinGaloisNs2632 A I v → C * zmodDef_102 A ϖ s col v = zmodDef_102 A ϖ s col v * C)
    (b : ∀ i ∈ I, C * PolynomialRingsNs216 A ϖ s (Pi.single i 1) = PolynomialRingsNs216 A ϖ s (Pi.single i 1) * C) : CoreArithmeticNs782 (complexAnalyticDef_6 A ϖ s col I) C := fun _ m =>
  sub_eq_zero.1 (matrix_linear_mem_of_submodule_lem_240 (W := ⊥) m (fun v h => sub_eq_zero.2 (a v h)) fun v h => sub_eq_zero.2 (b v h))
theorem matrix_linear_eq_lem_4586 (π : ℤ) : CoreArithmeticNs782 (complexAnalyticDef_6 A ϖ s col I) (idealSumDef (CoreArithmeticNs3786 s I π)) :=
  matrix_linear_prop_lem_752 (fun _ h => mvpoly_poly_tot_deg_le_lem fun p q e => by simp only [matrix_linear_iff_of_matrix_lem_58, e, matrix_linear_mem_lem_666, h.IsPolynomialRingsIffPred48, add_zero]) fun _ _ => mvpoly_poly_det_exists_lem_2 _ _
theorem matrix_linear_eq_lem_13346 (E : IntermediateField ℚ ℂ) : IsMatrixMemPred10 E (zmodDef_102 A ϖ s col v) := fun p q => by
  rw [zmodDef_102, of_apply]
  split_ifs
  exacts [zpow_mem (neg_mem (one_mem _)) _, zero_mem _]
theorem matrix_prod_ne_zero_lem : (zmodDef_102 A ϖ s col v)ᴴ = (zmodDef_102 A ϖ s col v)ᵀ := Matrix.ext fun p q => by simp [zmodDef_102, sumDef_8, apply_ite star]
theorem prod_eq_lem_324 {η : Fin r → ℂ} (n : ∀ i, η i ≠ 0) : (diagonal fun p : s => ∏ i, η i ^ p.1 i) * (zmodDef_102 A ϖ s col v)ᵀ =
    (∏ i, η i ^ v i) • ((zmodDef_102 A ϖ s col v)ᵀ * diagonal fun p : s => ∏ i, η i ^ p.1 i) := by
  refine transpose_injective ?_
  rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.smul_mul, ← diagonal_smul]
  exact (mvpoly_poly_tot_deg_le_lem fun p q e => by simp [e, zpow_add₀ (n _), prod_mul_distrib, mul_comm]).symm
theorem matrix_linear_eq_lem_9760 (μ : IsMvpolyPolyEqPred104 r) : zmodDef_102 A ϖ s col v * matrix_linear_le_lem_12 (fun p : s => p.1 ⬝ᵥ μ) - matrix_linear_le_lem_12 (fun p : s => p.1 ⬝ᵥ μ) * zmodDef_102 A ϖ s col v =
    (v ⬝ᵥ μ) • zmodDef_102 A ϖ s col v := by
  rw [← neg_sub, derivCoeffDef_4 (c := -(v ⬝ᵥ μ)) fun p q e => by simp [e]]
  simp [← Int.cast_smul_eq_zsmul ℂ]
theorem matrix_linear_ne_zero_of_abs_lem {μ : IsMvpolyPolyEqPred104 r} (a : |v ⬝ᵥ μ| ≤ 1) (b : v ⬝ᵥ μ ≠ 0) : MatrixLinearNs2128 (fun p : s => p.1 ⬝ᵥ μ) (zmodDef_102 A ϖ s col v) := fun p q n => by
  simp only [(ite_ne_right_iff.1 n).1, add_dotProduct, add_sub_cancel_left]
  rw [← sq_abs, le_antisymm a (Int.one_le_abs b), one_pow]
theorem matrix_linear_ne_zero_lem_792 {μ : IsMvpolyPolyEqPred104 r} {Z : CombinatoricsGraphNs978 s} (m : Z ∈ complexAnalyticDef_6 A ϖ s col I) (h : MatrixLinearNs2128 (fun p : s => p.1 ⬝ᵥ μ) Z) {p q : s} (n : Z p q ≠ 0) :
    (q.1 - p.1) ⬝ᵥ μ ≠ 0 ∧ q.1 - p.1 ≠ 0 ∧ ArtinGaloisNs2632 A I (q.1 - p.1) := by
  have a : (q.1 - p.1) ⬝ᵥ μ ≠ 0 := fun z => by simpa [← sub_dotProduct, z] using h p q n
  have b : q.1 - p.1 ≠ 0 := fun z => a (by rw [z, zero_dotProduct])
  exact ⟨a, b, ((rep m).1 p q n).resolve_left b⟩

namespace MatrixLinearNs2862
variable (w : MatrixLinearNs2862 A ϖ s col)
include w
theorem matrix_linear_eq_zero_lem_1278 {C : CombinatoricsGraphNs978 s} (h : C * PolynomialRingsNs216 A ϖ s (Pi.single i 1) = PolynomialRingsNs216 A ϖ s (Pi.single i 1) * C) {p q : s} (n : C p q ≠ 0) :
    wt A ϖ p i = wt A ϖ q i ∧ (A *ᵥ (q.1 - p.1)) i = 0 := by
  have := matrix_linear_eq_lem_13908 h n
  exact ⟨by simpa using this, by simpa using (w.absDef_16 p q).symm.trans (sub_eq_zero.2 this)⟩
theorem matrix_linear_eq_lem_11906 {C : CombinatoricsGraphNs978 s} (h : ∀ i, C * PolynomialRingsNs216 A ϖ s (Pi.single i 1) = PolynomialRingsNs216 A ϖ s (Pi.single i 1) * C) {p q : s} (n : C p q ≠ 0) : q = p :=
  Subtype.ext (sub_eq_zero.1 (w.det_deriv_eq_zero_lem (I := univ) (by simp) fun i _ => (w.matrix_linear_eq_zero_lem_1278 (h i) n).2))
theorem artin_galois_le_of_submodule_sum_lem (c : IsTensorLiouvilleEqPred A I) {μ x : IsMvpolyPolyEqPred104 r} (a : ∃ j ∈ I, μ j ≠ 0) (h : ∀ v, ArtinGaloisNs2632 A I v → v ⬝ᵥ μ ≠ 0 → v ⬝ᵥ x = 0) : ∀ j ∈ I, x j = 0 := by
  classical
  have norm_le_lem_972 : ∀ i ∈ I, ∀ v, ArtinGaloisNs2632 A I v → ArtinGaloisNs2632 A I (v + Pi.single i (-(A *ᵥ v) i)) := fun i m v b => w.artin_galois_eq_lem_4368 m b.2 (by rw [b.1]; ring)
  have k := (c.2 {i ∈ I | ∃ v, ArtinGaloisNs2632 A I v ∧ v ⬝ᵥ μ ≠ 0 ∧ (A *ᵥ v) i ≠ 0} (filter_subset _ _) (a.imp fun j b => mem_filter.2
    ⟨b.1, _, w.matrix_linear_eq_zero_lem_142 b.1, by simpa using b.2, by simp [w.two]⟩) fun i b j m z => by
      obtain ⟨b, v, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := mem_filter.1 b
      rw [← congrFun₂ w.sym i j, transpose_apply] at z
      refine mem_filter.2 ⟨m, ?_⟩
      by_cases e : μ i = 0
      · by_cases q : (A *ᵥ v) j = 0
        exacts [⟨_, norm_le_lem_972 i b v mvpoly_poly_eq_lem_1986, by simpa [e] using polynomial_rings_eq_lem_4406, by simp [mulVec_add, q, z, polynomial_rings_eq_lem_3516]⟩, ⟨v, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, q⟩]
      · exact ⟨_, w.matrix_linear_eq_zero_lem_142 b, by simpa using e, by simpa using z⟩).ge
  intro j m
  obtain ⟨-, v, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := mem_filter.1 (k m)
  by_cases e : μ j = 0
  · simpa [h v mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516] using h _ (norm_le_lem_972 j m v mvpoly_poly_eq_lem_1986) (by simpa [e] using polynomial_rings_eq_lem_4406)
  · simpa using h _ (w.matrix_linear_eq_zero_lem_142 m) (by simpa using e)
theorem polynomial_rings_eq_lem_86 (c : IsTensorLiouvilleEqPred A I) {d : s → ℂ} (h : CoreArithmeticNs782 (complexAnalyticDef_6 A ϖ s col I) (diagonal d)) (a : i ∈ I)
    (z : ∑ p : s, (if wt A ϖ p i = 1 then d p else 0) = 0) : ∀ X ∈ complexAnalyticDef_6 A ϖ s col I, (X * X * diagonal d).trace = 0 := by
  let W := complexAnalyticDef_6 A ϖ s col I ⊓ ⨅ Z ∈ complexAnalyticDef_6 A ϖ s col I, LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (Z * diagonal d))
  have coreArithmeticDef_1512 : ∀ X, X ∈ W ↔ X ∈ complexAnalyticDef_6 A ϖ s col I ∧ ∀ Z ∈ complexAnalyticDef_6 A ϖ s col I, (X * (Z * diagonal d)).trace = 0 := by simp [W, mul_assoc]
  refine fun X m => mul_assoc X X _ ▸ ((coreArithmeticDef_1512 X).1 ((((w.matrix_linear_le_lem_2338 c).min W inf_le_left fun Y b X m => ?_).resolve_left
    fun e => w.matrix_linear_ne_zero_lem_226 i (transpose_eq_zero.1 (e.le ((coreArithmeticDef_1512 _).2 ⟨w.submodule_mem_lem_360 (w.matrix_linear_eq_zero_lem_142 a), fun Z m => ?_⟩)))).ge m)).2 X m
  · refine (coreArithmeticDef_1512 _).2 ⟨w.sum_eq_lem_6 Y b X m.1, fun Z k => ?_⟩
    have := ((coreArithmeticDef_1512 X).1 m).2 _ (w.sum_eq_lem_6 Z k Y b)
    simp only [sub_mul, mul_sub, trace_sub, mul_assoc, trace_mul_comm Y, h Y b] at this ⊢
    exact this
  obtain ⟨t, e⟩ := (rep m).2.2 (Pi.single i 1) (by simp)
  have : ((zmodDef_102 A ϖ s col (Pi.single i 1))ᵀ * (Z * diagonal d)).trace =
      ((zmodDef_102 A ϖ s col (Pi.single i 1))ᵀ * (t • zmodDef_102 A ϖ s col (Pi.single i 1) * diagonal d)).trace := by
    simp only [← e, trace, Matrix.diag, mul_apply (M := _ᵀ), mul_diagonal, transpose_apply, w.matrix_linear_eq_lem_1642, of_apply, sub_eq_iff_eq_add']
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by split_ifs <;> simp
  rw [this, Matrix.smul_mul, Matrix.mul_smul, ← h _ (mvpoly_poly_mem_lem_184 (w.matrix_linear_eq_zero_lem_142 a)), trace_smul, trace_mul_comm, mul_assoc,
    (w.abs_eq_zero_lem_334 (w.matrix_linear_eq_zero_lem_142 a)).1]
  simp [idealSumDef, z, -univ_eq_attach]
end MatrixLinearNs2862

theorem convex_measure_le_lem_54 : CanonicalHeights := by
  intro r A ϖ s col E η μ w hη IsMvpolyPolyCardExistsPred10
  have MatrixLinearNs2814 := fun I i (a : i ∈ I) => submodule_matrix_sum_lt_lem (A := A) (ϖ := ϖ) (s := s) (col := col) (w.matrix_linear_eq_zero_lem_142 a).2
  have val_fld_3528 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  refine ⟨w.matrix_linear_le_lem_2338 w.con, fun C h => ⟨C ⟨0, w.z.1⟩ ⟨0, w.z.1⟩, ?_⟩, fun U C h => matrix_linear_iff_lem_452 fun p q n => by
    rw [w.matrix_linear_eq_lem_11906 (fun i => h _ (MatrixLinearNs2814 _ i (mem_univ i)) (mvpoly_poly_det_exists_lem_2 _ _)) n], fun I I' β t i π => ⟨?_, fun o a X m => ?_⟩⟩
  · obtain ⟨d, rfl⟩ : ∃ d, C = diagonal d := ⟨_, (IsDiag.diagonal_diag fun p q n => by_contra fun z =>
      n (w.matrix_linear_eq_lem_11906 (fun i => h _ (MatrixLinearNs2814 _ i (mem_univ i))) z).symm).symm⟩
    rw [smul_one_eq_diagonal, diagonal_apply_eq]
    refine congrArg _ (funext fun p => w.propIndicator (P := fun m => ∀ a, d ⟨m, a⟩ = d ⟨0, w.z.1⟩) (fun _ => rfl) (fun m a i _ k b => ?_) _ p.2 _)
    have := congrFun₂ (h _ (mvpoly_poly_mem_lem_184 (w.matrix_linear_eq_zero_lem_142 (mem_univ i)))) ⟨m, a⟩ ⟨_, b⟩
    rw [diagonal_mul, mul_diagonal, w.matrix_linear_eq_lem_1642, if_pos rfl, mul_one, one_mul] at this
    exact this ▸ k a
  swap
  · have c : ∀ (P : IsMvpolyPolyEqPred104 r → Prop) [DecidablePred P], (#{m ∈ s | P m} : ℂ) = ∑ p : s, if P p then 1 else 0 := fun P _ => by
      rw [sum_coe_sort s fun m => if P m then (1 : ℂ) else 0, sum_boole]
    generalize e : (#{m ∈ s | wt A ϖ m o = 1} : ℂ) = N
    generalize e' : (#{m ∈ s | Even (IsPolynomialRingsIffPred48 (I' i) m + π) ∧ wt A ϖ m o = 1} : ℂ) = N'
    have k : diagonal (fun p => N * (if p ∈ CoreArithmeticNs3786 s (I' i) π then 1 else 0) - N') = N • idealSumDef (CoreArithmeticNs3786 s (I' i) π) - N' • 1 := by
      rw [idealSumDef, ← diagonal_smul, smul_one_eq_diagonal, diagonal_sub]; rfl
    have := w.polynomial_rings_eq_lem_86 (d := fun p => N * (if p ∈ CoreArithmeticNs3786 s (I' i) π then 1 else 0) - N') (t.sub i).2
      (fun X m => by rw [k]; simp [sub_mul, mul_sub, matrix_linear_eq_lem_4586 π X m]) a (by
      refine Eq.trans ?_ (sub_eq_zero.2 (mul_comm N N'))
      nth_rw 2 [← e']
      nth_rw 3 [← e]
      rw [c, c, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by simp only [matrix_linear_iff_of_matrix_lem_58]; grind) X m
    rw [k] at this
    simpa [mul_sub, sub_eq_zero, mul_comm] using this
  obtain ⟨le, cn⟩ := t.sub i
  obtain ⟨_, ⟨σ, rfl⟩, m0, nd⟩ := t.nd i
  have finrank_submodule_exists_of_card_zmod_lem : IsMatrixMemPred10 E (absMeasurableDef (CoreArithmeticNs3786 s (I' i) π)) := fun p q => by
    rw [absMeasurableDef, diagonal_apply]
    split_ifs
    exacts [neg_mem (one_mem _), one_mem _, zero_mem _]
  have mvpolyPolyIdealDef_142 : ∀ d, absMeasurableDef (CoreArithmeticNs3786 s (I' i) π) * diagonal d * absMeasurableDef (CoreArithmeticNs3786 s (I' i) π) = diagonal d := fun d => by
    rw [show absMeasurableDef _ * diagonal d = _ from mvpoly_poly_det_exists_lem_2 _ _, mul_assoc]
    exact (congrArg _ (matrix_linear_lt_lem_176 _)).trans (mul_one _)
  refine ⟨⟨⟨matrix_linear_lt_lem_176 _, finrank_submodule_exists_of_card_zmod_lem, finrank_submodule_exists_of_card_zmod_lem, by rw [matrix_linear_iff_lem_760, mvpolyPolyIdealDef_142]⟩, fun _ => mvpoly_poly_det_exists_lem_2 _ _, fun X m => and_self_iff.2 (card_abs_le_of_matrix_lem_16 (P := .comap
    (LinearMap.mulRight ℂ (absMeasurableDef (CoreArithmeticNs3786 s (I' i) π)) ∘ₗ LinearMap.mulLeft ℂ (absMeasurableDef (CoreArithmeticNs3786 s (I' i) π))) (complexAnalyticDef_6 A ϖ s col I)) (fun v a => ?_)
      (fun j a => (congrArg (· ∈ complexAnalyticDef_6 A ϖ s col I) (mvpolyPolyIdealDef_142 _)).mpr (MatrixLinearNs2814 _ j a)) m)⟩,
    ⟨w.matrix_linear_le_lem_2338 cn, card_abs_le_of_matrix_lem_16 (fun v a => mvpoly_poly_mem_lem_184 (a.mono le)) fun j a => MatrixLinearNs2814 _ j (le a), matrix_linear_eq_lem_4586 π⟩, fun τ X m pp c => matrix_det_le_of_cont_lem m fun p q n => ?_,
    ⟨σ, fun W lw h Z m => ?_⟩, ?_⟩
  · show absMeasurableDef _ * zmodDef_102 A ϖ s col v * absMeasurableDef _ ∈ complexAnalyticDef_6 A ϖ s col I
    rw [matrix_eq_lem_1894, Matrix.smul_mul, mul_assoc, matrix_linear_lt_lem_176, mul_one]
    exact Submodule.smul_mem _ _ (mvpoly_poly_mem_lem_184 a)
  · obtain ⟨a1, a2, a3⟩ := matrix_linear_ne_zero_lem_792 m pp n
    have := matrix_linear_iff_lem_754 _ c n
    rw [matrix_linear_iff_of_matrix_lem_58, matrix_linear_iff_of_matrix_lem_58, ← sub_add_cancel q.1 p.1, matrix_linear_mem_lem_666] at this
    exact ⟨a2, mvpoly_poly_mem_lem_184 (t.core_arithmetic_eq_of_matrix_lem_476 i _ _ ⟨τ, rfl⟩ a3 a1 (by grind))⟩
  · convert comp (𝒟 := (fun v (p : s) => v ⬝ᵥ wt A ϖ p.1) '' {v | ArtinGaloisNs2632 A (I' i) v ∧ v ⬝ᵥ μ σ ≠ 0}) (Set.forall_mem_image.2 fun v a => ?_) m
      (fun p q => -((q.1 - p.1) ⬝ᵥ μ σ : ℤ)) fun p q p' q' n n' k => ?_ using 1
    · ext p q
      simp [matrix_linear_le_lem_12]; ring
    · have b := matrix_linear_ne_zero_of_abs_lem (A := A) (ϖ := ϖ) (s := s) (col := col) (IsMvpolyPolyCardExistsPred10 σ v (a.1.mono (subset_univ _))) a.2
      exact (congrArg (AbelianHeightsNs16 · W) (w.matrix_linear_eq_lem_8816 a.1)).mp ((h _ (mvpoly_poly_mem_lem_184 a.1) b).matrix_linear_le_of_matrix_lem_2 (h _ (w.submodule_mem_lem_360 a.1) fun p q n => by rw [← b q p n]; ring))
    · rw [nd _ _ ((rep (lw m)).1 p q n) ((rep (lw m)).1 p' q' n') fun j a => sub_eq_zero.1 (w.artin_galois_le_of_submodule_sum_lem cn m0 (x := A *ᵥ _ - A *ᵥ _)
        (fun v b c => by rw [dotProduct_sub, ← w.absDef_16, ← w.absDef_16]; exact sub_eq_zero.2 (k _ ⟨v, ⟨b, c⟩, rfl⟩)) j a)]
  let g := (I' i).orderEmbOfFin rfl
  have g1 : ∀ a, g a ∈ I' i := orderEmbOfFin_mem _ _
  have g2 : ∀ j ∈ I' i, ∃ a, g a = j := fun j a => (range_orderEmbOfFin _ rfl).ge a
  have re := fun a => w.matrix_linear_eq_zero_lem_142 (g1 a)
  refine ⟨_, A.submatrix g g, fun a => zmodDef_102 A ϖ s col (Pi.single (g a) 1), fun a => -(η (g a) : ℂ)⁻¹, fun τ a => μ τ (g a), cn.1,
    by rw [transpose_submatrix, w.sym], (PosDef.of_dotProduct_mulVec_pos w.sym w.pos).submatrix g.injective, fun S ⟨a, b⟩ c => ?_,
    ⟨σ, fun z => ?_⟩, fun a => ⟨w.two _, w.matrix_linear_ne_zero_lem_226 _, matrix_linear_eq_lem_13346 E, ?_, fun τ => by rw [matrix_linear_eq_lem_9760, single_dotProduct, one_mul], fun b =>
      ⟨fun n => ⟨w.neg _ _ (g.injective.ne n), ?_⟩, ?_⟩⟩, ⟨w.sum_eq_lem_6, fun a => w.submodule_lt_lem.1.2 _ (g1 a)⟩,
    fun W h => w.submodule_lt_lem.2 ⟨h.1, fun j a => let ⟨b, e⟩ := g2 j a; e ▸ h.2 b⟩⟩
  · classical
    have := (cn.2 {j ∈ I' i | ∃ a ∈ S, g a = j} (filter_subset _ _) ⟨_, mem_filter.2 ⟨g1 a, a, b, rfl⟩⟩ fun j u k v z => by
      obtain ⟨-, a, b, rfl⟩ := mem_filter.1 u
      obtain ⟨d, rfl⟩ := g2 k v
      exact mem_filter.2 ⟨v, d, c a b d z, rfl⟩).ge
    exact Set.eq_univ_of_forall fun a => let ⟨_, _, u, e⟩ := mem_filter.1 (this (g1 a)); g.injective e ▸ u
  · obtain ⟨j, a, b⟩ := m0
    obtain ⟨d, rfl⟩ := g2 j a
    exact b (congrFun z d)
  · rw [matrix_prod_ne_zero_lem, prod_eq_lem_324 val_fld_3528, smul_smul, prod_eq_single (g a) (fun j _ n => by simp [n]) (by simp)]
    simp [val_fld_3528]
  · have := w.neg _ _ (g.injective.ne n)
    have e : Pi.single (g a) 1 ⬝ᵥ A *ᵥ -Pi.single (g b) 1 = -A (g a) (g b) := by simp [mulVec_neg]
    have k := w.matrix_linear_le_of_matrix_lem_2 (re a) (re b).mvpoly_poly_eq_lem_14 (by omega)
    rw [if_neg (by omega), zero_smul, sub_eq_zero] at k
    simp only [w.MatrixLinearNs312, Matrix.mul_smul, Matrix.smul_mul, k]
  · simp only [w.matrix_linear_eq_lem_8816 (re b), w.MatrixLinearNs1970, w.deriv_eq_zero_lem, Int.cast_smul_eq_zsmul]
    simp

end PureShimura.MatrixLinearNs1342
