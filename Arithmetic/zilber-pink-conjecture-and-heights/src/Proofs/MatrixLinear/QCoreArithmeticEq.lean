import Proofs.ComplexAnalytic.QArtinGaloisNs928
import Proofs.CombinatoricsGraph.MatrixLinearNs2CombinatoricsGraphNs1052
import Proofs.LinearRecurrence.LinearRecurrenceNs98ArtinGaloisEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.Q
open Matrix Complex PureShimura.CoreArithmeticNs1734 PureShimura.L PureShimura.MatrixLinearNs1452 PureShimura.MatrixLinearNs1452.MatrixLinearNs2
section
variable {n l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} (σ : Std H) {V W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} {a : IsPolynomialRingsEqPred490 n ℂ} {i j : Fin n}
theorem core_arithmetic_eq_lem_4742 (h : H.wt i = 0) : SchemesCurvesNs156 H (Pi.single i 1 : IsPolynomialRingsEqPred490 n ℂ) := fun _ e =>
  Pi.single_eq_of_ne (fun c => e (by rw [c, h])) _
theorem sum_eq_zero_lem_148 {z : IsPolynomialRingsEqPred490 n ℂ} (h : SchemesCurvesNs156 H a) (k : SchemesCurvesNs156 H z) : ad H.L ℂ a *ᵥ z = 0 := funext fun i =>
  show ∑ j, ad H.L ℂ a i j * z j = 0 from Finset.sum_eq_zero fun j _ => by_contra fun e => by
    obtain ⟨c, -, f⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((CoreArithmeticNs2402.matrix_sum_eq_lem_22 a i j).symm.trans_ne (left_ne_zero_of_mul e))
    obtain ⟨rfl, g⟩ := matrix_linear_ne_zero_lem_756 (by_contra fun g => left_ne_zero_of_mul f (h c g)) (Int.cast_ne_zero.1 (right_ne_zero_of_mul f))
    exact right_ne_zero_of_mul e (k _ g)
include σ
theorem matrix_linear_exists_lem_1072 (k : Fin l) : ∃ h, SchemesCurvesNs156 H h ∧ ad H.L ℂ h = diagonal fun a => (H.wt a k : ℂ) := by
  obtain ⟨h, e⟩ := (core_arithmetic_exists_lem_1322 σ ℂ).tot_deg_ne_zero_lem_2 (core_arithmetic_eq_zero_lem_442 (Pi.single k 1))
  exact ⟨h, fun i c => (core_arithmetic_exists_lem_1322 σ ℂ).coreArithmeticDef_100 (e ▸ core_arithmetic_mem_lem_682 _) c, e.symm.trans (by simp [matrix_linear_le_lem_12])⟩
theorem mvpolyPolySuppDef_10 (st : ∀ h, SchemesCurvesNs156 H h → ∀ a ∈ V, ad H.L ℂ h *ᵥ a ∈ V) (m : a ∈ V) (i : Fin n) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ b ∈ V, b i = c * a i ∧ ∀ j, H.wt j ≠ H.wt i → b j = 0 := by
  suffices ∀ s : Finset (Fin n), ∃ c : ℂ, c ≠ 0 ∧ ∃ b ∈ V, b i = c * a i ∧ ∀ j ∈ s, H.wt j ≠ H.wt i → b j = 0 from
    (this Finset.univ).imp fun _ => And.imp_right (Exists.imp fun _ h => ⟨h.1, h.2.1, fun j => h.2.2 j (Finset.mem_univ j)⟩)
  refine Finset.induction ⟨1, one_ne_zero, a, m, (one_mul _).symm, fun _ h => (Finset.notMem_empty _ h).elim⟩
    fun j s _ ⟨c, c0, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ => ?_
  by_cases e : H.wt j = H.wt i
  · exact ⟨c, c0, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, (Finset.forall_mem_insert _ _ _).2 ⟨fun f => (f e).elim, polynomial_rings_eq_lem_3516⟩⟩
  obtain ⟨k, e⟩ := Function.ne_iff.1 e
  obtain ⟨h, h1, h2⟩ := matrix_linear_exists_lem_1072 σ k
  refine ⟨((H.wt i k : ℂ) - H.wt j k) * c, mul_ne_zero (sub_ne_zero.2 (Int.cast_injective.ne e.symm)) c0, _,
    sub_mem (st h h1 b mvpoly_poly_eq_lem_1986) (V.smul_mem (H.wt j k : ℂ) mvpoly_poly_eq_lem_1986), ?_, (Finset.forall_mem_insert _ _ _).2 ⟨fun _ => ?_, fun r p q => ?_⟩⟩ <;>
    simp only [h2, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
  exacts [by rw [polynomial_rings_eq_lem_4406]; ring, sub_self _, by rw [polynomial_rings_eq_lem_3516 r p q]; ring]
theorem matrix_linear_mem_lem_2778 (st : ∀ h, SchemesCurvesNs156 H h → ∀ a ∈ V, ad H.L ℂ h *ᵥ a ∈ V) (m : a ∈ V) (e : a i ≠ 0) (w : H.wt i ≠ 0) :
    Pi.single i 1 ∈ V := by
  obtain ⟨c, c0, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := mvpolyPolySuppDef_10 σ st m i
  refine (V.smul_mem_iff (polynomial_rings_eq_lem_4406 ▸ mul_ne_zero c0 e : b i ≠ 0)).1 ((congrArg (· ∈ V) (funext fun j => ?_)).mp mvpoly_poly_eq_lem_1986)
  obtain rfl | d := eq_or_ne j i
  · simp
  · simp [d, polynomial_rings_eq_lem_3516 j fun f => d (H.one i j f.symm w).symm]
theorem propIndicator (co : ∀ a ∈ V, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ V) (k : ℕ) : ∀ M : Multiset (Fin n), M.card = k →
    (∀ j ∈ M, ∀ a ∈ V, ad H.L ℂ (Pi.single j 1) *ᵥ a ∈ V) → ∀ i, Pi.single i 1 ∈ V → H.wt i + (M.map H.wt).sum ≠ 0 := by
  induction k with
  | zero => intro M c _ i m; simpa [Multiset.card_eq_zero.1 c] using (co _ m i (by simp)).1
  | succ k ih =>
    intro M c st i m e
    obtain ⟨j, o⟩ := matrix_linear_eq_lem_3368 σ i
    obtain ⟨μ, ν, r⟩ := σ.artin_galois_exists_lem_268 (co _ m i (by simp)).1 o
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : ∃ b ∈ M, H.wt b ⬝ᵥ ν < 0 := by
      by_contra! p
      have := Multiset.sum_induction (0 ≤ · ⬝ᵥ ν) (M.map H.wt) (fun a b p q => add_dotProduct a b ν ▸ add_nonneg p q)
        (by simp) (Multiset.forall_mem_map_iff.2 p)
      simp only [eq_neg_of_add_eq_zero_right e, neg_dotProduct, r.two] at this
      omega
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem mvpoly_poly_eq_lem_1986
    obtain ⟨d, f⟩ := Function.ne_iff.1 (show ad H.L ℂ (Pi.single b 1) *ᵥ Pi.single i 1 ≠ 0 from fun z => by
      have := r.matrix_linear_exists_lem_284 (core_arithmetic_exists_lem_1322 σ ℂ) (mul_div_cancel₀ (μ : ℂ) two_ne_zero) (matrix_linear_mem_lem_176 b)
      rw [r.z (matrix_linear_mem_lem_188 (matrix_linear_mem_lem_176 b) r.core_arithmetic_eq_lem_9840) (.inl (by omega)), matrix_eq_lem_1910 _ (Pi.single b 1), z] at this
      simpa [polynomial_rings_eq_lem_4406.ne, r.ne] using congrFun this b)
    refine ih M (by simpa using c) (fun j p => st j (Multiset.mem_cons_of_mem p)) d (co _ (st b mvpoly_poly_eq_lem_1986 _ m) d f).2 ?_
    rw [H.matrixLinearDef_1292 b i d (by simpa [deriv_coeff_nat_deg_eq_lem_10] using f), ← e, Multiset.map_cons, Multiset.sum_cons, add_comm (H.wt b), add_assoc]
theorem polynomial_rings_ne_zero_of_matrix_abs_lem (artin_galois_le_lem_2234 : ∀ a ∈ W, ∀ b ∈ W, ad H.L ℂ a *ᵥ b ∈ W) (matrix_deriv_coeff_eq_lem : ∀ h, SchemesCurvesNs156 H h → h ∈ W) (ce : ∀ z, SchemesCurvesNs156 H z →
    (∀ a ∈ W, ∀ b ∈ W, a ⬝ᵥ matrix_linear_mem_lem_2370 H.L ℂ *ᵥ ad H.L ℂ b *ᵥ z = 0) → ∀ a ∈ W, ad H.L ℂ z *ᵥ a = 0) :
    ∃ Λ : ArtinGaloisFramesNs l, ∀ a, a ∈ W ↔ ∀ i, a i ≠ 0 → H.wt i ∈ Λ := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ), ∀ v, v ∈ P ↔ ∀ a ∈ W, a ⬝ᵥ matrix_linear_mem_lem_2370 H.L ℂ *ᵥ v = 0 :=
    ⟨(toBilin' (matrix_linear_mem_lem_2370 H.L ℂ)).orthogonal W, fun v => by
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.isOrtho_def, toBilin'_apply']⟩
  have artinGaloisDef_1286 : ∀ a ∈ W, ∀ v ∈ P, ad H.L ℂ a *ᵥ v ∈ P := fun a m v p => (hP _).2 fun b q => by
    rw [← neg_eq_zero, ← matrix_eq_lem_1636, (hP v).1 p _ (artin_galois_le_lem_2234 a m b q)]
  have coreArithmeticDef_1054 : ∀ a ∈ W, ∀ i, a i ≠ 0 → Pi.single i 1 ∈ W := fun a m i e => (eq_or_ne (H.wt i) 0).elim
    (fun w => matrix_deriv_coeff_eq_lem _ (core_arithmetic_eq_lem_4742 w)) (matrix_linear_mem_lem_2778 σ (fun h c => artin_galois_le_lem_2234 h (matrix_deriv_coeff_eq_lem h c)) m e)
  have kw : ∀ (R : Type) [CommRing R] i j, H.wt i + H.wt j ≠ 0 → matrix_linear_mem_lem_2370 H.L R i j = 0 := fun R _ i j e => by
    have := matrix_linear_eq_lem_12614 (L := H.L) (R := R) (Pi.single i 1) (Pi.single j 1)
    rw [single_one_dotProduct, mulVec_single_one] at this
    exact this.trans (Finset.sum_eq_zero fun a _ => matrix_abs_lt_lem_56 (S'' := {H.wt i + H.wt j}) (matrix_linear_eq_zero_lem_1540 (S := {H.wt i}) rfl)
      (matrix_linear_eq_zero_lem_1540 (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; rfl) a a (by simpa [eq_comm] using e))
  have mvpoly_poly_eq_lem_1628 : ∀ a ∈ P, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ P := fun a m i e => by
    refine (and_iff_left_of_imp (matrix_linear_mem_lem_2778 σ (fun h c => artinGaloisDef_1286 h (matrix_deriv_coeff_eq_lem h c)) m e)).2 fun w => ?_
    obtain ⟨c, c0, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := mvpolyPolySuppDef_10 σ (fun h c => artinGaloisDef_1286 h (matrix_deriv_coeff_eq_lem h c)) m i
    refine mul_ne_zero c0 e (polynomial_rings_eq_lem_4406.symm.trans (congrFun (eq_zero_of_mulVec_eq_zero (v := b) (core_arithmetic_exists_lem_1322 σ ℂ).matrix_linear_mem_lem_2370.ne_zero
      (funext fun j => ?_)) i))
    exact (eq_or_ne (H.wt j) 0).elim (fun q => (single_one_dotProduct j _).symm.trans ((hP b).1 mvpoly_poly_eq_lem_1986 _ (matrix_deriv_coeff_eq_lem _ (core_arithmetic_eq_lem_4742 q))))
      fun q => show ∑ r, matrix_linear_mem_lem_2370 H.L ℂ j r * b r = 0 from Finset.sum_eq_zero fun r _ => (eq_or_ne (H.wt r) (H.wt i)).elim (fun u => mul_eq_zero_of_left
        (kw ℂ j r (by rwa [u, w, add_zero])) _) fun u => mul_eq_zero_of_right _ (polynomial_rings_eq_lem_3516 r u)
  have op : ∀ i j, H.wt i + H.wt j = 0 → Pi.single i 1 ∉ W → Pi.single j 1 ∈ P := fun i j o e => (hP _).2 fun a m => by
    rw [mulVec_single_one]
    exact Finset.sum_eq_zero fun r _ => by_contra fun u => e (H.one i r (add_right_cancel (o.trans (by_contra fun z =>
      right_ne_zero_of_mul u (kw ℂ r j (Ne.symm z))))) (fun w => e (matrix_deriv_coeff_eq_lem _ (core_arithmetic_eq_lem_4742 w))) ▸ coreArithmeticDef_1054 a m r (left_ne_zero_of_mul u))
  have em : ∀ i, Pi.single i 1 ∈ W → Pi.single i 1 ∉ P := fun i m p => by
    obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), ∀ i, i ∈ R ↔ Pi.single i 1 ∈ W ⊓ P := ⟨Finset.univ.filter
      (Pi.single · 1 ∈ W ⊓ P), fun _ => Finset.mem_filter_univ _⟩
    have c2 : ∀ a ∈ W ⊓ P, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ W ⊓ P := fun a m i e =>
      ⟨(mvpoly_poly_eq_lem_1628 a m.2 i e).1, coreArithmeticDef_1054 a m.1 i e, (mvpoly_poly_eq_lem_1628 a m.2 i e).2⟩
    have s2 : ∀ a ∈ W, ∀ v ∈ W ⊓ P, ad H.L ℂ a *ᵥ v ∈ W ⊓ P := fun a m v p => ⟨artin_galois_le_lem_2234 a m v p.1, artinGaloisDef_1286 a m v p.2⟩
    obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 σ.core_arithmetic_exists_lem_1106.matrix_linear_mem_lem_2370) fun j => ∑ r ∈ R, (H.L.c j r r : ℝ)
    have matrix_linear_mem_lem_1776 : ∀ u, u ⬝ᵥ matrix_linear_mem_lem_2370 H.L ℂ *ᵥ mvpoly_poly_eq_lem_10 z = ∑ r ∈ R, ad H.L ℂ u r r := fun u => by
      rw [show matrix_linear_mem_lem_2370 H.L ℂ = (matrix_linear_mem_lem_2370 H.L ℝ).map ofReal from (CoreArithmeticNs2402.ideal_matrix_prime_exists_lem ofRealHom).symm, ← matrix_linear_eq_of_matrix_lem_1158, hz]
      simp only [CoreArithmeticNs2402.matrix_sum_eq_lem_22, dotProduct, mvpoly_poly_eq_lem_10, ofReal_sum, ofReal_intCast, Finset.mul_sum]
      exact Finset.sum_comm
    have matrix_linear_ne_zero_lem_38 : SchemesCurvesNs156 H z := fun j w => by
      have := congrFun (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 σ.core_arithmetic_exists_lem_1106.matrix_linear_mem_lem_2370) (a₁ := MatrixLinearNs342 H ℝ 0 *ᵥ z) (a₂ := z) (by
        rw [mulVec_mulVec, matrix_eq_zero_lem_40, ← mulVec_mulVec, hz]
        refine funext fun r => (mulVec_diagonal _ _ r).trans ?_
        split_ifs with q
        exacts [one_mul _, (zero_mul _).trans (Finset.sum_eq_zero fun u _ => Int.cast_eq_zero.2 (by_contra fun f =>
          q (by simpa using H.matrixLinearDef_1292 _ _ _ f))).symm])) j
      rwa [MatrixLinearNs342, mulVec_diagonal, if_neg w, zero_mul, eq_comm] at this
    have matrix_linear_mem_lem_616 := ce (mvpoly_poly_eq_lem_10 z) (fun j w => ofReal_eq_zero.2 (matrix_linear_ne_zero_lem_38 j w)) fun a p b q => by
      have k : ∀ a, ∀ b ∈ W, ∀ r ∈ R, (ad H.L ℂ a * ad H.L ℂ b) r r = ∑ u ∈ R, ad H.L ℂ a r u * ad H.L ℂ b u r :=
        fun a b q r o => (Finset.sum_subset R.subset_univ fun u _ f => mul_eq_zero_of_right _ (by_contra fun g =>
          f ((hR u).2 (c2 _ (s2 b q _ ((hR r).1 o)) u (by rwa [mulVec_single_one])).2))).symm
      rw [← neg_eq_zero, ← matrix_eq_lem_1636, matrix_linear_mem_lem_1776, matrix_linear_eq_lem_4996]
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Finset.sum_congr rfl (k a b q), Finset.sum_congr rfl (k b a p)]
      rw [Finset.sum_comm]
      simp only [mul_comm, sub_self]
    obtain ⟨τ, e⟩ := σ.matrix_linear_prop_of_mvpoly_poly_lem_16 matrix_linear_ne_zero_lem_38
    have polynomialRingsDef_754 := (matrix_linear_mem_lem_1776 (mvpoly_poly_eq_lem_10 z)).trans (Finset.sum_eq_zero fun r o =>
      congrFun ((mulVec_single_one _ r).symm.trans (matrix_linear_mem_lem_616 _ ((hR r).1 o).1)) r)
    rw [matrix_linear_eq_lem_12614, matrix_eq_lem_400, e, matrix_linear_le_lem_12, diagonal_map ofReal_zero, diagonal_mul_diagonal, trace_diagonal] at polynomialRingsDef_754
    norm_cast at polynomialRingsDef_754
    obtain rfl : z = 0 := σ.core_arithmetic_exists_lem_1106.inj (e.trans ((congrArg diagonal (funext fun a =>
      (Finset.sum_mul_self_eq_zero_iff _ _).1 polynomialRingsDef_754 a (Finset.mem_univ a))).trans diagonal_zero))
    refine propIndicator σ c2 _ (R.erase i).1 rfl (fun j o => s2 _ ((hR j).1 (Finset.mem_of_mem_erase o)).1) i ⟨m, p⟩
      ((Finset.add_sum_erase R H.wt ((hR i).2 ⟨m, p⟩)).trans (funext fun k => ?_))
    obtain ⟨h, -, f⟩ := matrix_linear_exists_lem_1072 σ k
    have := matrix_linear_mem_lem_1776 h
    simp only [f, diagonal_apply_eq, show mvpoly_poly_eq_lem_10 (0 : IsPolynomialRingsEqPred490 n ℝ) = 0 from rfl, mulVec_zero, dotProduct_zero] at this
    rw [Finset.sum_apply]
    exact_mod_cast this.symm
  refine ⟨.closure (H.wt '' {i | Pi.single i 1 ∈ W}), fun a => ⟨fun m i e => AddSubgroup.subset_closure ⟨i, coreArithmeticDef_1054 a m i e, rfl⟩,
    fun h => ?_⟩⟩
  rw [pi_eq_sum_univ' a]
  refine sum_mem fun i _ => (eq_or_ne (a i) 0).elim (fun e => by rw [e, zero_smul]; exact zero_mem _) fun e =>
    W.smul_mem _ (by_contra fun u => ?_)
  obtain ⟨M, m1, log_sum_prod_exists_lem⟩ : ∃ M : Multiset (Fin n), (∀ j ∈ M, Pi.single j 1 ∈ W) ∧ (M.map H.wt).sum = H.wt i := by
    refine AddSubgroup.closure_induction_left (p := fun v _ => ∃ M : Multiset (Fin n), (∀ j ∈ M, Pi.single j 1 ∈ W) ∧
      (M.map H.wt).sum = v) ⟨0, by simp, rfl⟩ ?_ ?_ (h i e) <;> rintro _ ⟨j, o, rfl⟩ _ - ⟨M, m, rfl⟩
    · exact ⟨j ::ₘ M, Multiset.forall_mem_cons.2 ⟨o, m⟩, by simp⟩
    · obtain ⟨r, q⟩ := matrix_linear_eq_lem_3368 σ j
      exact ⟨r ::ₘ M, Multiset.forall_mem_cons.2 ⟨by_contra fun f => em j o (op r j ((add_comm _ _).trans q) f), m⟩, by
        simp [eq_neg_of_add_eq_zero_right q]⟩
  obtain ⟨j, o⟩ := matrix_linear_eq_lem_3368 σ i
  exact propIndicator σ mvpoly_poly_eq_lem_1628 _ M rfl (fun r q => artinGaloisDef_1286 _ (m1 r q)) j (op i j o u) (by rw [log_sum_prod_exists_lem, add_comm, o])
end
variable {D : PolynomialRingsNs280} {s : PolynomialRingsNs1658} {E : MatrixLinearNs718 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {y b : IsPolynomialRingsEqPred490 D.n ℝ}
theorem CoreArithmeticStepNs2.matrixLinearDef_1370 (h : CoreArithmeticStepNs2 E S) (m : y ∈ D.X) (e : ad D.L ℝ y *ᵥ b = 0) :
    Module.End.IsSemisimple (toLin' (ad s.H.L ℂ (E *ᵥ mvpoly_poly_eq_lem_10 b))) := by
  classical
  generalize hf : toLin' (ad s.H.L ℂ (E *ᵥ mvpoly_poly_eq_lem_10 b)) = f
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero ((Polynomial.separable_prod_X_sub_C_iff'
    (s := (minpoly ℂ f).roots.toFinset) (f := id)).2 fun _ _ _ _ => id).squarefree (LinearMap.ext fun z => ?_)
  generalize hg : Polynomial.aeval (R := ℂ) f _ = g
  have c : ad D.L ℝ y * ad D.L ℝ b = ad D.L ℝ b * ad D.L ℝ y := sub_eq_zero.1 ((matrix_linear_eq_lem_4996 y b).symm.trans (by rw [e, sum_eq_zero_lem_176]))
  have := congrArg (E *ᵥ · *ᵥ S *ᵥ z) (MatrixLinearNs806.LinearRecurrenceNs98.mvpolyPolySumDef_28 (connectedComponentIn_subset _ _ m).2 (A := ad D.L ℝ b)
    (M := S * LinearMap.toMatrix' g * E) (M' := 0) (by
      linear_combination (norm := (simp only [two_smul]; noncomm_ring)) -(matrix_linear_eq_lem_290 (L := D.L) b * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) -
        (2 : ℝ) • (matrix_linear_mem_lem_2370 D.L ℝ * (c * ad D.L ℝ y + ad D.L ℝ y * c))) fun μ v q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    obtain o | o := eq_or_ne (E *ᵥ v) 0
    · rw [o, map_zero, mulVec_zero]
    have u : Module.End.HasEigenvector f μ (E *ᵥ v) := ⟨Module.End.mem_eigenspace_iff.2 (by
      rw [← hf, toLin'_apply, ← h.matrix_linear_eq_lem_13958, matrix_eq_lem_400, q, mulVec_smul]), o⟩
    rw [← hg, Module.End.aeval_apply_of_hasEigenvector u, Polynomial.eval_prod, Finset.prod_eq_zero (Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (minpoly.ne_zero_of_finite ℂ f)).2 (Module.End.isRoot_of_hasEigenvalue
        (Module.End.hasEigenvalue_of_hasEigenvector u)))) (by simp), zero_smul, mulVec_zero])
  simpa only [← mulVec_mulVec, h.sum_eq_lem_1098, LinearMap.toMatrix'_mulVec, zero_mulVec, mulVec_zero, LinearMap.zero_apply] using this
theorem tor (matrixLinearDef_1370 : MatrixLinearNs1452.CoreArithmeticNs3092) {z : IsPolynomialRingsEqPred490 s.s.N ℂ} (a : Module.End.IsSemisimple (toLin' (ad s.H.L ℂ z)))
    (c : ∀ v, ad s.H.L ℂ z *ᵥ v = 0 → ad s.H.L ℂ (coeff_eq_lem_2 s) *ᵥ v = 0) : ∃ q ∈ G s.H ⊤ (⊤ : Subring ℂ), CoreArithmeticNs3732 s.H s.μ q ∧
      ∀ v, SchemesCurvesNs156 s.H (q *ᵥ v) → ad s.H.L ℂ z *ᵥ v = 0 := by
  obtain ⟨n, -, matrixLinearDef_1370⟩ := matrixLinearDef_1370 _ _ s.H s.hH.1
  obtain ⟨-, s2, witt_subspace_eq_lem_2272⟩ := matrixLinearDef_1370 ⊤ ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)⟩
  obtain ⟨n, γ⟩ := MatrixLinearStruct130 s.hH.1
  replace γ := γ n le_rfl ℂ (Nat.cast_ne_zero.2 n.factorial_ne_zero).isUnit
  obtain ⟨h, h1, h2⟩ := s2 z a
  rw [matrix_linear_eq_lem_10742 γ.two] at h1
  obtain ⟨-, i, i'⟩ := polynomial_rings_mem_lem_516 s.hH.1 h1
  have hm : MatrixLinearNs2814 _ h := (complex_analytic_eq_lem_578 h1).1.2
  have k : ∀ v, SchemesCurvesNs156 s.H (h *ᵥ v) → ad s.H.L ℂ z *ᵥ v = 0 := fun v d => by
    rw [← one_mulVec (_ *ᵥ v), ← i', ← mulVec_mulVec, hm.matrix_linear_le_of_matrix_lem_2, sum_eq_zero_lem_148 h2 d, mulVec_zero]
  have u := (hm.mul (matrix_linear_eq_lem_12336 s.μ γ.two.unit)).mul (hm.core_arithmetic_eq_lem_90 i)
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := witt_subspace_eq_lem_2272 _ (matrix_linear_ne_zero_lem_494 s.μ trivial trivial) _ (γ.tor u (matrix_linear_exists_lem_1462 (matrix_linear_exists_lem_1462 i ((core_arithmetic_eq_lem_826 _ _ _).trans (by
    rw [mul_inv_cancel, core_arithmetic_eq_lem_22838]))) i') (γ.polynomial_rings_exists_lem u (ext_iff_mulVec.2 fun v => by
      have d := c _ (k (h⁻¹ *ᵥ MatrixLinearNs342 s.H ℂ 0 *ᵥ v) (by
        rw [mulVec_mulVec, i, one_mulVec]; exact fun j e => (mulVec_diagonal _ _ j).trans (by rw [if_neg e, zero_mul])))
      rw [coeff_eq_lem_2, matrix_linear_eq_zero_lem_1314, CoreArithmeticNs2402.ArtinGaloisNs636.linear_recurrence_eq_lem_392, smul_mulVec, smul_eq_zero_iff_right I_ne_zero] at d
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show s.H.tensorPower s.μ γ.two.unit *ᵥ h⁻¹ *ᵥ MatrixLinearNs342 s.H ℂ 0 *ᵥ v =
        h⁻¹ *ᵥ MatrixLinearNs342 s.H ℂ 0 *ᵥ v from funext fun j => (mulVec_diagonal _ _ j).trans ((mul_eq_zero.1 ((mulVec_diagonal _ _ j).symm.trans
          (congrFun d j))).elim (fun e => by rw [Int.cast_eq_zero.1 e, _root_.zpow_zero, Units.val_one, one_mul])
            fun e => by rw [e, mul_zero]), mulVec_mulVec, i, one_mulVec])) fun _ => trivial) h h1 (by
    rw [mul_assoc, i', mul_one])
  obtain ⟨complexAnalyticDef_128, j, j'⟩ := polynomial_rings_mem_lem_516 s.hH.1 abelianHeightsDef_260.1
  obtain ⟨-, ω, o, -⟩ := γ.combinatorics_graph_mem_lem_20 abelianHeightsDef_260
  refine ⟨w⁻¹ * h, mul_mem complexAnalyticDef_128 h1, fun a b d => ?_, fun v d => k v fun a e => ?_⟩
  · have := Matrix.ext_iff.2 (show w⁻¹ * h * s.H.tensorPower s.μ γ.two.unit = s.H.tensorPower s.μ γ.two.unit * (w⁻¹ * h) by
      rw [← one_mul (_ * (_ * h)), ← j', mul_assoc _ w, ← mul_assoc w, complexAnalyticDef_38, mul_assoc _ w, ← mul_assoc w, j, one_mul,
        mul_assoc _ _ h, i', mul_one, mul_assoc]) a b
    rw [PolynomialRingsNs1684.ArtinGaloisNs1828.tensorPower, mul_diagonal, diagonal_mul, mul_comm, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at this
    exact (mul_eq_mul_right_iff.1 this).resolve_left fun f => d.ne' (zpow_right_injective₀ (a := (2 : ℝ)) two_pos
      (by norm_num) (by simpa using congrArg norm f))
  · rw [← one_mul h, ← j, mul_assoc, ← mulVec_mulVec]
    exact show ∑ b, w a b * ((w⁻¹ * h) *ᵥ v) b = 0 from Finset.sum_eq_zero fun b _ => (eq_or_ne (s.H.wt b) 0).elim (fun f => mul_eq_zero_of_left
      (o a b (by rwa [f, map_zero])) _) fun f => mul_eq_zero_of_right _ (d b f)
theorem matrix_linear_eq_lem_6244 (matrixLinearDef_1370 : MatrixLinearNs1452.CoreArithmeticNs3092) : IsArtinGaloisExistsPred88 := fun D s E y p U t g => by
  obtain ⟨n, l, f, e, -⟩ := prod_mem_of_submodule_lem_12 p
  have a := (tac_step_4 s).mvpoly_poly_eq_lem_14.linear_recurrence_eq_lem_116 l
  have k : ex s.H n ∈ G s.H ⊤ (⊤ : Subring ℂ) := MatrixLinearNs2.matrix_linear_le_lem_2096 ((core_arithmetic_iff_lem_422 (ν := s.μ) (core_arithmetic_exists_lem_1322 s.hH.1 ℂ)).2 ⟨a.1.2, by
    have : ad s.H.L ℂ n ∈ MatrixLinearNs1452.PolynomialRingsNs1658 s.H ℂ (convex_measure_le_lem_54 (⊤ : ArtinGaloisFramesNs s.l) s.μ 0) := submodule_eq_zero_lem_20 fun i c => by_contra fun d => c ⟨trivial, by
      have := (l i d).1; rw [dotProduct_neg] at this; omega⟩
    rw [ex, add_assoc, add_sub_cancel_left, pow_two]
    exact add_mem this (Submodule.smul_mem _ _ (matrix_abs_lt_lem_56 this this fun v c w d => ⟨trivial, by
      rw [add_dotProduct]; exact add_pos c.2 d.2⟩))⟩)
  have f' := CoreArithmeticNs2402.det_eq_lem f (CoreArithmeticNs2402.det_eq_of_matrix_lem_126 a)
  have p₁ := complex_analytic_eq_lem_24 p (CoreArithmeticNs2402.linear_recurrence_eq_lem_872 a).1 f'
  obtain ⟨m, ⟨S, h⟩, -⟩ := mvpoly_poly_eq_lem_294.1 p₁
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := IsMatrixLinearPropPred g
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := tor matrixLinearDef_1370 (h.matrixLinearDef_1370 m polynomial_rings_eq_lem_4406) fun v c => by
    rw [← one_mulVec (coeff_eq_lem_2 s), ← nonsing_inv_mul _ (CoreArithmeticNs2402.det_eq_of_matrix_lem_126 a), ← mulVec_mulVec, e, mulVec_mulVec, ← h.sum_eq_lem_1098 v, ← h.matrix_linear_eq_lem_13958]
    exact (congrArg _ (polynomial_rings_eq_lem_3516 _ (by rw [h.as, c, mulVec_zero])).2).trans (mulVec_zero _)
  have i := (polynomial_rings_mem_lem_516 s.hH.1 witt_subspace_eq_lem_336).2.1
  have h' := h.polynomial_rings_eq_lem_90 (complex_analytic_eq_lem_578 witt_subspace_eq_lem_336).1.2 i
  have c : ∀ z, SchemesCurvesNs156 s.H z → (S * q⁻¹) *ᵥ z ∈ core_arithmetic_le_lem U := fun z c => (polynomial_rings_eq_lem_3516 _ (by
    rw [← mulVec_mulVec, h.as, matrix_linear_ne_zero_lem_334 _ (by rwa [mulVec_mulVec, i, one_mulVec]), mulVec_zero])).1
  have p₂ := complex_analytic_eq_lem_24 p₁ (complex_analytic_eq_lem_578 witt_subspace_eq_lem_336).1 core_arithmetic_exists_lem_182
  rw [← Matrix.mul_assoc] at h' p₂
  refine ⟨_, mul_mem witt_subspace_eq_lem_336 (polynomial_rings_mem_lem_516 s.hH.1 k).1, CoreArithmeticNs2402.matrix_linear_le_lem_816 core_arithmetic_exists_lem_182 f', (fun (F : MatrixLinearNs718 s D) T (h' : CoreArithmeticStepNs2 F T) (p₂ : PolynomialRingsNs8 s F 0 y)
    (c : ∀ z, SchemesCurvesNs156 s.H z → T *ᵥ z ∈ core_arithmetic_le_lem U) => show ∃ Λ, IsPolynomialRingsEqPred386 s U t y Λ F from ?_) _ _ h' p₂ c⟩
  have u : ∀ v ∈ core_arithmetic_le_lem U, F *ᵥ v ∈ (ArtinGaloisNs928 U t y).map F.mulVecLin := fun v c => ⟨v, complex_analytic_iff_lem_36.2 (submodule_mem_lem_322 g c), rfl⟩
  obtain ⟨Λ, hΛ⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem s.hH.1 (W := (ArtinGaloisNs928 U t y).map F.mulVecLin) (by
    rintro _ ⟨a, c, rfl⟩ _ ⟨b, d, rfl⟩; exact ⟨_, complex_analytic_mem_lem_40 g c d, h'.matrix_linear_eq_lem_13958 a b⟩) (fun z d => h'.sum_eq_lem_1098 z ▸ u _ (c z d)) (by
      rintro z d o _ ⟨a, r, rfl⟩
      rw [mulVecLin_apply, ← h'.sum_eq_lem_1098 z, ← h'.matrix_linear_eq_lem_13958, complex_analytic_eq_zero_lem_34 g (c z d) (fun v w => linear_recurrence_eq_zero_lem_50 (abelian_heights_eq_lem_404 g.1) (submodule_le_lem_38 (mulVecLin _) (fun x j =>
        (congrArg (· ∈ core_arithmetic_le_lem U) (ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_mem_lem_512 _ x)).mpr (artin_galois_iff_lem_40 (matrix_linear_iff_lem_510 g.1.2.1 _ (submodule_iff_lem_144 w) x j))) (c z d)) fun v' w' => ?_)
          (complex_analytic_iff_lem_22.1 r).1, mulVec_zero]
      rw [h'.as, ← o _ (u _ (artin_galois_iff_lem_40 (submodule_iff_lem_144 w'))) _ (u _ (artin_galois_iff_lem_40 (submodule_iff_lem_144 w))), matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, (ext_iff_mulVec.2 fun x => by
        rw [h'.polynomialRingsDef_692, ← mulVec_mulVec, ← mulVec_mulVec] : ad D.L ℂ (T *ᵥ _) = T * ad s.H.L ℂ _ * F), ← Matrix.mul_assoc,
        trace_mul_comm]
      exact congrArg trace (ext_iff_mulVec.2 fun x => by simp only [← mulVec_mulVec, h'.matrix_linear_eq_lem_13958, h'.sum_eq_lem_1098]))
  exact ⟨Λ, g, p₂, Set.ext fun z => Iff.trans (exists_congr fun _ => and_congr_left' complex_analytic_iff_lem_36.symm) (hΛ z)⟩

end PureShimura.CoreArithmeticNs1968.Q
