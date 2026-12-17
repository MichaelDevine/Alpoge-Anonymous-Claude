import Proofs.Matrix.MatrixDetTraceLe10
import Proofs.MvPolynomial.MvpolyMatrixDet218

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.R.H
export aux_sym_6671.aux_sym_7303 (aux_sym_1830 AuxNs173 submoduleRingHomComplexDef_3 complexDef_293 traceSubmoduleDef auxDef_388 detDef_6 aux_sym_9070 aux_sym_235)
open Matrix Complex IntermediateField
open aux_sym_7303.P hiding det star
section
variable {T : ℝ} {k k' : ℕ} {x y : ℂ} {a b c : Type}
theorem aux_lem_2537 {B : ℝ} (h : aux_sym_1830 B x) : aux_sym_1830 B (star x) := aux_sym_7303.P.star h
theorem sum_of_complex_lem_25 [Fintype a] {B B' : ℝ} (f : a → ℂ) (h : ∀ i, aux_sym_1830 B (f i)) (hc : (Fintype.card a : ℝ) ≤ Real.exp B') :
    aux_sym_1830 (B' + B) (∑ i, f i) := by simpa using aux_sym_378 .univ 1 f (fun i _ => h i) (by simpa using hc)
def AuxNs643 (T : ℝ) (k : ℕ) (M : Matrix a b ℂ) : Prop := ∀ i j, aux_sym_1830 (T ^ k) (M i j)
theorem AuxNs643.aux_sym_1771 {M : Matrix a b ℂ} (h : AuxNs643 T k M) : AuxNs643 T k Mᴴ := fun _ _ => aux_lem_2537 (h _ _)
theorem hint (n : ℤ) (h : |(n : ℝ)| ≤ T ^ k) : aux_sym_1830 (T ^ k) n := int n (by linarith [Real.add_one_le_exp (T ^ k)])
variable (t : 2 ≤ T)
include t
theorem aux_sym_10764 (h : aux_sym_1830 (T ^ k) x) (l : k ≤ k' := by omega) : aux_sym_1830 (T ^ k') x := mono h (aux_sym_5684 t l)
theorem AuxNs643.up {M : Matrix a b ℂ} (h : AuxNs643 T k M) (l : k ≤ k' := by omega) : AuxNs643 T k' M := fun _ _ => aux_sym_10764 t (h _ _) l
theorem aux_lem_237 (h : aux_sym_1830 (T ^ k) x) (h' : aux_sym_1830 (T ^ k) y) : aux_sym_1830 (T ^ (k + 1)) (x * y) := mono (mul h h') (aux_decl_287 t k)
theorem aux_sym_5406 {p : ℕ} (l : p ≤ T) (h : aux_sym_1830 (T ^ k) x) : aux_sym_1830 (T ^ (k + 1)) (x ^ p) :=
  mono (pow h p) (by rw [pow_succ']; exact mul_le_mul_of_nonneg_right l (by positivity))
theorem aux_decl_294 [Fintype a] (l : Fintype.card a ≤ T) {f : a → ℂ} (h : ∀ i, aux_sym_1830 (T ^ (k + 1)) (f i)) : aux_sym_1830 (T ^ (k + 2)) (∑ i, f i) :=
  mono (sum_of_complex_lem_25 (B' := T ^ (k + 1)) f h (by
    linarith [Real.add_one_le_exp (T ^ (k + 1)), le_self_pow₀ (one_le_two.trans t) (k.add_one_ne_zero)])) (aux_decl_287 t _)
theorem aux_sym_1264 (h : aux_sym_1830 (T ^ (k + 1)) x) (h' : aux_sym_1830 (T ^ (k + 1)) y) : aux_sym_1830 (T ^ (k + 2)) (x + y) := by
  simpa using aux_decl_294 t (f := ![x, y]) (by simpa using t) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem AuxNs643.mul [Fintype b] (l : Fintype.card b ≤ T) {M : Matrix a b ℂ} {N : Matrix b c ℂ} (h : AuxNs643 T k M) (h' : AuxNs643 T k N) :
    AuxNs643 T (k + 2) (M * N) := fun _ _ => aux_decl_294 t l fun _ => aux_lem_237 t (h _ _) (h' _ _)
theorem AuxNs643.det {r : ℕ} (l : r ≤ T) {M : Matrix (Fin r) (Fin r) ℂ} (h : AuxNs643 T (k + 1) M) : aux_sym_1830 (T ^ (k + 3)) M.det :=
  mono (aux_sym_7303.P.det M h) (by
    rw [pow_succ' T (k + 2)]
    exact mul_le_mul l ((add_le_add le_rfl (l.trans (le_self_pow₀ (one_le_two.trans t) (k.add_one_ne_zero)))).trans (aux_decl_287 t _))
      (by positivity) (by linarith))
open scoped ComplexOrder in
theorem AuxNs209 [Fintype b] (l : Fintype.card b ≤ T) {v : a → b → ℂ} (h : ∀ i j, aux_sym_1830 (T ^ k) (v i j)) {x : b → ℂ}
    (hx : x ∈ Submodule.span ℂ (Set.range v)) (hi : ∀ j, IsIntegral ℤ (x j)) : ∃ d ≠ 0, aux_sym_1830 (T ^ (k + 4)) d ∧
      ∀ (w : b → ℂ), (∀ i, IsIntegral ℤ (w ⬝ᵥ v i)) → IsIntegral ℤ (d * w ⬝ᵥ x) := by
  obtain ⟨f, f1, f2, aux_sym_2616⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  choose I hI using f1
  have m : AuxNs643 T k (of f) := fun i j => show aux_sym_1830 _ (f i j) from hI i ▸ h _ j
  have l' := (Submodule.span ℂ (Set.range v)).finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at l'
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (f2.ge hx)
  refine ⟨_, (PosDef.mul_conjTranspose_self (of f) (vecMul_injective_iff.2 aux_sym_2616)).det_pos.ne',
    (m.mul t l m.aux_sym_1771).det t ((Nat.cast_le.2 l').trans l), fun w hw => ?_⟩
  have e : (of f * (of f)ᴴ).det • u = ((∑ i, u i • f i) ᵥ* (of f)ᴴ) ᵥ* (of f * (of f)ᴴ).adjugate := by
    rw [show ∑ i, u i • f i = u ᵥ* of f from (vecMul_eq_sum u (of f)).symm, vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc,
      mul_adjugate, vecMul_smul, vecMul_one]
  rw [dotProduct_sum, Finset.mul_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, show _ * u i = _ from congrFun e i]
  refine IsIntegral.mul ?_ (hI i ▸ hw _)
  simp only [vecMul, dotProduct]
  refine IsIntegral.sum _ fun j _ => IsIntegral.mul (IsIntegral.sum _ fun s _ => (hi s).mul (m.aux_sym_1771 _ _).1) ?_
  rw [adjugate_apply]
  refine aux_sym_10343.det (S := (integralClosure ℤ ℂ).toSubring) fun p q => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [one_mem _, zero_mem _, (m.mul t l m.aux_sym_1771 _ _).1]
theorem aux_sym_177 {p q : ℕ} (lp : p ≤ T) (lq : q ≤ T) {c c' C α β α' β' d : ℂ} {f f' : a → ℂ} (i₀ : a) (c0 : c ≠ 0) (h_step_5013 : c' ≠ 0)
    (h1 : aux_sym_1830 (T ^ k) α ∧ α ≠ 0 ∧ α ∈ aux_decl_411) (h2 : aux_sym_1830 (T ^ k) β ∧ β ∈ aux_decl_411) (h3 : aux_sym_1830 (T ^ k) α') (h4 : aux_sym_1830 (T ^ k) β' ∧ β' ≠ 0)
    (h5 : aux_sym_1830 (T ^ k) d ∧ d ≠ 0) (e1 : c * star c * α ^ p = C * β ^ q) (e2 : c' * star c' * α' ^ p = C * β' ^ q)
    (aux_sym_7858 : ∀ i, c' * star c * f i ^ p = C * f' i ^ q ∧ IsIntegral ℤ (f i)) (aux_sym_755 : f i₀ ∈ aux_decl_411 ∧ f' i₀ ∈ aux_decl_411 ∧ f' i₀ ≠ 0 ∧
      aux_sym_235 (Real.exp (T ^ k) - 1) (f i₀) ∧ aux_sym_235 (Real.exp (T ^ k) - 1) (f' i₀))
    (aux_sym_6595 : ∀ s : ℂ, (∀ i, IsIntegral ℤ (s * f' i)) → IsIntegral ℤ (s * (d * β))) :
    ∃ e ≠ 0, aux_sym_1830 (T ^ (k + 3)) e ∧ aux_sym_1830 (T ^ (k + 3)) (e * (c / c')) := by
  have s0 := star_ne_zero.2 c0
  have h_step_51066 := star_ne_zero.2 h_step_5013
  have aux_sym_3055 : ∀ i, C / (c' * star c) * f' i ^ q = f i ^ p := fun i => by rw [div_mul_eq_mul_div, ← (aux_sym_7858 i).1]; field_simp
  have aux_sym_2416 : C / (c' * star c) * β ^ q = c / c' * α ^ p := by rw [div_mul_eq_mul_div, ← e1]; field_simp
  have aux_sym_9490 : c / c' ∈ aux_decl_411 := by
    rw [← div_eq_iff (pow_ne_zero p h1.2.1), (eq_div_iff (pow_ne_zero q aux_sym_755.2.2.1)).2 (aux_sym_3055 i₀)] at aux_sym_2416
    exact aux_sym_2416 ▸ div_mem (mul_mem (div_mem (pow_mem aux_sym_755.1 p) (pow_mem aux_sym_755.2.1 q)) (pow_mem h2.2 q)) (pow_mem h1.2.2 p)
  have aux_sym_4648 : IsIntegral ℤ (C / (c' * star c) * (d * β) ^ q) := by
    obtain rfl | q0 := q.eq_zero_or_pos
    · have := (aux_sym_7858 i₀).2.pow p
      rwa [← aux_sym_3055, pow_zero, ← pow_zero (d * β)] at this
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (C / (c' * star c)) q0
    rw [← hs, ← mul_pow]
    exact (aux_sym_6595 s fun i => IsIntegral.of_pow q0 (by rw [mul_pow, hs, aux_sym_3055]; exact (aux_sym_7858 i).2.pow p)).pow q
  have z : ∀ {x y : ℂ}, aux_sym_1830 (T ^ k) x → aux_sym_1830 (T ^ k) y → aux_sym_1830 (T ^ (k + 3)) (d ^ q * x ^ p * y ^ q) := fun a b =>
    aux_lem_237 t (aux_lem_237 t (aux_sym_5406 t lq h5.1) (aux_sym_5406 t lp a)) (aux_sym_10764 t (aux_sym_5406 t lq b))
  refine ⟨_, by simp [h1.2.1, h4.2, h5.2], z h1.1 h4.1, ?_, fun σ => ?_, .inr ?_⟩
  · convert aux_sym_4648.mul (h4.1.1.pow q) using 1
    linear_combination -d ^ q * β' ^ q * aux_sym_2416
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 ?_
    rw [map_mul, norm_mul, mul_pow, norm_eq_of_ring_hom_complex_lem_3 aux_sym_9490, sq, mul_assoc ‖_‖, ← norm_mul, ← map_mul, sq,
      show d ^ q * α ^ p * β' ^ q * (c / c' * star (c / c')) = d ^ q * α' ^ p * β ^ q by
        rw [star_div₀]
        field_simp
        linear_combination d ^ q * β' ^ q * e1 - d ^ q * β ^ q * e2]
    exact mul_le_mul ((z h1.1 h4.1).2 σ) ((z h3 h2.1).2 σ) (norm_nonneg _) (Real.exp_pos _).le
  have aux_sym_8407 := one_le_pow₀ (n := k) (one_le_two.trans t)
  have aux_sym_3389 := zero_le_one.trans aux_sym_8407
  obtain ⟨L, l1, aux_sym_1247⟩ := aux_sym_7303.card_mem_of_complex_finset_lem (x := Real.exp (T ^ k) - 1) .univ (f := ![d, β', β, f i₀, f' i₀]) fun i _ => by
    fin_cases i
    exacts [h5.1.aux_sym_92 aux_sym_3389, h4.1.aux_sym_92 aux_sym_3389, h2.1.aux_sym_92 aux_sym_3389, aux_sym_755.2.2.2.1, aux_sym_755.2.2.2.2]
  replace aux_sym_1247 := fun i => aux_sym_1247 i (Finset.mem_univ i)
  refine ⟨L, l1.mono ((aux_sym_7303.aux_sym_1440 aux_sym_3389 zero_le_four (by rw [Finset.card_fin]; push_cast; linarith [Real.add_one_le_exp 4])).trans
    (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)), ?_⟩
  · rw [pow_add]; nlinarith [pow_le_pow_left₀ zero_le_two t 3]
  rw [(eq_div_iff (pow_ne_zero q aux_sym_755.2.2.1)).2 (aux_sym_3055 i₀)] at aux_sym_2416
  rw [show d ^ q * α ^ p * β' ^ q * (c / c') = d ^ q * β' ^ q * (c / c' * α ^ p) by ring, ← aux_sym_2416]
  exact mul_mem (mul_mem (pow_mem (aux_sym_1247 0) q) (pow_mem (aux_sym_1247 1) q)) (mul_mem (div_mem (pow_mem (aux_sym_1247 3) p) (pow_mem (aux_sym_1247 4) q)) (pow_mem (aux_sym_1247 2) q))
end
end aux_sym_6671.aux_sym_10278.R.H
namespace aux_sym_6671.aux_sym_10278.R.H
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_eq_lem_446 aux_eq_lem_6066 up)
open aux_sym_10665.P (aux_sym_4150 det_complex_eq_lem_14 aux_sym_92 E aux_decl_406)
open AuxStruct23 (aux_sym_304)
open W (aux_sym_5458)
open aux_sym_6671.aux_sym_10278.T (aux_decl_80)
variable {D : AuxStruct54} {g B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x y v : aux_sym_3583 D.n ℝ} {ξ : aux_sym_3583 D.n ℂ}
  {σ : aux_sym_3628 g} {T : ℝ} {B₀ : aux_sym_2504 D.L D.y₀}
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def aux_sym_10453 (T : ℝ) (P P' : Matrix ι ι ℤ) (H : Matrix ι ι ℂ) : Prop := aux_sym_10343 aux_decl_411.toSubring H ∧
  ∃ d : ℕ, 0 < d ∧ d ≤ T ∧ AuxNs643 T 1 ((d : ℂ) • (aux_sym_10798 P' * H * aux_sym_10798 P))
end
theorem aux_lem_7917 (sp : submoduleRingHomComplexDef_3) (n : ℕ) : ∃ c : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (matrixDef_73 '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (matrixDef_73 u)ᵀ * Q = -(Q * matrixDef_73 u)) →
    aux_sym_10453 (T ^ c) P P' (I • aux_sym_267 A) := by
  obtain ⟨c₀, sp⟩ := aux_sym_4795 sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : matrixDef_73 P * matrixDef_73 P' = 1 := by rw [← aux_eq_lem_13430, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, matrixDef_73 ((P' * u * P).submatrix ε ε) = (matrixDef_73 P' * matrixDef_73 u * matrixDef_73 P).submatrix ε ε := fun u => by
    rw [← aux_eq_lem_13430, ← aux_eq_lem_13430]; rfl
  have aux_sym_6568 : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((matrixDef_73 P)ᴴ * Q * matrixDef_73 P).submatrix ε ε) ((matrixDef_73 P' * A * matrixDef_73 P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine aux_sym_6568 ?_
      linear_combination (norm := noncomm_ring) matrixDef_73 P' * (hA + A * e' * A * matrixDef_73 P * matrixDef_73 P' * A + A * A * e' * A) * matrixDef_73 P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (matrixDef_73 P) ∘ₗ
      LinearMap.mulLeft ℝ (matrixDef_73 P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine aux_sym_6568 ?_
        linear_combination (norm := noncomm_ring) (matrixDef_73 P)ᵀ * ((hU u m).2.2 + (matrixDef_73 u)ᵀ * e2 * Q + Q * e' * matrixDef_73 u) * matrixDef_73 P)
  have aux_sym_5555 : ∀ i j, (aux_sym_10798 P' * I • aux_sym_267 A * aux_sym_10798 P) i j = I * (matrixDef_73 P' * A * matrixDef_73 P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← aux_sym_9078.AuxNs6879.aux_eq_lem_13068, ← aux_sym_9078.AuxNs6879.aux_eq_lem_13068,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (aux_sym_5684 t (by omega))), fun i j => ?_⟩
  · convert ((of_matrix_subring_lem _ P).mul (show aux_sym_10343 aux_decl_411.toSubring _ from fun i j => (aux_sym_5555 i j).symm ▸ mem_of_ring_hom_complex_lem_9 (d2 _ _).2)).mul (of_matrix_subring_lem _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (aux_sym_10798 P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, aux_sym_5555, pow_one]
    exact aux_sym_7303.P.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((aux_decl_80 _ _ t).trans (aux_sym_5684 t (by omega))))
theorem aux_sym_6591 (aux_sym_3555 : aux_sym_9078.auxDef_12687) (nu : AuxNs1720) (aux_sym_4711 : auxDef_4082) (aux_sym_7392 : auxDef_961) (sp : submoduleRingHomComplexDef_3) : auxDef_8334 fun c q D _ l r τ B => ∃ m V R, aux_sym_9732 l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_5458 D Z y → ∃ P δ, aux_sym_5356 D τ y T P δ ∧
      aux_sym_10453 T P.1 P⁻¹.1 (aux_decl_427 D.L (aux_sym_135 y)) ∧ aux_sym_10453 T δ⁻¹.1 δ.1 (I • aux_sym_267 (aux_sym_822 (τ y))) := fun n g q => by
  obtain ⟨c, aux_sym_4982⟩ := aux_sym_4982 aux_sym_3555 aux_sym_4711 n g q
  obtain ⟨c', tr⟩ := tor nu aux_sym_7392 n
  obtain ⟨c₁, sp⟩ := aux_lem_7917 sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 aux_sym_5336 h => ?_⟩
  obtain ⟨m, V, R, z, aux_sym_4982⟩ := aux_sym_4982 D l r τ B n1 s1 aux_sym_5336 h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, aux_sym_9222, aux_sym_8421⟩, aux_sym_4982⟩ := aux_sym_4982 Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have aux_sym_1247 := (pow_mul _ _ _).ge.trans ((aux_sym_5684 t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have aux_sym_1403 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, aux_sym_10453 ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      aux_sym_10453 T' P P' H := fun ⟨a, d, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ => ⟨a, d, aux_sym_8407, aux_sym_6691.trans aux_sym_1247, fun i j => aux_sym_7303.P.mono (aux_sym_5404 i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, aux_sym_8421.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, aux_sym_4982⟩ := aux_sym_4982 y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 aux_sym_9222 aux_sym_4982.hP
  obtain ⟨U', u1, aux_sym_8753⟩ := submodule_le_lem_12 h z hy u t t2 aux_sym_8421
  obtain ⟨aux_sym_7167, -, aux_sym_4350, -⟩ := (aux_lem_18853 g).1 _ (aux_sym_178 h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, aux_sym_4982.mono (by linarith) l1, ?_, aux_sym_1403 (sp _ _ _ U' _ _ _ (by simp) t' (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ) aux_sym_4350
    (by rw [pow_three, aux_sym_7167, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (aux_sym_8753 A a).2.2.2, ?_⟩)⟩
  · rw [aux_decl_427, complex_eq_lem_106]
    refine aux_sym_1403 (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (aux_lem_13689 (aux_sym_10142 hy.1)) (aux_sym_10142 hy.1).1
      (Submodule.mem_comap (f := aux_sym_5248 D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (aux_eq_lem_3001 a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, aux_sym_6438⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (aux_sym_1184 hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (aux_sym_4982.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (aux_sym_5684 t (by nlinarith))
      rw [aux_eq_lem_7753, show (ad D.L ℤ a).map _ = _ from (aux_eq_lem_3001 a).symm]
      exact (cs _ _).1.trans (aux_le_lem_395 t a3 ((aux_sym_4982.hP j).trans_eq (pow_one T).symm) (aux_le_lem_5219 hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact eq_of_matrix_lem_735 (by rw [aux_eq_lem_13430, aux_eq_lem_13430, ← aux_eq_lem_3001, ← aux_eq_lem_3001, ← sub_eq_zero, ← aux_eq_lem_5927, aux_sym_6438 a' m', aux_eq_zero_lem_1359])
    · have := aux_eq_lem_5927 (L := D.L) y (aux_sym_3459 a)
      rw [a2, aux_eq_zero_lem_1359] at this
      rw [← aux_eq_lem_3001, aux_sym_6671.L.aux_sym_9137, aux_sym_2332]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (aux_sym_9261 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        aux_eq_lem_351 (L := D.L) (aux_sym_3459 a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := aux_sym_4982.hA _ (aux_sym_8753 A a).1 i j
    rw [← aux_eq_lem_13430, ← aux_eq_lem_13430, aux_eq_lem_7106 (aux_sym_178 h hy) (aux_sym_8753 A a).1 (aux_sym_8753 A a).2.1] at this
    exact aux_le_lem_7554 t (this.trans ((mul_le_mul_of_nonneg_left (aux_sym_8753 A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (aux_sym_5684 t (by omega)))))
  · have : _ = _ := (aux_sym_8753 A a).1
    rw [aux_sym_9078.aux_sym_9137]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * aux_sym_822 (τ y) - J (Fin g) ℝ * (aux_sym_8753 A a).2.1
end aux_sym_6671.aux_sym_10278.R.H
namespace aux_sym_6671.aux_sym_10278.R.H
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open AuxStruct23 (aux_sym_304)
open W (aux_sym_5458)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_eq_lem_446)
variable {D : AuxStruct54} {g B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x y : aux_sym_3583 D.n ℝ} {B₀ : aux_sym_2504 D.L D.y₀}
  {T : ℝ} {σ : aux_sym_3628 g}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
theorem aux_sym_3763 (s : aux_sym_10453 T P P' H) (e : P * P' = 1) : ∃ d : ℕ, 0 < d ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
    AuxNs643 T' 4 ((2 * d ^ 2 : ℂ) • (aux_sym_10798 P' * complexDef_523 H * aux_sym_10798 P)) ∧ AuxNs643 T' 4 ((2 * d ^ 2 : ℂ) • (aux_sym_10798 P' * complexDef_267 H * aux_sym_10798 P)) := by
  obtain ⟨-, d, d0, d1, d2⟩ := s
  refine ⟨d, d0, fun T' k t c => ?_⟩
  replace d2 : AuxNs643 T' 1 _ := fun i j => aux_sym_7303.P.mono (d2 i j) (by rwa [pow_one, pow_one])
  have e' : aux_sym_10798 P * aux_sym_10798 P' = 1 := by rw [← map_mul, e, map_one]
  have a : ∀ n : ℤ, |(n : ℝ)| ≤ T' ^ 1 → AuxNs643 T' 4 (_ * _ + (n : ℂ) • _) := fun n h i j =>
    aux_sym_1264 t (d2.mul t c d2 i j) (aux_sym_10764 t (aux_lem_237 t (hint n h) (d2 i j)))
  rw [← aux_eq_lem_11307 e', ← aux_eq_lem_10122 e']
  generalize aux_sym_10798 P' * H * aux_sym_10798 P = X at a
  constructor
  · convert a (-d) (by simpa using d1.trans k) using 1
    rw [complexDef_523]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
  · convert a d (by simpa using d1.trans k) using 1
    rw [complexDef_267]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
theorem aux_sym_7649 {F : Matrix ι d ℂ} {L : Matrix d ι ℂ} (h : (L * F).det ≠ 0) (p : complexDef_523 H = F * ((L * F)⁻¹ * L)) (s : aux_sym_10453 T P P' H) (e : P * P' = 1) :
    ∃ U : Matrix d d ℂ, U.det ≠ 0 ∧ aux_sym_10343 aux_decl_411.toSubring (F * U) ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
      AuxNs643 T' 4 (aux_sym_10798 P' * (F * U)) := by
  obtain ⟨d, d0, k⟩ := aux_sym_3763 s e
  obtain ⟨I, hI⟩ := aux_sym_3327 (L := L * aux_sym_10798 P) (F := aux_sym_10798 P' * F) (by rwa [Matrix.mul_assoc, aux_eq_lem_2448 e])
  have a : F * ((2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * aux_sym_10798 P).submatrix id I)) = (2 * d ^ 2 : ℂ) • (complexDef_523 H * aux_sym_10798 P).submatrix id I := by
    rw [Matrix.mul_smul, p, Matrix.mul_assoc, Matrix.mul_assoc]; rfl
  refine ⟨(2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * aux_sym_10798 P).submatrix id I), by simp [hI, h, d0.ne'], ?_, fun T' aux_sym_5336 aux_sym_5555 aux_sym_3657 i j => ?_⟩ <;> rw [a]
  · exact fun i j => mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem (natCast_mem _ d) 2)) ((of_matrix_complex_lem_47 s.1).mul (of_matrix_subring_lem _ P) _ _)
  rw [Matrix.mul_smul]
  exact (Matrix.mul_assoc (aux_sym_10798 P') (complexDef_523 H) (aux_sym_10798 P) ▸ (k T' aux_sym_5336 aux_sym_5555 aux_sym_3657).1 :) i (I j)
theorem AuxNs643.aux_sym_10120 {k : ℕ} {G : Matrix ι d ℂ} (h : AuxNs643 T k (aux_sym_10798 P' * G)) (e : P * P' = 1) : aux_sym_10343 aux_sym_10120 G :=
  aux_eq_lem_2448 (M := G) e ▸ (of_matrix_subring_lem _ P).mul fun i j => (h i j).1
theorem aux_sym_352 {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : AuxNs643 T 4 (aux_sym_10798 P' * G)) {M : Matrix (Fin e) ι ℂ} (m : AuxNs643 T 6 (M * aux_sym_10798 P)) : aux_sym_1830 (T ^ 10) (M * G).det := by
  rw [← aux_eq_lem_2448 (M := G) p, ← Matrix.mul_assoc]
  exact (m.mul t c (h.up t)).det t c'
theorem det_exp_of_matrix_lem {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {Q Q' : Matrix ι ι ℤ} (p' : Q * Q' = 1)
    {G G' : Matrix ι (Fin e) ℂ} (h : AuxNs643 T 4 (aux_sym_10798 P' * G)) (h' : AuxNs643 T 4 (aux_sym_10798 Q' * G')) (K : Matrix ι ι ℤ) :
    aux_sym_235 (Real.exp (T ^ 19) - 1) (Gᴴ * aux_sym_10798 K * G').det := by
  have t0 := zero_le_two.trans t
  obtain ⟨L, l1, aux_sym_1247⟩ := aux_sym_7303.exp_mem_of_complex_finset_lem (B' := T ^ 4) .univ (f := Sum.elim (fun x : ι × Fin e => star ((aux_sym_10798 P' * G) x.1 x.2))
    fun x : ι × Fin e => (aux_sym_10798 Q' * G') x.1 x.2) (fun x _ => x.rec (fun _ => aux_lem_2537 (h _ _)) fun _ => h' _ _) (by positivity) (by positivity) (by
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
      linarith [mul_le_mul c c' e.cast_nonneg t0, aux_decl_287 t 2, aux_sym_5684 t (show 2 + 1 ≤ 4 by omega), aux_sym_7303.aux_sym_8114 (T ^ 4), sq T])
  refine ⟨L, l1.mono (sub_le_sub_right (Real.exp_le_exp.2 ((aux_decl_287 t 4).trans (aux_sym_5684 t (by omega)))) 1), ?_⟩
  rw [← aux_eq_lem_2448 (M := G) p, ← aux_eq_lem_2448 (M := G') p', conjTranspose_mul]
  exact aux_sym_10343.det (S := L.toSubring) (((aux_sym_10343.mul (fun i j => aux_sym_1247 (.inl (j, i)) (Finset.mem_univ _)) fun i j =>
    Set.mem_of_eq_of_mem (star_intCast (R := ℂ) (P j i)) (intCast_mem L.toSubring (P j i))).mul (of_matrix_subring_lem _ K)).mul
      ((of_matrix_subring_lem _ Q).mul fun i j => aux_sym_1247 (.inr (i, j)) (Finset.mem_univ _)))
theorem aux_sym_10594 {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : AuxNs643 T 4 (aux_sym_10798 P' * G)) {K : Matrix ι ι ℤ} (k : ∀ i j, |((Pᵀ * (K * P)) i j : ℝ)| ≤ T ^ 1) : aux_sym_1830 (T ^ 19) (Gᴴ * aux_sym_10798 K * G).det :=
  aux_sym_10764 t (aux_sym_352 t c c' p h (by
    convert h.aux_sym_1771.mul t c (AuxNs643.up t (M := aux_sym_10798 (Pᵀ * (K * P))) fun i j => hint _ (k i j)) using 1
    rw [map_mul, map_mul, ← Matrix.mul_assoc, aux_sym_9078.AuxNs6879.eq_of_matrix_lem_410, ← eq_of_matrix_lem_224, ← conjTranspose_mul, aux_eq_lem_2448 p, Matrix.mul_assoc]))
end
theorem aux_sym_5993 (h : aux_sym_8690 D l r τ B q) {m V R} (z : aux_sym_9732 l r m V R) (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) {P δ} (k : aux_sym_5356 D τ x T P δ)
    (s : aux_sym_10453 T P.1 P⁻¹.1 (aux_decl_427 D.L (aux_sym_135 x))) (t : 2 ≤ T) (t1 : D.n ≤ T) (t2 : m ≤ T) (aux_sym_9222 : B + q ≤ T) : ∃ Ξ : aux_sym_5046 D.n ℂ,
      (∀ ξ, (aux_decl_322 l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ) ↔ ∃ a, Ξ *ᵥ a = ξ) ∧ (∀ a : aux_sym_3583 D.n ℕ, aux_sym_10343 aux_sym_10120 (D.e2 (Ξ *ᵥ fun i => a i))) ∧
      ∀ i, AuxNs643 T 8 (aux_sym_10798 δ.1 * aux_sym_9299 r (Ξᵀ i) * aux_sym_10798 δ⁻¹.1) := by
  obtain ⟨d, d0, a⟩ := aux_sym_3763 s P.mul_inv
  replace a := (a T le_rfl t (by simpa using t1)).2
  have e : aux_sym_10798 V * (aux_sym_10798 P.1 * ((2 * d ^ 2 : ℂ) • (aux_sym_10798 P⁻¹.1 * complexDef_267 (aux_decl_427 D.L (aux_sym_135 x)) * aux_sym_10798 P.1))) =
      (2 * d ^ 2 * m : ℂ) • ((1 + aux_decl_322 l) * D.pm x * aux_sym_10798 P.1) := by
    rw [mul_smul_comm, mul_assoc, aux_eq_lem_2448 P.mul_inv, ← aux_eq_lem_16556, ← aux_sym_9078.AuxNs6879.aux_eq_lem_13068 V, show aux_sym_9078.AuxNs6879.aux_sym_1372 V = _ from z.hV, Nat.cast_smul_eq_nsmul,
      map_nsmul, map_add, map_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm, mul_comm (m : ℂ), mul_assoc (1 + aux_decl_322 l)]
    rfl
  generalize (2 * d ^ 2 : ℂ) • (aux_sym_10798 P⁻¹.1 * complexDef_267 (aux_decl_427 D.L (aux_sym_135 x)) * aux_sym_10798 P.1) = Y at a e
  have c := (aux_lem_153 h).pm (m := D.mem) (m' := D.mem) x
  have aux_sym_1247 := (aux_lem_153 h).aux_sym_4538
  have aux_sym_4725 := aux_eq_lem_10668 (aux_sym_10142 hx.1)
  rw [hx.2, A.Is.aux_lem_11961] at c
  refine ⟨(2 * m : ℂ) • (aux_sym_10798 V * (aux_sym_10798 P.1 * Y)), fun ξ => ⟨fun ⟨f1, f2⟩ => ⟨(2 * m * (2 * d ^ 2 * m) * 2 : ℂ)⁻¹ • aux_sym_10798 P⁻¹.1 *ᵥ ξ, ?_⟩, ?_⟩,
    fun a' => ?_, fun i => ?_⟩
  · rw [e, smul_smul, smul_mulVec, mulVec_smul, mulVec_mulVec, mul_assoc _ (aux_sym_10798 P.1), ← map_mul, P.mul_inv, map_one, mul_one,
      ← mulVec_mulVec, f2, add_mulVec, one_mulVec, f1, ← two_smul ℂ, smul_comm, smul_smul _ (2 : ℂ), inv_smul_smul₀]
    simp [d0.ne', z.m0.ne']
  · rintro ⟨a, rfl⟩
    rw [e, smul_smul, mulVec_mulVec, mulVec_mulVec, mul_smul_comm, mul_smul_comm]
    constructor <;> congr 2
    · linear_combination (norm := noncomm_ring) aux_sym_1247 * D.pm x * aux_sym_10798 P.1
    · linear_combination (norm := noncomm_ring) (aux_sym_4725 + c * aux_decl_322 l * D.pm x + aux_decl_322 l * D.pm x * aux_sym_1247 * D.pm x + aux_decl_322 l * aux_sym_4725) * aux_sym_10798 P.1
  · have aux_sym_2778 : aux_sym_10343 aux_sym_10120 (ad D.L ℂ (((m : ℂ) • (aux_sym_10798 V * (aux_sym_10798 P.1 * Y))) *ᵥ fun i => a' i)) := fun i j => by
      rw [ad, Matrix.sum_apply]
      refine sum_mem fun k _ => mul_mem ?_ (intCast_mem _ _)
      rw [mulVec, dotProduct]
      exact sum_mem fun s _ => mul_mem (mul_mem (natCast_mem _ m) ((of_matrix_subring_lem aux_sym_10120 V).mul ((of_matrix_subring_lem _ P.1).mul
        fun i j => (a i j).1) k s)) (natCast_mem _ _)
    rw [mul_smul, smul_mulVec, AuxStruct54.e2, aux_sym_8511]
    generalize ad D.L ℂ _ = X at aux_sym_2778
    rw [show 1 + (2 : ℂ) • X + (2 : ℂ)⁻¹ • ((2 : ℂ) • X) ^ 2 = aux_sym_10798 1 + (X + X) + (X * X + X * X) by rw [map_one]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)]
    exact fun i j => add_mem (add_mem (of_matrix_subring_lem _ 1 i j) (add_mem (aux_sym_2778 i j) (aux_sym_2778 i j))) (add_mem (aux_sym_2778.mul aux_sym_2778 i j) (aux_sym_2778.mul aux_sym_2778 i j))
  · have y2 : aux_sym_10798 δ.1 * aux_sym_9299 r (((2 * m : ℂ) • (aux_sym_10798 V * (aux_sym_10798 P.1 * Y)))ᵀ i) * aux_sym_10798 δ⁻¹.1 =
        ∑ j, (2 * Y j i) • aux_sym_10798 (δ.1 * aux_sym_8374 R (V *ᵥ P.1ᵀ j) * δ⁻¹.1) := by
      rw [show ((2 * m : ℂ) • (aux_sym_10798 V * (aux_sym_10798 P.1 * Y)))ᵀ i = ∑ j, (2 * Y j i) • aux_sym_135 ((m : ℝ) • aux_sym_3459 (V *ᵥ P.1ᵀ j)) from funext fun s => by
        rw [← mul_assoc, ← map_mul, transpose_apply, Matrix.smul_apply, mul_apply, Finset.smul_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [aux_sym_9078.AuxNs6879.eq_of_matrix_lem_860, show (V * P.1) s j = (V *ᵥ P.1ᵀ j) s from rfl]
          simp only [aux_sym_135, aux_sym_3459, aux_sym_8218, aux_sym_7755, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring,
        map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, ← aux_eq_lem_2764, map_smul, ← z.hR, map_mul, map_mul, mul_smul_comm, smul_mul_assoc, ← aux_sym_9078.AuxNs6879.aux_eq_lem_13068 (aux_sym_8374 _ _)]; rfl
    intro u v
    rw [y2, Matrix.sum_apply]
    refine aux_sym_10764 t (aux_decl_294 t (by simpa using t1) fun j =>
      aux_lem_237 t (aux_lem_237 t (aux_sym_10764 t (hint (k := 1) 2 (by simpa using t))) (a j i)) (hint _ (aux_le_lem_7554 t ?_)))
    obtain ⟨f1, f2⟩ := z.aux_sym_35 h hx (P.1ᵀ j)
    obtain ⟨aux_sym_2616, aux_sym_9157⟩ := z.aux_sym_225 h hx f1
    have := k.hA _ aux_sym_2616 u v
    have n0 := aux_le_lem_5219 hx.1 (aux_sym_3459 (P.1ᵀ j))
    have n1 := aux_le_lem_5219 hx.1 (aux_sym_3459 (V *ᵥ P.1ᵀ j))
    rw [← aux_eq_lem_13430, ← aux_eq_lem_13430] at this
    refine this.trans (le_trans ?_ (aux_sym_5684 t (k := 9) (by omega)))
    calc _ ≤ T * (T * (T ^ 2 * (T ^ 2 * (T ^ 2 * T)))) := by
          gcongr
          refine aux_sym_9157.trans ?_
          gcongr
          refine f2.trans ?_
          gcongr
          exacts [by nlinarith, k.hP j]
      _ = _ := by ring
theorem aux_sym_8693 (k : aux_sym_8323) (aux_sym_3555 : aux_sym_9078.auxDef_12687) : AuxNs1720 → auxDef_4082 → auxDef_961 → auxDef_5048 → auxDef_11465 → submoduleRingHomComplexDef_3 → detSubmoduleSumDef → complexDef_293 := fun nu aux_sym_4711 aux_sym_7392 aux_sym_5344 aux_sym_3546 sp _ p b n g q => by
  obtain ⟨c₁, sc⟩ := aux_sym_6591 aux_sym_3555 nu aux_sym_4711 aux_sym_7392 sp n g q
  obtain ⟨c₂, st⟩ := aux_sym_5615 aux_sym_5344 aux_sym_3546 n g q
  obtain ⟨_, -, nu⟩ := nu n
  obtain ⟨c, e1, e2, aux_sym_7858⟩ : ∃ c, (c₂ + 1 + 1) * c₁ ≤ c ∧ c₁ ≤ c ∧ n + (g + g) + p + b + (g + g) ^ g + 23 ≤ c :=
    ⟨_, Nat.le_add_right _ (c₁ + (n + (g + g) + p + b + (g + g) ^ g + 23)), by omega, by omega⟩
  refine ⟨c, fun D l r τ B n1 s1 aux_sym_5336 h 𝒥 B₀ hB ⟨⟨a, _⟩, ⟨C, C0, e⟩, _⟩ => ?_⟩
  obtain e | ⟨x, hx⟩ := (aux_sym_4831 D (aux_sym_1372 l)).eq_empty_or_nonempty
  · exact ⟨1, one_ne_zero, fun T y f s => (e.le ⟨s.1.1, f⟩).elim⟩
  obtain ⟨C, P⟩ := exists_of_det_norm_lem h hB k a C0 e
  obtain ⟨x, hx, Z, aux_sym_10725, aux_sym_10903⟩ := st D l r τ B n1 s1 aux_sym_5336 h x hx
  obtain ⟨m, V, R, z, sc⟩ := sc D l r τ B n1 s1 aux_sym_5336 h
  have g2 := fun y hy => aux_lem_28021 (aux_sym_2528 (τ y)) (τ y) ▸ det_ne_zero_lem_6 (aux_sym_178 h hy)
  obtain ⟨P', δ', k', s1', s2'⟩ := (sc Z _ le_rfl).2 x hx aux_sym_10903
  obtain ⟨U', h_step_26982, h_step_10051, h_step_19389⟩ := aux_sym_7649 (det_complex_ne_zero_lem_4 hB hx.1).1 ((aux_eq_lem_15987 D x).symm.trans (det_complex_ne_zero_lem_4 hB hx.1).2) s1' P'.mul_inv
  obtain ⟨W', h_step_31896, h_step_32168, h_step_39082⟩ := aux_sym_7649 (g2 x hx) (aux_eq_lem_10098 (aux_sym_178 h hx)) s2' (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ')
  have c0 : ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ∀ {u w : ℂ}, u ≠ 0 → w ≠ 0 → 𝒥 y * w ^ b / u ^ p ≠ 0 := fun y hy u w u0 aux_sym_6643 => by
    simp [(P.2 y hy).1, u0, aux_sym_6643]
  refine ⟨(𝒥 x * W'.det ^ b / U'.det ^ p)⁻¹, inv_ne_zero (c0 x hx h_step_26982 h_step_31896), fun T₀ y f s T₁ l1 => ?_⟩
  have hy : y ∈ aux_sym_4831 D (aux_sym_1372 l) := ⟨s.1.1, f⟩
  have aux_sym_1247 : ((B : ℝ) + Z + 2) ^ c₁ ≤ T₁ := by
    have := Nat.le_self_pow (Nat.add_one_ne_zero c₂) (B + 2)
    have := Nat.pow_le_pow_left (show B + Z + 2 ≤ (B + 2) ^ (c₂ + 1 + 1) by
      have := aux_sym_10725.trans (Nat.pow_le_pow_right (by omega) (c₂.le_add_right 1)); rw [pow_succ, mul_add]; omega) c₁
    exact_mod_cast this.trans ((pow_mul _ _ _).ge.trans ((Nat.pow_le_pow_left (by omega) _).trans
      ((Nat.pow_le_pow_right (by omega) e1).trans l1)))
  have aux_sym_2187 : ∀ k : ℕ, k ≤ c → (k : ℝ) ≤ T₁ := fun k l => Nat.cast_le.2 (l.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by omega) c).trans l1)))
  obtain ⟨⟨t, t2, aux_sym_9222⟩, sc⟩ := sc T₀ T₁ (by exact_mod_cast (Nat.pow_le_pow_right (by omega) e2).trans l1)
  obtain ⟨P₁, δ, k₁, s1, s2⟩ := sc y hy s
  obtain ⟨U, u0, u1, aux_sym_8753⟩ := aux_sym_7649 (det_complex_ne_zero_lem_4 hB hy.1).1 ((aux_eq_lem_15987 D y).symm.trans (det_complex_ne_zero_lem_4 hB hy.1).2) s1 P₁.mul_inv
  obtain ⟨W, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := aux_sym_7649 (g2 y hy) (aux_eq_lem_10098 (aux_sym_178 h hy)) s2 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ)
  have d1 := aux_sym_2187 (Fintype.card (Fin D.n)) (by simp; omega)
  have d2 := aux_sym_2187 (Fintype.card (aux_sym_6975 g)) (by simp; omega)
  have d3 := aux_sym_2187 (aux_sym_3558 D.L D.y₀) ((Nat.div_le_self _ _).trans ((rank_le_width _).trans (by omega)))
  have aux_sym_5663 := aux_sym_2187 g (by omega)
  replace aux_sym_8753 := aux_sym_8753 _ le_rfl t d1
  replace h_step_19389 := h_step_19389 _ aux_sym_1247 t d1
  replace aux_sym_2416 := aux_sym_2416 _ le_rfl t d2
  replace h_step_39082 := h_step_39082 _ aux_sym_1247 t d2
  replace k' := k'.mono (by positivity) aux_sym_1247
  obtain ⟨Ξ, x1, aux_sym_9368, aux_sym_9616⟩ := aux_sym_5993 h z hx k' ⟨s1'.1, s1'.2.imp fun d ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ => ⟨aux_sym_8407, aux_sym_6691.trans aux_sym_1247, fun i j =>
    aux_sym_7303.P.mono (aux_sym_5404 i j) (by rwa [pow_one, pow_one])⟩⟩ t (aux_sym_2187 _ (by omega)) t2 aux_sym_9222
  have aux_sym_6909 : ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ∀ ξ, aux_decl_322 l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ → ∀ (U : aux_sym_5046 (aux_sym_3558 D.L D.y₀) ℂ) (W : aux_sym_3628 g)
      (U' : aux_sym_5046 (aux_sym_3558 D.L D.y₀) ℂ) (W' : aux_sym_3628 g), U.det ≠ 0 → U'.det ≠ 0 → 𝒥 x * W'.det ^ b / U'.det ^ p * star (𝒥 y * W.det ^ b / U.det ^ p) *
        ((aux_sym_304 D B₀ y * U)ᴴ * aux_sym_10798 (aux_sym_9261 D.L ℤ) * (D.e2 ξ * (aux_sym_304 D B₀ x * U'))).det ^ p =
      C * ((aux_sym_1179 (τ y) * W)ᴴ * aux_sym_10798 (J (Fin g) ℤ) * ((1 + aux_sym_9299 r ξ) * (aux_sym_1179 (τ x) * W'))).det ^ b := fun x hx y hy ξ f U W U' W' u u' => by
    have := star_ne_zero.2 u
    rw [det_eq_of_matrix_complex_lem_2, det_eq_of_matrix_complex_lem_2, complex_eq_lem_232, complex_eq_lem_539, (aux_sym_2376 (aux_sym_178 h hy).1).1, star_div₀, star_mul', star_pow, star_pow, mul_pow, mul_pow]
    field_simp
    linear_combination W'.det ^ b * star W.det ^ b * P.ext h hB hx hy f.1 f.2
  have e0 : D.e2 0 = 1 := by simp [AuxStruct54.e2, aux_eq_zero_lem_1359]
  have p0 := fun y hy => aux_sym_6909 y hy y hy 0 ⟨mulVec_zero _, mulVec_zero _⟩
  simp only [e0, map_zero, add_zero, Matrix.one_mul] at p0
  have aux_sym_6466 : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {G G' : Matrix ι d ℂ} (K : Matrix ι ι ℤ), aux_sym_10343 aux_decl_411.toSubring G →
    aux_sym_10343 aux_decl_411.toSubring G' → (Gᴴ * aux_sym_10798 K * G').det ∈ aux_decl_411 := fun K a b => aux_sym_10343.det ((aux_sym_10343.mul (fun i j => mem_of_complex_lem_165 (a j i)) (of_matrix_subring_lem _ K)).mul b)
  have aux_sym_6887 : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {F F' : Matrix ι d ℂ} {K : Matrix ι ι ℂ} {U U' : Matrix d d ℂ},
      (Fᴴ * K * F').det ≠ 0 → U.det ≠ 0 → U'.det ≠ 0 → ((F * U)ᴴ * K * (F' * U')).det ≠ 0 := fun {_ _ _ _ _ _ F F' K U U'} a b c => by
    have := det_eq_of_matrix_complex_lem_2 F F' K 1 U U'
    rw [Matrix.one_mul, Matrix.one_mul] at this
    exact this ▸ mul_ne_zero (mul_ne_zero (star_ne_zero.2 b) a) c
  have aux_sym_3546 : ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ((aux_sym_1179 (τ y))ᴴ * aux_sym_10798 (J (Fin g) ℤ) * aux_sym_1179 (τ x)).det ≠ 0 := fun x hx y hy => by
    rw [complex_eq_lem_232, (aux_sym_2376 (aux_sym_178 h hy).1).1, aux_lem_28021]; exact det_ne_zero_lem_38 h hx hy
  have aux_sym_1352 : ∀ y ∈ D.X, ∀ u v, aux_sym_8639 D y (aux_sym_3459 u) ≤ T₁ → aux_sym_8639 D y (aux_sym_3459 v) ≤ T₁ → |((u ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ v : ℤ) : ℝ)| ≤ T₁ ^ 1 := fun y hy u v a b =>
    aux_le_lem_7554 t ((aux_eq_lem_11333 u v ▸ ((nu D n1 y hy y hy).2.2.2.2.2.2.2 _ _).2 :).trans (aux_le_lem_395 t (a.trans_eq (pow_one _).symm)
      (b.trans_eq (pow_one _).symm) (aux_le_lem_5219 hy _)))
  have aux_sym_6384 : ∀ δ : aux_sym_9078.aux_sym_5458 g, ∀ i j, |((δ.1ᵀ * (J (Fin g) ℤ * δ.1)) i j : ℝ)| ≤ T₁ ^ 1 := fun δ i j => by
    rw [← mul_assoc, SymplecticGroup.mem_iff'.1 δ.2, pow_one]
    refine le_trans ?_ (one_le_two.trans t)
    rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
  have aux_sym_10896 : ∀ a, aux_sym_10798 δ'.1 * (aux_sym_1179 (τ x) * W') + ∑ k, a k • (aux_sym_10798 δ'.1 * aux_sym_9299 r (Ξᵀ k) * aux_sym_10798 δ'⁻¹.1 * (aux_sym_10798 δ'.1 * (aux_sym_1179 (τ x) * W'))) =
      aux_sym_10798 δ'.1 * ((1 + aux_sym_9299 r (Ξ *ᵥ a)) * (aux_sym_1179 (τ x) * W')) := fun a => by
    rw [show Ξ *ᵥ a = ∑ k, a k • Ξᵀ k from funext fun i => by simp [mulVec, dotProduct, mul_comm], map_sum, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.mul_assoc, aux_eq_lem_2448 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ'), map_smul, Matrix.smul_mul, Matrix.mul_smul]
  obtain ⟨d, d0, aux_sym_6133, aux_sym_7310⟩ := AuxNs209 t (aux_sym_2187 _ (by simp; omega)) (k := 15) (x := aux_sym_877 (aux_sym_10798 δ'.1 * (aux_sym_1179 (τ y) * W)))
    (v := fun a : Fin D.n → Fin (Fintype.card (Fin g) + 1) => aux_sym_877 (aux_sym_10798 δ'.1 * ((1 + aux_sym_9299 r (Ξ *ᵥ fun i => (a i : ℕ))) * (aux_sym_1179 (τ x) * W'))))
    (fun a I => AuxNs643.det t aux_sym_5663 fun i j => by
      rw [← aux_sym_10896, submatrix_apply, Matrix.add_apply, Matrix.sum_apply]
      exact aux_sym_1264 t (aux_sym_10764 t (h_step_39082 _ _)) (aux_decl_294 t d1 fun k => aux_lem_237 t (aux_sym_10764 t (hint (k := 1) (a k : ℕ) (by
        simpa using aux_sym_2187 (a k) (by have := (a k).2; simp at this; omega)))) ((aux_sym_9616 k).mul t d2 (h_step_39082.up t) _ _))) (by
      obtain ⟨a, ha⟩ := (x1 _).1 (aux_sym_56 h hy hx)
      obtain ⟨Y, aux_sym_2778, y2⟩ := aux_sym_8472 h hy hx
      have aux_sym_3129 : (Y * W').det ≠ 0 := det_mul Y W' ▸ mul_ne_zero (right_ne_zero_of_mul (by rw [← det_mul, y2]; exact det_ne_zero_lem_6 (aux_sym_178 h hx))) h_step_31896
      rw [← mul_nonsing_inv_cancel_left _ W aux_sym_3129.isUnit, ← Matrix.mul_assoc (aux_sym_1179 _), ← Matrix.mul_assoc (aux_sym_1179 _), ← aux_sym_2778, ← ha,
        Matrix.mul_assoc (1 + _), ← Matrix.mul_assoc (aux_sym_10798 _), det_eq_of_matrix_complex_lem_20]
      simp only [← aux_sym_10896]
      exact Submodule.smul_mem _ _ (aux_sym_7090 _ _ _))
    fun I => aux_sym_10343.det (S := aux_sym_10120) fun i j => (of_matrix_subring_lem _ _).mul (aux_sym_2416.aux_sym_10120 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ)) _ _
  obtain ⟨E, aux_sym_5432, aux_sym_10280, E2⟩ := aux_sym_177 t (aux_sym_2187 p (by omega)) (aux_sym_2187 b (by omega)) (0 : Fin D.n → Fin (Fintype.card (Fin g) + 1))
    (c0 y hy u0 aux_sym_6643) (c0 x hx h_step_26982 h_step_31896)
    ⟨aux_sym_10594 t d1 d3 P₁.mul_inv aux_sym_8753 fun i j => aux_sym_1352 y hy.1 _ _ (k₁.hP i) (k₁.hP j), aux_sym_6887 (det_complex_ne_zero_lem_4 hB hy.1).1 u0 u0, aux_sym_6466 _ u1 u1⟩
    ⟨aux_sym_10594 t d2 aux_sym_5663 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ) aux_sym_2416 (aux_sym_6384 _), aux_sym_6466 _ aux_sym_3055 aux_sym_3055⟩
    (aux_sym_10594 t d1 d3 P'.mul_inv h_step_19389 fun i j => aux_sym_1352 x hx.1 _ _ (k'.hP i) (k'.hP j))
    ⟨aux_sym_10594 t d2 aux_sym_5663 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ') h_step_39082 (aux_sym_6384 _), aux_sym_6887 (aux_sym_3546 x hx x hx) h_step_31896 h_step_31896⟩ ⟨aux_sym_6133, d0⟩ (p0 y hy U W U W u0 u0) (p0 x hx U' W' U' W' h_step_26982 h_step_26982)
    (fun a => ⟨aux_sym_6909 x hx y hy (Ξ *ᵥ fun i => (a i : ℕ)) ((x1 _).2 ⟨_, rfl⟩) U W U' W' u0 h_step_26982, aux_sym_10343.det (S := aux_sym_10120) ((aux_sym_10343.mul (fun i j =>
      IsIntegral.map (starRingEnd ℂ).toIntAlgHom (aux_sym_8753.aux_sym_10120 P₁.mul_inv j i)) (of_matrix_subring_lem _ _)).mul ((aux_sym_9368 _).mul (h_step_19389.aux_sym_10120 P'.mul_inv)))⟩) (by
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, ← Pi.zero_def, mulVec_zero, e0, map_zero, add_zero, Matrix.one_mul]
      exact ⟨aux_sym_6466 _ u1 h_step_10051, aux_sym_6466 _ aux_sym_3055 h_step_32168, aux_sym_6887 (aux_sym_3546 x hx y hy) aux_sym_6643 h_step_31896, det_exp_of_matrix_lem t d1 d3 P₁.mul_inv P'.mul_inv aux_sym_8753 h_step_19389 _,
        det_exp_of_matrix_lem t d2 aux_sym_5663 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ) (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ') aux_sym_2416 h_step_39082 _⟩) fun s hs => by
      have := aux_sym_7310 (s • fun I => ∏ j, ((aux_sym_1179 (τ y) * W)ᴴ * aux_sym_10798 (J (Fin g) ℤ) * aux_sym_10798 δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← det_prod_eq_of_matrix_lem_7, Matrix.mul_assoc _ (aux_sym_10798 δ'⁻¹.1), aux_eq_lem_2448 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := aux_ne_zero_lem_390 (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (aux_sym_5684 (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (aux_decl_228 (aux_sym_178 h hy) δ k₁.aux_sym_5952 (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero aux_sym_5432 (pow_ne_zero _ aux_sym_6643), ?_⟩
  rintro (S | S) <;> refine aux_sym_7303.P.mono ?_ fin
  · convert aux_lem_237 t E2 (aux_sym_10764 t (aux_sym_5406 t (aux_sym_2187 p (by omega)) (aux_sym_352 t d1 d3 P₁.mul_inv aux_sym_8753 (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * aux_sym_9261 D.L ℂ)
      fun i j => aux_sym_10764 t (k := 1) ?_))) using 1
    · rw [Sum.elim_inl, aux_sym_8905, ← Matrix.mul_assoc, det_mul _ U, mul_pow]
      field_simp
    · convert hint _ (aux_sym_1352 y hy.1 _ _ (S.2 i) (k₁.hP j)) using 1
      rw [Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, aux_sym_9261, aux_sym_9078.AuxNs6879.eq_of_matrix_lem_860]
  · convert aux_lem_237 t aux_sym_10280 (aux_sym_10764 t (aux_sym_5406 t (aux_sym_2187 b (by omega)) (aux_sym_352 t d2 aux_sym_5663 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ) aux_sym_2416
      (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * (J (Fin g) ℂ)ᵀ) fun i j => aux_sym_10764 t (k := 1) ?_))) using 1
    · rw [Sum.elim_inr, aux_sym_6886, ← Matrix.mul_assoc, det_mul _ W, ← (aux_sym_2376 (aux_sym_178 h hy).1).2, ← det_transpose (_ * _ * _), transpose_mul,
        transpose_mul, transpose_transpose, Matrix.mul_assoc]
      ring
    · convert hint (-(S.1ᵀ i ⬝ᵥ J (Fin g) ℤ *ᵥ δ⁻¹.1ᵀ j)) (by
        convert (aux_decl_228 (aux_sym_178 h hy) δ k₁.aux_sym_5952 j).2 _ (S.2 i) using 1
        · generalize S.1 = S
          rw [Int.cast_neg, abs_neg, ← Matrix.map_J _ (Int.castRingHom ℝ)]
          simp [dotProduct, mulVec, matrixDef_73, -Fintype.sum_sum_type, -Matrix.map_J]
        · exact pow_one _) using 1
      rw [J_transpose, ← complex_eq_lem_232, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, aux_sym_9078.AuxNs6879.eq_of_matrix_lem_860, -Fintype.sum_sum_type]
end aux_sym_6671.aux_sym_10278.R.H
namespace aux_sym_6671.aux_sym_10278.R.H
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open AuxStruct23 (aux_sym_304)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 up aux_eq_lem_6066)
open aux_sym_6671.aux_sym_10278.T (clear complex_eq_of_matrix_lem_94 aux_eq_lem_5979)
variable {g : ℕ} {σ σ' : aux_sym_3628 g}
theorem aux_sym_5342 : auxDef_4082 → detSubmoduleSumDef → traceSubmoduleDef → auxDef_388 → detDef_6 := fun aux_sym_4711 aux_sym_3836 aux_sym_6077 is g => by
  obtain ⟨M₀, m0, aux_sym_6077⟩ := aux_sym_6077 g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, aux_sym_6077⟩ := aux_sym_6077 M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, aux_sym_3836⟩ := aux_sym_3836 n g q
  obtain ⟨h_step_17870, aux_sym_4711⟩ := aux_sym_4711 n
  obtain ⟨K, e1, e2, aux_sym_7858⟩ : ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * h_step_17870 ≤ K := ⟨c₁ + (3 + 2 * c₄) + 2 * h_step_17870, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, aux_sym_2616⟩ : ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L :=
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 h_step_48746 γ φ y n1 s1 aux_sym_5336 hB h h' a f f' s i aux_sym_3336 h_step_105 aux_sym_3823 => ?_⟩
  have hy : y ∈ aux_sym_4831 D (aux_sym_1372 l) := ⟨s.1.1, f⟩
  have hy' : aux_sym_47 γ y ∈ aux_sym_4831 D (aux_sym_1372 l') := ⟨(aux_lem_15042 a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((aux_sym_3836 D l r τ B n1 s1 aux_sym_5336 h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, aux_sym_8753⟩ := U s
  obtain ⟨P, hP⟩ := (aux_sym_4711 D B n1 s1 aux_sym_5336 3 B y s.1).1
  obtain ⟨Λ, F, q₀, aux_sym_7635, q0, aux_sym_1323, h_step_25883, aux_sym_4725, aux_sym_5959⟩ := aux_lem_19258 (aux_sym_178 h hy) (aux_sym_178 h' hy') i
  have H := aux_sym_6077 _ (aux_sym_178 h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(aux_sym_8753 A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (aux_eq_lem_13430 _ _).symm.trans ((congrArg matrixDef_73 ((aux_sym_8753 A' m').2.2 A m)).trans (aux_eq_lem_13430 _ _))) _ u1).eq,
      by exact_mod_cast (aux_sym_8753 A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (aux_sym_178 h hy) _ (aux_sym_178 h' hy') φ B _ Λ (by positivity) i aux_sym_7635 H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, h_step_32677, ht'⟩ := aux_sym_3823 ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have aux_sym_9577 : (0 : ℝ) ≤ B := B.cast_nonneg
  have aux_sym_9368 : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have aux_sym_9616 : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have aux_sym_647 : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact aux_sym_5684 aux_sym_9368 l
  obtain ⟨I, hI⟩ := aux_ne_zero_lem_390 (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, aux_sym_8905 D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (det_complex_ne_zero_lem_4 hB hy.1).1
    rw [Matrix.mul_assoc, ← aux_eq_lem_2448 (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, det_prod_eq_of_matrix_lem_7] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [aux_sym_8905, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (aux_decl_228 (aux_sym_178 h hy) δ hδ (I j)).1.trans (aux_sym_9616 _)
  have w := fun j => (hP (I' j)).trans ((aux_sym_9616 _).trans (aux_sym_647 _ aux_sym_7858))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (aux_sym_647 _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (aux_eq_lem_7753 γ.1 (P.1ᵀ (I' j)))).trans (aux_eq_lem_16018 a y _)).trans_le (w j)⟩)
  have aux_sym_6438 := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (aux_sym_5959 _).trans ((aux_le_lem_395 aux_sym_9368 (pow_le_pow_left₀ aux_sym_9577 (by linarith) 3) (v j) (abs_nonneg _)).trans (aux_sym_647 _ e2)) using 3 <;>
      simp only [matrixDef_73, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have aux_sym_6135 : aux_sym_8905 D B₀ (aux_sym_47 γ y) (γ.1 * P.1.submatrix id I') * D.aux_sym_9256 (aux_sym_364 D γ) y = aux_sym_8905 D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := aux_sym_3577 hB a hy.1
    rw [aux_sym_8905, aux_sym_8905, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, aux_lem_1546,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (aux_sym_9261 D.L ℂ),
      Matrix.mul_assoc _ _ (aux_sym_10798 γ.1), show (aux_sym_10798 γ.1)ᵀ * aux_sym_9261 D.L ℂ * aux_sym_10798 γ.1 = _ from aux_eq_lem_15457 (aux_decl_416 a)]
  have aux_sym_9256 := aux_sym_8001 hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, aux_sym_4725] at a1 a2 a3 aux_sym_6438
  rw [← aux_sym_6135] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := aux_sym_9368.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (aux_le_lem_9298 aux_sym_9368 k).trans (aux_sym_5684 aux_sym_9368 l)
  have m₁ : ∀ {z}, aux_sym_1830 ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → aux_sym_1830 (((B + 2) ^ L) ^ 1) z := fun z => aux_sym_7303.P.mono z
    ((up aux_sym_9368 (by positivity) (by push_cast; rfl) c₁).trans ((aux_sym_5684 aux_sym_9368 f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => aux_sym_5406 t (d b (by omega)) (aux_sym_7303.P.mono (hs i) ((up aux_sym_9368 (by positivity) ((add_le_add ((up aux_sym_9368 (by positivity)
    (by push_cast; exact aux_sym_9616 _) c₂).trans (aux_sym_5684 aux_sym_9368 (Nat.le_succ _))) (x1 _)).trans (aux_decl_287 aux_sym_9368 _)) c₃).trans ((aux_sym_5684 aux_sym_9368 f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ aux_sym_9256) (mul_ne_zero aux_sym_3336 (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * aux_sym_8905 D B₀ (aux_sym_47 γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * aux_sym_6886 (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, h_step_32677, left_ne_zero_of_mul hI', hI, h_step_25883, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert aux_sym_10764 t (aux_lem_237 t (aux_lem_237 t (aux_lem_237 t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (aux_sym_5406 t (d b (by omega)) (aux_sym_5406 t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 aux_sym_1323).trans ((x1 0).trans (aux_sym_5684 aux_sym_9368 (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, aux_sym_5955, Int.cast_natCast]
    ring
  · convert aux_sym_10764 t (aux_lem_237 t (aux_lem_237 t (m₁ a1) (m₁ aux_sym_6438)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, aux_sym_5955, Pi.smul_apply, smul_eq_mul]
    ring
end aux_sym_6671.aux_sym_10278.R.H
