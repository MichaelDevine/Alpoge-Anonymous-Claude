module
public import Proofs.WittSubspace.WittSubspaceFieldNs2RationalFinPlaceIdeal
import Proofs.WittSubspace.PolynomialRingsNs260WittSubspaceInf

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.WittSubspaceFieldNs2

open MvPolynomial NumberField Height Module CoreArithmeticNs3828

section Field

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

lemma poly_deriv_ne_zero_lem_18 (mvpolyPolyDef_720 : L) :
    Polynomial.aeval mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ mvpolyPolyDef_720)) ≠ 0 :=
  (Algebra.IsSeparable.isSeparable ℚ mvpolyPolyDef_720).aeval_derivative_ne_zero (minpoly.aeval ℚ mvpolyPolyDef_720)

lemma log_abs_le_of_prime_lem_2 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {z : ℤ}
    (hz : z ≠ 0) : padicValLogSumDef S z ≤ Real.log |(z : ℝ)| := by
  have hdvd : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) →
      ∏ q ∈ T, q ^ padicValNat q z.natAbs ∣ z.natAbs := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T hp ih =>
      rw [Finset.prod_insert hp]
      have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
      have hpp : p.Prime := hT p (Finset.mem_insert_self p T)
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ pow_padicValNat_dvd (ih hT')
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp (hT' q hq)).mpr ?_)
      rintro rfl
      exact hp hq
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hd := hdvd S hS
  have hle : ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) ≤ (z.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hpos hd
  have h_padic_val_prod_lt_hyp : (0 : ℝ) < ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hd hpos
  have diff_on_diff_exists_lem_8 : padicValLogSumDef S z = Real.log ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · unfold padicValLogSumDef
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Nat.cast_pow, Real.log_pow, padicValRat.of_int]
      simp [padicValInt]
    · intro q hq
      have := (hS q hq).pos
      positivity
  rw [diff_on_diff_exists_lem_8, show |(z : ℝ)| = (z.natAbs : ℝ) by simp]
  exact Real.log_le_log h_padic_val_prod_lt_hyp hle

lemma witt_subspace_eq_lem_414 (S : Finset ℕ) (z : ℤ) :
    padicValLogSumDef S z = padicValLogSumDef S (z.natAbs : ℤ) := by
  unfold padicValLogSumDef
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [padicValRat.of_int, padicValRat.of_int]
  simp [padicValInt, Int.natAbs_abs]

lemma padic_val_submodule_prime_exists_lem (S : Finset ℕ) : padicValLogSumDef S (-1) = 0 := by
  unfold padicValLogSumDef
  refine Finset.sum_eq_zero fun q _ => ?_
  simp [padicValRat.neg]

lemma poly_discr_le_of_padic_val_submodule_lem {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {c₀ : ℕ} {mvpolyPolyDef_720 : L}
    (h_step_hyp_7972 : IntermediateField.adjoin ℚ {mvpolyPolyDef_720} = ⊤)
    (hint : ∃ θ : 𝓞 L, mvpolyPolyDef_720 = θ ∧ ∀ q ∈ S, padicValNat q
      (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) :
    padicValLogSumDef S (Algebra.norm ℚ (algebraMap L L'
        (Polynomial.aeval mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ mvpolyPolyDef_720))))) ≤
      finrank L L' * (Real.log |(discr L : ℝ)| + 2 * Real.log (c₀ + 1)) := by
  obtain ⟨θ, rfl, hθ⟩ := hint
  set c : L := Polynomial.aeval (θ : L) (Polynomial.derivative (minpoly ℚ (θ : L)))
  have hc0 : c ≠ 0 := poly_deriv_ne_zero_lem_18 _
  have val_fld_4070 : Algebra.norm ℚ c ≠ 0 := Algebra.norm_ne_zero_iff.mpr hc0
  have h_finrank_hyp_4 : Algebra.norm ℚ (algebraMap L L' c) = Algebra.norm ℚ c ^ finrank L L' := by
    rw [← Algebra.norm_norm (S := L), Algebra.norm_algebraMap, map_pow]
  rw [h_finrank_hyp_4, witt_subspace_eq_of_prime_lem_128 hS val_fld_4070]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h_step_hyp_3860 : IsIntegral ℚ (θ : L) := Algebra.IsIntegral.isIntegral _
  have h_step_hyp_51278 : IsIntegral ℤ θ := Algebra.IsIntegral.isIntegral θ
  let h_eq_hyp_8452 := IntermediateField.adjoin.powerBasis h_step_hyp_3860
  let pb : PowerBasis ℚ L :=
    h_eq_hyp_8452.map ((IntermediateField.equivOfEq h_step_hyp_7972).trans IntermediateField.topEquiv)
  have hgen : pb.gen = (θ : L) := by
    simp [pb, h_eq_hyp_8452, IntermediateField.adjoin.powerBasis_gen]
  have h_step_hyp_20116 : pb.dim = finrank ℚ L := pb.finrank.symm
  have h_nat_deg_eq_hyp_8 : (minpoly ℤ θ).natDegree = pb.dim := by
    have hfin := IntermediateField.adjoin.finrank h_step_hyp_3860
    rw [h_step_hyp_7972, IntermediateField.finrank_top'] at hfin
    rw [h_step_hyp_20116, hfin, show (θ : L) = algebraMap (𝓞 L) L θ from rfl,
      minpoly.isIntegrallyClosed_eq_field_fractions ℚ L h_step_hyp_51278]
    exact ((minpoly.monic h_step_hyp_51278).natDegree_map _).symm
  have hrank : finrank ℤ (𝓞 L) = pb.dim := by rw [RingOfIntegers.rank, h_step_hyp_20116]
  let B : Basis (Fin pb.dim) ℤ (𝓞 L) := Module.finBasisOfFinrankEq ℤ (𝓞 L) hrank
  set N : Submodule ℤ (𝓞 L) := (Algebra.adjoin ℤ {θ}).toSubmodule
  let bN : Basis (Fin pb.dim) ℤ N :=
    ((Algebra.adjoin.powerBasis' h_step_hyp_51278).basis.map
      (Subalgebra.toSubmoduleEquiv _).symm).reindex (finCongr h_nat_deg_eq_hyp_8)
  have hb := Submodule.natAbs_det_basis_change B N bN
  have hcoe : ((↑) ∘ bN : Fin pb.dim → 𝓞 L) = fun j : Fin pb.dim => θ ^ (j : ℕ) := by
    funext j
    simp only [bN, Function.comp_apply, Basis.reindex_apply, Basis.map_apply,
      PowerBasis.coe_basis, Algebra.adjoin.powerBasis'_gen]
    change ((⟨θ, _⟩ : Algebra.adjoin ℤ {θ}) ^ ((finCongr h_nat_deg_eq_hyp_8).symm j : ℕ) : 𝓞 L) = _
    simp
  rw [hcoe] at hb
  have hidx : (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index =
      (B.det fun j : Fin pb.dim => θ ^ (j : ℕ)).natAbs := by
    change Submodule.cardQuot N = _
    rw [Submodule.cardQuot_apply, ← hb]
  set P : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := B.toMatrix fun j => θ ^ (j : ℕ)
  have h_step_hyp_58096 : B.det (fun j : Fin pb.dim => θ ^ (j : ℕ)) = P.det := Basis.det_apply _ _
  let h_step_hyp_41918 : Basis (Fin pb.dim) ℚ L := B.localizationLocalization ℚ (nonZeroDivisors ℤ) L
  have h_step_hyp_57196 : ∀ i, h_step_hyp_41918 i = ((B i : 𝓞 L) : L) := fun i => by
    simp [h_step_hyp_41918, Basis.localizationLocalization_apply]
  have abelianHeightsDef_556 : (pb.basis : Fin pb.dim → L) =
      Matrix.vecMul h_step_hyp_41918 ((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)) := by
    funext j
    rw [PowerBasis.coe_basis, hgen]
    have h := congrArg (fun z : 𝓞 L => (z : L)) (B.sum_toMatrix_smul_self
      (fun j : Fin pb.dim => θ ^ (j : ℕ)) j)
    change (θ : L) ^ (j : ℕ) = _
    rw [show (θ : L) ^ (j : ℕ) = ((θ ^ (j : ℕ) : 𝓞 L) : L) by push_cast; rfl, ← h]
    simp only [Matrix.vecMul, dotProduct, h_step_hyp_57196, P, Matrix.map_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, Int.coe_castRingHom, map_intCast, mul_comm]
  have h_discr_hyp : Algebra.discr ℚ pb.basis = (P.det : ℚ) ^ 2 * (discr L : ℚ) := by
    rw [abelianHeightsDef_556, Algebra.discr_of_matrix_vecMul,
      show (P.map (Int.castRingHom ℚ)).det = (P.det : ℚ) from
        ((Int.castRingHom ℚ).map_det P).symm,
      Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) L B, discr_eq_discr]
    rfl
  have deriv_coeff_nat_deg_le_lem_6 := Algebra.discr_powerBasis_eq_norm (K := ℚ) (L := L) pb
  rw [hgen, h_discr_hyp] at deriv_coeff_nat_deg_le_lem_6
  set k := finrank ℚ L * (finrank ℚ L - 1) / 2
  have hsq : ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hnorm : Algebra.norm ℚ c = (-1) ^ k * ((P.det : ℚ) ^ 2 * (discr L : ℚ)) := by
    rw [deriv_coeff_nat_deg_le_lem_6, ← mul_assoc, hsq, one_mul]
  have hD0 : (discr L : ℚ) ≠ 0 := by exact_mod_cast discr_ne_zero L
  have h_matrix_det_eq_zero_hyp : (P.det : ℚ) ≠ 0 := by
    intro h
    apply val_fld_4070
    rw [hnorm, h]
    ring
  have h_step_hyp_63322 : padicValLogSumDef S ((-1) ^ k) = 0 := by
    rw [witt_subspace_eq_of_prime_lem_128 hS (by norm_num), padic_val_submodule_prime_exists_lem, mul_zero]
  rw [hnorm, witt_subspace_eq_of_prime_lem_76 hS (pow_ne_zero _ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h_matrix_det_eq_zero_hyp) hD0),
    h_step_hyp_63322, zero_add, witt_subspace_eq_of_prime_lem_76 hS (pow_ne_zero _ h_matrix_det_eq_zero_hyp) hD0, witt_subspace_eq_of_prime_lem_128 hS h_matrix_det_eq_zero_hyp]
  have h_det_ne_zero_hyp_56 : P.det ≠ 0 := by exact_mod_cast h_matrix_det_eq_zero_hyp
  have h_lt_hyp_1266 : 0 < (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index := by
    rw [hidx, h_step_hyp_58096]
    exact Int.natAbs_pos.mpr h_det_ne_zero_hyp_56
  have hI : padicValLogSumDef S (P.det : ℚ) ≤ Real.log (c₀ + 1) := by
    have e : ((P.det.natAbs : ℤ) : ℚ) =
        (((Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) : ℚ) := by
      rw [hidx, h_step_hyp_58096]
    rw [witt_subspace_eq_lem_414, e]
    refine log_le_of_padic_val_prime_lem_2 hS (by exact_mod_cast h_lt_hyp_1266) fun q hq => ?_
    rw [padicValInt.of_nat]
    exact hθ q hq
  have h_discr_eq_hyp_4 := log_abs_le_of_prime_lem_2 hS (discr_ne_zero L)
  push_cast at hI h_discr_eq_hyp_4 ⊢
  linarith

lemma exp_card_norm_le_lem_2 {C : ℝ} (z : ℂ) (s : Multiset ℂ)
    (hs : ∀ a ∈ s, Real.exp (-C) ≤ ‖z - a‖) :
    Real.exp (-(Multiset.card s : ℝ) * C) ≤ ‖(s.map (z - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons]
    have h1 := hs a (Multiset.mem_cons_self a s)
    have h2 := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have e : Real.exp (-((Multiset.card s + 1 : ℕ) : ℝ) * C) =
        Real.exp (-C) * Real.exp (-(Multiset.card s : ℝ) * C) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [e]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (norm_nonneg _)

omit [NumberField L'] in
lemma poly_finrank_le_of_inf_place_exp_lem {C : ℝ} (hC : 0 ≤ C) {mvpolyPolyDef_720 : L}
    (h_step_hyp_7972 : IntermediateField.adjoin ℚ {mvpolyPolyDef_720} = ⊤)
    (hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ mvpolyPolyDef_720 - ψ mvpolyPolyDef_720‖) (v : InfinitePlace L') :
    -(finrank ℚ L : ℝ) * C ≤
      Real.log
        (v (algebraMap L L' (Polynomial.aeval mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ mvpolyPolyDef_720))))) := by
  classical
  have hint : IsIntegral ℚ mvpolyPolyDef_720 := Algebra.IsIntegral.isIntegral mvpolyPolyDef_720
  set P := minpoly ℚ mvpolyPolyDef_720 with hP
  set ψ : L →+* ℂ := v.embedding.comp (algebraMap L L')
  have hcomm : ∀ p : Polynomial ℚ, Polynomial.aeval (ψ mvpolyPolyDef_720) p = ψ (Polynomial.aeval mvpolyPolyDef_720 p) := by
    intro p
    simpa using Polynomial.aeval_algHom_apply ψ.toRatAlgHom mvpolyPolyDef_720 p
  have core_arithmetic_eq_lem_15176 : v (algebraMap L L' (Polynomial.aeval mvpolyPolyDef_720 (Polynomial.derivative P))) =
      ‖Polynomial.eval (ψ mvpolyPolyDef_720) (Polynomial.derivative (P.map (algebraMap ℚ ℂ)))‖ := by
    rw [← InfinitePlace.norm_embedding_eq, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap, hcomm]
    rfl
  have hsplit : (P.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hmonic : (P.map (algebraMap ℚ ℂ)).Monic := (minpoly.monic hint).map _
  have coeff_ne_zero_of_val_lem : P.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ψ mvpolyPolyDef_720 ∈ (P.map (algebraMap ℚ ℂ)).roots := by
    rw [Polynomial.mem_roots coeff_ne_zero_of_val_lem, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, hcomm,
      hP, minpoly.aeval, map_zero]
  have h_step_hyp_39696 : (P.map (algebraMap ℚ ℂ)).roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ mvpolyPolyDef_720))
  rw [core_arithmetic_eq_lem_15176, hsplit.eval_root_derivative hmonic witt_subspace_prop_of_mvpoly_poly_lem_138]
  have hfac : ∀ a ∈ (P.map (algebraMap ℚ ℂ)).roots.erase (ψ mvpolyPolyDef_720), Real.exp (-C) ≤ ‖ψ mvpolyPolyDef_720 - a‖ := by
    intro a ha
    rw [h_step_hyp_39696.mem_erase_iff] at ha
    obtain ⟨hane, matrix_linear_eq_zero_lem_1486⟩ := ha
    have h_poly_hyp_84 : Polynomial.aeval a P = 0 := by
      rw [Polynomial.mem_roots coeff_ne_zero_of_val_lem, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at matrix_linear_eq_zero_lem_1486
      exact matrix_linear_eq_zero_lem_1486
    let φ₀ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm
      ⟨a, Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, h_poly_hyp_84⟩⟩
    let ψ' : L →ₐ[ℚ] ℂ :=
      φ₀.comp ((IntermediateField.equivOfEq h_step_hyp_7972).trans IntermediateField.topEquiv).symm.toAlgHom
    have hψ' : ψ' mvpolyPolyDef_720 = a := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
    have hneq : ψ ≠ (ψ' : L →+* ℂ) := by
      intro h
      apply hane
      rw [← hψ']
      exact (congrArg (fun f : L →+* ℂ => f mvpolyPolyDef_720) h).symm
    have := hsep ψ (ψ' : L →+* ℂ) hneq
    simpa [hψ'] using this
  have hb := exp_card_norm_le_lem_2 (ψ mvpolyPolyDef_720) _ hfac
  have hpos : 0 < ‖(((P.map (algebraMap ℚ ℂ)).roots.erase (ψ mvpolyPolyDef_720)).map (ψ mvpolyPolyDef_720 - ·)).prod‖ :=
    lt_of_lt_of_le (Real.exp_pos _) hb
  rw [Real.le_log_iff_exp_le hpos]
  refine le_trans (Real.exp_le_exp.mpr ?_) hb
  have hcard : Multiset.card ((P.map (algebraMap ℚ ℂ)).roots.erase (ψ mvpolyPolyDef_720)) ≤ finrank ℚ L :=
    (Multiset.card_erase_le).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_map _).le.trans (minpoly.natDegree_le mvpolyPolyDef_720)))
  have : (Multiset.card ((P.map (algebraMap ℚ ℂ)).roots.erase (ψ mvpolyPolyDef_720)) : ℝ) ≤ finrank ℚ L := by
    exact_mod_cast hcard
  nlinarith

omit [NumberField L] [NumberField L'] in
lemma witt_subspace_eq_lem_3406 (𝒞 : Cone) (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.wittPolyDef s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f) := by
  classical
  set c := algebraMap L L' s
  set w : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt
  have hx : 𝒞.wittPolyDef s t y = fun v => c ^ w v * 𝒞.abelianHeightsDef_86 t y v := by
    funext v
    rcases v with a | j <;> simp [Cone.wittPolyDef, Cone.abelianHeightsDef_86, w, c, map_mul]
  rw [hx]
  conv_lhs => rw [(𝒞.W f).as_sum]
  conv_rhs => rw [(𝒞.W f).as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = 𝒞.k₁ := 𝒞.weighted_homog_eq_fld f (mem_support_iff.mp hm)
  rw [aeval_monomial, aeval_monomial]
  have mvpoly_poly_tot_deg_le_lem_206 : (m.prod fun i k => (c ^ w i * 𝒞.abelianHeightsDef_86 t y i) ^ k) =
      c ^ 𝒞.k₁ * m.prod fun i k => 𝒞.abelianHeightsDef_86 t y i ^ k := by
    simp only [mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul]
    congr 1
    rw [← hw, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  rw [mvpoly_poly_tot_deg_le_lem_206]
  ring

lemma log_height_finrank_eq_lem_50 {ι : Type} [Finite ι] {s : L} (hs : s ≠ 0) (t : ι → L) :
    logHeight (fun a => algebraMap L L' (s * t a)) = finrank L L' * logHeight t := by
  rw [← logHeight_smul_eq_logHeight t hs, ← Arithmetic2.PolynomialRingsNs260.log_height_finrank_eq_lem_34 (L' := L') (s • t)]
  rfl

end Field

end Arithmetic2.AbelianHeights.WittSubspaceFieldNs2
