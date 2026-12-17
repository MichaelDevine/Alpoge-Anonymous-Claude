module
public import Proofs.NumberField.NumberFieldPlaceMvpoly18
import Proofs.NumberField.NumberFieldPlaceFinrankEq3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3523

open MvPolynomial NumberField Height Module aux_sym_10522

section Field

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

lemma aeval_ne_zero_lem_30 (aux_sym_5344 : L) :
    Polynomial.aeval aux_sym_5344 (Polynomial.derivative (minpoly ℚ aux_sym_5344)) ≠ 0 :=
  (Algebra.IsSeparable.isSeparable ℚ aux_sym_5344).aeval_derivative_ne_zero (minpoly.aeval ℚ aux_sym_5344)

lemma log_le_of_prime_finset_lem {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {z : ℤ}
    (hz : z ≠ 0) : logFinsetSumDef_5 S z ≤ Real.log |(z : ℝ)| := by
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
  have h_step_4083 : (0 : ℝ) < ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hd hpos
  have aux_sym_5417 : logFinsetSumDef_5 S z = Real.log ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · unfold logFinsetSumDef_5
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Nat.cast_pow, Real.log_pow, padicValRat.of_int]
      simp [padicValInt]
    · intro q hq
      have := (hS q hq).pos
      positivity
  rw [aux_sym_5417, show |(z : ℝ)| = (z.natAbs : ℝ) by simp]
  exact Real.log_le_log h_step_4083 hle

lemma eq_of_finset_lem_62 (S : Finset ℕ) (z : ℤ) :
    logFinsetSumDef_5 S z = logFinsetSumDef_5 S (z.natAbs : ℤ) := by
  unfold logFinsetSumDef_5
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [padicValRat.of_int, padicValRat.of_int]
  simp [padicValInt, Int.natAbs_abs]

lemma eq_zero_of_finset_lem_34 (S : Finset ℕ) : logFinsetSumDef_5 S (-1) = 0 := by
  unfold logFinsetSumDef_5
  refine Finset.sum_eq_zero fun q _ => ?_
  simp [padicValRat.neg]

lemma poly_finrank_le_of_intermediate_field_lem_5 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {c₀ : ℕ} {aux_sym_5344 : L}
    (h_step_7003 : IntermediateField.adjoin ℚ {aux_sym_5344} = ⊤)
    (hint : ∃ θ : 𝓞 L, aux_sym_5344 = θ ∧ ∀ q ∈ S, padicValNat q
      (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) :
    logFinsetSumDef_5 S (Algebra.norm ℚ (algebraMap L L'
        (Polynomial.aeval aux_sym_5344 (Polynomial.derivative (minpoly ℚ aux_sym_5344))))) ≤
      finrank L L' * (Real.log |(discr L : ℝ)| + 2 * Real.log (c₀ + 1)) := by
  obtain ⟨θ, rfl, hθ⟩ := hint
  set c : L := Polynomial.aeval (θ : L) (Polynomial.derivative (minpoly ℚ (θ : L)))
  have hc0 : c ≠ 0 := aeval_ne_zero_lem_30 _
  have aux_sym_6804 : Algebra.norm ℚ c ≠ 0 := Algebra.norm_ne_zero_iff.mpr hc0
  have h_step_7012 : Algebra.norm ℚ (algebraMap L L' c) = Algebra.norm ℚ c ^ finrank L L' := by
    rw [← Algebra.norm_norm (S := L), Algebra.norm_algebraMap, map_pow]
  rw [h_step_7012, eq_of_prime_finset_lem_8 hS aux_sym_6804]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h_step_3395 : IsIntegral ℚ (θ : L) := Algebra.IsIntegral.isIntegral _
  have h_step_45405 : IsIntegral ℤ θ := Algebra.IsIntegral.isIntegral θ
  let h_step_48343 := IntermediateField.adjoin.powerBasis h_step_3395
  let pb : PowerBasis ℚ L :=
    h_step_48343.map ((IntermediateField.equivOfEq h_step_7003).trans IntermediateField.topEquiv)
  have hgen : pb.gen = (θ : L) := by
    simp [pb, h_step_48343, IntermediateField.adjoin.powerBasis_gen]
  have h_step_17798 : pb.dim = finrank ℚ L := pb.finrank.symm
  have h_step_9064 : (minpoly ℤ θ).natDegree = pb.dim := by
    have hfin := IntermediateField.adjoin.finrank h_step_3395
    rw [h_step_7003, IntermediateField.finrank_top'] at hfin
    rw [h_step_17798, hfin, show (θ : L) = algebraMap (𝓞 L) L θ from rfl,
      minpoly.isIntegrallyClosed_eq_field_fractions ℚ L h_step_45405]
    exact ((minpoly.monic h_step_45405).natDegree_map _).symm
  have hrank : finrank ℤ (𝓞 L) = pb.dim := by rw [RingOfIntegers.rank, h_step_17798]
  let B : Basis (Fin pb.dim) ℤ (𝓞 L) := Module.finBasisOfFinrankEq ℤ (𝓞 L) hrank
  set N : Submodule ℤ (𝓞 L) := (Algebra.adjoin ℤ {θ}).toSubmodule
  let bN : Basis (Fin pb.dim) ℤ N :=
    ((Algebra.adjoin.powerBasis' h_step_45405).basis.map
      (Subalgebra.toSubmoduleEquiv _).symm).reindex (finCongr h_step_9064)
  have hb := Submodule.natAbs_det_basis_change B N bN
  have hcoe : ((↑) ∘ bN : Fin pb.dim → 𝓞 L) = fun j : Fin pb.dim => θ ^ (j : ℕ) := by
    funext j
    simp only [bN, Function.comp_apply, Basis.reindex_apply, Basis.map_apply,
      PowerBasis.coe_basis, Algebra.adjoin.powerBasis'_gen]
    change ((⟨θ, _⟩ : Algebra.adjoin ℤ {θ}) ^ ((finCongr h_step_9064).symm j : ℕ) : 𝓞 L) = _
    simp
  rw [hcoe] at hb
  have hidx : (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index =
      (B.det fun j : Fin pb.dim => θ ^ (j : ℕ)).natAbs := by
    change Submodule.cardQuot N = _
    rw [Submodule.cardQuot_apply, ← hb]
  set P : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := B.toMatrix fun j => θ ^ (j : ℕ)
  have h_step_51398 : B.det (fun j : Fin pb.dim => θ ^ (j : ℕ)) = P.det := Basis.det_apply _ _
  let h_step_36986 : Basis (Fin pb.dim) ℚ L := B.localizationLocalization ℚ (nonZeroDivisors ℤ) L
  have h_step_50631 : ∀ i, h_step_36986 i = ((B i : 𝓞 L) : L) := fun i => by
    simp [h_step_36986, Basis.localizationLocalization_apply]
  have aux_sym_7047 : (pb.basis : Fin pb.dim → L) =
      Matrix.vecMul h_step_36986 ((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)) := by
    funext j
    rw [PowerBasis.coe_basis, hgen]
    have h := congrArg (fun z : 𝓞 L => (z : L)) (B.sum_toMatrix_smul_self
      (fun j : Fin pb.dim => θ ^ (j : ℕ)) j)
    change (θ : L) ^ (j : ℕ) = _
    rw [show (θ : L) ^ (j : ℕ) = ((θ ^ (j : ℕ) : 𝓞 L) : L) by push_cast; rfl, ← h]
    simp only [Matrix.vecMul, dotProduct, h_step_50631, P, Matrix.map_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, Int.coe_castRingHom, map_intCast, mul_comm]
  have h_step_3613 : Algebra.discr ℚ pb.basis = (P.det : ℚ) ^ 2 * (discr L : ℚ) := by
    rw [aux_sym_7047, Algebra.discr_of_matrix_vecMul,
      show (P.map (Int.castRingHom ℚ)).det = (P.det : ℚ) from
        ((Int.castRingHom ℚ).map_det P).symm,
      Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) L B, discr_eq_discr]
    rfl
  have aux_sym_5406 := Algebra.discr_powerBasis_eq_norm (K := ℚ) (L := L) pb
  rw [hgen, h_step_3613] at aux_sym_5406
  set k := finrank ℚ L * (finrank ℚ L - 1) / 2
  have hsq : ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hnorm : Algebra.norm ℚ c = (-1) ^ k * ((P.det : ℚ) ^ 2 * (discr L : ℚ)) := by
    rw [aux_sym_5406, ← mul_assoc, hsq, one_mul]
  have hD0 : (discr L : ℚ) ≠ 0 := by exact_mod_cast discr_ne_zero L
  have h_step_5008 : (P.det : ℚ) ≠ 0 := by
    intro h
    apply aux_sym_6804
    rw [hnorm, h]
    ring
  have h_step_56076 : logFinsetSumDef_5 S ((-1) ^ k) = 0 := by
    rw [eq_of_prime_finset_lem_8 hS (by norm_num), eq_zero_of_finset_lem_34, mul_zero]
  rw [hnorm, eq_of_prime_finset_lem_4 hS (pow_ne_zero _ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h_step_5008) hD0),
    h_step_56076, zero_add, eq_of_prime_finset_lem_4 hS (pow_ne_zero _ h_step_5008) hD0, eq_of_prime_finset_lem_8 hS h_step_5008]
  have h_step_49285 : P.det ≠ 0 := by exact_mod_cast h_step_5008
  have h_step_31396 : 0 < (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index := by
    rw [hidx, h_step_51398]
    exact Int.natAbs_pos.mpr h_step_49285
  have hI : logFinsetSumDef_5 S (P.det : ℚ) ≤ Real.log (c₀ + 1) := by
    have e : ((P.det.natAbs : ℤ) : ℚ) =
        (((Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) : ℚ) := by
      rw [hidx, h_step_51398]
    rw [eq_of_finset_lem_62, e]
    refine log_le_of_prime_finset_lem_3 hS (by exact_mod_cast h_step_31396) fun q hq => ?_
    rw [padicValInt.of_nat]
    exact hθ q hq
  have h_step_44293 := log_le_of_prime_finset_lem hS (discr_ne_zero L)
  push_cast at hI h_step_44293 ⊢
  linarith

lemma norm_exp_le_of_complex_lem_11 {C : ℝ} (z : ℂ) (s : Multiset ℂ)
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
lemma poly_finrank_le_of_intermediate_field_lem_3 {C : ℝ} (hC : 0 ≤ C) {aux_sym_5344 : L}
    (h_step_7003 : IntermediateField.adjoin ℚ {aux_sym_5344} = ⊤)
    (hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ aux_sym_5344 - ψ aux_sym_5344‖) (v : InfinitePlace L') :
    -(finrank ℚ L : ℝ) * C ≤
      Real.log
        (v (algebraMap L L' (Polynomial.aeval aux_sym_5344 (Polynomial.derivative (minpoly ℚ aux_sym_5344))))) := by
  classical
  have hint : IsIntegral ℚ aux_sym_5344 := Algebra.IsIntegral.isIntegral aux_sym_5344
  set P := minpoly ℚ aux_sym_5344 with hP
  set ψ : L →+* ℂ := v.embedding.comp (algebraMap L L')
  have hcomm : ∀ p : Polynomial ℚ, Polynomial.aeval (ψ aux_sym_5344) p = ψ (Polynomial.aeval aux_sym_5344 p) := by
    intro p
    simpa using Polynomial.aeval_algHom_apply ψ.toRatAlgHom aux_sym_5344 p
  have aux_sym_6589 : v (algebraMap L L' (Polynomial.aeval aux_sym_5344 (Polynomial.derivative P))) =
      ‖Polynomial.eval (ψ aux_sym_5344) (Polynomial.derivative (P.map (algebraMap ℚ ℂ)))‖ := by
    rw [← InfinitePlace.norm_embedding_eq, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap, hcomm]
    rfl
  have hsplit : (P.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hmonic : (P.map (algebraMap ℚ ℂ)).Monic := (minpoly.monic hint).map _
  have aux_sym_8036 : P.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have aux_sym_5102 : ψ aux_sym_5344 ∈ (P.map (algebraMap ℚ ℂ)).roots := by
    rw [Polynomial.mem_roots aux_sym_8036, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, hcomm,
      hP, minpoly.aeval, map_zero]
  have h_step_35044 : (P.map (algebraMap ℚ ℂ)).roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ aux_sym_5344))
  rw [aux_sym_6589, hsplit.eval_root_derivative hmonic aux_sym_5102]
  have hfac : ∀ a ∈ (P.map (algebraMap ℚ ℂ)).roots.erase (ψ aux_sym_5344), Real.exp (-C) ≤ ‖ψ aux_sym_5344 - a‖ := by
    intro a ha
    rw [h_step_35044.mem_erase_iff] at ha
    obtain ⟨hane, aux_sym_9696⟩ := ha
    have h_step_47145 : Polynomial.aeval a P = 0 := by
      rw [Polynomial.mem_roots aux_sym_8036, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at aux_sym_9696
      exact aux_sym_9696
    let φ₀ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm
      ⟨a, Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, h_step_47145⟩⟩
    let ψ' : L →ₐ[ℚ] ℂ :=
      φ₀.comp ((IntermediateField.equivOfEq h_step_7003).trans IntermediateField.topEquiv).symm.toAlgHom
    have hψ' : ψ' aux_sym_5344 = a := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
    have hneq : ψ ≠ (ψ' : L →+* ℂ) := by
      intro h
      apply hane
      rw [← hψ']
      exact (congrArg (fun f : L →+* ℂ => f aux_sym_5344) h).symm
    have := hsep ψ (ψ' : L →+* ℂ) hneq
    simpa [hψ'] using this
  have hb := norm_exp_le_of_complex_lem_11 (ψ aux_sym_5344) _ hfac
  have hpos : 0 < ‖(((P.map (algebraMap ℚ ℂ)).roots.erase (ψ aux_sym_5344)).map (ψ aux_sym_5344 - ·)).prod‖ :=
    lt_of_lt_of_le (Real.exp_pos _) hb
  rw [Real.le_log_iff_exp_le hpos]
  refine le_trans (Real.exp_le_exp.mpr ?_) hb
  have hcard : Multiset.card ((P.map (algebraMap ℚ ℂ)).roots.erase (ψ aux_sym_5344)) ≤ finrank ℚ L :=
    (Multiset.card_erase_le).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_map _).le.trans (minpoly.natDegree_le aux_sym_5344)))
  have : (Multiset.card ((P.map (algebraMap ℚ ℂ)).roots.erase (ψ aux_sym_5344)) : ℝ) ≤ finrank ℚ L := by
    exact_mod_cast hcard
  nlinarith

omit [NumberField L] [NumberField L'] in
lemma alg_hom_aeval_lem_7 (𝒞 : Cone) (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.aux_sym_4097 s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.aux_sym_1161 t y) (𝒞.W f) := by
  classical
  set c := algebraMap L L' s
  set w : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt
  have hx : 𝒞.aux_sym_4097 s t y = fun v => c ^ w v * 𝒞.aux_sym_1161 t y v := by
    funext v
    rcases v with a | j <;> simp [Cone.aux_sym_4097, Cone.aux_sym_1161, w, c, map_mul]
  rw [hx]
  conv_lhs => rw [(𝒞.W f).as_sum]
  conv_rhs => rw [(𝒞.W f).as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = 𝒞.k₁ := 𝒞.fld_2844 f (mem_support_iff.mp hm)
  rw [aeval_monomial, aeval_monomial]
  have aux_sym_8200 : (m.prod fun i k => (c ^ w i * 𝒞.aux_sym_1161 t y i) ^ k) =
      c ^ 𝒞.k₁ * m.prod fun i k => 𝒞.aux_sym_1161 t y i ^ k := by
    simp only [mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul]
    congr 1
    rw [← hw, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  rw [aux_sym_8200]
  ring

lemma finrank_alg_hom_eq_lem_12 {ι : Type} [Finite ι] {s : L} (hs : s ≠ 0) (t : ι → L) :
    logHeight (fun a => algebraMap L L' (s * t a)) = finrank L L' * logHeight t := by
  rw [← logHeight_smul_eq_logHeight t hs, ← aux_sym_5167.AuxStruct51.finrank_alg_hom_eq_lem_5 (L' := L') (s • t)]
  rfl

end Field

end aux_sym_5167.aux_sym_6953.AuxNs3523
