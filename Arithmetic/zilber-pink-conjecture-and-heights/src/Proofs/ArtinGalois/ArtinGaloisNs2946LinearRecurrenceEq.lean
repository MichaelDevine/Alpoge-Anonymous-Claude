import Proofs.MatrixLinear.ArtinGaloisNs2884CoeffIff68
import Proofs.CoreArithmetic.CombinatoricsGraphNs184MatrixSumEq
import Proofs.MatrixLinear.MatrixLinearNs1282MatrixLinearEqPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.ArtinGaloisNs2946
open Matrix Finset NumberField IntermediateField Polynomial CoreArithmeticNs1486 CoreArithmeticNs3164 ArtinGaloisNs2884 ArtinGaloisNs2498
open Module (finrank)
open E (AlgClosureLoc10)
open PolynomialRingsNs606 (MatrixLinearNs2716)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)

def linear_recurrence_eq_of_computable_lem : AlgClosureLoc10 := (RingHom.eqLocusField (starRingEnd ℂ) (RingHom.id ℂ)).toIntermediateField fun x => map_ratCast (starRingEnd ℂ) x
theorem matrix_linear_eq_lem_1862 (d : ℕ) (S : Finset ℂ) (h : ∀ a ∈ S, IsIntegral ℚ a ∧ (minpoly ℚ a).natDegree ≤ d) :
    finrank ℚ (adjoin ℚ (S : Set ℂ)) ≤ d ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [coe_empty, adjoin_empty, IntermediateField.finrank_bot]; exact le_rfl
  | insert a S m k =>
    rw [coe_insert, Set.insert_eq, adjoin_union, card_insert_of_notMem m, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ((adjoin.finrank (h a (mem_insert_self _ _)).1).trans_le (h a (mem_insert_self _ _)).2)
      (k fun b o => h b (mem_insert_of_mem o)))
theorem nat_deg_prop_of_poly_coeff_lem_2 {P : ℚ[X]} {d : ℕ} (h : P.natDegree ≤ d) : FiniteDimensional ℚ (adjoin ℚ (P.rootSet ℂ)) ∧
    finrank ℚ (adjoin ℚ (P.rootSet ℂ)) ≤ (d + 1) ^ d := by
  have k : ∀ a ∈ P.rootSet ℂ, IsIntegral ℚ a := fun a m => (isAlgebraic_of_mem_rootSet m).isIntegral
  refine ⟨finiteDimensional_adjoin k, ?_⟩
  rw [← Set.coe_toFinset (P.rootSet ℂ)]
  refine (matrix_linear_eq_lem_1862 (d + 1) _ fun a m => ⟨k a (Set.mem_toFinset.1 m), (natDegree_le_of_dvd (minpoly.dvd _ _ (mem_rootSet.1
    (Set.mem_toFinset.1 m)).2) (mem_rootSet.1 (Set.mem_toFinset.1 m)).1).trans (by omega)⟩).trans (Nat.pow_le_pow_right d.succ_pos ?_)
  rw [← Set.ncard_eq_toFinset_card']
  exact (ncard_rootSet_le P ℂ).trans h
theorem abs_sum_le_of_matrix_det_lem (F : AlgClosureLoc10) [FiniteDimensional ℚ F] : ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ finrank ℚ F ∧ ∀ σ, ∃ τ ∈ s, CoreArithmeticNs3388 F σ τ := by
  have : NumberField F := ⟨⟩
  choose f hf using PolynomialRingsNs606.PolynomialRingsNs402.artin_galois_eq_lem_8568 F.val.toRingHom
  classical
  exact ⟨univ.image f, card_image_le.trans_eq (Embeddings.card F ℂ), fun σ => ⟨_, mem_image_of_mem _
    (mem_univ (σ.toRingHom.comp F.val.toRingHom)), fun z m => (hf (σ.toRingHom.comp F.val.toRingHom) ⟨z, m⟩).symm⟩⟩
theorem gen (F : AlgClosureLoc10) [FiniteDimensional ℚ F] : ∃ H : ℕ, F ≤ adjoin ℚ {z ∈ F | IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H} := by
  have : NumberField F := ⟨⟩
  obtain ⟨H, hH⟩ := exists_nat_ge (∑ i, house (integralBasis F i))
  refine ⟨H, fun z m => ?_⟩
  have := congrArg F.val ((integralBasis F).sum_repr ⟨z, m⟩)
  rw [map_sum] at this
  refine (show _ = z from this) ▸ sum_mem fun i _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (subset_adjoin _ _
    ⟨Subtype.property _, map_isIntegral_int F.val (integralBasis_apply F i ▸ RingOfIntegers.isIntegral_coe _), fun σ =>
      (norm_embedding_le_house _ (σ.toRingHom.comp F.val.toRingHom)).trans ((single_le_sum (f := fun i => house (integralBasis F i))
        (fun _ _ => house_nonneg _) (mem_univ i)).trans hH)⟩)
theorem det_eq_lem_278 {r : ℚ} (h : IsIntegral ℤ (r : ℂ)) : ∃ y : ℤ, (y : ℚ) = r :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).1 h)
theorem artin_galois_ne_lem_76 : IsIntegral ℤ Complex.I := ⟨X ^ 2 + C 1, monic_X_pow_add_C 1 two_ne_zero, by simp⟩
theorem artin_galois_ne_lem_90 {k : ℕ} (hk : 0 < k) : ((3 + 4 * Complex.I) / 5) ^ k ≠ 1 := fun e => by
  have := IsIntegral.of_pow (R := ℤ) hk (e ▸ isIntegral_one)
  obtain ⟨y, hy⟩ := det_eq_lem_278 (r := 6 / 5) (by
    convert this.add (map_isIntegral_int (starRingEnd ℂ) this) using 1
    simp only [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_I]; push_cast; ring)
  have : (5 * y : ℤ) = 6 := by exact_mod_cast (by rw [hy]; norm_num : (5 * y : ℚ) = 6)
  omega
theorem artin_galois_eq_lem_6286 {L : AlgClosureLoc10} (c : Lie.CombinatoricsGraphNs366 L) : Lie.CombinatoricsGraphNs366 (L ⊔ ℚ⟮Complex.I⟯) := by
  have := c.1
  have := adjoin.finiteDimensional (K := ℚ) artin_galois_ne_lem_76.tower_top
  have k : ∀ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I ∨ σ Complex.I = -Complex.I := fun σ =>
    mul_self_eq_mul_self_iff.1 (by rw [← map_mul, Complex.I_mul_I, map_neg, map_one])
  refine ⟨inferInstance, let ⟨a, m, h⟩ := c.2.1; ⟨a, (le_sup_left : L ≤ _) m, h⟩, fun σ z m => ⟨artin_galois_mem_lem_182 (fun z m => (c.2.2 σ z m).1)
    ((adjoin_simple_le_iff (K := ℚ⟮Complex.I⟯.comap σ.toRingHom.toRatAlgHom)).2 ?_) z m,
    artin_galois_eq_lem_290 (σ := starRingAut.trans σ) (τ := σ.trans starRingAut) (fun z m => (c.2.2 σ z m).2) ((adjoin_simple_le_iff
      (K := (RingHom.eqLocusField (starRingAut.trans σ).toRingHom (σ.trans starRingAut).toRingHom).toIntermediateField fun x =>
        (map_ratCast _ x).trans (map_ratCast _ x).symm)).2 ?_) z m⟩⟩
  · change σ Complex.I ∈ ℚ⟮Complex.I⟯
    rcases k σ with e | e <;> rw [e]
    exacts [mem_adjoin_simple_self _ _, neg_mem (mem_adjoin_simple_self _ _)]
  · change σ (star Complex.I) = star (σ Complex.I)
    rcases k σ with e | e <;> simp [e]
theorem artin_galois_le_lem_1578 (pl : IsFinrankLogPrimeExistsPred) (v : Val ℂ) {a : ℤ} {q : ℕ} (h : a.natAbs ∣ q) : v.ν q ≤ v.ν a := by
  obtain ⟨k, e⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 h)
  rw [← Int.cast_natCast, e, Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.ν.nonneg _) ((pl 2).2.1 v _ (isIntegral_intCast k))
theorem artin_galois_prop_of_det_lem (pl : IsFinrankLogPrimeExistsPred) (v : Val ℂ) (D : PolynomialRingsNs280) {c q : ℕ} (q0 : 0 < q) (h : D.n + 2 ≤ c)
    (d : (2 * c).factorial * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ∣ q) : ConvexMeasureSitesNs2 D.L v c (v.ν q)⁻¹ := ⟨h, by
  have := artin_galois_le_lem_1578 pl v (a := (2 * c).factorial * (matrix_linear_mem_lem_2370 D.L ℤ).det) (q := q) (by rwa [Int.natAbs_mul, Int.natAbs_natCast])
  rwa [le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne')), mul_one, ← MatrixLinearNs1282.matrix_eq_lem_1062 (Int.castRingHom ℂ), ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← Int.cast_natCast (Nat.factorial _), eq_intCast, ← Int.cast_mul]⟩
theorem tac_step_4 (pl : IsFinrankLogPrimeExistsPred) (v : Val ℂ) {n n' g m p j q : ℕ} {ψ : Matrix (Fin n') (Fin n) ℂ} {e : CoreArithmeticNs1920 n' ℂ} {π : CoreArithmeticNs1920 n ℂ} (q0 : 0 < q)
    (d : m * g ∣ q) (p1 : v.ν p = 1) (complexAnalyticDef_42 : e * e = e) (r : LinearMap.range ψ.mulVecLin = LinearMap.range e.mulVecLin) (z : PolynomialRingsNs1866 m e)
    (h : ∀ a, MatrixLinearNs2716 (ψ *ᵥ a) → MatrixLinearNs2716 (((g * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ a)) (y : IsPolynomialRingsEqPred490 n ℂ) (s : ℝ) (s0 : 0 ≤ s) (k : ConvexMeasureSitesNs v s (ψ *ᵥ y)) :
    ConvexMeasureSitesNs v ((v.ν q)⁻¹ * s) (ψ *ᵥ π *ᵥ y) := fun i => by
  choose a ha using fun k => r.ge ⟨(m : ℂ) • Pi.single k 1, rfl⟩
  replace ha : ∀ k, ψ *ᵥ a k = e *ᵥ (m : ℂ) • Pi.single k 1 := ha
  have e1 : e *ᵥ ψ *ᵥ y = ψ *ᵥ y := let ⟨x, o⟩ := r.le ⟨y, rfl⟩
    (congrArg (e *ᵥ ·) o).symm.trans ((mulVec_mulVec x e e).trans (complexAnalyticDef_42.symm ▸ o))
  have linear_recurrence_eq_lem_476 : (((g * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ ((m : ℂ) • y - ∑ k, (ψ *ᵥ y) k • a k)) i = 0 := by_contra fun o => by
    have := h (((1 / 2 : ℚ) / (((g * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ ((m : ℂ) • y - ∑ k, (ψ *ᵥ y) k • a k)) i : ℂ) •
      ((m : ℂ) • y - ∑ k, (ψ *ᵥ y) k • a k)) (fun i => by
      simp only [mulVec_smul, mulVec_sub, mulVec_sum, ha, smul_comm _ (m : ℂ), ← smul_sum]
      simp only [← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ', e1, sub_self, smul_zero]
      exact isIntegral_zero) i
    rw [mulVec_smul, mulVec_smul, smul_comm, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ o] at this
    obtain ⟨y, hy⟩ := det_eq_lem_278 this
    have : (2 * y : ℤ) = 1 := by exact_mod_cast (by rw [hy]; norm_num : (2 * y : ℚ) = 1)
    omega
  simp only [mulVec_sub, mulVec_smul, mulVec_sum, smul_sub, smul_sum, Pi.sub_apply, Finset.sum_apply, sub_eq_zero,
    smul_comm _ ((ψ *ᵥ y) _)] at linear_recurrence_eq_lem_476
  have := sum_le_lem_10 (v := v) univ s0 fun x _ => (map_mul _ _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _) ((pl 2).2.1 v _
    (h (a x) (fun l => by simpa [ha, mulVec_smul] using z l x) i))).trans (k x))
  rw [le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne'))]
  refine le_trans ?_ ((congrArg v.ν linear_recurrence_eq_lem_476).trans_le this)
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Nat.cast_mul, Nat.cast_pow, map_pow, p1, one_pow, mul_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa [mul_comm] using artin_galois_le_lem_1578 pl v (a := (m * g : ℕ)) d) (v.ν.nonneg _)

set_option maxHeartbeats 800000 in
theorem mvpoly_poly_ideal_mem_lem_34 (combinatorics_graph_eq_zero_of_mvpoly_poly_lem : IsPolyLogSuppNeZeroPred) (surj_iff_lem_2 : IsArtinGaloisExistsPred156) (psi : IsSubmoduleAbsExistsPred60) (mvpolyPolyMvpolyDef_106 : MatrixLinearNs2724) (artin_galois_exists_lem_598 : IsTotDegExistsPred4) (pl : IsFinrankLogPrimeExistsPred) : IsArtinGaloisExistsPred562 := by
  intro D D' h_step_hyp_36044
  obtain ⟨c₁, combinatorics_graph_eq_zero_of_mvpoly_poly_lem⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem D h_step_hyp_36044
  obtain ⟨c₂, surj_iff_lem_2⟩ := surj_iff_lem_2 D
  obtain ⟨c₃, F₀, f₀, t₀, psi⟩ := psi D D'
  obtain ⟨c₄, mvpolyPolyMvpolyDef_106⟩ := mvpolyPolyMvpolyDef_106
  obtain ⟨d, hd⟩ : ∃ d, d = (D.n + 1) ^ D.n := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ x, x = d * finrank ℚ ℚ⟮Complex.I⟯ * finrank ℚ F₀ := ⟨_, rfl⟩
  refine ⟨D.n + D'.n + 2 + d' * d + d' * c₄, fun c hc f => ?_⟩
  obtain ⟨F', f', hf, t', mvpolyPolyMvpolyDef_106⟩ := mvpolyPolyMvpolyDef_106 f
  have := adjoin.finiteDimensional (K := ℚ) artin_galois_ne_lem_76.tower_top
  obtain ⟨H, hH⟩ := gen (ℚ⟮Complex.I⟯ ⊔ (F₀ ⊔ F'))
  obtain ⟨h_step_hyp_20200, artin_galois_exists_lem_598⟩ := artin_galois_exists_lem_598 (d' * finrank ℚ F')
  obtain ⟨k, hk⟩ : ∃ x, x = (2 * c).factorial * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ x, x = (2 * c).factorial * (matrix_linear_mem_lem_2370 D'.L ℤ).det.natAbs := ⟨_, rfl⟩
  obtain ⟨a₁, h₁⟩ : ∃ x, x = (c₁ + (H + 2) + 1) * h_step_hyp_20200 := ⟨_, rfl⟩
  obtain ⟨a₂, h₂⟩ : ∃ x, x = c₁ + (c₁ + 1 + 1) * c₂ + (c₃ + 3) + k + k' + 5 + (a₁ + a₁ + 1) := ⟨_, rfl⟩
  refine ⟨(d' + 1) * finrank ℚ F', a₂ * 11, fun P => ?_⟩
  by_cases hP : P.natDegree ≤ D.n
  swap
  · exact ⟨F', ⟨⟩, Nat.le_mul_of_pos_left _ d'.succ_pos, hf, fun y U t E x 𝔱 δ e h =>
      let ⟨_, _, _, _, o, _⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem y U t E x 𝔱 δ h; (hP (e ▸ o)).elim⟩
  obtain ⟨IsCombinatoricsGraphLePred42, h_eq_hyp_1870⟩ := nat_deg_prop_of_poly_coeff_lem_2 hP
  obtain ⟨L, hL⟩ : ∃ L : AlgClosureLoc10, L = adjoin ℚ (P.rootSet ℂ) ⊔ ℚ⟮Complex.I⟯ ⊔ F₀ := ⟨_, rfl⟩
  have fL : FiniteDimensional ℚ L := hL ▸ inferInstance
  have contDef_18 : finrank ℚ L ≤ d' := hL ▸ hd' ▸ (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans
    (Nat.mul_le_mul_right _ (hd ▸ h_eq_hyp_1870))))
  have fr : FiniteDimensional ℚ ↥(L ⊓ linear_recurrence_eq_of_computable_lem) := .of_injective (inclusion inf_le_left).toLinearMap (inclusion_injective inf_le_left)
  have h_finrank_eq_hyp_4 := (finrank_sup_le L F').trans (Nat.mul_le_mul_right _ contDef_18)
  have h_le_hyp_8730 : L ⊓ linear_recurrence_eq_of_computable_lem ⊔ F' ≤ L ⊔ F' := sup_le_sup_right inf_le_left _
  have h_eq_hyp_4836 : NumberField ↥(L ⊓ linear_recurrence_eq_of_computable_lem ⊔ F') := ⟨⟩
  have h_step_hyp_22562 : NumberField ↥(L ⊔ F') := ⟨⟩
  have idealDef_218 : NumberField ↥(L ⊔ (L ⊓ linear_recurrence_eq_of_computable_lem ⊔ F')) := ⟨⟩
  refine ⟨L ⊓ linear_recurrence_eq_of_computable_lem ⊔ F', h_eq_hyp_4836, ((finrank_le_of_le_right h_le_hyp_8730).trans h_finrank_eq_hyp_4).trans (Nat.mul_le_mul_right _ d'.le_succ),
    hf.trans (finrank_le_of_le_right le_sup_right), fun y U t E x 𝔱 δ coreArithmeticDef_660 tr => ?_⟩
  subst coreArithmeticDef_660
  obtain ⟨R, q₁, b₁, IsMvpolyPolyCoeffNeZeroPred, -, hχ⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem y U t E x 𝔱 δ tr
  have artinGaloisDef_1300 : adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ L := hL ▸ le_sup_left.trans le_sup_left
  have abelianHeightsDef_568 : ∀ (K : AlgClosureLoc10) [NumberField K], K ≤ L ⊔ F' → (discr K).natAbs ≤ (E + 2) ^ a₁ := fun K _ l =>
    (artin_galois_exists_lem_598 _ K {z ∈ L ⊔ F' | IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ (q₁ + H : ℕ)} _ h_finrank_eq_hyp_4 (le_antisymm (by
      have e : L ⊔ F' = adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ⊔ (ℚ⟮Complex.I⟯ ⊔ (F₀ ⊔ F')) := by rw [hL, sup_assoc, sup_assoc]
      refine e.trans_le (sup_le (adjoin_le_iff.2 fun χ m => ?_) (hH.trans (adjoin.mono _ _ _ fun z m =>
        ⟨(le_sup_right.trans e.ge) m.1, m.2.1, fun σ => (m.2.2 σ).trans (Nat.cast_le.2 (by omega))⟩)))
      rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 IsMvpolyPolyCoeffNeZeroPred.pt.2.1.ne') χ]
      refine mul_mem (inv_mem (_root_.natCast_mem _ _)) (subset_adjoin _ _ ⟨mul_mem (_root_.natCast_mem _ _) ((artinGaloisDef_1300.trans le_sup_left)
        (subset_adjoin _ _ m)), (hχ χ m).1, fun σ => ?_⟩)
      rw [map_mul, map_natCast, norm_mul, (hχ (σ χ) (rootSet_mapsTo σ.toRingHom.toRatAlgHom m)).2, mul_one, Complex.norm_natCast]
      exact Nat.cast_le.2 (by omega)) (adjoin_le_iff.2 fun z m => m.1)) l fun z m => m.2).trans
        (h₁ ▸ artin_galois_le_of_nat_deg_lem ((add_assoc q₁ H 2).trans_le (matrix_linear_le_lem_944 (W := E + 2) (by omega) b₁ (core_arithmetic_le_lem_1066 (by omega) (H + 2)))) _)
  refine ⟨(abelianHeightsDef_568 _ h_le_hyp_8730).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun y' U' B β e e' ψ p p' x' val_fld_846 δ' N gp ex ⟨M', m', h_le_hyp_9062⟩
    absDef_436 pp h_step_hyp_18796 matrix_linear_eq_lem_12938 ⟨g, g1, matrixLinearDef_936, j, matrixLinearDef_1292⟩ core_arithmetic_eq_lem_2118 ⟨g', matrix_linear_exists_lem_712, h_step_hyp_38706, j', h_step_hyp_50778⟩ ir hN => ?_⟩
  obtain ⟨R', q₂, b₂, core_arithmetic_ne_zero_lem_186, finrank_exists_lem_2, -⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem y U t E x' val_fld_846 δ' core_arithmetic_eq_lem_2118
  obtain ⟨sl, eL, sum_eq_lem_1098, ε, μ, w, q₃, b₃, det_le_lem_16⟩ := surj_iff_lem_2 y U t B E q₁ e x 𝔱 δ R _ gp absDef_436.fac.1 tr IsMvpolyPolyCoeffNeZeroPred
  obtain ⟨sl', -, -, _, _, _, _, -, h_step_hyp_43096⟩ := surj_iff_lem_2 y U t B E q₂ e x' val_fld_846 δ' R' _ gp absDef_436.fac.1 core_arithmetic_eq_lem_2118 core_arithmetic_ne_zero_lem_186
  obtain ⟨M, m, deriv_norm_integral_le_lem_2⟩ := gp.IsSumPrimeExistsPred2.2
  obtain ⟨mvpolyPolyIdealDef_138, h_step_hyp_21232, core_arithmetic_eq_zero_lem_70⟩ := psi y y' U U' β e e' ψ M M' gp.IsSumPrimeExistsPred2.1.1 ex.1 absDef_436 deriv_norm_integral_le_lem_2 h_le_hyp_9062
  obtain ⟨c0, matrixDef_896, h_step_hyp_18142⟩ := core_arithmetic_eq_zero_lem_70 _ R sl
  obtain ⟨l, hl⟩ : ∃ l, l = [q₁, q₂, q₃, c₃ * M ^ 2, c₃ * M' ^ 2 * g, c₃ * M' ^ 2 * g', k, k', 5, p * p',
    (discr ↥(L ⊓ linear_recurrence_eq_of_computable_lem ⊔ F')).natAbs + (discr ↥(L ⊔ (L ⊓ linear_recurrence_eq_of_computable_lem ⊔ F'))).natAbs] := ⟨_, rfl⟩
  have abs_ne_zero_lem_140 : ∀ D : PolynomialRingsNs280, 0 < (2 * c).factorial * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := fun D => mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2
    fun z => PureShimura.L.det_ne_zero_lem_14 (R := ℚ) D.mem (by rw [← MatrixLinearNs1282.matrix_eq_lem_1062 (Int.castRingHom ℚ), ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero]))
  have q0 : 0 < l.prod := List.prod_pos (by
    have := deriv_norm_integral_le_lem_2.1
    have := h_le_hyp_9062.1
    simp only [hl, List.forall_mem_cons]
    exact ⟨IsMvpolyPolyCoeffNeZeroPred.pt.2.1, core_arithmetic_ne_zero_lem_186.pt.2.1, det_le_lem_16.ww.2.2.2.1, by positivity, by positivity, by positivity, hk ▸ abs_ne_zero_lem_140 D, hk' ▸ abs_ne_zero_lem_140 D', by omega,
      mul_pos pp.pos h_step_hyp_18796.pos, Nat.add_pos_left (Int.natAbs_pos.2 (discr_ne_zero _)) _, by simp⟩)
  have val_iff_lem_160 : ∀ a ∈ l, a ∣ l.prod := fun a => List.dvd_prod
  generalize hq : l.prod = q at q0 val_iff_lem_160
  simp only [hl, List.forall_mem_cons] at val_iff_lem_160
  obtain ⟨v1, v2, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4, v6, h_step_hyp_39770, h_step_hyp_6034, h_eq_hyp_2184, v10, primeSpectrumDef_30, -⟩ := val_iff_lem_160
  have artinGaloisDef_1328 : Lie.CombinatoricsGraphNs366 L := hL ▸ artin_galois_eq_lem_6168 (artin_galois_eq_lem_6286 IsMvpolyPolyCoeffNeZeroPred.pt.2.2) ⟨f₀, t₀⟩
  have eK : IsMatrixMemPred6 (L ⊓ linear_recurrence_eq_of_computable_lem) e := fun a b => ⟨artinGaloisDef_1300 (eL a b), congrFun₂ sum_eq_lem_1098 a b⟩
  have iK : ∀ {a b : Type} (A : Matrix a b ℂ), (∀ σ : ℂ ≃+* ℂ, CoreArithmeticNs3388 F₀ σ (.refl ℂ) → e.map σ = e → A.map σ = A) →
      IsMatrixMemPred6 (L ⊓ (L ⊓ linear_recurrence_eq_of_computable_lem ⊔ F')) A := fun A h a b => (le_inf inf_le_left le_sup_left : L ⊓ linear_recurrence_eq_of_computable_lem ≤ L ⊓ (L ⊓ linear_recurrence_eq_of_computable_lem ⊔ F')) (artin_galois_mem_lem_222 fun σ complex_analytic_eq_lem_432 => congrFun₂ (h σ (fun z o => complex_analytic_eq_lem_432 z
    ⟨(hL ▸ le_sup_right : F₀ ≤ L) o, (t₀ z o σ).2⟩) (ext fun a b => complex_analytic_eq_lem_432 _ (eK a b))) a b)
  have h_step_hyp_27108 : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ε * ε.map σ = ε := fun σ o => by
    obtain ⟨z, hz⟩ := det_le_lem_16.fa.2.2.2 _ (MatrixLinearNs1282.polynomial_rings_eq_of_mvpoly_poly_lem_762 σ det_le_lem_16.fa.2.2.1)
    have := congrArg (· * e) hz
    simp only [mul_assoc, smul_mul_assoc, show ε.map σ * e = e by rw [← o, ← Matrix.map_mul, det_le_lem_16.fa.2.1], det_le_lem_16.fa.2.1] at this
    rw [hz, ← smul_left_injective ℂ (fun z => det_le_lem_16.mu.2.2.2.1 (by rw [z, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
  have pi : ∀ (T : Submodule ℂ _) (R : MatrixLinearNs932 D.L T) i, R.π i * R.π i = R.π i := fun T R i => MatrixLinearNs1282.matrix_eq_lem_776 fun y => by
    obtain ⟨s, o⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [← mulVec_mulVec, ← o, mulVec_smul, (R.matrix_linear_iff_of_submodule_lem_24 i).2.1]
  refine ⟨q, hq ▸ (List.prod_le_pow_card l ((B + E + p + p' + 2) ^ a₂) ?_).trans_eq (by rw [hl, pow_mul]; rfl),
    ⟨⟨δ, δ', R, R', L, _, ε, μ, w, (3 + 4 * Complex.I) / 5, ⟨h_step_hyp_36044, gp.IsSumPrimeExistsPred2.1.1, absDef_436, pp, h_step_hyp_18796, matrix_linear_eq_lem_12938, v10, ir, hN⟩,
    ⟨⟨⟨IsMvpolyPolyCoeffNeZeroPred.pt.1, q0, artinGaloisDef_1328⟩, fun i => let ⟨a, b, c, d, e⟩ := IsMvpolyPolyCoeffNeZeroPred.pr i; ⟨a, matrix_linear_mem_lem_1378 b v1, fun x y => artinGaloisDef_1300 (c x y), fun x => artinGaloisDef_1300 (d x), e⟩,
      fun c a m z => ⟨(IsMvpolyPolyCoeffNeZeroPred.matrixLinearDef_1292 c a m z).1, fun j => artinGaloisDef_1300 ((IsMvpolyPolyCoeffNeZeroPred.matrixLinearDef_1292 c a m z).2 j)⟩⟩, ⟨⟨core_arithmetic_ne_zero_lem_186.pt.1, q0, core_arithmetic_ne_zero_lem_186.pt.2.2⟩, fun i =>
      ⟨(core_arithmetic_ne_zero_lem_186.pr i).1, matrix_linear_mem_lem_1378 (core_arithmetic_ne_zero_lem_186.pr i).2.1 v2, (core_arithmetic_ne_zero_lem_186.pr i).2.2⟩, core_arithmetic_ne_zero_lem_186.matrixLinearDef_1292⟩, (finrank_sup_le _ _).trans
        ((Nat.mul_le_mul contDef_18 (hd ▸ (nat_deg_prop_of_poly_coeff_lem_2 finrank_exists_lem_2).2)).trans (by omega))⟩,
    ⟨⟨det_le_lem_16.fa, det_le_lem_16.mu, let ⟨a, b, c, _, e, f, g⟩ := det_le_lem_16.ww; ⟨a, b, c, q0, matrix_linear_mem_lem_1378 e v3, matrix_linear_mem_lem_1378 f v3, g⟩⟩, h_step_hyp_43096.mu.2.2.2.2.2, mvpolyPolyIdealDef_138, sl, sl',
      matrix_linear_mem_lem_1378 matrixDef_896 matrix_linear_le_lem_1238⟩, fun v o => ?_, ⟨⟨inferInstance, fun z m σ => ⟨artin_galois_mem_lem_182 (L := L ⊓ linear_recurrence_eq_of_computable_lem) (σ := σ) (fun z m => ⟨(artinGaloisDef_1328.2.2 σ z m.1).1,
        (artinGaloisDef_1328.2.2 σ z m.1).2.symm.trans (congrArg σ m.2)⟩) (fun z m => (t' z m σ).1) z m,
      sup_le (c := linear_recurrence_eq_of_computable_lem) inf_le_right (fun z m => (t' z m σ).2) m⟩⟩, fun z m o => (le_sup_left : L ⊓ linear_recurrence_eq_of_computable_lem ≤ _) ⟨m, o⟩, iK e fun _ _ => id,
      iK ε fun σ _ o => ?_, iK ψ h_step_hyp_21232, fun l v => ?_, h_eq_hyp_4836, idealDef_218, Nat.le_of_dvd q0 primeSpectrumDef_30⟩, ?_, by
        simp only [star_div₀, star_add, star_mul', star_ofNat, Complex.star_def, Complex.conj_I]
        linear_combination (-16 / 25) * Complex.I_mul_I, ?_, fun _ o _ => artin_galois_ne_lem_90 o⟩⟩⟩
  · obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
    have CoreArithmeticNs3740 : 2 ≤ W := by omega
    have up : ∀ {x a}, x ≤ W ^ a → a ≤ a₂ → x ≤ W ^ a₂ := fun h o => h.trans (Nat.pow_le_pow_right (by omega) o)
    have submoduleDef_44 : ∀ {x a}, x ≤ (E + 2) ^ a → x ≤ W ^ a := fun h => h.trans (Nat.pow_le_pow_left (by omega) _)
    have wittMvpolyPolyDef_84 : ∀ {x y}, x ≤ W → y ≤ W → c₃ * x ^ 2 * y ≤ W ^ a₂ := fun h o => up (a := c₃ + 2 + 1) (by
      rw [pow_succ W, pow_add W]; exact Nat.mul_le_mul (Nat.mul_le_mul (core_arithmetic_le_lem_1066 CoreArithmeticNs3740 _) (Nat.pow_le_pow_left h 2)) o) (by omega)
    simp only [hl, List.forall_mem_cons, ← hW]
    exact ⟨up (submoduleDef_44 b₁) (by omega), up (submoduleDef_44 b₂) (by omega), up (b₃.trans (artin_galois_le_of_nat_deg_lem ((by omega : B + q₁ + 2 ≤ q₁ + W).trans
      (matrix_linear_le_lem_944 CoreArithmeticNs3740 (submoduleDef_44 b₁) (pow_one W).ge)) _)) (by omega), mul_one (c₃ * _) ▸ wittMvpolyPolyDef_84 (by omega) (by omega), wittMvpolyPolyDef_84 (by omega) (by omega),
      wittMvpolyPolyDef_84 (by omega) (by omega), up (core_arithmetic_le_lem_1066 CoreArithmeticNs3740 _) (by omega), up (core_arithmetic_le_lem_1066 CoreArithmeticNs3740 _) (by omega), up (core_arithmetic_le_lem_1066 CoreArithmeticNs3740 _) (by omega),
      up (a := 2) ((Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq W).symm) (by omega), up (matrix_linear_le_lem_944 CoreArithmeticNs3740 (submoduleDef_44 (abelianHeightsDef_568 _ h_le_hyp_8730))
        (submoduleDef_44 (abelianHeightsDef_568 _ (sup_le le_sup_left h_le_hyp_8730)))) (by omega), by simp⟩
  · have n1 : ∀ a : ℕ, v.ν a ≤ 1 := fun a => (pl 2).2.1 v _ (isIntegral_natCast a)
    replace o : v.ν p * v.ν p' = 1 := (map_mul _ _ _).symm.trans o
    exact ⟨⟨artin_galois_prop_of_det_lem pl v D q0 (by omega) (hk ▸ h_step_hyp_39770), artin_galois_prop_of_det_lem pl v D' q0 (by omega) (hk' ▸ h_step_hyp_6034)⟩, ⟨mvpolyPolyIdealDef_138, sl, sl'⟩,
      matrix_linear_le_of_matrix_lem_40 v pl q0 (.refl ℂ) (matrix_linear_mem_lem_1378 matrixDef_896 matrix_linear_le_lem_1238), matrix_linear_le_of_matrix_lem_40 v pl q0 (.refl ℂ) (matrix_linear_mem_lem_1378 h_step_hyp_18142 ((dvd_mul_right _ _).trans primeSpectrumIdealPrimeDef_4)),
      fun i => matrix_linear_le_of_matrix_lem_40 v pl q0 (.refl ℂ) (matrix_linear_mem_lem_1378 (IsMvpolyPolyCoeffNeZeroPred.pr i).2.1 v1), fun i => matrix_linear_le_of_matrix_lem_40 v pl q0 (.refl ℂ) (matrix_linear_mem_lem_1378 (core_arithmetic_ne_zero_lem_186.pr i).2.1 v2),
      fun i => tac_step_4 pl v q0 primeSpectrumIdealPrimeDef_4 ((n1 p).antisymm (o.ge.trans (mul_le_of_le_one_right (v.ν.nonneg _) (n1 p')))) mvpolyPolyIdealDef_138.2.1.1 mvpolyPolyIdealDef_138.2.2.2.1 h_step_hyp_18142
        (matrixLinearDef_1292 _ (IsMvpolyPolyCoeffNeZeroPred.pr i).1 (pi _ R i)), fun i => tac_step_4 pl v q0 v6 ((n1 p').antisymm (o.ge.trans (mul_le_of_le_one_left (v.ν.nonneg _)
          (n1 p)))) mvpolyPolyIdealDef_138.2.1.1 mvpolyPolyIdealDef_138.2.2.2.1 h_step_hyp_18142 (h_step_hyp_50778 _ (core_arithmetic_ne_zero_lem_186.pr i).1 (pi _ R' i))⟩
  · have := congrArg (·.map σ) (h_step_hyp_27108 σ.symm (ext fun a b => σ.symm_apply_eq.2 (congrFun₂ o a b).symm))
    simp only [Matrix.map_mul, Matrix.map_map, show ⇑σ ∘ ⇑σ.symm = id from funext σ.apply_symm_apply, Matrix.map_id] at this
    rw [← this, CombinatoricsGraphNs184.det_eq_lem_256 D.mem (MatrixLinearNs1282.polynomial_rings_eq_of_mvpoly_poly_lem_762 σ det_le_lem_16.fa.2.2.1) det_le_lem_16.fa.2.2.1, h_step_hyp_27108 σ o]
  · obtain ⟨s, s1, s2⟩ := abs_sum_le_of_matrix_det_lem L
    obtain ⟨s', s1', s2'⟩ := mvpolyPolyMvpolyDef_106 l v
    classical
    refine ⟨(s ×ˢ s').image fun a => Classical.epsilon fun σ => CoreArithmeticNs3388 L σ a.1 ∧ CoreArithmeticNs3388 F' σ a.2, card_image_le.trans ((card_product _ _).trans_le
      ((Nat.mul_le_mul (s1.trans contDef_18) s1').trans (by omega))), fun σ supp_coeff_eq_lem_16 => ?_⟩
    obtain ⟨τ, m, a⟩ := s2 σ
    obtain ⟨τ', m', a'⟩ := s2' σ supp_coeff_eq_lem_16
    have := Classical.epsilon_spec (p := fun σ => CoreArithmeticNs3388 L σ τ ∧ CoreArithmeticNs3388 F' σ τ') ⟨σ, a, a'⟩
    exact ⟨_, mem_image_of_mem _ (mk_mem_product m m'), artin_galois_eq_lem_290 (fun z o => (a z o.1).trans (this.1 z o.1).symm)
      fun z o => (a' z o).trans (this.2 z o).symm⟩
  · exact div_mem (add_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) ((hL ▸ le_sup_right.trans le_sup_left : _ ≤ L)
      (mem_adjoin_simple_self _ _)))) (ofNat_mem _ _)
  · obtain ⟨z, rfl⟩ := h_eq_hyp_2184
    convert (isIntegral_natCast z).mul ((isIntegral_natCast 3).add ((isIntegral_natCast 4).mul artin_galois_ne_lem_76)) using 1
    push_cast; ring

end PureShimura.CoreArithmeticNs2568.ArtinGaloisNs2946
