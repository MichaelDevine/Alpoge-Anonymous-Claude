module
public import Proofs.NumberField.NumberFieldMvpolyAlgHom19
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq26
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial DerivationMvpolyNs26 IntermediateFieldDerivationNs55 aux_sym_5167.V.AuxNs1561

namespace DerivationMvpolyNs36

section aux_sym_2694
variable {t : ℕ}

theorem aux_mem_lem_22 {L : Type} [Field L] (O : ValuationSubring L) {a : L} {n : ℕ} (hn : n ≠ 0)
    (h : a ^ n ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hn] at h

theorem aux_eq_lem_16157 {L : Type} [Field L] (w : Fin t → Lˣ) (n : ℕ) : aux_sym_313 (w ^ n) = fun l => aux_sym_313 w l ^ n :=
  aux_eq_lem_15120 (by simp) (fun i => by simp) fun i => by simp [inv_pow]

theorem aux_eq_lem_13818 {L : Type} [Field L] {c : L} (hc : c ≠ 0) (x : Fin (t + t + 1) → L) (hx : x 0 = 1)
    (l : Fin (t + t + 1)) : (c • x) l / (c • x) 0 = x l := by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hx, mul_one, mul_div_cancel_left₀ _ hc]

end aux_sym_2694

section divisor

def mvpolyDef_29 : MvPolynomial (Fin (1 + 1 + 1)) ℚ := X (auxDef_7169 0) + X (auxDef_7666 0) - C 3 * X 0

theorem aux_lem_3540 : mvpolyDef_29.IsHomogeneous 1 :=
  ((isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)).sub (isHomogeneous_C_mul_X _ _)

private theorem list_le_of_derivation_alg_hom_lem {K : Type} [Field K] [Algebra ℚ K] (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (D : Derivation ℚ K K) (f : K) (c₀ c₁ c₂ : ℚ)
    (h : algebraMap ℚ K c₀ * f + algebraMap ℚ K c₁ * D f + algebraMap ℚ K c₂ * D (D f) = 1) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n D).foldr (fun D g => D g) f) := by
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  have h_step_12338 : ∀ (c : ℚ) (g : K), O.valuation g < 1 → O.valuation (algebraMap ℚ K c * g) < 1 := fun c g hg => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))) hg
  have h0 := h_step_12338 c₀ f (aux_sym_8036 0)
  have h1 := h_step_12338 c₁ (D f) (aux_sym_8036 1)
  have h2 := h_step_12338 c₂ (D (D f)) (aux_sym_8036 2)
  have hlt := O.valuation.map_add_lt (O.valuation.map_add_lt h0 h1) h2
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem aux_lem_5379 (O : ValuationSubring (mvpolyLocalizationDef_6 1)) (hO : ∀ c : ℚ, algebraMap ℚ (mvpolyLocalizationDef_6 1) c ∈ O)
    {b : Fin (1 + 1 + 1)} (hb : b = 0 ∨ b = auxDef_7169 0 ∨ b = auxDef_7666 0) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n (derivationDef_11 1 0)).foldr (fun D g => D g)
      (aeval (fun l => auxDef_13871 1 l / auxDef_13871 1 b) mvpolyDef_29)) := by
  set P := (auxDef_2379 1 0 : mvpolyLocalizationDef_6 1)
  have hP0 : P ≠ 0 := (auxDef_2379 1 0).ne_zero
  have hP : derivationDef_11 1 0 P = P := aux_eq_lem_9300 0
  have hQ : derivationDef_11 1 0 P⁻¹ = -P⁻¹ := aux_eq_lem_1771 0
  have h3 : derivationDef_11 1 0 (3 : mvpolyLocalizationDef_6 1) = 0 := by
    simpa using (derivationDef_11 1 0).map_natCast 3
  have hf : aeval (fun l => auxDef_13871 1 l / auxDef_13871 1 b) mvpolyDef_29 =
      P / auxDef_13871 1 b + P⁻¹ / auxDef_13871 1 b - 3 * (1 / auxDef_13871 1 b) := by
    simp only [mvpolyDef_29, map_add, map_sub, map_mul, aeval_X, aeval_C, map_ofNat, auxDef_13871,
      aux_eq_lem_3031, aux_eq_lem_13162, aux_eq_lem_9670]
    rfl
  rcases hb with rfl | rfl | rfl
  · have hf' : aeval (fun l => auxDef_13871 1 l / auxDef_13871 1 0) mvpolyDef_29 = P + P⁻¹ - 3 := by
      rw [hf, show auxDef_13871 1 0 = 1 from aux_eq_lem_9670 _]
      ring
    rw [hf']
    refine list_le_of_derivation_alg_hom_lem O hO _ _ (-1 / 3) 0 (1 / 3) ?_
    simp only [map_add, map_sub, map_neg, hP, hQ, h3, map_div₀, map_one, map_zero, map_ofNat]
    ring
  · have hf' : aeval (fun l => auxDef_13871 1 l / auxDef_13871 1 (auxDef_7169 0)) mvpolyDef_29 =
        1 + P⁻¹ * P⁻¹ - 3 * P⁻¹ := by
      rw [hf, show auxDef_13871 1 (auxDef_7169 0) = P from aux_eq_lem_3031 _ _, div_self hP0]
      ring
    rw [hf']
    refine list_le_of_derivation_alg_hom_lem O hO _ _ 1 (3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hQ, h3, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring
  · have hf' : aeval (fun l => auxDef_13871 1 l / auxDef_13871 1 (auxDef_7666 0)) mvpolyDef_29 =
        P * P + 1 - 3 * P := by
      rw [hf, show auxDef_13871 1 (auxDef_7666 0) = P⁻¹ from aux_eq_lem_13162 _ _, div_self (inv_ne_zero hP0)]
      field_simp
    rw [hf']
    refine list_le_of_derivation_alg_hom_lem O hO _ _ 1 (-3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hP, h3, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring

theorem aux_lem_15535 : (aux_sym_4531 ℚ 1).derivationMvpolyAlgHomDef_4 0 (auxDef_13871 1) (fun _ : Unit => mvpolyDef_29) := by
  intro O b hO _ _
  have hb : b = 0 ∨ b = auxDef_7169 0 ∨ b = auxDef_7666 0 := by
    rcases aux_sym_3886 b with h | ⟨a, h⟩ | ⟨a, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [h, Fin.fin_one_eq_zero a]))
    · exact Or.inr (Or.inr (by rw [h, Fin.fin_one_eq_zero a]))
  obtain ⟨n, hn⟩ := aux_lem_5379 O hO hb
  exact ⟨(), List.replicate n (derivationDef_11 1 0), fun D hD a' =>
    (List.eq_of_mem_replicate hD) ▸ alg_hom_mem_lem_57 0 a', hn⟩

def aux_sym_577 : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1

theorem aux_lem_25974 : Irreducible aux_sym_577 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
  · have h : aux_sym_577.natDegree = 2 := by unfold aux_sym_577; compute_degree!
    rw [h]
    decide
  · have h : x ^ 2 - 3 * x + 1 = 0 := by simpa [aux_sym_577] using hx
    have hsq : IsSquare (5 : ℚ) := ⟨2 * x - 3, by linear_combination (-4) * h⟩
    have h5 : IsSquare (5 : ℤ) := by simpa using (Rat.isSquare_iff.1 hsq).1
    obtain ⟨r, hr⟩ := h5
    have h1 : r ≤ 2 := by nlinarith
    have h2 : -2 ≤ r := by nlinarith
    interval_cases r <;> norm_num at hr

instance : Fact (Irreducible aux_sym_577) := ⟨aux_lem_25974⟩

theorem aux_eq_lem_12929 : AdjoinRoot.root aux_sym_577 * (3 - AdjoinRoot.root aux_sym_577) = 1 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of aux_sym_577) (AdjoinRoot.root aux_sym_577)
      (Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1) = 0 := AdjoinRoot.eval₂_root aux_sym_577
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one] at h
  rw [map_ofNat] at h
  linear_combination -h

def auxDef_10369 : (AdjoinRoot aux_sym_577)ˣ := Units.mkOfMulEqOne _ _ aux_eq_lem_12929

def auxDef_9607 : Fin (1 + 1 + 1) → AdjoinRoot aux_sym_577 := aux_sym_313 fun _ => auxDef_10369

theorem aux_eq_lem_9104 : auxDef_9607 0 = 1 := aux_eq_lem_9670 _

theorem aux_eq_lem_12183 : auxDef_9607 (auxDef_7169 0) = AdjoinRoot.root aux_sym_577 := aux_eq_lem_3031 _ _

theorem aux_eq_lem_350 : auxDef_9607 (auxDef_7666 0) = 3 - AdjoinRoot.root aux_sym_577 := by
  rw [auxDef_9607, aux_eq_lem_13162]
  exact inv_eq_of_mul_eq_one_right aux_eq_lem_12929

def aux_sym_45 (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) : MvPolynomial (Fin (1 + 1 + 1)) ℚ :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X 0 ^ (p.totalDegree - d) * homogeneousComponent d p

theorem aux_sym_301 (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) :
    (aux_sym_45 p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have h := ((isHomogeneous_X ℚ (0 : Fin (1 + 1 + 1))).pow (p.totalDegree - d)).mul
    (homogeneousComponent_isHomogeneous d p)
  rwa [one_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))] at h

theorem aeval_eq_lem_106 {L : Type} [CommRing L] [Algebra ℚ L] {x : Fin (1 + 1 + 1) → L} (hx : x 0 = 1)
    (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) : aeval x (aux_sym_45 p) = aeval x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [aux_sym_45, map_sum, map_mul, map_pow, aeval_X, hx, one_pow, one_mul]

theorem aeval_eq_zero_of_mvpoly_lem_8 {p : MvPolynomial (Fin (1 + 1 + 1)) ℚ} (hp : aeval (auxDef_13871 1) p = 0) :
    aeval auxDef_9607 p = 0 := by
  have h : aeval (auxDef_13871 1) (aux_sym_45 p) = 0 := by
    rw [aeval_eq_lem_106 (x := auxDef_13871 1) (aux_eq_lem_9670 _), hp]
  rw [← aeval_eq_lem_106 (x := auxDef_9607) aux_eq_lem_9104]
  exact aeval_eq_zero_of_mvpoly_lem_37 (aux_sym_301 p) h _

theorem aeval_eq_zero_lem_4 : aeval auxDef_9607 mvpolyDef_29 = 0 := by
  simp only [mvpolyDef_29, map_add, map_sub, map_mul, aeval_X, aeval_C, map_ofNat, aux_eq_lem_9104,
    aux_eq_lem_12183, aux_eq_lem_350]
  ring

abbrev mvpolyIdealRingHomDef_29 : Ideal (MvPolynomial (Fin (1 + 1 + 1)) ℚ) :=
  RingHom.ker (aeval (R := ℚ) (auxDef_13871 1)) ⊔ Ideal.span {mvpolyDef_29}

theorem ring_hom_aeval_le_lem_2 : mvpolyIdealRingHomDef_29 ≤ RingHom.ker (aeval (R := ℚ) auxDef_9607) :=
  sup_le (fun _ hp => RingHom.mem_ker.2 (aeval_eq_zero_of_mvpoly_lem_8 (RingHom.mem_ker.1 hp)))
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 (RingHom.mem_ker.2 aeval_eq_zero_lem_4)))

def polyDef_152 (l : Fin (1 + 1 + 1)) : Polynomial ℚ :=
  if l = auxDef_7169 0 then Polynomial.X else if l = auxDef_7666 0 then 3 - Polynomial.X else 1

theorem ring_hom_aeval_le_lem_3 : RingHom.ker (aeval (R := ℚ) auxDef_9607) ≤ mvpolyIdealRingHomDef_29 := by
  intro p hp
  rw [RingHom.mem_ker] at hp
  let σ : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin (1 + 1 + 1)) ℚ := Polynomial.aeval (X (auxDef_7169 0))
  let m := Ideal.Quotient.mk mvpolyIdealRingHomDef_29
  have aux_sym_5181 : ∀ q, aeval (auxDef_13871 1) q = 0 → m q = 0 := fun q hq =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (RingHom.mem_ker.2 hq))
  have hg0 : auxDef_13871 1 0 = 1 := aux_eq_lem_9670 _
  have hgu : auxDef_13871 1 (auxDef_7169 0) = auxDef_2379 1 0 := aux_eq_lem_3031 _ _
  have h_step_13826 : auxDef_13871 1 (auxDef_7666 0) = (auxDef_2379 1 0 : mvpolyLocalizationDef_6 1)⁻¹ := aux_eq_lem_13162 _ _
  have h0 : m (X 0) = 1 := by
    have := aux_sym_5181 (X 0 - 1) (by simp [hg0])
    rwa [map_sub, map_one, sub_eq_zero] at this
  have huv : m (X (auxDef_7169 0)) * m (X (auxDef_7666 0)) = 1 := by
    have := aux_sym_5181 (X (auxDef_7169 0) * X (auxDef_7666 0) - 1) (by simp [hgu, h_step_13826, (auxDef_2379 1 0).ne_zero])
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
  have hs : m (X (auxDef_7169 0)) + m (X (auxDef_7666 0)) - 3 * m (X 0) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span rfl) : mvpolyDef_29 ∈ mvpolyIdealRingHomDef_29)
    rwa [mvpolyDef_29, show (C 3 : MvPolynomial (Fin (1 + 1 + 1)) ℚ) = 3 from map_ofNat C 3, map_sub, map_add,
      map_mul, map_ofNat] at this
  have aux_sym_9549 : (Ideal.Quotient.mkₐ ℚ mvpolyIdealRingHomDef_29).comp (σ.comp (aeval polyDef_152)) = Ideal.Quotient.mkₐ ℚ mvpolyIdealRingHomDef_29 := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hvu : auxDef_7666 (0 : Fin 1) ≠ auxDef_7169 0 := by decide
    rcases aux_sym_3886 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [AlgHom.comp_apply, aeval_X, polyDef_152, if_neg (aux_ne_zero_lem_1049 0).symm,
        if_neg (aux_ne_zero_lem_86 0).symm, map_one, Ideal.Quotient.mkₐ_eq_mk]
      exact h0.symm
    · obtain rfl := Fin.fin_one_eq_zero i
      simp [σ, polyDef_152]
    · obtain rfl := Fin.fin_one_eq_zero i
      have hc : polyDef_152 (auxDef_7666 0) = 3 - Polynomial.X := by simp [polyDef_152, hvu]
      simp only [AlgHom.comp_apply, aeval_X, hc, Ideal.Quotient.mkₐ_eq_mk, σ, map_sub, map_ofNat, Polynomial.aeval_X]
      linear_combination -hs - 3 * h0
  have hp' : m p = m (σ (aeval polyDef_152 p)) := by
    have := congrArg (fun f => f p) aux_sym_9549
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using this.symm
  have hσ : ∀ q, aeval auxDef_9607 (σ q) = AdjoinRoot.mk aux_sym_577 q := fun q => by
    change aeval auxDef_9607 (Polynomial.aeval (X (auxDef_7169 0)) q) = _
    rw [← Polynomial.aeval_algHom_apply, aeval_X, aux_eq_lem_12183]
    exact AdjoinRoot.aeval_eq q
  have hdiff : aeval auxDef_9607 (p - σ (aeval polyDef_152 p)) = 0 :=
    RingHom.mem_ker.1 (ring_hom_aeval_le_lem_2 (Ideal.Quotient.eq.1 hp'))
  rw [map_sub, hp, zero_sub, neg_eq_zero, hσ, AdjoinRoot.mk_eq_zero] at hdiff
  obtain ⟨r, hr⟩ := hdiff
  have hq : m (σ aux_sym_577) = 0 := by
    simp only [aux_sym_577, σ, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat,
      map_one]
    linear_combination m (X (auxDef_7169 0)) * hs - huv + 3 * m (X (auxDef_7169 0)) * h0
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  rw [hp', hr, map_mul, map_mul, hq, zero_mul]

theorem aux_lem_13782 : (aux_sym_4531 ℚ 1).AuxNs143 (auxDef_13871 1) mvpolyDef_29 := by
  intro b hb _
  obtain rfl := aux_iff_lem_831.1 hb
  have hξ : (fun l => auxDef_13871 1 l / auxDef_13871 1 0) = auxDef_13871 1 := by
    funext l
    rw [show auxDef_13871 1 0 = 1 from aux_eq_lem_9670 _, div_one]
  rw [hξ]
  change mvpolyIdealRingHomDef_29.IsRadical
  rw [le_antisymm ring_hom_aeval_le_lem_2 ring_hom_aeval_le_lem_3]
  exact (RingHom.ker_isPrime _).isRadical

end divisor

end DerivationMvpolyNs36

open DerivationMvpolyNs36 in
theorem aux_lem_7038 (k : Type) [Field k] (t : ℕ) (G : (aux_sym_4531 k t).AuxNs4382)
    (hG : ∀ (L : Type) [Field L] [Algebra k L], ∃ e : G.AuxStruct13 L ≃+ Additive (Fin t → Lˣ),
      ∀ P w, e P = .ofMul w ↔ P.AuxNs346 (aux_sym_313 w)) : G.auxDef_120 := by
  refine ⟨∅, fun L _ _ O _ n P x y hn hx hy ⟨o, ho, _, h_step_33697⟩ => ?_⟩
  obtain rfl := aux_iff_lem_831.1 ho
  obtain ⟨e, he⟩ := hG L
  have hP : P.AuxNs346 (aux_sym_313 (Additive.toMul (e P))) := (he P _).1 rfl
  have h_step_38524 : (n • P).AuxNs346 (aux_sym_313 (Additive.toMul (e P) ^ n)) :=
    (he _ _).1 (by rw [map_nsmul, ofMul_pow, ofMul_toMul])
  obtain ⟨c, hc, rfl⟩ := hP.aux_lem_11091 hx
  obtain ⟨d, hd, rfl⟩ := h_step_38524.aux_lem_11091 hy
  refine ⟨0, aux_iff_lem_831.2 rfl, by simpa using hc, fun l => ?_⟩
  have hl := h_step_33697 l
  rw [aux_eq_lem_13818 hd _ (aux_eq_lem_9670 _), aux_eq_lem_16157] at hl
  rw [aux_eq_lem_13818 hc _ (aux_eq_lem_9670 _)]
  exact aux_mem_lem_22 O hn hl

open DerivationMvpolyNs36 in
theorem aux_exists_lem_251 : ∃ ξ : Fin (1 + 1 + 1) → mvpolyLocalizationDef_6 1, (aux_sym_4531 ℚ 1).intermediateFieldMvpolyAevalDef 0 ξ ∧
    mvpolyDef_29.IsHomogeneous 1 ∧ (aux_sym_4531 ℚ 1).AuxNs143 ξ mvpolyDef_29 ∧
    (aux_sym_4531 ℚ 1).derivationMvpolyAlgHomDef_4 0 ξ (fun _ : Unit => mvpolyDef_29) :=
  ⟨auxDef_13871 1, aux_lem_33333 1, aux_lem_3540, aux_lem_13782, aux_lem_15535⟩

end AuxNs3019.AuxNs3294
