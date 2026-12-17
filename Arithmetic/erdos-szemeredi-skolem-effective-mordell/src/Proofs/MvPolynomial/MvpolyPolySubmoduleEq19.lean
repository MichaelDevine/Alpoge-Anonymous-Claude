module
public import Proofs.MvPolynomial.MvpolyPolyDet
public import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

theorem aux_eq_lem_7862 (i : Fin 2) : aux_sym_3308 p (aux_sym_3836 i 0) = 1 / (p : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((0 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1 / p
  rw [Fin.val_zero, zero_add, pow_one, pow_two, div_mul_eq_div_div, div_self hp]

theorem aux_eq_lem_817 (i : Fin 2) : aux_sym_3308 p (aux_sym_3836 i 1) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((1 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1
  rw [Fin.val_one]
  exact div_self (pow_ne_zero _ hp)

theorem aux_mem_lem_818 (a b : ℕ) (i : Fin 2) (k : ℕ) :
    (X (aux_sym_3836 i 0) ^ k : AuxStruct4 (aux_sym_7328 p) aux_decl_560) ∈ submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) (auxDef_10857 a b) (k * (auxDef_10857 a b i / p)) := by
  have h := aux_mem_lem_1686 (AuxNs2845.aux_mem_lem_440 (p := p) (K := aux_sym_7328 p) (auxDef_10857 a b) (aux_sym_3836 i 0)) k
  rw [aux_eq_lem_7862, mul_one_div] at h
  exact h

theorem aux_mem_lem_1691 (a b : ℕ) (i : Fin 2) :
    (X (aux_sym_3836 i 1) : AuxStruct4 (aux_sym_7328 p) aux_decl_560) ∈ submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) (auxDef_10857 a b) (auxDef_10857 a b i) := by
  have h := AuxNs2845.aux_mem_lem_440 (p := p) (K := aux_sym_7328 p) (auxDef_10857 a b) (aux_sym_3836 i 1)
  rw [aux_eq_lem_817, mul_one] at h
  exact h

theorem aux_mem_lem_2519 {a b w : ℕ} {f : aux_sym_7579 p} (hf : f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w) :
    lo p f ∈ submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) (auxDef_10857 a b) ((w : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hw : Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) m = w := hf (mem_support_iff.1 hm)
  have hw' : ((m 0 * a + m 1 * b : ℕ) : ℝ) = w := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp [aux_sym_5167.AuxNs191.wt]
  have h_step_16576 : lo p (monomial m (f.coeff m)) = f.coeff m • (X (aux_sym_3836 0 0) ^ m 0 * X (aux_sym_3836 1 0) ^ m 1) := by
    rw [smul_eq_C_mul, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [lo]
  rw [h_step_16576]
  refine Submodule.smul_mem _ _ ?_
  have h := aux_mem_lem_745 (aux_mem_lem_818 p a b 0 (m 0)) (aux_mem_lem_818 p a b 1 (m 1))
  have e0 : auxDef_10857 a b 0 = (a : ℝ) := rfl
  have e1 : auxDef_10857 a b 1 = (b : ℝ) := rfl
  have hd : (w : ℝ) / p = (m 0 : ℝ) * (auxDef_10857 a b 0 / p) + (m 1 : ℝ) * (auxDef_10857 a b 1 / p) := by
    rw [← hw', e0, e1]
    push_cast
    ring
  rw [hd]
  exact h

theorem aux_mem_lem_2706 (a b : ℕ) : aux_sym_9454 p a b ∈ submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) (auxDef_10857 a b) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hx : ∀ i j : Fin 2, (X (aux_sym_3836 i 0) ^ p * X (aux_sym_3836 j 1) : AuxStruct4 (aux_sym_7328 p) aux_decl_560) ∈
      submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) (auxDef_10857 a b) (auxDef_10857 a b i + auxDef_10857 a b j) := by
    intro i j
    have h := aux_mem_lem_745 (aux_mem_lem_818 p a b i p) (aux_mem_lem_1691 p a b j)
    have hd : auxDef_10857 a b i + auxDef_10857 a b j = (p : ℝ) * (auxDef_10857 a b i / p) + auxDef_10857 a b j := by
      rw [mul_div_cancel₀ _ hp]
    rw [hd]
    exact h
  have e : ((a : ℝ) + b) = auxDef_10857 a b 1 + auxDef_10857 a b 0 := by
    show (a : ℝ) + b = b + a
    ring
  have e' : ((a : ℝ) + b) = auxDef_10857 a b 0 + auxDef_10857 a b 1 := rfl
  unfold aux_sym_9454
  refine Submodule.sub_mem _ ?_ ?_
  · rw [mul_assoc, C_mul', e]
    exact Submodule.smul_mem _ _ (hx 1 0)
  · rw [mul_assoc, C_mul', e']
    exact Submodule.smul_mem _ _ (hx 0 1)

theorem poly_eq_lem_47 (a b : ℕ) (f : aux_sym_7579 p) : aux_sym_240 p a b (Polynomial.C f) = lo p f := by
  show Polynomial.eval₂ (lo p).toRingHom (aux_sym_9454 p a b) (Polynomial.C f) = lo p f
  rw [Polynomial.eval₂_C]
  rfl

theorem aux_mem_lem_567 {a b E : ℕ} {Q : aux_sym_1448 p} (hQ : coeffDef_16 p a b E Q) :
    aux_sym_240 p a b Q ∈ submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) (auxDef_10857 a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show Polynomial.eval₂ (lo p).toRingHom (aux_sym_9454 p a b) Q ∈ _
  rw [Polynomial.eval₂_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : Q.coeff i = 0
  · rw [h0, map_zero, zero_mul]
    exact Submodule.zero_mem _
  · have hle : p * (a + b) * i ≤ E := by
      by_contra hlt
      exact h0 ((hQ i).2 (lt_of_not_ge hlt))
    have h1 := aux_mem_lem_745 (aux_mem_lem_2519 p (hQ i).1) (aux_mem_lem_1686 (aux_mem_lem_2706 p a b) i)
    have hd : (E : ℝ) / p = ((E - p * (a + b) * i : ℕ) : ℝ) / p + i * ((a : ℝ) + b) := by
      rw [Nat.cast_sub hle]
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h1

end

theorem of_mvpoly_ring_hom_lem_9 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro m hm
  rw [coeff_map] at hm
  exact h fun h0 => hm (by rw [h0, map_zero])

theorem mvpoly_lem_265 {R : Type} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem of_mvpoly_lem_365 (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (expand p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hmem : expand p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    rw [φ.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [expand_monomial, mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, h (mem_support_iff.1 hm), smul_eq_mul])
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem

private theorem of_mvpoly_lem_334 (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (mvpolyCoeffSumDef_31 p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hS : (expand p φ - φ ^ p).IsWeightedHomogeneous w (p * n) := by
    have h1 := of_mvpoly_lem_365 p h
    have h2 := h.pow p
    rw [smul_eq_mul] at h2
    have hmem : expand p φ - φ ^ p ∈ weightedHomogeneousSubmodule ℤ w (p * n) :=
      Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h2)
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem
  have hmem : mvpolyCoeffSumDef_31 p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    unfold mvpolyCoeffSumDef_31
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (hS (mem_support_iff.1 hm))
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem

section
variable (p : ℕ) [Fact p.Prime]

theorem coeff_mem_of_mvpoly_lem_13 (h_step_38021 : mvpolyPrimeCoeffDef_11) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Φ δ) :
    (wittMvpolyPrimeDef_39 p Φ).coeff 0 ∈ submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) (auxDef_10857 a b) ((δ : ℝ) / p) := by
  rw [h_step_38021 p Φ]
  exact aux_mem_lem_2519 p (of_mvpoly_ring_hom_lem_9 _ hΦ)

theorem coeff_mem_of_mvpoly_lem_5 (h_step_4389 : mvpolyPrimeCoeffDef_4) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : a ≤ δ) (hb : b ≤ δ)
    (hΦ : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Φ δ) :
    (wittMvpolyPrimeDef_39 p Φ).coeff 1 ∈ submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) (auxDef_10857 a b) (δ : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_step_10210 : (mvpolyDef_159 p Φ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) δ := of_mvpoly_ring_hom_lem_9 _ hΦ
  have h_step_12338 : ∀ i : Fin 2, aux_sym_5167.AuxNs191.wt a b i ≤ δ →
      lo p (pderiv i (mvpolyDef_159 p Φ)) ^ p * X (aux_sym_3836 i 1) ∈ submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) (auxDef_10857 a b) (δ : ℝ) := by
    intro i hi
    have h := aux_mem_lem_745 (aux_mem_lem_1686 (aux_mem_lem_2519 p (mvpoly_lem_265 h_step_10210 i)) p)
      (aux_mem_lem_1691 p a b i)
    have hwi : auxDef_10857 a b i = (aux_sym_5167.AuxNs191.wt a b i : ℝ) := by
      fin_cases i <;> rfl
    have hd : (δ : ℝ) = (p : ℝ) * (((δ - aux_sym_5167.AuxNs191.wt a b i : ℕ) : ℝ) / p) + auxDef_10857 a b i := by
      rw [mul_div_cancel₀ _ hp, hwi, Nat.cast_sub hi]
      ring
    rw [hd]
    exact h
  have hc : lo p (mvpolyDef_50 p Φ) ∈ submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) (auxDef_10857 a b) (δ : ℝ) := by
    have h := aux_mem_lem_2519 p (of_mvpoly_ring_hom_lem_9 (Int.castRingHom (aux_sym_7328 p)) (of_mvpoly_lem_334 p hΦ))
    have hd : (δ : ℝ) = ((p * δ : ℕ) : ℝ) / p := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  rw [h_step_4389 p Φ]
  exact Submodule.add_mem _ (Submodule.add_mem _ (h_step_12338 0 ha) (h_step_12338 1 hb)) hc

theorem poly_eq_of_mvpoly_zmod_lem (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ∃ v : aux_sym_7579 p, mvpolyPolyAlgHomDef_35 p a b l m Ψ = Polynomial.C (AuxNs4987 p l m Ψ ^ p) * Polynomial.X + Polynomial.C v := by
  haveI : CharP (aux_sym_7328 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_7328 p)).injective p
  haveI : CharP (aux_sym_7579 p) p := charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin 2) (aux_sym_7328 p)) p
  refine ⟨C (algebraMap (ZMod p) (aux_sym_7328 p) l) * (C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_50 p Ψ) -
    C (algebraMap (ZMod p) (aux_sym_7328 p) m) * (C (a : aux_sym_7328 p) * X 0 ^ p * mvpolyDef_50 p Ψ), ?_⟩
  have hc : ∀ c : ZMod p, (C (algebraMap (ZMod p) (aux_sym_7328 p) c) : aux_sym_7579 p) ^ p = C (algebraMap (ZMod p) (aux_sym_7328 p) c) := by
    intro c
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  have hfr : AuxNs4987 p l m Ψ ^ p = C (algebraMap (ZMod p) (aux_sym_7328 p) l) * pderiv 0 (mvpolyDef_159 p Ψ) ^ p +
      C (algebraMap (ZMod p) (aux_sym_7328 p) m) * pderiv 1 (mvpolyDef_159 p Ψ) ^ p := by
    unfold AuxNs4987
    rw [add_pow_char, mul_pow, mul_pow, hc, hc]
  rw [hfr]
  simp only [mvpolyPolyAlgHomDef_35, mvpolyPolyDef_21, mvpolyPolyDef_38, map_add, map_sub, map_mul, map_neg]
  ring

theorem aux_lem_25201 (i : Fin 2) : aux_sym_2528 p aux_decl_560 (aux_sym_7328 p) (X i) = X (aux_sym_3836 i 0) ^ p := by
  rw [aux_sym_2528, aeval_X]
  show (aux_sym_3790 p aux_decl_560 (aux_sym_7328 p) i).coeff 0 ^ p ^ 1 = X (aux_sym_3836 i 0) ^ p
  rw [pow_one]
  rfl

private theorem aux_eq_lem_13036 (i : Fin 2) : lo p (X i) = X (aux_sym_3836 i 0) := rename_X _ _

theorem finset_coeff_mem_of_mvpoly_lem (h_step_42293 : polyPrimeFinsetDef_3) (h_step_45847 : polyPrimeFinsetDef_8) (h_step_44091 : finsetSumDef_52) (h_step_23347 : mvpolyPrimeCoeffDef_3)
    (h_step_38021 : mvpolyPrimeCoeffDef_11) {a b δ ν T : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {Q : aux_sym_1448 p} (l m : ZMod p)
    (hΦ : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Φ δ) (hT : Q.natDegree ≤ T)
    (hr : IsRelPrime (AuxNs4987 p l m Φ) (mvpolyDef_159 p Φ)) (hI : polyFinsetSumDef_2 p a b (mvpolyDef_159 p Φ) (mvpolyPolyAlgHomDef_35 p a b l m Φ) (p * ν) Q) :
    ∃ A' : ℕ → AuxStruct4 (aux_sym_7328 p) aux_decl_560, lo p ((AuxNs4987 p l m Φ ^ p) ^ T) * aux_sym_240 p a b Q =
      ∑ j ∈ Finset.range (ν + 1), ((wittMvpolyPrimeDef_39 p Φ).coeff 0 ^ p) ^ (ν - j) * (wittMvpolyPrimeDef_39 p Φ).coeff 1 ^ j * A' j := by
  obtain ⟨v, aux_sym_6589⟩ := poly_eq_of_mvpoly_zmod_lem p a b l m Φ
  rw [aux_sym_6589] at hI
  obtain ⟨c, hc, -⟩ := h_step_42293 p a b 0 T 0 (AuxNs4987 p l m Φ ^ p) v Q hT
  have aux_sym_2075 := h_step_45847 p a b (p * ν) T (mvpolyDef_159 p Φ) (AuxNs4987 p l m Φ ^ p) v c Q (hr.pow_left) hI hT hc
  have hex : ∀ j, ∃ e : aux_sym_7579 p, j ≤ T → c j = mvpolyDef_159 p Φ ^ (p * ν - p * j) * e := by
    intro j
    by_cases hj : j ≤ T
    · obtain ⟨e, he⟩ := aux_sym_2075 j hj
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose e he using hex
  obtain ⟨hX, hY⟩ := h_step_23347 p a b δ Φ hΦ
  have hom : aux_sym_240 p a b (Polynomial.C (AuxNs4987 p l m Φ ^ p) * Polynomial.X + Polynomial.C v) =
      (C (algebraMap (ZMod p) (aux_sym_7328 p) l) * C (b : aux_sym_7328 p) * X (aux_sym_3836 1 0) ^ p -
          C (algebraMap (ZMod p) (aux_sym_7328 p) m) * C (a : aux_sym_7328 p) * X (aux_sym_3836 0 0) ^ p) * (wittMvpolyPrimeDef_39 p Φ).coeff 1 +
        (C (algebraMap (ZMod p) (aux_sym_7328 p) m) * C (δ : aux_sym_7328 p) * X (aux_sym_3836 0 1) -
          C (algebraMap (ZMod p) (aux_sym_7328 p) l) * C (δ : aux_sym_7328 p) * X (aux_sym_3836 1 1)) * (wittMvpolyPrimeDef_39 p Φ).coeff 0 ^ p := by
    rw [← aux_sym_6589, mvpolyPolyAlgHomDef_35, map_sub, map_mul, map_mul, hX, hY, poly_eq_lem_47, poly_eq_lem_47]
    simp only [lo, rename_C]
    ring
  obtain ⟨A', hA'⟩ := h_step_44091 (AuxStruct4 (aux_sym_7328 p) aux_decl_560) ((wittMvpolyPrimeDef_39 p Φ).coeff 0 ^ p) ((wittMvpolyPrimeDef_39 p Φ).coeff 1)
    (C (algebraMap (ZMod p) (aux_sym_7328 p) l) * C (b : aux_sym_7328 p) * X (aux_sym_3836 1 0) ^ p -
      C (algebraMap (ZMod p) (aux_sym_7328 p) m) * C (a : aux_sym_7328 p) * X (aux_sym_3836 0 0) ^ p)
    (C (algebraMap (ZMod p) (aux_sym_7328 p) m) * C (δ : aux_sym_7328 p) * X (aux_sym_3836 0 1) -
      C (algebraMap (ZMod p) (aux_sym_7328 p) l) * C (δ : aux_sym_7328 p) * X (aux_sym_3836 1 1)) ν T (fun j => lo p (e j))
  refine ⟨A', ?_⟩
  rw [← hA', ← poly_eq_lem_47 p a b ((AuxNs4987 p l m Φ ^ p) ^ T), ← map_mul (aux_sym_240 p a b), hc, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_step_23378 : j ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hcj : lo p (c j) = ((wittMvpolyPrimeDef_39 p Φ).coeff 0 ^ p) ^ (ν - j) * lo p (e j) := by
    rw [he j h_step_23378, map_mul, map_pow, ← h_step_38021 p Φ, ← pow_mul, mul_tsub]
  rw [map_mul, map_pow, poly_eq_lem_47, hom, hcj]

end

theorem aux_lem_22975 (h_step_51161 : mvpolyDef_132) (h_step_42293 : polyPrimeFinsetDef_3) (h_step_45847 : polyPrimeFinsetDef_8) (h_step_44091 : finsetSumDef_52) (h_step_1322 : auxDef_13564) (h_step_28751 : mvpolyZmodPrimeDef) (h_step_23347 : mvpolyPrimeCoeffDef_3) (h_step_38021 : mvpolyPrimeCoeffDef_11) (h_step_4389 : mvpolyPrimeCoeffDef_4) (h_step_10430 : primeFinsetSumDef_2) (h_step_19479 : primeDef_175) (h_step_46853 : mvpolyZmodPrimeDef_5) : mvpolyPolyZmodDef := by
  intro p _ a b δ ν E T Φ Q hΦ h_step_52168 hν h_step_44316 hT h_step_44532 hiso hind i
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_step_39298 : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have ha := hΦ.pos
  have hab := hΦ.le
  have h_step_34892 := hΦ.aux_sym_7269
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, hw₁, hw₂, hr₁, hd₁, hG₁, hr₂, hd₂, hG₂, hr₁₂⟩ :=
    h_step_28751 p a b δ Φ hΦ h_step_52168 h_step_39298
  obtain ⟨A₁, h₁⟩ := finset_coeff_mem_of_mvpoly_lem p h_step_42293 h_step_45847 h_step_44091 h_step_23347 h_step_38021 l₁ m₁ hΦ.iso hT hr₁ (hind l₁ m₁ hr₁ hd₁)
  obtain ⟨A₂, h₂⟩ := finset_coeff_mem_of_mvpoly_lem p h_step_42293 h_step_45847 h_step_44091 h_step_23347 h_step_38021 l₂ m₂ hΦ.iso hT hr₂ (hind l₂ m₂ hr₂ hd₂)
  have hwi : 1 ≤ aux_sym_5167.AuxNs191.wt a b i := by
    fin_cases i
    · show 1 ≤ a
      omega
    · show 1 ≤ b
      omega
  have hf₁ := (hG₁.pow p).pow T
  have hf₂ := (hG₂.pow p).pow T
  have hlt : T • p • w₁ + T • p • w₂ < aux_sym_5167.AuxNs191.wt a b i * (p * (2 * δ * T)) + a + b := by
    simp only [smul_eq_mul]
    have e1 : T * (p * w₁) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₁.le)
    have e2 : T * (p * w₂) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₂.le)
    have aux_sym_7858 : p * (2 * δ * T) ≤ aux_sym_5167.AuxNs191.wt a b i * (p * (2 * δ * T)) := Nat.le_mul_of_pos_left _ hwi
    have aux_sym_755 : p * (2 * δ * T) = T * (p * δ) + T * (p * δ) := by ring
    omega
  obtain ⟨A, B, hAB⟩ := h_step_1322 p a b _ _ (p * (2 * δ * T)) _ _ i ha (by omega) hΦ.aux_sym_1175 hf₁ hf₂
    hr₁₂.pow_left.pow_left.pow_right.pow_right hlt
  have hF : aux_sym_2528 p aux_decl_560 (aux_sym_7328 p) (X i) ^ (2 * δ * T) * aux_sym_240 p a b Q = ∑ j ∈ Finset.range (ν + 1),
      ((wittMvpolyPrimeDef_39 p Φ).coeff 0 ^ (p * (ν - j)) * (wittMvpolyPrimeDef_39 p Φ).coeff 1 ^ j) * (lo p A * A₁ j + lo p B * A₂ j) := by
    rw [aux_lem_25201, ← pow_mul, ← aux_eq_lem_13036 p i, ← map_pow, hAB, map_add, map_mul, map_mul, add_mul, mul_assoc,
      mul_assoc, h₁, h₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul]
    ring
  have h_step_6692 := coeff_mem_of_mvpoly_lem_13 p h_step_38021 hΦ.iso
  have h_step_7447 := coeff_mem_of_mvpoly_lem_5 p h_step_4389 (by omega : a ≤ δ) (by omega : b ≤ δ) hΦ.iso
  have h_step_55963 : aux_sym_2528 p aux_decl_560 (aux_sym_7328 p) (X i) ^ (2 * δ * T) * aux_sym_240 p a b Q ∈
      submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) (auxDef_10857 a b) (((2 * δ * T : ℕ) : ℝ) * auxDef_10857 a b i + (E : ℝ) / p) := by
    refine aux_mem_lem_745 ?_ (aux_mem_lem_567 p hiso)
    rw [aux_lem_25201, ← pow_mul]
    have h := aux_mem_lem_818 p a b i (p * (2 * δ * T))
    have hd : ((2 * δ * T : ℕ) : ℝ) * auxDef_10857 a b i = ((p * (2 * δ * T) : ℕ) : ℝ) * (auxDef_10857 a b i / p) := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  have hG : ∀ j, (wittMvpolyPrimeDef_39 p Φ).coeff 0 ^ (p * (ν - j)) * (wittMvpolyPrimeDef_39 p Φ).coeff 1 ^ j ∈
      submoduleDef_85 p aux_decl_560 (aux_sym_7328 p) (auxDef_10857 a b) (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) :=
    fun j => aux_mem_lem_745 (aux_mem_lem_1686 h_step_6692 _) (aux_mem_lem_1686 h_step_7447 _)
  obtain ⟨A', h_step_18283, hA'⟩ := h_step_10430 p (auxDef_10857 a b) ν _
    (fun j => (wittMvpolyPrimeDef_39 p Φ).coeff 0 ^ (p * (ν - j)) * (wittMvpolyPrimeDef_39 p Φ).coeff 1 ^ j)
    (fun j => lo p A * A₁ j + lo p B * A₂ j) (((2 * δ * T : ℕ) : ℝ) * auxDef_10857 a b i + (E : ℝ) / p)
    (fun j => ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) h_step_55963 hG hF
  refine ⟨2 * δ * T, A', h_step_44532, fun j => ?_, hA'⟩
  refine AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) ?_ (h_step_18283 j)
  show ((2 * δ * T : ℕ) : ℝ) * auxDef_10857 a b i + (E : ℝ) / p - (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) ≤
    (E : ℝ) / p + auxDef_10857 a b i * ((2 * δ * T : ℕ) : ℝ) - δ * ν
  have h1 : ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) = ((ν - j : ℕ) : ℝ) * δ := by
    rw [Nat.cast_mul]
    field_simp
    try ring
  have h2 : (ν : ℝ) ≤ ((ν - j : ℕ) : ℝ) + j := by exact_mod_cast (by omega : ν ≤ ν - j + j)
  have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)
  rw [h1]
  nlinarith [h4]

end aux_sym_5167.AuxNs191.aux_sym_9507
