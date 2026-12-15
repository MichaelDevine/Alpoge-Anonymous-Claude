module
public import Proofs.AbelianHeights.CorollariesPrimeStruct88
public import Proofs.ZetaLSeries.CorollariesZetaLseriesEq
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq
public import Proofs.AbelianHeights.CorollariesTransferMatrixLinear378
public import Proofs.AbelianHeights.CorollariesComplexAnalyticEqPart3
public import Proofs.PolynomialRings.CorollariesPolynomialRingsMemPart2

@[expose] public section

namespace Corollaries

open WeierstrassCurve PeriodPair Filter Topology


private lemma abelian_heights_eq_of_lin_indep_coprime_lem (α β t : ℂ) (hind : LinearIndependent ℝ ![α, β]) (p a b : ℤ)
    (hp : p ≠ 0) (matrix_linear_exists_lem_288 : (p : ℂ) * t = a * α + b * β) (hb : IsCoprime b p) :
    ∃ γ : ℂ, LinearIndependent ℝ ![α, γ] ∧ ∀ z : ℂ,
      (∃ m n : ℤ, (m : ℂ) * α + n * γ = z) ↔
        ∃ j m n : ℤ, (m : ℂ) * α + n * β = z - j * t := by
  obtain ⟨u, v, huv⟩ := hb
  have huv' : (u : ℂ) * b + v * p = 1 := by exact_mod_cast huv
  refine ⟨u * t + v * β, ?_, fun z => ⟨?_, ?_⟩⟩
  · rw [LinearIndependent.pair_iff] at hind ⊢
    intro s r hsr
    simp only [Complex.real_smul] at hsr
    have h2 : (((p * s + r * u * a : ℝ)) : ℂ) * α + ((r : ℝ) : ℂ) * β = 0 := by
      have : (p : ℂ) * ((s : ℂ) * α + (r : ℂ) * (u * t + v * β)) = 0 := by rw [hsr, mul_zero]
      push_cast
      linear_combination this + (-(r : ℂ) * u) * matrix_linear_exists_lem_288 + (-(r : ℂ) * β) * huv'
    have h3 := hind _ _ (by simpa only [Complex.real_smul] using h2)
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    obtain ⟨h4, h5⟩ := h3
    subst h5
    refine ⟨?_, rfl⟩
    simpa [hp'] using h4
  · rintro ⟨m, n, h⟩
    exact ⟨n * u, m, n * v, by push_cast; linear_combination h⟩
  · rintro ⟨j, m, n, h⟩
    refine ⟨m - n * u * a + j * a * v, n * p + j * b, ?_⟩
    push_cast
    linear_combination h + (n * u - j * v) * matrix_linear_exists_lem_288 + (j * t + n * β) * huv'

private lemma abelian_heights_mem_of_prime_lem_4 (Λ : PeriodPair) (t : ℂ) (p : ℕ) (hp : p.Prime)
    (matrix_linear_exists_lem_288 : (p : ℂ) * t ∈ Λ.lattice) (ht : t ∉ Λ.lattice) :
    ∃ Λ' : PeriodPair, ∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice := by
  obtain ⟨a, b, hab⟩ := mem_lattice.mp matrix_linear_exists_lem_288
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  have h_lt_hyp_808 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_step_hyp_36812 : ((p : ℤ) : ℂ) * t = a * Λ.ω₁ + b * Λ.ω₂ := by push_cast; exact hab.symm
  by_cases hb : (p : ℤ) ∣ b
  · have ha : ¬ (p : ℤ) ∣ a := by
      rintro ⟨a', rfl⟩
      obtain ⟨b', rfl⟩ := hb
      apply ht
      refine mem_lattice.mpr ⟨a', b', ?_⟩
      apply mul_left_cancel₀ h_lt_hyp_808
      push_cast at hab ⊢
      linear_combination hab
    have hcop : IsCoprime a (p : ℤ) := ((hirr.coprime_iff_not_dvd).mpr ha).symm
    obtain ⟨γ, hind, hγ⟩ := abelian_heights_eq_of_lin_indep_coprime_lem Λ.ω₂ Λ.ω₁ t
      (LinearIndependent.pair_symm_iff.mp Λ.indep) p b a hp0 (by rw [h_step_hyp_36812]; ring) hcop
    refine ⟨⟨γ, Λ.ω₂, LinearIndependent.pair_symm_iff.mp hind⟩, fun z => ?_⟩
    rw [mem_lattice]
    simp only [mem_lattice]
    constructor
    · rintro ⟨m, n, h⟩
      obtain ⟨j, m', n', h'⟩ := (hγ z).mp ⟨n, m, by rw [← h]; ring⟩
      exact ⟨j, n', m', by rw [← h']; ring⟩
    · rintro ⟨j, m, n, h⟩
      obtain ⟨m', n', h'⟩ := (hγ z).mpr ⟨j, n, m, by rw [← h]; ring⟩
      exact ⟨n', m', by rw [← h']; ring⟩
  · have hcop : IsCoprime b (p : ℤ) := ((hirr.coprime_iff_not_dvd).mpr hb).symm
    obtain ⟨γ, hind, hγ⟩ := abelian_heights_eq_of_lin_indep_coprime_lem Λ.ω₁ Λ.ω₂ t Λ.indep p a b hp0 h_step_hyp_36812 hcop
    refine ⟨⟨Λ.ω₁, γ, hind⟩, fun z => ?_⟩
    rw [mem_lattice]
    simp only [mem_lattice]
    exact hγ z

private lemma abelian_heights_eq_of_deriv_lem_6 (Λ : PeriodPair) (z : ℂ) (hz : z ∉ Λ.lattice)
    (hd : Λ.derivWeierstrassP z ≠ 0) :
    Λ.sumInvPow z 4 = Λ.weierstrassP z ^ 2 - Λ.g₂ / 12 ∧
      Λ.sumInvPow z 6 =
        Λ.weierstrassP z ^ 3 - 3 * Λ.g₂ / 20 * Λ.weierstrassP z - Λ.g₃ / 10 := by
  set P := Λ.weierstrassP with h_step_hyp_50862
  set D := Λ.derivWeierstrassP with h_step_hyp_8568
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have hP : ∀ w ∉ Λ.lattice, HasDerivAt P (D w) w := fun w hw => by
    have := (Λ.differentiableOn_weierstrassP.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
    rwa [Λ.deriv_weierstrassP] at this
  have hD : ∀ w ∉ Λ.lattice, HasDerivAt D (deriv D w) w := fun w hw =>
    (Λ.differentiableOn_derivWeierstrassP.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
  have hU : IsOpen ((Λ.lattice : Set ℂ)ᶜ ∩ D ⁻¹' {0}ᶜ) :=
    Λ.differentiableOn_derivWeierstrassP.continuousOn.isOpen_inter_preimage hopen
      isClosed_singleton.isOpen_compl
  have hA : ∀ w, w ∉ Λ.lattice → D w ≠ 0 → deriv D w = 6 * P w ^ 2 - Λ.g₂ / 2 := by
    intro w hw h_deg_hyp_22
    have h1 : HasDerivAt (fun y => D y ^ 2 - (4 * P y ^ 3 - Λ.g₂ * P y - Λ.g₃))
        (2 * D w * deriv D w - (4 * (3 * P w ^ 2 * D w) - Λ.g₂ * D w)) w := by
      refine (((hD w hw).pow 2).sub
        (((((hP w hw).pow 3).const_mul 4).sub ((hP w hw).const_mul Λ.g₂)).sub_const
          Λ.g₃)).congr_deriv ?_
      push_cast
      ring
    have h0 : HasDerivAt (fun y => D y ^ 2 - (4 * P y ^ 3 - Λ.g₂ * P y - Λ.g₃)) 0 w := by
      apply (hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hw] with y hy
      rw [Λ.derivWeierstrassP_sq y hy, sub_self]
    have h2 := h1.unique h0
    have h3 : D w * (2 * deriv D w - 12 * P w ^ 2 + Λ.g₂) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h h_deg_hyp_22
    · linear_combination h / 2
  have hB : ∀ w, w ∉ Λ.lattice → D w ≠ 0 → deriv (deriv D) w = 12 * P w * D w := by
    intro w hw h_deg_hyp_22
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : deriv D =ᶠ[𝓝 w] fun y => 6 * P y ^ 2 - Λ.g₂ / 2 := by
      filter_upwards [hU.mem_nhds ⟨hw, h_deg_hyp_22⟩] with y hy using hA y hy.1 hy.2
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12.deriv_eq]
    refine ((((hP w hw).pow 2).const_mul 6).sub_const (Λ.g₂ / 2)).deriv.trans ?_
    push_cast
    ring
  have h_norm_eventually_hyp_6 : deriv (deriv D) =ᶠ[𝓝 z] fun y => 12 * P y * D y := by
    filter_upwards [hU.mem_nhds ⟨hz, hd⟩] with y hy using hB y hy.1 hy.2
  have hC : deriv (deriv (deriv D)) z = 12 * D z * D z + 12 * P z * deriv D z := by
    rw [h_norm_eventually_hyp_6.deriv_eq]
    exact (((hP z hz).const_mul 12).mul (hD z hz)).deriv
  have hE : Λ.derivWeierstrassPExcept z = D := Λ.derivWeierstrassPExcept_of_notMem z hz
  have h4 := Λ.iteratedDeriv_derivWeierstrassPExcept_self z (n := 0 + 1)
  have core_arithmetic_eq_lem_23628 := Λ.iteratedDeriv_derivWeierstrassPExcept_self z (n := 0 + 1 + 1 + 1)
  rw [hE] at h4 core_arithmetic_eq_lem_23628
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h4 core_arithmetic_eq_lem_23628
  norm_num [Nat.factorial] at h4 core_arithmetic_eq_lem_23628
  have hsq := Λ.derivWeierstrassP_sq z hz
  have h_step_hyp_17798 := hA z hz hd
  constructor
  · linear_combination (h_step_hyp_17798 - h4) / 6
  · linear_combination (hC - core_arithmetic_eq_lem_23628 + 12 * hsq + 12 * P z * h_step_hyp_17798) / 120

private lemma sum_mem_lem_2094 (Λ Λ' : PeriodPair) (t : ℂ) (p : ℕ) (hp : 0 < p)
    (hmem : ∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice)
    (h_step_hyp_30152 : ∀ j : ℤ, (j : ℂ) * t ∈ Λ.lattice ↔ (p : ℤ) ∣ j) (r : ℕ) (hr : 2 < r) :
    Λ'.G r = ∑ k ∈ Finset.range p, Λ.sumInvPow (k * t) r := by
  have mvpoly_poly_coeff_eq_lem_106 : ∀ x : Fin p × Λ.lattice, (x.2 : ℂ) - ((x.1 : ℕ) : ℂ) * t ∈ Λ'.lattice := by
    intro x
    rw [hmem]
    exact ⟨-((x.1 : ℕ) : ℤ), by convert x.2.2 using 1; push_cast; ring⟩
  let e : Fin p × Λ.lattice → Λ'.lattice := fun x => ⟨_, mvpoly_poly_coeff_eq_lem_106 x⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨k, l⟩ ⟨k', l'⟩ h
      have h' : (l : ℂ) - ((k : ℕ) : ℂ) * t = l' - ((k' : ℕ) : ℂ) * t := congrArg Subtype.val h
      have h_step_hyp_42908 : (p : ℤ) ∣ ((k' : ℕ) : ℤ) - ((k : ℕ) : ℤ) := by
        rw [← h_step_hyp_30152]
        have : (((((k' : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ)) : ℂ) * t = l' - l := by
          push_cast
          linear_combination h'
        rw [this]
        exact sub_mem l'.2 l.2
      have hk : k = k' := by
        have h0 := Int.eq_zero_of_abs_lt_dvd h_step_hyp_42908 (by
          have := k.isLt
          have := k'.isLt
          rw [abs_lt]
          constructor <;> omega)
        ext
        omega
      subst hk
      have hl : l = l' := Subtype.ext (by simpa using h')
      rw [hl]
    · rintro ⟨z, hz⟩
      obtain ⟨j, hj⟩ := (hmem z).mp hz
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
      have hnn : 0 ≤ (-j) % (p : ℤ) := Int.emod_nonneg _ hp0
      have hlt : (-j) % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
      have hk : ((-j) % (p : ℤ)).toNat < p := by omega
      have hl : z + ((((-j) % (p : ℤ)).toNat : ℕ) : ℂ) * t ∈ Λ.lattice := by
        have hd : (p : ℤ) ∣ j + (-j) % (p : ℤ) := by
          rw [Int.emod_def]
          exact ⟨-((-j) / p), by ring⟩
        have h2 := (h_step_hyp_30152 _).mpr hd
        have h3 : z + ((((-j) % (p : ℤ)).toNat : ℕ) : ℂ) * t =
            (z - j * t) + (((j + (-j) % (p : ℤ) : ℤ)) : ℂ) * t := by
          rw [show ((((-j) % (p : ℤ)).toNat : ℕ) : ℂ) = (((-j) % (p : ℤ) : ℤ) : ℂ) by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]]
          push_cast
          ring
        rw [h3]
        exact add_mem hj h2
      refine ⟨(⟨_, hk⟩, ⟨_, hl⟩), Subtype.ext ?_⟩
      simp [e]
  have h1 : HasSum (fun l : Λ'.lattice => ((l : ℂ) ^ r)⁻¹) (Λ'.G r) := by
    have := Λ'.hasSum_sumInvPow 0 hr
    simpa [sumInvPow_zero] using this
  have h2 : HasSum (fun x : Fin p × Λ.lattice => (((x.2 : ℂ) - ((x.1 : ℕ) : ℂ) * t) ^ r)⁻¹)
      (Λ'.G r) :=
    (Equiv.ofBijective e he).hasSum_iff.mpr h1
  have h3 := h2.prod_fiberwise (fun k => Λ.hasSum_sumInvPow (((k : ℕ) : ℂ) * t) hr)
  rw [h3.unique (hasSum_fintype _)]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => Λ.sumInvPow ((k : ℂ) * t) r) p

open Classical in
private lemma abelian_heights_ne_zero_lem_290 {K : Type} [Field K] (W : WeierstrassCurve K)
    (P : W.toAffine.Point) (h0 : P ≠ 0) (h2 : 2 • P ≠ 0) : twoCubic W (P.xRep 0) ≠ 0 := by
  cases P with
  | zero => exact absurd rfl h0
  | some x y h =>
    intro hc
    apply h2
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, twoCubic, b₂, b₄, b₆] at hc
    have heq := (Affine.equation_iff x y).mp h.1
    have hsq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = 0 := by linear_combination hc + 4 * heq
    have hy : 2 * y + W.a₁ * x + W.a₃ = 0 := pow_eq_zero_iff two_ne_zero |>.mp hsq
    have hneg : -(Affine.Point.some x y h) = Affine.Point.some x y h := by
      rw [Affine.Point.neg_some]
      congr 1
      simp only [Affine.negY]
      linear_combination -hy
    rw [two_nsmul]
    nth_rewrite 1 [← hneg]
    exact neg_add_cancel _


open Classical in
private lemma abelian_heights_iff_of_prime_lem_4 (W : WeierstrassCurve ℂ) (Λ : PeriodPair) (hg₂ : Λ.g₂ = W.c₄ / 12)
    (hg₃ : Λ.g₃ = W.c₆ / 216) (φ : ℂ →+ W.toAffine.Point) (det_exists_lem_30 : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (hx : ∀ z ∉ Λ.lattice, (φ z).xRep 0 = Λ.weierstrassP z - W.b₂ / 12) (p : ℕ) (t : ℂ)
    (hp : p.Prime) (prop_fld_1748 : 5 ≤ p) (hT : addOrderOf (φ t) = p) :
    ∃ Λ' : PeriodPair, (∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice) ∧
      Λ'.g₂ = (wittSubspaceDef_1010 W p (φ t)).c₄ / 12 ∧ Λ'.g₃ = (wittSubspaceDef_1010 W p (φ t)).c₆ / 216 := by
  have h_step_hyp_30152 : ∀ j : ℤ, (j : ℂ) * t ∈ Λ.lattice ↔ (p : ℤ) ∣ j := by
    intro j
    rw [← det_exists_lem_30, ← zsmul_eq_mul, map_zsmul, ← addOrderOf_dvd_iff_zsmul_eq_zero, hT]
  have hnd : ∀ k ∈ Finset.Ico 1 p, ¬ p ∣ k := fun k hk h_step_hyp_42908 => by
    rw [Finset.mem_Ico] at hk
    exact absurd (Nat.le_of_dvd (by omega) h_step_hyp_42908) (by omega)
  have core_arithmetic_eq_lem_17526 : ∀ k ∈ Finset.Ico 1 p, ((k : ℕ) : ℂ) * t ∉ Λ.lattice := fun k hk hm => by
    have := (h_step_hyp_30152 k).mp (by exact_mod_cast hm)
    exact hnd k hk (by exact_mod_cast this)
  have ht : t ∉ Λ.lattice := by
    have := core_arithmetic_eq_lem_17526 1 (by rw [Finset.mem_Ico]; omega)
    simpa using this
  have matrix_linear_exists_lem_288 : (p : ℂ) * t ∈ Λ.lattice := by
    have := (h_step_hyp_30152 p).mpr dvd_rfl
    exact_mod_cast this
  obtain ⟨Λ', hmem⟩ := abelian_heights_mem_of_prime_lem_4 Λ t p hp matrix_linear_exists_lem_288 ht
  have hxk : ∀ k ∈ Finset.Ico 1 p,
      (k • φ t).xRep 0 = Λ.weierstrassP (k * t) - W.b₂ / 12 := by
    intro k hk
    rw [← map_nsmul, nsmul_eq_mul]
    exact hx _ (core_arithmetic_eq_lem_17526 k hk)
  have h_step_hyp_7434 : ∀ k ∈ Finset.Ico 1 p, twoCubic W ((k • φ t).xRep 0) =
      Λ.derivWeierstrassP (k * t) ^ 2 := by
    intro k hk
    rw [hxk k hk, Λ.derivWeierstrassP_sq _ (core_arithmetic_eq_lem_17526 k hk), hg₂, hg₃]
    simp only [twoCubic, c₄, c₆]
    ring
  have diff_deriv_eq_lem_12 : ∀ k ∈ Finset.Ico 1 p, Λ.derivWeierstrassP (k * t) ≠ 0 := by
    intro k hk h0
    have h_step_hyp_11710 : k • φ t ≠ 0 := by
      rw [ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, hT]
      exact hnd k hk
    have hne2 : 2 • k • φ t ≠ 0 := by
      rw [smul_smul, ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, hT]
      intro h_step_hyp_42908
      rcases (Nat.Prime.dvd_mul hp).mp h_step_hyp_42908 with h | h
      · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
      · exact hnd k hk h
    exact abelian_heights_ne_zero_lem_290 W _ h_step_hyp_11710 hne2 (by rw [h_step_hyp_7434 k hk, h0]; ring)
  have hsum := fun k (hk : k ∈ Finset.Ico 1 p) => abelian_heights_eq_of_deriv_lem_6 Λ _ (core_arithmetic_eq_lem_17526 k hk) (diff_deriv_eq_lem_12 k hk)
  have hG : ∀ r, 2 < r → Λ'.G r = Λ.G r + ∑ k ∈ Finset.Ico 1 p, Λ.sumInvPow (k * t) r := by
    intro r hr
    rw [sum_mem_lem_2094 Λ Λ' t p hp.pos hmem h_step_hyp_30152 r hr, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp [sumInvPow_zero]
  have hτ : wittSubspaceDef_686 W p (φ t) = 6 * ∑ k ∈ Finset.Ico 1 p, Λ.sumInvPow (k * t) 4 := by
    rw [wittSubspaceDef_686, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hxk k hk, (hsum k hk).1, hg₂]
    simp only [c₄]
    ring
  have hω : wittSubspaceDef_488 W p (φ t) + W.b₂ / 12 * wittSubspaceDef_686 W p (φ t) =
      10 * ∑ k ∈ Finset.Ico 1 p, Λ.sumInvPow (k * t) 6 := by
    rw [wittSubspaceDef_488, wittSubspaceDef_686, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hxk k hk, (hsum k hk).2, hg₂, hg₃]
    simp only [c₄, c₆]
    ring
  have hc₄ : (wittSubspaceDef_1010 W p (φ t)).c₄ = W.c₄ + 120 * wittSubspaceDef_686 W p (φ t) := by
    simp only [wittSubspaceDef_1010, c₄, b₂, b₄]
    ring
  have h_ne_zero_hyp_1800 : (wittSubspaceDef_1010 W p (φ t)).c₆ =
      W.c₆ + 252 * W.b₂ * wittSubspaceDef_686 W p (φ t) + 3024 * wittSubspaceDef_488 W p (φ t) := by
    simp only [wittSubspaceDef_1010, c₆, b₂, b₄, b₆]
    ring
  have h_le_hyp_14190 : Λ'.g₂ = (wittSubspaceDef_1010 W p (φ t)).c₄ / 12 := by
    rw [PeriodPair.g₂, hG 4 (by norm_num), hc₄, hτ]
    have : 60 * Λ.G 4 = W.c₄ / 12 := hg₂
    linear_combination this
  have h_step_hyp_49966 : Λ'.g₃ = (wittSubspaceDef_1010 W p (φ t)).c₆ / 216 := by
    rw [PeriodPair.g₃, hG 6 (by norm_num), h_ne_zero_hyp_1800]
    have : 140 * Λ.G 6 = W.c₆ / 216 := hg₃
    linear_combination this - 14 * hω
  exact ⟨Λ', hmem, h_le_hyp_14190, h_step_hyp_49966⟩

private lemma abelian_heights_dvd_of_prime_lem_34 {p l : ℕ} (hp : p.Prime) (g : ℤ)
    (h : (p : ℤ) ∣ (l : ℤ) * g + 1) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) * g := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hl) g
  have h1 : (p : ℤ) ∣ 1 := by
    have := dvd_sub h hl'
    rwa [add_sub_cancel_left] at this
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

open Classical in
private lemma abelian_heights_iff_of_prime_lem_2 (hA : IsSurjIffPred2) (W : WeierstrassCurve ℂ) (hb₂ : W.b₂ = 0)
    (hΔ : W.Δ ≠ 0) (p : ℕ) (hp : p.Prime) (prop_fld_1748 : 5 ≤ p) (T₀ : W.toAffine.Point)
    (h_step_hyp_30152 : addOrderOf T₀ = p) (ζ : ℂ) (hζ : ζ ≠ 0) (h₄ : W.c₄ * ζ ^ 4 = W.c₄)
    (h₆ : W.c₆ * ζ ^ 6 = W.c₆) (l : ℕ) (hl : ¬ p ∣ l)
    (h_step_hyp_53306 : (l • T₀).xRep 0 = (ζ ^ 2)⁻¹ * T₀.xRep 0) :
    ∃ (L : PeriodPair) (t : ℂ), t ∉ L.lattice ∧ (p : ℂ) * t ∈ L.lattice ∧
      (∀ j : ℤ, (j : ℂ) * t ∈ L.lattice ↔ (p : ℤ) ∣ j) ∧ (∀ z ∈ L.lattice, ζ * z ∈ L.lattice) ∧
      ((l : ℂ) * t - ζ * t ∈ L.lattice ∨ (l : ℂ) * t + ζ * t ∈ L.lattice) ∧
      ∀ κ : ℂ, κ ≠ 0 → (∀ z, κ * z ∈ L.lattice ↔ ∃ j : ℤ, z - j * t ∈ L.lattice) →
        (wittSubspaceDef_1010 W p T₀).c₄ = κ ^ 4 * W.c₄ ∧ (wittSubspaceDef_1010 W p T₀).c₆ = κ ^ 6 * W.c₆ := by
  obtain ⟨L, hL⟩ := zeta_lseries_eq_lem_36 W hΔ
  obtain ⟨φ, hsurj, det_exists_lem_30, hx⟩ := hA W L hL
  obtain ⟨t, rfl⟩ := hsurj T₀
  have h_step_hyp_19694 : L.g₂ = W.c₄ / 12 := hL.1
  have h_step_hyp_48694 : L.g₃ = W.c₆ / 216 := hL.2
  obtain ⟨M, hM, hM₂, h_eq_hyp_1848, h_step_hyp_18178⟩ := abelian_heights_iff_lem_106 L ζ hζ
  have h_ne_zero_hyp_734 : ζ ^ 4 ≠ 0 := pow_ne_zero _ hζ
  have h_ne_zero_hyp_1682 : ζ ^ 6 ≠ 0 := pow_ne_zero _ hζ
  have h_card_hyp_146 : M.g₂ = L.g₂ := by
    apply mul_right_cancel₀ h_ne_zero_hyp_734
    rw [hM₂, h_step_hyp_19694]
    linear_combination (-1 / 12 : ℂ) * h₄
  have h_step_hyp_2272 : M.g₃ = L.g₃ := by
    apply mul_right_cancel₀ h_ne_zero_hyp_1682
    rw [h_eq_hyp_1848, h_step_hyp_48694]
    linear_combination (-1 / 216 : ℂ) * h₆
  have hML : M.lattice = L.lattice := abelian_heights_eq_lem_2374 M L h_card_hyp_146 h_step_hyp_2272
  have h_step_hyp_44182 : M.weierstrassP = L.weierstrassP := (abelian_heights_eq_lem_1950 M L hML).1
  have h_mem_hyp_3942 : ∀ z ∈ L.lattice, ζ * z ∈ L.lattice := by
    intro z hz
    rw [← hML, hM, inv_mul_cancel_left₀ hζ]
    exact hz
  have h_step_hyp_6618 : ∀ z, ζ * z ∈ L.lattice → z ∈ L.lattice := by
    intro z hz
    rw [← hML, hM] at hz
    rwa [inv_mul_cancel_left₀ hζ] at hz
  have h_step_hyp_43392 : ∀ z, L.weierstrassP (ζ * z) = (ζ ^ 2)⁻¹ * L.weierstrassP z := by
    intro z
    rw [← h_step_hyp_18178 z, h_step_hyp_44182]
    field_simp
  have h_le_hyp_14824 : ∀ j : ℤ, (j : ℂ) * t ∈ L.lattice ↔ (p : ℤ) ∣ j := by
    intro j
    rw [← det_exists_lem_30, ← zsmul_eq_mul, map_zsmul, ← addOrderOf_dvd_iff_zsmul_eq_zero, h_step_hyp_30152]
  have ht : t ∉ L.lattice := by
    intro h
    have := (h_le_hyp_14824 1).mp (by simpa using h)
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  have matrix_linear_exists_lem_288 : (p : ℂ) * t ∈ L.lattice := by
    have := (h_le_hyp_14824 p).mpr dvd_rfl
    exact_mod_cast this
  have hlt : (l : ℂ) * t ∉ L.lattice := by
    intro h
    have := (h_le_hyp_14824 l).mp (by exact_mod_cast h)
    exact hl (by exact_mod_cast this)
  have h_step_hyp_49302 : ζ * t ∉ L.lattice := fun h => ht (h_step_hyp_6618 t h)
  have hxl : (l • φ t).xRep 0 = L.weierstrassP ((l : ℂ) * t) := by
    rw [← map_nsmul, nsmul_eq_mul, hx _ hlt, hb₂]
    ring
  have hx1 : (φ t).xRep 0 = L.weierstrassP t := by
    rw [hx _ ht, hb₂]
    ring
  have h_step_hyp_26934 : L.weierstrassP ((l : ℂ) * t) = L.weierstrassP (ζ * t) := by
    rw [← hxl, h_step_hyp_53306, hx1, h_step_hyp_43392]
  refine ⟨L, t, ht, matrix_linear_exists_lem_288, h_le_hyp_14824, h_mem_hyp_3942, (deriv_eq_lem_500 L).2 _ hlt _ h_step_hyp_49302 h_step_hyp_26934, ?_⟩
  intro κ hκ h_le_hyp_11166
  obtain ⟨Λ', hmem, h_le_hyp_14190, h_step_hyp_49966⟩ := abelian_heights_iff_of_prime_lem_4 W L h_step_hyp_19694 h_step_hyp_48694 φ det_exists_lem_30 hx p t hp prop_fld_1748 h_step_hyp_30152
  obtain ⟨N, hN, hN₂, hN₃, -⟩ := abelian_heights_iff_lem_106 L κ⁻¹ (inv_ne_zero hκ)
  have h_eq_hyp_2136 : N.lattice = Λ'.lattice := by
    ext z
    rw [hN, inv_inv, h_le_hyp_11166, hmem]
  obtain ⟨-, -, hc₂, hc₃⟩ := abelian_heights_eq_lem_1950 N Λ' h_eq_hyp_2136
  have h_le_hyp_1802 : (κ⁻¹) ^ 4 ≠ 0 := pow_ne_zero _ (inv_ne_zero hκ)
  constructor
  · have e1 : (wittSubspaceDef_1010 W p (φ t)).c₄ = 12 * N.g₂ := by rw [hc₂, h_le_hyp_14190]; ring
    rw [e1]
    have e2 : N.g₂ * κ⁻¹ ^ 4 = W.c₄ / 12 := by rw [hN₂, h_step_hyp_19694]
    field_simp at e2 ⊢
    linear_combination e2
  · have e1 : (wittSubspaceDef_1010 W p (φ t)).c₆ = 216 * N.g₃ := by rw [hc₃, h_step_hyp_49966]; ring
    rw [e1]
    have e2 : N.g₃ * κ⁻¹ ^ 6 = W.c₆ / 216 := by rw [hN₃, h_step_hyp_48694]
    field_simp at e2 ⊢
    linear_combination e2

private lemma abelian_heights_ne_zero_of_prime_lem (a b : ℤ) (p : ℕ) (hp : p.Prime) (ζ : ℂ)
    (h_mem_hyp_3830 : (ζ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (ζ ^ 2 + ζ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p)) :
    (a : ℂ) + b * ζ ≠ 0 := by
  intro h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases h_mem_hyp_3830 with ⟨hζ, hab⟩ | ⟨hζ, hab⟩
  · apply hp0
    have : ((a ^ 2 + b ^ 2 : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination ((a : ℂ) - b * ζ) * h + (b : ℂ) ^ 2 * hζ
    rw [hab] at this
    exact_mod_cast this
  · apply hp0
    have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination ((a : ℂ) - b - b * ζ) * h + (b : ℂ) ^ 2 * hζ
    rw [hab] at this
    exact_mod_cast this

open Classical in
private theorem abelian_heights_eq_zero_of_prime_lem_12 (hA : IsSurjIffPred2) (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ)
    (T₀ : (abelianHeightsDef_358 j₀ (0 : ℂ)).toAffine.Point) (hp : p.Prime) (prop_fld_1748 : 5 ≤ p)
    (h_step_hyp_44144 : IsAbelianHeightsEqZeroPred p j₀ a b l θ) (h_step_hyp_30152 : addOrderOf T₀ = p)
    (h_step_hyp_53306 : (l • T₀).xRep 0 = abelianHeightsDef_506 j₀ θ (T₀.xRep 0)) :
    ∃ θ' : ℂ, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
        (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : ℂ)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
        (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : ℂ)) p T₀).c₆ = 0) ∨
      (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : ℂ)) p T₀).c₄ = 0 ∧
        (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : ℂ)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656) := by
  rcases h_step_hyp_44144 with ⟨⟨rfl, hθ, hab, hdvd⟩ | ⟨rfl, hθ, hab, hdvd⟩, hκ⟩
  ·
    have hl : ¬ p ∣ l := abelian_heights_dvd_of_prime_lem_34 hp l (by rw [← sq]; exact hdvd)
    have h_ne_zero_hyp_2022 : θ ≠ 0 := by
      rintro rfl
      norm_num at hθ
    have hb₂ : (abelianHeightsDef_358 (1728 : ℤ) (0 : ℂ)).b₂ = 0 := by simp [abelianHeightsDef_358, b₂]
    have hc₄ : (abelianHeightsDef_358 (1728 : ℤ) (0 : ℂ)).c₄ = 1296 := by
      simp [abelianHeightsDef_358, c₄, b₂, b₄]
      norm_num
    have h_ne_zero_hyp_1800 : (abelianHeightsDef_358 (1728 : ℤ) (0 : ℂ)).c₆ = 0 := by simp [abelianHeightsDef_358, c₆, b₂, b₄, b₆]
    have hΔ : (abelianHeightsDef_358 (1728 : ℤ) (0 : ℂ)).Δ ≠ 0 := by
      simp [abelianHeightsDef_358, Δ, b₂, b₄, b₆, b₈]
    have h_le_hyp_564 : θ ^ 4 = 1 := by linear_combination (θ ^ 2 - 1) * hθ
    have h_eq_hyp_3458 : (l • T₀).xRep 0 = (θ ^ 2)⁻¹ * T₀.xRep 0 := by
      rw [h_step_hyp_53306, show θ ^ 2 = -1 by linear_combination hθ]
      simp [abelianHeightsDef_506]
    obtain ⟨L, t, ht, matrix_linear_exists_lem_288, h_le_hyp_14824, h_mem_hyp_3942, h_step_hyp_63322, hfin⟩ :=
      abelian_heights_iff_of_prime_lem_2 hA _ hb₂ hΔ p hp prop_fld_1748 T₀ h_step_hyp_30152 θ h_ne_zero_hyp_2022 (by rw [h_le_hyp_564, mul_one])
        (by rw [h_ne_zero_hyp_1800, zero_mul]) l hl h_eq_hyp_3458
    have matrix_linear_ne_zero_lem_686 : ((a + b * l : ℤ) : ℂ) * t ∈ L.lattice := (h_le_hyp_14824 _).mpr hκ
    rcases h_step_hyp_63322 with hs | hs
    · have h_mem_hyp_3830 : (θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
          (θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p) := Or.inl ⟨hθ, hab⟩
      have h_step_hyp_26230 : ((a : ℂ) + b * θ) * t ∈ L.lattice := by
        have : ((a : ℂ) + b * θ) * t =
            ((a + b * l : ℤ) : ℂ) * t - (b : ℤ) • ((l : ℂ) * t - θ * t) := by
          rw [zsmul_eq_mul]; push_cast; ring
        rw [this]
        exact sub_mem matrix_linear_ne_zero_lem_686 (Submodule.smul_mem _ _ hs)
      obtain ⟨matrix_linear_eq_lem_662, core_arithmetic_eq_lem_18972⟩ := hfin _ (abelian_heights_ne_zero_of_prime_lem a b p hp θ h_mem_hyp_3830)
        (polynomial_rings_mem_of_prime_lem_2 L θ h_mem_hyp_3942 a b p hp h_mem_hyp_3830 t ht matrix_linear_exists_lem_288 h_step_hyp_26230)
      refine ⟨θ, Or.inl ⟨rfl, hθ, ?_, ?_⟩⟩
      · rw [matrix_linear_eq_lem_662, hc₄]
      · rw [core_arithmetic_eq_lem_18972, h_ne_zero_hyp_1800, mul_zero]
    · have h_mem_hyp_3830 : ((-θ) ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
          ((-θ) ^ 2 + -θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p) :=
        Or.inl ⟨by linear_combination hθ, hab⟩
      have h_step_hyp_6618 : ∀ z ∈ L.lattice, -θ * z ∈ L.lattice := fun z hz => by
        rw [neg_mul]; exact neg_mem (h_mem_hyp_3942 z hz)
      have h_step_hyp_26230 : ((a : ℂ) + b * -θ) * t ∈ L.lattice := by
        have : ((a : ℂ) + b * -θ) * t =
            ((a + b * l : ℤ) : ℂ) * t - (b : ℤ) • ((l : ℂ) * t + θ * t) := by
          rw [zsmul_eq_mul]; push_cast; ring
        rw [this]
        exact sub_mem matrix_linear_ne_zero_lem_686 (Submodule.smul_mem _ _ hs)
      obtain ⟨matrix_linear_eq_lem_662, core_arithmetic_eq_lem_18972⟩ := hfin _ (abelian_heights_ne_zero_of_prime_lem a b p hp (-θ) h_mem_hyp_3830)
        (polynomial_rings_mem_of_prime_lem_2 L (-θ) h_step_hyp_6618 a b p hp h_mem_hyp_3830 t ht matrix_linear_exists_lem_288 h_step_hyp_26230)
      refine ⟨-θ, Or.inl ⟨rfl, by linear_combination hθ, ?_, ?_⟩⟩
      · rw [matrix_linear_eq_lem_662, hc₄]
      · rw [core_arithmetic_eq_lem_18972, h_ne_zero_hyp_1800, mul_zero]
  ·
    have hl : ¬ p ∣ l := abelian_heights_dvd_of_prime_lem_34 hp (l + 1) (by convert hdvd using 1; ring)
    have h_ne_zero_hyp_2022 : θ ≠ 0 := by
      rintro rfl
      norm_num at hθ
    have h_step_hyp_19684 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have hb₂ : (abelianHeightsDef_358 (0 : ℤ) (0 : ℂ)).b₂ = 0 := by simp [abelianHeightsDef_358, b₂]
    have hc₄ : (abelianHeightsDef_358 (0 : ℤ) (0 : ℂ)).c₄ = 0 := by simp [abelianHeightsDef_358, c₄, b₂, b₄]
    have h_ne_zero_hyp_1800 : (abelianHeightsDef_358 (0 : ℤ) (0 : ℂ)).c₆ = 46656 := by
      simp [abelianHeightsDef_358, c₆, b₂, b₄, b₆]
      norm_num
    have hΔ : (abelianHeightsDef_358 (0 : ℤ) (0 : ℂ)).Δ ≠ 0 := by
      simp [abelianHeightsDef_358, Δ, b₂, b₄, b₆, b₈]
    have h_eq_hyp_3458 : (l • T₀).xRep 0 = (θ ^ 2)⁻¹ * T₀.xRep 0 := by
      rw [h_step_hyp_53306]
      simp only [abelianHeightsDef_506, show ((0 : ℤ) = 1728) ↔ False by norm_num, ite_false]
      field_simp
      linear_combination (T₀.xRep 0) * h_step_hyp_19684
    obtain ⟨L, t, ht, matrix_linear_exists_lem_288, h_le_hyp_14824, h_mem_hyp_3942, h_step_hyp_63322, hfin⟩ :=
      abelian_heights_iff_of_prime_lem_2 hA _ hb₂ hΔ p hp prop_fld_1748 T₀ h_step_hyp_30152 θ h_ne_zero_hyp_2022 (by rw [hc₄, zero_mul])
        (by rw [show θ ^ 6 = (θ ^ 3) ^ 2 by ring, h_step_hyp_19684, one_pow, mul_one]) l hl h_eq_hyp_3458
    have matrix_linear_ne_zero_lem_686 : ((a + b * l : ℤ) : ℂ) * t ∈ L.lattice := (h_le_hyp_14824 _).mpr hκ
    rcases h_step_hyp_63322 with hs | hs
    · have h_mem_hyp_3830 : (θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
          (θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p) := Or.inr ⟨hθ, hab⟩
      have h_step_hyp_26230 : ((a : ℂ) + b * θ) * t ∈ L.lattice := by
        have : ((a : ℂ) + b * θ) * t =
            ((a + b * l : ℤ) : ℂ) * t - (b : ℤ) • ((l : ℂ) * t - θ * t) := by
          rw [zsmul_eq_mul]; push_cast; ring
        rw [this]
        exact sub_mem matrix_linear_ne_zero_lem_686 (Submodule.smul_mem _ _ hs)
      obtain ⟨matrix_linear_eq_lem_662, core_arithmetic_eq_lem_18972⟩ := hfin _ (abelian_heights_ne_zero_of_prime_lem a b p hp θ h_mem_hyp_3830)
        (polynomial_rings_mem_of_prime_lem_2 L θ h_mem_hyp_3942 a b p hp h_mem_hyp_3830 t ht matrix_linear_exists_lem_288 h_step_hyp_26230)
      refine ⟨θ, Or.inr ⟨rfl, hθ, ?_, ?_⟩⟩
      · rw [matrix_linear_eq_lem_662, hc₄, mul_zero]
      · rw [core_arithmetic_eq_lem_18972, h_ne_zero_hyp_1800]
    · exfalso
      have hmem : ((l ^ 2 - l + 1 : ℤ) : ℂ) * t ∈ L.lattice := by
        have : ((l ^ 2 - l + 1 : ℤ) : ℂ) * t =
            ((l : ℤ) - 1) • ((l : ℂ) * t + θ * t) - θ * ((l : ℂ) * t + θ * t) := by
          rw [zsmul_eq_mul]; push_cast; linear_combination t * hθ
        rw [this]
        exact sub_mem (Submodule.smul_mem _ _ hs) (h_mem_hyp_3942 _ hs)
      have h1 := (h_le_hyp_14824 _).mp hmem
      have h2 : (p : ℤ) ∣ 2 * l := by
        have := dvd_sub hdvd h1
        convert this using 1
        ring
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with h | h
      · have := Int.le_of_dvd (by norm_num) h
        omega
      · exact hl (by exact_mod_cast h)

theorem abelian_heights_eq_lem_2356 : IsAbelianHeightsEqPred556 := fun hA =>
  abelian_heights_prop_of_prime_lem_54 (abelian_heights_eq_zero_of_prime_lem_12 hA)

end Corollaries
