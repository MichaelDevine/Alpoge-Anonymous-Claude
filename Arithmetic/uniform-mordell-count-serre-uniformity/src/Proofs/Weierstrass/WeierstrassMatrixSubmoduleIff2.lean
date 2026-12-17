module
public import Proofs.Weierstrass.WeierstrassPowerSeriesLaurent
public import Proofs.Matrix.MatrixLinIndepLinearMapEq
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2
public import Proofs.Weierstrass.WeierstrassNumberFieldIdeal
public import Proofs.Weierstrass.WeierstrassLinIndepLinearMap2
public import Proofs.Metric.PrimeComplexDistMem

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve PeriodPair Filter Topology


private lemma lin_indep_complex_iff_lem_3 (α β t : ℂ) (hind : LinearIndependent ℝ ![α, β]) (p a b : ℤ)
    (hp : p ≠ 0) (aux_sym_2202 : (p : ℂ) * t = a * α + b * β) (hb : IsCoprime b p) :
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
      linear_combination this + (-(r : ℂ) * u) * aux_sym_2202 + (-(r : ℂ) * β) * huv'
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
    linear_combination h + (n * u - j * v) * aux_sym_2202 + (j * t + n * β) * huv'

private lemma iff_of_prime_complex_lem (Λ : PeriodPair) (t : ℂ) (p : ℕ) (hp : p.Prime)
    (aux_sym_2202 : (p : ℂ) * t ∈ Λ.lattice) (ht : t ∉ Λ.lattice) :
    ∃ Λ' : PeriodPair, ∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice := by
  obtain ⟨a, b, hab⟩ := mem_lattice.mp aux_sym_2202
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  have h_step_20161 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_step_32494 : ((p : ℤ) : ℂ) * t = a * Λ.ω₁ + b * Λ.ω₂ := by push_cast; exact hab.symm
  by_cases hb : (p : ℤ) ∣ b
  · have ha : ¬ (p : ℤ) ∣ a := by
      rintro ⟨a', rfl⟩
      obtain ⟨b', rfl⟩ := hb
      apply ht
      refine mem_lattice.mpr ⟨a', b', ?_⟩
      apply mul_left_cancel₀ h_step_20161
      push_cast at hab ⊢
      linear_combination hab
    have hcop : IsCoprime a (p : ℤ) := ((hirr.coprime_iff_not_dvd).mpr ha).symm
    obtain ⟨γ, hind, hγ⟩ := lin_indep_complex_iff_lem_3 Λ.ω₂ Λ.ω₁ t
      (LinearIndependent.pair_symm_iff.mp Λ.indep) p b a hp0 (by rw [h_step_32494]; ring) hcop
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
    obtain ⟨γ, hind, hγ⟩ := lin_indep_complex_iff_lem_3 Λ.ω₁ Λ.ω₂ t Λ.indep p a b hp0 h_step_32494 hcop
    refine ⟨⟨Λ.ω₁, γ, hind⟩, fun z => ?_⟩
    rw [mem_lattice]
    simp only [mem_lattice]
    exact hγ z

private lemma aux_sym_3893 (Λ : PeriodPair) (z : ℂ) (hz : z ∉ Λ.lattice)
    (hd : Λ.derivWeierstrassP z ≠ 0) :
    Λ.sumInvPow z 4 = Λ.weierstrassP z ^ 2 - Λ.g₂ / 12 ∧
      Λ.sumInvPow z 6 =
        Λ.weierstrassP z ^ 3 - 3 * Λ.g₂ / 20 * Λ.weierstrassP z - Λ.g₃ / 10 := by
  set P := Λ.weierstrassP with h_step_45036
  set D := Λ.derivWeierstrassP with h_step_7547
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
    intro w hw h_step_54001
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
    · exact absurd h h_step_54001
    · linear_combination h / 2
  have hB : ∀ w, w ∉ Λ.lattice → D w ≠ 0 → deriv (deriv D) w = 12 * P w * D w := by
    intro w hw h_step_54001
    have aux_sym_398 : deriv D =ᶠ[𝓝 w] fun y => 6 * P y ^ 2 - Λ.g₂ / 2 := by
      filter_upwards [hU.mem_nhds ⟨hw, h_step_54001⟩] with y hy using hA y hy.1 hy.2
    rw [aux_sym_398.deriv_eq]
    refine ((((hP w hw).pow 2).const_mul 6).sub_const (Λ.g₂ / 2)).deriv.trans ?_
    push_cast
    ring
  have h_step_41626 : deriv (deriv D) =ᶠ[𝓝 z] fun y => 12 * P y * D y := by
    filter_upwards [hU.mem_nhds ⟨hz, hd⟩] with y hy using hB y hy.1 hy.2
  have hC : deriv (deriv (deriv D)) z = 12 * D z * D z + 12 * P z * deriv D z := by
    rw [h_step_41626.deriv_eq]
    exact (((hP z hz).const_mul 12).mul (hD z hz)).deriv
  have hE : Λ.derivWeierstrassPExcept z = D := Λ.derivWeierstrassPExcept_of_notMem z hz
  have h4 := Λ.iteratedDeriv_derivWeierstrassPExcept_self z (n := 0 + 1)
  have aux_sym_10106 := Λ.iteratedDeriv_derivWeierstrassPExcept_self z (n := 0 + 1 + 1 + 1)
  rw [hE] at h4 aux_sym_10106
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h4 aux_sym_10106
  norm_num [Nat.factorial] at h4 aux_sym_10106
  have hsq := Λ.derivWeierstrassP_sq z hz
  have h_step_15700 := hA z hz hd
  constructor
  · linear_combination (h_step_15700 - h4) / 6
  · linear_combination (hC - aux_sym_10106 + 12 * hsq + 12 * P z * h_step_15700) / 120

private lemma finset_sum_eq_of_complex_lem_8 (Λ Λ' : PeriodPair) (t : ℂ) (p : ℕ) (hp : 0 < p)
    (hmem : ∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice)
    (h_step_26621 : ∀ j : ℤ, (j : ℂ) * t ∈ Λ.lattice ↔ (p : ℤ) ∣ j) (r : ℕ) (hr : 2 < r) :
    Λ'.G r = ∑ k ∈ Finset.range p, Λ.sumInvPow (k * t) r := by
  have aux_sym_5060 : ∀ x : Fin p × Λ.lattice, (x.2 : ℂ) - ((x.1 : ℕ) : ℂ) * t ∈ Λ'.lattice := by
    intro x
    rw [hmem]
    exact ⟨-((x.1 : ℕ) : ℤ), by convert x.2.2 using 1; push_cast; ring⟩
  let e : Fin p × Λ.lattice → Λ'.lattice := fun x => ⟨_, aux_sym_5060 x⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨k, l⟩ ⟨k', l'⟩ h
      have h' : (l : ℂ) - ((k : ℕ) : ℂ) * t = l' - ((k' : ℕ) : ℂ) * t := congrArg Subtype.val h
      have h_step_37899 : (p : ℤ) ∣ ((k' : ℕ) : ℤ) - ((k : ℕ) : ℤ) := by
        rw [← h_step_26621]
        have : (((((k' : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ)) : ℂ) * t = l' - l := by
          push_cast
          linear_combination h'
        rw [this]
        exact sub_mem l'.2 l.2
      have hk : k = k' := by
        have h0 := Int.eq_zero_of_abs_lt_dvd h_step_37899 (by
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
        have h2 := (h_step_26621 _).mpr hd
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
private lemma ne_zero_of_weierstrass_lem_20 {K : Type} [Field K] (W : WeierstrassCurve K)
    (P : W.toAffine.Point) (h0 : P ≠ 0) (h2 : 2 • P ≠ 0) : aux_sym_6085 W (P.xRep 0) ≠ 0 := by
  cases P with
  | zero => exact absurd rfl h0
  | some x y h =>
    intro hc
    apply h2
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, aux_sym_6085, b₂, b₄, b₆] at hc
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
private lemma iff_of_weierstrass_prime_lem (W : WeierstrassCurve ℂ) (Λ : PeriodPair) (hg₂ : Λ.g₂ = W.c₄ / 12)
    (hg₃ : Λ.g₃ = W.c₆ / 216) (φ : ℂ →+ W.toAffine.Point) (aux_sym_5181 : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (hx : ∀ z ∉ Λ.lattice, (φ z).xRep 0 = Λ.weierstrassP z - W.b₂ / 12) (p : ℕ) (t : ℂ)
    (hp : p.Prime) (aux_sym_8215 : 5 ≤ p) (hT : addOrderOf (φ t) = p) :
    ∃ Λ' : PeriodPair, (∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice) ∧
      Λ'.g₂ = (weierstrassDef_74 W p (φ t)).c₄ / 12 ∧ Λ'.g₃ = (weierstrassDef_74 W p (φ t)).c₆ / 216 := by
  have h_step_26621 : ∀ j : ℤ, (j : ℂ) * t ∈ Λ.lattice ↔ (p : ℤ) ∣ j := by
    intro j
    rw [← aux_sym_5181, ← zsmul_eq_mul, map_zsmul, ← addOrderOf_dvd_iff_zsmul_eq_zero, hT]
  have hnd : ∀ k ∈ Finset.Ico 1 p, ¬ p ∣ k := fun k hk h_step_37899 => by
    rw [Finset.mem_Ico] at hk
    exact absurd (Nat.le_of_dvd (by omega) h_step_37899) (by omega)
  have aux_sym_7550 : ∀ k ∈ Finset.Ico 1 p, ((k : ℕ) : ℂ) * t ∉ Λ.lattice := fun k hk hm => by
    have := (h_step_26621 k).mp (by exact_mod_cast hm)
    exact hnd k hk (by exact_mod_cast this)
  have ht : t ∉ Λ.lattice := by
    have := aux_sym_7550 1 (by rw [Finset.mem_Ico]; omega)
    simpa using this
  have aux_sym_2202 : (p : ℂ) * t ∈ Λ.lattice := by
    have := (h_step_26621 p).mpr dvd_rfl
    exact_mod_cast this
  obtain ⟨Λ', hmem⟩ := iff_of_prime_complex_lem Λ t p hp aux_sym_2202 ht
  have hxk : ∀ k ∈ Finset.Ico 1 p,
      (k • φ t).xRep 0 = Λ.weierstrassP (k * t) - W.b₂ / 12 := by
    intro k hk
    rw [← map_nsmul, nsmul_eq_mul]
    exact hx _ (aux_sym_7550 k hk)
  have h_step_6521 : ∀ k ∈ Finset.Ico 1 p, aux_sym_6085 W ((k • φ t).xRep 0) =
      Λ.derivWeierstrassP (k * t) ^ 2 := by
    intro k hk
    rw [hxk k hk, Λ.derivWeierstrassP_sq _ (aux_sym_7550 k hk), hg₂, hg₃]
    simp only [aux_sym_6085, c₄, c₆]
    ring
  have aux_sym_2511 : ∀ k ∈ Finset.Ico 1 p, Λ.derivWeierstrassP (k * t) ≠ 0 := by
    intro k hk h0
    have h_step_10306 : k • φ t ≠ 0 := by
      rw [ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, hT]
      exact hnd k hk
    have hne2 : 2 • k • φ t ≠ 0 := by
      rw [smul_smul, ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, hT]
      intro h_step_37899
      rcases (Nat.Prime.dvd_mul hp).mp h_step_37899 with h | h
      · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
      · exact hnd k hk h
    exact ne_zero_of_weierstrass_lem_20 W _ h_step_10306 hne2 (by rw [h_step_6521 k hk, h0]; ring)
  have hsum := fun k (hk : k ∈ Finset.Ico 1 p) => aux_sym_3893 Λ _ (aux_sym_7550 k hk) (aux_sym_2511 k hk)
  have hG : ∀ r, 2 < r → Λ'.G r = Λ.G r + ∑ k ∈ Finset.Ico 1 p, Λ.sumInvPow (k * t) r := by
    intro r hr
    rw [finset_sum_eq_of_complex_lem_8 Λ Λ' t p hp.pos hmem h_step_26621 r hr, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp [sumInvPow_zero]
  have hτ : weierstrassFinsetSumDef_4 W p (φ t) = 6 * ∑ k ∈ Finset.Ico 1 p, Λ.sumInvPow (k * t) 4 := by
    rw [weierstrassFinsetSumDef_4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hxk k hk, (hsum k hk).1, hg₂]
    simp only [c₄]
    ring
  have hω : weierstrassFinsetSumDef_3 W p (φ t) + W.b₂ / 12 * weierstrassFinsetSumDef_4 W p (φ t) =
      10 * ∑ k ∈ Finset.Ico 1 p, Λ.sumInvPow (k * t) 6 := by
    rw [weierstrassFinsetSumDef_3, weierstrassFinsetSumDef_4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hxk k hk, (hsum k hk).2, hg₂, hg₃]
    simp only [c₄, c₆]
    ring
  have hc₄ : (weierstrassDef_74 W p (φ t)).c₄ = W.c₄ + 120 * weierstrassFinsetSumDef_4 W p (φ t) := by
    simp only [weierstrassDef_74, c₄, b₂, b₄]
    ring
  have h_step_48336 : (weierstrassDef_74 W p (φ t)).c₆ =
      W.c₆ + 252 * W.b₂ * weierstrassFinsetSumDef_4 W p (φ t) + 3024 * weierstrassFinsetSumDef_3 W p (φ t) := by
    simp only [weierstrassDef_74, c₆, b₂, b₄, b₆]
    ring
  have h_step_51300 : Λ'.g₂ = (weierstrassDef_74 W p (φ t)).c₄ / 12 := by
    rw [PeriodPair.g₂, hG 4 (by norm_num), hc₄, hτ]
    have : 60 * Λ.G 4 = W.c₄ / 12 := hg₂
    linear_combination this
  have h_step_44208 : Λ'.g₃ = (weierstrassDef_74 W p (φ t)).c₆ / 216 := by
    rw [PeriodPair.g₃, hG 6 (by norm_num), h_step_48336]
    have : 140 * Λ.G 6 = W.c₆ / 216 := hg₃
    linear_combination this - 14 * hω
  exact ⟨Λ', hmem, h_step_51300, h_step_44208⟩

private lemma of_prime_lem_124 {p l : ℕ} (hp : p.Prime) (g : ℤ)
    (h : (p : ℤ) ∣ (l : ℤ) * g + 1) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) * g := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hl) g
  have h1 : (p : ℤ) ∣ 1 := by
    have := dvd_sub h hl'
    rwa [add_sub_cancel_left] at this
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

open Classical in
private lemma complex_iff_of_weierstrass_prime_lem (hA : weierstrassComplexDef_6) (W : WeierstrassCurve ℂ) (hb₂ : W.b₂ = 0)
    (hΔ : W.Δ ≠ 0) (p : ℕ) (hp : p.Prime) (aux_sym_8215 : 5 ≤ p) (T₀ : W.toAffine.Point)
    (h_step_26621 : addOrderOf T₀ = p) (ζ : ℂ) (hζ : ζ ≠ 0) (h₄ : W.c₄ * ζ ^ 4 = W.c₄)
    (h₆ : W.c₆ * ζ ^ 6 = W.c₆) (l : ℕ) (hl : ¬ p ∣ l)
    (h_step_47203 : (l • T₀).xRep 0 = (ζ ^ 2)⁻¹ * T₀.xRep 0) :
    ∃ (L : PeriodPair) (t : ℂ), t ∉ L.lattice ∧ (p : ℂ) * t ∈ L.lattice ∧
      (∀ j : ℤ, (j : ℂ) * t ∈ L.lattice ↔ (p : ℤ) ∣ j) ∧ (∀ z ∈ L.lattice, ζ * z ∈ L.lattice) ∧
      ((l : ℂ) * t - ζ * t ∈ L.lattice ∨ (l : ℂ) * t + ζ * t ∈ L.lattice) ∧
      ∀ κ : ℂ, κ ≠ 0 → (∀ z, κ * z ∈ L.lattice ↔ ∃ j : ℤ, z - j * t ∈ L.lattice) →
        (weierstrassDef_74 W p T₀).c₄ = κ ^ 4 * W.c₄ ∧ (weierstrassDef_74 W p T₀).c₆ = κ ^ 6 * W.c₆ := by
  obtain ⟨L, hL⟩ := aux_lem_12242 W hΔ
  obtain ⟨φ, hsurj, aux_sym_5181, hx⟩ := hA W L hL
  obtain ⟨t, rfl⟩ := hsurj T₀
  have h_step_17442 : L.g₂ = W.c₄ / 12 := hL.1
  have h_step_43099 : L.g₃ = W.c₆ / 216 := hL.2
  obtain ⟨M, hM, hM₂, h_step_10582, h_step_16066⟩ := weierstrass_iff_of_complex_lem L ζ hζ
  have h_step_21138 : ζ ^ 4 ≠ 0 := pow_ne_zero _ hζ
  have h_step_45691 : ζ ^ 6 ≠ 0 := pow_ne_zero _ hζ
  have h_step_44729 : M.g₂ = L.g₂ := by
    apply mul_right_cancel₀ h_step_21138
    rw [hM₂, h_step_17442]
    linear_combination (-1 / 12 : ℂ) * h₄
  have h_step_1949 : M.g₃ = L.g₃ := by
    apply mul_right_cancel₀ h_step_45691
    rw [h_step_10582, h_step_43099]
    linear_combination (-1 / 216 : ℂ) * h₆
  have hML : M.lattice = L.lattice := aux_eq_lem_12188 M L h_step_44729 h_step_1949
  have h_step_39030 : M.weierstrassP = L.weierstrassP := (weierstrass_eq_lem_6 M L hML).1
  have h_step_50794 : ∀ z ∈ L.lattice, ζ * z ∈ L.lattice := by
    intro z hz
    rw [← hML, hM, inv_mul_cancel_left₀ hζ]
    exact hz
  have h_step_5779 : ∀ z, ζ * z ∈ L.lattice → z ∈ L.lattice := by
    intro z hz
    rw [← hML, hM] at hz
    rwa [inv_mul_cancel_left₀ hζ] at hz
  have h_step_38327 : ∀ z, L.weierstrassP (ζ * z) = (ζ ^ 2)⁻¹ * L.weierstrassP z := by
    intro z
    rw [← h_step_16066 z, h_step_39030]
    field_simp
  have h_step_53778 : ∀ j : ℤ, (j : ℂ) * t ∈ L.lattice ↔ (p : ℤ) ∣ j := by
    intro j
    rw [← aux_sym_5181, ← zsmul_eq_mul, map_zsmul, ← addOrderOf_dvd_iff_zsmul_eq_zero, h_step_26621]
  have ht : t ∉ L.lattice := by
    intro h
    have := (h_step_53778 1).mp (by simpa using h)
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  have aux_sym_2202 : (p : ℂ) * t ∈ L.lattice := by
    have := (h_step_53778 p).mpr dvd_rfl
    exact_mod_cast this
  have hlt : (l : ℂ) * t ∉ L.lattice := by
    intro h
    have := (h_step_53778 l).mp (by exact_mod_cast h)
    exact hl (by exact_mod_cast this)
  have h_step_43630 : ζ * t ∉ L.lattice := fun h => ht (h_step_5779 t h)
  have hxl : (l • φ t).xRep 0 = L.weierstrassP ((l : ℂ) * t) := by
    rw [← map_nsmul, nsmul_eq_mul, hx _ hlt, hb₂]
    ring
  have hx1 : (φ t).xRep 0 = L.weierstrassP t := by
    rw [hx _ ht, hb₂]
    ring
  have h_step_23817 : L.weierstrassP ((l : ℂ) * t) = L.weierstrassP (ζ * t) := by
    rw [← hxl, h_step_47203, hx1, h_step_38327]
  refine ⟨L, t, ht, aux_sym_2202, h_step_53778, h_step_50794, (aux_sym_6140 L).2 _ hlt _ h_step_43630 h_step_23817, ?_⟩
  intro κ hκ h_step_40017
  obtain ⟨Λ', hmem, h_step_51300, h_step_44208⟩ := iff_of_weierstrass_prime_lem W L h_step_17442 h_step_43099 φ aux_sym_5181 hx p t hp aux_sym_8215 h_step_26621
  obtain ⟨N, hN, hN₂, hN₃, -⟩ := weierstrass_iff_of_complex_lem L κ⁻¹ (inv_ne_zero hκ)
  have h_step_12207 : N.lattice = Λ'.lattice := by
    ext z
    rw [hN, inv_inv, h_step_40017, hmem]
  obtain ⟨-, -, hc₂, hc₃⟩ := weierstrass_eq_lem_6 N Λ' h_step_12207
  have h_step_6706 : (κ⁻¹) ^ 4 ≠ 0 := pow_ne_zero _ (inv_ne_zero hκ)
  constructor
  · have e1 : (weierstrassDef_74 W p (φ t)).c₄ = 12 * N.g₂ := by rw [hc₂, h_step_51300]; ring
    rw [e1]
    have e2 : N.g₂ * κ⁻¹ ^ 4 = W.c₄ / 12 := by rw [hN₂, h_step_17442]
    field_simp at e2 ⊢
    linear_combination e2
  · have e1 : (weierstrassDef_74 W p (φ t)).c₆ = 216 * N.g₃ := by rw [hc₃, h_step_44208]; ring
    rw [e1]
    have e2 : N.g₃ * κ⁻¹ ^ 6 = W.c₆ / 216 := by rw [hN₃, h_step_43099]
    field_simp at e2 ⊢
    linear_combination e2

private lemma complex_ne_zero_of_prime_lem (a b : ℤ) (p : ℕ) (hp : p.Prime) (ζ : ℂ)
    (h_step_49023 : (ζ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (ζ ^ 2 + ζ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p)) :
    (a : ℂ) + b * ζ ≠ 0 := by
  intro h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases h_step_49023 with ⟨hζ, hab⟩ | ⟨hζ, hab⟩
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
private theorem complex_eq_zero_of_prime_lem (hA : weierstrassComplexDef_6) (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ)
    (T₀ : (aux_sym_4300 j₀ (0 : ℂ)).toAffine.Point) (hp : p.Prime) (aux_sym_8215 : 5 ≤ p)
    (h_step_38998 : auxDef_806 p j₀ a b l θ) (h_step_26621 : addOrderOf T₀ = p)
    (h_step_47203 : (l • T₀).xRep 0 = aux_sym_6330 j₀ θ (T₀.xRep 0)) :
    ∃ θ' : ℂ, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
        (weierstrassDef_74 (aux_sym_4300 j₀ (0 : ℂ)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
        (weierstrassDef_74 (aux_sym_4300 j₀ (0 : ℂ)) p T₀).c₆ = 0) ∨
      (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (weierstrassDef_74 (aux_sym_4300 j₀ (0 : ℂ)) p T₀).c₄ = 0 ∧
        (weierstrassDef_74 (aux_sym_4300 j₀ (0 : ℂ)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656) := by
  rcases h_step_38998 with ⟨⟨rfl, hθ, hab, hdvd⟩ | ⟨rfl, hθ, hab, hdvd⟩, hκ⟩
  ·
    have hl : ¬ p ∣ l := of_prime_lem_124 hp l (by rw [← sq]; exact hdvd)
    have h_step_54337 : θ ≠ 0 := by
      rintro rfl
      norm_num at hθ
    have hb₂ : (aux_sym_4300 (1728 : ℤ) (0 : ℂ)).b₂ = 0 := by simp [aux_sym_4300, b₂]
    have hc₄ : (aux_sym_4300 (1728 : ℤ) (0 : ℂ)).c₄ = 1296 := by
      simp [aux_sym_4300, c₄, b₂, b₄]
      norm_num
    have h_step_48336 : (aux_sym_4300 (1728 : ℤ) (0 : ℂ)).c₆ = 0 := by simp [aux_sym_4300, c₆, b₂, b₄, b₆]
    have hΔ : (aux_sym_4300 (1728 : ℤ) (0 : ℂ)).Δ ≠ 0 := by
      simp [aux_sym_4300, Δ, b₂, b₄, b₆, b₈]
    have h_step_2038 : θ ^ 4 = 1 := by linear_combination (θ ^ 2 - 1) * hθ
    have h_step_19593 : (l • T₀).xRep 0 = (θ ^ 2)⁻¹ * T₀.xRep 0 := by
      rw [h_step_47203, show θ ^ 2 = -1 by linear_combination hθ]
      simp [aux_sym_6330]
    obtain ⟨L, t, ht, aux_sym_2202, h_step_53778, h_step_50794, h_step_56076, hfin⟩ :=
      complex_iff_of_weierstrass_prime_lem hA _ hb₂ hΔ p hp aux_sym_8215 T₀ h_step_26621 θ h_step_54337 (by rw [h_step_2038, mul_one])
        (by rw [h_step_48336, zero_mul]) l hl h_step_19593
    have aux_sym_8854 : ((a + b * l : ℤ) : ℂ) * t ∈ L.lattice := (h_step_53778 _).mpr hκ
    rcases h_step_56076 with hs | hs
    · have h_step_49023 : (θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
          (θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p) := Or.inl ⟨hθ, hab⟩
      have h_step_23183 : ((a : ℂ) + b * θ) * t ∈ L.lattice := by
        have : ((a : ℂ) + b * θ) * t =
            ((a + b * l : ℤ) : ℂ) * t - (b : ℤ) • ((l : ℂ) * t - θ * t) := by
          rw [zsmul_eq_mul]; push_cast; ring
        rw [this]
        exact sub_mem aux_sym_8854 (Submodule.smul_mem _ _ hs)
      obtain ⟨aux_sym_755, aux_sym_8197⟩ := hfin _ (complex_ne_zero_of_prime_lem a b p hp θ h_step_49023)
        (complex_iff_of_prime_lem L θ h_step_50794 a b p hp h_step_49023 t ht aux_sym_2202 h_step_23183)
      refine ⟨θ, Or.inl ⟨rfl, hθ, ?_, ?_⟩⟩
      · rw [aux_sym_755, hc₄]
      · rw [aux_sym_8197, h_step_48336, mul_zero]
    · have h_step_49023 : ((-θ) ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
          ((-θ) ^ 2 + -θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p) :=
        Or.inl ⟨by linear_combination hθ, hab⟩
      have h_step_5779 : ∀ z ∈ L.lattice, -θ * z ∈ L.lattice := fun z hz => by
        rw [neg_mul]; exact neg_mem (h_step_50794 z hz)
      have h_step_23183 : ((a : ℂ) + b * -θ) * t ∈ L.lattice := by
        have : ((a : ℂ) + b * -θ) * t =
            ((a + b * l : ℤ) : ℂ) * t - (b : ℤ) • ((l : ℂ) * t + θ * t) := by
          rw [zsmul_eq_mul]; push_cast; ring
        rw [this]
        exact sub_mem aux_sym_8854 (Submodule.smul_mem _ _ hs)
      obtain ⟨aux_sym_755, aux_sym_8197⟩ := hfin _ (complex_ne_zero_of_prime_lem a b p hp (-θ) h_step_49023)
        (complex_iff_of_prime_lem L (-θ) h_step_5779 a b p hp h_step_49023 t ht aux_sym_2202 h_step_23183)
      refine ⟨-θ, Or.inl ⟨rfl, by linear_combination hθ, ?_, ?_⟩⟩
      · rw [aux_sym_755, hc₄]
      · rw [aux_sym_8197, h_step_48336, mul_zero]
  ·
    have hl : ¬ p ∣ l := of_prime_lem_124 hp (l + 1) (by convert hdvd using 1; ring)
    have h_step_54337 : θ ≠ 0 := by
      rintro rfl
      norm_num at hθ
    have h_step_17435 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have hb₂ : (aux_sym_4300 (0 : ℤ) (0 : ℂ)).b₂ = 0 := by simp [aux_sym_4300, b₂]
    have hc₄ : (aux_sym_4300 (0 : ℤ) (0 : ℂ)).c₄ = 0 := by simp [aux_sym_4300, c₄, b₂, b₄]
    have h_step_48336 : (aux_sym_4300 (0 : ℤ) (0 : ℂ)).c₆ = 46656 := by
      simp [aux_sym_4300, c₆, b₂, b₄, b₆]
      norm_num
    have hΔ : (aux_sym_4300 (0 : ℤ) (0 : ℂ)).Δ ≠ 0 := by
      simp [aux_sym_4300, Δ, b₂, b₄, b₆, b₈]
    have h_step_19593 : (l • T₀).xRep 0 = (θ ^ 2)⁻¹ * T₀.xRep 0 := by
      rw [h_step_47203]
      simp only [aux_sym_6330, show ((0 : ℤ) = 1728) ↔ False by norm_num, ite_false]
      field_simp
      linear_combination (T₀.xRep 0) * h_step_17435
    obtain ⟨L, t, ht, aux_sym_2202, h_step_53778, h_step_50794, h_step_56076, hfin⟩ :=
      complex_iff_of_weierstrass_prime_lem hA _ hb₂ hΔ p hp aux_sym_8215 T₀ h_step_26621 θ h_step_54337 (by rw [hc₄, zero_mul])
        (by rw [show θ ^ 6 = (θ ^ 3) ^ 2 by ring, h_step_17435, one_pow, mul_one]) l hl h_step_19593
    have aux_sym_8854 : ((a + b * l : ℤ) : ℂ) * t ∈ L.lattice := (h_step_53778 _).mpr hκ
    rcases h_step_56076 with hs | hs
    · have h_step_49023 : (θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
          (θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p) := Or.inr ⟨hθ, hab⟩
      have h_step_23183 : ((a : ℂ) + b * θ) * t ∈ L.lattice := by
        have : ((a : ℂ) + b * θ) * t =
            ((a + b * l : ℤ) : ℂ) * t - (b : ℤ) • ((l : ℂ) * t - θ * t) := by
          rw [zsmul_eq_mul]; push_cast; ring
        rw [this]
        exact sub_mem aux_sym_8854 (Submodule.smul_mem _ _ hs)
      obtain ⟨aux_sym_755, aux_sym_8197⟩ := hfin _ (complex_ne_zero_of_prime_lem a b p hp θ h_step_49023)
        (complex_iff_of_prime_lem L θ h_step_50794 a b p hp h_step_49023 t ht aux_sym_2202 h_step_23183)
      refine ⟨θ, Or.inr ⟨rfl, hθ, ?_, ?_⟩⟩
      · rw [aux_sym_755, hc₄, mul_zero]
      · rw [aux_sym_8197, h_step_48336]
    · exfalso
      have hmem : ((l ^ 2 - l + 1 : ℤ) : ℂ) * t ∈ L.lattice := by
        have : ((l ^ 2 - l + 1 : ℤ) : ℂ) * t =
            ((l : ℤ) - 1) • ((l : ℂ) * t + θ * t) - θ * ((l : ℂ) * t + θ * t) := by
          rw [zsmul_eq_mul]; push_cast; linear_combination t * hθ
        rw [this]
        exact sub_mem (Submodule.smul_mem _ _ hs) (h_step_50794 _ hs)
      have h1 := (h_step_53778 _).mp hmem
      have h2 : (p : ℤ) ∣ 2 * l := by
        have := dvd_sub hdvd h1
        convert this using 1
        ring
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with h | h
      · have := Int.le_of_dvd (by norm_num) h
        omega
      · exact hl (by exact_mod_cast h)

theorem aux_lem_24404 : auxDef_6432 := fun hA =>
  of_prime_complex_lem_9 (complex_eq_zero_of_prime_lem hA)

end AuxNs3019
