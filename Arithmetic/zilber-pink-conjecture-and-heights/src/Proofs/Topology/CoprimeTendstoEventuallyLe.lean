module
public import Proofs.Topology.PrimeCoprimeTendstoIff
import Proofs.Measure.MeasureIntegrableIntegralLe53

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249
open aux_sym_10020

theorem AuxNs273.log_sum_le_of_finset_lem_12 {A : aux_sym_279} (d : AuxNs273 A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).aux_sym_10069 (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : aux_sym_10033.AuxNs2652 y ρ) (hz : aux_sym_10033.AuxNs2652 z ρ) :
    d.logSumDef_11 y z ≤ d.D y + d.D z - d.D (y ⊞₂ z) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ)) := by
  classical
  have my := aux_iff_lem_984.2 hy
  have aux_sym_7331 := aux_iff_lem_984.2 hz
  have aux_sym_2626 : ∀ a, ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) +
      ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) - ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ) ≤
      ∑ ℓ ∈ s a, Real.log ℓ * A.aux_sym_139 ℓ y z := fun a => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hb := d.aux_le_lem_4988 one_pos aux_sym_10730 aux_sym_403 my aux_sym_7331 ℓ (n a ℓ) (hn a ℓ)
    have hl : 0 ≤ Real.log (ℓ : ℕ) := Real.log_natCast_nonneg _
    nlinarith
  have aux_sym_9193 : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint s := fun a _ a' _ h => hs h
  have tot := (d.log_lem_53 one_pos aux_sym_10730 aux_sym_403 my aux_sym_7331).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (aux_sym_279.aux_le_lem_7000 ℓ y z)
  rw [Finset.sum_biUnion aux_sym_9193] at tot
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => aux_sym_2626 a
  simp only [AuxNs273.logSumDef_11]
  linarith

namespace AuxNs1028

def aux_sym_360.aux_sym_5528 : aux_sym_360 → ℕ → Finset Nat.Primes
  | .fin u, i => AuxStruct10.aux_decl_429 (u i)
  | .inf _, _ => ∅
def aux_sym_360.auxDef_1766 : aux_sym_360 → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem aux_sym_360.AuxNs5081.aux_lem_5133 {R : AuxNs6363} : ∀ {𝔭 𝔮 : aux_sym_360}, 𝔭.AuxNs5081 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.aux_sym_5528 i) (𝔮.aux_sym_5528 i)
  | .fin _, .fin _, hd => hd.mono fun i hi => by
      simp only [aux_sym_360.aux_sym_5528]
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      exact Finset.disjoint_left.1 (Nat.Coprime.disjoint_primeFactors hi) (AuxStruct10.aux_iff_lem_51.1 h1)
        (AuxStruct10.aux_iff_lem_51.1 h2)
  | .fin _, .inf _, _ => .of_forall fun _ => by simp [aux_sym_360.aux_sym_5528]
  | .inf _, _, _ => .of_forall fun _ => by simp [aux_sym_360.aux_sym_5528]

namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)

theorem tendsto_nhds_eq_zero_lem : ∀ {𝔭 : aux_sym_360}, 𝔭.AuxNs149 R → ∀ p : (S.aux_sym_195 𝔭).B, ∃ n : S.aux_sym_7939,
    (∀ i ℓ, (S.A.pl ℓ).aux_sym_10069 (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.aux_sym_96 y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.aux_sym_5528 i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.auxDef_1766 * (𝔭.depth R * (S.aux_sym_195 𝔭).aux_sym_5047 x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.aux_lem_26901 h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    simpa [aux_sym_360.auxDef_1766, aux_sym_360.aux_sym_5528] using S.tendsto_nhds_of_log_lem_2 h ((S.aux_lem_26901 h).tendsto_fld x y n hy hn)
  | .inf _, _, _ => ⟨fun _ ℓ => (S.A.pl ℓ).aux_sym_344 0, fun _ ℓ => ((S.A.pl ℓ).dist_nnreal_eq_zero_lem 0 0).2.1,
      fun _ _ _ => by simp [aux_sym_360.auxDef_1766, aux_sym_360.aux_sym_5528]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem le_of_tendsto_eventually_lem_8 (hy : S.aux_sym_96 y x.1) (hy' : S.aux_sym_96 y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, aux_sym_10033.AuxNs2652 (y i) (c * S.lam i)) (aux_sym_3811 : ∀ i, aux_sym_10033.AuxNs2652 (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.logSumDef_11 (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have low : ∀ᶠ i in (R.U : Filter ℕ),
      -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹) ≤ E i / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [hE, S.eventually_filter_le_lem_83] with i hi ⟨hl, aux_sym_5952⟩
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have hr : (1 : ℝ) ≤ ((c * S.lam i : ℕ) : ℝ) := by push_cast; nlinarith
    have box := S.hA.box (y i) (y' i) 1 _ one_pos hr (hy.1.fin i) (hy'.1.fin i)
      (aux_iff_lem_984.2 (int i)) (aux_iff_lem_984.2 (aux_sym_3811 i))
    push_cast at box hr
    rw [div_one] at box
    have aux_sym_5417 : Real.log (2 * (c * S.lam i)) ≤ 2 * (c * S.lam i) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have c0 := S.hA.nonneg
    have bound : -(2 * S.c₀ * (c * S.lam i) ^ 2) ≤ E i := by
      nlinarith [mul_le_mul_of_nonneg_left aux_sym_5417
        (mul_nonneg c0 (by linarith : (0 : ℝ) ≤ c * S.lam i))]
    have pos : 0 < (S.lam i : ℝ) ^ 2 * R.J i := mul_pos (pow_pos (by linarith) 2) (by linarith)
    rw [le_div_iff₀ pos]
    have : -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹) * ((S.lam i : ℝ) ^ 2 * R.J i) =
        -(2 * S.c₀ * (c * S.lam i) ^ 2) := by field_simp
    linarith
  have zero : Tendsto (fun i => -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (((R.aux_sym_5952.mono_left R.hU).inv_tendsto_atTop).const_mul (2 * S.c₀ * (c : ℝ) ^ 2)).neg
  exact le_of_tendsto_of_tendsto zero he low

theorem le_of_tendsto_eventually_lem_9 {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) {u} (hu : 𝔭 = .inf u) (p : (S.aux_sym_195 𝔭).B)
    (hy : S.aux_sym_96 y x.1) (hy' : S.aux_sym_96 y' z.1)
    (int : ∀ i, aux_sym_10033.AuxNs2652 (y i) (c * S.lam i)) (aux_sym_3811 : ∀ i, aux_sym_10033.AuxNs2652 (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.logSumDef_11 (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.aux_sym_195 𝔭).aux_sym_5047 x p + (S.aux_sym_195 𝔭).aux_sym_5047 z p - (S.aux_sym_195 𝔭).aux_sym_5047 (x ⊞ z) p) ≤ e := by
  subst hu
  have aux_sym_4551 : 0 < (aux_sym_360.inf u).depth R := h.2.2 u rfl
  have lim := S.tendsto_nhds_lem_170 h aux_sym_4551 he
  have aux_sym_10411 : (S.aux_sym_195 (.inf u)).aux_sym_5047 x p + (S.aux_sym_195 (.inf u)).aux_sym_5047 z p -
      (S.aux_sym_195 (.inf u)).aux_sym_5047 (x ⊞ z) p ≤ e / (aux_sym_360.inf u).depth R := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have ev := lim.eventually (gt_mem_nhds (lt_add_of_pos_right (e / (aux_sym_360.inf u).depth R) hε))
    have hb := (S.aux_lem_29949 h).col x z y y' c (e / (aux_sym_360.inf u).depth R + ε) hy hy' ?_ p
    · linarith
    filter_upwards [hE, ev, h.eventually_filter_lt_lem, S.eventually_filter_le_lem_83] with i hi aux_sym_398 aux_sym_5417 hs
    refine ⟨int i, aux_sym_3811 i, hi.trans ?_⟩
    have pos : 0 < (S.lam i : ℝ) ^ 2 * Real.log ((aux_sym_360.inf u).u i) :=
      mul_pos (pow_pos (by linarith [hs.1]) 2) aux_sym_5417
    exact ((div_lt_iff₀ pos).1 aux_sym_398).le
  calc _ ≤ (aux_sym_360.inf u).depth R * (e / (aux_sym_360.inf u).depth R) := mul_le_mul_of_nonneg_left aux_sym_10411 aux_sym_4551.le
    _ = e := by field_simp

theorem sum_le_lem_409 {ι : Type} [Fintype ι] {𝔭 : ι → aux_sym_360} (hd : Pairwise fun a a' => (𝔭 a).AuxNs5081 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).auxDef_1766 * f a := by
  classical
  by_cases hex : ∃ a₀ u₀, 𝔭 a₀ = .inf u₀
  ·
    obtain ⟨a₀, u₀, h₀'⟩ := hex
    have pt : ∀ a, f a ≤ (𝔭 a).auxDef_1766 * f a + if a = a₀ then e else 0 := fun a => by
      split_ifs with ha
      · rw [ha, h₀']
        simp only [aux_sym_360.auxDef_1766, zero_mul, zero_add]
        exact h₁ a₀ u₀ h₀'
      · have hd' : (𝔭 a).AuxNs5081 R (𝔭 a₀) := hd ha
        rw [h₀'] at hd'
        cases hp : 𝔭 a with
        | fin u => simp [aux_sym_360.auxDef_1766]
        | inf u =>
          rw [hp] at hd'
          exact (hd' : False).elim
    calc ∑ a, f a ≤ ∑ a, ((𝔭 a).auxDef_1766 * f a + if a = a₀ then e else 0) :=
          Finset.sum_le_sum fun a _ => pt a
      _ = e + ∑ a, (𝔭 a).auxDef_1766 * f a := by simp [Finset.sum_add_distrib, add_comm]
  ·
    push Not at hex
    have one : ∀ a, (𝔭 a).auxDef_1766 = 1 := fun a => by
      cases hp : 𝔭 a with
      | fin u => rfl
      | inf u => exact (hex a u hp).elim
    simp only [one, one_mul]
    linarith

variable {ι : Type} [Fintype ι] {𝔭 : ι → aux_sym_360} (h : ∀ a, (𝔭 a).AuxNs149 R)
  (hd : Pairwise fun a a' => (𝔭 a).AuxNs5081 R (𝔭 a')) (p : ∀ a, (S.aux_sym_195 (𝔭 a)).B)
include h hd

theorem sum_le_of_nnreal_lem_2 {a₀ : ℝ≥0} (hx : x ∈ S.aux_decl_379 a₀) (hz : z ∈ S.aux_decl_379 a₀) :
    ∑ a, (𝔭 a).depth R * ((S.aux_sym_195 _).aux_sym_5047 x (p a) + (S.aux_sym_195 _).aux_sym_5047 z (p a) - (S.aux_sym_195 _).aux_sym_5047 (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  classical
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℕ, a₀ ≤ c ∧ 1 ≤ c :=
    ⟨⌈a₀⌉₊ + 1, (Nat.le_ceil a₀).trans (by exact_mod_cast Nat.le_succ _), Nat.le_add_left _ _⟩
  obtain ⟨y, hy, h_step_40749, h_step_42991⟩ := S.eq_of_nnreal_lem_100 hx hc
  obtain ⟨y', hy', h_step_11048, h_step_20733⟩ := S.eq_of_nnreal_lem_100 hz hc
  have hb : S.aux_sym_96 (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (AuxStruct10.aux_sym_96.box hy hy').1
  choose n aux_sym_1930 h_step_14805 using fun a => S.tendsto_nhds_eq_zero_lem (h a) (p a)
  let G : ι → (ℕ → S.A.M.F) → ℕ → ℝ := fun a w i =>
    ∑ ℓ ∈ (𝔭 a).aux_sym_5528 i, Real.log ℓ * (S.A.pl ℓ).b (w i) (n a i ℓ)
  let E : ℕ → ℝ := fun i => S.d.D (y i) + S.d.D (y' i) - S.d.D (y i ⊞₂ y' i) -
    ∑ a, (G a y i + G a y' i - G a (fun j => y j ⊞₂ y' j) i)
  have hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.logSumDef_11 (y i) (y' i) ≤ E i := by
    have aux_sym_9193 : ∀ᶠ i in (R.U : Filter ℕ), ∀ a a', a ≠ a' →
        Disjoint ((𝔭 a).aux_sym_5528 i) ((𝔭 a').aux_sym_5528 i) := by
      simp only [Filter.eventually_all]
      intro a a' aux_sym_9233
      exact (hd aux_sym_9233).aux_lem_5133
    filter_upwards [aux_sym_9193] with i hi
    exact S.d.log_sum_le_of_finset_lem_12 hi (fun a => n a i) (fun a => aux_sym_1930 a i) (hy.1.fin i) (hy'.1.fin i)
      (h_step_42991 i) (h_step_20733 i)
  let f : ι → ℝ := fun a => (𝔭 a).depth R *
    ((S.aux_sym_195 _).aux_sym_5047 x (p a) + (S.aux_sym_195 _).aux_sym_5047 z (p a) - (S.aux_sym_195 _).aux_sym_5047 (x ⊞ z) (p a))
  have lim : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.ht y + S.ht y' - S.ht (fun i => y i ⊞₂ y' i) - ∑ a, (𝔭 a).auxDef_1766 * f a)) := by
    have t1 := (AuxStruct10.aux_sym_7570.tendsto_nhds_le_lem_24 hy.1).1
    have t2 := (AuxStruct10.aux_sym_7570.tendsto_nhds_le_lem_24 hy'.1).1
    have aux_sym_9222 := (AuxStruct10.aux_sym_7570.tendsto_nhds_le_lem_24 hb.1).1
    have aux_sym_7758 := tendsto_finsetSum (M := ℝ) Finset.univ fun a (_ : a ∈ Finset.univ) =>
      ((h_step_14805 a x y hy).add (h_step_14805 a z y' hy')).sub (h_step_14805 a (x ⊞ z) _ hb)
    convert ((t1.add t2).sub aux_sym_9222).sub aux_sym_7758 using 2
    · simp only [E, G, sub_div, add_div, Finset.sum_div]
    · congr 1
      exact Finset.sum_congr rfl fun a _ => by simp only [f]; ring
  have e0 := le_of_tendsto_eventually_lem_8 hy hy' hc1 h_step_42991 h_step_20733 hE lim
  have real := fun a u (hu : 𝔭 a = .inf u) =>
    le_of_tendsto_eventually_lem_9 (h a) hu (p a) hy hy' h_step_42991 h_step_20733 hE lim
  have tot := sum_le_lem_409 hd f e0 real
  have least := S.aux_le_lem_6301 hb
  rw [h_step_40749, h_step_11048] at tot
  have key : ∑ a, f a ≤ S.D x + S.D z - S.D (x ⊞ z) := by linarith
  exact key

theorem sum_le_lem_258 (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.aux_sym_195 _).aux_sym_5047 x (p a) + (S.aux_sym_195 _).aux_sym_5047 z (p a) - (S.aux_sym_195 _).aux_sym_5047 (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have aux_sym_822 := S.aux_sym_5583 x
  have aux_sym_7755 := S.aux_sym_5583 z
  have h_step_31550 : Tendsto (fun t => S.aux_decl_133 t x ⊞ S.aux_decl_133 t z) atTop (𝓝 (x ⊞ z)) :=
    (AuxNs4291.continuous_lem_69.tendsto (x, z)).comp (f := fun t : ℝ≥0 => (S.aux_decl_133 t x, S.aux_decl_133 t z))
      (aux_sym_822.prodMk_nhds aux_sym_7755)
  have lim : Tendsto (fun t => ∑ a, (𝔭 a).depth R * ((S.aux_sym_195 _).aux_sym_5047 (S.aux_decl_133 t x) (p a) +
      (S.aux_sym_195 _).aux_sym_5047 (S.aux_decl_133 t z) (p a) - (S.aux_sym_195 _).aux_sym_5047 (S.aux_decl_133 t x ⊞ S.aux_decl_133 t z) (p a))) atTop
      (𝓝 (∑ a, (𝔭 a).depth R * ((S.aux_sym_195 _).aux_sym_5047 x (p a) + (S.aux_sym_195 _).aux_sym_5047 z (p a) -
        (S.aux_sym_195 _).aux_sym_5047 (x ⊞ z) (p a)))) :=
    tendsto_finsetSum _ fun a _ => ((((S.aux_sym_8186 (h a)).tendsto_nhds_of_filter_lem_9 aux_sym_822 tendsto_const_nhds).add
      ((S.aux_sym_8186 (h a)).tendsto_nhds_of_filter_lem_9 aux_sym_7755 tendsto_const_nhds)).sub
      ((S.aux_sym_8186 (h a)).tendsto_nhds_of_filter_lem_9 h_step_31550 tendsto_const_nhds)).const_mul _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have aux_sym_2982 := S.aux_sym_5998 (x ⊞ z) (S.D (x ⊞ z) - ε) (by linarith)
  refine le_of_tendsto lim ((h_step_31550.eventually aux_sym_2982).mono fun t ht => ?_)
  have hb := sum_le_of_nnreal_lem_2 h hd p (S.mem_of_nnreal_lem_7 t x) (S.mem_of_nnreal_lem_7 t z)
  have := S.aux_sym_1367 t x
  have := S.aux_sym_1367 t z
  linarith

end AuxStruct10
end AuxNs1028
end aux_sym_4249
