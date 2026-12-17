module

public import Proofs.Measure.MeasureMatrixTendstoLe2
import Proofs.Topology.SubgroupCoprimeTendstoIff
import Proofs.Matrix.MatrixDetCoprimeLe
import Proofs.Measure.MeasurePolyFilter

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
private theorem aux_le_lem_4633 (τ : S.aux_decl_135.AuxNs3) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (τ.ok ⟨0, hm⟩).2.1.tendsto_filter_lem_8.2 dist_nonneg).trans (τ.aux_sym_2510 ⟨0, hm⟩)

private theorem aux_le_lem_8953 (τ : S.aux_decl_135.AuxNs3) : 0 ≤ τ.bound := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  · simp [AuxStruct239.AuxNs3.bound, hm]
  · exact mul_nonneg (by positivity) (S.aux_le_lem_4633 τ hm)

private theorem finset_eq_lem_132 (τ : S.aux_decl_135.AuxNs3) :
    ∃ (g : aux_sym_7646) (I : Fin τ.m → ℕ → Finset aux_sym_247) (n : Fin τ.m → S.aux_sym_7939),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.AuxNs5439 (τ.u k) (n k) ∧
        S.aux_sym_283 (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ aux_decl_429 (τ.u k i), ∀ h ∈ aux_sym_472 (aux_sym_3124 (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  have one := fun k => S.eq_of_subgroup_lem_13 (τ.ok k)
    (fun i => (aux_sym_472 (aux_sym_3124 (I k i))).comap (MulAut.conj (g i)).symm.toMonoidHom) (τ.pt k) fun h hh =>
      fix k h (hH k ▸ fun i ω m hm => congrFun (hh i ω) ⟨m, hm⟩)
  choose n aux_sym_2926 e fixed using one
  refine ⟨g, I, n, hI, fun k => ⟨aux_sym_2926 k, e k, fun i ℓ hℓ h hh => fixed k i ℓ hℓ _ ?_⟩⟩
  simpa [Subgroup.mem_comap, mul_assoc] using hh

theorem tendsto_eventually_le_lem_3 (τ : S.aux_decl_135.AuxNs3) : ∃ ν : ℕ → aux_sym_279.AuxNs3 S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.aux_sym_96 y x.1 → Tendsto (fun i => S.d.aux_sym_7532 (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.aux_sym_5421 x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (y i) ∧
      aux_sym_10033.AuxNs2652 (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ aux_sym_10020.aux_sym_2804 (y i).aux_sym_2728 ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.aux_sym_7532 (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨fun _ => .triv S.A, fun i ℓ h => absurd h (Finset.notMem_empty ℓ), fun x y hy => ?_,
      fun y ρ c ε hε hy => ?_⟩
    · simpa [AuxNs273.aux_eq_lem_2290, AuxStruct239.AuxNs3.aux_sym_5421] using (aux_sym_7570.tendsto_nhds_le_lem_24 hy.1).1
    · filter_upwards [hy, S.aux_lem_21404] with i hi pos
      simp only [AuxNs273.aux_eq_lem_2290, AuxStruct239.AuxNs3.bound, hm]
      have := S.d.aux_sym_3481 hi.1
      have := mul_pos hε pos
      norm_num
      linarith
  obtain ⟨g, I, n, hI, hn⟩ := S.finset_eq_lem_132 τ
  choose ν aux_sym_7739 mem aux_sym_8060 sum using fun i =>
    coprime_sum_eq_lem hm (fun k => τ.u k i) (fun k => n k i) fun k => (hn k).1.1 i
  refine ⟨ν, fun i ℓ h => ⟨_, Nat.dvd_of_mem_primeFactors (aux_lem_449.1 (mem i ℓ h))⟩, fun x y hy => ?_,
    fun y ρ c ε hε hy => ?_⟩
  · have aux_sym_1175 : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
      simp only [Pairwise, eventually_all]
      exact fun k k' h => τ.aux_sym_9193 h
    have lim := (aux_sym_7570.tendsto_nhds_le_lem_24 hy.1).1.sub
      (tendsto_finsetSum Finset.univ fun k _ => S.tendsto_nhds_mem_lem (τ.ok k) hy (hn k).1)
    simp only [fun k => (hn k).2.1] at lim
    refine lim.congr' ?_
    filter_upwards [aux_sym_1175] with i hi
    rw [AuxNs273.aux_sym_7532, sum i hi fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p, sub_div, Finset.sum_div]
  ·
    obtain ⟨a, close, ha⟩ : ∃ a, 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c < τ.bound * c + ε / 2 ∧ τ.𝔞 < a := by
      have cont : ContinuousAt (fun a => 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c) τ.𝔞 := by fun_prop
      exact (((cont.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi τ.𝔞))).exists
    have a0 : 0 ≤ a := (S.aux_le_lem_4633 τ hm).trans ha.le
    have size := eventually_all.2 fun k => S.dist_sum_le_lem (τ.ok k) (hn k).1 (a := a)
      ((hn k).2.1 ▸ (τ.aux_sym_2510 k).trans_lt ha)
    filter_upwards [hy, size, S.aux_sym_5878, S.eventually_filter_le_lem_49 (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m)
      (mul_nonneg S.hA.nonneg (by positivity)) (Nat.cast_nonneg _) a0 (half_pos hε)]
      with i ⟨fin, int, hρ, hc⟩ size ⟨hl, aux_sym_5952, _⟩ err
    have aux_sym_9323 := S.hA.fld_2910 τ.m (fun k => I k i) (g i) (ν i) (aux_sym_7739 i) (a * (S.lam i * R.J i)) (hI i)
      (fun ℓ hℓ h hh => aux_sym_8060 i ℓ ▸ (hn _).2.2 i ℓ (mem i ℓ hℓ) h hh) (fun k => le_trans ?_ (size k)) _ _ fin int
    · have main := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (a * (S.lam i * R.J i)) by positivity)
      have := mul_le_mul_of_nonneg_right close.le (show 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i by positivity)
      linarith [err _ (Nat.cast_nonneg _) hρ]
    · rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [aux_sym_8060 i ℓ, (Finset.mem_filter.1 hℓ).2]]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ =>
        mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
      exact (Finset.mem_filter.1 hℓ).2 ▸ mem i ℓ (Finset.mem_filter.1 hℓ).1

theorem aux_sym_9323 (τ : S.aux_decl_135.AuxNs3) (x : S.X) : -S.D x + τ.aux_sym_5421 x ≤ τ.bound * aux_sym_2804 x := by
  obtain ⟨ν, -, lim, bound⟩ := S.tendsto_eventually_le_lem_3 τ
  obtain ⟨y, hy, least⟩ := S.aux_lem_9785 x
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨K, hK⟩ := hρ.bound
  have range : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) := by
    filter_upwards [hK, R.eventually_filter_le_lem_122 K (s := 1 / 10) (t := 1 / 2) (by norm_num) one_pos, S.aux_sym_5878] with i h₁ h₂ h
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h.2.1) _)] at h₁
    linarith
  have le : ∀ ε > 0, -(S.ht y - τ.aux_sym_5421 x) ≤ τ.bound * (aux_sym_2804 x + ε) + ε := fun ε hε => by
    have norm := S.eventually_filter_le_of_tendsto_lem_8 hy.tendsto_nhds_lem_254.2.1 (lt_add_of_pos_right _ hε)
    refine le_of_tendsto (lim x y hy).neg ?_
    filter_upwards [bound y ρ (aux_sym_2804 x + ε) ε hε ((range.and norm).mono fun i h => ⟨hy.1.fin i, int i, h⟩),
      S.aux_lem_21404] with i hi pos
    rwa [← neg_div, div_le_iff₀ pos]
  have cont : ContinuousAt (fun ε => τ.bound * (aux_sym_2804 x + ε) + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds) 
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  rw [least] at this
  linarith

private theorem aux_lem_32608 {a c : ℕ → ℕ} (hc : R.AuxNs408 (aux_sym_2745 c)) (h : ∀ i, a i ≤ c i) : R.AuxNs408 (aux_sym_2745 a) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa using h i

theorem aux_lem_286 {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.AuxNs408 (aux_sym_2745 c)) : ∀ (τ : S.aux_decl_135.AuxNs3) (A₀ A₁ : ℝ≥0) (z₀ z₁ aux_sym_2279 y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.aux_decl_379 A₀ → z₁ ∈ S.aux_decl_379 A₀ → aux_sym_2279 ∈ S.aux_decl_379 A₀ → y ∈ S.aux_decl_379 A₁ →
    -S.D y + τ.aux_sym_5421 y + S.aux_sym_1616 a y z₀ + S.aux_sym_1616 b y z₁ + S.aux_sym_1616 c y aux_sym_2279 + S.aux_sym_10956 a c y z₀ ≤
      (aux_sym_360.fin c).depth R * (aux_sym_2804 y * (S.aux_sym_8373 z₀ z₁ aux_sym_2279 + aux_sym_2804 y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.aux_sym_5421 z₀) + (S.D z₁ - τ.aux_sym_5421 z₁) + (S.D aux_sym_2279 - τ.aux_sym_5421 aux_sym_2279)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ aux_sym_2279 y aux_sym_1175 b₀ b₁ bi h_step_41716
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have hbc : ∀ i, b i ≤ c i := fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  obtain ⟨ν, supp, lim, bound⟩ := S.tendsto_eventually_le_lem_3 τ
  obtain ⟨x₀, r₀, e₀, i₀⟩ := S.eq_of_nnreal_lem_419 b₀
  obtain ⟨x₁, r₁, e₁, i₁⟩ := S.eq_of_nnreal_lem_419 b₁
  obtain ⟨aux_sym_6817, aux_sym_4077, aux_sym_1143, ii⟩ := S.eq_of_nnreal_lem_419 bi
  obtain ⟨w, rw, aux_sym_8790, aux_sym_5892⟩ := S.eq_of_nnreal_lem_419 h_step_41716
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  have l₀ : Tendsto (fun i => (ρ₀ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₀) := S.tendsto_nhds_of_nnreal_lem_10 A₀
  have l₁ : Tendsto (fun i => (ρ₁ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₁) := S.tendsto_nhds_of_nnreal_lem_10 A₁
  have int : ∀ i v, aux_sym_10033.AuxNs2652 (![x₀ i, x₁ i, aux_sym_6817 i, w i] v) (![ρ₀ i, ρ₀ i, ρ₀ i, ρ₁ i] v) := fun i v => by
    fin_cases v
    exacts [(i₀ i).mono (le_max_right _ _), (i₁ i).mono (le_max_right _ _), (ii i).mono (le_max_right _ _),
      (aux_sym_5892 i).mono (le_max_right _ _)]
  have fin : ∀ i v, S.A.AuxNs1526 (![x₀ i, x₁ i, aux_sym_6817 i, w i] v) := fun i v => by
    fin_cases v
    exacts [r₀.1.fin i, r₁.1.fin i, aux_sym_4077.1.fin i, rw.1.fin i]
  choose h' aux_sym_9607 aux_sym_3811 h_step_45427 aux_sym_527 using fun i =>
    log_le_of_coprime_lem S.hA.fld_1872 (h i) (le_max_left _ _) (le_max_left _ _) (fin i) (int i) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp, ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [eventually_all.2 aux_sym_1175] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := supp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes (hi k) hk hd)
  have real := S.tendsto_nhds_of_eventually_lem_12 hac hc (ρ := ρ₁) (ρ' := ρ₀) (e := A₀ + A₁ + 1) rw r₀ (by
    filter_upwards [S.eventually_filter_le_of_tendsto_lem_8 l₁ (c' := A₀ + A₁ + 1) (by linarith [A₀.coe_nonneg]),
      S.eventually_filter_le_of_tendsto_lem_8 l₀ (c' := A₀ + A₁ + 1) (by linarith [A₁.coe_nonneg])] with i h₁ h₀
    exact ⟨int i 3, int i 0, h₁, h₀⟩)
  have left := ((((lim y w rw).neg.add (S.tendsto_nhds_lem_163 (aux_lem_32608 hc fun i => (hac i).2) rw r₀)).add
    (S.tendsto_nhds_lem_163 (aux_lem_32608 hc hbc) rw r₁)).add (S.tendsto_nhds_lem_163 hc rw aux_sym_4077)).add real
  have right := (hc.tendsto_filter_lem_8.1.mul ((rw.tendsto_nhds_lem_254.2.1.mul ((S.tendsto_nhds_lem_225 r₀ r₁ aux_sym_4077).add rw.tendsto_nhds_lem_254.1)).add
    ((l₁.pow 2).const_mul 9))).add (((lim z₀ x₀ r₀).add (lim z₁ x₁ r₁)).add (lim aux_sym_2279 aux_sym_6817 aux_sym_4077))
  rw [e₀, e₁, aux_sym_1143] at right
  rw [aux_sym_8790] at left
  have total : Tendsto (fun i => ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 (3 * A₀ + A₁)) :=
    ((l₀.const_mul 3).add l₁).congr fun i => by push_cast; ring
  have le := fun ε (hε : 0 < ε) => le_of_tendsto (b := τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) (left.sub right) (by
    have range := S.eventually_filter_le_of_tendsto_lem_8 total (lt_add_of_pos_right _ hε)
    have aux_sym_9323 := bound h' (fun i => 3 * ρ₀ i + ρ₁ i) (3 * A₀ + A₁ + ε) ε hε (by
      filter_upwards [range, S.aux_sym_5878,
        R.eventually_filter_le_lem_122 (3 * A₀ + A₁ + ε) (s := 1 / 20) (t := 1 / 2) (by norm_num) one_pos] with i hi ⟨_, _, hl⟩ aux_sym_5952
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * (A₀ : ℝ) + A₁ + ε by positivity)
      exact ⟨aux_sym_9607 i, aux_sym_3811 i, by linarith, (h_step_45427 i).trans hi⟩)
    filter_upwards [aux_sym_9323, off, range, S.eventually_filter_le_lem_78 (e := 3 * A₀ + A₁ + ε) S.hA.nonneg hε, S.aux_sym_5878]
      with i aux_sym_9323 off range err ⟨hl, aux_sym_5952, _⟩
    have := aux_sym_527 i off
    have := err _ (Nat.cast_nonneg _) range
    rw [← mul_le_mul_iff_left₀ (show 0 < (S.lam i : ℝ) ^ 2 * R.J i by positivity)]
    simp only [aux_sym_9805]
    field_simp
    linarith)
  have cont : ContinuousAt (fun ε => τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  have := mul_nonneg (S.aux_le_lem_8953 τ) (show 0 ≤ 3 * (A₀ : ℝ) + A₁ by positivity)
  change _ ≤ R.aux_decl_53 (fun i => Real.log (c i)) * (aux_sym_10020.aux_sym_2804 y.1 * (_ + aux_sym_10020.aux_sym_2804 y.1) + _) + _ + _
  linarith

end AuxStruct10

end aux_sym_4249.AuxNs1028
