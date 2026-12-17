module
public import Proofs.Measure.MeasureMatrixTendstoLe9
import Proofs.Topology.SubgroupCoprimeTendstoIff2
import Proofs.Matrix.MatrixDetCoprime
import Proofs.Measure.MeasurePolySubmodule2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)

private theorem aux_le_lem_4633 (τ : S.aux_decl_135.AuxNs3) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (AuxNs6363.AuxNs408.tendsto_filter_lem_8 (τ.ok ⟨0, hm⟩).2.1).2 dist_nonneg).trans (τ.aux_sym_2510 ⟨0, hm⟩)

private theorem aux_le_lem_8953 (τ : S.aux_decl_135.AuxNs3) : 0 ≤ τ.bound := by
  rcases Nat.eq_zero_or_pos τ.m with hm | hm
  · simp [AuxStruct239.AuxNs3.bound, hm]
  · exact mul_nonneg (by positivity) (aux_le_lem_4633 S τ hm)

private theorem finset_eq_lem_132 (τ : S.aux_decl_135.AuxNs3) :
    ∃ (g : aux_sym_7646) (I : Fin τ.m → ℕ → Finset aux_sym_247) (n : Fin τ.m → S.aux_sym_7939),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.AuxNs5439 (τ.u k) (n k) ∧
        S.aux_sym_283 (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ aux_decl_429 (τ.u k i), ∀ h ∈ aux_sym_472 (aux_sym_3124 (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  let Γ : Fin τ.m → ℕ → Subgroup aux_sym_4202 := fun k i =>
    (aux_sym_472 (aux_sym_3124 (I k i))).map (MulAut.conj (g i)).toMonoidHom
  choose n aux_sym_2926 aux_sym_2202 hn using fun k => S.eq_of_subgroup_lem_13 (τ.ok k) (Γ k) (τ.pt k) fun h hh => by
    refine fix k h ?_
    rw [hH k]
    intro i ω m hm
    obtain ⟨x, hx, e⟩ := Subgroup.mem_map.1 (hh i)
    have : (g i)⁻¹ * h i * g i = x := by
      rw [← e]
      simp [mul_assoc]
    rw [this]
    exact AuxNs2836.aux_iff_lem_2007.1 (hx ω) m hm
  exact ⟨g, I, n, hI, fun k => ⟨aux_sym_2926 k, aux_sym_2202 k,
    fun i ℓ hℓ h hh => hn k i ℓ hℓ _ (Subgroup.mem_map.2 ⟨h, hh, rfl⟩)⟩⟩

private theorem aux_lem_32608 {a c : ℕ → ℕ} (hc : R.AuxNs408 (aux_sym_2745 c)) (h : ∀ i, a i ≤ c i) :
    R.AuxNs408 (aux_sym_2745 a) := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C, hC.mono fun i hi => le_trans (by simpa using h i) hi⟩

private theorem eventually_filter_le_lem_97 (e : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ r : ℝ, r ≤ e * S.lam i → r ≤ R.J i ^ (1 / 2 : ℝ) := by
  filter_upwards [S.aux_sym_5878, R.eventually_filter_le_lem_122 (|e| + 1) (show (1 / 20 : ℝ) < 1 / 2 by norm_num) one_pos]
    with i hs hr r h
  have aux_sym_5952 : 0 ≤ R.J i ^ (1 / 20 : ℝ) := Real.rpow_nonneg (by linarith [hs.2.1]) _
  have := mul_le_mul_of_nonneg_left hs.2.2 (abs_nonneg e)
  nlinarith [le_abs_self e, hs.1]

theorem tendsto_eventually_le_lem_3 (τ : S.aux_decl_135.AuxNs3) : ∃ ν : ℕ → aux_sym_279.AuxNs3 S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.aux_sym_96 y x.1 → Tendsto (fun i => S.d.aux_sym_7532 (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.aux_sym_5421 x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (y i) ∧
      aux_sym_10033.AuxNs2652 (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ aux_sym_10020.aux_sym_2804 (y i).aux_sym_2728 ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.aux_sym_7532 (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  classical
  obtain ⟨g, I, n, hI, hn⟩ := finset_eq_lem_132 S τ
  rcases Nat.eq_zero_or_pos τ.m with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstance
    have e : ∀ y, S.d.aux_sym_7532 (aux_sym_279.AuxNs3.triv S.A) y = S.d.D y := fun y => by
      simp [AuxNs273.aux_sym_7532, aux_sym_279.AuxNs3.triv]
    have h_step_52109 : ∀ x, τ.aux_sym_5421 x = 0 := fun x => by simp [AuxStruct239.AuxNs3.aux_sym_5421]
    have h_step_49835 : τ.bound = 0 := by simp [AuxStruct239.AuxNs3.bound, hm]
    refine ⟨fun _ => aux_sym_279.AuxNs3.triv S.A, fun i ℓ hℓ => absurd hℓ (Finset.notMem_empty _),
      fun x y rep => ?_, fun y ρ c ε hε h => ?_⟩
    · simpa [e, h_step_52109] using (aux_sym_7570.tendsto_nhds_le_lem_24 rep.1).1
    · filter_upwards [S.aux_lem_21404, h] with i hs hi
      rw [e, h_step_49835, zero_mul, zero_add]
      nlinarith [S.d.aux_sym_3481 hi.1]
  choose ν aux_sym_3044 hsupp h_step_25025 hsum using fun i =>
    coprime_sum_eq_lem hm (fun k => τ.u k i) (fun k => n k i) fun k ℓ => (hn k).1.1 i ℓ
  have aux_sym_1175 : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
    have aux_sym_805 : ∀ k k' : Fin τ.m, ∀ᶠ i in (R.U : Filter ℕ), k ≠ k' →
        Nat.Coprime (τ.u k i) (τ.u k' i) := fun k k' => by
        by_cases e : k = k'
        · exact .of_forall fun _ h' => absurd e h'
        · exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (τ.u k' i) from τ.aux_sym_9193 e).mono
            fun _ hi _ => hi
    filter_upwards [Filter.eventually_all.2 fun k => Filter.eventually_all.2 (aux_sym_805 k)]
      with i hi k k' e
    exact hi k k' e
  refine ⟨ν, fun i ℓ hℓ => ⟨aux_sym_3044 i ℓ, Nat.dvd_of_mem_primeFactors (aux_lem_449.1 (hsupp i ℓ hℓ))⟩,
    fun x y rep => ?_, fun y ρ c ε hε h => ?_⟩
  ·
    have aux_sym_805 : ∀ k, Tendsto
        (fun i => (∑ ℓ ∈ aux_decl_429 (τ.u k i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n k i ℓ)) /
          ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
        (𝓝 ((aux_sym_360.fin (τ.u k)).depth R * S.aux_decl_135.aux_sym_5047 _ x (τ.pt k))) := fun k => by
      rw [← (hn k).2.1]
      exact S.tendsto_nhds_mem_lem (τ.ok k) rep (hn k).1
    have lim := (aux_sym_7570.tendsto_nhds_le_lem_24 rep.1).1.sub (tendsto_finsetSum Finset.univ fun k _ => aux_sym_805 k)
    unfold AuxStruct239.AuxNs3.aux_sym_5421
    refine lim.congr' (aux_sym_1175.mono fun i hi => ?_)
    have split := hsum i hi (fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p)
    dsimp only
    unfold AuxNs273.aux_sym_7532
    rw [split, sub_div, Finset.sum_div]
  ·
    have aux_sym_2510 := aux_le_lem_4633 S τ hm
    have hK : 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| := by positivity
    obtain ⟨η, hη, h_step_39752⟩ : ∃ η : ℝ, 0 < η ∧ η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c|) ≤ ε / 2 := by
      refine ⟨ε / 2 / (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1), by positivity, ?_⟩
      have := div_mul_cancel₀ (ε / 2) (show 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1 ≠ 0 by linarith)
      nlinarith [show 0 < ε / 2 / (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1) by positivity]
    have sizes : ∀ᶠ i in (R.U : Filter ℕ), ∀ k,
        ∑ ℓ ∈ aux_decl_429 (τ.u k i), dist (n k i ℓ) AuxNs423.o * Real.log ℓ ≤
          (τ.𝔞 + η) * (S.lam i * R.J i) :=
      Filter.eventually_all.2 fun k => S.dist_sum_le_lem (τ.ok k) (hn k).1
        (by rw [(hn k).2.1]; exact lt_of_le_of_lt (τ.aux_sym_2510 k) (by linarith))
    filter_upwards [sizes, h, S.aux_sym_5878, S.aux_lem_21404,
      S.eventually_filter_le_lem_49 (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m) (a := τ.𝔞 + η) (ε := ε / 2)
        (mul_nonneg S.hA.nonneg (by positivity)) (by positivity) (by linarith) (by linarith)]
      with i aux_sym_2965 hi aux_sym_9897 hs h_step_1806
    have fix : ∀ ℓ ∈ (ν i).supp, ∀ h ∈ aux_sym_472 (aux_sym_3124 (I (aux_sym_3044 i ℓ) i)),
        (g i * h * (g i)⁻¹) • (ν i).n ℓ = (ν i).n ℓ := fun ℓ hℓ h hh => by
      rw [h_step_25025 i ℓ]
      exact (hn _).2.2 i ℓ (hsupp i ℓ hℓ) h hh
    have size : ∀ k, ∑ ℓ ∈ (ν i).supp with aux_sym_3044 i ℓ = k, dist ((ν i).n ℓ) AuxNs423.o * Real.log ℓ ≤
        (τ.𝔞 + η) * (S.lam i * R.J i) := fun k => by
      calc _ = ∑ ℓ ∈ (ν i).supp with aux_sym_3044 i ℓ = k, dist (n k i ℓ) AuxNs423.o * Real.log ℓ :=
            Finset.sum_congr rfl fun ℓ hℓ => by rw [h_step_25025 i ℓ, (Finset.mem_filter.1 hℓ).2]
        _ ≤ ∑ ℓ ∈ aux_decl_429 (τ.u k i), dist (n k i ℓ) AuxNs423.o * Real.log ℓ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2 ▸ hsupp i ℓ (Finset.mem_filter.1 hℓ).1)
              fun ℓ _ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
        _ ≤ _ := aux_sym_2965 k
    have law := S.hA.fld_2910 τ.m (fun k => I k i) (g i) (ν i) (aux_sym_3044 i)
      ((τ.𝔞 + η) * (S.lam i * R.J i)) (hI i) fix size (y i) (ρ i) hi.1 hi.2.1
    have err := h_step_1806 (ρ i) (Nat.cast_nonneg _) hi.2.2.1
    have h_step_17263 : 0 ≤ (S.lam i : ℝ) * R.J i := mul_nonneg (Nat.cast_nonneg _) (by linarith [aux_sym_9897.2.1])
    have t1 := mul_le_mul_of_nonneg_left hi.2.2.2
      (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * ((τ.𝔞 + η) * (S.lam i * R.J i)) by positivity)
    have t2 : η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * c) ≤ ε / 2 :=
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)) hη.le) h_step_39752
    have aux_sym_9222 := mul_le_mul_of_nonneg_right t2 hs.le
    have aux_sym_8421 : 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * ((τ.𝔞 + η) * (S.lam i * R.J i)) * (c * S.lam i) =
        τ.bound * c * ((S.lam i : ℝ) ^ 2 * R.J i) +
          η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * c) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
      simp only [AuxStruct239.AuxNs3.bound]
      ring
    nlinarith

theorem aux_sym_9323 (τ : S.aux_decl_135.AuxNs3) (x : S.X) : -S.D x + τ.aux_sym_5421 x ≤ τ.bound * aux_sym_2804 x := by
  obtain ⟨ν, -, lim, le⟩ := S.tendsto_eventually_le_lem_3 τ
  have hb := aux_le_lem_8953 S τ
  have bdd : ∀ (A : ℝ≥0) (x : S.X), x ∈ S.aux_decl_379 A → -S.D x + τ.aux_sym_5421 x ≤ τ.bound * aux_sym_2804 x := by
    intro A x hx
    obtain ⟨y, rep, ht, aux_sym_5829⟩ := S.eq_of_nnreal_lem_419 hx
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hδ : 0 < η / (τ.bound + 1) := by positivity
    have hc : aux_sym_2804 x < aux_sym_2804 x + η / (τ.bound + 1) := lt_add_of_pos_right _ hδ
    have ev := le y (fun i => ⌈(A : ℝ) * S.lam i⌉₊) (aux_sym_2804 x + η / (τ.bound + 1))
      (η / (τ.bound + 1)) hδ (by
      filter_upwards [S.eventually_filter_le_lem_97 (A + 1), S.eventually_filter_le_of_tendsto_lem_8 (aux_sym_96.tendsto_nhds_lem_254 rep).2.1 hc, S.aux_sym_5878]
        with i hr hn hs
      refine ⟨rep.1.fin i, aux_sym_5829 i, hr _ ?_, hn⟩
      have := Nat.ceil_lt_add_one (show 0 ≤ (A : ℝ) * S.lam i by positivity)
      nlinarith [hs.1])
    have lim' := le_of_tendsto (lim x y rep).neg (by
      filter_upwards [ev, S.aux_lem_21404] with i hi hs
      rw [← neg_div, div_le_iff₀ hs]
      exact hi)
    have e : τ.bound * (η / (τ.bound + 1)) + η / (τ.bound + 1) = η := by
      field_simp
    rw [ht] at lim'
    nlinarith
  have cont : Continuous τ.aux_sym_5421 := by
    unfold AuxStruct239.AuxNs3.aux_sym_5421
    refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
    have L := S.aux_sym_8186 (τ.ok a)
    refine (LipschitzWith.of_dist_le' (K := dist (τ.pt a) ((S.aux_sym_195 _).ν 0))
      fun x z => ?_).continuous
    have h1 := L.aux_sym_2541 x z (τ.pt a) ((S.aux_sym_195 _).ν 0)
    have h2 := L.aux_sym_2541 z x (τ.pt a) ((S.aux_sym_195 _).ν 0)
    rw [L.aux_sym_5405, L.aux_sym_5405] at h1 h2
    change dist ((S.aux_sym_195 (aux_sym_360.fin (τ.u a))).aux_sym_5047 x (τ.pt a))
      ((S.aux_sym_195 (aux_sym_360.fin (τ.u a))).aux_sym_5047 z (τ.pt a)) ≤ _
    rw [Real.dist_eq, abs_le]
    rw [dist_comm z x] at h2
    constructor <;> linarith
  have key : ∀ a : ℝ≥0, -S.D x + τ.aux_sym_5421 x ≤
      τ.bound * aux_sym_2804 x + (τ.aux_sym_5421 x - τ.aux_sym_5421 (S.aux_decl_133 a x)) := fun a => by
    have := bdd _ _ (show S.aux_decl_133 a x ∈ S.aux_decl_379 (2 * a) from S.mem_of_nnreal_lem_6 a x.1 x.2)
    nlinarith [S.aux_sym_1367 a x, mul_le_mul_of_nonneg_left (S.aux_sym_5230 a x) hb]
  have aux_sym_9304 : Tendsto (fun a : ℝ≥0 => τ.bound * aux_sym_2804 x + (τ.aux_sym_5421 x - τ.aux_sym_5421 (S.aux_decl_133 a x))) atTop
      (𝓝 (τ.bound * aux_sym_2804 x)) := by
    have := (tendsto_const_nhds (x := τ.bound * aux_sym_2804 x)).add
      ((tendsto_const_nhds (x := τ.aux_sym_5421 x)).sub ((cont.tendsto x).comp (S.aux_sym_5583 x)))
    rw [sub_self, add_zero] at this
    exact this
  exact ge_of_tendsto aux_sym_9304 (.of_forall key)

theorem aux_lem_286 {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.AuxNs408 (aux_sym_2745 c)) : ∀ (τ : S.aux_decl_135.AuxNs3) (A₀ A₁ : ℝ≥0) (z₀ z₁ aux_sym_2279 y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.aux_decl_379 A₀ → z₁ ∈ S.aux_decl_379 A₀ → aux_sym_2279 ∈ S.aux_decl_379 A₀ → y ∈ S.aux_decl_379 A₁ →
    -S.D y + τ.aux_sym_5421 y + S.aux_sym_1616 a y z₀ + S.aux_sym_1616 b y z₁ + S.aux_sym_1616 c y aux_sym_2279 + S.aux_sym_10956 a c y z₀ ≤
      (aux_sym_360.fin c).depth R * (aux_sym_2804 y * (S.aux_sym_8373 z₀ z₁ aux_sym_2279 + aux_sym_2804 y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.aux_sym_5421 z₀) + (S.D z₁ - τ.aux_sym_5421 z₁) + (S.D aux_sym_2279 - τ.aux_sym_5421 aux_sym_2279)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ aux_sym_2279 y hcop h₀ h₁ hi hy
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have ha : R.AuxNs408 (aux_sym_2745 a) := aux_lem_32608 hc fun i => (hac i).2
  have hb : R.AuxNs408 (aux_sym_2745 b) := aux_lem_32608 hc fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  have aux_sym_7917 := aux_le_lem_8953 S τ
  obtain ⟨ν, hsupp, lim, le⟩ := S.tendsto_eventually_le_lem_3 τ
  obtain ⟨w₀, r₀, e₀, l₀⟩ := S.eq_of_nnreal_lem_419 h₀
  obtain ⟨w₁, r₁, e₁, l₁⟩ := S.eq_of_nnreal_lem_419 h₁
  obtain ⟨wi, aux_sym_4077, aux_sym_1143, li⟩ := S.eq_of_nnreal_lem_419 hi
  obtain ⟨v, aux_sym_9299, ev, lv⟩ := S.eq_of_nnreal_lem_419 hy
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  choose h' aux_sym_9607 aux_sym_10838 h_step_45427 bound using fun i =>
    log_le_of_coprime_lem S.hA.fld_1872 (h i) (le_max_left 1 _) (le_max_left 1 _)
      (z₀ := w₀ i) (z₁ := w₁ i) (aux_sym_2279 := wi i) (y := v i) (ρ₀ := ρ₀ i) (ρ₁ := ρ₁ i)
      (fun k => by fin_cases k; exacts [r₀.1.fin i, r₁.1.fin i, aux_sym_4077.1.fin i, aux_sym_9299.1.fin i])
      (fun k => by
        fin_cases k
        exacts [aux_sym_10033.AuxNs2652.mono (l₀ i) (le_max_right _ _),
          aux_sym_10033.AuxNs2652.mono (l₁ i) (le_max_right _ _),
          aux_sym_10033.AuxNs2652.mono (li i) (le_max_right _ _), aux_sym_10033.AuxNs2652.mono (lv i) (le_max_right _ _)]) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp,
      ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [Filter.eventually_all.2 hcop] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := hsupp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hk (hi k)) hd)
  have hρ : ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (v i) (ρ₁ i) ∧ aux_sym_10033.AuxNs2652 (w₀ i) (ρ₀ i) ∧
      (ρ₁ i : ℝ) ≤ (A₀ + A₁ + 1 : ℝ) * S.lam i ∧ (ρ₀ i : ℝ) ≤ (A₀ + A₁ + 1 : ℝ) * S.lam i := by
    filter_upwards [S.eventually_filter_le_of_tendsto_lem_8 (S.tendsto_nhds_of_nnreal_lem_10 A₁)
        (show (A₁ : ℝ) < A₀ + A₁ + 1 by linarith [A₀.coe_nonneg]),
      S.eventually_filter_le_of_tendsto_lem_8 (S.tendsto_nhds_of_nnreal_lem_10 A₀) (show (A₀ : ℝ) < A₀ + A₁ + 1 by linarith [A₁.coe_nonneg])]
      with i h1 h2
    exact ⟨aux_sym_10033.AuxNs2652.mono (lv i) (le_max_right _ _), aux_sym_10033.AuxNs2652.mono (l₀ i) (le_max_right _ _),
      h1, h2⟩
  have sF : Tendsto (fun i => (-S.d.aux_sym_7532 (ν i) (v i) + S.A.aux_sym_5421 (a i) (v i) (w₀ i) +
      S.A.aux_sym_5421 (b i) (v i) (w₁ i) + S.A.aux_sym_5421 (c i) (v i) (wi i) +
      S.d.aux_sym_8246 (v i) (w₀ i) (ρ₁ i) (ρ₀ i) (c i / a i)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (-(S.ht v - τ.aux_sym_5421 y) + S.aux_sym_1616 a y z₀ + S.aux_sym_1616 b y z₁ +
        S.aux_sym_1616 c y aux_sym_2279 + S.aux_sym_10956 a c y z₀)) :=
    (((((lim y v aux_sym_9299).neg.add (S.tendsto_nhds_lem_163 ha aux_sym_9299 r₀)).add (S.tendsto_nhds_lem_163 hb aux_sym_9299 r₁)).add
      (S.tendsto_nhds_lem_163 hc aux_sym_9299 aux_sym_4077)).add (S.tendsto_nhds_of_eventually_lem_12 hac hc aux_sym_9299 r₀ hρ)).congr fun i => by ring
  have inner : Tendsto (fun i => aux_sym_10020.aux_sym_2804 (v i).aux_sym_2728 / S.lam i *
      (aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 (w₀ i) (w₁ i) (wi i)) / S.lam i + aux_sym_10020.aux_sym_2804 (v i) / S.lam i) +
      9 * ((ρ₁ i : ℝ) / S.lam i) ^ 2) (R.U : Filter ℕ)
      (𝓝 (aux_sym_2804 y * (S.aux_sym_8373 z₀ z₁ aux_sym_2279 + aux_sym_2804 y) + 9 * (A₁ : ℝ) ^ 2)) :=
    ((aux_sym_96.tendsto_nhds_lem_254 aux_sym_9299).2.1.mul ((S.tendsto_nhds_lem_225 r₀ r₁ aux_sym_4077).add (aux_sym_96.tendsto_nhds_lem_254 aux_sym_9299).1)).add
      (((S.tendsto_nhds_of_nnreal_lem_10 A₁).pow 2).const_mul 9)
  have aux_sym_6872 : Tendsto (fun i => (Real.log (c i) * (aux_sym_10020.aux_sym_2804 (v i).aux_sym_2728 *
      (aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 (w₀ i) (w₁ i) (wi i)) + aux_sym_10020.aux_sym_2804 (v i)) + 9 * (ρ₁ i : ℝ) ^ 2) +
      (S.d.aux_sym_7532 (ν i) (w₀ i) + S.d.aux_sym_7532 (ν i) (w₁ i) + S.d.aux_sym_7532 (ν i) (wi i))) /
      ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((aux_sym_360.fin c).depth R * (aux_sym_2804 y * (S.aux_sym_8373 z₀ z₁ aux_sym_2279 + aux_sym_2804 y) + 9 * (A₁ : ℝ) ^ 2) +
        ((S.ht w₀ - τ.aux_sym_5421 z₀) + (S.ht w₁ - τ.aux_sym_5421 z₁) + (S.ht wi - τ.aux_sym_5421 aux_sym_2279)))) := by
    refine (((AuxNs6363.AuxNs408.tendsto_filter_lem_8 hc).1.mul inner).add
      (((lim z₀ w₀ r₀).add (lim z₁ w₁ r₁)).add (lim aux_sym_2279 wi aux_sym_4077))).congr' ?_
    filter_upwards [S.aux_sym_5878] with i hs
    have : (S.lam i : ℝ) ≠ 0 := by linarith [hs.1]
    have : R.J i ≠ 0 := by linarith [hs.2.1]
    field_simp
  refine le_of_forall_pos_le_add fun η hη => ?_
  set K := 3 * (A₀ : ℝ) + A₁
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨δ, hδ, h_step_34687⟩ : ∃ δ : ℝ, 0 < δ ∧ τ.bound * δ ≤ η / 4 := by
    refine ⟨η / 4 / (τ.bound + 1), by positivity, ?_⟩
    have := div_mul_cancel₀ (η / 4) (show τ.bound + 1 ≠ 0 by linarith)
    nlinarith [show 0 < η / 4 / (τ.bound + 1) by positivity]
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) ≤ (K + δ) * S.lam i :=
    S.eventually_filter_le_of_tendsto_lem_8 ((((S.tendsto_nhds_of_nnreal_lem_10 A₀).const_mul 3).add (S.tendsto_nhds_of_nnreal_lem_10 A₁)).congr fun i => by
      simp only [ρ₀, ρ₁]
      push_cast
      ring) (by linarith)
  have h_step_41180 := le h' (fun i => 3 * ρ₀ i + ρ₁ i) (K + δ) (η / 4) (by positivity) (by
    filter_upwards [range, S.eventually_filter_le_lem_97 (K + δ)] with i hr aux_sym_5952
    exact ⟨aux_sym_9607 i, aux_sym_10838 i, aux_sym_5952 _ hr, (h_step_45427 i).trans hr⟩)
  have lim' := le_of_tendsto_of_tendsto sF
      ((aux_sym_6872.add_const (τ.bound * (K + δ) + η / 4)).add_const (η / 4)) (by
    filter_upwards [off, h_step_41180, S.eventually_filter_le_lem_78 (C := S.c₀) (e := K + δ) S.hA.nonneg
        (show 0 < η / 4 by positivity), range, S.aux_lem_21404]
      with i ho he hE hr hs
    have key := bound i ho
    have err := hE _ (Nat.cast_nonneg _) hr
    rw [div_le_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne']
    refine le_trans key ?_
    unfold AuxStruct10.aux_sym_9805
    linarith)
  rw [ev, e₀, e₁, aux_sym_1143] at lim'
  nlinarith [mul_nonneg aux_sym_7917 hK0]

end AuxStruct10

end aux_sym_4249.AuxNs1028
