module

public import Proofs.Topology.PrimeTendstoEventuallyIff
import Proofs.Measure.MeasureIntegrableIntegral25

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
  have part := (d.log_lem_53 one_pos aux_sym_10730 aux_sym_403 my aux_sym_7331).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (aux_sym_279.aux_le_lem_7000 ℓ y z)
  rw [Finset.sum_biUnion fun a _ a' _ ne => hs ne] at part
  refine sub_le_sub_left (le_trans (Finset.sum_le_sum fun a _ => ?_) part) _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [d.aux_le_lem_4988 one_pos aux_sym_10730 aux_sym_403 my aux_sym_7331 ℓ (n a ℓ) (hn a ℓ)])
    (Real.log_natCast_nonneg _)

namespace AuxNs1028

def aux_sym_360.aux_sym_5528 : aux_sym_360 → ℕ → Finset Nat.Primes
  | .fin u, i => AuxStruct10.aux_decl_429 (u i)
  | .inf _, _ => ∅
def aux_sym_360.auxDef_1766 : aux_sym_360 → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem aux_sym_360.AuxNs5081.aux_lem_5133 {R : AuxNs6363} : ∀ {𝔭 𝔮 : aux_sym_360}, 𝔭.AuxNs5081 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.aux_sym_5528 i) (𝔮.aux_sym_5528 i)
  | .fin _, .fin _, h => Filter.Eventually.mono h fun _ hi => Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Finset.disjoint_left.1 hi.disjoint_primeFactors (AuxStruct10.aux_iff_lem_51.1 h₁) (AuxStruct10.aux_iff_lem_51.1 h₂)
  | .fin _, .inf _, _ => .of_forall fun _ => Finset.disjoint_empty_right _
  | .inf _, .fin _, _ => .of_forall fun _ => Finset.disjoint_empty_left _
  | .inf _, .inf _, h => h.elim

namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)

theorem tendsto_nhds_eq_zero_lem : ∀ {𝔭 : aux_sym_360}, 𝔭.AuxNs149 R → ∀ p : (S.aux_sym_195 𝔭).B, ∃ n : S.aux_sym_7939,
    (∀ i ℓ, (S.A.pl ℓ).aux_sym_10069 (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.aux_sym_96 y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.aux_sym_5528 i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.auxDef_1766 * (𝔭.depth R * (S.aux_sym_195 𝔭).aux_sym_5047 x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.aux_lem_26901 h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    rw [aux_sym_360.auxDef_1766, one_mul]
    exact S.tendsto_nhds_of_log_lem_2 h ((S.aux_lem_26901 h).tendsto_fld x y n hy hn)
  | .inf u, _, p => ⟨fun _ _ => AuxNs423.o, fun _ ℓ => (S.A.pl ℓ).aux_eq_zero_lem_1065, fun x y _ => by simp [aux_sym_360.aux_sym_5528, aux_sym_360.auxDef_1766]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem le_of_tendsto_eventually_lem_8 (hy : S.aux_sym_96 y x.1) (hy' : S.aux_sym_96 y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, aux_sym_10033.AuxNs2652 (y i) (c * S.lam i)) (aux_sym_3811 : ∀ i, aux_sym_10033.AuxNs2652 (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.logSumDef_11 (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have small : Tendsto (fun i => -(2 * S.c₀ * c ^ 2) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop R.tendsto_filter_lem_9
  refine le_of_tendsto_of_tendsto small he ?_
  filter_upwards [hE, S.eventually_filter_le_lem_83] with i hi ⟨h₁, h₂⟩
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hρ : (1 : ℝ) ≤ (c * S.lam i : ℕ) := by push_cast; nlinarith
  have box := S.hA.box _ _ 1 _ one_pos hρ (hy.1.fin i) (hy'.1.fin i) (aux_iff_lem_984.2 (int i))
    (aux_iff_lem_984.2 (aux_sym_3811 i))
  push_cast at box hρ
  have log : Real.log (2 * (c * S.lam i) / 1) ≤ 2 * (c * S.lam i) := by
    rw [div_one]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have aux_sym_2476 := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (zero_le_one.trans hρ))
  rw [← mul_div_mul_left _ (R.J i) (by positivity : (S.lam i : ℝ) ^ 2 ≠ 0)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem le_of_tendsto_eventually_lem_9 {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) {u} (hu : 𝔭 = .inf u) (p : (S.aux_sym_195 𝔭).B)
    (hy : S.aux_sym_96 y x.1) (hy' : S.aux_sym_96 y' z.1)
    (int : ∀ i, aux_sym_10033.AuxNs2652 (y i) (c * S.lam i)) (aux_sym_3811 : ∀ i, aux_sym_10033.AuxNs2652 (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.logSumDef_11 (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.aux_sym_195 𝔭).aux_sym_5047 x p + (S.aux_sym_195 𝔭).aux_sym_5047 z p - (S.aux_sym_195 𝔭).aux_sym_5047 (x ⊞ z) p) ≤ e := by
  have hd := h.2.2 u hu
  rw [← le_div_iff₀' hd]
  refine le_of_forall_gt_imp_ge_of_dense fun e' aux_sym_7719 => ?_
  have ev := (S.tendsto_nhds_lem_170 h hd he).eventually_lt_const aux_sym_7719
  subst hu
  have col := (S.aux_lem_29949 h).col x z y y' c e' hy hy' ?_ p
  · linarith
  filter_upwards [hE, ev, h.eventually_filter_lt_lem, S.eventually_filter_le_lem_83] with i hi lt pos ⟨h₁, _⟩
  exact ⟨int i, aux_sym_3811 i, hi.trans ((div_lt_iff₀ (by positivity)).1 lt).le⟩

theorem sum_le_lem_409 {ι : Type} [Fintype ι] {𝔭 : ι → aux_sym_360} (hd : Pairwise fun a a' => (𝔭 a).AuxNs5081 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).auxDef_1766 * f a := by
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  by_cases real : ∃ a u, 𝔭 a = .inf u
  · obtain ⟨a, u, ha⟩ := real
    rw [Finset.sum_eq_single a (fun a' _ ne => ?_) (by simp), ha, aux_sym_360.auxDef_1766, zero_mul, sub_zero]
    · exact h₁ a u ha
    have : (𝔭 a').AuxNs5081 R (𝔭 a) := hd ne
    rw [ha] at this
    cases e' : 𝔭 a' with
    | fin _ => rw [aux_sym_360.auxDef_1766, one_mul, sub_self]
    | inf _ => rw [e'] at this; exact this.elim
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans_le h₀
    cases e' : 𝔭 a with
    | fin _ => rw [aux_sym_360.auxDef_1766, one_mul, sub_self]
    | inf u => exact absurd ⟨a, u, e'⟩ real

variable {ι : Type} [Fintype ι] {𝔭 : ι → aux_sym_360} (h : ∀ a, (𝔭 a).AuxNs149 R)
  (hd : Pairwise fun a a' => (𝔭 a).AuxNs5081 R (𝔭 a')) (p : ∀ a, (S.aux_sym_195 (𝔭 a)).B)
include h hd

theorem sum_le_of_nnreal_lem_2 {a₀ : ℝ≥0} (hx : x ∈ S.aux_decl_379 a₀) (hz : z ∈ S.aux_decl_379 a₀) :
    ∑ a, (𝔭 a).depth R * ((S.aux_sym_195 _).aux_sym_5047 x (p a) + (S.aux_sym_195 _).aux_sym_5047 z (p a) - (S.aux_sym_195 _).aux_sym_5047 (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have hc : a₀ ≤ (⌈a₀⌉₊ + 1 : ℕ) := (Nat.le_ceil a₀).trans (Nat.cast_le.2 (Nat.le_succ _))
  obtain ⟨y, hy, ht, int⟩ := eq_of_nnreal_lem_100 hx hc
  obtain ⟨y', hy', ht', aux_sym_3811⟩ := eq_of_nnreal_lem_100 hz hc
  have hw : S.aux_sym_96 (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (hy.box hy').1
  choose n aux_sym_10069 lim using fun a => S.tendsto_nhds_eq_zero_lem (h a) (p a)
  have aux_sym_9193 : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun a a' => Disjoint ((𝔭 a).aux_sym_5528 i) ((𝔭 a').aux_sym_5528 i) :=
    eventually_all.2 fun a => eventually_all.2 fun a' => eventually_all.2 fun ne => (hd ne).aux_lem_5133
  have hE := aux_sym_9193.mono fun i hi =>
    S.d.log_sum_le_of_finset_lem_12 hi (fun a => n a i) (fun a => aux_sym_10069 a i) (hy.1.fin i) (hy'.1.fin i) (int i) (aux_sym_3811 i)
  have he := ((((aux_sym_7570.tendsto_nhds_le_lem_24 hy.1).1.add (aux_sym_7570.tendsto_nhds_le_lem_24 hy'.1).1).sub (aux_sym_7570.tendsto_nhds_le_lem_24 hw.1).1).sub
    (tendsto_finsetSum Finset.univ fun a _ => ((lim a x y hy).add (lim a z y' hy')).sub (lim a _ _ hw)))
  simp only [← add_div, ← sub_div, ← Finset.sum_div, ← mul_add, ← mul_sub] at he
  have main := sum_le_lem_409 hd _ (le_of_tendsto_eventually_lem_8 hy hy' (Nat.le_add_left _ _) int aux_sym_3811 hE he)
    fun a u ha => le_of_tendsto_eventually_lem_9 (h a) ha (p a) hy hy' int aux_sym_3811 hE he
  linarith [S.aux_le_lem_6301 hw]

theorem sum_le_lem_258 (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.aux_sym_195 _).aux_sym_5047 x (p a) + (S.aux_sym_195 _).aux_sym_5047 z (p a) - (S.aux_sym_195 _).aux_sym_5047 (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have box : Tendsto (fun A => S.aux_decl_133 A x ⊞ S.aux_decl_133 A z) atTop (𝓝 (x ⊞ z)) :=
    (AuxNs4291.continuous_lem_69.tendsto (x, z)).comp (f := fun A => (S.aux_decl_133 A x, S.aux_decl_133 A z))
      ((S.aux_sym_5583 x).prodMk_nhds (S.aux_sym_5583 z))
  have lim := tendsto_finsetSum Finset.univ fun a _ =>
    ((((S.aux_sym_8186 (h a)).tendsto_nhds_of_filter_lem_9 (S.aux_sym_5583 x) (tendsto_const_nhds (x := p a))).add
      ((S.aux_sym_8186 (h a)).tendsto_nhds_of_filter_lem_9 (S.aux_sym_5583 z) (tendsto_const_nhds (x := p a)))).sub
      ((S.aux_sym_8186 (h a)).tendsto_nhds_of_filter_lem_9 box (tendsto_const_nhds (x := p a)))).const_mul ((𝔭 a).depth R)
  rw [le_sub_comm]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  rw [le_sub_comm]
  refine le_of_tendsto lim ?_
  filter_upwards [box.eventually (S.aux_sym_5998 _ r hr)] with A hA
  linarith [sum_le_of_nnreal_lem_2 h hd p (mem_of_nnreal_lem_7 A x) (mem_of_nnreal_lem_7 A z), S.aux_sym_1367 A x, S.aux_sym_1367 A z]

end AuxStruct10
end AuxNs1028
end aux_sym_4249
