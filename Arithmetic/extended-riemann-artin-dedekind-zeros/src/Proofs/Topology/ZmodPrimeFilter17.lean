module
public import Proofs.ZMod.ZmodPrimeNnreal38
public import Proofs.Measure.MeasureZmodPrime16
public import Proofs.Measure.MeasureZmodPrime66
import Proofs.Prime.PrimeNnrealEq4
import Proofs.ZMod.ZmodPrimeNeZero3
import Proofs.Measure.MeasureZmodPrime131
import Proofs.Metric.ZmodPrimeDistEq12
import Proofs.Measure.MeasureFilterEnnrealExists2
import Proofs.Measure.MeasureEventuallyFilter27
import all Proofs.Measure.MeasurePrimeFilter10
import all Proofs.Measure.MeasureEventuallyFilterLe48
@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256

def finsetSumDef_40 (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (aux_sym_231 η l ^ 2 - lo η l ^ 2) / 2
def finsetSumDef_33 (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (aux_sym_231 η l - lo η l)

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def AuxNs1004 (𝒥 : AuxNs1114 W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, aux_sym_231 η l ≤ lam) →
    ∃ ζ : AuxNs1028.AuxNs5297 W n,
    AuxNs1028.ZmodDistNnrealStruct ζ (finsetSumDef_40 η Λ) (finsetSumDef_33 η Λ) lam ∧ AuxNs124 ζ (finsetSumDef_40 η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n))
      (a : σ × Fin n → ℝ≥0),
      AuxNs2909 (fun ω α => E α ω) →
      dist (ζ E a) (AuxNs1028.aux_sym_2084 𝒥 E a) ^ 2 ≤
        n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * aux_sym_197 η))

theorem aux_eq_lem_5299 [W.IsDense] {D : AuxNs413 W} {l : ℝ} (h : aux_sym_1256.aux_sym_5591 p η l)
    (L : AuxNs896 D η l) (n : ℕ) :
    ∃ T : AuxNs218 D n η l, ∀ j, T.G j = (L.G j).up n :=
  aux_sym_5838.aux_lem_6461 h L n

private def aux_sym_7302 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, aux_sym_3054 η l

private theorem aux_lem_23301 : IsOpen (aux_sym_7302 η Λ) :=
  isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem aux_lt_lem_775 {l : ℝ} (h : aux_sym_1256.aux_sym_5591 p η l) :
    0 < (aux_sym_231 η l ^ 2 - lo η l ^ 2) / 2 := by
  have aux_sym_7933 : (0 : ℝ) < l := by linarith [h.aux_decl_269]
  rw [aux_sym_231, lo]; nlinarith [mul_pos (mul_pos aux_sym_7933 aux_sym_7933) h.aux_sym_5940, sq_nonneg (l * η)]

omit [NeZero p] in
private theorem of_nnreal_lem_20 (h : AuxNs4970.AuxNs5211 p η Λ) (aux_sym_8036 : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, aux_sym_231 η l ≤ lam) :
    AuxNs149 p (aux_sym_9676 (aux_sym_7302 η Λ)) lam := by
  refine ⟨of_measurable_lem_2 aux_lem_23301.measurableSet (Set.iUnion₂_subset hI), fun μ => ?_, ?_⟩
  · by_cases hμ : μ ∈ aux_sym_7302 η Λ
    · obtain ⟨l, hl', h_step_19882⟩ := Set.mem_iUnion₂.1 hμ
      rw [aux_sym_9676, Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe]
      exact h_step_19882.2.le.trans (hl l hl')
    · rw [aux_sym_9676, Set.indicator_of_notMem hμ]; exact zero_le
  · have k : integralPrimeNnrealDef p (aux_sym_9676 (aux_sym_7302 η Λ)) (aux_sym_9676 (aux_sym_7302 η Λ)) = _ := (card_i_union_le_of_finset_lem h hl).1
    rw [k]
    exact Finset.sum_pos (fun l hl' => aux_lt_lem_775 (h.par l hl')) aux_sym_8036

open Classical in
private theorem aux_lem_19102 [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
    (h : AuxNs4970.AuxNs5211 p η Λ) (L : ∀ l : Λ, AuxNs896 D η l) (𝒥 : AuxNs1114 W n η Λ)
    (e : ∀ (l : Λ) (j : Fin n) E, AuxNs2909 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
        ((L l).G (j + 1)).up n E) :
    AuxNs1004 𝒥 := by
  intro aux_sym_8036 hI lam hl
  have ok := of_nnreal_lem_20 h aux_sym_8036 hI hl
  obtain ⟨k, k₁, aux_sym_5284⟩ := card_i_union_le_of_finset_lem h hl
  refine ⟨S.aux_sym_113 (aux_sym_9676 (aux_sym_7302 η Λ)) n, by rw [finsetSumDef_40, finsetSumDef_33, ← k, ← k₁]; exact S.aux_sym_9699 ok.pf ok.le,
    by rw [finsetSumDef_40, ← k]; exact S.exact aux_lem_23301 (Set.iUnion₂_subset hI) ok n, fun E a hE => ?_⟩
  rw [S.sum_eq_of_nnreal_finset_lem_6 hI 𝒥 (fun l j E hE => (e l j E hE).trans (S.link η l (h.par l l.2) (hI l l.2)
    (L l) (j + 1) _ (AuxNs4037.aux_lem_6633 (Nat.succ_le_of_lt j.2) hE)).symm) hE a]
  exact (S.dist_sum_le_of_nnreal_lem_3 ok.pf (aux_sym_8188.aux_sym_39 fun l hl => (aux_lem_17675 (hI l hl)).smul _) hE a).trans
    (mul_le_mul_of_nonneg_left aux_sym_5284 (by positivity))

private theorem AuxNs1004.aux_decl_62 (c : Core W) {𝒥 : AuxNs1114 c.W' n η Λ} (h : AuxNs1004 𝒥)
    {h_step_48746 : AuxNs1114 W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a,
      h_step_48746.comb E a = c.aux_decl_62 (𝒥.comb E a)) :
    AuxNs1004 h_step_48746 := by
  intro aux_sym_8036 hI lam hl
  obtain ⟨ζ, hz, hx, hd⟩ := h aux_sym_8036 hI lam hl
  refine ⟨auxDef_12132 c ζ, of_nnreal_lem_42 c hz, AuxNs124.aux_decl_62 c hx, fun E a hE => ?_⟩
  rw [AuxNs1028.aux_sym_2084, e]
  exact (c.aux_lem_6748.dist_eq _ _).symm ▸ hd E a hE

open Classical in
theorem eq_of_finset_lem_204 (W : zmodPrimeDef_17 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η)
    (h4 : η < 1 / 4) (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p)
    (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : AuxNs1114 W n η Λ, (𝒥.zmodDistNnrealDef_4 ∧ AuxNs1004 𝒥) ∧ ∀ l : Λ, ∃ S : AuxNs2966 W n l η,
      ∀ (j : Fin n) E, AuxNs2909 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
        S.aux_decl_62 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := aux_lem_16577 (zmod_ne_zero_of_prime_lem_9 p) W
  obtain ⟨D⟩ := aux_lem_16472 (W := c.W')
  obtain ⟨S⟩ := aux_lem_6710 D hp
  have par : ∀ l ∈ Λ, aux_sym_1256.aux_sym_5591 p η l := fun l hl' =>
    aux_sym_1256.aux_sym_5591.aux_lem_20288 hp h0 h4 (hl l hl').1 (hl l hl').2
  let L : ∀ l : Λ, AuxNs896 D η l := fun l => (aux_lem_16527 (par l l.2)).some
  choose T hT using fun l : Λ => aux_eq_lem_5299 (par l l.2) (L l) n
  obtain ⟨𝒥, aux_sym_3599, unit⟩ := aux_eq_lem_6238 par hd T hp ⟨h0, h4⟩
  obtain ⟨h_step_48746, h_step_34609, he⟩ := c.aux_lem_5180 𝒥 aux_sym_3599
  refine ⟨h_step_48746, ⟨h_step_34609, AuxNs1004.aux_decl_62 c (aux_lem_19102 S ⟨par, hd⟩ L 𝒥
    fun l j E hE => (unit l j E hE).trans (by rw [hT l])) he⟩, fun l => ?_⟩
  let site : AuxNs2966 W n l η :=
    { W := c.W'
      φ := c.φ
      aux_sym_6360 := c.aux_sym_6360 Unit
      aux_sym_5140 := c.g
      fld_208 := c.F
      T := aux_sym_8097 (T l) (par l l.2) }
  refine ⟨site, fun j E hE => ?_⟩
  rw [he]
  exact congrArg c.aux_decl_62 (unit l j E hE)

end Prime

theorem aux_lem_16226 {A : aux_sym_279} (d : AuxNs273 A) {C} (h : d.aux_decl_646 C) :
    auxDef_3341 d fun p _ _ _ 𝒥 => AuxNs1004 (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := eventually_le_lem_24 (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := eventually_filter_le_lem_23 (hc.and ((eventually_le_lem_39 n (by omega : 1 ≤ C₀)).and (eventually_le_lem_51 2 1)))
  refine ⟨max b₀ 2, fun b hb' => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b (le_of_max_le_left hb'), eventually_ge_atTop 7,
    Real.tendsto_log_atTop.eventually_ge_atTop 3] with J aux_sym_5952 h_step_2406 aux_sym_3425 Λ hΛ hdisj
  set η := (Real.log J)⁻¹ ^ 2 with hη
  have aux_sym_6691 : 2 ≤ b := le_of_max_le_right hb'
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have aux_sym_3829 : 9 ≤ Real.log J ^ b := le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) aux_sym_6691)
  have aux_sym_2271 : η < 1 / 4 := by
    rw [hη, inv_pow]; exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; nlinarith)
  have aux_sym_7560 : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ J := fun l hl => by
    have := (aux_sym_5952 l (hΛ l hl).1 (hΛ l hl).2).2.2
    rw [pow_one] at this
    exact ⟨by linarith [(hΛ l hl).1], this⟩
  have ex := fun (p : Nat.Primes) (hp : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    eq_of_finset_lem_204 (A.res p) n η Λ (by positivity) aux_sym_2271
      (fun l hl => ⟨(aux_sym_7560 l hl).1, (aux_sym_7560 l hl).2.trans (hJC.trans hp)⟩) hdisj
      (by exact_mod_cast (show (7 : ℝ) ≤ (p : ℕ) by linarith))
  choose 𝒥 h_step_6528 site h_step_36281 using ex
  refine ⟨𝒥, fun p h h' => h_step_6528 p h h', fun l j z L hz hz' hL => ?_⟩
  have P := aux_sym_5952 l (hΛ l l.2).1 (hΛ l l.2).2
  let 𝒮 : AuxStruct302 A n C₀ ⟨J, l⟩ := fun q => site q.1 q.2.1 q.2.2 l
  have h_step_54901 : 10 * Sc.AuxNs4597 ⟨J, l⟩ n C₀ ≤ z := by
    have h4 : Sc.AuxNs4597 ⟨J, l⟩ n C₀ ≤ ((n + 4) * C₀ + 21) * Real.log J := P.2.1.2.1
    have := mul_le_mul_of_nonneg_right (show (10 * ((n + 4) * C₀ + 21) : ℝ) ≤
      (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) by exact_mod_cast le_max_right _ _)
      (show 0 ≤ Real.log J by linarith)
    linarith
  obtain ⟨y, hy, hlift⟩ := P.1 j 𝒮 z h_step_54901 hz' L hL
  obtain ⟨aux_sym_8494, hcard, h_step_52168⟩ := hlift
  have h_step_17229 : 0 ≤ (l : ℝ) := by linarith [(hΛ l l.2).1]
  refine ⟨y, aux_sym_8494, hy.fin, hy.mean, ?_, ?_, ?_, hcard, fun p h h' hp E I hE h_step_36807 h_step_14086 hpr => ?_⟩
  · exact hy.range.2 _ (by simp only [Sc.t]; linarith)
  · exact (hy.range.mono (show (⟨J, l⟩ : Sc).t + 1 ≤ Real.log J + 2 by
      simp only [Sc.t]; linarith)).1
  · refine hy.ht.trans ?_
    have e : Sc.AuxNs336 ⟨J, l⟩ * (((j : ℕ) + 1 : ℕ) : ℝ) * z =
        (1 + 3 / √(Real.log J)) * (j + 1) * lo η l * aux_sym_197 η * z := by
      simp only [Sc.AuxNs336, Sc.t, Sc.aux_sym_36]; push_cast; ring
    rw [e]
    gcongr
    calc (l : ℝ) ^ c ≤ (Real.log J ^ b) ^ c := pow_le_pow_left₀ h_step_17229 (hΛ l l.2).2 c
      _ = Real.log J ^ (b * c) := (pow_mul _ _ _).symm
      _ ≤ Real.log J ^ _ := pow_le_pow_right₀ (by linarith) (by exact_mod_cast le_max_left _ _)
  · have dep : DependsOn (fun ω => E ω ≠ (L ω : ZMod ((p : ℕ) ^ n))) (I : Set aux_sym_247) :=
      fun ω ω' e => by simp only [iff_of_finset_lem_54.2 h_step_36807 e, iff_of_finset_lem_54.2 h_step_14086 e]
    have hat : aux_sym_7357 ⟨J, l⟩ E L := ⟨hE, by
      simpa [aux_sym_4713, eq_of_finset_lem_196 dep] using hpr⟩
    rw [h_step_36281 p h h' l j E hE]
    refine (h_step_52168 ⟨p, h, h'⟩ hp E hat).trans ?_
    simp only [Sc.aux_sym_5656, Sc.t]
    linarith [show (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 by positivity]

end aux_sym_4249.AuxNs4096
