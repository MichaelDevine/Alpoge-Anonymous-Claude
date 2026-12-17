module
public import Proofs.ZMod.ZmodPrimeNnreal15
public import Proofs.Measure.MeasureZmodPrime16
public import Proofs.Measure.MeasureZmodPrime7
import Proofs.Prime.PrimeNnrealEq
import Proofs.ZMod.ZmodPrimeFinsetNeZero
import Proofs.Measure.MeasureZmodPrime45
import Proofs.Metric.ZmodPrimeDistEq
import Proofs.Measure.MeasureFilterEnnrealExists
import Proofs.Measure.MeasureEventuallyFilter11
import all Proofs.Measure.MeasurePrimeFilter
import all Proofs.Measure.MeasureEventuallyFilterLe11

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
  Λ.Nonempty → (∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, aux_sym_231 η l ≤ lam) → ∃ ζ : AuxNs1028.AuxNs5297 W n,
    AuxNs1028.ZmodDistNnrealStruct ζ (finsetSumDef_40 η Λ) (finsetSumDef_33 η Λ) lam ∧ AuxNs124 ζ (finsetSumDef_40 η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
      AuxNs2909 (fun ω α => E α ω) →
      dist (ζ E a) (AuxNs1028.aux_sym_2084 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * aux_sym_197 η))

set_option linter.unusedSectionVars false in
theorem aux_eq_lem_5299 [W.IsDense] {D : AuxNs413 W} {l : ℝ} (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l) (n : ℕ) :
    ∃ T : AuxNs218 D n η l, ∀ j, T.G j = (L.G j).up n :=
  aux_sym_5838.aux_lem_6461 h L n

private def aux_sym_7302 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, aux_sym_3054 η l

private theorem aux_lem_23301 : IsOpen (aux_sym_7302 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem aux_subset_lem_109 (hI : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) : aux_sym_7302 η Λ ⊆ aux_decl_165 p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem aux_lt_lem_591 (h : AuxNs4970.AuxNs5211 p η Λ) (aux_sym_8036 : Λ.Nonempty) : 0 < finsetSumDef_40 η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) aux_sym_8036
  obtain ⟨-, aux_sym_5940, aux_sym_2271, aux_sym_1247, -⟩ := h.par l hl
  have aux_sym_10720 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have aux_sym_4443 : lo η l < aux_sym_231 η l := by rw [lo, aux_sym_231]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem of_nnreal_lem_20 (h : AuxNs4970.AuxNs5211 p η Λ) (aux_sym_8036 : Λ.Nonempty) (hI : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, aux_sym_231 η l ≤ lam) : AuxNs149 p (aux_sym_9676 (aux_sym_7302 η Λ)) lam where
  pf := of_measurable_lem_2 aux_lem_23301.measurableSet (aux_subset_lem_109 hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, h_step_19986, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l h_step_19986))
  pos := (card_i_union_le_of_finset_lem h hl).1 ▸ aux_lt_lem_591 h aux_sym_8036

open Classical in
private theorem aux_lem_19102 [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) (h : AuxNs4970.AuxNs5211 p η Λ)
    (L : ∀ l : Λ, AuxNs896 D η l) (𝒥 : AuxNs1114 W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, AuxNs2909 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    AuxNs1004 𝒥 := by
  intro aux_sym_8036 hI lam hl
  have ok := of_nnreal_lem_20 h aux_sym_8036 hI hl
  obtain ⟨aux_sym_10288, aux_sym_4666, aux_sym_3679⟩ := card_i_union_le_of_finset_lem h hl
  have zeta := S.aux_sym_9699 (n := n) ok.pf ok.le
  have exact := S.exact aux_lem_23301 (aux_subset_lem_109 hI) ok n
  rw [aux_sym_7302, aux_sym_10288] at zeta exact
  rw [aux_sym_4666] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, AuxNs2909 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (aux_sym_6937 η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (AuxNs4037.aux_lem_6633 j.2 hE)).symm
  have steps : aux_sym_8188 p (∑ l ∈ Λ, (lo η l).toNNReal • aux_sym_6937 η l) := aux_sym_8188.aux_sym_39 fun l hl => (aux_lem_17675 (hI l hl)).smul _
  rw [S.sum_eq_of_nnreal_finset_lem_6 hI 𝒥 link hE a]
  exact (S.dist_sum_le_of_nnreal_lem_3 ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left aux_sym_3679 (by positivity))

private theorem AuxNs1004.aux_decl_62 (c : Core W) {𝒥 : AuxNs1114 c.W' n η Λ} (h : AuxNs1004 𝒥) {h_step_48746 : AuxNs1114 W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a, h_step_48746.comb E a = c.aux_decl_62 (𝒥.comb E a)) :
    AuxNs1004 h_step_48746 := by
  intro aux_sym_8036 hI lam hl
  obtain ⟨ζ, zeta, exact, aux_sym_3679⟩ := h aux_sym_8036 hI lam hl
  refine ⟨auxDef_12132 c ζ, of_nnreal_lem_42 c zeta, exact.aux_decl_62 c, fun E a hE => ?_⟩
  have aux_sym_2084 : AuxNs1028.aux_sym_2084 h_step_48746 E a = c.aux_decl_62 (AuxNs1028.aux_sym_2084 𝒥 E a) := e _ _
  rw [aux_sym_2084]
  exact (congrArg (· ^ 2) (c.aux_lem_6748.dist_eq _ _)).trans_le (aux_sym_3679 E a hE)

open Classical in
theorem eq_of_finset_lem_204 (W : zmodPrimeDef_17 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : AuxNs1114 W n η Λ, (𝒥.zmodDistNnrealDef_4 ∧ AuxNs1004 𝒥) ∧ ∀ l : Λ, ∃ S : AuxNs2966 W n l η, ∀ (j : Fin n) E, AuxNs2909 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.aux_decl_62 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := aux_lem_16577 (zmod_ne_zero_of_prime_lem_9 p) W
  obtain ⟨D⟩ := aux_lem_16472 (W := c.W')
  obtain ⟨S⟩ := aux_lem_6710 D hp
  have h : ∀ l ∈ Λ, aux_sym_1256.aux_sym_5591 p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, AuxNs896 D η l := fun l => (aux_lem_16527 (h l l.2)).some
  choose T hT using fun l : Λ => aux_eq_lem_5299 (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := aux_eq_lem_6238 h hd T hp ⟨h0, h4⟩
  obtain ⟨h_step_48746, hK', e'⟩ := c.aux_lem_5180 𝒥 hK
  have ex : AuxNs1004 𝒥 := aux_lem_19102 S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨h_step_48746, ⟨hK', ex.aux_decl_62 c e'⟩, fun l => ⟨⟨c.W', c.φ, c.aux_sym_6360 Unit, c.g, c.F, aux_sym_8097 (T l) (h l l.2)⟩,
    fun j E hE => (e' _ _).trans (congrArg c.aux_decl_62 (e l j E hE))⟩⟩
end Prime

theorem aux_lem_16226 {A : aux_sym_279} (d : AuxNs273 A) {C} (h : d.aux_decl_646 C) :
    auxDef_3341 d fun p _ _ _ 𝒥 => AuxNs1004 (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := eventually_le_lem_24 (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := eventually_filter_le_lem_23 (hc.and ((eventually_le_lem_39 n (C₀ := C₀) (by omega)).and (eventually_lem_13.and (eventually_le_lem_51 2 1))))
  refine ⟨b₀, fun b hb₀ => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b hb₀, eventually_ge_atTop (7 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 3]
    with J H aux_sym_5952 ht Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have aux_sym_600 : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    eq_of_finset_lem_204 (p := p) (A.res p) n _ Λ hη aux_sym_600 (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (aux_sym_5952.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.AuxNs4597 ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, aux_sym_8494, h_step_21078, h_step_52168⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, aux_sym_8494, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, h_step_21078, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.AuxNs336, Sc.t, Sc.aux_sym_36]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_step_32633 : DependsOn (fun ω => E ω ≠ aux_sym_4713 _ L ω) (I : Set aux_sym_247) := fun ω ω' hω => by
      simp only [aux_sym_4713, iff_of_finset_lem_54.2 hI hω, iff_of_finset_lem_54.2 hI' hω]
    have := h_step_52168 ⟨p, h₁, h₂⟩ hp E ⟨hE, (eq_of_finset_lem_196 h_step_32633).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.aux_sym_5656, Sc.t]; linarith)

end aux_sym_4249.AuxNs4096
