module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank19
public import Proofs.Finset.LogFinsetSum4
public import Proofs.Finset.ExpLogFinsetEq
public import Proofs.NumberField.NumberFieldValuationFinsetEqZero
public import Proofs.Finset.FinsetSumEq10
public import Proofs.NumberField.NumberFieldFinset6
public import Proofs.NumberField.NumberFieldFinset5
public import Proofs.Finset.FinsetSumLe21
public import Proofs.NumberField.NumberFieldFinsetLe5
public import Proofs.NumberField.NumberFieldFinsetLe6
public import Proofs.NumberField.NumberFieldLogFinsetEq
public import Proofs.NumberField.NumberFieldExpLogEq4
public import Proofs.NumberField.NumberFieldLogFinsetIff
public import Proofs.NumberField.NumberFieldLogFinsetEq4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261
open Finset NumberField IsDedekindDomain AuxNs6555 NumberFieldFinsetNs7
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma aux_lem_10114 {Ω γ : Type} (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (W : Ω → γ) : (μ.aux_decl_2 W).sumDef_69 := by
  refine ⟨NumberFieldFinsetNs4.aux_le_lem_2722 μ hμ W, ?_⟩
  have h := FinsetSumNs2.aux_eq_lem_10979 μ W hμ fun _ => True
  simp only [aux_sym_4778.aux_sym_10912, filter_true] at h
  rw [h]
  exact hμ.2

private lemma aux_eq_lem_1990 (q : HeightOneSpectrum (𝓞 K)) {k : ℤ} {x y : K}
    (h : x - y ∈ auxDef_11150 q k) : auxDef_1106 q k x = auxDef_1106 q k y := by
  ext z
  constructor
  · intro hz
    change z - y ∈ auxDef_11150 q k
    have := (auxDef_11150 q k).add_mem (show z - x ∈ auxDef_11150 q k from hz) h
    rwa [sub_add_sub_cancel] at this
  · intro hz
    change z - x ∈ auxDef_11150 q k
    have := (auxDef_11150 q k).sub_mem (show z - y ∈ auxDef_11150 q k from hz) h
    rwa [sub_sub_sub_cancel_right] at this

private lemma aux_mem_lem_310 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : x ∈ auxDef_1106 q k x := by
  change x - x ∈ auxDef_11150 q k
  rw [sub_self]
  exact (auxDef_11150 q k).zero_mem

private def aux_sym_357 {X : Type} [Zero X] (s : Set X) : X := if h : s.Nonempty then h.some else 0

private lemma aux_mem_lem_1882 {X : Type} [Zero X] {s : Set X} (h : s.Nonempty) : aux_sym_357 s ∈ s := by
  simp only [aux_sym_357, h, ↓reduceDIte]
  exact h.some_mem

private def auxDef_96 (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (v : ℤ × Set K × Set K × Set K × Set K) : ℤ × Set K :=
  (v.1, auxDef_1106 q (lift Δ + v.1) ((aux_sym_357 v.2.2.1 - aux_sym_357 v.2.1) / (aux_sym_357 v.2.2.2.1 - aux_sym_357 v.2.2.2.2)))

private lemma of_finset_lem_375 {P : Finset (HeightOneSpectrum (𝓞 K))} {B C : Finset K} {σ : AuxNs343 K}
    (h_step_30890 : (0 : K) ∉ C) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    {x : (K × K × K) × (K × K × K)}
    (hx : x ∈ ((σ.aux_decl_3 B C).aux_decl_2 fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)).supp)
    (hG : x.1.1 - x.2.1 ∉ auxDef_11150 q (σ.n q + 1)) :
    auxDef_96 q Δ (aux_sym_217 q m Δ x.1.2.2, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        auxDef_1106 q (σ.n q + lift Δ) x.1.2.1, auxDef_1106 q (σ.n q + lift Δ) x.2.2.1) =
      (aux_sym_217 q m Δ x.1.2.2, auxDef_1106 q (lift Δ + aux_sym_217 q m Δ x.1.2.2) x.1.2.2) := by
  obtain ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ := x
  simp only [aux_sym_4778.aux_decl_2, AuxNs343.aux_decl_3, aux_sym_4778.aux_sym_250, mem_filter, mem_product, Prod.mk.injEq] at hx
  obtain ⟨⟨⟨-, -, hc⟩, -⟩, hsum, hres⟩ := hx
  simp only at hG ⊢
  have hc0 : c ≠ 0 := fun h => h_step_30890 (h ▸ hc)
  have h_step_12445 : a - a' ∈ auxDef_11150 q (σ.n q) := (iff_of_finset_lem_59 q σ.n a a' hq).1 (congrFun hres q)
  have ht : a' - a ≠ 0 := by
    intro h
    apply hG
    rw [sub_eq_zero.1 h, sub_self]
    exact (auxDef_11150 q _).zero_mem
  have hn : aux_sym_61 q (a' - a) = σ.n q := by
    rw [aux_eq_lem_10675]
    rcases h_step_12445 with h | h
    · exact absurd (by rw [h]; exact (auxDef_11150 q _).zero_mem) hG
    · by_contra aux_sym_8036
      exact hG (Or.inr (by omega))
  have hlift : 1 ≤ lift Δ := by unfold lift aux_sym_4326; omega
  have he := aux_le_lem_656 q m hΔ c
  set e := aux_sym_217 q m Δ c
  set k := σ.n q + lift Δ
  have hY := aux_mem_lem_1882 ⟨b, aux_mem_lem_310 q k b⟩
  have hY' := aux_mem_lem_1882 ⟨b', aux_mem_lem_310 q k b'⟩
  have hX := aux_mem_lem_1882 ⟨a * c, aux_mem_lem_310 q (k + e) (a * c)⟩
  have hX' := aux_mem_lem_1882 ⟨a' * c, aux_mem_lem_310 q (k + e) (a' * c)⟩
  have ht₀ : (aux_sym_357 (auxDef_1106 q k b) - aux_sym_357 (auxDef_1106 q k b')) - (a' - a) ∈ auxDef_11150 q (σ.n q + lift Δ) := by
    have h1 : (aux_sym_357 (auxDef_1106 q k b) - aux_sym_357 (auxDef_1106 q k b')) - (a' - a) =
        (aux_sym_357 (auxDef_1106 q k b) - b) - (aux_sym_357 (auxDef_1106 q k b') - b') + ((a + b) - (a' + b')) := by ring
    rw [h1, hsum, sub_self, add_zero]
    exact (auxDef_11150 q k).sub_mem hY hY'
  have h_step_22970 : (aux_sym_357 (auxDef_1106 q (k + e) (a' * c)) - aux_sym_357 (auxDef_1106 q (k + e) (a * c))) - (a' - a) * c ∈
      auxDef_11150 q (σ.n q + lift Δ + e) := by
    have h1 : (aux_sym_357 (auxDef_1106 q (k + e) (a' * c)) - aux_sym_357 (auxDef_1106 q (k + e) (a * c))) - (a' - a) * c =
        (aux_sym_357 (auxDef_1106 q (k + e) (a' * c)) - a' * c) - (aux_sym_357 (auxDef_1106 q (k + e) (a * c)) - a * c) := by ring
    rw [h1]
    exact (auxDef_11150 q (k + e)).sub_mem hX' hX
  have hmem := aux_mem_lem_1794 q ht hn hlift hc0 he ht₀ h_step_22970
  simp only [auxDef_96, Prod.mk.injEq, true_and]
  refine aux_eq_lem_1990 q ?_
  have := (auxDef_11150 q (lift Δ + e)).neg_mem hmem
  rwa [neg_sub] at this

private theorem exp_le_of_finset_lem_6 (hE : logDef_2) (hC' : expDef_30) {ε κ aux_sym_2985 h_step_28539 : ℝ} (hκ : 0 < κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : AuxNs343 K} (hB : B.Nonempty)
    (hC : C.Nonempty) (h_step_30890 : (0 : K) ∉ C) (hst : σ.auxDef_8551 P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    (h1 : κ < ((σ.aux_decl_3 B C).aux_decl_2 fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)).aux_sym_10912
      fun p => p.1.1 - p.2.1 ∉ auxDef_11150 q (σ.n q + 1))
    (hy : (σ.aux_decl_3 B C).auxDef_13926 (fun ω => auxDef_1106 q (σ.n q + lift Δ) ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) ≤ aux_sym_2985)
    (hξ : (σ.aux_decl_3 B C).auxDef_13926
      (fun ω => (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ h_step_28539) :
    (κ / 8 * Real.exp (-8 * (2 * aux_sym_2985 + 2 * h_step_28539) / κ)) ^ 2 ≤ σ.auxDef_1209 B C q Δ R₀ := by
  have hμ := NumberFieldFinsetNs4.aux_lem_19987 hst.1.2.1 hB hC
  have hν := aux_lem_10114 (σ.aux_decl_3 B C) hμ fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)
  have aux_sym_4384 := NumberFieldFinsetNs2.le_of_finset_lem_98 hB hC hst q (σ.n q + 1) h1
  have h5 := NumberFieldFinsetNs.le_of_finset_lem_45 hE hB hC hst m hy hξ
  obtain ⟨τ, hτ⟩ := hC' _ _ _ (fun x => x.1.1 - x.2.1 ∉ auxDef_11150 q (σ.n q + 1) ∧ R₀ ≤ σ.aux_sym_10513 C x.1.1 x.1.2.2) _ _ hν
    (by positivity : (0 : ℝ) < κ / 4) h5 aux_sym_4384
  have h_step_26261 : κ / 4 / 2 * Real.exp (-2 * (2 * aux_sym_2985 + 2 * h_step_28539) / (κ / 4)) =
      κ / 8 * Real.exp (-8 * (2 * aux_sym_2985 + 2 * h_step_28539) / κ) := by
    congr 1
    · ring
    · congr 1; field_simp; ring
  rw [h_step_26261] at hτ
  have aux_sym_10106 : κ / 8 * Real.exp (-8 * (2 * aux_sym_2985 + 2 * h_step_28539) / κ) ≤ (σ.aux_decl_3 B C).aux_sym_10912 fun ω =>
      (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (lift Δ + aux_sym_217 q m Δ ω.2.2) ω.2.2) =
        auxDef_96 q Δ (τ (Quotient.mk σ.F (ω.1, ω.2.2), aux_sym_269 P σ.n ω.2.1)) ∧ R₀ ≤ σ.aux_sym_10513 C ω.1 ω.2.2 := by
    rw [← FinsetSumNs2.aux_eq_lem_10979 (σ.aux_decl_3 B C) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) hμ]
    refine hτ.trans (NumberFieldFinsetNs4.aux_le_lem_139 _ hν.1 fun x hx hx' => ?_)
    obtain ⟨⟨aux_sym_7803, hrx⟩, hT⟩ := hx'
    refine ⟨?_, hrx⟩
    rw [← hT]
    exact (of_finset_lem_375 h_step_30890 hq hΔ m hx aux_sym_7803).symm
  obtain ⟨b₀, -, hb⟩ := FinsetSumNs10.le_of_finset_lem_61 σ.A' B C hB fun a b c =>
    (aux_sym_217 q m Δ c, auxDef_1106 q (lift Δ + aux_sym_217 q m Δ c) c) =
      auxDef_96 q Δ (τ (Quotient.mk σ.F (a, c), aux_sym_269 P σ.n b)) ∧ R₀ ≤ σ.aux_sym_10513 C a c
  exact NumberFieldFinsetNs4.le_of_finset_lem_79 hB hC h_step_30890 hst.1 q hΔ m R₀
    (fun f => auxDef_96 q Δ (τ (f, aux_sym_269 P σ.n b₀))) (by positivity) (aux_sym_10106.trans hb)

end AuxNs3019.AuxNs6261

namespace AuxNs3019.AuxNs6261.AuxNs2861
open Finset NumberField IsDedekindDomain
open scoped Classical

theorem aux_le_lem_8388 (t : ℕ) (ht : (1 : ℝ) ≤ t) :
    0 ≤ NumberFieldLogNs2.logDef_12 t ∧ NumberFieldLogNs2.logDef_12 t ≤ 7 * t := by
  unfold NumberFieldLogNs2.logDef_12
  have h1 : 0 ≤ Real.log (2 + 3 * (t : ℝ)) := Real.log_nonneg (by linarith)
  have h2 : Real.log (2 + 3 * (t : ℝ)) ≤ 2 + 3 * t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  constructor <;> linarith

theorem exp_le_lem_144 (t : ℕ) (ε : ℝ) (h_step_215 : 1 ≤ ε * t) :
    1 / (4 * t) * Real.exp (-(84 * (t : ℝ) ^ 3)) ≤ NumberFieldExpNs.expDef_10 ε (1 / t) t := by
  have aux_sym_9449 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have ht : (1 : ℝ) ≤ t := by
    have aux_sym_1982 : t ≠ 0 := by
      rintro rfl
      norm_num at h_step_215
    exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr aux_sym_1982)
  have hinv : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  obtain ⟨h_step_14704, aux_sym_6505⟩ := aux_le_lem_8388 t ht
  have h_step_5667 : NumberFieldExpNs.logDef_12 t = NumberFieldLogNs2.logDef_12 t := rfl
  have hbc : NumberFieldExpNs.auxDef_10256 ε t ≤ 21 * (t : ℝ) ^ 2 := by
    unfold NumberFieldExpNs.auxDef_10256
    rw [h_step_5667]
    have h1 : 2 * NumberFieldLogNs2.logDef_12 t / ε ≤ 2 * NumberFieldLogNs2.logDef_12 t * t := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by linarith)
    have h2 : NumberFieldLogNs2.logDef_12 t * t ≤ 7 * t * t := mul_le_mul_of_nonneg_right aux_sym_6505 aux_sym_9449
    nlinarith
  unfold NumberFieldExpNs.expDef_10
  have e : -4 * NumberFieldExpNs.auxDef_10256 ε t / (1 / (t : ℝ)) = -(4 * t * NumberFieldExpNs.auxDef_10256 ε t) := by
    field_simp
  have e2 : 1 / (4 * (t : ℝ)) = 1 / t / 4 := by ring
  rw [e, e2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h3 := mul_le_mul_of_nonneg_left hbc (by positivity : (0 : ℝ) ≤ 4 * t)
  nlinarith

theorem exp_log_le_lem_80 (t : ℕ) (ε κ : ℝ) (h_step_215 : 1 ≤ ε * t) (h_step_23183 : 1 ≤ κ * t) :
    1 / (2 : ℝ) ^ 2 ^ (200 * t ^ 3) ≤
      (κ / 8 * Real.exp (-8 * (2 * (2 * Real.log 2 / (ε * NumberFieldExpNs.expDef_10 ε (1 / t) t)) + 2 *
          (NumberFieldLogNs2.logDef_12 t +
        (NumberFieldLogNs2.logDef_12 t + 2 * Real.log 2 / (ε * NumberFieldExpNs.expDef_10 ε
            (1 / t) t)) / ε)) / κ)) ^ 2 := by
  have aux_sym_9449 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have aux_sym_1982 : t ≠ 0 := by
    rintro rfl
    norm_num at h_step_215
  have h_step_36773 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr aux_sym_1982
  have ht : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr h_step_36773
  have h_step_3332 : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  have h_step_26930 : 1 / κ ≤ t := by rw [div_le_iff₀ hκ]; linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (84 * (t : ℝ) ^ 3) := ⟨_, rfl⟩
  have aux_sym_4735 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have hs := exp_le_lem_144 t ε h_step_215
  have h_step_9078 : Real.exp (-(84 * (t : ℝ) ^ 3)) = 1 / E := by rw [hE, Real.exp_neg, one_div]
  rw [h_step_9078] at hs
  set sF := NumberFieldExpNs.expDef_10 ε (1 / t) t with hsF
  set L := NumberFieldLogNs2.logDef_12 t with hL
  obtain ⟨h_step_14704, aux_sym_6505⟩ := aux_le_lem_8388 t ht
  have hs0 : 0 < 1 / (4 * t) * (1 / E) := by positivity
  have h_step_27719 : 0 < sF := lt_of_lt_of_le hs0 hs
  have aux_sym_7560 := Real.log_two_gt_d9
  have h_step_24669 := Real.log_two_lt_d9
  set aux_sym_2985 := 2 * Real.log 2 / (ε * sF) with h_step_53928
  have h_step_22594 : 0 ≤ aux_sym_2985 := div_nonneg (by linarith) (by positivity)
  have h_step_5065 : aux_sym_2985 ≤ 8 * (t : ℝ) ^ 2 * E := by
    have hden : 1 / (4 * (t : ℝ) ^ 2 * E) ≤ ε * sF := by
      have h1 : 1 / (t : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (4 * (t : ℝ) ^ 2 * E) = 1 / t * (1 / (4 * t) * (1 / E)) := by field_simp
        _ ≤ ε * sF := mul_le_mul h1 hs hs0.le hε.le
    have aux_sym_3753 : 1 ≤ 4 * (t : ℝ) ^ 2 * E * (ε * sF) := by
      rw [div_le_iff₀ (by positivity)] at hden
      linarith
    rw [h_step_53928, div_le_iff₀ (by positivity)]
    nlinarith
  have h_step_11115 : (L + aux_sym_2985) / ε ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := by
    calc (L + aux_sym_2985) / ε = (L + aux_sym_2985) * (1 / ε) := by ring
      _ ≤ (L + aux_sym_2985) * t := mul_le_mul_of_nonneg_left    h_step_3332 (by linarith)
      _ ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := mul_le_mul_of_nonneg_right (by linarith) aux_sym_9449
  have h_step_7828 : 0 ≤ (L + aux_sym_2985) / ε := div_nonneg (by linarith) hε.le
  have aux_sym_4050 : (t : ℝ) ≤ (t : ℝ) ^ 3 := le_self_pow₀ ht (by norm_num)
  have aux_sym_393 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := pow_le_pow_right₀ ht (by norm_num)
  have aux_sym_4785 : (t : ℝ) ≤ (t : ℝ) ^ 4 := le_self_pow₀ ht (by norm_num)
  have aux_sym_5044 : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 3 * E := le_mul_of_one_le_right (by positivity) aux_sym_4735
  have hA2 : (t : ℝ) ^ 2 * E ≤ (t : ℝ) ^ 3 * E := mul_le_mul_of_nonneg_right aux_sym_393 (by linarith)
  set X := 2 * aux_sym_2985 + 2 * (L + (L + aux_sym_2985) / ε) with hX
  have h_step_54353 : 0 ≤ X := by rw [hX]; linarith
  have h_step_53387 : X ≤ 60 * (t : ℝ) ^ 3 * E := by
    have h1 : (7 * t + 8 * (t : ℝ) ^ 2 * E) * t = 7 * (t : ℝ) ^ 2 + 8 * ((t : ℝ) ^ 3 * E) := by ring
    rw [hX]
    nlinarith
  have aux_sym_2947 : E ≤ (2 : ℝ) ^ (122 * t ^ 3) := by
    have e : (2 : ℝ) ^ (122 * t ^ 3) = Real.exp (((122 * t ^ 3 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hE, e, Real.exp_le_exp]
    push_cast
    have : (0 : ℝ) ≤ (t : ℝ) ^ 3 := by positivity
    nlinarith
  have aux_sym_1276 : 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ (200 * t ^ 3) := by
    have h4 : t ^ 4 ≤ 2 ^ (4 * t) := by
      rw [pow_mul', ]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
    have h3 : t ≤ t ^ 3 := Nat.le_self_pow (by norm_num) t
    have h31 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ h_step_36773
    calc 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ 11 * 2 ^ (4 * t) * 2 ^ (122 * t ^ 3) := by
          gcongr
          norm_num
      _ = 2 ^ (11 + 4 * t + 122 * t ^ 3) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (200 * t ^ 3) := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have h_step_38824 : (2048 : ℝ) * (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by exact_mod_cast aux_sym_1276
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by positivity
  have key : 16 * (t : ℝ) + 16 * t * X ≤ (2 : ℝ) ^ (200 * t ^ 3) * Real.log 2 := by
    have hX' : 16 * (t : ℝ) * X ≤ 16 * t * (60 * (t : ℝ) ^ 3 * E) := mul_le_mul_of_nonneg_left h_step_53387 (by positivity)
    have hT : (t : ℝ) ≤ (t : ℝ) ^ 4 * E := aux_sym_4785.trans (le_mul_of_one_le_right (by positivity) aux_sym_4735)
    have hB : (t : ℝ) ^ 4 * E ≤ (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) := mul_le_mul_of_nonneg_left aux_sym_2947 (by positivity)
    have e : 16 * (t : ℝ) * (60 * (t : ℝ) ^ 3 * E) = 960 * ((t : ℝ) ^ 4 * E) := by ring
    nlinarith
  have hy : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ κ / 8 * Real.exp (-8 * X / κ) := by
    have h1 : 1 / (8 * (t : ℝ)) ≤ κ / 8 := by
      have : 1 / (t : ℝ) ≤ κ := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (8 * (t : ℝ)) = 1 / t / 8 := by ring
        _ ≤ κ / 8 := by gcongr
    have h2 : -(8 * t * X) ≤ -8 * X / κ := by
      have : 8 * X * (1 / κ) ≤ 8 * X * t := mul_le_mul_of_nonneg_left h_step_26930 (by linarith)
      have e : -8 * X / κ = -(8 * X * (1 / κ)) := by ring
      rw [e]
      linarith
    have h3 : Real.exp (-(8 * (t : ℝ))) ≤ 1 / (8 * t) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have := Real.add_one_le_exp (8 * (t : ℝ))
      linarith
    calc Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ Real.exp (-(8 * (t : ℝ)) + -(8 * t * X)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(8 * (t : ℝ))) * Real.exp (-(8 * t * X)) := Real.exp_add _ _
      _ ≤ κ / 8 * Real.exp (-8 * X / κ) :=
          mul_le_mul (h3.trans h1) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
  have e1 : (1 : ℝ) / 2 ^ 2 ^ (200 * t ^ 3) = Real.exp (-(((2 ^ (200 * t ^ 3) : ℕ) : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
  have e2 : ((2 ^ (200 * t ^ 3) : ℕ) : ℝ) = (2 : ℝ) ^ (200 * t ^ 3) := by push_cast; ring
  have aux_sym_7858 : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2)) =
      Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e1, e2, aux_sym_7858]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hy 2

theorem aux_lem_20609 : numberFieldFinsetDef_16 := by
  intro t ε κ h_step_215 h_step_23183 hA R₀ K _ _ P A B C σ hB hC h_step_30890 hst q hq Δ m aux_sym_9897
  have hE : logDef_2 := aux_sym_1560
  have hC' : expDef_30 := aux_sym_7682 aux_sym_1560
  have aux_sym_9449 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have aux_sym_1982 : t ≠ 0 := by
    rintro rfl
    norm_num at h_step_215
  have hK₁ : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero aux_sym_1982
  have hκ₁ : (0 : ℝ) < 1 / t := by positivity
  set aux_sym_2985 := 2 * Real.log 2 / (ε * NumberFieldExpNs.expDef_10 ε (1 / t) t) with h_step_53928
  set h_step_28539 := NumberFieldLogNs2.logDef_12 t + (NumberFieldLogNs2.logDef_12 t + aux_sym_2985) / ε with h_step_11115
  have h_step_38416 : q ∈ P := (mem_filter.1 hq).1
  have h1 := AuxNs5193.NumberFieldLogNs3.lt_of_finset_lem_3 hA hB hC hst h_step_38416
  obtain ⟨x₀, hx₀⟩ := NumberFieldExpNs.le_of_finset_lem_85 hE hC' hε hκ₁ hK₁ hB hC h_step_30890 hst h_step_38416 aux_sym_9897
  have hpos : 0 < NumberFieldExpNs.expDef_10 ε (1 / t) t := by
    unfold NumberFieldExpNs.expDef_10; positivity
  have hy := NumberFieldLogNs.log_le_of_finset_lem_8 hE hε hpos hB hC hst h_step_38416 aux_sym_9897.1 x₀ hx₀
  have hξ := NumberFieldLogNs2.le_of_finset_lem_9 hE hε hK₁ hB hC h_step_30890 hst h_step_38416 aux_sym_9897 hy
  exact (exp_log_le_lem_80 t ε κ h_step_215 h_step_23183).trans (exp_le_of_finset_lem_6 hE hC' hκ hB hC h_step_30890 hst h_step_38416 aux_sym_9897.1 m h1 hy hξ)


end AuxNs3019.AuxNs6261.AuxNs2861
