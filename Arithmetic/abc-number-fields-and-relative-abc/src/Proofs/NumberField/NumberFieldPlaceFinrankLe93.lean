import Proofs.NumberField.NumberFieldPlaceMvpolyLe87
import Proofs.NumberField.NumberFieldPlaceFinrank70
import Proofs.WittVector.WittNumberFieldPlaceMem
import Proofs.NumberField.NumberFieldFinrankLogLe25

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6557
open NumberField Module aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_4157 (ht)

namespace AuxNs4001

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_6563 (F : Type) [Field F] [NumberField F] : 1 ≤ aux_sym_7889 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h1 : 0 ≤ Real.log (finrank ℚ F : ℝ) := Real.log_nonneg hd
  have h2 := aux_le_lem_9731 F
  unfold aux_sym_7889
  nlinarith

theorem aux_sym_8418 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h := Height.logHeight₁_mul_le x y
  rw [← aux_sym_5681.AuxNs278.AuxNs4252.finrank_lem_9, ← aux_sym_5681.AuxNs278.AuxNs4252.finrank_lem_9,
    ← aux_sym_5681.AuxNs278.AuxNs4252.finrank_lem_9, ← mul_add] at h
  exact le_of_mul_le_mul_left h hd

theorem aux_eq_lem_12976 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have h := Height.logHeight₁_pow x n
  rw [← aux_sym_5681.AuxNs278.AuxNs4252.finrank_lem_9, ← aux_sym_5681.AuxNs278.AuxNs4252.finrank_lem_9] at h
  apply mul_left_cancel₀ hd
  rw [h]; ring

theorem aux_le_lem_9477 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  exact (aux_sym_8418 x y⁻¹).trans_eq (by rw [(aux_sym_5681.AuxNs278.aux_lem_5927 F).1 y])

theorem aux_le_lem_1580 (x y : 𝓞 F) : aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := ((aux_sym_5167.V.aux_sym_309.aux_lem_23513 F).2 x y).1

theorem aux_le_lem_2234 (x : 𝓞 F) (n : ℕ) : aux_sym_2211 (x ^ n) ≤ n * aux_sym_2211 x := by
  induction n with
  | zero =>
    have h := ((aux_sym_5167.V.aux_sym_309.aux_lem_23513 F).2 x x).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one] at h
    simp [h, aux_sym_5167.aux_sym_17]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [aux_le_lem_1580 (x ^ n) x]

theorem card_sum_le_lem_12 {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, aux_sym_2211 (g i) ≤ B) :
    aux_sym_2211 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((aux_sym_5167.V.aux_sym_309.aux_lem_23513 F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, aux_sym_5167.aux_sym_17, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((aux_sym_5167.V.aux_sym_309.aux_lem_23513 F).2 (g a) (∑ i ∈ s, g i)).2.1
    push_cast
    have h4 : max (aux_sym_2211 (g a)) (aux_sym_2211 (∑ i ∈ s, g i)) ≤ B + s.card :=
        max_le (by linarith [s.card.cast_nonneg (α := ℝ)]) h2
    linarith

theorem log_lem_31 {x : F} (hx : x ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w x)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
  intro h
  apply hw
  simp only at h ⊢
  rw [h, Real.log_one]

theorem aux_le_lem_2688 {a b e g A' s c' : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A') (hb : 0 ≤ b) (hb' : b ≤ s)
    (he : 0 ≤ e)
    (aux_sym_7719 : e ≤ s) (hg : 0 ≤ g) (hg' : g ≤ c') : a * b * e * g ≤ A' * s ^ 2 * c' := by
  have h1 : a * b ≤ A' * s := mul_le_mul ha' hb' hb (ha.trans ha')
  have h2 : a * b * e ≤ A' * s * s := mul_le_mul h1 aux_sym_7719 he (by nlinarith)
  have h3 : a * b * e * g ≤ A' * s * s * c' :=
    mul_le_mul h2 hg' hg (mul_nonneg (mul_nonneg (ha.trans ha') (hb.trans hb')) (hb.trans hb'))
  linarith

theorem lt_of_place_lem_2 (w : FinitePlace F) {x : F} (hx : x ≠ 0) : 0 < w x :=
  (by positivity : 0 ≤ w x).lt_of_ne (Ne.symm (by simpa using hx))

omit [NumberField F] in
theorem lt_of_place_lem_24 (v : InfinitePlace F) {x : F} (hx : x ≠ 0) : 0 < v x :=
  (by positivity : 0 ≤ v x).lt_of_ne (Ne.symm (by simpa using hx))

theorem place_log_le_of_finset_lem {φ : Type} [Fintype φ] (A : ℕ) (R : ℝ) {U Θ : F} {n β : φ → F}
    (b : FinitePlace F → φ)
    (hU : U ≠ 0) (hΘ : Θ ≠ 0) (hn : ∀ f, n f ≠ 0) (hβ : ∀ f, β f ≠ 0)
    (aux_sym_2075 : ∀ w : FinitePlace F, w (U * (n (b w) ^ A / (β (b w) * Θ))) ≤ 1)
    (hfin : ∀ f (S : Finset (FinitePlace F)), (∀ w ∈ S, b w = f) → ∑ w ∈ S,
        -Real.log (w (n f)) ≤ R) :
    ∑ᶠ w : FinitePlace F, Real.log (w U) ≤
      A * (Fintype.card φ * R) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))) +
        ∑ᶠ w : FinitePlace F, Real.log (w Θ) := by
  classical
  set S : Finset (FinitePlace F) := (log_lem_31 hU).toFinset ∪
      (log_lem_31 hΘ).toFinset ∪
    Finset.univ.biUnion fun f => (log_lem_31 (hβ f)).toFinset with hS
  have hsU : Function.support (fun w : FinitePlace F => Real.log (w U)) ⊆ S :=
      fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _
        (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hw)))
  have h_step_56017 : Function.support (fun w : FinitePlace F => Real.log (w Θ)) ⊆ S :=
      fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _
        (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw)))
  have h_step_9443 : Function.support (fun w : FinitePlace F => Real.log (w (β (b w)))) ⊆ S := fun w hw =>
    Finset.mem_coe.2 (by
      rw [hS]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b w, Finset.mem_univ _,
        (Set.Finite.mem_toFinset (log_lem_31 (hβ (b w)))).2 hw⟩))
  rw [finsum_eq_sum_of_support_subset _ hsU, finsum_eq_sum_of_support_subset _ h_step_9443,
    finsum_eq_sum_of_support_subset _ h_step_56017]
  have aux_sym_2202 : ∀ w : FinitePlace F, Real.log (w U) ≤
      -(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ) := fun w => by
    have h1 := aux_sym_2075 w
    have hU' := lt_of_place_lem_2 w hU
    have hn' := lt_of_place_lem_2 w (hn (b w))
    have hβ' := lt_of_place_lem_2 w (hβ (b w))
    have h_step_42604 := lt_of_place_lem_2 w hΘ
    simp only [map_mul, map_div₀, map_pow] at h1
    have h2 : Real.log (w U * (w (n (b w)) ^ A / (w (β (b w)) * w Θ))) ≤ 0 :=
      Real.log_nonpos (by positivity) h1
    rw [Real.log_mul hU'.ne' (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_pow,
      Real.log_mul hβ'.ne' h_step_42604.ne'] at h2
    linarith
  have hsum : -∑ w ∈ S, Real.log (w (n (b w))) ≤ Fintype.card φ * R := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_fiberwise S b]
    calc ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n (b w)))
        = ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n f)) :=
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun w hw => by
            rw [(Finset.mem_filter.1 hw).2]
      _ ≤ ∑ _f : φ, R := Finset.sum_le_sum fun f _ => hfin f _ fun w hw =>
          (Finset.mem_filter.1 hw).2
      _ = Fintype.card φ * R := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  calc ∑ w ∈ S, Real.log (w U)
      ≤ ∑ w ∈ S, (-(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ)) :=
        Finset.sum_le_sum fun w _ => aux_sym_2202 w
    _ = A * -∑ w ∈ S, Real.log (w (n (b w))) + ∑ w ∈ S, Real.log (w (β (b w))) +
        ∑ w ∈ S, Real.log (w Θ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            ← Finset.mul_sum]; ring
    _ ≤ A * (Fintype.card φ * R) + ∑ w ∈ S, Real.log (w (β (b w))) + ∑ w ∈ S, Real.log (w Θ) := by
        gcongr

theorem aux_le_lem_7862 {A k p c E J : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hE : 1 ≤ E)
    (h_step_43513 : E ≤ J) :
    p * (A * ((k * c + 2) * J) + c * J +
        ((p + 2) * E + A * ((k * c + 2) * J) + (p * c + 2) * J + p) +
        (p * c + 2) * J) + (p + 5) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (k * c + 2) * J ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (p + 2) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      4 * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E ∧
      (p + 2) * E + 2 * A * p * E + 2 * A ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E := by
  set K := (A + 2) * (k + p + 2) ^ 2 * (c + 1) with hK
  have h_step_35628 : 0 ≤ J := by linarith
  have h_step_4308 : 0 ≤ E := by linarith
  have hA' : A ≤ A + 2 := by linarith
  have h_step_32508 : (1 : ℝ) ≤ A + 2 := by linarith
  have aux_sym_1427 : k ≤ k + p + 2 := by linarith
  have hps : p ≤ k + p + 2 := by linarith
  have h1s : (1 : ℝ) ≤ k + p + 2 := by linarith
  have hcc : c ≤ c + 1 := by linarith
  have h_step_52498 : (1 : ℝ) ≤ c + 1 := by linarith
  have m1 := aux_le_lem_2688 hA hA' hp hps hk aux_sym_1427 hc hcc
  have aux_sym_1112 := aux_le_lem_2688 hA hA' hp hps zero_le_one h1s zero_le_one h_step_52498
  have aux_sym_9946 := aux_le_lem_2688 zero_le_one h_step_32508 hp hps zero_le_one h1s hc hcc
  have aux_sym_3185 := aux_le_lem_2688 zero_le_one h_step_32508 hp hps hp hps zero_le_one h_step_52498
  have aux_sym_8362 := aux_le_lem_2688 zero_le_one h_step_32508 hp hps hp hps hc hcc
  have aux_sym_4723 := aux_le_lem_2688 zero_le_one h_step_32508 hp hps zero_le_one h1s zero_le_one h_step_52498
  have aux_sym_6905 := aux_le_lem_2688 zero_le_one h_step_32508 zero_le_one h1s zero_le_one h1s zero_le_one h_step_52498
  have aux_sym_9427 := aux_le_lem_2688 zero_le_one h_step_32508 hk aux_sym_1427 zero_le_one h1s hc hcc
  rw [← hK] at m1 aux_sym_1112 aux_sym_9946 aux_sym_3185 aux_sym_8362 aux_sym_4723 aux_sym_6905 aux_sym_9427
  have e1 : p * (p + 2) * E ≤ p * (p + 2) * J := mul_le_mul_of_nonneg_left h_step_43513 (by positivity)
  have e2 : (p + 5) * E ≤ (p + 5) * J := mul_le_mul_of_nonneg_left h_step_43513 (by positivity)
  have aux_sym_7858 : p * p ≤ p * p * J := le_mul_of_one_le_right (by positivity) (by linarith)
  have aux_sym_755 : (p + 2) * E ≤ (p + 2) * J := mul_le_mul_of_nonneg_left h_step_43513 (by positivity)
  have aux_sym_6595 : 2 * A ≤ 2 * A * E := le_mul_of_one_le_right (by positivity) hE
  have aux_sym_7167 := mul_le_mul_of_nonneg_right m1 h_step_35628
  have aux_sym_4350 := mul_le_mul_of_nonneg_right aux_sym_1112 h_step_35628
  have aux_sym_725 := mul_le_mul_of_nonneg_right aux_sym_9946 h_step_35628
  have aux_sym_5151 := mul_le_mul_of_nonneg_right aux_sym_3185 h_step_35628
  have h_step_51152 := mul_le_mul_of_nonneg_right aux_sym_8362 h_step_35628
  have h_step_48002 := mul_le_mul_of_nonneg_right aux_sym_4723 h_step_35628
  have h_step_32305 := mul_le_mul_of_nonneg_right aux_sym_6905 h_step_35628
  have h_step_15811 := mul_le_mul_of_nonneg_right aux_sym_9427 h_step_35628
  have f2 := mul_le_mul_of_nonneg_right aux_sym_1112 h_step_4308
  have aux_sym_2362 := mul_le_mul_of_nonneg_right aux_sym_4723 h_step_4308
  have aux_sym_6272 := mul_le_mul_of_nonneg_right aux_sym_6905 h_step_4308
  have g2 : A * 1 * 1 * 1 ≤ K := aux_le_lem_2688 hA hA' zero_le_one h1s zero_le_one h1s zero_le_one h_step_52498
  have h_step_54695 := mul_le_mul_of_nonneg_right g2 h_step_4308
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end AuxNs4001

open AuxNs4001 in
theorem aux_lem_4137 : AuxNs4001 := by
  classical
  intro hden hdom h_step_50760 ζ φ _ _ A C F _ _ J z β a b aux_sym_5952 hz hβ hzb hza
  have aux_sym_4735 := aux_le_lem_6563 F
  have hJ1 : 1 ≤ J := aux_sym_4735.trans aux_sym_5952
  have h_step_35628 : 0 ≤ J := by linarith
  have hc0 : 0 ≤ max C 0 := le_max_right _ _
  have h_step_10688 : C ≤ max C 0 := le_max_left _ _
  have aux_sym_6653 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have aux_sym_1439 : ∀ f i, ht (z f i) ≤ max C 0 * J :=
      fun f i => (hz f i).trans (mul_le_mul_of_nonneg_right h_step_10688 h_step_35628)
  have h_step_54648 : ∀ f, ht (β f) ≤ max C 0 * J :=
      fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right h_step_10688 h_step_35628)
  obtain ⟨ν, hν⟩ : ∃ x : ℝ, x = ((Fintype.card ζ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have h_step_29184 : ∀ f, ∑ i, ht (z f i) + 2 * aux_sym_7889 F ≤ ν := fun f => by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => aux_sym_1439 f i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [hν]; nlinarith
  choose n w h_step_36821 h_step_26374 h_step_35687 using fun f => hden F ζ (z f) ν (h_step_29184 f)
  have aux_sym_1930 : ∀ f s, (n f s : F) ≠ 0 := fun f s h => (h_step_36821 f s).1 (by exact_mod_cast h)
  obtain ⟨y, hy, h_step_23221⟩ := hdom F φ fun f => (n f true : F) ^ A / β f
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * n f true ^ A / β f := ⟨_, rfl⟩
  have h_step_23699 : ∑ f', (y f' : F) * ((n f' true : F) ^ A / β f') = Θ := by
    rw [hΘ]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hx0 : ∀ f, (n f true : F) ^ A / β f ≠ 0 :=
      fun f => div_ne_zero (pow_ne_zero _ (aux_sym_1930 f true)) (hβ f).1
  have h_step_23845 : Θ ≠ 0 := by
    intro h0
    have h := h_step_23221 v₀ (a v₀)
    rw [h_step_23699, h0, map_zero] at h
    exact (lt_of_place_lem_24 v₀ (hx0 (a v₀))).not_ge h
  obtain ⟨g, U, M, μ, h_step_23455, aux_sym_7333, h_step_44541, hlist, h_step_43725, h_step_18267⟩ :=
    h_step_50760 F φ fun f => (n f false : F) ^ A / (β f * Θ)
  have h_step_43434 : (U : F) ≠ 0 := fun h => h_step_23455 (by exact_mod_cast h)
  obtain ⟨h_step_20693, h_step_24295⟩ : ∃ x : ℝ, x = ((Fintype.card φ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have h_step_53865 : ∑ f, ht ((β f)⁻¹) + 2 * aux_sym_7889 F ≤ h_step_20693 := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((aux_sym_5681.AuxNs278.aux_lem_5927 F).1 (β f)).trans_le (h_step_54648 f)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [h_step_24295]; nlinarith
  obtain ⟨D, q, h_step_12366, -, -⟩ := hden F φ (fun f => (β f)⁻¹) h_step_20693 h_step_53865
  have hD0 : (D true : F) ≠ 0 := fun h => (h_step_12366 true).1 (by exact_mod_cast h)
  have h_step_46287 : ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) = D true * Θ := by
    rw [hΘ, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    have hqf : ((q true f : 𝓞 F) : F) = D true * (β f)⁻¹ := ((h_step_12366 true).2.2 f).1
    show (y f : F) * (n f true : F) ^ A * (q true f : F) = _
    rw [hqf]
    field_simp [(hβ f).1]
  have h_step_26934 : 0 ≤ (Fintype.card φ + 2 : ℝ) * aux_sym_7889 F + A * ν + h_step_20693 := by
    have : 0 ≤ h_step_20693 := by rw [h_step_24295]; positivity
    have : 0 ≤ ν := by rw [hν]; positivity
    have : 0 ≤ aux_sym_7889 F := by linarith
    positivity
  have h_step_29893 : aux_sym_2211 (∑ f, y f * n f true ^ A * q true f) ≤
      ((Fintype.card φ + 2 : ℝ) * aux_sym_7889 F + A * ν + h_step_20693) + Fintype.card φ := by
    have h := card_sum_le_lem_12 Finset.univ (fun f => y f * n f true ^ A * q true f) h_step_26934 fun f _ => by
      have h1 := aux_le_lem_1580 (y f * n f true ^ A) (q true f)
      have h2 := aux_le_lem_1580 (y f) (n f true ^ A)
      have h3 := aux_le_lem_2234 (n f true) A
      have h4 : (A : ℝ) * aux_sym_2211 (n f true) ≤ A * ν :=
          mul_le_mul_of_nonneg_left (h_step_36821 f true).2.1 (Nat.cast_nonneg A)
      linarith [(hy f), ((h_step_12366 true).2.2 f).2]
    rwa [Finset.card_univ] at h
  have h_step_33220 : ht Θ ≤ ((Fintype.card φ + 2 : ℝ) * aux_sym_7889 F + A * ν + h_step_20693 + Fintype.card φ) +
      h_step_20693 := by
    have hq : Θ = ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) / D true := by
      rw [h_step_46287]; field_simp
    rw [hq]
    have h1 := aux_le_lem_9477 ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) (D true : F)
    have h2 := aux_sym_5167.V.aux_sym_309.aux_le_lem_7866 (∑ f, y f * n f true ^ A * q true f)
    have h3 := aux_sym_5167.V.aux_sym_309.aux_le_lem_7866 (D true)
    linarith [(h_step_12366 true).2.1]
  have h_step_9130 : ∀ f, ht ((n f false : F) ^ A / (β f * Θ)) ≤ A * ν + max C 0 * J + ht Θ := fun f => by
    have h1 := aux_le_lem_9477 ((n f false : F) ^ A) (β f * Θ)
    have h2 := aux_sym_8418 (β f) Θ
    rw [aux_eq_lem_12976] at h1
    have h3 : (A : ℝ) * ht (n f false : F) ≤ A * ν := mul_le_mul_of_nonneg_left
      ((aux_sym_5167.V.aux_sym_309.aux_le_lem_7866 _).trans (h_step_36821 f false).2.1) (Nat.cast_nonneg A)
    linarith [h_step_54648 f]
  have h_step_8039 : ∑ f, ht ((n f false : F) ^ A / (β f * Θ)) + (Fintype.card φ + 5) * aux_sym_7889 F ≤
      Fintype.card φ * (A * ν + max C 0 * J +
          (((Fintype.card φ + 2 : ℝ) * aux_sym_7889 F + A * ν + h_step_20693 +
        Fintype.card φ) + h_step_20693)) + (Fintype.card φ + 5) * aux_sym_7889 F := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      (show ht ((n f false : F) ^ A / (β f * Θ)) ≤
          A * ν + max C 0 * J + (((Fintype.card φ + 2 : ℝ) * aux_sym_7889 F +
        A * ν + h_step_20693 + Fintype.card φ) + h_step_20693) by linarith [h_step_9130 f, h_step_33220])
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    linarith
  obtain ⟨hK1, hK2, h_step_2971, aux_sym_2065, h_step_24722⟩ := aux_le_lem_7862 (Nat.cast_nonneg A)
      (Nat.cast_nonneg (Fintype.card ζ))
    (Nat.cast_nonneg (Fintype.card φ)) hc0 aux_sym_4735 aux_sym_5952
  have aux_sym_1206 : 100 * ((A + 2) * ((Fintype.card ζ : ℝ) + Fintype.card φ + 2) ^ 2 * (max C 0 + 1)) ≤
      (cardDef_87 ζ φ A C : ℝ) := by
    unfold cardDef_87
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    push_cast; ring
  have h_step_18732 := mul_le_mul_of_nonneg_right aux_sym_1206 h_step_35628
  have h_step_55487 := mul_le_mul_of_nonneg_right aux_sym_1206 (by linarith : (0 : ℝ) ≤ aux_sym_7889 F)
  have h_step_46261 : ∀ x ∈ U :: μ :: (Finset.univ.toList.map g), aux_sym_2211 x ≤ cardDef_87 ζ φ A C * J :=
      fun x hx => by
    have h := hlist x hx
    rw [hν, h_step_24295] at h_step_8039
    linarith
  have h_step_46089 := h_step_46261 U List.mem_cons_self
  have h_step_8046 := h_step_46261 μ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h_step_40508 : ∀ f, aux_sym_2211 (g f) ≤ cardDef_87 ζ φ A C * J := fun f => h_step_46261 (g f)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨f, Finset.mem_toList.2 (Finset.mem_univ f), rfl⟩)))
  have hinf : ∀ v : InfinitePlace F, A * (ν - 2) - Real.log (v (β (a v))) ≤ Real.log (v Θ) :=
      fun v => by
    have h := h_step_23221 v (a v)
    rw [h_step_23699] at h
    have h_step_48919 := lt_of_place_lem_24 v (aux_sym_1930 (a v) true)
    have h_step_52520 := lt_of_place_lem_24 v (hβ (a v)).1
    simp only [map_div₀, map_pow] at h
    have h1 := Real.log_le_log (by positivity) h
    rw [Real.log_div (by positivity) h_step_52520.ne', Real.log_pow] at h1
    have h2 : (A : ℝ) * (ν - 2) ≤ A * Real.log (v (n (a v) true : F)) :=
      mul_le_mul_of_nonneg_left (h_step_26374 (a v) v fun i => hza v i) (Nat.cast_nonneg A)
    linarith
  have h_step_5457 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_step_10564 : (finrank ℚ F : ℝ) * (A * (ν - 2)) - ∑ v : InfinitePlace F,
      v.mult * Real.log (v (β (a v))) ≤
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg (v.mult))
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_5457] at h
    linarith
  have h_step_52665 := place_log_le_of_finset_lem A (finrank ℚ F * (2 * aux_sym_7889 F)) b h_step_43434 h_step_23845 (fun f => aux_sym_1930 f false)
    (fun f => (hβ f).1) (fun w => h_step_18267 w (b w))
    (fun f S hS => h_step_35687 f S fun w hw i => by have h := hzb w i; rwa [hS w hw] at h)
  have h_step_36880 := aux_sym_5681.AuxNs278.aux_lem_11029 F (U : F) h_step_43434
  have h_step_45819 := aux_sym_5681.AuxNs278.aux_lem_11029 F Θ h_step_23845
  have aux_sym_2101 : aux_sym_5167.aux_sym_17 (Algebra.norm ℤ U) = ∑ v : InfinitePlace F, v.mult * Real.log (v (U : F)) :=
    ((aux_sym_5167.V.aux_sym_309.aux_lem_23513 F).2 U U).2.2.2.2.2.2.2.1 h_step_23455
  have h_step_2030 : aux_sym_5167.V.numberFieldPlaceLogDef_2 β a b ≤ aux_sym_5167.aux_sym_17
      (Algebra.norm ℤ U) - finrank ℚ F * A * ν + 2 * finrank ℚ F * A +
      2 * A * Fintype.card φ * finrank ℚ F * aux_sym_7889 F := by
    unfold aux_sym_5167.V.numberFieldPlaceLogDef_2
    linarith
  have h_step_7113 : aux_sym_5167.V.numberFieldPlaceLogDef_2 β a b / finrank ℚ F ≤
      aux_sym_5167.aux_sym_17 (Algebra.norm ℤ U) / finrank ℚ F - A * ν + 2 * A +
      2 * A * Fintype.card φ * aux_sym_7889 F := by
    rw [div_le_iff₀ aux_sym_6653]
    have e : aux_sym_5167.aux_sym_17 (Algebra.norm ℤ U) / finrank ℚ F * finrank ℚ F = aux_sym_5167.aux_sym_17 (Algebra.norm ℤ U) :=
      div_mul_cancel₀ _ aux_sym_6653.ne'
    linarith
  refine ⟨n, w, y, g, U, M, μ, ν, (Fintype.card φ + 2) * aux_sym_7889 F, fun f s => h_step_36821 f s,
    fun f => ⟨hy f, h_step_40508 f⟩, ?_, ?_, h_step_23455, h_step_46089, aux_sym_7333, ?_, h_step_8046, ?_, ?_, ?_⟩
  · rw [hν]; linarith
  · linarith
  · linarith
  · rw [← hΘ]; exact h_step_23845
  · rw [← hΘ, h_step_43725]
    have h : (∑ f, (g f : F) * ((n f false : F) ^ A / (β f * Θ))) * Θ = ∑ f,
        (g f : F) * n f false ^ A / β f := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      field_simp [(hβ f).1, h_step_23845]
    rw [← h]; ring
  · unfold aux_sym_5167.aux_sym_10058.aux_sym_4393
    linarith

end aux_sym_5167.AuxNs105.AuxNs6557
