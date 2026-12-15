module
public import Foundations.TensorSpectrum.ExtPart2
public import Foundations.TensorSpectrum.TensorRestricts
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028BitonicCompareSwap

@[expose] public section

namespace TensorSpectrum
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype X]
  [Fintype Y] {φ : PlacedSiteTensor K V → ℝ}

lemma IsMultiplicativeSpectrumPoint.core_arithmetic_le_lem_3102 (h : IsMultiplicativeSpectrumPoint φ) (F G : (V → X) → K) {a b : ℝ} (ha : φ (mkPlacedTensor F) ≤ 2 ^ a)
    (hb : φ (mkPlacedTensor G) ≤ 2 ^ b) : φ (mkPlacedTensor fun x => F x * G x) ≤ 2 ^ (a + b) := by
  rw [Real.rpow_add two_pos]
  exact (h.core_arithmetic_prop_lem_12 (fun _ x => (x, x)) fun _ => rfl).trans
    ((h.mul' F G).trans_le (mul_le_mul ha hb (h.tensor_liouville_le_lem_6 _) (by positivity)))
lemma IsMultiplicativeSpectrumPoint.core_arithmetic_le_of_card_lem_6 (h : IsMultiplicativeSpectrumPoint φ) {r : ℝ} (hr : (Fintype.card Y : ℝ) ≤ 2 ^ r) (u v : V) (f g : X → Y) :
    φ (mkPlacedTensor fun x => propIndicator (f (x u) = g (x v))) ≤ 2 ^ (r * d φ u v) := by
  simpa using h.inj_exists_of_matrix_lem hr u v (fun y i => propIndicator (f y = i)) fun y i => propIndicator (i = g y)

open Classical in
lemma abs_ne_zero_lem_284 (L : (V → V → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ S : V → Prop, 0 ≤ L fun u v => if S u ↔ S v then 0 else 1) (n : ℕ) :
    ∀ g : V → V → ℝ, #{p : V × V | g p.1 p.2 ≠ 0} = n → (∀ u v, 0 ≤ g u v) →
    (∀ u v, g u v = g v u) →
    (∀ u v w, min (g u v) (g v w) ≤ g u w) → 0 ≤ L fun u v => g u u + g v v - 2 * g u v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn h0 hs ht
  by_cases hE : (univ.filter fun p : V × V => g p.1 p.2 ≠ 0).Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hE
    rw [show (fun u v => g u u + g v v - 2 * g u v) = 0 by ext; simp [hE], map_zero]
  obtain ⟨⟨a, b⟩, hab, hm⟩ := Finset.exists_min_image _ (fun p => g p.1 p.2) hE
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at hab hm
  have hθ : 0 < g a b := (h0 a b).lt_of_ne' hab
  have hC : ∀ u v, 0 < g a u → 0 < g a v → g a b ≤ g u v := fun u v hu core_arithmetic_eq_lem_15176 =>
    (le_min (hm _ _ hu.ne') (hm _ _ core_arithmetic_eq_lem_15176.ne')).trans (by rw [hs a u]; exact ht u a v)
  have key := ih _ ?_ (fun u v => g u v - if 0 < g a u ∧ 0 < g a v then g a b else 0) rfl
    (fun u v => sub_nonneg.2 (by split_ifs with h; exacts [hC u v h.1 h.2, h0 u v]))
    (fun u v => by rw [hs u v, if_congr and_comm rfl rfl]) fun u v w => by
    by_cases huw : 0 < g a u ∧ 0 < g a w
    · by_cases core_arithmetic_eq_lem_15176 : 0 < g a v
      · rw [if_pos ⟨huw.1, core_arithmetic_eq_lem_15176⟩, if_pos ⟨core_arithmetic_eq_lem_15176, huw.2⟩, if_pos huw, min_sub_sub_right]
        linarith [ht u v w]
      · rw [if_pos huw, if_neg fun h => core_arithmetic_eq_lem_15176 h.2, le_antisymm (not_lt.1 fun hc =>
          core_arithmetic_eq_lem_15176 ((lt_min huw.1 hc).trans_le (ht a u v))) (h0 u v)]
        exact (min_le_left _ _).trans (by linarith [hC u w huw.1 huw.2])
    · rw [if_neg huw, sub_zero]
      refine (min_le_min ?_ ?_).trans (ht u v w) <;> split_ifs <;> linarith
  · convert add_nonneg key (smul_nonneg hθ.le (hL fun u => 0 < g a u)) using 1
    rw [← map_smul, ← map_add]
    congr 1
    ext u v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu : 0 < g a u <;> by_cases core_arithmetic_eq_lem_15176 : 0 < g a v <;> simp [hu, core_arithmetic_eq_lem_15176] <;> ring
  rw [← hn]
  refine card_lt_card ((ssubset_iff_of_subset fun p => ?_).2 ⟨(a, b), by simpa using hab, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and]
    exact fun hp h => hp (by rw [h, if_neg fun c => by linarith [hC _ _ c.1 c.2]]; simp)
  · have prop_fld_1970 : 0 < g a a := (lt_min hθ (hs a b ▸ hθ : 0 < g b a)).trans_le (ht a b a)
    simp [prop_fld_1970, hθ]

noncomputable def ν' (T : (V → Y) → K) (U : PlacedSiteTensor K V) : ℝ :=
  (sInf {J | CoreArithmeticNs2392 (fun S => TensorRestricts S T) J U.f} : ℕ)
lemma core_arithmetic_exists_lem_646 {T : (V → Y) → K} {t} (ht : T t ≠ 0) (U : PlacedSiteTensor K V) :
    ∃ J, ν' T U = (J : ℕ) ∧ CoreArithmeticNs2392 (fun S => TensorRestricts S T) J U.f := by
  classical
  exact ⟨_, rfl, Nat.sInf_mem (s := {J | CoreArithmeticNs2392 (fun S => TensorRestricts S T) J U.f}) ⟨_,
    CoreArithmeticNs2392.convexMeasureDef_16 (P := (TensorRestricts · T)) _ (fun y => core_arithmetic_eq_lem_25676 U.f y T t ht) rfl
      (funext fun x => by simp [Finset.sum_apply])⟩⟩
lemma core_arithmetic_le_lem_1974 {T : (V → Y) → K} {J} {U : PlacedSiteTensor K V} (h : CoreArithmeticNs2392 (fun S => TensorRestricts S T) J U.f) :
    ν' T U ≤ J := by
  unfold ν'
  exact_mod_cast Nat.sInf_le (s := {J | CoreArithmeticNs2392 (fun S => TensorRestricts S T) J U.f}) h
lemma core_arithmetic_prop_lem_968 {T : (V → Y) → K} {t} (ht : T t ≠ 0) : IsSubadditiveTensorNorm (ν' T) := by
  refine ⟨fun S U h => ?_, fun X _ F G => ?_, fun X _ => ?_⟩
  · obtain ⟨A, hA⟩ := h
    obtain ⟨J, e, s, hs, hU⟩ := core_arithmetic_exists_lem_646 ht U
    rw [e]
    refine core_arithmetic_le_lem_1974 ⟨fun i x => ∑ y, (∏ v, A v (x v) (y v)) * s i y,
      fun i => TensorRestricts.trans ⟨A, fun _ => rfl⟩ (hs i), funext fun x => ?_⟩
    simp only [hA, hU, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  · obtain ⟨J, e, matrix_eq_zero_lem_168⟩ := core_arithmetic_exists_lem_646 ht (mkPlacedTensor F)
    obtain ⟨J', e', hJ'⟩ := core_arithmetic_exists_lem_646 ht (mkPlacedTensor G)
    rw [e, e']
    exact_mod_cast core_arithmetic_le_lem_1974 (matrix_eq_zero_lem_168.add hJ')
  · simp only [ν', Nat.cast_eq_zero, Nat.sInf_eq_zero]
    exact .inl ⟨Fin.elim0, fun i => i.elim0, by simp⟩

theorem det_sum_exists_lem (S : (V → X) → K) (T : (V → Y) → K) {t} (ht : T t ≠ 0)
    (H : ∀ φ, IsMultiplicativeSpectrumPoint φ → φ (mkPlacedTensor S) ≤ φ (mkPlacedTensor T)) :
    ∃ m J, 0 < m ∧ J ≤ 2 ^ m ∧ CoreArithmeticNs2392 (fun R => TensorRestricts R (tensorPower m T)) J (tensorPower m S) := by
  by_contra! coeff_ne_zero_of_val_lem
  have matrix_linear_exists_lem_288 : ∀ m, tensorPower m T (fun v _ => t v) ≠ 0 := fun m => by simp [tensorPower, ht]
  let p : ℕ → PlacedSiteTensor K V → ℝ := fun m => ((2 : ℝ) ^ m)⁻¹ • fun W => ν' (tensorPower m T) (mkPlacedTensor (tensorPower m S) * W)
  have h_lt_hyp_808 : ∀ m, IsSubadditiveTensorNorm (p m) := fun m =>
    card_abs_eq_lem_2.smul _ (card_abs_eq_lem_2.tr _ (core_arithmetic_prop_lem_968 (matrix_linear_exists_lem_288 m)) _) _ (by positivity)
  have hp1 : ∀ n, 1 ≤ p (n + 1) 1 := fun n => by
    obtain ⟨J, e, matrix_eq_zero_lem_168⟩ := core_arithmetic_exists_lem_646 (matrix_linear_exists_lem_288 (n + 1)) (mkPlacedTensor (tensorPower (n + 1) S))
    simp only [p, Pi.smul_apply, smul_eq_mul, card_abs_eq_lem_2.one _ (core_arithmetic_prop_lem_968 (matrix_linear_exists_lem_288 _)), e]
    rw [le_inv_mul_iff₀ (by positivity), mul_one]
    exact_mod_cast (not_le.1 fun h => coeff_ne_zero_of_val_lem _ _ n.succ_pos h matrix_eq_zero_lem_168).le
  have hst : ∀ n W, 2 * p (n + 1) (mkPlacedTensor T * W) ≤ p n (mkPlacedTensor S * W) := fun n W => by
    obtain ⟨J, e, s, hs, hG⟩ := core_arithmetic_exists_lem_646 (matrix_linear_exists_lem_288 n) (mkPlacedTensor (tensorPower n S) * (mkPlacedTensor S * W))
    simp only [p, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      show (2 : ℝ) * (2 ^ (n + 1))⁻¹ = (2 ^ n)⁻¹ by ring]
    refine mul_le_mul_of_nonneg_left (((core_arithmetic_prop_lem_968 (matrix_linear_exists_lem_288 (n + 1))).mono
      (mkPlacedTensor (tensorPower (n + 1) S) * (mkPlacedTensor T * W)) (mkPlacedTensor (tensorKronecker (tensorKronecker (tensorPower n S) (tensorKronecker S W.f)) T))
      (TensorRestricts.sub' (S := tensorKronecker (tensorPower (n + 1) S) (tensorKronecker T W.f))
        (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun z => by
        simp [tensorKronecker, tensorPower, Fin.prod_univ_succ, Fin.tail]; ring)).trans
      (e ▸ core_arithmetic_le_lem_1974 ⟨fun i => tensorKronecker (s i) T, fun i => (TensorRestricts.mul (hs i) (TensorRestricts.core_arithmetic_eq_lem_114 T)).trans
        (TensorRestricts.sub' (fun _ q => Fin.cons q.2 q.1) fun z => by
          simp [tensorKronecker, tensorPower, Fin.prod_univ_succ, mul_comm]), funext fun z => ?_⟩)) (by positivity)
    have := congrFun hG fun v => (z v).1
    simp only [tensorKronecker, Finset.sum_apply, ← Finset.sum_mul] at this ⊢
    rw [← this]
    rfl
  obtain ⟨f, hf, f1, hR⟩ := card_abs_eq_lem_2.convexMeasureDef_2
    (Set.range fun W : PlacedSiteTensor K V => ((2 : ℝ), mkPlacedTensor T * W, (1 : ℝ), mkPlacedTensor S * W))
    (fun r => 2 * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    have e1 : 1 ≤ ε * ∑ n ∈ range (N + 1), p n 1 := by
      have := Finset.sum_le_sum fun n (_ : n ∈ range N) => hp1 n
      rw [sum_range_succ', ← mul_inv_cancel₀ hε.ne']
      simp at this
      gcongr
      linarith [(h_lt_hyp_808 0).tensor_liouville_le_lem_6 1]
    refine ⟨_, card_abs_eq_lem_2.core_arithmetic_prop_lem_8 p h_lt_hyp_808 (N + 1), ?_, ?_⟩
    · rw [Finset.sum_apply]
      exact pos_of_mul_pos_right (one_pos.trans_le e1) hε.le
    rintro _ ⟨W, rfl⟩
    have e2 := Finset.sum_le_sum fun n (_ : n ∈ range N) => hst n W
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left e1 ((h_lt_hyp_808 0).tensor_liouville_le_lem_6 (mkPlacedTensor T * W))
    dsimp only
    simp only [Finset.sum_apply, ← Finset.mul_sum] at e2 ⊢
    rw [sum_range_succ' (fun n => p n (mkPlacedTensor T * W)), sum_range_succ (fun n => p n (mkPlacedTensor S * W))]
    linarith [(h_lt_hyp_808 N).tensor_liouville_le_lem_6 (mkPlacedTensor S * W)]
  obtain ⟨φ, hφ, h_mem_hyp_384⟩ := IsSubadditiveTensorNorm.coreArithmeticDef_62 hf f1 {((2 : ℝ), mkPlacedTensor T, (1 : ℝ), mkPlacedTensor S)} (by
    rintro _ rfl U
    exact hR _ ⟨U, rfl⟩)
  have h1 : 2 * φ (mkPlacedTensor T) ≤ 1 * φ (mkPlacedTensor S) := h_mem_hyp_384 _ rfl
  linarith [H φ hφ, hφ.matrix_linear_le_lem_14 T t ht]

omit [Fintype X] in
lemma TensorRestricts.name {τ : Type} [Fintype τ] {Z : τ → Type} [∀ t, Fintype (Z t)] {S : τ → (V → X) → K}
    {T : (V → Y) → K} (g : V → (Σ t, Z t) → Y) (h : ∀ t, TensorRestricts (S t) fun y => T fun v => g v ⟨t, y v⟩)
    (H : ∀ z : V → Σ t, Z t, T (fun v => g v (z v)) ≠ 0 → ∀ v, (z v).1 = (z default).1) :
    TensorRestricts (∑ t, S t) T := by
  choose A hA using h
  refine .trans (T := fun z : V → Σ t, Z t => T fun v => g v (z v))
    ⟨fun v x s => A s.1 v x s.2, fun x => ?_⟩ (TensorRestricts.sub' g fun _ => rfl)
  simp only [Finset.sum_apply, hA]
  rw [← Fintype.sum_sigma']
  refine Fintype.sum_of_injective (fun s v => ⟨s.1, s.2 v⟩) ?_ _ _ (fun z hz => ?_) fun _ => rfl
  · rintro ⟨t, y⟩ ⟨t', y'⟩ e
    obtain rfl := congrArg Sigma.fst (congrFun e default)
    simp_all [funext_iff]
  · exact mul_eq_zero_of_right _ (Classical.byContradiction fun hT =>
      hz ⟨⟨_, fun v => cast (congrArg Z (H z hT v)) (z v).2⟩,
        funext fun v => Sigma.ext (H z hT v).symm (cast_heq _ _)⟩)

end TensorSpectrum
