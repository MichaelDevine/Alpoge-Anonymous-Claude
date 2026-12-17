module
public import Foundations.Finset.FinsetSumProdLe2
public import Foundations.TensorRestriction
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Foundations.Finset.FinsetList

@[expose] public section

namespace aux_sym_6343
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype X]
  [Fintype Y] {φ : aux_decl_822 K V → ℝ}

lemma aux_sym_5458.aux_le_lem_4727 (h : aux_sym_5458 φ) (F G : (V → X) → K) {a b : ℝ} (ha : φ (aux_sym_5630 F) ≤ 2 ^ a)
    (hb : φ (aux_sym_5630 G) ≤ 2 ^ b) : φ (aux_sym_5630 fun x => F x * G x) ≤ 2 ^ (a + b) := by
  rw [Real.rpow_add two_pos]
  exact (h.aux_sym_60 (fun _ x => (x, x)) fun _ => rfl).trans
    ((h.mul' F G).trans_le (mul_le_mul ha hb (h.aux_sym_189 _) (by positivity)))
lemma aux_sym_5458.aux_le_lem_3608 (h : aux_sym_5458 φ) {r : ℝ} (hr : (Fintype.card Y : ℝ) ≤ 2 ^ r) (u v : V) (f g : X → Y) :
    φ (aux_sym_5630 fun x => aux_sym_294 (f (x u) = g (x v))) ≤ 2 ^ (r * d φ u v) := by
  simpa using h.aux_decl_128 hr u v (fun y i => aux_sym_294 (f y = i)) fun y i => aux_sym_294 (i = g y)

open Classical in
lemma aux_sym_9663 (L : (V → V → ℝ) →ₗ[ℝ] ℝ)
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
  have hC : ∀ u v, 0 < g a u → 0 < g a v → g a b ≤ g u v := fun u v hu aux_sym_6589 =>
    (le_min (hm _ _ hu.ne') (hm _ _ aux_sym_6589.ne')).trans (by rw [hs a u]; exact ht u a v)
  have key := ih _ ?_ (fun u v => g u v - if 0 < g a u ∧ 0 < g a v then g a b else 0) rfl
    (fun u v => sub_nonneg.2 (by split_ifs with h; exacts [hC u v h.1 h.2, h0 u v]))
    (fun u v => by rw [hs u v, if_congr and_comm rfl rfl]) fun u v w => by
    by_cases huw : 0 < g a u ∧ 0 < g a w
    · by_cases aux_sym_6589 : 0 < g a v
      · rw [if_pos ⟨huw.1, aux_sym_6589⟩, if_pos ⟨aux_sym_6589, huw.2⟩, if_pos huw, min_sub_sub_right]
        linarith [ht u v w]
      · rw [if_pos huw, if_neg fun h => aux_sym_6589 h.2, le_antisymm (not_lt.1 fun hc =>
          aux_sym_6589 ((lt_min huw.1 hc).trans_le (ht a u v))) (h0 u v)]
        exact (min_le_left _ _).trans (by linarith [hC u w huw.1 huw.2])
    · rw [if_neg huw, sub_zero]
      refine (min_le_min ?_ ?_).trans (ht u v w) <;> split_ifs <;> linarith
  · convert add_nonneg key (smul_nonneg hθ.le (hL fun u => 0 < g a u)) using 1
    rw [← map_smul, ← map_add]
    congr 1
    ext u v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu : 0 < g a u <;> by_cases aux_sym_6589 : 0 < g a v <;> simp [hu, aux_sym_6589] <;> ring
  rw [← hn]
  refine card_lt_card ((ssubset_iff_of_subset fun p => ?_).2 ⟨(a, b), by simpa using hab, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and]
    exact fun hp h => hp (by rw [h, if_neg fun c => by linarith [hC _ _ c.1 c.2]]; simp)
  · have aux_sym_9233 : 0 < g a a := (lt_min hθ (hs a b ▸ hθ : 0 < g b a)).trans_le (ht a b a)
    simp [aux_sym_9233, hθ]

noncomputable def ν' (T : (V → Y) → K) (U : aux_decl_822 K V) : ℝ :=
  (sInf {J | AuxNs4075 (fun S => AuxNs451 S T) J U.f} : ℕ)
lemma aux_eq_lem_7543 {T : (V → Y) → K} {t} (ht : T t ≠ 0) (U : aux_decl_822 K V) :
    ∃ J, ν' T U = (J : ℕ) ∧ AuxNs4075 (fun S => AuxNs451 S T) J U.f := by
  classical
  exact ⟨_, rfl, Nat.sInf_mem (s := {J | AuxNs4075 (fun S => AuxNs451 S T) J U.f}) ⟨_,
    AuxNs4075.aux_decl_157 (P := (AuxNs451 · T)) _ (fun y => aux_eq_lem_16569 U.f y T t ht) rfl
      (funext fun x => by simp [Finset.sum_apply])⟩⟩
lemma aux_le_lem_2952 {T : (V → Y) → K} {J} {U : aux_decl_822 K V} (h : AuxNs4075 (fun S => AuxNs451 S T) J U.f) :
    ν' T U ≤ J := by
  unfold ν'
  exact_mod_cast Nat.sInf_le (s := {J | AuxNs4075 (fun S => AuxNs451 S T) J U.f}) h
lemma aux_lem_8314 {T : (V → Y) → K} {t} (ht : T t ≠ 0) : AuxStruct2 (ν' T) := by
  refine ⟨fun S U h => ?_, fun X _ F G => ?_, fun X _ => ?_⟩
  · obtain ⟨A, hA⟩ := h
    obtain ⟨J, e, s, hs, hU⟩ := aux_eq_lem_7543 ht U
    rw [e]
    refine aux_le_lem_2952 ⟨fun i x => ∑ y, (∏ v, A v (x v) (y v)) * s i y,
      fun i => AuxNs451.trans ⟨A, fun _ => rfl⟩ (hs i), funext fun x => ?_⟩
    simp only [hA, hU, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  · obtain ⟨J, e, aux_sym_5952⟩ := aux_eq_lem_7543 ht (aux_sym_5630 F)
    obtain ⟨J', e', hJ'⟩ := aux_eq_lem_7543 ht (aux_sym_5630 G)
    rw [e, e']
    exact_mod_cast aux_le_lem_2952 (aux_sym_5952.add hJ')
  · simp only [ν', Nat.cast_eq_zero, Nat.sInf_eq_zero]
    exact .inl ⟨Fin.elim0, fun i => i.elim0, by simp⟩

theorem aux_decl_343 (S : (V → X) → K) (T : (V → Y) → K) {t} (ht : T t ≠ 0)
    (H : ∀ φ, aux_sym_5458 φ → φ (aux_sym_5630 S) ≤ φ (aux_sym_5630 T)) :
    ∃ m J, 0 < m ∧ J ≤ 2 ^ m ∧ AuxNs4075 (fun R => AuxNs451 R (aux_sym_9569 m T)) J (aux_sym_9569 m S) := by
  by_contra! aux_sym_8036
  have aux_sym_2202 : ∀ m, aux_sym_9569 m T (fun v _ => t v) ≠ 0 := fun m => by simp [aux_sym_9569, ht]
  let p : ℕ → aux_decl_822 K V → ℝ := fun m => ((2 : ℝ) ^ m)⁻¹ • fun W => ν' (aux_sym_9569 m T) (aux_sym_5630 (aux_sym_9569 m S) * W)
  have h_step_20161 : ∀ m, AuxStruct2 (p m) := fun m =>
    card_lem_35.smul _ (card_lem_35.tr _ (aux_lem_8314 (aux_sym_2202 m)) _) _ (by positivity)
  have hp1 : ∀ n, 1 ≤ p (n + 1) 1 := fun n => by
    obtain ⟨J, e, aux_sym_5952⟩ := aux_eq_lem_7543 (aux_sym_2202 (n + 1)) (aux_sym_5630 (aux_sym_9569 (n + 1) S))
    simp only [p, Pi.smul_apply, smul_eq_mul, card_lem_35.one _ (aux_lem_8314 (aux_sym_2202 _)), e]
    rw [le_inv_mul_iff₀ (by positivity), mul_one]
    exact_mod_cast (not_le.1 fun h => aux_sym_8036 _ _ n.succ_pos h aux_sym_5952).le
  have hst : ∀ n W, 2 * p (n + 1) (aux_sym_5630 T * W) ≤ p n (aux_sym_5630 S * W) := fun n W => by
    obtain ⟨J, e, s, hs, hG⟩ := aux_eq_lem_7543 (aux_sym_2202 n) (aux_sym_5630 (aux_sym_9569 n S) * (aux_sym_5630 S * W))
    simp only [p, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      show (2 : ℝ) * (2 ^ (n + 1))⁻¹ = (2 ^ n)⁻¹ by ring]
    refine mul_le_mul_of_nonneg_left (((aux_lem_8314 (aux_sym_2202 (n + 1))).mono
      (aux_sym_5630 (aux_sym_9569 (n + 1) S) * (aux_sym_5630 T * W)) (aux_sym_5630 (aux_sym_6806 (aux_sym_6806 (aux_sym_9569 n S) (aux_sym_6806 S W.f)) T))
      (AuxNs451.sub' (S := aux_sym_6806 (aux_sym_9569 (n + 1) S) (aux_sym_6806 T W.f))
        (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun z => by
        simp [aux_sym_6806, aux_sym_9569, Fin.prod_univ_succ, Fin.tail]; ring)).trans
      (e ▸ aux_le_lem_2952 ⟨fun i => aux_sym_6806 (s i) T, fun i => (AuxNs451.mul (hs i) (AuxNs451.aux_sym_169 T)).trans
        (AuxNs451.sub' (fun _ q => Fin.cons q.2 q.1) fun z => by
          simp [aux_sym_6806, aux_sym_9569, Fin.prod_univ_succ, mul_comm]), funext fun z => ?_⟩)) (by positivity)
    have := congrFun hG fun v => (z v).1
    simp only [aux_sym_6806, Finset.sum_apply, ← Finset.sum_mul] at this ⊢
    rw [← this]
    rfl
  obtain ⟨f, hf, f1, hR⟩ := card_lem_35.aux_decl_25
    (Set.range fun W : aux_decl_822 K V => ((2 : ℝ), aux_sym_5630 T * W, (1 : ℝ), aux_sym_5630 S * W))
    (fun r => 2 * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    have e1 : 1 ≤ ε * ∑ n ∈ range (N + 1), p n 1 := by
      have := Finset.sum_le_sum fun n (_ : n ∈ range N) => hp1 n
      rw [sum_range_succ', ← mul_inv_cancel₀ hε.ne']
      simp at this
      gcongr
      linarith [(h_step_20161 0).aux_sym_189 1]
    refine ⟨_, card_lem_35.aux_sym_39 p h_step_20161 (N + 1), ?_, ?_⟩
    · rw [Finset.sum_apply]
      exact pos_of_mul_pos_right (one_pos.trans_le e1) hε.le
    rintro _ ⟨W, rfl⟩
    have e2 := Finset.sum_le_sum fun n (_ : n ∈ range N) => hst n W
    have aux_sym_7858 := mul_le_mul_of_nonneg_left e1 ((h_step_20161 0).aux_sym_189 (aux_sym_5630 T * W))
    dsimp only
    simp only [Finset.sum_apply, ← Finset.mul_sum] at e2 ⊢
    rw [sum_range_succ' (fun n => p n (aux_sym_5630 T * W)), sum_range_succ (fun n => p n (aux_sym_5630 S * W))]
    linarith [(h_step_20161 N).aux_sym_189 (aux_sym_5630 S * W)]
  obtain ⟨φ, hφ, h_step_4402⟩ := AuxStruct2.aux_sym_251 hf f1 {((2 : ℝ), aux_sym_5630 T, (1 : ℝ), aux_sym_5630 S)} (by
    rintro _ rfl U
    exact hR _ ⟨U, rfl⟩)
  have h1 : 2 * φ (aux_sym_5630 T) ≤ 1 * φ (aux_sym_5630 S) := h_step_4402 _ rfl
  linarith [H φ hφ, hφ.aux_sym_95 T t ht]

omit [Fintype X] in
lemma AuxNs451.name {τ : Type} [Fintype τ] {Z : τ → Type} [∀ t, Fintype (Z t)] {S : τ → (V → X) → K}
    {T : (V → Y) → K} (g : V → (Σ t, Z t) → Y) (h : ∀ t, AuxNs451 (S t) fun y => T fun v => g v ⟨t, y v⟩)
    (H : ∀ z : V → Σ t, Z t, T (fun v => g v (z v)) ≠ 0 → ∀ v, (z v).1 = (z default).1) :
    AuxNs451 (∑ t, S t) T := by
  choose A hA using h
  refine .trans (T := fun z : V → Σ t, Z t => T fun v => g v (z v))
    ⟨fun v x s => A s.1 v x s.2, fun x => ?_⟩ (AuxNs451.sub' g fun _ => rfl)
  simp only [Finset.sum_apply, hA]
  rw [← Fintype.sum_sigma']
  refine Fintype.sum_of_injective (fun s v => ⟨s.1, s.2 v⟩) ?_ _ _ (fun z hz => ?_) fun _ => rfl
  · rintro ⟨t, y⟩ ⟨t', y'⟩ e
    obtain rfl := congrArg Sigma.fst (congrFun e default)
    simp_all [funext_iff]
  · exact mul_eq_zero_of_right _ (Classical.byContradiction fun hT =>
      hz ⟨⟨_, fun v => cast (congrArg Z (H z hT v)) (z v).2⟩,
        funext fun v => Sigma.ext (H z hT v).symm (cast_heq _ _)⟩)

end aux_sym_6343
