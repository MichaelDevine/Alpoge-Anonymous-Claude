module
public import Foundations.Finset.FinsetSumProdLe
public import Foundations.TensorRestriction
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Foundations.Finset.FinsetList

@[expose] public section

namespace aux_sym_6343
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype X] [Fintype Y]
  {φ : aux_decl_822 K V → ℝ}

lemma aux_sym_5458.aux_le_lem_4727 (h : aux_sym_5458 φ) (F G : (V → X) → K) {a b : ℝ} (ha : φ (aux_sym_5630 F) ≤ 2 ^ a)
    (hb : φ (aux_sym_5630 G) ≤ 2 ^ b) : φ (aux_sym_5630 fun x => F x * G x) ≤ 2 ^ (a + b) := by
  refine (h.aux_sym_60 (T := aux_sym_6806 F G) (fun _ s => (s, s)) fun _ => rfl).trans ?_
  rw [h.mul', Real.rpow_add two_pos]; exact mul_le_mul ha hb (h.aux_sym_189 _) (by positivity)
lemma aux_sym_5458.aux_le_lem_3608 (h : aux_sym_5458 φ) {r : ℝ} (hr : (Fintype.card Y : ℝ) ≤ 2 ^ r) (u v : V) (f g : X → Y) :
    φ (aux_sym_5630 fun x => aux_sym_294 (f (x u) = g (x v))) ≤ 2 ^ (r * d φ u v) := by
  simpa only [sum_eq_lem_914] using h.aux_decl_128 hr u v (fun s i => aux_sym_294 (f s = i)) fun s i => aux_sym_294 (i = g s)

open Classical in
lemma aux_sym_9663 (L : (V → V → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ S : V → Prop, 0 ≤ L fun u v => if S u ↔ S v then 0 else 1) (n : ℕ) :
    ∀ g : V → V → ℝ, #{p : V × V | g p.1 p.2 ≠ 0} = n → (∀ u v, 0 ≤ g u v) → (∀ u v, g u v = g v u) →
    (∀ u v w, min (g u v) (g v w) ≤ g u w) → 0 ≤ L fun u v => g u u + g v v - 2 * g u v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn aux_sym_6713 aux_sym_7356 gt
  rcases ({p : V × V | g p.1 p.2 ≠ 0} : Finset _).eq_empty_or_nonempty with e | e
  · have : ∀ u v, g u v = 0 := fun u v => by simpa using filter_eq_empty_iff.1 e (mem_univ (u, v))
    simp only [this, mul_zero, add_zero, sub_zero]; exact (map_zero L).ge
  obtain ⟨⟨a, b⟩, h1, h2⟩ := exists_min_image _ (fun p : V × V => g p.1 p.2) e
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at h1 h2
  have aux_sym_517 : 0 < g a b := (aux_sym_6713 ..).lt_of_ne' h1
  have tr : ∀ {u v w}, 0 < g u v → 0 < g v w → 0 < g u w := fun p q => (lt_min p q).trans_le (gt ..)
  have ge : ∀ {u v}, 0 < g a u → 0 < g a v → g a b ≤ g u v := fun p q =>
    h2 _ _ (tr (aux_sym_7356 .. ▸ p) q).ne'
  have := ih _ ?_ (fun u v => g u v - if 0 < g a u ∧ 0 < g a v then g a b else 0) rfl
    (fun u v => by split_ifs with q; exacts [sub_nonneg.2 (ge q.1 q.2), by simp [aux_sym_6713]])
    (fun u v => by simp only [aux_sym_7356 u v, and_comm]) fun u v w => by
      have := gt u v w; have := aux_sym_6713 u v; have := aux_sym_6713 v w; have := aux_sym_6713 u w
      have := @tr a u v; have := @ge u w
      by_cases 0 < g a u <;> by_cases 0 < g a v <;> by_cases 0 < g a w <;> simp [*] <;> grind
  · refine (add_nonneg this (mul_nonneg aux_sym_517.le (hL fun u => 0 < g a u))).trans_eq ?_
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1; ext u v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; grind
  · rw [← hn]
    refine card_lt_card ⟨fun p => ?_, fun q => ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine fun q e => q ?_
      rw [e, if_neg fun q => (aux_sym_517.trans_le (ge q.1 q.2)).ne' e, sub_zero]
    · simpa [aux_sym_517, tr aux_sym_517 (aux_sym_7356 .. ▸ aux_sym_517)] using q (x := (a, b)) (by simpa using h1)

noncomputable def ν' (T : (V → Y) → K) (U : aux_decl_822 K V) : ℝ :=
  (sInf {J | AuxNs4075 (fun S => AuxNs451 S T) J U.f} : ℕ)
lemma aux_eq_lem_7543 {T : (V → Y) → K} {t} (ht : T t ≠ 0) (U : aux_decl_822 K V) :
    ∃ J, ν' T U = (J : ℕ) ∧ AuxNs4075 (fun S => AuxNs451 S T) J U.f := by
  classical
  refine ⟨_, rfl, Nat.sInf_mem (s := {J | AuxNs4075 (fun S => AuxNs451 S T) J U.f})
    ⟨_, AuxNs4075.aux_decl_157 (P := fun S => AuxNs451 S T) (fun y x => if x = y then U.f y else 0) (fun y => ?_) rfl
      (by ext x; simp)⟩⟩
  convert aux_eq_lem_16569 U.f y T t ht
lemma aux_le_lem_2952 {T : (V → Y) → K} {J} {U : aux_decl_822 K V} (h : AuxNs4075 (fun S => AuxNs451 S T) J U.f) :
    ν' T U ≤ J := Nat.cast_le.2 (Nat.sInf_le h)
lemma aux_lem_8314 {T : (V → Y) → K} {t} (ht : T t ≠ 0) : AuxStruct2 (ν' T) where
  mono S U := by
    rintro ⟨A, hA⟩
    obtain ⟨J, e, t, h, hT⟩ := aux_eq_lem_7543 ht U
    rw [e]
    refine aux_le_lem_2952 ⟨fun i x => ∑ y, (∏ v, A v (x v) (y v)) * t i y,
      fun i => AuxNs451.trans ⟨A, fun _ => rfl⟩ (h i), funext fun x => ?_⟩
    simp only [hA, hT, Finset.sum_apply, mul_sum]; exact sum_comm
  add X _ F G := by
    obtain ⟨J, e, h⟩ := aux_eq_lem_7543 ht (aux_sym_5630 F); obtain ⟨J', e', h'⟩ := aux_eq_lem_7543 ht (aux_sym_5630 G)
    rw [e, e', ← Nat.cast_add]; exact aux_le_lem_2952 (h.add h')
  zero X _ := le_antisymm (by simpa using aux_le_lem_2952 (J := 0) ⟨default, fun i => i.elim0, by simp⟩)
    (Nat.cast_nonneg _)

theorem aux_decl_343 (S : (V → X) → K) (T : (V → Y) → K) {t} (ht : T t ≠ 0)
    (H : ∀ φ, aux_sym_5458 φ → φ (aux_sym_5630 S) ≤ φ (aux_sym_5630 T)) :
    ∃ m J, 0 < m ∧ J ≤ 2 ^ m ∧ AuxNs4075 (fun R => AuxNs451 R (aux_sym_9569 m T)) J (aux_sym_9569 m S) := by
  by_contra h
  have ne : ∀ m, aux_sym_9569 m T (fun v _ => t v) ≠ 0 := fun m => by simp [aux_sym_9569, ht]
  let p : ℕ → aux_decl_822 K V → ℝ := fun m => ((2:ℝ) ^ m)⁻¹ • fun W => ν' (aux_sym_9569 m T) (aux_sym_5630 (aux_sym_9569 m S) * W)
  have hp : ∀ m, p m ∈ {ψ | AuxStruct2 ψ} := fun m =>
    card_lem_35.smul _ (card_lem_35.tr _ (aux_lem_8314 (ne m)) _) _ (by positivity)
  have h1 : ∀ m, 1 ≤ p (m + 1) 1 := fun m => by
    obtain ⟨J, e, hW⟩ := aux_eq_lem_7543 (ne (m + 1)) (aux_sym_5630 (aux_sym_9569 (m + 1) S))
    simp only [p, Pi.smul_apply, smul_eq_mul]
    rw [card_lem_35.one _ (aux_lem_8314 (ne _)), e, le_inv_mul_iff₀ (by positivity), mul_one]
    exact le_of_not_ge fun hc => h ⟨m + 1, J, by omega, by exact_mod_cast hc, hW⟩
  have step : ∀ m (W : aux_decl_822 K V), ν' (aux_sym_9569 (m + 1) T) (aux_sym_5630 (aux_sym_9569 (m + 1) S) * (aux_sym_5630 T * W)) ≤
      ν' (aux_sym_9569 m T) (aux_sym_5630 (aux_sym_9569 m S) * (aux_sym_5630 S * W)) := fun m W => by
    refine ((aux_lem_8314 (ne _)).aux_sym_60 (S := aux_sym_6806 _ (aux_sym_6806 T W.f)) (T := aux_sym_6806 T (aux_sym_6806 (aux_sym_9569 m S) (aux_sym_6806 S W.f)))
      (fun _ s => (s.2.1, Fin.tail s.1, s.1 0, s.2.2)) fun x => by
        simp only [aux_sym_6806, aux_sym_9569, Fin.prod_univ_succ, Fin.tail]; ring).trans ?_
    obtain ⟨J, e, t, ht, hW⟩ := aux_eq_lem_7543 (ne m) (aux_sym_5630 (aux_sym_9569 m S) * (aux_sym_5630 S * W))
    rw [e]
    refine aux_le_lem_2952 ⟨fun i => aux_sym_6806 T (t i), fun i => ((AuxNs451.aux_sym_169 _).mul (ht i)).trans (AuxNs451.sub'
      (fun _ z => Fin.cons z.1 z.2) fun x => by simp [aux_sym_9569, aux_sym_6806, Fin.prod_univ_succ]),
      funext fun x => ?_⟩
    have := congrFun hW fun v => (x v).2
    simp only [Finset.sum_apply, aux_sym_6806, ← mul_sum] at this ⊢
    rw [← this]; rfl
  obtain ⟨f, hf, f1, hR⟩ := card_lem_35.aux_decl_25 {r | ∃ W, r = (2, aux_sym_5630 T * W, 1, aux_sym_5630 S * W)}
      (fun r => 2 * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [(hp 0).aux_sym_189 1]
    refine ⟨_, card_lem_35.aux_sym_39 p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have a1 : ∀ m ∈ range N, 2 * p (m + 1) (aux_sym_5630 T * W) ≤ p m (aux_sym_5630 S * W) := fun m _ => by
      simp only [p, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show (2:ℝ) * (2 ^ (m + 1))⁻¹ = (2 ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (step m W) (by positivity)
    have a2 := sum_le_sum a1
    have a3 : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN; nlinarith
    have aux_sym_6438 := mul_le_mul_of_nonneg_left a3 ((hp 0).aux_sym_189 (aux_sym_5630 T * W))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [(hp N).aux_sym_189 (aux_sym_5630 S * W)]
  obtain ⟨φ, hφ, G⟩ := AuxStruct2.aux_sym_251 hf f1 {(2, aux_sym_5630 T, 1, aux_sym_5630 S)} (by rintro _ rfl W; exact hR _ ⟨W, rfl⟩)
  have := G _ rfl
  simp only at this
  linarith [H φ hφ, hφ.aux_sym_95 T t ht]

omit [Fintype X] in
lemma AuxNs451.name {τ : Type} [Fintype τ] {Z : τ → Type} [∀ t, Fintype (Z t)] {S : τ → (V → X) → K}
    {T : (V → Y) → K} (g : V → (Σ t, Z t) → Y) (h : ∀ t, AuxNs451 (S t) fun y => T fun v => g v ⟨t, y v⟩)
    (H : ∀ z : V → Σ t, Z t, T (fun v => g v (z v)) ≠ 0 → ∀ v, (z v).1 = (z default).1) :
    AuxNs451 (∑ t, S t) T := by
  choose A hA using h
  refine AuxNs451.trans ⟨fun v x z => A z.1 v x z.2, fun x => ?_⟩ (AuxNs451.sub' g fun _ => rfl)
  simp only [Finset.sum_apply, hA]
  rw [← Fintype.sum_sigma' fun t (y : V → Z t) => (∏ v, A t v (x v) (y v)) * T fun v => g v ⟨t, y v⟩]
  refine Fintype.sum_of_injective (fun q v => ⟨q.1, q.2 v⟩) ?_ _ _
    (fun z hz => by_contra fun hc => hz ?_) fun _ => rfl
  · rintro ⟨t, y⟩ ⟨t', y'⟩ e
    obtain rfl : t = t' := congrArg Sigma.fst (congrFun e default)
    exact congrArg _ (funext fun v => by simpa using congrFun e v)
  · have := H z (right_ne_zero_of_mul hc)
    exact ⟨⟨_, fun v => cast (congrArg Z (this v)) (z v).2⟩,
      funext fun v => Sigma.ext (this v).symm (cast_heq ..)⟩

end aux_sym_6343
