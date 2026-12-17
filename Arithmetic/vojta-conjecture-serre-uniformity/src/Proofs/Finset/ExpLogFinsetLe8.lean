module

public import Proofs.Finset.ExpFinsetCardEqZero
public import Proofs.Topology.TendstoEventuallyNhdsEqZero
import Proofs.Topology.EventuallyFilterExp

@[expose] public section

open Finset

namespace aux_sym_4249.OrderDual

open aux_sym_6343 (Cone aux_decl_822 aux_sym_5630 AuxStruct2 aux_sym_5458 card_lem_35)

theorem aux_le_lem_10647 {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)} (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  have nn : ∀ m W, 0 ≤ p m W := fun m W => (hC.aux_sym_2926 _ (hp m) W).1
  obtain ⟨f, hf, f1, hR⟩ := hC.aux_decl_25 {r | ∃ W, r = (l, T * W, 1, S * W)} (fun r => l * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [nn 0 1]
    refine ⟨_, hC.aux_sym_39 p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have h_step_835 := sum_le_sum fun m (_ : m ∈ range N) => step m W
    have h_step_42243 : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have h_step_35130 := mul_le_mul_of_nonneg_left h_step_42243 (mul_nonneg hl (nn 0 (T * W)))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [nn N (S * W)]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {O : AuxNs5159}

noncomputable def ν (O : AuxNs5159) (B : (∀ v, Y v) → ℚ) (U : aux_decl_822 ℚ V) : ℝ :=
  (sInf {J : ℕ | AuxNs3436 O U.f (aux_sym_6806 (finset_aux (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem aux_le_lem_5012 {U : aux_decl_822 ℚ V} {J : ℕ} (h : AuxNs3436 O U.f (aux_sym_6806 (finset_aux (A := Fin J) univ) B)) : ν O B U ≤ J :=
  Nat.cast_le.2 (Nat.sInf_le h)

theorem aux_eq_lem_11503 (hB : Integral B) (h0 : B ≠ 0) (U : aux_decl_822 ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ AuxNs3436 O U.f (aux_sym_6806 (finset_aux (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | AuxNs3436 O U.f (aux_sym_6806 (finset_aux (A := Fin J) univ) B)})
    ⟨_, AuxNs3436.aux_lem_24561 ((of_finset_lem_158 _).aux_sym_6806 hB) (AuxNs289.AuxNs2555.card U.f h0)⟩⟩

theorem aux_sym_699 (hB : Integral B) (h0 : B ≠ 0) : AuxStruct2 (ν O B) where
  mono S U h := by
    obtain ⟨J, e, hU⟩ := aux_eq_lem_11503 (O := O) hB h0 U
    exact e ▸ aux_le_lem_5012 (hU.aux_lem_15440 ((of_finset_lem_158 _).aux_sym_6806 hB) h)
  add A _ F G := by
    obtain ⟨J, e, hF⟩ := aux_eq_lem_11503 (O := O) hB h0 (aux_sym_5630 F)
    obtain ⟨J', e', hG⟩ := aux_eq_lem_11503 (O := O) hB h0 (aux_sym_5630 G)
    rw [e, e', ← Nat.cast_add]
    exact aux_le_lem_5012 (aux_lem_9145 hB h0 hF hG)
  zero A _ := le_antisymm
    ((aux_le_lem_5012 (J := 0) (AuxNs3436.aux_lem_24561 ((of_finset_lem_158 _).aux_sym_6806 hB) (aux_lem_7328 _).aux_sym_81)).trans_eq Nat.cast_zero)
    (Nat.cast_nonneg _)

theorem aux_lem_32696 {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ}
    {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : AuxNs3436 O S T) (h' : AuxNs3436 O (aux_sym_6806 T U) B) : AuxNs3436 O (aux_sym_6806 S U) B := by
  obtain ⟨q, hq, hU⟩ := aux_lem_3193 U
  have back := AuxNs451.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (by positivity)] at back
  exact ((h.aux_sym_6806 _ hU).trans hB (h'.aux_lem_15440 hB ((AuxNs451.aux_sym_169 T).aux_sym_6806 (AuxNs451.smul _ U)))).aux_lem_15440 hB ((AuxNs451.aux_sym_169 S).aux_sym_6806 back)

def auxDef_10815 (O : AuxNs5159) (V : Type) [Fintype V] [DecidableEq V] : Set (ℝ × aux_decl_822 ℚ V × ℝ × aux_decl_822 ℚ V) :=
  {r | ∃ S T : aux_decl_822 ℚ V, AuxNs3436 O S.f T.f ∧ r = (1, S, 1, T)}

theorem aux_le_lem_472 (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ auxDef_10815 O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, e, hU⟩ := aux_eq_lem_11503 (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, e]
  exact aux_le_lem_5012 (aux_lem_32696 ((of_finset_lem_158 _).aux_sym_6806 hB) h hU)

theorem aux_le_lem_4992 {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (m : ℕ) (W : aux_decl_822 ℚ V) :
    ν O (aux_sym_9569 (m + 1) T) (aux_sym_5630 (aux_sym_9569 (m + 1) S) * (aux_sym_5630 T * W)) ≤ ν O (aux_sym_9569 m T) (aux_sym_5630 (aux_sym_9569 m S) * (aux_sym_5630 S * W)) := by
  obtain ⟨J, e, h⟩ := aux_eq_lem_11503 (O := O) (hT.aux_sym_9569 m) (aux_sym_9249 h0 m) (aux_sym_5630 (aux_sym_9569 m S) * (aux_sym_5630 S * W))
  have hint := (of_finset_lem_158 (A := Fin J) univ).aux_sym_6806 (hT.aux_sym_9569 (m + 1))
  rw [e]
  refine aux_le_lem_5012 (((h.aux_sym_6806 T hT).aux_lem_18878 hint ?_).aux_lem_15440 hint ?_)
  · exact (aux_lem_8321 ..).1.aux_sym_81.trans ((AuxNs451.aux_sym_169 _).aux_sym_6806
      (((AuxNs451.aux_sym_169 _).aux_sym_6806 (aux_lem_29525 T).2.aux_sym_81).trans (aux_lem_19528 T m 1).2.aux_sym_81))
  · refine AuxNs451.sub' (S := aux_sym_6806 (aux_sym_9569 (m + 1) S) (aux_sym_6806 T W.f)) (T := aux_sym_6806 (aux_sym_6806 (aux_sym_9569 m S) (aux_sym_6806 S W.f)) T)
      (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun x => ?_
    simp only [aux_sym_6806, aux_sym_9569, Fin.prod_univ_succ, Fin.tail]
    ring

theorem aux_lem_27574 {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (h : ¬AuxNs3436 O S T) :
    ∃ φ : aux_decl_822 ℚ V → ℝ, aux_sym_5458 φ ∧ φ (aux_sym_5630 T) < φ (aux_sym_5630 S) ∧ ∀ S' T' : aux_decl_822 ℚ V, AuxNs3436 O S'.f T'.f → φ S' ≤ φ T' := by
  obtain ⟨η, hη, h_step_54295⟩ : ∃ η : ℝ, 0 < η ∧ ∀ m J : ℕ, 0 < m → (J : ℝ) ≤ Real.exp (η * m) →
      ¬AuxNs3436 O (aux_sym_9569 m S) (aux_sym_6806 (finset_aux (A := Fin J) univ) (aux_sym_9569 m T)) := by
    by_contra! hcon
    exact h (AuxNs3436.of_exp_lem_13 hT h0 hcon)
  have hl : 1 < Real.exp η := Real.one_lt_exp_iff.2 hη
  have hG := fun m => aux_sym_699 (O := O) (hT.aux_sym_9569 m) (aux_sym_9249 h0 m)
  have hC := (card_lem_35 (K := ℚ) (V := V)).aux_sym_23 (auxDef_10815 O V)
  obtain ⟨f, hf, f1, hR⟩ := aux_le_lem_10647 hC (aux_sym_5630 S) (aux_sym_5630 T) (Real.exp_pos η).le
    (fun m => (Real.exp η ^ m)⁻¹ • fun W => ν O (aux_sym_9569 m T) (aux_sym_5630 (aux_sym_9569 m S) * W))
    (fun m => hC.smul _ (hC.tr _ ⟨hG m, aux_le_lem_472 (hT.aux_sym_9569 m) (aux_sym_9249 h0 m)⟩ _) _ (by positivity))
    (fun m => by
      obtain ⟨J, e, aux_sym_5952⟩ := aux_eq_lem_11503 (O := O) (hT.aux_sym_9569 (m + 1)) (aux_sym_9249 h0 _) (aux_sym_5630 (aux_sym_9569 (m + 1) S))
      rw [Pi.smul_apply, smul_eq_mul, card_lem_35.one _ (hG _), e, le_inv_mul_iff₀ (by positivity), mul_one,
        ← Real.exp_nat_mul, mul_comm]
      exact le_of_not_ge fun hc => h_step_54295 _ J m.succ_pos hc aux_sym_5952)
    fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show Real.exp η * (Real.exp η ^ (m + 1))⁻¹ = (Real.exp η ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (aux_le_lem_4992 S hT h0 m W) (by positivity)
  obtain ⟨φ, hφ, H⟩ := AuxStruct2.aux_sym_251 hf.1 f1 (insert (Real.exp η, aux_sym_5630 T, 1, aux_sym_5630 S) (auxDef_10815 O V)) (by
    rintro r (rfl | hr) W
    exacts [by simpa using hR W, hf.2 r hr W])
  refine ⟨φ, hφ, ?_, fun S' T' h' => by simpa using H _ (.inr ⟨S', T', h', rfl⟩)⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
  have h1 := hφ.aux_sym_95 T t ht
  have h2 : Real.exp η * φ (aux_sym_5630 T) ≤ 1 * φ (aux_sym_5630 S) := H _ (.inl rfl)
  nlinarith

theorem aux_lem_32147 {φ : aux_decl_822 ℚ V → ℝ} (hφ : aux_sym_5458 φ) (aux_sym_3024 : ∀ S T : aux_decl_822 ℚ V, AuxNs3436 O S.f T.f → φ S ≤ φ T) :
    ∃ F : AuxStruct18 V, F.AuxNs462 O ∧ ∀ x : AuxNs835 V, F.val x = Real.log (φ (aux_sym_5630 (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := AuxStruct18.log_eq_lem_22 hφ
  refine ⟨F, fun {V'} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [F.aux_sym_10984 S y fun v => isEmptyElim v, F.aux_sym_10984 T y fun v => isEmptyElim v]
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (aux_ne_zero_lem_129 hS y)
  rw [hF, hF]
  exact Real.log_le_log (one_pos.trans_le (hφ.aux_sym_95 _ t ht)) (aux_sym_3024 _ _ (h.push y))

theorem aux_lem_16323 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : AuxStruct18 V, F.AuxNs462 O → F.val (aux_sym_2072 S id) ≤ F.val (aux_sym_2072 T id)) : AuxNs3436 O S T := by
  by_contra hcon
  have h_step_51736 := aux_ne_zero_lem_129 h0 (id : V → V)
  obtain ⟨φ, hφ, hlt, aux_sym_3024⟩ := aux_lem_27574 (O := O) (S := push id S) (hT.push id) h_step_51736 fun H =>
    hcon ((H.aux_lem_18878 hT (AuxNs289.aux_lem_24123 T)).aux_lem_15440 hT (AuxNs289.aux_lem_3751 S))
  obtain ⟨F, hF, aux_sym_1515⟩ := aux_lem_32147 hφ aux_sym_3024
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h_step_51736
  have hle := h F hF
  rw [aux_sym_1515, aux_sym_1515] at hle
  exact absurd hle (not_le.2 (Real.log_lt_log (one_pos.trans_le (hφ.aux_sym_95 _ t ht)) hlt))

end aux_sym_4249.OrderDual
