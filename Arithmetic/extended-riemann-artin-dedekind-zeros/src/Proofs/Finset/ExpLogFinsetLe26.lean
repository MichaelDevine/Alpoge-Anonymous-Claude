module

public import Proofs.Finset.ExpFinsetCardEqZero2
public import Proofs.Topology.TendstoEventuallyNhdsEqZero3
import Proofs.Topology.EventuallyFilterExp4

@[expose] public section


open Finset

namespace aux_sym_4249.OrderDual

open aux_sym_6343 (Cone aux_decl_822 aux_sym_5630 AuxStruct2 aux_sym_5458 card_lem_35)

theorem aux_le_lem_10647 {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)}
    (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  obtain ⟨f, hf, f1, hR⟩ := hC.aux_decl_25 (Set.range fun W => (l, T * W, 1, S * W))
    (fun r => r.1 * p 0 r.2.1) fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hpos : ∀ m U, 0 ≤ p m U := fun m U => (hC.aux_sym_2926 _ (hp m) U).1
      have hf1 : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
        have := sum_le_sum fun i (_ : i ∈ range N) => h1 i
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
        rw [Finset.sum_apply, sum_range_succ']
        linarith [hpos 0 1]
      rw [div_lt_iff₀ hε] at hN
      have aux_sym_3785 : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by nlinarith
      refine ⟨_, hC.aux_sym_39 p hp _, by nlinarith, ?_⟩
      rintro _ ⟨W, rfl⟩
      have hs := sum_le_sum fun m (_ : m ∈ range (N + 1)) => step m W
      rw [← mul_sum, sum_range_succ] at hs
      simp only [Finset.sum_apply, sum_range_succ' _ N] at *
      nlinarith [mul_le_mul_of_nonneg_left aux_sym_3785 (mul_nonneg hl (hpos 0 (T * W))),
        mul_nonneg hl (hpos (N + 1) (T * W))]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {O : AuxNs5159}

noncomputable def ν (O : AuxNs5159) (B : (∀ v, Y v) → ℚ) (U : aux_decl_822 ℚ V) : ℝ :=
  (sInf {J : ℕ | AuxNs3436 O U.f (aux_sym_6806 (finset_aux (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem aux_le_lem_5012 {U : aux_decl_822 ℚ V} {J : ℕ} (h : AuxNs3436 O U.f (aux_sym_6806 (finset_aux (A := Fin J) univ) B)) :
    ν O B U ≤ J :=
  Nat.cast_le.mpr (Nat.sInf_le h)

theorem aux_eq_lem_11503 (hB : Integral B) (h0 : B ≠ 0) (U : aux_decl_822 ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ AuxNs3436 O U.f (aux_sym_6806 (finset_aux (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | AuxNs3436 O U.f (aux_sym_6806 (finset_aux (A := Fin J) univ) B)})
    ⟨_, AuxNs3436.aux_lem_24561 ((of_finset_lem_158 _).aux_sym_6806 hB) (AuxNs289.AuxNs2555.card U.f h0)⟩⟩

theorem aux_sym_699 (hB : Integral B) (h0 : B ≠ 0) : AuxStruct2 (ν O B) where
  mono S T h := by
    obtain ⟨J, aux_sym_5952, h'⟩ := aux_eq_lem_11503 (O := O) hB h0 T
    rw [aux_sym_5952]
    exact aux_le_lem_5012 (AuxNs3436.aux_lem_15440 ((of_finset_lem_158 _).aux_sym_6806 hB) h h')
  add X _ F G := by
    obtain ⟨J, aux_sym_5952, h⟩ := aux_eq_lem_11503 (O := O) hB h0 (aux_sym_5630 F)
    obtain ⟨J', hJ', h'⟩ := aux_eq_lem_11503 (O := O) hB h0 (aux_sym_5630 G)
    have := aux_le_lem_5012 (U := aux_sym_5630 (F + G)) (aux_lem_9145 hB h0 h h')
    push_cast at this
    linarith
  zero X _ := le_antisymm
    (by simpa using aux_le_lem_5012 (U := aux_sym_5630 0) (J := 0)
          (AuxNs3436.aux_lem_24561 ((of_finset_lem_158 _).aux_sym_6806 hB) (aux_lem_7328 _).aux_sym_81))
    (by unfold ν; positivity)

theorem aux_lem_32696 {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, X' v) → ℚ} {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : AuxNs3436 O S T)
    (h' : AuxNs3436 O (aux_sym_6806 T U) B) : AuxNs3436 O (aux_sym_6806 S U) B := by
  obtain ⟨q, hq, h_step_51167⟩ := aux_lem_3193 U
  have hU := AuxNs451.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (Nat.cast_pos.mpr hq).ne'] at hU
  exact AuxNs3436.aux_lem_15440 hB ((AuxNs451.aux_sym_169 S).aux_sym_6806 hU)
    ((h.aux_sym_6806 _ h_step_51167).trans hB (AuxNs3436.aux_lem_15440 hB ((AuxNs451.aux_sym_169 T).aux_sym_6806 (AuxNs451.smul _ U)) h'))

def auxDef_10815 (O : AuxNs5159) (V : Type) [Fintype V] [DecidableEq V] :
    Set (ℝ × aux_decl_822 ℚ V × ℝ × aux_decl_822 ℚ V) :=
  {r | ∃ S T : aux_decl_822 ℚ V, AuxNs3436 O S.f T.f ∧ r = (1, S, 1, T)}

theorem aux_le_lem_472 (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ auxDef_10815 O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, aux_sym_5952, h'⟩ := aux_eq_lem_11503 (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, aux_sym_5952]
  exact aux_le_lem_5012 (U := S * U) (aux_lem_32696 ((of_finset_lem_158 _).aux_sym_6806 hB) h h')

theorem aux_le_lem_4992 {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (m : ℕ) (W : aux_decl_822 ℚ V) :
    ν O (aux_sym_9569 (m + 1) T) (aux_sym_5630 (aux_sym_9569 (m + 1) S) * (aux_sym_5630 T * W)) ≤
      ν O (aux_sym_9569 m T) (aux_sym_5630 (aux_sym_9569 m S) * (aux_sym_5630 S * W)) := by
  obtain ⟨J, aux_sym_5952, h⟩ := aux_eq_lem_11503 (O := O) (hT.aux_sym_9569 m) (aux_sym_9249 h0 m) (aux_sym_5630 (aux_sym_9569 m S) * (aux_sym_5630 S * W))
  rw [aux_sym_5952]
  refine aux_le_lem_5012 (AuxNs3436.aux_lem_15440 ((of_finset_lem_158 _).aux_sym_6806 (hT.aux_sym_9569 _))
    (AuxNs451.sub' (S := aux_sym_6806 (aux_sym_9569 (m + 1) S) (aux_sym_6806 T W.f)) (T := aux_sym_6806 (aux_sym_6806 (aux_sym_9569 m S) (aux_sym_6806 S W.f)) T)
      (fun v x => ((Fin.tail x.1, x.1 0, x.2.2), x.2.1)) fun x => ?_)
    (AuxNs3436.aux_lem_18878 ((of_finset_lem_158 _).aux_sym_6806 (hT.aux_sym_9569 _)) (h.aux_sym_6806 T hT)
      (AuxNs451.sub' (fun v x => (x.1.1, Fin.cons x.2 x.1.2)) fun x => ?_)))
  · simp only [aux_sym_6806, aux_sym_9569, Fin.prod_univ_succ, Fin.tail]
    ring
  · dsimp [aux_sym_6806, aux_sym_9569]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

theorem aux_lem_27574 {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : ¬AuxNs3436 O S T) :
    ∃ φ : aux_decl_822 ℚ V → ℝ, aux_sym_5458 φ ∧ φ (aux_sym_5630 T) < φ (aux_sym_5630 S) ∧
      ∀ S' T' : aux_decl_822 ℚ V, AuxNs3436 O S'.f T'.f → φ S' ≤ φ T' := by
  have := mt (AuxNs3436.of_exp_lem_13 hT h0) h
  push_neg at this
  obtain ⟨η, hη, hno⟩ := this
  have hC := (card_lem_35 (K := ℚ) (V := V)).aux_sym_23 (auxDef_10815 O V)
  have hν := fun m => And.intro (aux_sym_699 (O := O) (hT.aux_sym_9569 m) (aux_sym_9249 h0 m))
    (aux_le_lem_472 (O := O) (hT.aux_sym_9569 m) (aux_sym_9249 h0 m))
  obtain ⟨f, hf, f1, aux_sym_5024⟩ := aux_le_lem_10647 hC (aux_sym_5630 S) (aux_sym_5630 T) (Real.exp_pos η).le
    (fun m => Real.exp (-(η * m)) • fun W => ν O (aux_sym_9569 m T) (aux_sym_5630 (aux_sym_9569 m S) * W))
    (fun m => hC.smul _ (hC.tr _ (hν m) _) _ (Real.exp_pos _).le) (fun m => by
      obtain ⟨J, aux_sym_5952, aux_sym_10182⟩ := aux_eq_lem_11503 (O := O) (hT.aux_sym_9569 (m + 1)) (aux_sym_9249 h0 (m + 1))
        (aux_sym_5630 (aux_sym_9569 (m + 1) S))
      have hlt := lt_of_not_ge fun hle => hno (m + 1) J m.succ_pos hle aux_sym_10182
      simp only [Pi.smul_apply, smul_eq_mul, hC.one _ (hν (m + 1)), aux_sym_5952, Real.exp_neg]
      rw [inv_mul_eq_div, one_le_div (Real.exp_pos _)]
      exact hlt.le) fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      rw [show η + -(η * ↑(m + 1)) = -(η * m) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left (aux_le_lem_4992 S hT h0 m W) (Real.exp_pos _).le
  obtain ⟨φ, hφ, hR⟩ := AuxStruct2.aux_sym_251 hf.1 f1 (insert (Real.exp η, aux_sym_5630 T, 1, aux_sym_5630 S) (auxDef_10815 O V)) (by
    rintro r (rfl | hr) U
    · simpa using aux_sym_5024 U
    · exact hf.2 r hr U)
  obtain ⟨t, ht⟩ := Function.ne_iff.mp h0
  have h1 := hR _ (Set.mem_insert _ _)
  have h2 := hφ.aux_sym_95 T t ht
  refine ⟨φ, hφ, ?_, fun S' T' h => by
    simpa using hR (1, S', 1, T') (Set.mem_insert_of_mem _ ⟨S', T', h, rfl⟩)⟩
  dsimp only at h1
  nlinarith [Real.add_one_lt_exp hη.ne']

theorem aux_lem_32147 {φ : aux_decl_822 ℚ V → ℝ} (hφ : aux_sym_5458 φ)
    (aux_sym_3024 : ∀ S T : aux_decl_822 ℚ V, AuxNs3436 O S.f T.f → φ S ≤ φ T) :
    ∃ F : AuxStruct18 V, F.AuxNs462 O ∧ ∀ x : AuxNs835 V, F.val x = Real.log (φ (aux_sym_5630 (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := AuxStruct18.log_eq_lem_22 hφ
  refine ⟨F, fun {W} X' Y' _ _ _ _ S T y _ _ hS0 _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty W with _ | _
  · exact (F.aux_sym_10984 S y isEmptyElim).trans_le (F.aux_sym_10984 T y isEmptyElim).ge
  rw [hF, hF]
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (aux_ne_zero_lem_129 hS0 y)
  exact Real.log_le_log (by linarith [hφ.aux_sym_95 _ t ht]) (aux_sym_3024 _ _ (h.push y))

theorem aux_lem_16323 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : AuxStruct18 V, F.AuxNs462 O → F.val (aux_sym_2072 S id) ≤ F.val (aux_sym_2072 T id)) : AuxNs3436 O S T := by
  by_contra hST
  obtain ⟨φ, hφ, hlt, aux_sym_3024⟩ := aux_lem_27574 (hT.push id) (aux_ne_zero_lem_129 h0 id) fun h' =>
    hST (AuxNs3436.aux_lem_15440 hT (AuxNs289.aux_lem_3751 S) (AuxNs3436.aux_lem_18878 hT h' (AuxNs289.aux_lem_24123 T)))
  obtain ⟨F, hF, aux_sym_1515⟩ := aux_lem_32147 hφ aux_sym_3024
  have := h F hF
  rw [aux_sym_1515, aux_sym_1515] at this
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (aux_ne_zero_lem_129 h0 id)
  exact absurd this (not_le.mpr (Real.log_lt_log (by linarith [hφ.aux_sym_95 _ t ht]) hlt))

end aux_sym_4249.OrderDual
