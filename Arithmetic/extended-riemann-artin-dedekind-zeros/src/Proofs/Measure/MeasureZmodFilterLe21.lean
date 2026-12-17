module

public import Proofs.Measure.MeasureZmodFilter12
public import Proofs.Measure.MeasureMatrixSubgroupMem2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.MeasureZmodNs117

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.aux_sym_86.MeasureZmodNs111
open aux_sym_4249.AuxNs4096 AuxNs355 aux_sym_10207.MeasureMatrixNs7

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem aux_le_lem_2033 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y : X) :
    aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h := aux_eq_lem_15214 x y
  have hi := (abs_le.1 (aux_le_lem_2748 x y)).2
  have h2 : aux_sym_2804 (x ⊞₂ y) ^ 2 ≤ (aux_sym_2804 x + aux_sym_2804 y) ^ 2 := by
    rw [h]; nlinarith [aux_sym_6881 x, aux_sym_6881 y]
  exact (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by positivity [aux_sym_6881 x, aux_sym_6881 y]) two_ne_zero).1 h2

private theorem sum_le_of_finset_lem_46 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} (s : Finset σ)
    (u : σ → X) : aux_sym_2804 (aux_sym_4518 s u) ≤ ∑ i ∈ s, aux_sym_2804 (u i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (aux_le_lem_2033 _ _).trans (add_le_add le_rfl ih)

private theorem card_le_of_zmod_log_lem_2 {A : aux_sym_1797 → ∀ α, ZMod (Q α)} (hA : AuxNs2909 A) {z : ℝ} (hz : ∀ α, Real.log (Q α) ≤ z) :
    H A ≤ Fintype.card (Φ × Fin (r + 1)) * z := by
  rw [AuxNs2909.H hA, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast
  rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
  calc ∑ α, Real.log (Q α) ≤ ∑ _α : Φ × Fin (r + 1), z := Finset.sum_le_sum fun α _ => hz α
    _ = Fintype.card (Φ × Fin (r + 1)) * z := by simp

theorem le_of_zmod_log_lem_5 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, AuxNs5949 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (aux_sym_5417 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : aux_sym_1797 → ∀ α, ZMod (Q' α)) (A : aux_sym_1797 → ∀ α, ZMod (Q α)) (h_step_27813 : AuxNs2909 (aux_sym_352 X A))
    (P : Nat.Primes) (h_step_32314 : P ∈ sc.ω.S)
    (E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : AuxNs2909 E)
    (h_step_37732 : ∀ α, aux_sym_297 (fun o => E o α ≠ aux_sym_4713 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) :
    aux_sym_2804 (zmodFinsetDef_11 (w := w) P sc.n (nnrealDef_48 ρ₀ g) E v) ≤ sc.T ^ (1 / 200 : ℝ) ∧
      aux_sym_2804 (zmodNnrealFinsetDef_23 (w := w) P ρ₀ A) ≤ sc.T ^ (1 / 200 : ℝ) ∧
      -(aux_sym_7357.aux_decl_302 sc 3 * aux_sym_2804 (zmodNnrealFinsetDef_23 (w := w) P ρ₀ A)) ≤
        aux_sym_6129 (zmodFinsetDef_11 (w := w) P sc.n (nnrealDef_48 ρ₀ g) E v) (zmodNnrealFinsetDef_23 (w := w) P ρ₀ A) := by
  have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P h_step_32314
  set t := zmodFinsetDef_11 (w := w) P sc.n (nnrealDef_48 ρ₀ g) E v with ht
  set p := zmodNnrealFinsetDef_23 (w := w) P ρ₀ A with hp
  set ϱ : ℝ≥0 := (r : ℝ≥0) + ρ₀ with h_step_35696
  set u := sc.T ^ (1 / 1000 : ℝ) with h_step_24134
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := zero_le_one.trans aux_sym_9572
  have hu1 : 1 ≤ u := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have hu0 : 0 ≤ u := by linarith
  have hu3 : u ^ 3 ≤ sc.T ^ (1 / 200 : ℝ) := by
    rw [h_step_24134, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hu2 : u ^ 2 ≤ sc.T ^ (1 / 200 : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by norm_num)) hu3
  have h_step_22072 : u * u ≤ sc.T := by
    rw [h_step_24134, ← Real.rpow_add (zero_lt_one.trans_le aux_sym_9572)]
    calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_38379 : (ϱ : ℝ) ≤ u := by rw [h_step_35696]; push_cast; exact hρ
  have hcard : (Fintype.card (Φ × Fin (r + 1)) : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hΦ : (Fintype.card Φ : ℝ) ≤ u := by
    refine le_trans ?_ hnm
    rw [hcard]
    have h0 : (0 : ℝ) ≤ Fintype.card Φ := by positivity
    nlinarith
  have hA : AuxNs2909 A := aux_sym_1069.aux_sym_10511 h_step_27813
  have hX : Loc X := h_step_27813.1.comp Prod.fst
  have h_step_34477 : Indep A X := (AuxNs2909.aux_lem_150 h_step_27813).symm
  have ha : ∀ φ, auxDef_3059 sc.n (nnrealDef_48 ρ₀ g φ) := fun φ i => (hst (φ, i)).smul _
  have h_step_2350 : ∀ φ i, ∀ μ ∈ aux_decl_165 (P : ℕ), nnrealDef_48 ρ₀ g φ i 0 μ ≤ ϱ := by
    intro φ i μ _
    show (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ϱ
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ (r : ℝ≥0) := by exact_mod_cast Nat.sub_le r i
    calc (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ((r : ℝ≥0) + ρ₀) * 1 :=
          mul_le_mul (add_le_add h1 le_rfl) (hg _ _ _) (by positivity) (by positivity)
      _ = ϱ := mul_one _
  have h_step_15694 : H A ≤ u * u :=
    (card_le_of_zmod_log_lem_2 hA aux_sym_5417).trans (mul_le_mul_of_nonneg_right hnm hu0)
  have h_step_39879 : ∀ {Γ : Type} (Z : aux_sym_1797 → Γ), Loc Z → auxDef_10189 Z A → aux_sym_2804 (aux_sym_9505 (w.core P).W' Z) ≤ u := by
    intro Γ Z aux_sym_5944 h_step_8684
    rw [← Real.sqrt_sq (aux_sym_6881 _), aux_eq_lem_12804 aux_sym_5944]
    calc √(H Z) ≤ √(u * u) := Real.sqrt_le_sqrt ((aux_le_lem_9674 hA.1 h_step_8684).trans h_step_15694)
      _ = u := Real.sqrt_mul_self hu0
  have hpn : aux_sym_2804 p ≤ u ^ 2 := by
    rw [hp]
    unfold zmodNnrealFinsetDef_23
    refine (aux_le_lem_2033 _ _).trans ?_
    rw [aux_eq_lem_14871]
    have h1 : aux_sym_2804 (aux_sym_4518 (Finset.range r) fun i => aux_sym_9505 (w.core P).W' fun o => zmodDef_88 i (A o)) ≤ r * u := by
      refine (sum_le_of_finset_lem_46 _ _).trans ?_
      calc ∑ i ∈ Finset.range r, aux_sym_2804 (aux_sym_9505 (w.core P).W' fun o => zmodDef_88 i (A o))
          ≤ ∑ _i ∈ Finset.range r, u :=
            Finset.sum_le_sum fun i _ => h_step_39879 _ (hA.1.comp (zmodDef_88 i)) (fun o o' h => congrArg (zmodDef_88 i) h)
        _ = r * u := by simp
    have h2 := h_step_39879 A hA.1 (fun o o' h => h)
    calc aux_sym_2804 (aux_sym_4518 (Finset.range r) fun i => aux_sym_9505 (w.core P).W' fun o => zmodDef_88 i (A o)) +
          ρ₀ * aux_sym_2804 (aux_sym_9505 (w.core P).W' A) ≤ r * u + ρ₀ * u := by gcongr
      _ = ((r : ℝ) + ρ₀) * u := by ring
      _ ≤ u * u := by gcongr
      _ = u ^ 2 := by ring
  have h_step_660 : (sc.n : ℝ) * Real.log P ≤ u := by
    have h_step_43370 := (sc.aux_sym_7862 P h_step_32314).2
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.prop.pos
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := by gcongr
      _ ≤ u := aux_sym_9897.2.1
  have hsq : √((Fintype.card (Fin (r + 1)) : ℝ) * sc.n * Real.log P) ≤ ((r : ℝ) + 1) * u := by
    have hx1 : 1 ≤ ((r : ℝ) + 1) * u := by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    calc √((Fintype.card (Fin (r + 1)) : ℝ) * sc.n * Real.log P)
        ≤ √((((r : ℝ) + 1) * u) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [Fintype.card_fin, mul_assoc]
          push_cast
          calc ((r : ℝ) + 1) * (sc.n * Real.log P) ≤ ((r : ℝ) + 1) * u := by gcongr
            _ ≤ (((r : ℝ) + 1) * u) ^ 2 := by nlinarith
      _ = ((r : ℝ) + 1) * u := Real.sqrt_sq (by positivity)
  have aux_sym_3753 : ∀ φ, aux_sym_2804 (zmodDef_159 (w.sys P h7) sc.n (nnrealDef_48 ρ₀ g φ) (fun o l => E o (φ, l)) v) ≤
      ϱ * (((r : ℝ) + 1) * u) := by
    intro φ
    have aux_sym_5944 := of_zmod_lem_27 P sc.n hE φ
    cases v with
    | none =>
      refine (aux_sym_9833.Cone.log_card_le_of_nnreal_lem_3 (w.sys P h7) (fun i => ha φ (Fin.rev i))
        (fun i μ hμ => h_step_2350 φ (Fin.rev i) μ hμ) aux_sym_5944).trans ?_
      gcongr
    | some z =>
      refine (aux_sym_9833.Cone.log_card_le_of_nnreal_lem_3 (w.sys P h7) (ha φ) (h_step_2350 φ) (of_zmod_lem_269 P sc.n aux_sym_5944 z)).trans ?_
      gcongr
  have aux_sym_1982 : aux_sym_2804 t ≤ u ^ 3 := by
    rw [ht]
    unfold zmodFinsetDef_11
    simp only [h7, ↓reduceDIte]
    refine (sum_le_of_finset_lem_46 _ _).trans ?_
    refine (Finset.sum_le_sum fun φ _ => aux_sym_3753 φ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card Φ : ℝ) * (ϱ * (((r : ℝ) + 1) * u)) = (Fintype.card Φ * ((r : ℝ) + 1)) * ϱ * u := by ring
      _ ≤ u * u * u := by
          gcongr
          rw [← hcard]; exact hnm
      _ = u ^ 3 := by ring
  set η : ℝ := Fintype.card Φ * (4 * ϱ * (2 * sc.e)) with hη
  have aux_sym_4717 : ∀ g' : auxDef_4947, aux_decl_574 g' X = X → dist (g' • t) t ≤ η := by
    intro g' hg'
    rw [ht, eq_of_zmod_lem_331 P sc.n h7 _ ha v hE g', dist_comm]
    refine (dist_card_le_of_zmod_lem_10 P sc.n h7 _ ha h_step_2350 v hE (hE.aux_decl_574 g')).trans ?_
    have hs := le_of_zmod_card_lem aux_sym_9897 P h_step_32314 hnm X hX E hE h_step_37732 g' hg'
    rw [hη]
    gcongr
  obtain ⟨q, hqX, hqt⟩ := dist_le_lem_337 X aux_sym_4717
  have hqp : 0 ≤ aux_sym_6129 q p := by
    rw [hp]
    unfold zmodNnrealFinsetDef_23
    refine le_trans ?_ (aux_lem_27896 q _ _)
    have h1 : ∀ i, aux_sym_6129 q (aux_sym_9505 (w.core P).W' fun o => zmodDef_88 i (A o)) = 0 := fun i =>
      (aux_eq_zero_lem_205 (h_step_34477.symm.mono (fun o o' h => h) (fun o o' h => congrArg (zmodDef_88 i) h)) hqX).2
    have h2 : aux_sym_6129 q (aux_sym_9505 (w.core P).W' A) = 0 := (aux_eq_zero_lem_205 h_step_34477.symm hqX).2
    have h3 := sum_lem_175 q (Finset.range r) fun i => aux_sym_9505 (w.core P).W' fun o => zmodDef_88 i (A o)
    simp only [h1, Finset.sum_const_zero] at h3
    rw [eq_of_nnreal_lem_359, h2, mul_zero]
    linarith
  have h_step_19185 : η ≤ aux_sym_7357.aux_decl_302 sc 3 := by
    have he := sc.aux_sym_1729
    have aux_sym_8200 : (Fintype.card Φ : ℝ) * ϱ ≤ sc.T :=
      (mul_le_mul hΦ h_step_38379 (by positivity) hu0).trans h_step_22072
    have h1 := aux_sym_10207.aux_sym_7357.LogNnrealNs4.aux_le_lem_9221 aux_sym_9897
    have h13 : aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 3 := by
      unfold aux_sym_7357.aux_decl_302
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have h_step_21241 : η = 8 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e := by rw [hη]; ring
    rw [h_step_21241]
    have h_step_46257 : 8 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e ≤ 8 * (sc.T * sc.e) := by
      rw [mul_assoc]; gcongr
    have h_step_39840 : 0 ≤ sc.T * sc.e := by positivity
    have h_step_48525 : 1000 * (sc.T * sc.e) ≤ aux_sym_7357.aux_decl_302 sc 1 := by rw [← mul_assoc]; exact h1
    linarith
  have hdist : dist t q ≤ aux_sym_7357.aux_decl_302 sc 3 := by rw [dist_comm]; exact hqt.trans h_step_19185
  refine ⟨aux_sym_1982.trans hu3, hpn.trans hu2, ?_⟩
  have hd := (abs_le.1 (aux_le_lem_3977 p t q)).1
  rw [aux_sym_876 p q] at hd
  rw [aux_sym_876 t p]
  have hpn0 := aux_sym_6881 p
  nlinarith

end aux_sym_10207.aux_sym_86.MeasureZmodNs117
