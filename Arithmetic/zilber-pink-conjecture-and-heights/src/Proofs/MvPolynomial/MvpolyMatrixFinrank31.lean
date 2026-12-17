module
public import Proofs.MvPolynomial.MvpolyMatrixFinrankMem3
public import Proofs.MvPolynomial.MvpolySubmodulePrimeNeZero2
public import Proofs.MvPolynomial.MvpolyPrimeEqZero2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096
open MvPolynomial aux_sym_9450
open scoped NNReal

def aux_sym_2745 (m r₀ B l s κ : ℕ) (aux_sym_2856 aux_sym_7745 : ℝ≥0) (t : ℝ) : aux_sym_584 where
  n := m + 1
  r₀ := r₀
  B := B
  θ := t / (20 * (m + 1))
  g e := t * ((e - 1) * l - (s + 2) * e)
  aux_sym_2856 := aux_sym_2856
  aux_sym_7745 := aux_sym_7745
  γ₁ := t * ((aux_sym_2856 + aux_sym_7745) * (l + s) + 1)
  g₂ := t * (2 * κ + 4 - 1 / 2)
  γ₂ := t * (3 / 5 * (3 * κ + 5))
  aux_sym_4184 := (t / (20 * (m + 1)) / 2) ^ Fintype.card (aux_sym_9450.aux_sym_384 (auxDef_13604 (m + 1)))

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {N : ℝ}

theorem eq_zero_of_zmod_eval_lem {x y : aux_sym_7815 (AuxNs4792 (aux_sym_3628 (ZMod (p ^ (m + 1)))))}
    (h : x.eval (auxDef_2058 p (aux_sym_1256.aux_sym_7932 p) (m + 1) N) ≤ y.eval (auxDef_2058 p (aux_sym_1256.aux_sym_7932 p) (m + 1) N)) : finrankEvalDef_2 p (m + 1) N x y = 0 := by
  rw [finrankEvalDef_2, eq_zero_of_submodule_lem_7 h, zero_div]

theorem aux_le_lem {K : Type} [Field K] [CharP K p] {d B : ℕ} {Ξ : (Fin d → ℤ) → aux_sym_3628 ℤ} {T : Finset (Fin 7)} {θ θ' : ℝ}
    {y : aux_sym_3628 (ZMod (p ^ (m + 1)))} {z : Fin d → ℤ} (hy : ∀ l, y l = (Ξ z l : ZMod (p ^ (m + 1))))
    (h : ∀ Q ∈ submoduleDef_45 p (auxDef_13604 (m + 1)) K 1 N, (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      Q ∈ submoduleComapDef _ K (wittDef_21 p K (Ξ ω)) (aux_sym_5845 T) (θ * N)) → Q ∈ submoduleComapDef _ K (wittDef_21 p K (Ξ z)) (aux_sym_5845 T) (θ' * N)) :
    (aux_sym_7815.atom (AuxNs4792.t y T θ')).eval (auxDef_2058 p K (m + 1) N) ≤
      (up _ (aux_sym_7815.listDef_3 (.atom (.t (Ξ 0) T θ)) ((aux_sym_7090 d B).map fun ω => .atom (.t (Ξ ω) T θ)))).eval
        (auxDef_2058 p K (m + 1) N) := by
  rw [eval_eq_lem_123, iff_of_submodule_lem_16]
  intro Q hQ
  have hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ submoduleComapDef _ K (wittDef_21 p K (Ξ ω)) (aux_sym_5845 T) (θ * N) ⊓ aux_sym_8139 p _ K N := by
    intro ω hb
    have := (eval_iff_of_submodule_list_lem.1 hQ).2 _ (List.mem_map.2 ⟨ω, aux_mem_lem_335 hb, rfl⟩)
    rwa [aux_sym_7815.eval_eq_lem_46, submoduleDef_116, eq_of_submodule_lem_11] at this
  have hO := (hω 0 fun _ => ⟨le_rfl, Int.natCast_nonneg B⟩).2
  rw [aux_sym_7815.eval_eq_lem_46, auxDef_2058, eq_of_submodule_lem_11, eq_of_zmod_lem_338 fun l _ => hy l]
  exact ⟨h Q (aux_le_lem_2928 hO) fun ω hb => (hω ω hb).1, hO⟩

theorem of_zmod_lem_79 {z : ℤ} (h : IsUnit (z : ZMod (p ^ (m + 1)))) : ¬ (p : ℤ) ∣ z := by
  intro hz
  have h1 := h.map (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p))
  rw [map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd z p).2 hz] at h1
  exact not_isUnit_zero h1

theorem aux_le_lem_839 {l κ δ T₁ : ℕ} {T : ℝ} (aux_sym_9572 : 1 ≤ T₁) (hδ : δ ≤ κ) (hT : T₁ * (l + 1) + 20 ≤ T) :
    20 ≤ T ∧ ∃ k G G' : ℕ, (k : ℝ) * T₁ ≤ T ∧ (T - k * T₁) * l ≤ T ∧ δ * k ≤ G' ∧ δ * k + G ≤ 2 * G' ∧
      (2 * κ + 4) * T ≤ G ∧ 2 * (G' : ℝ) ≤ (3 * κ + 4) * T + 3 := by
  have h1 : (1 : ℝ) ≤ T₁ := by exact_mod_cast aux_sym_9572
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h_step_22942 : (δ : ℝ) ≤ κ := by exact_mod_cast hδ
  have h_step_44386 : 20 ≤ T := by nlinarith
  have hq : 0 ≤ T / T₁ := div_nonneg (by linarith) (by linarith)
  set k := ⌊T / T₁⌋₊
  set G := ⌈(2 * κ + 4) * T⌉₊
  have aux_sym_6640 : (k : ℝ) * T₁ ≤ T := (le_div_iff₀ (by linarith)).1 (Nat.floor_le hq)
  have aux_sym_969 : T < (k + 1) * T₁ := (div_lt_iff₀ (by linarith)).1 (Nat.lt_floor_add_one _)
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_33949 : (k : ℝ) ≤ T := by nlinarith
  have aux_sym_4939 : (2 * κ + 4) * T ≤ G := Nat.le_ceil _
  have aux_sym_7803 : (G : ℝ) < (2 * κ + 4) * T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdk : (δ : ℝ) * k ≤ κ * T := mul_le_mul h_step_22942 h_step_33949 aux_sym_6142 (Nat.cast_nonneg κ)
  have h_step_34721 : δ * k ≤ G := by
    have : ((δ * k : ℕ) : ℝ) ≤ G := by push_cast; nlinarith
    exact_mod_cast this
  refine ⟨h_step_44386, k, G, (δ * k + G + 1) / 2, aux_sym_6640, ?_, by omega, by omega, aux_sym_4939, ?_⟩
  · have : (T - k * T₁) * l ≤ T₁ * l := mul_le_mul_of_nonneg_right (by linarith) hl
    nlinarith
  · have h2 : 2 * ((δ * k + G + 1) / 2) ≤ δ * k + G + 1 := Nat.mul_div_le _ _
    have h3 : ((2 * ((δ * k + G + 1) / 2) : ℕ) : ℝ) ≤ ((δ * k + G + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    nlinarith

theorem finset_le_of_mvpoly_zmod_lem {r₀ B₀ l s κ : ℕ} {aux_sym_2856 aux_sym_7745 : ℝ≥0} {t : ℝ} (ha : aux_sym_2856 ≤ 3 / 5) (hb : aux_sym_7745 ≤ 3 / 5) (ht : 0 < t)
    (hK : t * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s + 1 : ℕ)) + 3 * κ + 6) = 1)
    (hN : (8 * (m + 1) ^ 2 : ℕ) * (l + 1) + 20 ≤ t * N) (hN' : (Fintype.card (aux_sym_9450.aux_sym_384 (auxDef_13604 (m + 1))) : ℝ) ≤ N)
    {h : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)} {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (hc : aux_sym_2528 p _ _ h ∈ submoduleDef_110 p (aux_sym_1256.aux_sym_7932 p) m (r₀ ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (x y : ZMod (p ^ (m + 1))) (hy : IsUnit y) (hxy : IsUnit (x + y)) :
    (aux_sym_2745 m r₀ B₀ l (s + 1) κ aux_sym_2856 aux_sym_7745 t).aux_sym_4184 ≤ finrankEvalDef_2 p (m + 1) N
      (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ (aux_sym_2745 m r₀ B₀ l (s + 1) κ aux_sym_2856 aux_sym_7745 t).θ))
      (up _ (aux_sym_2745 m r₀ B₀ l (s + 1) κ aux_sym_2856 aux_sym_7745 t).k₂) := by
  set c := aux_sym_2745 m r₀ B₀ l (s + 1) κ aux_sym_2856 aux_sym_7745 t
  obtain ⟨hu, k, G, G', aux_sym_6640, aux_sym_969, aux_sym_1538, aux_sym_5488, hG, hG'⟩ :=
    aux_le_lem_839 (T₁ := 8 * (m + 1) ^ 2) (Nat.one_le_iff_ne_zero.2 (by positivity)) hδ hN
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have aux_sym_6804 : 0 < N := by nlinarith
  have hθ : 0 < c.θ := by show 0 < t / (20 * (m + 1)); positivity
  have hw : 0 < c.θ * N := mul_pos hθ aux_sym_6804
  have h_step_26345 : 20 * ((m + 1) * (c.θ * N)) = t * N := by
    show 20 * ((m + 1) * (t / (20 * (m + 1)) * N)) = t * N
    field_simp
  have hw1 : c.θ * N ≤ (m + 1) * (c.θ * N) := by nlinarith
  have hKN : t * N * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s + 1 : ℕ)) + 3 * κ + 6) = N := by
    rw [mul_comm t N, mul_assoc, hK, mul_one]
  have h_step_54076 : aux_sym_2528 p _ _ (h ^ k) ∈ submoduleDef_110 p (aux_sym_1256.aux_sym_7932 p) m (r₀ ^ 2) l (t * N) (s + 1) (δ * k : ℕ) := by
    have := aux_mem_lem_922 hc k
    rw [← map_pow] at this
    refine aux_le_lem_9429 (aux_le_lem_1114 hl (Nat.cast_nonneg s) (by positivity) aux_sym_6640 aux_sym_969) (le_of_eq (by push_cast; ring)) this
  have key : ∀ Q ∈ submoduleDef_41 p (auxDef_13604 (m + 1)) (aux_sym_1256.aux_sym_7932 p) 1 (c.θ * N),
      aux_sym_9571 p _ m G' * Q ∈ aux_sym_8427 p _ _ N (c.k₂.eval (submoduleDef_116 p (aux_sym_1256.aux_sym_7932 p) m N)) := fun Q hQ =>
    eval_mem_of_mvpoly_lem_7 c (pow_ne_zero k h0) (hh.pow k) aux_sym_1538 aux_sym_5488 h_step_54076 hw.le ha hb (by positivity)
      (fun e he _ => by
        have aux_sym_7719 : (1 : ℝ) ≤ e := by exact_mod_cast he
        have h2 : (m + 1) * (c.θ * N) ≤ e * ((m + 1) * (c.θ * N)) := le_mul_of_one_le_left (by positivity) aux_sym_7719
        have h3 : e * (c.θ * N) ≤ e * ((m + 1) * (c.θ * N)) := mul_le_mul_of_nonneg_left hw1 (by positivity)
        show (t * ((e - 1) * l - ((s + 1 : ℕ) + 2) * e) + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤ _
        push_cast
        nlinarith)
      (by
        show (aux_sym_2856 + aux_sym_7745 : ℝ) * (t * N * (l + (s + 1))) + 4 * (c.θ * N) < t * ((aux_sym_2856 + aux_sym_7745) * (l + (s + 1 : ℕ)) + 1) * N
        push_cast
        nlinarith)
      (by
        simp only [show c.r₀ = r₀ from rfl]
        push_cast at hKN ⊢
        nlinarith)
      (by
        show (t * (2 * κ + 4 - 1 / 2) + 2 * c.θ) * N + 3 * (c.θ * N) < G
        nlinarith)
      (by
        show 3 / 5 * (2 * (G' : ℝ)) + c.θ * N ≤ t * (3 / 5 * (3 * κ + 5)) * N
        nlinarith) hQ
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hF : ev _ _ (aux_sym_1754 p (aux_sym_1256.aux_sym_7932 p) ![x, y, x, y, 0, 0, 0]) (aux_sym_9571 p _ m G') ≠ 0 :=
    aux_ne_zero_lem_329 G' (of_zmod_lem_79 (m := m) (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_zero] using hy)) (of_zmod_lem_79 (m := m) (by simpa only [Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hxy))
  have hpos : (0 : ℝ) < Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p (auxDef_13604 (m + 1)) (aux_sym_1256.aux_sym_7932 p) N) := by
    have hfin : {a : aux_sym_87 (auxDef_13604 (m + 1)) | aux_sym_377 p 1 a < N}.Finite :=
      (aux_le_lem_6122 (p := p) (dep := auxDef_13604 (m + 1)) N).subset fun a (h : aux_sym_377 p 1 a < N) => le_of_lt h
    have h0 : (0 : aux_sym_87 (auxDef_13604 (m + 1))) ∈ {a : aux_sym_87 (auxDef_13604 (m + 1)) | aux_sym_377 p 1 a < N} := by
      show Finsupp.weight _ 0 < N
      rw [map_zero]
      exact aux_sym_6804
    rw [Subspace.dual_finrank_eq, finrank_lt_lem_3]
    exact Nat.cast_pos.2 ((Set.ncard_pos hfin).2 ⟨0, h0⟩)
  have hr := finrank_finset_le_of_submodule_lem hF key
  rw [finrankEvalDef_2, eval_eq_lem_123, aux_sym_7815.eval_eq_lem_46, le_div_iff₀ hpos]
  exact (finrank_card_le_lem_3 hθ aux_sym_6804 hN').trans hr

theorem aux_sym_299 : primeNnrealDef finrankEvalDef_2 := by
  obtain ⟨s₀, hs₀⟩ := aux_lem_21353
  refine ⟨2 * s₀ + 3, fun r₀ L aux_sym_2856 aux_sym_7745 _ ha _ hb => ?_⟩
  have ha' : (aux_sym_2856 : ℝ) ≤ 3 / 5 := by exact_mod_cast ha
  have hb' : (aux_sym_7745 : ℝ) ≤ 3 / 5 := by exact_mod_cast hb
  have hs : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg s₀
  obtain ⟨m, κ, h_step_35614⟩ := hs₀ ⌈L⌉₊
  have h_step_18868 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set l := ⌈L⌉₊
  have hden : (0 : ℝ) < 2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6 := by positivity
  set t : ℝ := 1 / (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6)
  have ht : 0 < t := one_div_pos.2 hden
  have hK : t * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6) = 1 := one_div_mul_cancel hden.ne'
  set M := ⌈20 * (m + 1) * ((r₀ ^ 2 : ℕ) + 1) / t⌉₊
  obtain ⟨B₁, hB₁⟩ := aux_lem_3221 3 (m + 1) M
  obtain ⟨B₂, hB₂⟩ := aux_lem_3221 2 (m + 1) M
  set c := aux_sym_2745 m r₀ (max B₁ B₂) l (s₀ + 1) κ aux_sym_2856 aux_sym_7745 t
  have hθ : 0 < c.θ := by show 0 < t / (20 * (m + 1)); positivity
  have h_step_10485 : ((r₀ ^ 2 + 1 : ℕ) : ℝ) ≤ M * c.θ := by
    push_cast
    have hM : 20 * (m + 1) * ((r₀ ^ 2 : ℕ) + 1) / t ≤ (M : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ ht] at hM
    show _ ≤ (M : ℝ) * (t / (20 * (m + 1)))
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    push_cast at hM
    linarith
  set aux_sym_7894 : ℝ := (8 * (m + 1) ^ 2 : ℕ) * (l + 1) + 20
  refine ⟨c, t, l, aux_sym_7894 / t + Fintype.card (aux_sym_9450.aux_sym_384 (auxDef_13604 (m + 1))), (max B₁ B₂ + r₀ ^ 2 + κ + 1 : ℕ),
    rfl, rfl, rfl, Nat.succ_pos m, ht, Nat.le_ceil L, hθ, by show 0 < (c.θ / 2) ^ _; positivity, fun e he _ => ?_,
    by show 0 ≤ t * _; positivity, ?_, by show 0 ≤ t * _; positivity, ?_, fun p _ N hp hN _ => ?_⟩
  · have aux_sym_7719 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    show t * ((e - 1) * l - (2 * s₀ + 3) * e) ≤ t * ((e - 1) * l - ((s₀ + 1 : ℕ) + 2) * e)
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  · show t * ((aux_sym_2856 + aux_sym_7745) * (l + (s₀ + 1 : ℕ)) + 1) ≤ t * ((aux_sym_2856 + aux_sym_7745) * l + (2 * s₀ + 3))
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  · show t * (3 / 5 * (3 * κ + 5)) < t * (2 * κ + 4 - 1 / 2)
    exact mul_lt_mul_of_pos_left (by linarith) ht
  have hp' : max B₁ B₂ + r₀ ^ 2 + κ + 1 ≤ p := by exact_mod_cast hp
  have h_step_42629 : 0 < aux_sym_7894 := by positivity
  have hN' : (Fintype.card (aux_sym_9450.aux_sym_384 (auxDef_13604 (m + 1))) : ℝ) ≤ N := by
    have := div_pos h_step_42629 ht
    linarith
  have aux_sym_6804 : 0 < N := by
    have := div_pos h_step_42629 ht
    have := (Nat.cast_nonneg (Fintype.card (aux_sym_9450.aux_sym_384 (auxDef_13604 (m + 1)))) : (0 : ℝ) ≤ _)
    linarith
  have h_step_41961 : aux_sym_7894 ≤ t * N := by
    have : aux_sym_7894 / t ≤ N := by linarith
    rw [div_le_iff₀ ht] at this
    linarith
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h_step_26345 : 0 < c.θ * N := mul_pos hθ aux_sym_6804
  have aux_sym_1515 : ∀ {d : ℕ} (z : Fin d → ZMod (p ^ (m + 1))), (fun i => (((z i).val : ℤ) : ZMod (p ^ (m + 1)))) = z :=
    fun z => funext fun i => by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun z z' T T' θ' hT hz _ => eq_zero_of_zmod_eval_lem ?_, fun z z' T T' θ' hT hz _ => eq_zero_of_zmod_eval_lem ?_,
    fun q hq z => eq_zero_of_zmod_eval_lem ?_, fun v z => eq_zero_of_zmod_eval_lem ?_, fun x y hy hxy => ?_⟩
  · exact le_of_zmod_finset_lem_3 hT hz
  · exact le_of_zmod_finset_lem_2 hT hz
  · have he : q.2 ≤ r₀ ^ 2 := (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2).2
    rw [aux_sym_584.a]
    refine aux_le_lem (Ξ := sig q.1 q.2) (z := fun i => ((z i).val : ℤ))
      (fun l => (congrArg (fun w => sig q.1 q.2 w l) (aux_sym_1515 z)).symm.trans (aux_eq_lem_4464 _ _ _ l)) fun Q hQ hω => ?_
    have hg : ∀ ω : Fin 3 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B₁) → Q ∈ submoduleComapDef _ _
        (wittDef_21 p _ fun l => eval ω (sig q.1 q.2 X l)) (aux_sym_5845 aux_sym_62) (4 * c.θ * N + c.θ * N) := fun ω hb => by
      rw [mvpoly_eval_eq_lem_40, show 4 * c.θ * N + c.θ * N = 5 * c.θ * N by ring]
      exact hω ω fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast le_max_left B₁ B₂)⟩
    have := hB₁ p (by omega) _ (Fin 7) (auxDef_13604 (m + 1)) (fun l => sig q.1 q.2 X l) (r₀ ^ 2 + 1) aux_sym_62 N (c.θ * N)
      (4 * c.θ * N) Q (aux_le_lem_5504 m) (fun l => (mvpoly_le_lem_287 _ _ l).trans (by omega)) h_step_26345
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_step_10485 aux_sym_6804.le) hQ hg (fun i => ((z i).val : ℤ))
    rwa [mvpoly_eval_eq_lem_40] at this
  · rw [aux_sym_584.d]
    refine aux_le_lem (Ξ := auxDef_9556 v) (z := fun i => ((z i).val : ℤ))
      (fun l => (congrArg (fun w => auxDef_9556 v w l) (aux_sym_1515 z)).symm.trans (aux_eq_lem_10293 _ _ l)) fun Q hQ hω => ?_
    have hg : ∀ ω : Fin 2 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B₂) → Q ∈ submoduleComapDef _ _
        (wittDef_21 p _ fun l => eval ω (auxDef_9556 v X l)) (aux_sym_5845 Finset.univ) (2 * c.θ * N + c.θ * N) := fun ω hb => by
      rw [mvpoly_eval_eq_lem, show 2 * c.θ * N + c.θ * N = 3 * c.θ * N by ring]
      exact hω ω fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast le_max_right B₁ B₂)⟩
    have := hB₂ p (by omega) _ (Fin 7) (auxDef_13604 (m + 1)) (fun l => auxDef_9556 v X l) 1 Finset.univ N (c.θ * N)
      (2 * c.θ * N) Q (aux_le_lem_5504 m) (mvpoly_le_lem_324 v) h_step_26345
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((by simp : ((1 : ℕ) : ℝ) ≤ ((r₀ ^ 2 + 1 : ℕ) : ℝ)).trans h_step_10485) aux_sym_6804.le) hQ hg (fun i => ((z i).val : ℤ))
    rwa [mvpoly_eval_eq_lem] at this
  · obtain ⟨h, δ, h0, hh, hδ, hc⟩ := h_step_35614 p (aux_sym_1256.aux_sym_7932 p) (r₀ ^ 2) (by omega) (by omega)
    exact finset_le_of_mvpoly_zmod_lem ha hb ht hK h_step_41961 hN' h0 hh hδ hc x y hy hxy

end aux_sym_4249.AuxNs4096
