module
public import Proofs.Galois.GaloisNumberFieldMvpoly5
public import Proofs.WittVector.WittPolySubmoduleEqZero
public import Proofs.WittVector.WittMvpolyPolyMem
public import Proofs.WittVector.WittMvpolyPolyEq16

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc.AuxNs302
open Polynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V.aux_sym_280

def wittPolyPrimeDef_5 (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, AuxNs1362 p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    AuxNs1362 p K n x c (WittVector.teichmuller p (θ.coeff 0)) → AuxNs1362 p K n x c (WittVector.teichmuller p u) →
    AuxNs1362 p K n x c' θ

def wittPrimeCardDef_2 (δ n aux_sym_10311 : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (aux_sym_6518 k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : aux_sym_2427 (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : AuxStruct4 K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.AuxNs149 (aux_sym_10311 * aux_sym_6518) (aux_sym_5555 aux_sym_10311 aux_sym_6518 k) → T.vp.coeff 0 ≠ 0 →
    T.aux_sym_4531 ⊆ Set.range r → R ∈ submoduleDef_45 p _ K 1 k → R ∈ submoduleDef_45 p _ K (Sum.elim 0 1) aux_sym_6518 →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ aux_sym_5167.V.aux_sym_280.submoduleDef_114 p K n r (2 * aux_sym_5555 aux_sym_10311 aux_sym_6518 k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

theorem aux_lem_23726 (hs : wittPrimeDef_11) (G c n : ℕ) : wittPolyPrimeDef_5 G c n (aux_decl_717 G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg aux_sym_5102 hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_step_29763, -, int, h_step_18727, mulI, -⟩ := hs p K n η S x
  have h_step_39732 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → AuxNs1362 p K n x a z → AuxNs1362 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have h_step_13964 : ∀ a : ℕ, AuxNs1362 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have h_step_49828 : ∀ {a : ℕ} {z : WittVector p S}, AuxNs1362 p K n x a z → ∀ m : ℕ,
      AuxNs1362 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have aux_sym_10013 : ∀ {a : ℝ} {y : S}, y ∈ submoduleDef_114 p K n x a → ∀ m : ℕ, y ^ m ∈ submoduleDef_114 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_step_29763 _ _ _ _ ih hy
  have h_step_50944 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, AuxNs1362 p K n x C (f k)) →
      AuxNs1362 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (AuxNs1362 p K n x C) (fun a b ha hb => (h_step_18727 C a b ha hb).1) (h_step_13964 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ submoduleDef_114 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := aux_sym_10013 h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ submoduleDef_114 p K n x (aux_decl_717 G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show aux_decl_717 G c 0 = c from rfl]
      exact h1
    | succ i =>
      have h_step_23956 : AuxNs1362 p K n x (aux_decl_717 G c i) (aux_sym_1769 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [aux_sym_1769, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast aux_mono_lem_123 G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [aux_sym_1769, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have aux_sym_398 : AuxNs1362 p K n x (c + G * aux_decl_717 G c i : ℕ) (g.eval (aux_sym_1769 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine h_step_50944 _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_step_39732 (by gcongr) (mulI _ _ _ _ (hg k) (h_step_49828 h_step_23956 k))
      have aux_sym_8526 := coeff_eval_of_witt_lem_2 (j := i + 1) g θ (by omega)
      rw [aux_sym_5102] at aux_sym_8526
      simp only [WittVector.zero_coeff] at aux_sym_8526
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have h_step_37815 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (aux_sym_1769 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * aux_sym_8526.symm - θ.coeff (i + 1) * hD
      rw [h_step_37815]
      refine Submodule.neg_mem _ ?_
      have hm := h_step_29763 _ _ _ _ (hu0 (i + 1) hj) (aux_sym_398 (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * aux_decl_717 G c i) ≤ aux_decl_717 G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * aux_decl_717 G c i
        nlinarith [Nat.zero_le (aux_decl_717 G c i)]
      calc _ = ((c + (c + G * aux_decl_717 G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast aux_mono_lem_123 G c hj.le) (main j hj)

open aux_sym_5167.aux_sym_10678.Loc.AuxNs3451 in
theorem aux_lem_29518 (aux_sym_9614 : wittPrimeDef_11) (h_step_19932 : wittPrimeOptionDef_5) (h_step_10736 : finsetEvalDef) (h_step_39657 : coeffSumProdDef) {δ n c₁ c₂ : ℕ}
    (hc₁ : wittPolyPrimeDef_5 δ 2 n c₁) (hc₂ : wittPolyPrimeDef_5 1 (3 + δ * c₁) n c₂) : wittPrimeCardDef_2 δ n (c₂ + 1) := by
  intro p _ K Ω _ _ _ _ aux_sym_6518 k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE h_step_1921 hvp h_step_39156 h_step_52766 h_step_31924 hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set h_step_6658 := T.vp.coeff 0 with h_step_43645
  set k₂ := aux_sym_5555 (c₂ + 1) aux_sym_6518 k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.aux_sym_7971 a] (Sum.elim (T.y · a) fun v => ![T.aux_sym_5344 v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := aux_sym_104 r t
  let u : A → Ω := fun _ => h_step_6658⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, AuxNs1362 p K n x 1 (x l) := (aux_sym_9614 p K n _ _ x).2.2.2.1
  have hx' : ∀ o, AuxNs1362 p K n x' 1 (x' o) := (aux_sym_9614 p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, AuxNs1362 p K n x' c a → AuxNs1362 p K n x' c' b →
      AuxNs1362 p K n x' (c + c' : ℕ) (a * b) := (aux_sym_9614 p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, AuxNs1362 p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have h_step_13405 : ∀ j, AuxNs1362 p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : AuxNs1362 p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, AuxNs1362 p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * h_step_6658⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (h_step_13405 j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => auxDef_165 fun a => T.aux_sym_5344 i (T.s i a)
  have h_step_32491 : ∀ i a, proj a (Θ i) = T.aux_sym_5344 i (T.s i a) := fun i a => eq_of_witt_lem_3 _ a
  have aux_sym_2511 : ∀ i τ, (derivative (∏ σ, (X - C (T.aux_sym_5344 i σ)))).eval (T.aux_sym_5344 i τ) = T.g' i τ := fun i τ => by
    have := h_step_10736 _ _ (T.aux_sym_5344 i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, aux_sym_2427.g', ← this]
    simp
  have hΘ : ∀ i, AuxNs1362 p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.aux_sym_5344 i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * h_step_6658⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((poly_card_le_lem_2 _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := h_step_39156 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact of_witt_lem_48 aux_sym_9614 (hconst l) (by norm_num)
    · refine eq_of_witt_lem_20 fun a => ?_
      rw [eval_eq_lem_38, map_zero, h_step_32491, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (h_step_1921.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, coeff_eq_of_witt_lem, derivative_map, eval_eq_lem_38, h_step_32491, aux_sym_2511]
      show (T.ia i a).coeff 0 * h_step_6658⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact of_witt_lem_48 aux_sym_9614 (h_step_13405 (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let h_step_30609 : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.aux_sym_9907 i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (h_step_30609 i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (h_step_30609 i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => auxDef_165 fun a => T.z i (T.s i a)
  have h_step_50881 : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => eq_of_witt_lem_3 _ a
  have h_step_52132 : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [eval_eq_lem_38, h_step_32491]; exact h_step_10736 _ _ (T.aux_sym_5344 i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [eval_eq_lem_38, h_step_32491]; exact h_step_10736 _ _ (T.aux_sym_5344 i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, AuxNs1362 p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    eval_of_witt_poly_lem_2 aux_sym_9614 x' _ (natDegree_map_le.trans ((poly_le_lem_81 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_step_39156 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, AuxNs1362 p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    eval_of_witt_poly_lem_2 aux_sym_9614 x' _ (natDegree_map_le.trans ((poly_le_lem_81 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_step_39156 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have aux_sym_5944 : ∀ i, AuxNs1362 p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = h_step_6658 := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (h_step_1921.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * h_step_6658⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact of_witt_lem_48 aux_sym_9614 (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact of_witt_lem_48 aux_sym_9614 (((aux_sym_9614 p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact of_witt_lem_48 aux_sym_9614 (aux_lem_13488 aux_sym_9614 x' 0) (by push_cast; positivity)
    · refine eq_of_witt_lem_20 fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, h_step_52132, hpL, h_step_50881]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, coeff_eq_of_witt_lem, h_step_52132, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * h_step_6658⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * h_step_6658⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, coeff_eq_of_witt_lem (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * h_step_6658⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * h_step_6658⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * h_step_6658⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact of_witt_lem_48 aux_sym_9614 (hmul' _ _ _ _ (hinv _) (witt_coeff_lem_15 (hL i))) (by push_cast; linarith)
    · exact of_witt_lem_48 aux_sym_9614 (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have aux_sym_6589 : AuxNs1362 p K n x 1 (WittVector.teichmuller p fun _ : A => h_step_6658) := hx (.inr (.inl 1))
  have h_step_45022 := mem_of_witt_option_lem aux_sym_9614 h_step_19932 hn x (fun _ => h_step_6658) u (funext fun _ => mul_inv_cancel₀ hvp) aux_sym_6589 Y (fun j => hx _)
    Z c₂ aux_sym_5944 R k aux_sym_6518 h_step_52766 h_step_31924
  have h_step_22354 := aux_lem_26 aux_sym_9614 (coeff_mem_of_witt_lem_2 hn (hx (.inr (.inl 2)))) q
  have h_step_51869 := aux_lem_26 aux_sym_9614 (coeff_mem_of_witt_lem_2 hn aux_sym_6589) (aux_sym_6518 * q)
  rw [eq_of_prime_lem_18] at h_step_22354
  rw [Nat.cast_mul, mul_assoc, eq_of_prime_lem_18, mul_one] at h_step_51869
  have hW := (aux_sym_9614 p K n _ _ x).2.2.1 _ _ _ _ ((aux_sym_9614 p K n _ _ x).2.2.1 _ _ _ _ h_step_22354 h_step_51869) h_step_45022
  obtain ⟨aux_sym_8990, hQW, h_step_34266⟩ := Submodule.mem_map.1 (aux_mem_lem_26 aux_sym_9614 hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, aux_sym_5555]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) aux_sym_6518,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * aux_sym_6518)]))
  have h_step_42474 : ∀ a, ev K _ x aux_sym_8990 a = (T.aux_sym_7971 a).coeff 0 ^ q * h_step_6658 ^ (aux_sym_6518 * q) * (h_step_6658 ^ (c₂ * aux_sym_6518 * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun h_step_34266 a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, aux_eq_lem_10329]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, aux_sym_104, witt_eq_lem_9, t, st]
    · exact h_step_50881 i a
  have htrace := aux_lem_22558 aux_sym_9614 h_step_39657 hn r t (fun a => (T.aux_sym_2 a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := h_step_39156 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have aux_sym_5060 : (∏ a, (X - C (T.aux_sym_6666 j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.aux_sym_2 a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← aux_sym_5060, coeff_map, ← hl]
      exact coeff_mem_of_witt_lem_2 hn ((aux_sym_9614 p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := h_step_39156 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.aux_sym_2 a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.aux_sym_6666 j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact coeff_mem_of_witt_lem_2 hn ((aux_sym_9614 p K n _ _ r).2.2.2.1 l)) aux_sym_8990 k₂ hQW
  obtain ⟨l₀, hl₀⟩ := h_step_39156 (Or.inl rfl)
  have h_step_48919 := aux_lem_26 aux_sym_9614 (coeff_mem_of_witt_lem_2 hn ((aux_sym_9614 p K n _ _ r).2.2.2.1 l₀)) q
  rw [eq_of_prime_lem_18, hl₀] at h_step_48919
  refine ⟨T.aux_sym_8261.coeff 0 ^ q * ∑ a, (T.aux_sym_2 a).coeff 0 ^ (q * k₂) * ev K _ x aux_sym_8990 a,
    aux_mem_lem_26 aux_sym_9614 ((aux_sym_9614 p K n _ _ r).2.2.1 _ _ _ _ h_step_48919 htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.aux_sym_7971 a).coeff 0 * T.β.coeff 0 * h_step_6658 ^ ((c₂ + 1) * aux_sym_6518 + 1) := fun a => by
    rw [← (h_step_1921.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_of_witt_lem_6]
  have h_step_691 : h_step_6658 = T.aux_sym_8261.coeff 0 * ∑ a, (T.aux_sym_2 a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff h_step_1921.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * h_step_6658 ^ q * ev K _ x aux_sym_8990 a := fun a => by
    rw [h_step_42474 a, hc₀ a, hbe a]
    ring
  have h_step_34589 : (∑ a, (T.aux_sym_2 a).coeff 0 ^ k₂) ^ q = ∑ a, (T.aux_sym_2 a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * h_step_6658 ^ q = c₀ * (T.aux_sym_8261.coeff 0 ^ q * ∑ a, (T.aux_sym_2 a).coeff 0 ^ (q * k₂)) by
    rw [h_step_691, mul_pow, h_step_34589]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

open aux_sym_5167.aux_sym_10678.Core in
theorem aux_lem_16116 (h_step_51418 : AuxNs1542) {δ n aux_sym_10311 : ℕ} (h_step_54585 : wittPrimeCardDef_2 δ n aux_sym_10311) : mvpolyPolyPrimeDef_3 δ n aux_sym_10311 := by
  intro γ σ ν η ζ φ _ _ 𝒜 aux_sym_6518 k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW h_step_51707 h_step_35614 h_step_52543 hR1 h_step_2433 aux_sym_4336 hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (aux_sym_6542 (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ aux_sym_6542
  have hcomp : (aux_sym_3563 c x).comp up = aux_sym_3563 c x' := mvpoly_lem_274 c x aux_sym_6542
  have aux_sym_8159 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (aux_sym_3563 c x) t = aux_sym_7206 c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have h_step_41414 : (mvpolyOptionSumDef_2 𝒜 δ f).W = 𝒜.W.map up := rfl
  have h_step_27954 : ∀ i, (mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_7331 i = (𝒜.aux_sym_7331 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_step_3159 : ∀ i, (mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_5344 i = (𝒜.aux_sym_5344 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_step_29980 : ∀ i, (mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_5578 i = (𝒜.aux_sym_5578 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_step_5525 : ∀ j, (mvpolyOptionSumDef_2 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have h_step_36186 : (mvpolyOptionSumDef_2 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have h_step_14152 : aux_sym_3563 c x (mvpolyOptionSumDef_2 𝒜 δ f).D = aux_sym_3563 c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have h_step_36925 : aux_sym_3563 c x (mvpolyOptionSumDef_2 𝒜 δ f).β = x (aux_sym_2944 f (.inr (.inr 1))) := mvpoly_eq_lem_213 c x _
  have hunit : IsUnit (aux_sym_3563 c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨h_step_32482, h_step_48238, h_step_51260, h_step_41569⟩ := (h_step_35614 (WittVector p Ω) (aux_sym_3563 c x)).1 hunit
  have h_step_52837 : IsUnit (aux_sym_3563 c x' 𝒜.D) := h_step_14152 ▸ h_step_32482
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := h_step_51418 p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have h_step_35340 : ((mvpolyOptionSumDef_2 𝒜 δ f).W.map (aux_sym_3563 c x)).Monic := by
    rw [h_step_41414]
    exact (𝒜.monic.1.map up).map _
  have h_step_13783 : ∀ i, (((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_7331 i).map (aux_sym_3563 c x)).Monic := by
    intro i
    rw [h_step_27954]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, h_step_27300⟩ := roots _ h_step_35340 h_step_51260
  choose ρ hρ h_step_31008 using fun i => roots _ (h_step_13783 i) (h_step_41569 i)
  have h_step_48627 : ((mvpolyOptionSumDef_2 𝒜 δ f).W.map (aux_sym_3563 c x)).natDegree = 𝒜.W.natDegree := by
    rw [h_step_41414, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have h_step_12467 : ∀ i, (((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_7331 i).map (aux_sym_3563 c x)).natDegree = (𝒜.aux_sym_7331 (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [h_step_27954, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((mvpolyOptionSumDef_2 𝒜 δ f).W.map (aux_sym_3563 c x)).natDegree) := ⟨⟨0, by rw [h_step_48627]; exact hW⟩⟩
  have h_step_9183 : ∀ a, aux_sym_7206 c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((mvpolyOptionSumDef_2 𝒜 δ f).W.map (aux_sym_3563 c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, h_step_41414, aux_sym_8159] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_5344 i).eval₂ (aux_sym_3563 c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_7331 i).map (aux_sym_3563 c x)).eval (((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_5344 i).eval₂ (aux_sym_3563 c x) (Θ a)) = 0 := by
      rw [eval_map, h_step_27954, h_step_3159, aux_sym_8159, aux_sym_8159]
      exact (h_step_52543 (WittVector p Ω) x' (Θ a) h_step_52837 (h_step_9183 a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (mvpolyOptionSumDef_2 𝒜 δ f).AuxNs4126 (aux_sym_3563 c x) (Fin ((mvpolyOptionSumDef_2 𝒜 δ f).W.map (aux_sym_3563 c x)).natDegree)
      (fun i => Fin (((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_7331 i).map (aux_sym_3563 c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨h_step_27300, h_step_31008⟩, aux_sym_9828 := ⟨hΘ, hρ⟩, aux_sym_5344 := hs }
  obtain ⟨T, r', h_step_17833, h_step_6258, hr', hrange⟩ := ((h_step_35614 (WittVector p Ω) (aux_sym_3563 c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, h_step_42738, h_step_49283, h_step_15173, h_step_31216⟩ := h_step_17833
  have h_step_12771 : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have h_step_39156 : T.aux_sym_4531 ⊆ Set.range r := by
    rw [← h_step_12771, hrange]
  have h_step_43645 : T.vp.coeff 0 ≠ 0 := by
    rw [h_step_42738]
    exact coeff_ne_zero_lem_13 h_step_48238
  have hcard : ∀ i, Fintype.card (Fin (((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_7331 i).map (aux_sym_3563 c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, h_step_12467]
    exact h_step_51707 i
  have h_step_7688 : ∀ a, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (aux_sym_1256.aux_sym_7932 p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine aux_sym_4336 Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (coeff_of_witt_prime_lem_2 h_step_52837) (fun j _ => by rw [h_step_9183 a]) ?_ ?_ ?_
    · intro j
      have h := (h_step_31216 a).2.2 j
      rw [h_step_14152, h_step_5525, aux_sym_8159] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : aux_sym_3563 c x' 𝒜.D * T.z i (T.s i a) =
          aux_sym_7206 c x' (aux_sym_7206 c x' (Θ a) (𝒜.aux_sym_5344 (f.getD 𝒜.inf) i)) (𝒜.aux_sym_5578 (f.getD 𝒜.inf) i) := by
        have h := (h_step_15173 i (T.s i a)).2.2
        rw [h_step_14152] at h
        rw [h, hTs]
        show ((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_5578 i).eval₂ (aux_sym_3563 c x) (ρ i (s i a)) = _
        rw [← hs i a, h_step_29980, h_step_3159, aux_sym_8159, aux_sym_8159]
      exact fun j _ => by rw [e]
    · have h := (h_step_31216 a).2.1
      rw [h_step_14152, h_step_36186, aux_sym_8159] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := h_step_54585 p (aux_sym_1256.aux_sym_7932 p) Ω aux_sym_6518 k η ζ _ (Fin M) _ T r
    (ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀) R hn hcard h_step_6258 h_step_43645 h_step_39156 hR1 h_step_2433 h_step_7688
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, h_step_49283, h_step_36925]
  rfl

def auxDef_2093 (δ n : ℕ) : ℕ := aux_decl_717 1 (3 + δ * aux_decl_717 δ 2 n) n + 1

theorem aux_le_lem_1139 {G c n G' c' n' : ℕ} (hG : G ≤ G') (hc : c ≤ c') (hn : n ≤ n') :
    aux_decl_717 G c n ≤ aux_decl_717 G' c' n' := by
  refine le_trans ?_ (aux_mono_lem_123 G' c' hn)
  clear hn
  induction n with
  | zero => exact hc
  | succ n ih => exact Nat.add_le_add (Nat.mul_le_mul_left 2 hc) (Nat.mul_le_mul (Nat.succ_le_succ hG) ih)

theorem aux_le_lem_1496 {δ n g : ℕ} (hδ : δ ≤ g) (hn : n ≤ g) : auxDef_2093 δ n ≤ auxDef_2093 g g :=
  Nat.succ_le_succ (aux_le_lem_1139 le_rfl (Nat.add_le_add_left (Nat.mul_le_mul hδ (aux_le_lem_1139 hδ le_rfl hn)) 3) hn)

theorem aux_lem_27371 (aux_sym_9614 : wittPrimeDef_11) (h_step_19932 : wittPrimeOptionDef_5) (h_step_10736 : finsetEvalDef) (h_step_39657 : coeffSumProdDef) (hW : AuxNs1542) (δ n : ℕ) :
    mvpolyPolyPrimeDef_3 δ n (auxDef_2093 δ n) :=
  aux_lem_16116 hW (aux_lem_29518 aux_sym_9614 h_step_19932 h_step_10736 h_step_39657 (aux_lem_23726 aux_sym_9614 _ _ _) (aux_lem_23726 aux_sym_9614 _ _ _))

end aux_sym_5167.aux_sym_10678.Loc.AuxNs302
