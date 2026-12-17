import Proofs.Valuation.ValuationDerivationAlgHom4

noncomputable section

namespace aux_sym_5167.AuxNs1603

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426
open Equiv

namespace AuxNs5743

def aux_decl_53 (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (aux_sym_6360 γ)

def aux_sym_4646 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (U g : F) : F :=
  δ g - δ U / U * D g / aux_sym_165 D U

def auxDef_10858 {F : Type} [Field F] (N : F → ℝ) (δ : F → F) : Prop :=
  (∀ g h, N (δ (g + h) - δ g - δ h) ≤ N 2 * max (N g) (N h)) ∧
  (∀ g h, N (δ (g * h) - g * δ h - h * δ g) ≤ N 2 * (N g * N h)) ∧ N (δ 2 - 2) ≤ N 2 * N 2

def wt {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) : ℝ :=
  (aux_decl_53 (w (b 0)) * aux_decl_53 (w (b 1))) ^ (1 / 4 : ℝ) / aux_decl_53 (aux_sym_4 w b) ^ (1 / 2 : ℝ)

def aux_sym_10288 (t θ : ℝ) : ℝ := max (max (t * θ ^ (1 / 7 : ℝ)) θ) t

def auxDef_5581 {F : Type} [Field F] (N : F → ℝ) (b : Fin 4 → F) : F :=
  if N (b 0) < N (b 1) then 1 / 7 else 0

def aux_sym_8306 {K F : Type} [Field K] [Field F] [Algebra K F] (N : F → ℝ) (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (ω ω' t θ : ℝ) : ℝ :=
  max (t * θ) (max (ω * N (aux_sym_3429 D δ b (auxDef_5581 N b))) (ω' * N (aux_sym_3429 D δ (aux_sym_648 b) (auxDef_5581 N (aux_sym_648 b)))))

def AuxNs6858 {K F : Type} [Field K] [Field F] [Algebra K F] (N : F → ℝ) (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (ω ω' t θ κ : ℝ) : Prop :=
  lam D b ≠ 0 ∧ ω * N (aux_sym_6470 D b) ≤ κ * θ ∧
  ω * N (aux_sym_364 D b (if N (b 0) < N (b 1) then 1 / 7 else 1)) ≤ κ * θ ∧
  (N (b 0) = N (b 1) → N (aux_sym_6470 D b) < 1 ∧ N (2 * aux_sym_8124 D δ b) ≤ t) ∧
  (N (b 2) = N (b 3) → N (aux_sym_4646 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t ∧
    ω * N (aux_sym_6470 D b) ≤ κ * ω')

theorem aux_eq_lem_1308 {γ : Γ} (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl

theorem aux_eq_lem_4783 (r : ℝ) (n : ℤ) :
    aux_sym_6360 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [aux_sym_6360]

theorem aux_eq_lem_10719 (r : ℝ) (n : ℤ) :
    aux_sym_9748 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [aux_sym_9748]

theorem aux_lem_18309 (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (r + r', n + n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem aux_eq_lem_13223 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : aux_sym_6360 (γ * η) = aux_sym_6360 γ + aux_sym_6360 η := by
  obtain ⟨r, n, rfl⟩ := aux_eq_lem_1308 hγ
  obtain ⟨r', n', rfl⟩ := aux_eq_lem_1308 hη
  rw [aux_lem_18309, aux_eq_lem_4783, aux_eq_lem_4783, aux_eq_lem_4783]

theorem aux_eq_lem_14533 (a b : Γ) : aux_decl_53 (a * b) = aux_decl_53 a * aux_decl_53 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [aux_decl_53]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [aux_decl_53]
  rw [aux_decl_53, aux_decl_53, aux_decl_53, if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, aux_eq_lem_13223 ha hb,
    Real.exp_add]

theorem aux_eq_lem_508 : aux_decl_53 (1 : Γ) = 1 := by
  have h := aux_eq_lem_14533 1 1
  rw [one_mul] at h
  have hp : aux_decl_53 (1 : Γ) ≠ 0 := by
    rw [aux_decl_53, if_neg one_ne_zero]
    exact Real.exp_ne_zero _
  exact mul_left_cancel₀ hp (h.symm.trans (mul_one _).symm)

theorem aux_eq_lem_12621 (a b : Γ) : aux_decl_53 (a / b) = aux_decl_53 a / aux_decl_53 b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [aux_decl_53]
  have hi : aux_decl_53 b⁻¹ * aux_decl_53 b = 1 := by
    rw [← aux_eq_lem_14533, inv_mul_cancel₀ hb, aux_eq_lem_508]
  rw [div_eq_mul_inv, aux_eq_lem_14533, div_eq_mul_inv, eq_inv_of_mul_eq_one_left hi]

theorem aux_eq_lem_11278 (a : Γ) (n : ℕ) : aux_decl_53 (a ^ n) = aux_decl_53 a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, aux_eq_lem_508]
  | succ n ih => rw [pow_succ, pow_succ, aux_eq_lem_14533, ih]

theorem aux_le_lem_7452 (a : Γ) : 0 ≤ aux_decl_53 a := by
  unfold aux_decl_53
  split_ifs
  · exact le_refl 0
  · exact (Real.exp_pos _).le

theorem aux_iff_lem_1649 (a : Γ) : aux_decl_53 a = 0 ↔ a = 0 := by
  unfold aux_decl_53
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (Real.exp_ne_zero _), fun e => absurd e h⟩

theorem aux_le_lem_1010 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) (h : γ ≤ η) : aux_sym_6360 γ ≤ aux_sym_6360 η := by
  obtain ⟨r, n, rfl⟩ := aux_eq_lem_1308 hγ
  obtain ⟨r', n', rfl⟩ := aux_eq_lem_1308 hη
  rw [aux_eq_lem_4783, aux_eq_lem_4783]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem aux_le_lem_5684 {a b : Γ} (h : a ≤ b) : aux_decl_53 a ≤ aux_decl_53 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [(aux_iff_lem_1649 0).2 rfl]
    exact aux_le_lem_7452 b
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm h zero_le)
  rw [aux_decl_53, aux_decl_53, if_neg ha, if_neg hb]
  exact Real.exp_le_exp.2 (aux_le_lem_1010 ha hb h)

theorem aux_lt_lem_795 {a b : Γ} (h : aux_decl_53 a < aux_decl_53 b) : a < b :=
  not_le.1 fun h' => absurd h (not_lt.2 (aux_le_lem_5684 h'))

theorem aux_eq_lem_1301 (a b : Γ) : aux_decl_53 (max a b) = max (aux_decl_53 a) (aux_decl_53 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (aux_le_lem_5684 h)]
  · rw [max_eq_left h, max_eq_left (aux_le_lem_5684 h)]

theorem aux_iff_lem_1962 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 a = aux_sym_6360 b ↔ aux_decl_53 a = aux_decl_53 b := by
  rw [aux_decl_53, aux_decl_53, if_neg ha, if_neg hb]
  exact Real.exp_eq_exp.symm

theorem aux_le_lem_7949 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : aux_sym_9748 a = aux_sym_9748 b)
    (hs : aux_decl_53 a ≤ aux_decl_53 b) : a ≤ b := by
  rw [aux_decl_53, aux_decl_53, if_neg ha, if_neg hb, Real.exp_le_exp] at hs
  obtain ⟨r, n, rfl⟩ := aux_eq_lem_1308 ha
  obtain ⟨r', n', rfl⟩ := aux_eq_lem_1308 hb
  rw [aux_eq_lem_4783, aux_eq_lem_4783] at hs
  rw [aux_eq_lem_10719, aux_eq_lem_10719] at ho
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases hs.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem aux_ne_zero_lem_299 (r : ℝ) (hr : 0 < r) : ∃ a : Γ, a ≠ 0 ∧ aux_sym_9748 a = 0 ∧ aux_decl_53 a = r := by
  refine ⟨((Multiplicative.ofAdd (toLex (Real.log r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ),
    WithZero.coe_ne_zero, ?_, ?_⟩
  · rw [aux_eq_lem_10719, neg_zero]
  · rw [aux_decl_53, if_neg WithZero.coe_ne_zero, aux_eq_lem_4783, Real.exp_log hr]

theorem le_of_valuation_lem_15 {F : Type} [Field F] (w : Valuation F Γ) (g h : F) :
    aux_decl_53 (w (g + h)) ≤ max (aux_decl_53 (w g)) (aux_decl_53 (w h)) := by
  rw [← aux_eq_lem_1301]
  exact aux_le_lem_5684 (w.map_add g h)

theorem eq_of_valuation_lem_207 (F : Type) [Field F] (w : Valuation F Γ) :
    ∃ N : AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = aux_decl_53 (w g) := by
  refine ⟨{ toFun := fun g => aux_decl_53 (w g)
            map_mul' := fun g h => by
              show aux_decl_53 (w (g * h)) = aux_decl_53 (w g) * aux_decl_53 (w h)
              rw [w.map_mul, aux_eq_lem_14533]
            nonneg' := fun g => aux_le_lem_7452 _
            eq_zero' := fun g => by
              show aux_decl_53 (w g) = 0 ↔ g = 0
              rw [aux_iff_lem_1649, Valuation.zero_iff]
            add_le' := fun g h => by
              show aux_decl_53 (w (g + h)) ≤ aux_decl_53 (w g) + aux_decl_53 (w h)
              exact (le_of_valuation_lem_15 w g h).trans
                (max_le_add_of_nonneg (aux_le_lem_7452 _) (aux_le_lem_7452 _)) },
    fun g h => le_of_valuation_lem_15 w g h, fun g => rfl⟩

theorem of_valuation_lem_33 (F : Type) [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : aux_sym_49 2 w δ) : auxDef_10858 (fun g => aux_decl_53 (w g)) δ := by
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := aux_le_lem_5684 (hA.add g h)
    simp only [Nat.cast_ofNat] at this
    rwa [aux_eq_lem_14533, aux_eq_lem_1301] at this
  · have := aux_le_lem_5684 (hA.mul g h)
    simp only [Nat.cast_ofNat] at this
    rwa [aux_eq_lem_14533, aux_eq_lem_14533] at this
  · have := aux_le_lem_5684 hA.prime
    simp only [Nat.cast_ofNat] at this
    rwa [aux_eq_lem_14533] at this

theorem le_of_valuation_lem_299 (F : Type) [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    (∃ i, aux_sym_4 w b = w (b i)) ∧ ∀ j, w (b j) ≤ aux_sym_4 w b := by
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (b i))
    exact ⟨i, hi⟩
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem eq_of_derivation_lem_26 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) : aux_decl_53 (S.w d g) = aux_decl_53 (S.aux_sym_6643 g) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [aux_decl_53, aux_decl_53, if_neg ((Valuation.ne_zero_iff _).2 hg), if_neg ((Valuation.ne_zero_iff _).2 hg),
    S.size d g]

theorem valuation_derivation_iff_lem :
    (∀ a b : Γ, aux_decl_53 (a * b) = aux_decl_53 a * aux_decl_53 b) ∧ (∀ a b : Γ, aux_decl_53 (a / b) = aux_decl_53 a / aux_decl_53 b) ∧
    (∀ (a : Γ) (n : ℕ), aux_decl_53 (a ^ n) = aux_decl_53 a ^ n) ∧ (∀ a : Γ, 0 ≤ aux_decl_53 a) ∧
    (∀ a : Γ, aux_decl_53 a = 0 ↔ a = 0) ∧ (∀ a b : Γ, a ≤ b → aux_decl_53 a ≤ aux_decl_53 b) ∧
    (∀ a b : Γ, aux_decl_53 a < aux_decl_53 b → a < b) ∧ (∀ a b : Γ, aux_decl_53 (max a b) = max (aux_decl_53 a) (aux_decl_53 b)) ∧
    (∀ a b : Γ, a ≠ 0 → b ≠ 0 → (aux_sym_6360 a = aux_sym_6360 b ↔ aux_decl_53 a = aux_decl_53 b)) ∧
    (∀ a b : Γ, a ≠ 0 → b ≠ 0 → aux_sym_9748 a = aux_sym_9748 b → aux_decl_53 a ≤ aux_decl_53 b → a ≤ b) ∧
    (∀ r : ℝ, 0 < r → ∃ a : Γ, a ≠ 0 ∧ aux_sym_9748 a = 0 ∧ aux_decl_53 a = r) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ),
      ∃ N : AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = aux_decl_53 (w g)) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ) (δ : F → F),
      aux_sym_49 2 w δ → auxDef_10858 (fun g => aux_decl_53 (w g)) δ) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ) (b : Fin 4 → F),
      (∃ i, aux_sym_4 w b = w (b i)) ∧ ∀ j, w (b j) ≤ aux_sym_4 w b) ∧
    (∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
      (S : aux_sym_348 2 K F D) d g, aux_decl_53 (S.w d g) = aux_decl_53 (S.aux_sym_6643 g)) := by
  exact ⟨aux_eq_lem_14533, aux_eq_lem_12621, aux_eq_lem_11278, aux_le_lem_7452,
    aux_iff_lem_1649, fun _ _ h => aux_le_lem_5684 h, fun _ _ h => aux_lt_lem_795 h,
    aux_eq_lem_1301, fun _ _ ha hb => aux_iff_lem_1962 ha hb,
    fun _ _ ha hb ho hs => aux_le_lem_7949 ha hb ho hs, aux_ne_zero_lem_299,
    fun F _ w => eq_of_valuation_lem_207 F w, fun F _ w δ hA => of_valuation_lem_33 F w δ hA,
    fun F _ w b => le_of_valuation_lem_299 F w b, fun K F _ _ _ D S d g => eq_of_derivation_lem_26 K F D S d g⟩

theorem aux_le_lem_2648 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) : N (a - b) ≤ max (N a) (N b) := by
  rw [sub_eq_add_neg, ← AbsoluteValue.map_neg N b]
  exact hN a (-b)

theorem aux_eq_zero_lem_155 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (δ : F → F)
    (hδ : auxDef_10858 N δ) : δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g) + δ g) ≤ N 2 * N g := by
  have h0 : δ 0 = 0 := by
    have h := hδ.2.1 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact N.eq_zero.1 (le_antisymm h (N.nonneg _))
  refine ⟨h0, ?_, ?_⟩
  · have h := hδ.2.1 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_one, mul_one, mul_one] at h
    exact h
  · intro g
    have h := hδ.1 g (-g)
    have e : δ (g + -g) - δ g - δ (-g) = -(δ (-g) + δ g) := by rw [add_neg_cancel, h0]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_neg, max_self] at h
    exact h

theorem aux_le_lem_5999 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : auxDef_10858 N δ) (U : F) (hU : U ≠ 0) : N (U * δ U⁻¹ + δ U / U) ≤ N 2 := by
  have h := hδ.2.1 U U⁻¹
  rw [mul_inv_cancel₀ hU, ← map_mul N, mul_inv_cancel₀ hU, AbsoluteValue.map_one,
    mul_one] at h
  have e : U * δ U⁻¹ + δ U / U = δ 1 - (δ 1 - U * δ U⁻¹ - U⁻¹ * δ U) := by
    rw [div_eq_inv_mul]; ring
  rw [e]
  exact (aux_le_lem_2648 N hN _ _).trans (max_le (aux_eq_zero_lem_155 N δ hδ).2.1 h)

theorem eq_of_derivation_lem_84 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (U : F) (hU : U ≠ 0) : aux_sym_165 D U⁻¹ = -aux_sym_165 D U := by
  unfold aux_sym_165
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_787 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (c : F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hl : lam D b ≠ 0) :
    aux_sym_3429 D δ b c = δ (aux_sym_6470 D b) - δ (b 1 / b 3) / (b 1 / b 3) * D (aux_sym_6470 D b) / lam D b +
      c * aux_sym_6470 D b * (δ (b 0 / b 1) / (b 0 / b 1) - aux_sym_6470 D b * (δ (b 1 / b 3) / (b 1 / b 3))) := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have h_step_14152 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
    unfold lam aux_sym_165; field_simp
  have h_step_47264 : D (b 0 / b 1) = aux_sym_6470 D b * lam D b * (b 0 / b 1) := by
    unfold aux_sym_6470 aux_sym_165; field_simp
  unfold aux_sym_3429 aux_sym_8124 aux_sym_4775 symbol
  rw [h_step_14152, h_step_47264]
  field_simp

theorem of_derivation_lem_125 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (c : F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hl : lam D b ≠ 0) :
    aux_sym_3429 D δ' b c - aux_sym_3429 D δ b c =
      (δ' (aux_sym_6470 D b) - δ (aux_sym_6470 D b) - φ * D (aux_sym_6470 D b)) +
      c * aux_sym_6470 D b * ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ * D (b 0 / b 1)) / (b 0 / b 1)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (aux_sym_364 D b c - aux_sym_6470 D b) := by
  rw [eq_of_derivation_lem_787 D δ' b c h2 hb hl, eq_of_derivation_lem_787 D δ b c h2 hb hl]
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have h_step_14152 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
    unfold lam aux_sym_165; field_simp
  have h_step_47264 : D (b 0 / b 1) = aux_sym_6470 D b * lam D b * (b 0 / b 1) := by
    unfold aux_sym_6470 aux_sym_165; field_simp
  unfold aux_sym_364
  rw [h_step_14152, h_step_47264]
  field_simp
  ring

theorem ne_zero_of_derivation_lem_25 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : auxDef_10858 N δ) :
    (δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g) + δ g) ≤ N 2 * N g) ∧
    (∀ U g h, N (aux_sym_4646 D δ U (g * h) - g * aux_sym_4646 D δ U h - h * aux_sym_4646 D δ U g) ≤ N 2 * (N g * N h)) ∧
    (∀ U g h, N (aux_sym_4646 D δ U (g + h) - aux_sym_4646 D δ U g - aux_sym_4646 D δ U h) ≤ N 2 * max (N g) (N h)) ∧
    (∀ U, U ≠ 0 → aux_sym_165 D U ≠ 0 → aux_sym_4646 D δ U U = 0) ∧
    (∀ U g, U ≠ 0 → aux_sym_165 D U ≠ 0 → N (aux_sym_4646 D δ U⁻¹ g - aux_sym_4646 D δ U g) ≤ N 2 * N (D g / aux_sym_165 D U)) ∧
    (∀ (δ' : F → F) (φ : F) (b : Fin 4 → F) (c : F), (∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g) →
      (∀ i, b i ≠ 0) → lam D b ≠ 0 → N c ≤ 1 →
      N (aux_sym_3429 D δ' b c - aux_sym_3429 D δ b c) ≤ N 2 * max (N (aux_sym_6470 D b)) (N (aux_sym_364 D b c))) ∧
    (∀ b : Fin 4 → F, (∀ i, b i ≠ 0) → lam D b ≠ 0 →
      N (aux_sym_4646 D δ (b 1 / b 3) (aux_sym_165 D (b 2 / b 3) / lam D b) + aux_sym_3429 D δ (aux_sym_648 b) 0) ≤
        N 2 * max (N (aux_sym_165 D (b 2 / b 3) / lam D b))
          (N (D (aux_sym_165 D (b 2 / b 3) / lam D b) / lam D b))) := by
  obtain ⟨h0, h1, hneg⟩ := aux_eq_zero_lem_155 N δ hδ
  refine ⟨⟨h0, h1, hneg⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U g h
    have e : aux_sym_4646 D δ U (g * h) - g * aux_sym_4646 D δ U h - h * aux_sym_4646 D δ U g =
        δ (g * h) - g * δ h - h * δ g := by
      unfold aux_sym_4646; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]; exact hδ.2.1 g h
  · intro U g h
    have e : aux_sym_4646 D δ U (g + h) - aux_sym_4646 D δ U g - aux_sym_4646 D δ U h = δ (g + h) - δ g - δ h := by
      unfold aux_sym_4646; rw [map_add]; ring
    rw [e]; exact hδ.1 g h
  · intro U hU hom
    have hD : D U ≠ 0 := by intro h; apply hom; unfold aux_sym_165; rw [h, zero_div]
    unfold aux_sym_4646 aux_sym_165
    field_simp
    ring
  · intro U g hU hom
    have e : aux_sym_4646 D δ U⁻¹ g - aux_sym_4646 D δ U g = (U * δ U⁻¹ + δ U / U) * (D g / aux_sym_165 D U) := by
      unfold aux_sym_4646; rw [eq_of_derivation_lem_84 D U hU, div_inv_eq_mul]; ring
    rw [e, map_mul]
    exact mul_le_mul_of_nonneg_right (aux_le_lem_5999 N hN δ hδ U hU) (N.nonneg _)
  · intro δ' φ b c hφ hb hl hc
    have hr : ∀ g, g ≠ 0 → N ((δ' g - δ g - φ * D g) / g) ≤ N 2 := by
      intro g hg
      rw [map_div₀, div_le_iff₀ (N.pos hg)]
      exact hφ g
    have h_step_16116 : 0 ≤ N 2 := N.nonneg 2
    by_cases h2 : (2 : F) = 0
    · have hN2 : N 2 = 0 := by rw [h2, map_zero]
      have aux_sym_5513 : ∀ g, δ' g = δ g + φ * D g := by
        intro g
        have h := hφ g
        rw [hN2, zero_mul] at h
        have h' := N.eq_zero.1 (le_antisymm h (N.nonneg _))
        linear_combination h'
      have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have hb1 := hb 1
      have h_step_52102 := hb 3
      have h_step_14152 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
        unfold lam aux_sym_165; field_simp
      have e : aux_sym_3429 D δ' b c - aux_sym_3429 D δ b c = 0 := by
        unfold aux_sym_3429
        simp only [aux_sym_5513, h2, mul_zero, zero_mul, add_zero]
        rw [h_step_14152]
        field_simp
        ring
      rw [e, map_zero, hN2, zero_mul]
    · rw [of_derivation_lem_125 D δ δ' φ b c h2 hb hl]
      have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have ha : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
      have hA := hφ (aux_sym_6470 D b)
      have hB := hr _ ha
      have hC := hr _ hx
      have aux_sym_5944 := aux_le_lem_2648 N hN (aux_sym_364 D b c) (aux_sym_6470 D b)
      refine (aux_le_lem_2648 N hN _ _).trans (max_le ((hN _ _).trans (max_le ?_ ?_)) ?_)
      · exact hA.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) h_step_16116)
      · rw [map_mul, map_mul]
        calc N c * N (aux_sym_6470 D b) * N ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ * D (b 0 / b 1)) /
              (b 0 / b 1)) ≤ 1 * N (aux_sym_6470 D b) * N 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc (N.nonneg _)) hB (N.nonneg _)
                (mul_nonneg zero_le_one (N.nonneg _))
          _ = N 2 * N (aux_sym_6470 D b) := by ring
          _ ≤ N 2 * max (N (aux_sym_6470 D b)) (N (aux_sym_364 D b c)) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) h_step_16116
      · rw [map_mul]
        calc _ ≤ N 2 * max (N (aux_sym_364 D b c)) (N (aux_sym_6470 D b)) := mul_le_mul hC aux_sym_5944 (N.nonneg _) h_step_16116
          _ = _ := by rw [max_comm]
  · intro b hb hl
    have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
    have hx' : aux_sym_648 b 1 / aux_sym_648 b 3 = (b 1 / b 3)⁻¹ := by simp [aux_sym_648]
    have ha' : aux_sym_648 b 0 / aux_sym_648 b 1 = b 2 / b 3 := by simp [aux_sym_648]
    have h_step_4369 : lam D (aux_sym_648 b) = -lam D b := by
      unfold lam; rw [hx', eq_of_derivation_lem_84 D _ hx]
    have h_step_19624 : aux_sym_6470 D (aux_sym_648 b) = -(aux_sym_165 D (b 2 / b 3) / lam D b) := by
      unfold aux_sym_6470; rw [ha', h_step_4369, div_neg]
    have e : aux_sym_4646 D δ (b 1 / b 3) (aux_sym_165 D (b 2 / b 3) / lam D b) + aux_sym_3429 D δ (aux_sym_648 b) 0 =
        (δ (-(aux_sym_165 D (b 2 / b 3) / lam D b)) + δ (aux_sym_165 D (b 2 / b 3) / lam D b)) -
        ((b 1 / b 3) * δ (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) *
          (D (aux_sym_165 D (b 2 / b 3) / lam D b) / lam D b) := by
      unfold aux_sym_4646 aux_sym_3429
      rw [h_step_19624, hx', h_step_4369, map_neg, div_inv_eq_mul, show aux_sym_165 D (b 1 / b 3) = lam D b from rfl]
      ring
    rw [e]
    refine (aux_le_lem_2648 N hN _ _).trans (max_le ?_ ?_)
    · exact (hneg _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
    · rw [map_mul]
      exact mul_le_mul (aux_le_lem_5999 N hN δ hδ _ hx) (le_max_right _ _) (N.nonneg _)
        (N.nonneg _)

theorem eq_of_derivation_lem_451 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hh : h ≠ 0) : D (g / h) = (D g * h - g * D h) / h ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_150 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    lam D b = (D (b 1) * b 3 - b 1 * D (b 3)) / (b 1 * b 3) ∧
    aux_sym_6470 D b = (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 / (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) ∧
    D (aux_sym_6470 D b) = (((D (D (b 0)) * b 1 - b 0 * D (D (b 1))) * b 3 +
        (D (b 0) * b 1 - b 0 * D (b 1)) * D (b 3)) * (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) -
      (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 * (D (b 0) * (D (b 1) * b 3 - b 1 * D (b 3)) +
        b 0 * (D (D (b 1)) * b 3 - b 1 * D (D (b 3))))) /
      (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) ^ 2 := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hl : lam D b = (D (b 1) * b 3 - b 1 * D (b 3)) / (b 1 * b 3) := by
    unfold lam aux_sym_165
    rw [eq_of_derivation_lem_451 D _ _ h3]
    field_simp
  have ht : aux_sym_6470 D b =
      (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 / (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) := by
    unfold aux_sym_6470
    rw [hl]
    unfold aux_sym_165
    rw [eq_of_derivation_lem_451 D _ _ h1]
    by_cases hQ : D (b 1) * b 3 - b 1 * D (b 3) = 0
    · rw [hQ]; simp
    · field_simp
  refine ⟨hl, ht, ?_⟩
  rw [ht]
  by_cases hQ : D (b 1) * b 3 - b 1 * D (b 3) = 0
  · rw [hQ]; simp
  · have hM : b 0 * (D (b 1) * b 3 - b 1 * D (b 3)) ≠ 0 := mul_ne_zero h0 hQ
    rw [eq_of_derivation_lem_451 D _ _ hM]
    simp only [Derivation.leibniz, map_sub, smul_eq_mul]
    ring

theorem sum_ne_zero_of_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (c : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) :
    (∑ i, b i = 0 → aux_sym_6470 D (aux_sym_648 b) = (b 0 * aux_sym_6470 D b + (b 0 + b 1)) / b 2 ∧
      aux_sym_364 D (aux_sym_648 b) 1 = -(b 0 / b 2) * aux_sym_364 D b 1) ∧
    (1 + aux_sym_6470 D b ≠ 0 → aux_sym_6470 D (b ∘ Equiv.swap (0 : Fin 4) 1) = -(aux_sym_6470 D b / (1 + aux_sym_6470 D b)) ∧
      aux_sym_364 D (b ∘ Equiv.swap (0 : Fin 4) 1) c =
        -(aux_sym_364 D b 1 / (1 + aux_sym_6470 D b) ^ 3) + (c - 1) * (aux_sym_6470 D b / (1 + aux_sym_6470 D b)) ^ 2) ∧
    (1 - aux_sym_165 D (b 2 / b 3) / lam D b ≠ 0 →
      aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) = aux_sym_6470 D b / (1 - aux_sym_165 D (b 2 / b 3) / lam D b) ∧
      aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c =
        (aux_sym_364 D b c - aux_sym_6470 D b * (aux_sym_165 D (b 2 / b 3) / lam D b) +
          aux_sym_6470 D b * (D (aux_sym_165 D (b 2 / b 3) / lam D b) / lam D b) / (1 - aux_sym_165 D (b 2 / b 3) / lam D b)) /
          (1 - aux_sym_165 D (b 2 / b 3) / lam D b) ^ 2) ∧
    (b 0 + b 1 ≠ 0 →
      b 1 * aux_sym_8883 D δ b / lam D b = -(aux_sym_4646 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) / 2) := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  obtain ⟨aux_sym_7933, t0, d0⟩ := eq_of_derivation_lem_150 D b hb
  have ha : ∀ i, aux_sym_648 b i ≠ 0 := by
    intro i; fin_cases i <;> simp [aux_sym_648, hb]
  obtain ⟨l1, t1, d1⟩ := eq_of_derivation_lem_150 D (aux_sym_648 b) ha
  have h_step_22241 : aux_sym_648 b 0 = b 2 := rfl
  have h_step_39382 : aux_sym_648 b 1 = b 3 := rfl
  have h_step_50057 : aux_sym_648 b 3 = b 1 := rfl
  rw [h_step_22241, h_step_39382, h_step_50057] at t1 d1
  rw [h_step_39382, h_step_50057] at l1
  obtain ⟨q, h_step_8192⟩ : ∃ q, q = D (b 1) * b 3 - b 1 * D (b 3) := ⟨_, rfl⟩
  have hqa : D (b 3) * b 1 - b 3 * D (b 1) = -q := by rw [h_step_8192]; ring
  rw [← h_step_8192] at aux_sym_7933 t0 d0
  rw [hqa] at l1 t1 d1
  have hq : q ≠ 0 := by
    intro h; apply hl; rw [aux_sym_7933, h, zero_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    rw [Fin.sum_univ_four] at hs
    have hd : D (b 0) + D (b 1) + D (b 2) + D (b 3) = 0 := by
      have := congrArg D hs
      simpa [map_add] using this
    have he : D (D (b 0)) + D (D (b 1)) + D (D (b 2)) + D (D (b 3)) = 0 := by
      have := congrArg D hd
      simpa [map_add] using this
    have hx2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hs
    have aux_sym_5488 : D (b 2) = -(D (b 0) + D (b 1) + D (b 3)) := by linear_combination hd
    have aux_sym_5187 : D (D (b 2)) = -(D (D (b 0)) + D (D (b 1)) + D (D (b 3))) := by
      linear_combination he
    unfold aux_sym_364
    rw [d1, d0, t1, t0, l1, aux_sym_7933]
    constructor
    · field_simp
      rw [h_step_8192, aux_sym_5488, hx2]
      ring
    · field_simp
      rw [h_step_8192, aux_sym_5187, aux_sym_5488, hx2]
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (0 : Fin 4) 1) i ≠ 0 := fun i => hb _
    obtain ⟨aux_sym_1247, t2, d2⟩ := eq_of_derivation_lem_150 D (b ∘ Equiv.swap (0 : Fin 4) 1) hs'
    have h_step_20777 : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 = b 1 := by simp
    have aux_sym_8389 : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 := by simp
    have aux_sym_9568 : (b ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 3 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    rw [h_step_20777, aux_sym_8389, aux_sym_9568] at t2 d2
    rw [aux_sym_8389, aux_sym_9568] at aux_sym_1247
    obtain ⟨r, hrd⟩ : ∃ r, r = D (b 0) * b 3 - b 0 * D (b 3) := ⟨_, rfl⟩
    rw [← hrd] at t2 d2 aux_sym_1247
    have h_step_17385 : 1 + aux_sym_6470 D b = b 1 * r / (b 0 * q) := by
      rw [t0]
      field_simp
      rw [hrd, h_step_8192]
      ring
    have hr : r ≠ 0 := by
      intro h; apply h1t; rw [h_step_17385, h, mul_zero, zero_div]
    unfold aux_sym_364
    rw [h_step_17385, d2, d0, t2, t0, aux_sym_1247, aux_sym_7933]
    constructor
    · field_simp
      subst h_step_8192 hrd
      ring
    · field_simp
      subst h_step_8192 hrd
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
    obtain ⟨aux_sym_2187, aux_sym_9222, d3⟩ := eq_of_derivation_lem_150 D (b ∘ Equiv.swap (2 : Fin 4) 3) hs'
    have h_step_20777 : (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have aux_sym_8389 : (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have aux_sym_9568 : (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by simp
    rw [h_step_20777, aux_sym_8389, aux_sym_9568] at aux_sym_9222 d3
    rw [aux_sym_8389, aux_sym_9568] at aux_sym_2187
    obtain ⟨s, aux_sym_4289⟩ : ∃ s, s = D (b 1) * b 2 - b 1 * D (b 2) := ⟨_, rfl⟩
    rw [← aux_sym_4289] at aux_sym_9222 d3 aux_sym_2187
    have h_step_20935 : aux_sym_165 D (b 2 / b 3) / lam D b = -aux_sym_6470 D (aux_sym_648 b) := by
      rw [t1, aux_sym_7933]
      unfold aux_sym_165
      rw [eq_of_derivation_lem_451 D _ _ h3]
      field_simp
    have h1B : 1 - aux_sym_165 D (b 2 / b 3) / lam D b = b 3 * s / (b 2 * q) := by
      rw [h_step_20935, t1]
      field_simp
      rw [aux_sym_4289, h_step_8192]
      ring
    have hs0 : s ≠ 0 := by
      intro h; apply h1t; rw [h1B, h, mul_zero, zero_div]
    unfold aux_sym_364
    rw [h1B, h_step_20935, map_neg, d3, d1, d0, aux_sym_9222, t1, t0, aux_sym_2187, aux_sym_7933]
    constructor
    · field_simp
    · field_simp
      subst h_step_8192 aux_sym_4289
      ring
  · intro aux_sym_3145
    have hU : D (b 1 / b 3) ≠ 0 := by
      intro h; apply hl; unfold lam aux_sym_165; rw [h, zero_div]
    unfold aux_sym_8883 aux_sym_4775 symbol aux_sym_4646 lam aux_sym_165
    field_simp
    ring

theorem aux_le_lem_2130 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x + y) ≤ B ∧ N (x - y) ≤ B :=
  ⟨(hN x y).trans (max_le hx hy), by
    rw [sub_eq_add_neg]; exact (hN x (-y)).trans (max_le hx (by rwa [AbsoluteValue.map_neg]))⟩

theorem aux_lem_28267 {F : Type} [Field F] (m : F → F) (U s v0 v2 aux_sym_6470 h_step_23696 Y Y' : F)
    (aux_sym_10642 : v0 = s - U) (aux_sym_3543 : v2 = -(1 + s)) (hU : m U = 0) (hY : Y = m aux_sym_6470) (h0 : m 0 = 0)
    (hG : v2 * h_step_23696 = v0 * aux_sym_6470 + s) :
    U * Y - Y' - (1 + aux_sym_6470 + h_step_23696) * m s - s * (Y + Y') =
      (1 + s) * (m h_step_23696 - Y') +
        h_step_23696 * (m 1 + (m (v2 + (1 + s)) - m v2 - m (1 + s)) + (m (1 + s) - m 1 - m s)) -
        (m (v2 * h_step_23696) - v2 * m h_step_23696 - h_step_23696 * m v2) - aux_sym_6470 * (m (v0 + U) - m v0 - m U) +
        (m (v0 * aux_sym_6470) - v0 * m aux_sym_6470 - aux_sym_6470 * m v0) + (m (v0 * aux_sym_6470 + s) - m (v0 * aux_sym_6470) - m s) := by
  have e1 : m (v2 * h_step_23696) = m (v0 * aux_sym_6470 + s) := by rw [hG]
  have e2 : m (v0 + U) = m s := by rw [aux_sym_10642, sub_add_cancel]
  have aux_sym_7858 : m (v2 + (1 + s)) = 0 := by rw [aux_sym_3543, neg_add_cancel, h0]
  rw [e1, e2, aux_sym_7858, hU, hY]
  subst aux_sym_10642 aux_sym_3543
  ring

theorem le_of_derivation_sum_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : auxDef_10858 N δ)
    (u : Fin 4 → F) (hs : ∑ i, u i = 0) (hu : ∀ i, u i ≠ 0) (hn : ∀ i, N (u i) = N (u 3))
    (hl : lam D u ≠ 0) :
    N (u 1 / u 3 * aux_sym_3429 D δ u 0 - aux_sym_3429 D δ (aux_sym_648 u) 0 -
        (1 + aux_sym_6470 D u + aux_sym_6470 D (aux_sym_648 u)) * aux_sym_4646 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) -
        (u 0 + u 1) / u 3 * (aux_sym_3429 D δ u 0 + aux_sym_3429 D δ (aux_sym_648 u) 0)) ≤
      N 2 * max (max (N (aux_sym_6470 D u)) (N (aux_sym_6470 D (aux_sym_648 u))))
        (max (N ((u 0 + u 1) / u 3)) (N (D (aux_sym_6470 D (aux_sym_648 u)) / lam D u))) := by
  obtain ⟨⟨aux_sym_6035, hδ1, -⟩, hmul, aux_sym_1264, h_step_27764, hinv, -, -⟩ := ne_zero_of_derivation_lem_25 D N hN δ hδ
  obtain ⟨hC, -, -, -⟩ := sum_ne_zero_of_derivation_lem_2 D δ u 0 hu hl
  have aux_sym_4271 : 0 < N (u 3) := N.pos (hu 3)
  have hq : ∀ i, N (u i / u 3) = 1 := fun i => by
    rw [map_div₀, hn i, div_self aux_sym_4271.ne']
  have hs1 : N ((u 0 + u 1) / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one aux_sym_4271]
    exact (hN _ _).trans (max_le (hn 0).le (hn 1).le)
  have h1s : N (1 + (u 0 + u 1) / u 3) ≤ 1 :=
    (hN _ _).trans (max_le (by rw [map_one]) hs1)
  have h_step_23455 : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hY' : aux_sym_3429 D δ (aux_sym_648 u) 0 = aux_sym_4646 D δ (u 1 / u 3)⁻¹ (aux_sym_6470 D (aux_sym_648 u)) := by
    have a1 : aux_sym_648 u 1 = u 3 := rfl
    have a3 : aux_sym_648 u 3 = u 1 := rfl
    simp only [aux_sym_3429, aux_sym_4646, lam, a1, a3, inv_div, zero_mul, add_zero]
  have key := aux_lem_28267 (aux_sym_4646 D δ (u 1 / u 3)) (u 1 / u 3) ((u 0 + u 1) / u 3) (u 0 / u 3)
    (u 2 / u 3) (aux_sym_6470 D u) (aux_sym_6470 D (aux_sym_648 u)) (aux_sym_3429 D δ u 0) (aux_sym_3429 D δ (aux_sym_648 u) 0)
    (by rw [add_div]; ring)
    (by field_simp [hu 3]; linear_combination hsum)
    (h_step_27764 _ h_step_23455 hl)
    (by simp only [aux_sym_3429, aux_sym_4646, lam, zero_mul, add_zero])
    (by simp only [aux_sym_4646, aux_sym_6035, map_zero, zero_div, mul_zero, sub_zero])
    (by rw [(hC hs).1]; field_simp [hu 2, hu 3])
  rw [key]
  set M := max (max (N (aux_sym_6470 D u)) (N (aux_sym_6470 D (aux_sym_648 u))))
    (max (N ((u 0 + u 1) / u 3)) (N (D (aux_sym_6470 D (aux_sym_648 u)) / lam D u))) with hM
  have t0 : 0 ≤ N 2 := N.nonneg 2
  have hA : N (aux_sym_6470 D u) ≤ M := le_max_left _ _ |>.trans (le_max_left _ _)
  have hA' : N (aux_sym_6470 D (aux_sym_648 u)) ≤ M := le_max_right _ _ |>.trans (le_max_left _ _)
  have hS : N ((u 0 + u 1) / u 3) ≤ M := le_max_left _ _ |>.trans (le_max_right _ _)
  have h_step_3639 : N (D (aux_sym_6470 D (aux_sym_648 u)) / lam D u) ≤ M := le_max_right _ _ |>.trans (le_max_right _ _)
  have aux_sym_7333 : 0 ≤ M := (N.nonneg _).trans hA
  have T1 : N ((1 + (u 0 + u 1) / u 3) *
      (aux_sym_4646 D δ (u 1 / u 3) (aux_sym_6470 D (aux_sym_648 u)) - aux_sym_3429 D δ (aux_sym_648 u) 0)) ≤ N 2 * M := by
    rw [map_mul, hY', AbsoluteValue.map_sub]
    have := hinv (u 1 / u 3) (aux_sym_6470 D (aux_sym_648 u)) h_step_23455 hl
    calc _ ≤ 1 * (N 2 * M) := by
          apply mul_le_mul h1s (this.trans (mul_le_mul_of_nonneg_left h_step_3639 t0))
            (N.nonneg _) zero_le_one
      _ = _ := one_mul _
  have hm1 : N (aux_sym_4646 D δ (u 1 / u 3) 1) ≤ N 2 := by
    simp only [aux_sym_4646, Derivation.map_one_eq_zero, mul_zero, zero_div, sub_zero]
    exact hδ1
  have aux_sym_1183 : N (aux_sym_6470 D (aux_sym_648 u) * (aux_sym_4646 D δ (u 1 / u 3) 1 +
      (aux_sym_4646 D δ (u 1 / u 3) (u 2 / u 3 + (1 + (u 0 + u 1) / u 3)) -
        aux_sym_4646 D δ (u 1 / u 3) (u 2 / u 3) -
        aux_sym_4646 D δ (u 1 / u 3) (1 + (u 0 + u 1) / u 3)) +
      (aux_sym_4646 D δ (u 1 / u 3) (1 + (u 0 + u 1) / u 3) - aux_sym_4646 D δ (u 1 / u 3) 1 -
        aux_sym_4646 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))) ≤ N 2 * M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA' ?_ (N.nonneg _) aux_sym_7333
    have aux_sym_6595 := (aux_sym_1264 (u 1 / u 3) (u 2 / u 3) (1 + (u 0 + u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (hq 2).le h1s))
    have aux_sym_8197 := (aux_sym_1264 (u 1 / u 3) 1 ((u 0 + u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (map_one N).le hs1))
    exact (aux_le_lem_2130 N hN (aux_le_lem_2130 N hN hm1 aux_sym_6595).1 aux_sym_8197).1
  have aux_sym_6445 : N (aux_sym_4646 D δ (u 1 / u 3) (u 2 / u 3 * aux_sym_6470 D (aux_sym_648 u)) -
      u 2 / u 3 * aux_sym_4646 D δ (u 1 / u 3) (aux_sym_6470 D (aux_sym_648 u)) -
      aux_sym_6470 D (aux_sym_648 u) * aux_sym_4646 D δ (u 1 / u 3) (u 2 / u 3)) ≤ N 2 * M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 2, one_mul]; exact hA'
  have aux_sym_3388 : N (aux_sym_6470 D u * (aux_sym_4646 D δ (u 1 / u 3) (u 0 / u 3 + u 1 / u 3) -
      aux_sym_4646 D δ (u 1 / u 3) (u 0 / u 3) - aux_sym_4646 D δ (u 1 / u 3) (u 1 / u 3))) ≤ N 2 * M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA ?_ (N.nonneg _) aux_sym_7333
    exact (aux_sym_1264 _ _ _).trans (mul_le_of_le_one_right t0 (max_le (hq 0).le (hq 1).le))
  have T5 : N (aux_sym_4646 D δ (u 1 / u 3) (u 0 / u 3 * aux_sym_6470 D u) -
      u 0 / u 3 * aux_sym_4646 D δ (u 1 / u 3) (aux_sym_6470 D u) - aux_sym_6470 D u * aux_sym_4646 D δ (u 1 / u 3) (u 0 / u 3)) ≤
      N 2 * M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 0, one_mul]; exact hA
  have aux_sym_9099 : N (aux_sym_4646 D δ (u 1 / u 3) (u 0 / u 3 * aux_sym_6470 D u + (u 0 + u 1) / u 3) -
      aux_sym_4646 D δ (u 1 / u 3) (u 0 / u 3 * aux_sym_6470 D u) - aux_sym_4646 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      N 2 * M := by
    refine (aux_sym_1264 _ _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ hS) t0)
    rw [map_mul, hq 0, one_mul]; exact hA
  exact (aux_le_lem_2130 N hN (aux_le_lem_2130 N hN (aux_le_lem_2130 N hN (aux_le_lem_2130 N hN
    (aux_le_lem_2130 N hN T1 aux_sym_1183).1 aux_sym_6445).2 aux_sym_3388).2 T5).1 aux_sym_9099).1

theorem aux_le_lem_7710 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x + y) ≤ B :=
  (hN x y).trans (sup_le hx hy)

theorem aux_le_lem_9612 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x - y) ≤ B := by
  rw [sub_eq_add_neg]
  exact aux_le_lem_7710 hN hx (by rwa [AbsoluteValue.map_neg])

theorem aux_eq_lem_8313 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {t : F} (ht : N t < 1) : N (1 + t) = 1 := by
  apply le_antisymm
  · exact (hN 1 t).trans (sup_le (by simp) ht.le)
  · by_contra h0
    have h := not_le.mp h0
    have h1 := hN (1 + t) (-t)
    simp only [add_neg_cancel_right, AbsoluteValue.map_neg, AbsoluteValue.map_one] at h1
    exact absurd h1 (not_le.mpr (max_lt h ht))

theorem eq_of_derivation_lem_122 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) (h_step_39816 : D h ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * (aux_sym_4775 D δ g h / aux_sym_165 D h) = δ g / g - δ h / h * (aux_sym_165 D g / aux_sym_165 D h) := by
  unfold aux_sym_4775 symbol aux_sym_165
  field_simp

theorem aux_le_lem_6524 {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : auxDef_10858 N δ) : N (δ 1) ≤ N 2 := by
  have h := hδ.2.1 1 1
  simp only [one_mul, AbsoluteValue.map_one, mul_one] at h
  rwa [sub_self, zero_sub, AbsoluteValue.map_neg] at h

theorem aux_le_lem_6665 {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : auxDef_10858 N δ) (g : F) : N (δ (-g) + δ g) ≤ N 2 * N g := by
  have h0 : δ 0 = 0 := by
    have h := hδ.1 0 0
    simp only [add_zero, AbsoluteValue.map_zero, max_self, mul_zero] at h
    have h' : δ 0 - δ 0 - δ 0 = 0 := (AbsoluteValue.nonpos_iff N).mp h
    linear_combination -h'
  have h := hδ.1 g (-g)
  rw [add_neg_cancel, h0, AbsoluteValue.map_neg, max_self] at h
  calc N (δ (-g) + δ g) = N (0 - δ g - δ (-g)) := by
        rw [← AbsoluteValue.map_neg]; congr 1; ring
    _ ≤ N 2 * N g := h

theorem aux_le_lem_10014 {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : auxDef_10858 N δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    N (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ N 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, div_le_iff₀ (mul_pos (N.pos hg) (N.pos hh))]
  exact hδ.2.1 g h

theorem aux_le_lem_7027 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {δ : F → F} (hδ : auxDef_10858 N δ) {g : F} (hg : g ≠ 0) :
    N (δ g⁻¹ / g⁻¹ + δ g / g) ≤ N 2 := by
  have h := hδ.2.1 g g⁻¹
  rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((N.pos hg).ne'), mul_one] at h
  have e : δ g⁻¹ / g⁻¹ + δ g / g = δ 1 - (δ 1 - g * δ g⁻¹ - g⁻¹ * δ g) := by
    field_simp
    ring
  rw [e]
  exact aux_le_lem_9612 hN (aux_le_lem_6524 hδ) h

theorem aux_le_lem_9403 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {δ : F → F} (hδ : auxDef_10858 N δ) {t : F} (ht : N t < 1) :
    N (δ (-t / (1 + t)) + δ t / (1 + t) ^ 2) ≤ N 2 * N t := by
  have hs := aux_eq_lem_8313 hN ht
  have hs0 : (1 + t) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have hi : N (1 + t)⁻¹ = 1 := by rw [map_inv₀, hs, inv_one]
  have aux_sym_9449 : 0 ≤ N t := N.nonneg t
  have aux_sym_799 : N t ≤ 1 := ht.le
  have aux_sym_10280 := hδ.2.1 (-t) (1 + t)⁻¹
  rw [AbsoluteValue.map_neg, hi, mul_one] at aux_sym_10280
  have E2 := aux_le_lem_6665 hδ t
  have aux_sym_2639 := aux_le_lem_7027 hN hδ hs0
  have aux_sym_6929 := hδ.1 1 t
  rw [AbsoluteValue.map_one, max_eq_left aux_sym_799, mul_one] at aux_sym_6929
  have aux_sym_3065 := aux_le_lem_6524 hδ
  have key : δ (-t / (1 + t)) + δ t / (1 + t) ^ 2 =
      (δ (-t * (1 + t)⁻¹) - -t * δ (1 + t)⁻¹ - (1 + t)⁻¹ * δ (-t)) +
      (1 + t)⁻¹ * (δ (-t) + δ t) -
      t * (1 + t)⁻¹ * (δ (1 + t)⁻¹ / (1 + t)⁻¹ + δ (1 + t) / (1 + t)) +
      t * (1 + t)⁻¹ ^ 2 * ((δ (1 + t) - δ 1 - δ t) + δ 1) := by
    rw [div_eq_mul_inv (-t)]
    generalize δ (-t * (1 + t)⁻¹) = A
    generalize δ (1 + t)⁻¹ = C
    generalize δ (-t) = B
    generalize δ (1 + t) = S
    generalize δ t = T
    generalize δ 1 = O
    field_simp
    ring
  rw [key]
  refine aux_le_lem_7710 hN (aux_le_lem_9612 hN (aux_le_lem_7710 hN aux_sym_10280 ?_) ?_) ?_
  · rw [map_mul, hi, one_mul]
    exact E2
  · rw [map_mul, map_mul, hi, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left aux_sym_2639 aux_sym_9449
  · rw [map_mul, map_mul, map_pow, hi, one_pow, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left (aux_le_lem_7710 hN aux_sym_6929 aux_sym_3065) aux_sym_9449

theorem le_of_derivation_lem_105 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : auxDef_10858 N δ)
    (b : Fin 4 → F) (c c' : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (ht : N (aux_sym_6470 D b) < 1)
    (hc : N c' ≤ 1) (h2 : 0 < N 2) :
    N (aux_sym_3429 D δ (b ∘ Equiv.swap (0 : Fin 4) 1) c' +
        (aux_sym_3429 D δ b c - 2 * aux_sym_8124 D δ b * (D (aux_sym_6470 D b) / (lam D b * (1 + aux_sym_6470 D b)) + (c + c') * aux_sym_6470 D b)) /
          (1 + aux_sym_6470 D b) ^ 2) ≤
      N 2 * max (N (aux_sym_6470 D b)) (N (aux_sym_364 D (b ∘ Equiv.swap (0 : Fin 4) 1) c')) := by
  have h2' : (2 : F) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at h2
    exact lt_irrefl _ h2
  have aux_sym_989 := hb 0
  have hb1 := hb 1
  have h_step_52102 := hb 3
  have hs := aux_eq_lem_8313 hN ht
  have hs0 : 1 + aux_sym_6470 D b ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have h_step_41279 : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 = b 1 := by simp
  have hσ1 : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 := by simp
  have h_step_36236 : (b ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 3 := by
    simp [Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have ha0 : b 0 / b 1 ≠ 0 := div_ne_zero aux_sym_989 hb1
  have h_step_23455 : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_step_52102
  have hA : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 / (b ∘ Equiv.swap (0 : Fin 4) 1) 1 =
      (b 0 / b 1)⁻¹ := by rw [h_step_41279, hσ1, inv_div]
  have hU : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 / (b ∘ Equiv.swap (0 : Fin 4) 1) 3 =
      b 0 / b 1 * (b 1 / b 3) := by
    rw [hσ1, h_step_36236]
    field_simp
  have h_step_36136 : D (b 1 / b 3) ≠ 0 := by
    intro h
    apply hl
    show D (b 1 / b 3) / (b 1 / b 3) = 0
    rw [h, zero_div]
  have aux_sym_6910 : lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = lam D b * (1 + aux_sym_6470 D b) := by
    show aux_sym_165 D (_ / _) = aux_sym_165 D (b 1 / b 3) * (1 + aux_sym_165 D (b 0 / b 1) / aux_sym_165 D (b 1 / b 3))
    rw [hU]
    unfold aux_sym_165
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
  have hl' : lam D (b ∘ Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
    rw [aux_sym_6910]
    exact mul_ne_zero hl hs0
  have h_step_35826 : D (b 0 / b 1 * (b 1 / b 3)) ≠ 0 := by
    intro h
    apply hl'
    show D (_ / _) / (_ / _) = 0
    rw [hU, h, zero_div]
  have h_step_1120 : aux_sym_165 D (b 0 / b 1)⁻¹ = -aux_sym_165 D (b 0 / b 1) := by
    unfold aux_sym_165
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have htA : aux_sym_6470 D (b ∘ Equiv.swap (0 : Fin 4) 1) = -aux_sym_6470 D b / (1 + aux_sym_6470 D b) := by
    show aux_sym_165 D (_ / _) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = _
    rw [hA, h_step_1120, aux_sym_6910]
    show -aux_sym_165 D (b 0 / b 1) / (lam D b * (1 + aux_sym_6470 D b)) =
      -(aux_sym_165 D (b 0 / b 1) / lam D b) / (1 + aux_sym_6470 D b)
    rw [neg_div, neg_div, div_div]
  have h_step_30121 : D (aux_sym_6470 D (b ∘ Equiv.swap (0 : Fin 4) 1)) = -D (aux_sym_6470 D b) / (1 + aux_sym_6470 D b) ^ 2 := by
    rw [htA, Derivation.leibniz_div]
    simp only [smul_eq_mul, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have h_step_16370 : 2 * aux_sym_8124 D δ b = δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1 / b 3) / (b 1 / b 3) * aux_sym_6470 D b :=
    eq_of_derivation_lem_122 D δ _ _ ha0 h_step_23455 h_step_36136 h2'
  have h_step_44160 : 2 * aux_sym_8124 D δ (b ∘ Equiv.swap (0 : Fin 4) 1) = δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ -
      δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) *
        aux_sym_6470 D (b ∘ Equiv.swap (0 : Fin 4) 1) := by
    show 2 * (aux_sym_4775 D δ (_ / _) (_ / _) / aux_sym_165 D (_ / _)) = _ - _ * (aux_sym_165 D (_ / _) / aux_sym_165 D (_ / _))
    rw [hA, hU]
    exact eq_of_derivation_lem_122 D δ _ _ (inv_ne_zero ha0) (mul_ne_zero ha0 h_step_23455) h_step_35826 h2'
  have hyc : aux_sym_3429 D δ b c = δ (aux_sym_6470 D b) - δ (b 1 / b 3) / (b 1 / b 3) * D (aux_sym_6470 D b) / lam D b +
      c * aux_sym_6470 D b * (2 * aux_sym_8124 D δ b) := by
    unfold aux_sym_3429
    ring
  have h_step_41848 : aux_sym_3429 D δ (b ∘ Equiv.swap (0 : Fin 4) 1) c' =
      δ (aux_sym_6470 D (b ∘ Equiv.swap (0 : Fin 4) 1)) -
        δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) *
          (D (aux_sym_6470 D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1)) +
      c' * aux_sym_6470 D (b ∘ Equiv.swap (0 : Fin 4) 1) * (2 * aux_sym_8124 D δ (b ∘ Equiv.swap (0 : Fin 4) 1)) := by
    unfold aux_sym_3429
    rw [hU]
    ring
  have aux_sym_1439 : aux_sym_364 D (b ∘ Equiv.swap (0 : Fin 4) 1) c' = aux_sym_6470 D (b ∘ Equiv.swap (0 : Fin 4) 1) +
      D (aux_sym_6470 D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) +
      c' * aux_sym_6470 D (b ∘ Equiv.swap (0 : Fin 4) 1) ^ 2 := rfl
  have hX : D (aux_sym_6470 D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) =
      -D (aux_sym_6470 D b) / (1 + aux_sym_6470 D b) ^ 2 / (lam D b * (1 + aux_sym_6470 D b)) := by rw [h_step_30121, aux_sym_6910]
  have e1 := aux_le_lem_9403 hN hδ ht
  have e2 := aux_le_lem_10014 hδ ha0 h_step_23455
  have aux_sym_7858 := aux_le_lem_7027 hN hδ ha0
  rw [h_step_41848, hyc, h_step_44160, h_step_16370, aux_sym_1439]
  generalize D (aux_sym_6470 D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = X
    at hX ⊢
  rw [htA]
  generalize δ (-aux_sym_6470 D b / (1 + aux_sym_6470 D b)) = h_step_5115 at e1 ⊢
  generalize δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) = P at e2 ⊢
  generalize δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ = Q at aux_sym_7858 ⊢
  generalize δ (b 0 / b 1) / (b 0 / b 1) = α at e2 aux_sym_7858 ⊢
  generalize δ (b 1 / b 3) / (b 1 / b 3) = β at e2 ⊢
  generalize δ (aux_sym_6470 D b) = dt at e1 ⊢
  generalize D (aux_sym_6470 D b) = d at hX ⊢
  generalize lam D b = l at hl hX ⊢
  generalize aux_sym_6470 D b = t at ht hs hs0 hX e1 ⊢
  subst hX
  have hN2 : 0 ≤ N 2 := N.nonneg 2
  have aux_sym_9449 : 0 ≤ N t := N.nonneg t
  have hc0 : 0 ≤ N c' := N.nonneg c'
  have hT : N (-t / (1 + t)) = N t := by rw [map_div₀, AbsoluteValue.map_neg, hs, div_one]
  have key : -t / (1 + t) + -d / (1 + t) ^ 2 / (l * (1 + t)) + c' * (-t / (1 + t)) ^ 2 -
      (-t / (1 + t)) - c' * (-t / (1 + t)) ^ 2 = -d / (1 + t) ^ 2 / (l * (1 + t)) := by ring
  have h_step_42629 : N (-d / (1 + t) ^ 2 / (l * (1 + t))) ≤
      max (N t)
        (N (-t / (1 + t) + -d / (1 + t) ^ 2 / (l * (1 + t)) + c' * (-t / (1 + t)) ^ 2)) := by
    conv_lhs => rw [← key]
    refine aux_le_lem_9612 hN (aux_le_lem_9612 hN (le_max_right _ _) ?_) ?_
    · rw [hT]
      exact le_max_left _ _
    · rw [map_mul, map_pow, hT]
      refine le_trans ?_ (le_max_left _ _)
      nlinarith [mul_le_mul hc ((pow_le_one₀ aux_sym_9449 ht.le : N t ^ 2 ≤ 1)) (sq_nonneg (N t))
          zero_le_one,
        mul_le_mul_of_nonneg_left (ht.le : N t ≤ 1) aux_sym_9449]
  calc _ = N ((h_step_5115 + dt / (1 + t) ^ 2) - (P - α - β) * (-d / (1 + t) ^ 2 / (l * (1 + t))) +
        c' * (-t / (1 + t)) * ((Q + α) - (P - α - β) * (-t / (1 + t)))) := by
        congr 1
        field_simp
        ring
    _ ≤ _ := by
      refine aux_le_lem_7710 hN (aux_le_lem_9612 hN ?_ ?_) ?_
      · exact e1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hN2)
      · rw [map_mul]
        exact mul_le_mul e2 h_step_42629 (N.nonneg _) hN2
      · rw [map_mul, map_mul, hT]
        have h3 : N (Q + α - (P - α - β) * (-t / (1 + t))) ≤ N 2 := by
          refine aux_le_lem_9612 hN aux_sym_7858 ?_
          rw [map_mul, hT]
          nlinarith [mul_le_mul_of_nonneg_left (ht.le : N t ≤ 1) (N.nonneg (P - α - β))]
        calc N c' * N t * N (Q + α - (P - α - β) * (-t / (1 + t))) ≤ 1 * N t * N 2 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hc aux_sym_9449) h3 (N.nonneg _)
              positivity
          _ ≤ _ := by
              rw [one_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) hN2

theorem aux_le_lem_10276 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x y : F) : N (x - y) ≤ max (N x) (N y) := by
  have h := hN x (-y)
  rwa [← sub_eq_add_neg, N.map_neg] at h

theorem aux_le_lem_8157 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : auxDef_10858 N δ) (s : F) (hs : N s < 1) :
    N (1 - s) = 1 ∧ N (δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s) ≤ N 2 := by
  obtain ⟨aux_sym_1264, hmul, -⟩ := hδ
  have h1 : N (1 : F) = 1 := N.map_one
  have hr : N (1 - s) = 1 := by
    have := IsNonarchimedean.add_eq_left_of_lt (f := N) (a := -s) (b := 1)
      (fun a => N.map_neg a) (by rw [N.map_neg, h1]; exact hs) hN
    rwa [← sub_eq_add_neg, h1] at this
  refine ⟨hr, ?_⟩
  have hr0 : (1 - s : F) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr; exact zero_ne_one hr
  have hN2 : 0 ≤ N 2 := N.nonneg 2
  have aux_sym_6653 : δ 0 = 0 := by
    have := aux_sym_1264 0 0
    simp only [add_zero, sub_self, zero_sub, N.map_neg, N.map_zero, max_self, mul_zero] at this
    exact (N.eq_zero).1 (le_antisymm this (N.nonneg _))
  have aux_sym_1538 : N (δ 1) ≤ N 2 := by
    have := hmul 1 1
    simp only [one_mul, mul_one, h1, sub_self, zero_sub, N.map_neg] at this
    exact this
  have hneg : N (δ (-s) + δ s) ≤ N 2 := by
    have := aux_sym_1264 s (-s)
    rw [add_neg_cancel, aux_sym_6653, N.map_neg, max_self] at this
    have e : δ (-s) + δ s = -(0 - δ s - δ (-s)) := by ring
    rw [e, N.map_neg]
    exact this.trans (mul_le_of_le_one_right hN2 hs.le)
  have hsub : N (δ (1 - s) + δ s) ≤ N 2 := by
    have := aux_sym_1264 1 (-s)
    rw [← sub_eq_add_neg, N.map_neg, h1, max_eq_left hs.le, mul_one] at this
    have e : δ (1 - s) + δ s = (δ (1 - s) - δ 1 - δ (-s)) + δ 1 + (δ (-s) + δ s) := by ring
    rw [e]
    exact (hN _ _).trans (max_le ((hN _ _).trans (max_le this aux_sym_1538)) hneg)
  have h_step_36804 : N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hρr : (1 - s)⁻¹ * (1 - s) = 1 := inv_mul_cancel₀ hr0
  have h_step_9279 := hmul (1 - s)⁻¹ (1 - s)
  rw [hρr, h_step_36804, hr, mul_one, mul_one] at h_step_9279
  have e : δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s = (1 - s)⁻¹ * (δ 1 -
      (δ 1 - (1 - s)⁻¹ * δ (1 - s) - (1 - s) * δ (1 - s)⁻¹) - (1 - s)⁻¹ * (δ (1 - s) + δ s)) := by
    linear_combination (-δ (1 - s)⁻¹) * hρr
  rw [e, N.map_mul, h_step_36804, one_mul]
  refine (aux_le_lem_10276 N hN _ _).trans (max_le ((aux_le_lem_10276 N hN _ _).trans
    (max_le aux_sym_1538 h_step_9279)) ?_)
  rw [N.map_mul, h_step_36804, one_mul]; exact hsub

theorem aux_le_lem_5099 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : auxDef_10858 N δ) (T s : F) (hs : N s < 1) :
    N (δ (T / (1 - s)) - δ T / (1 - s) - T * δ s / (1 - s) ^ 2) ≤ N 2 * N T := by
  obtain ⟨hr, hρ⟩ := aux_le_lem_8157 N hN δ hδ s hs
  have h_step_36804 : N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hm := hδ.2.1 T (1 - s)⁻¹
  rw [h_step_36804, mul_one] at hm
  have e : δ (T / (1 - s)) - δ T / (1 - s) - T * δ s / (1 - s) ^ 2 =
      (δ (T * (1 - s)⁻¹) - T * δ (1 - s)⁻¹ - (1 - s)⁻¹ * δ T) +
        T * (δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s) := by
    rw [div_eq_mul_inv T]
    generalize 1 - s = r
    ring
  rw [e]
  refine (hN _ _).trans (max_le hm ?_)
  rw [N.map_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hρ (N.nonneg _)

theorem eq_of_derivation_lem_91 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (c : F) (hu : ∀ i, u i ≠ 0) (hl : lam D u ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    aux_sym_3429 D δ u c = δ (aux_sym_6470 D u) - δ (u 1 / u 3) / (u 1 / u 3) * (aux_sym_364 D u c - aux_sym_6470 D u) +
      c * aux_sym_6470 D u * (δ (u 0 / u 1) / (u 0 / u 1)) := by
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hA : u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hU : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hL : D (u 1 / u 3) / (u 1 / u 3) ≠ 0 := hl
  have h_step_36136 : D (u 1 / u 3) ≠ 0 := fun h => hL (by rw [h, zero_div])
  have hj : c * aux_sym_6470 D u * 2 * aux_sym_8124 D δ u = c * aux_sym_6470 D u * (δ (u 0 / u 1) / (u 0 / u 1)) -
      δ (u 1 / u 3) / (u 1 / u 3) * (c * aux_sym_6470 D u ^ 2) := by
    simp only [aux_sym_8124, aux_sym_4775, symbol, aux_sym_6470, lam, aux_sym_165]
    field_simp
  simp only [aux_sym_3429, aux_sym_364]
  rw [hj]
  ring

theorem le_of_derivation_lem_79 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : auxDef_10858 N δ)
    (b : Fin 4 → F) (c' : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0)
    (ht : N (aux_sym_165 D (b 2 / b 3) / lam D b) < 1) (hc : N c' ≤ 1) (h2 : (2 : F) ≠ 0) :
    N (aux_sym_3429 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c' - aux_sym_3429 D δ b c' / (1 - aux_sym_165 D (b 2 / b 3) / lam D b) -
        aux_sym_6470 D b * aux_sym_4646 D δ (b 1 / b 3) (aux_sym_165 D (b 2 / b 3) / lam D b) /
          (1 - aux_sym_165 D (b 2 / b 3) / lam D b) ^ 2 -
        aux_sym_4646 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      N 2 * max (N (aux_sym_6470 D b)) (N (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
  have hB0 := hb 0; have hB1 := hb 1; have aux_sym_4104 := hb 2; have aux_sym_8842 := hb 3
  have s0 : (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 := by simp [Equiv.swap_apply_def]
  have s1 : (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 := by simp [Equiv.swap_apply_def]
  have aux_sym_7098 : (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by simp
  obtain ⟨hr1, -⟩ := aux_le_lem_8157 N hN δ hδ _ ht
  have hr0 : (1 - aux_sym_165 D (b 2 / b 3) / lam D b) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr1; exact zero_ne_one hr1
  obtain ⟨aux_sym_10464, hZ2⟩ := (sum_ne_zero_of_derivation_lem_2 D δ b c' hb hl).2.2.1 hr0
  have hbs : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have h_step_14318 : b 1 / b 3 = b 1 / b 2 * (b 2 / b 3) := by field_simp
  have h_step_25914 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
      lam D b * (1 - aux_sym_165 D (b 2 / b 3) / lam D b) := by
    have h_step_36136 : D (b 1 / b 3) = b 1 / b 2 * D (b 2 / b 3) + b 2 / b 3 * D (b 1 / b 2) := by
      rw [h_step_14318, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [show lam D b * (1 - aux_sym_165 D (b 2 / b 3) / lam D b) = lam D b - aux_sym_165 D (b 2 / b 3) by
      field_simp]
    simp only [lam, aux_sym_165, s1, aux_sym_7098]
    rw [h_step_36136, h_step_14318]
    field_simp
    ring
  have h_step_34078 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := by
    rw [h_step_25914]; exact mul_ne_zero hl hr0
  have h_step_11157 := eq_of_derivation_lem_91 D δ _ c' hbs h_step_34078 h2
  rw [s0, s1, aux_sym_7098] at h_step_11157
  have hyc := eq_of_derivation_lem_91 D δ b c' hb hl h2
  have hε : N (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
      δ (b 2 / b 3) / (b 2 / b 3)) ≤ N 2 := by
    have aux_sym_3777 : b 1 / b 2 ≠ 0 := div_ne_zero hB1 aux_sym_4104
    have aux_sym_6589 : b 2 / b 3 ≠ 0 := div_ne_zero aux_sym_4104 aux_sym_8842
    have hU : b 1 / b 3 ≠ 0 := div_ne_zero hB1 aux_sym_8842
    have hm := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
    rw [← h_step_14318, ← N.map_mul, ← h_step_14318] at hm
    have e : δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3) = -((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) -
          b 2 / b 3 * δ (b 1 / b 2)) / (b 1 / b 3)) := by
      rw [h_step_14318]; field_simp; ring
    rw [e, N.map_neg, map_div₀, div_le_iff₀ (N.pos hU)]
    exact hm
  have hE := aux_le_lem_5099 N hN δ hδ (aux_sym_6470 D b) _ ht
  have hZT : N (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' -
      aux_sym_6470 D b / (1 - aux_sym_165 D (b 2 / b 3) / lam D b)) ≤
      max (N (aux_sym_6470 D b)) (N (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
    refine (aux_le_lem_10276 N hN _ _).trans ?_
    rw [map_div₀, hr1, div_one]; exact le_of_eq (max_comm _ _)
  have h_step_38058 : D (b 2 / b 3) = aux_sym_165 D (b 2 / b 3) / lam D b * lam D b * (b 2 / b 3) := by
    simp only [aux_sym_165]; field_simp
  have key : aux_sym_3429 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c' -
      aux_sym_3429 D δ b c' / (1 - aux_sym_165 D (b 2 / b 3) / lam D b) -
      aux_sym_6470 D b * aux_sym_4646 D δ (b 1 / b 3) (aux_sym_165 D (b 2 / b 3) / lam D b) /
        (1 - aux_sym_165 D (b 2 / b 3) / lam D b) ^ 2 -
      aux_sym_4646 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
        (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) =
      (δ (aux_sym_6470 D b / (1 - aux_sym_165 D (b 2 / b 3) / lam D b)) -
        δ (aux_sym_6470 D b) / (1 - aux_sym_165 D (b 2 / b 3) / lam D b) -
        aux_sym_6470 D b * δ (aux_sym_165 D (b 2 / b 3) / lam D b) / (1 - aux_sym_165 D (b 2 / b 3) / lam D b) ^ 2) -
      (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3)) *
        (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - aux_sym_6470 D b / (1 - aux_sym_165 D (b 2 / b 3) / lam D b)) := by
    rw [h_step_11157, hyc, aux_sym_10464, hZ2]
    simp only [aux_sym_4646]
    rw [show aux_sym_165 D (b 1 / b 3) = lam D b from rfl, h_step_38058]
    generalize δ (aux_sym_6470 D b / (1 - aux_sym_165 D (b 2 / b 3) / lam D b)) = h_step_22680
    generalize δ (aux_sym_165 D (b 2 / b 3) / lam D b) = h_step_25934
    generalize D (aux_sym_165 D (b 2 / b 3) / lam D b) = h_step_46595
    generalize δ (b 1 / b 2) = aux_sym_8050
    generalize δ (b 1 / b 3) = h_step_5417
    generalize δ (b 2 / b 3) = h_step_24309
    generalize δ (b 0 / b 1) = aux_sym_7647
    generalize δ (aux_sym_6470 D b) = aux_sym_3391
    generalize aux_sym_364 D b c' = aux_sym_1100 at *
    generalize aux_sym_6470 D b = T at *
    generalize aux_sym_165 D (b 2 / b 3) / lam D b = aux_sym_1948 at *
    generalize lam D b = L at *
    field_simp
    ring
  rw [key]
  calc _ ≤ max (N _) (N _) := aux_le_lem_10276 N hN _ _
    _ ≤ N 2 * max (N (aux_sym_6470 D b)) (N (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
      rw [N.map_mul]; apply max_le
      · exact hE.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
      · exact mul_le_mul hε hZT (N.nonneg _) (N.nonneg _)

theorem aux_le_lem_9206 (x t θ : ℝ) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (h : x ^ 7 ≤ max (t ^ 7 * (θ ^ 2) ^ 4) ((θ ^ 2) ^ 7)) : x ≤ aux_sym_10288 t θ * θ := by
  have hr : (θ ^ (1 / 7 : ℝ)) ^ 7 = θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ]; norm_num
  have hr0 : 0 ≤ θ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hθ _
  have aux_sym_6640 : t * θ ^ (1 / 7 : ℝ) ≤ aux_sym_10288 t θ := le_trans (le_max_left _ _) (le_max_left _ _)
  have aux_sym_969 : θ ≤ aux_sym_10288 t θ := le_trans (le_max_right _ _) (le_max_left _ _)
  have aux_sym_6142 : 0 ≤ aux_sym_10288 t θ := le_trans hθ aux_sym_969
  refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (mul_nonneg aux_sym_6142 hθ) (le_trans h ?_)
  refine max_le ?_ ?_
  · calc t ^ 7 * (θ ^ 2) ^ 4 = (t * θ ^ (1 / 7 : ℝ) * θ) ^ 7 := by
          rw [mul_pow, mul_pow, hr]; ring
      _ ≤ (aux_sym_10288 t θ * θ) ^ 7 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ht hr0) hθ)
          (mul_le_mul_of_nonneg_right aux_sym_6640 hθ) 7
  · calc (θ ^ 2) ^ 7 = (θ * θ) ^ 7 := by ring
      _ ≤ (aux_sym_10288 t θ * θ) ^ 7 := pow_le_pow_left₀ (mul_nonneg hθ hθ)
          (mul_le_mul_of_nonneg_right aux_sym_969 hθ) 7

theorem aux_le_lem_1511 (a m T P Q : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1) (hm0 : 0 < m) (hm : m ≤ 1)
    (hT : 0 ≤ T) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : a * T ^ 7 ≤ max (P / m ^ 3) Q) :
    (a * m ^ 2) ^ 7 * T ^ 28 ≤ max P Q ^ 4 := by
  have h_step_54061 : 0 ≤ m := hm0.le
  have h_step_22780 : 0 ≤ a * T ^ 7 := mul_nonneg ha0 (pow_nonneg hT 7)
  have h1 : ∀ k : ℕ, a ^ 3 * m ^ k ≤ 1 := fun k =>
    (mul_le_mul (pow_le_one₀ ha0 ha) (pow_le_one₀ h_step_54061 hm) (pow_nonneg h_step_54061 _)
      zero_le_one).trans_eq (one_mul 1)
  rcases le_total (P / m ^ 3) Q with hc | hc
  · rw [max_eq_right hc] at h
    calc (a * m ^ 2) ^ 7 * T ^ 28 = (a * T ^ 7) ^ 4 * (a ^ 3 * m ^ 14) := by ring
      _ ≤ Q ^ 4 * 1 := mul_le_mul (pow_le_pow_left₀ h_step_22780 h 4) (h1 14) (by positivity)
          (by positivity)
      _ ≤ max P Q ^ 4 := by rw [mul_one]; exact pow_le_pow_left₀ hQ (le_max_right _ _) 4
  · rw [max_eq_left hc] at h
    have h' : a * T ^ 7 * m ^ 3 ≤ P := by
      have := mul_le_mul_of_nonneg_right h (pow_nonneg h_step_54061 3)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 3 hm0.ne')] at this
    calc (a * m ^ 2) ^ 7 * T ^ 28 = (a * T ^ 7 * m ^ 3) ^ 4 * (a ^ 3 * m ^ 2) := by ring
      _ ≤ P ^ 4 * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) h' 4) (h1 2)
          (by positivity) (by positivity)
      _ ≤ max P Q ^ 4 := by rw [mul_one]; exact pow_le_pow_left₀ hP (le_max_left _ _) 4

theorem sqrt_le_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (Θ : Γ) (hb : ∀ i, b i ≠ 0)
    (hb01 : b 0 + b 1 ≠ 0) (hl : lam D b ≠ 0) (h2 : w 2 < 1) (hΘ : Θ ≠ 0) (h_step_8675 : Θ < 1)
    (h_step_41701 : (2 : F) ≠ 0) (hs : w (b 0) ≤ w (b 1)) (h3 : w (b 3) = aux_sym_4 w b) (hH : AuxNs6656 D w δ b Θ)
    (h_step_13920 : aux_sym_9748 Θ = 0) :
    Real.sqrt (aux_decl_53 Θ) ^ 2 ≤ aux_decl_53 (w (b 1)) / aux_decl_53 (w (b 3)) ∧
    aux_decl_53 (w ((b 0 + b 1) / b 3)) ≤ aux_sym_10288 (aux_decl_53 (w 2)) (Real.sqrt (aux_decl_53 Θ)) * Real.sqrt (aux_decl_53 Θ) ∧
    wt w b * aux_decl_53 (w (aux_sym_6470 D b)) ≤ aux_sym_10288 (aux_decl_53 (w 2)) (Real.sqrt (aux_decl_53 Θ)) * Real.sqrt (aux_decl_53 Θ) ∧
    aux_decl_53 (w (b 0 / b 1)) ^ 2 * aux_decl_53 (w (aux_sym_8124 D δ b)) ^ 14 ≤ max (aux_decl_53 (w 2) ^ 7) (aux_decl_53 (w (b 0 / b 1)) ^ 2) ∧
    (aux_decl_53 (w (b 0)) = aux_decl_53 (w (b 1)) → aux_decl_53 (w (aux_sym_6470 D b)) < 1) ∧
    (aux_decl_53 (w (b 0 + b 1)) < aux_decl_53 (w (b 1)) →
      aux_decl_53 (w (aux_sym_4646 D δ (b 1 / b 3) ((b 0 + b 1) / b 3))) =
        aux_decl_53 (w 2) * Real.sqrt (aux_decl_53 Θ) * Real.sqrt (aux_decl_53 (w (b 1)) / aux_decl_53 (w (b 3)))) := by
  obtain ⟨hmul, aux_sym_2075, aux_sym_5406, hnn, hz, hmono, hlt, hmax, -, aux_sym_1338, -, -, -, hnA, -⟩ := valuation_derivation_iff_lem
  obtain ⟨H1, H2, aux_sym_5587, aux_sym_9345, aux_sym_7683⟩ := hH h3
  have hw : ∀ x : F, x ≠ 0 → 0 < aux_decl_53 (w x) := fun x hx =>
    lt_of_le_of_ne (hnn _) (fun h => ((Valuation.ne_zero_iff w).2 hx) ((hz _).1 h.symm))
  have h_step_25411 : aux_decl_53 1 = 1 := by simpa using aux_sym_5406 1 0
  have h_step_14812 : 0 < aux_decl_53 Θ := lt_of_le_of_ne (hnn _) (fun h => hΘ ((hz _).1 h.symm))
  have h_step_14488 : Real.sqrt (aux_decl_53 Θ) ^ 2 = aux_decl_53 Θ := Real.sq_sqrt (hnn _)
  have h_step_54337 : 0 ≤ Real.sqrt (aux_decl_53 Θ) := Real.sqrt_nonneg _
  have aux_sym_9449 : 0 ≤ aux_decl_53 (w 2) := hnn _
  have aux_sym_799 : aux_decl_53 (w 2) ≤ 1 := h_step_25411 ▸ hmono _ _ h2.le
  have h_step_3834 : aux_sym_9748 (1 : Γ) = 0 := by simp [aux_sym_9748]; rfl
  have h_step_36657 : aux_decl_53 Θ < 1 := by
    by_contra hc
    have h1 : (1 : Γ) ≤ Θ :=
      aux_sym_1338 1 Θ one_ne_zero hΘ (by rw [h_step_13920, h_step_3834]) (by rw [h_step_25411]; exact not_lt.1 hc)
    exact absurd (lt_of_le_of_lt h1 h_step_8675) (lt_irrefl _)
  have hA := hw _ (hb 0)
  have hB := hw _ (hb 1)
  have hC := hw _ (hb 3)
  have hAB : aux_decl_53 (w (b 0)) ≤ aux_decl_53 (w (b 1)) := hmono _ _ hs
  have hBC : aux_decl_53 (w (b 1)) ≤ aux_decl_53 (w (b 3)) := hmono _ _ (h3 ▸ (hnA F w b).2 1)
  have hm : aux_decl_53 (w (b 1 / b 3)) = aux_decl_53 (w (b 1)) / aux_decl_53 (w (b 3)) := by rw [map_div₀, aux_sym_2075]
  have aux_sym_4939 : aux_decl_53 Θ ≤ aux_decl_53 (w (b 1)) / aux_decl_53 (w (b 3)) := by rw [← hm]; exact hmono _ _ H1
  have hm0 : 0 < aux_decl_53 (w (b 1)) / aux_decl_53 (w (b 3)) := div_pos hB hC
  have hm1 : aux_decl_53 (w (b 1)) / aux_decl_53 (w (b 3)) ≤ 1 := (div_le_one hC).2 hBC
  have ha0 : 0 ≤ aux_decl_53 (w (b 0)) / aux_decl_53 (w (b 1)) := (div_pos hA hB).le
  have aux_sym_4153 : aux_decl_53 (w (b 0)) / aux_decl_53 (w (b 1)) ≤ 1 := (div_le_one hB).2 hAB
  have h_step_47023 := hmono _ _ aux_sym_5587
  simp only [map_mul, map_div₀, map_pow, hmul, aux_sym_2075, aux_sym_5406, hmax] at h_step_47023
  have aux_sym_4786 : 0 ≤ aux_decl_53 (w (aux_sym_6470 D b)) := hnn _
  refine ⟨by rw [h_step_14488]; exact aux_sym_4939, ?_, ?_, ?_, ?_, ?_⟩
  · have h_step_23324 := hmono _ _ H2
    simp only [hmul, aux_sym_5406, hmax] at h_step_23324
    rw [← h_step_14488] at h_step_23324
    exact aux_le_lem_9206 _ _ _ aux_sym_9449 h_step_54337 h_step_23324
  · have h_step_9448 : 0 ≤ wt w b :=
      div_nonneg (Real.rpow_nonneg (mul_nonneg (hnn _) (hnn _)) _)
        (Real.rpow_nonneg (hnn _) _)
    have h_step_26638 : wt w b ^ 4 =
        aux_decl_53 (w (b 0)) / aux_decl_53 (w (b 1)) * (aux_decl_53 (w (b 1)) / aux_decl_53 (w (b 3))) ^ 2 := by
      have e1 : ((aux_decl_53 (w (b 0)) * aux_decl_53 (w (b 1))) ^ (1 / 4 : ℝ)) ^ 4 =
          aux_decl_53 (w (b 0)) * aux_decl_53 (w (b 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (hnn _) (hnn _))]; norm_num
      have e2 : (aux_decl_53 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 2 = aux_decl_53 (w (b 3)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn _)]; norm_num
      have aux_sym_7858 : (aux_decl_53 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 4 = aux_decl_53 (w (b 3)) ^ 2 := by
        calc _ = ((aux_decl_53 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
          _ = _ := by rw [e2]
      unfold wt
      rw [← h3, div_pow, e1, aux_sym_7858]
      field_simp
    have key := aux_le_lem_1511 _ _ _ (aux_decl_53 (w 2) ^ 7 * (Real.sqrt (aux_decl_53 Θ) ^ 2) ^ 4)
      ((Real.sqrt (aux_decl_53 Θ) ^ 2) ^ 7) ha0 aux_sym_4153 hm0 hm1 aux_sym_4786 (by positivity) (by positivity)
      (by rw [h_step_14488]; exact h_step_47023)
    rw [← h_step_26638] at key
    apply aux_le_lem_9206 _ _ _ aux_sym_9449 h_step_54337
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (le_trans (by positivity) (le_max_right _ _)) ?_
    calc ((wt w b * aux_decl_53 (w (aux_sym_6470 D b))) ^ 7) ^ 4 = (wt w b ^ 4) ^ 7 * aux_decl_53 (w (aux_sym_6470 D b)) ^ 28 := by
          ring
      _ ≤ _ := key
  · have h_step_33838 := hmono _ _ aux_sym_9345
    simp only [map_mul, map_pow, hmul, aux_sym_5406, hmax] at h_step_33838
    exact h_step_33838
  · intro hAB'
    rw [hAB', div_self hB.ne', one_mul] at h_step_47023
    by_contra hc
    have h1 : 1 ≤ aux_decl_53 (w (aux_sym_6470 D b)) ^ 7 := one_le_pow₀ (not_lt.1 hc)
    have h_step_49251 : aux_decl_53 Θ ^ 3 ≤ (aux_decl_53 (w (b 1)) / aux_decl_53 (w (b 3))) ^ 3 := pow_le_pow_left₀ h_step_14812.le aux_sym_4939 3
    have hP : aux_decl_53 (w 2) ^ 7 * aux_decl_53 Θ ^ 4 / (aux_decl_53 (w (b 1)) / aux_decl_53 (w (b 3))) ^ 3 < 1 := by
      calc aux_decl_53 (w 2) ^ 7 * aux_decl_53 Θ ^ 4 / (aux_decl_53 (w (b 1)) / aux_decl_53 (w (b 3))) ^ 3
          ≤ aux_decl_53 (w 2) ^ 7 * aux_decl_53 Θ ^ 4 / aux_decl_53 Θ ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h_step_49251
        _ = aux_decl_53 (w 2) ^ 7 * aux_decl_53 Θ := by field_simp
        _ ≤ 1 * aux_decl_53 Θ := mul_le_mul_of_nonneg_right (pow_le_one₀ aux_sym_9449 aux_sym_799) h_step_14812.le
        _ < 1 := by rw [one_mul]; exact h_step_36657
    have hQ : aux_decl_53 Θ ^ 7 < 1 := pow_lt_one₀ h_step_14812.le h_step_36657 (by norm_num)
    exact absurd (h1.trans h_step_47023) (not_le.2 (max_lt hP hQ))
  · intro aux_sym_3145
    have hw01 := hlt _ _ aux_sym_3145
    simp only [hw01, ↓reduceIte] at aux_sym_7683
    have hC' := (sum_ne_zero_of_derivation_lem_2 D δ b 0 hb hl).2.2.2 hb01
    have h_step_14397 : aux_sym_4646 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) =
        -(2 * (b 1 * aux_sym_8883 D δ b / lam D b)) := by
      rw [hC']; field_simp
    have hX : aux_decl_53 (w (b 1 * aux_sym_8883 D δ b / lam D b)) =
        Real.sqrt (aux_decl_53 Θ) * Real.sqrt (aux_decl_53 (w (b 1)) / aux_decl_53 (w (b 3))) := by
      rw [← Real.sqrt_mul (hnn _), ← hm, ← hmul, ← aux_sym_7683, aux_sym_5406, Real.sqrt_sq (hnn _)]
    rw [h_step_14397, Valuation.map_neg, map_mul, hmul, hX, mul_assoc]

theorem aux_le_lem_3642 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (r : ℝ) (ha : N a ≤ r) (hb : N (b - a) ≤ r) : N b ≤ r := by
  have h := hN (b - a) a
  rw [sub_add_cancel] at h
  exact h.trans (max_le hb ha)

theorem aux_le_lem_3110 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (r : ℝ) (ha : N a ≤ r) (hb : N b ≤ r) : N (a + b) ≤ r :=
  (hN a b).trans (max_le ha hb)

theorem aux_le_lem_4180 (a b : ℝ) (ha : a ≤ 1) (aux_sym_989 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb aux_sym_989 zero_le_one).trans_eq (one_mul 1)

theorem aux_le_lem_9412 (t θ : ℝ) (aux_sym_799 : t < 1) (hθ : 0 < θ) (h_step_37396 : θ < 1) (aux_sym_9449 : 0 ≤ t) :
    0 < aux_sym_10288 t θ ∧ aux_sym_10288 t θ < 1 ∧ t ^ 2 ≤ aux_sym_10288 t θ ∧ θ ≤ aux_sym_10288 t θ ∧ θ < 1 ∧ 0 ≤ t := by
  have h7 : θ ^ (1 / 7 : ℝ) ≤ 1 := Real.rpow_le_one hθ.le h_step_37396.le (by norm_num)
  have h_step_48093 : 0 ≤ θ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hθ.le _
  refine ⟨lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _)), ?_,
    le_trans (by nlinarith) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_left _ _), h_step_37396,
    aux_sym_9449⟩
  unfold aux_sym_10288
  refine max_lt (max_lt ?_ h_step_37396) aux_sym_799
  nlinarith [mul_le_mul_of_nonneg_left h7 aux_sym_9449]

theorem eq_of_derivation_lem_408 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * aux_sym_8124 D δ b = aux_sym_4646 D δ (b 1 / b 3) (b 0 / b 1) / (b 0 / b 1) := by
  have hU : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have ha : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hD : D (b 1 / b 3) ≠ 0 := by
    intro h; apply hl; simp [lam, aux_sym_165, h]
  unfold aux_sym_8124 aux_sym_4775 symbol lam aux_sym_4646 aux_sym_165
  generalize b 0 / b 1 = a at *
  generalize b 1 / b 3 = U at *
  field_simp

theorem eq_of_derivation_lem_644 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) (hg : g ≠ 0) : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
  unfold aux_sym_165
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem aux_eq_lem_11244 {F : Type} (b : Fin 4 → F) : aux_sym_648 (aux_sym_648 b) = b := by
  funext i; fin_cases i <;> rfl

theorem aux_eq_lem_13243 {F : Type} (b : Fin 4 → F) :
    aux_sym_648 b 0 = b 2 ∧ aux_sym_648 b 1 = b 3 ∧ aux_sym_648 b 2 = b 0 ∧ aux_sym_648 b 3 = b 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem eq_of_derivation_lem_211 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) : lam D (aux_sym_648 b) = -lam D b := by
  have : aux_sym_648 b 1 / aux_sym_648 b 3 = (b 1 / b 3)⁻¹ := by
    simp only [aux_eq_lem_13243, inv_div]
  unfold lam
  rw [this, eq_of_derivation_lem_644 D _ (div_ne_zero (hb 1) (hb 3))]

theorem eq_of_valuation_lem_86 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_4 w b = max (w (b 0)) (max (w (b 1)) (max (w (b 2)) (w (b 3)))) := by
  rw [aux_sym_4, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert]

theorem eq_of_derivation_lem_565 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (U g : F) : aux_sym_4646 D δ U (-g) + aux_sym_4646 D δ U g = δ (-g) + δ g := by
  unfold aux_sym_4646; rw [map_neg]; ring

theorem eq_of_derivation_lem_545 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (U : F) : aux_sym_4646 D δ U (-1) = δ (-1) := by
  unfold aux_sym_4646; simp

theorem of_derivation_sum_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : auxDef_10858 N δ)
    (B : Fin 4 → F) (hs : ∑ i, B i = 0) (hB : ∀ i, B i ≠ 0) (hl : lam D B ≠ 0)
    (h2 : (2 : F) ≠ 0) (θ ω : ℝ) (aux_sym_799 : N 2 < 1) (hθ : 0 < θ) (h_step_21041 : θ < 1)
    (aux_sym_3145 : N (B 0) ≤ N (B 1)) (h13 : N (B 1) ≤ N (B 3)) (h23 : N (B 2) = N (B 3))
    (h_step_2164 : 0 ≤ ω) (hω : ω ^ 4 = N (B 0) / N (B 3) * (N (B 1) / N (B 3)))
    (g1 : θ ^ 2 ≤ N (B 1) / N (B 3))
    (g2 : N ((B 0 + B 1) / B 3) ≤ aux_sym_10288 (N 2) θ * θ)
    (aux_sym_8244 : ω * N (aux_sym_6470 D B) ≤ aux_sym_10288 (N 2) θ * θ)
    (aux_sym_10718 : N (B 0 / B 1) ^ 2 * N (aux_sym_8124 D δ B) ^ 14 ≤ max (N 2 ^ 7) (N (B 0 / B 1) ^ 2))
    (aux_sym_1654 : N (B 0) = N (B 1) → N (aux_sym_6470 D B) < 1)
    (hz : ω * N (aux_sym_364 D B (if N (B 0) < N (B 1) then 1 / 7 else 1)) ≤ aux_sym_10288 (N 2) θ * θ) :
    AuxNs6858 N D δ B ω 1 (N 2) θ (aux_sym_10288 (N 2) θ) ∧ AuxNs6858 N D δ (aux_sym_648 B) 1 ω (N 2) θ (aux_sym_10288 (N 2) θ) := by
  obtain ⟨aux_sym_6142, aux_sym_6640, aux_sym_7550, h_step_35715, h_step_37396, aux_sym_9449⟩ := aux_le_lem_9412 (N 2) θ aux_sym_799 hθ h_step_21041 (N.nonneg 2)
  set t := N 2 with ht
  set κ := aux_sym_10288 t θ with hκ
  obtain ⟨⟨aux_sym_6035, hδ1, h_step_31279⟩, hmul, aux_sym_1264, h_step_27764, hinv, -, -⟩ := ne_zero_of_derivation_lem_25 D N hN δ hδ
  have n0 : 0 < N (B 3) := N.pos (hB 3)
  have hB0 := hB 0
  have hB1 := hB 1
  have aux_sym_4104 := hB 2
  have aux_sym_8842 := hB 3
  have h_step_54128 : κ * θ < 1 := (mul_lt_mul'' aux_sym_6640 h_step_37396 aux_sym_6142.le hθ.le).trans_eq (one_mul 1)
  have h_step_31204 : κ * θ ≤ 1 := h_step_54128.le
  have h_step_36072 : 0 ≤ κ * θ := by positivity
  set x0 := N (B 0) / N (B 3) with h_step_6835
  set x1 := N (B 1) / N (B 3) with h_step_24964
  have hx0 : 0 ≤ x0 := by positivity
  have h_step_40697 : x0 ≤ x1 := div_le_div_of_nonneg_right aux_sym_3145 n0.le
  have hx1 : x1 ≤ 1 := (div_le_one n0).2 h13
  have h_step_16433 : x0 ≤ ω := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) h_step_2164 ?_
    rw [hω]
    have h3 : x0 ^ 3 ≤ x1 := (pow_le_of_le_one hx0 (h_step_40697.trans hx1) (by norm_num)).trans h_step_40697
    calc x0 ^ 4 = x0 * x0 ^ 3 := by ring
      _ ≤ x0 * x1 := mul_le_mul_of_nonneg_left h3 hx0
  have h_step_23077 : x0 ≤ ω ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (sq_nonneg ω) ?_
    rw [← pow_mul, hω]
    calc x0 ^ 2 = x0 * x0 := by ring
      _ ≤ x0 * x1 := mul_le_mul_of_nonneg_left h_step_40697 hx0
  have hα1 : N (B 0 / B 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ aux_sym_3145 (N.nonneg _)
  have h_step_5462 : N (B 0 / B 1) * N (aux_sym_8124 D δ B) ≤ 1 := by
    have h_step_24143 : (N (B 0 / B 1) * N (aux_sym_8124 D δ B)) ^ 14 ≤ 1 := by
      rw [mul_pow]
      calc N (B 0 / B 1) ^ 14 * N (aux_sym_8124 D δ B) ^ 14
          ≤ N (B 0 / B 1) ^ 2 * N (aux_sym_8124 D δ B) ^ 14 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (N.nonneg _) hα1 (by norm_num))
              (by positivity)
        _ ≤ _ := aux_sym_10718
        _ ≤ 1 := max_le (pow_le_one₀ aux_sym_9449 aux_sym_799.le) (pow_le_one₀ (N.nonneg _) hα1)
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 h_step_24143
  have hU : B 1 / B 3 ≠ 0 := div_ne_zero (hB 1) (hB 3)
  have ha : B 0 / B 1 ≠ 0 := div_ne_zero (hB 0) (hB 1)
  have aux_sym_6589 : B 2 / B 3 ≠ 0 := div_ne_zero (hB 2) (hB 3)
  have h_step_10684 : aux_sym_165 D (B 1 / B 3) = lam D B := rfl
  have h_step_36136 : D (B 1 / B 3) ≠ 0 := by intro h; apply hl; rw [← h_step_10684]; simp [aux_sym_165, h]
  have h_step_10460 : aux_sym_4646 D δ (B 1 / B 3) (B 1 / B 3) = 0 := h_step_27764 _ hU (by rwa [h_step_10684])
  have h_step_4807 : aux_sym_4646 D δ (B 1 / B 3) (B 0 / B 1) = B 0 / B 1 * (2 * aux_sym_8124 D δ B) := by
    rw [eq_of_derivation_lem_408 D δ B hB hl h2]; field_simp
  have h_step_34140 : N (B 2 / B 3) = 1 := by rw [map_div₀, h23, div_self n0.ne']
  have h_step_38269 : N (B 1 / B 3) = x1 := map_div₀ _ _ _
  have h_step_2520 : N (B 0 / B 3) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (aux_sym_3145.trans h13) n0.le
  have h_step_38299 : N ((B 0 + B 1) / B 3) ≤ 1 := g2.trans h_step_31204
  have hsum : B 0 + B 1 + B 2 + B 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hms : N (aux_sym_4646 D δ (B 1 / B 3) ((B 0 + B 1) / B 3)) ≤ t := by
    have hsU : (B 0 + B 1) / B 3 = B 0 / B 1 * (B 1 / B 3) + B 1 / B 3 := by
      field_simp
    have e1 := aux_sym_1264 (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) (B 1 / B 3)
    have e2 := hmul (B 1 / B 3) (B 0 / B 1) (B 1 / B 3)
    have key : aux_sym_4646 D δ (B 1 / B 3) ((B 0 + B 1) / B 3) =
        (aux_sym_4646 D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3) + B 1 / B 3) -
          aux_sym_4646 D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) - aux_sym_4646 D δ (B 1 / B 3) (B 1 / B 3)) +
        (aux_sym_4646 D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) -
          B 0 / B 1 * aux_sym_4646 D δ (B 1 / B 3) (B 1 / B 3) -
          B 1 / B 3 * aux_sym_4646 D δ (B 1 / B 3) (B 0 / B 1)) +
        B 1 / B 3 * aux_sym_4646 D δ (B 1 / B 3) (B 0 / B 1) := by
      rw [hsU]; linear_combination (1 + B 0 / B 1) * h_step_10460
    rw [key]
    have h_step_31543 : N (B 0 / B 1) * N (B 1 / B 3) ≤ 1 :=
      aux_le_lem_4180 _ _ hα1 (N.nonneg _) (h_step_38269 ▸ hx1)
    refine aux_le_lem_3110 N hN _ _ t (aux_le_lem_3110 N hN _ _ t ?_ ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right aux_sym_9449 (max_le ?_ (h_step_38269 ▸ hx1)))
      rw [map_mul]; exact h_step_31543
    · exact e2.trans (mul_le_of_le_one_right aux_sym_9449 h_step_31543)
    · rw [h_step_4807, map_mul, map_mul, map_mul]
      calc N (B 1 / B 3) * (N (B 0 / B 1) * (N 2 * N (aux_sym_8124 D δ B)))
          = t * (N (B 1 / B 3) * (N (B 0 / B 1) * N (aux_sym_8124 D δ B))) := by rw [← ht]; ring
        _ ≤ t * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ aux_sym_9449
          exact aux_le_lem_4180 _ _ (h_step_38269 ▸ hx1) (by positivity) h_step_5462
        _ = t := mul_one t
  have h_step_27897 : N (aux_sym_4646 D δ (B 1 / B 3) (B 2 / B 3)) ≤ t := by
    have hvs : B 2 / B 3 = -1 + -((B 0 + B 1) / B 3) := by
      have : B 2 = -(B 0 + B 1) - B 3 := by linear_combination hsum
      rw [this]; field_simp; ring
    rw [hvs]
    have e1 := aux_sym_1264 (B 1 / B 3) (-1) (-((B 0 + B 1) / B 3))
    have e2 := h_step_31279 ((B 0 + B 1) / B 3)
    have aux_sym_7858 := h_step_31279 1
    have hm1 : N (δ (-1)) ≤ t := by
      refine aux_le_lem_3642 N hN (δ (-1) + δ 1) _ t ?_ ?_
      · simpa using aux_sym_7858
      · rw [show δ (-1) - (δ (-1) + δ 1) = -δ 1 by ring, AbsoluteValue.map_neg]; exact hδ1
    have key : aux_sym_4646 D δ (B 1 / B 3) (-1 + -((B 0 + B 1) / B 3)) =
        (aux_sym_4646 D δ (B 1 / B 3) (-1 + -((B 0 + B 1) / B 3)) - aux_sym_4646 D δ (B 1 / B 3) (-1) -
          aux_sym_4646 D δ (B 1 / B 3) (-((B 0 + B 1) / B 3))) + δ (-1) +
        (δ (-((B 0 + B 1) / B 3)) + δ ((B 0 + B 1) / B 3)) -
        aux_sym_4646 D δ (B 1 / B 3) ((B 0 + B 1) / B 3) := by
      rw [← eq_of_derivation_lem_565 D δ (B 1 / B 3), eq_of_derivation_lem_545]; ring
    rw [key, sub_eq_add_neg]
    refine aux_le_lem_3110 N hN _ _ t
      (aux_le_lem_3110 N hN _ _ t (aux_le_lem_3110 N hN _ _ t ?_ hm1) ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right aux_sym_9449 (max_le (by simp) ?_))
      rw [AbsoluteValue.map_neg]; exact h_step_38299
    · exact e2.trans (mul_le_of_le_one_right aux_sym_9449 h_step_38299)
    · rw [AbsoluteValue.map_neg]; exact hms
  have h3 : N (3 : F) ≤ 1 := by
    have h := hN 1 2
    rw [show (1 : F) + 2 = 3 by norm_num, map_one] at h
    exact h.trans (max_le le_rfl aux_sym_799.le)
  have aux_sym_10106 : N (6 : F) ≤ t := by
    rw [show (6 : F) = 2 * 3 by norm_num, map_mul]
    exact mul_le_of_le_one_right aux_sym_9449 h3
  have h7 : 1 ≤ N (7 : F) := by
    have h := hN 7 (-6)
    rw [show (7 : F) + -6 = 1 by norm_num, map_one, AbsoluteValue.map_neg] at h
    rcases le_max_iff.1 h with h | h
    · exact h
    · linarith
  have h_step_40069 : N (6 / 7 : F) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (by linarith) (N.nonneg _)
  obtain ⟨aux_sym_9197, -, -, -⟩ := sum_ne_zero_of_derivation_lem_2 D δ B 1 hB hl
  obtain ⟨h_step_8761, h_step_49930⟩ := aux_sym_9197 hs
  have h_step_8167 : ∀ r, x0 * N (aux_sym_6470 D B) ≤ r → N ((B 0 + B 1) / B 3) ≤ r →
      N (aux_sym_6470 D (aux_sym_648 B)) ≤ r := by
    intro r h1 h2'
    rw [h_step_8761, add_div]
    refine aux_le_lem_3110 N hN _ _ r ?_ ?_
    · rw [mul_div_right_comm, map_mul, map_div₀, h23]; exact h1
    · calc N ((B 0 + B 1) / B 2) = N ((B 0 + B 1) / B 3) := by rw [map_div₀, map_div₀, h23]
        _ ≤ r := h2'
  have h_step_22742 : N (aux_sym_6470 D (aux_sym_648 B)) ≤ κ * θ :=
    h_step_8167 _ ((mul_le_mul_of_nonneg_right h_step_16433 (N.nonneg _)).trans aux_sym_8244) g2
  have h_step_46097 : N (aux_sym_6470 D (aux_sym_648 B)) < 1 := lt_of_le_of_lt h_step_22742 h_step_54128
  have h_step_45268 : lam D (aux_sym_648 B) ≠ 0 := by
    rw [eq_of_derivation_lem_211 D B hB]; exact neg_ne_zero.2 hl
  have hBc : ∀ i, aux_sym_648 B i ≠ 0 := by
    intro i; fin_cases i
    exacts [hB 2, hB 3, hB 0, hB 1]
  refine ⟨⟨hl, aux_sym_8244, hz, ?_, ?_⟩, ⟨h_step_45268, ?_, ?_, ?_, ?_⟩⟩
  · intro heq
    refine ⟨aux_sym_1654 heq, ?_⟩
    have h_step_55367 : N (B 0 / B 1) = 1 := by rw [map_div₀, heq, div_self (N.pos hB1).ne']
    rw [h_step_55367, one_mul] at h_step_5462
    rw [map_mul]; exact mul_le_of_le_one_right aux_sym_9449 h_step_5462
  · intro _
    refine ⟨?_, ?_⟩
    · rw [map_div₀, h_step_34140, div_one]; exact h_step_27897
    · exact aux_sym_8244.trans (mul_le_mul_of_nonneg_left h_step_37396.le aux_sym_6142.le)
  · rw [one_mul]; exact h_step_22742
  · have hif : (if N (aux_sym_648 B 0) < N (aux_sym_648 B 1) then (1 / 7 : F) else 1) = 1 :=
      (ite_eq_right_of_eq_false _ _
        (eq_false (by show ¬ N (B 2) < N (B 3); rw [h23]; exact lt_irrefl _)))
    rw [hif, h_step_49930, one_mul, map_mul, AbsoluteValue.map_neg, map_div₀, h23]
    by_cases hlt : N (B 0) < N (B 1)
    · rw [(ite_eq_left_of_eq_true _ _ (eq_true hlt))] at hz
      have h_step_21577 : (7 : F) ≠ 0 := fun h => by rw [h, map_zero] at h7; linarith
      have h_step_16774 : (1 / 7 : F) + 6 / 7 = 1 := by
        rw [← add_div, div_eq_one_iff_eq h_step_21577]; norm_num
      have aux_sym_10234 : aux_sym_364 D B 1 = aux_sym_364 D B (1 / 7) + 6 / 7 * aux_sym_6470 D B ^ 2 := by
        unfold aux_sym_364; linear_combination (-(aux_sym_6470 D B ^ 2)) * h_step_16774
      rw [aux_sym_10234]
      calc x0 * N (aux_sym_364 D B (1 / 7) + 6 / 7 * aux_sym_6470 D B ^ 2)
          ≤ x0 * max (N (aux_sym_364 D B (1 / 7))) (N (6 / 7 * aux_sym_6470 D B ^ 2)) :=
            mul_le_mul_of_nonneg_left (hN _ _) hx0
        _ = max (x0 * N (aux_sym_364 D B (1 / 7))) (x0 * N (6 / 7 * aux_sym_6470 D B ^ 2)) :=
            mul_max_of_nonneg _ _ hx0
        _ ≤ κ * θ := by
          refine max_le ((mul_le_mul_of_nonneg_right h_step_16433 (N.nonneg _)).trans hz) ?_
          rw [map_mul, map_pow]
          calc x0 * (N (6 / 7 : F) * N (aux_sym_6470 D B) ^ 2) ≤ ω ^ 2 * (1 * N (aux_sym_6470 D B) ^ 2) :=
                mul_le_mul h_step_23077 (mul_le_mul_of_nonneg_right h_step_40069 (by positivity))
                  (by positivity) (by positivity)
            _ = (ω * N (aux_sym_6470 D B)) ^ 2 := by ring
            _ ≤ (κ * θ) ^ 2 := pow_le_pow_left₀ (by positivity) aux_sym_8244 2
            _ ≤ κ * θ := pow_le_of_le_one h_step_36072 h_step_31204 two_ne_zero
    · rw [(ite_eq_right_of_eq_false _ _ (eq_false hlt))] at hz
      exact (mul_le_mul_of_nonneg_right h_step_16433 (N.nonneg _)).trans hz
  · intro _
    refine ⟨h_step_46097, ?_⟩
    have hj := eq_of_derivation_lem_408 D δ (aux_sym_648 B) hBc h_step_45268 h2
    simp only [aux_eq_lem_13243] at hj
    rw [hj, map_div₀, h_step_34140, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
    have e := hinv (B 1 / B 3) (B 2 / B 3) hU (by rwa [h_step_10684])
    have h_step_38058 : D (B 2 / B 3) / aux_sym_165 D (B 1 / B 3) = -(B 2 / B 3 * aux_sym_6470 D (aux_sym_648 B)) := by
      simp only [aux_sym_6470, aux_eq_lem_13243, eq_of_derivation_lem_211 D B hB]
      rw [h_step_10684]; unfold aux_sym_165; field_simp
    rw [h_step_38058, AbsoluteValue.map_neg, map_mul, h_step_34140, one_mul] at e
    exact aux_le_lem_3642 N hN _ _ t h_step_27897 (e.trans (mul_le_of_le_one_right aux_sym_9449 h_step_46097.le))
  · intro heq
    have heq' : N (B 0) = N (B 1) := heq
    have h_step_55367 : N (B 0 / B 1) = 1 := by rw [map_div₀, heq', div_self (N.pos hB1).ne']
    simp only [aux_eq_lem_13243]
    refine ⟨?_, ?_⟩
    · rw [map_div₀, h_step_55367, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
      have e := hinv (B 1 / B 3) (B 0 / B 1) hU (by rwa [h_step_10684])
      have h_step_47264 : D (B 0 / B 1) / aux_sym_165 D (B 1 / B 3) = B 0 / B 1 * aux_sym_6470 D B := by
        rw [h_step_10684]; simp only [aux_sym_6470]; unfold aux_sym_165; field_simp
      rw [h_step_47264, map_mul, h_step_55367, one_mul] at e
      have hm : N (aux_sym_4646 D δ (B 1 / B 3) (B 0 / B 1)) ≤ t := by
        rw [h_step_4807, map_mul, map_mul, h_step_55367, one_mul]
        rw [h_step_55367, one_mul] at h_step_5462
        exact mul_le_of_le_one_right aux_sym_9449 h_step_5462
      exact aux_le_lem_3642 N hN _ _ t hm (e.trans (mul_le_of_le_one_right aux_sym_9449 (aux_sym_1654 heq').le))
    · rw [one_mul]
      have hx : x0 = x1 := by rw [h_step_6835, h_step_24964, heq']
      have h_step_17356 : ω ^ 2 = x1 := by
        have h4 : (ω ^ 2) ^ 2 = x1 ^ 2 := by rw [← pow_mul, hω, hx]; ring
        exact (pow_left_inj₀ (sq_nonneg ω) (by positivity) two_ne_zero).1 h4
      have h_step_32720 : θ ≤ ω := le_of_pow_le_pow_left₀ two_ne_zero h_step_2164 (by rw [h_step_17356]; exact g1)
      refine h_step_8167 _ ?_ (g2.trans (mul_le_mul_of_nonneg_left h_step_32720 aux_sym_6142.le))
      calc x0 * N (aux_sym_6470 D B) ≤ ω ^ 2 * N (aux_sym_6470 D B) := mul_le_mul_of_nonneg_right h_step_23077 (N.nonneg _)
        _ = ω * (ω * N (aux_sym_6470 D B)) := by ring
        _ ≤ ω * (κ * θ) := mul_le_mul_of_nonneg_left aux_sym_8244 h_step_2164
        _ ≤ κ * ω := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h_step_2164 h_step_37396.le) aux_sym_6142.le

theorem aux_eq_lem_9612 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (m : ℝ) (hab : N a ≤ N b) (hs : N (a + b) < m) (hb : N b = m) : N a = N b := by
  by_contra h
  have h' := IsNonarchimedean.add_eq_max_of_ne (fun x => AbsoluteValue.map_neg N x) hN h
  rw [max_eq_right hab, hb] at h'
  linarith

theorem le_of_valuation_lem_275 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ((aux_sym_9590 w u 0 = u 0 ∧ aux_sym_9590 w u 1 = u 1) ∨ (aux_sym_9590 w u 0 = u 1 ∧ aux_sym_9590 w u 1 = u 0)) ∧
    ((aux_sym_9590 w u 2 = u 2 ∧ aux_sym_9590 w u 3 = u 3) ∨ (aux_sym_9590 w u 2 = u 3 ∧ aux_sym_9590 w u 3 = u 2)) ∧
    w (aux_sym_9590 w u 0) ≤ w (aux_sym_9590 w u 1) ∧ w (aux_sym_9590 w u 2) ≤ w (aux_sym_9590 w u 3) := by
  unfold aux_sym_9590
  split_ifs <;> simp [Equiv.swap_apply_def] <;> simp_all [le_of_lt]

theorem le_of_valuation_lem_192 {F : Type} [Field F] (w : Valuation F Γ) (N : AbsoluteValue F ℝ)
    (h_step_12667 : ∀ g, N g = aux_decl_53 (w g)) (T : Fin 4 → F) (hT : ∀ i, T i ≠ 0)
    (hn : aux_decl_53 (aux_sym_4 w T) = N (T 3)) (hn' : aux_decl_53 (aux_sym_4 w (aux_sym_648 T)) = N (T 3))
    (h23 : N (T 2) = N (T 3)) :
    0 ≤ wt w T ∧ wt w T ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3)) ∧
      wt w (aux_sym_648 T) = 1 := by
  have n0 : 0 < N (T 3) := N.pos (hT 3)
  unfold wt
  rw [hn, hn']
  simp only [← h_step_12667, aux_eq_lem_13243, h23]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (N (T 3) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul n0.le]
    norm_num
    field_simp
  · rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul n0.le,
      div_eq_one_iff_eq (Real.rpow_pos_of_pos n0 _).ne']
    norm_num

theorem le_of_derivation_lem_116 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (T : Fin 4 → F) (hT : ∀ i, T i ≠ 0) (t θ κ ω : ℝ) (aux_sym_9449 : 0 ≤ t)
    (hθ : 0 ≤ θ) (h_step_7082 : t ≤ κ)
    (hω : ω ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3))) (h23 : N (T 2) = N (T 3)) (c : F)
    (hz : N (T 0 * T 1 * T 3 * aux_sym_364 D T c ^ 4 / T 2 ^ 3) ≤ t ^ 4 * θ ^ 4) :
    ω * N (aux_sym_364 D T c) ≤ κ * θ := by
  have n0 : N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  have h4 : (ω * N (aux_sym_364 D T c)) ^ 4 ≤ (t * θ) ^ 4 := by
    have e : (ω * N (aux_sym_364 D T c)) ^ 4 = N (T 0 * T 1 * T 3 * aux_sym_364 D T c ^ 4 / T 2 ^ 3) := by
      rw [mul_pow, hω]
      simp only [map_div₀, map_mul, map_pow, h23]
      field_simp
    rw [e]
    calc _ ≤ t ^ 4 * θ ^ 4 := hz
      _ = _ := by ring
  have h := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) h4
  exact h.trans (mul_le_mul_of_nonneg_right h_step_7082 hθ)

theorem le_of_derivation_sum_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (N : AbsoluteValue F ℝ) (T : Fin 4 → F)
    (hT : ∀ i, T i ≠ 0) (hs : ∑ i, T i = 0) (hl : lam D T ≠ 0) (t θ κ ω : ℝ) (aux_sym_9449 : 0 ≤ t)
    (hθ : 0 ≤ θ) (h_step_7082 : t ≤ κ)
    (hω : ω ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3))) (h23 : N (T 2) = N (T 3))
    (h_step_2177 : N (T 0) = N (T 1))
    (hz : N (aux_sym_648 T 0 * aux_sym_648 T 1 * aux_sym_648 T 3 *
      aux_sym_364 D (aux_sym_648 T) (if N (aux_sym_648 T 0) < N (aux_sym_648 T 1) then 1 / 7 else 1) ^ 4 /
        aux_sym_648 T 2 ^ 3) ≤ t ^ 4 * θ ^ 4) :
    ω * N (aux_sym_364 D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤ κ * θ := by
  have aux_sym_4786 : N (T 0) ≠ 0 := (N.pos (hT 0)).ne'
  have aux_sym_9278 : N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [h_step_2177]; exact lt_irrefl _)))]
  simp only [aux_eq_lem_13243] at hz
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [h23]; exact lt_irrefl _)))] at hz
  obtain ⟨aux_sym_9197, -, -, -⟩ := sum_ne_zero_of_derivation_lem_2 D δ T 1 hT hl
  rw [(aux_sym_9197 hs).2] at hz
  refine le_of_derivation_lem_116 D N T hT t θ κ ω aux_sym_9449 hθ h_step_7082 hω h23 1 (le_of_eq_of_le ?_ hz)
  simp only [map_div₀, map_mul, map_pow, AbsoluteValue.map_neg, h23, ← h_step_2177]
  field_simp

theorem aux_ne_zero_lem_864 (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
  rwa [map_ofNat] at h

theorem aux_lt_lem_610 (Θ : Γ) (hΘ : Θ ≠ 0) (h_step_13920 : aux_sym_9748 Θ = 0) (h1 : Θ < 1) : aux_decl_53 Θ < 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, aux_sym_1338, -, -, -, -, -⟩ := valuation_derivation_iff_lem
  have h_step_3834 : aux_sym_9748 (1 : Γ) = 0 := by simp [aux_sym_9748]; rfl
  by_contra hc
  have h_step_48525 : (1 : Γ) ≤ Θ :=
    aux_sym_1338 1 Θ one_ne_zero hΘ (by rw [h_step_13920, h_step_3834]) (by rw [aux_eq_lem_508]; exact not_lt.1 hc)
  exact absurd (lt_of_le_of_lt h_step_48525 h1) (lt_irrefl _)

theorem sqrt_le_of_derivation_lem (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (L Θ : Γ)
    (hN : aux_sym_5167.AuxNs1603.auxDef_8484 u S L Θ) (aux_sym_5944 : aux_sym_5167.AuxNs1603.auxDef_7717 u S Θ) :
    aux_decl_53 (S.aux_sym_6643 2) < 1 ∧ 0 < Real.sqrt (aux_decl_53 Θ) ∧ (Real.sqrt (aux_decl_53 Θ) < 1 ∧ 0 < aux_decl_53 (S.aux_sym_6643 2)) ∧
    aux_sym_10288 (aux_decl_53 (S.aux_sym_6643 2)) (Real.sqrt (aux_decl_53 Θ)) < 1 ∧
    ∀ b ∈ [aux_sym_9590 S.aux_sym_6643 u, aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u)],
      aux_decl_53 (S.aux_sym_6643 (b 0)) ≤ aux_decl_53 (S.aux_sym_6643 (b 1)) ∧ aux_decl_53 (S.aux_sym_6643 (b 2)) ≤ aux_decl_53 (S.aux_sym_6643 (b 3)) ∧
      AuxNs6858 (fun g => aux_decl_53 (S.aux_sym_6643 g)) D S.δ0 b (wt S.aux_sym_6643 b) (wt S.aux_sym_6643 (aux_sym_648 b)) (aux_decl_53 (S.aux_sym_6643 2))
        (Real.sqrt (aux_decl_53 Θ)) (aux_sym_10288 (aux_decl_53 (S.aux_sym_6643 2)) (Real.sqrt (aux_decl_53 Θ))) := by
  obtain ⟨h_step_40150, -, h_step_18765, h_step_45645, h_step_2993, hmono, -, h_step_12729, -, h_step_23839, -, h_step_54857, h_step_15936, h_step_41593, -⟩ :=
    valuation_derivation_iff_lem
  obtain ⟨N, h_step_55367, h_step_12667⟩ := h_step_54857 F S.aux_sym_6643
  have h_step_55675 : (fun g => aux_decl_53 (S.aux_sym_6643 g)) = ⇑N := funext fun g => (h_step_12667 g).symm
  have hδ : auxDef_10858 N S.δ0 := by have h := h_step_15936 F S.aux_sym_6643 S.δ0 S.aux_sym_1668; rwa [h_step_55675] at h
  have hle : ∀ g h : F, S.aux_sym_6643 g ≤ S.aux_sym_6643 h ↔ N g ≤ N h := by
    intro g h
    refine ⟨fun hgh => by rw [h_step_12667, h_step_12667]; exact hmono _ _ hgh, fun hgh => ?_⟩
    by_cases hg : g = 0
    · rw [hg, map_zero]; simp
    by_cases hh : h = 0
    · rw [hh, map_zero] at hgh; exact absurd (N.pos hg) (not_lt.2 hgh)
    exact h_step_23839 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.aux_sym_4058, S.aux_sym_4058]) (by rw [← h_step_12667, ← h_step_12667]; exact hgh)
  have hlt : ∀ g h : F, S.aux_sym_6643 g < S.aux_sym_6643 h ↔ N g < N h := by
    intro g h; rw [← not_le, ← not_le, hle]
  have heqv : ∀ g h : F, S.aux_sym_6643 g = S.aux_sym_6643 h ↔ N g = N h := by
    intro g h; rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
  have h_step_41736 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  obtain ⟨h_step_14704, -, h_step_23845, h_step_28879, h_step_8675, h_step_17529, -⟩ := hN
  obtain ⟨aux_sym_6910, h_step_42270, h_step_9969, h_step_30539⟩ := h_step_17529
  have aux_sym_799 : N 2 < 1 := by
    by_contra h
    have h' := (hle 1 2).2 (by rw [map_one]; exact not_lt.1 h)
    rw [map_one] at h'
    exact absurd h_step_41736 (not_lt.2 h')
  have h_step_54978 : 0 < aux_decl_53 Θ := lt_of_le_of_ne (h_step_45645 Θ) (fun h => h_step_23845 ((h_step_2993 Θ).1 h.symm))
  have hθ : 0 < Real.sqrt (aux_decl_53 Θ) := Real.sqrt_pos.2 h_step_54978
  have h_step_33779 : Real.sqrt (aux_decl_53 Θ) ^ 2 = aux_decl_53 Θ := Real.sq_sqrt (h_step_45645 Θ)
  have h_step_21041 : Real.sqrt (aux_decl_53 Θ) < 1 :=
    (Real.sqrt_lt_sqrt (h_step_45645 Θ) (aux_lt_lem_610 Θ h_step_23845 h_step_28879 h_step_8675)).trans_eq Real.sqrt_one
  set θ := Real.sqrt (aux_decl_53 Θ) with h_step_44774
  obtain ⟨aux_sym_6142, aux_sym_6640, aux_sym_7550, h_step_35715, h_step_37396, aux_sym_9449⟩ := aux_le_lem_9412 (N 2) θ aux_sym_799 hθ h_step_21041 (N.nonneg 2)
  have h_step_7082 : N 2 ≤ aux_sym_10288 (N 2) θ := le_max_right _ _
  have h_step_15702 : (2 : F) ≠ 0 := aux_ne_zero_lem_864 K F
  simp only [← h_step_12667]
  refine ⟨aux_sym_799, hθ, ⟨h_step_21041, N.pos h_step_15702⟩, aux_sym_6640, ?_⟩
  obtain ⟨h_step_49132, h_step_10407, h_step_50702, h_step_4619⟩ := le_of_valuation_lem_275 S.aux_sym_6643 u
  set B := aux_sym_9590 S.aux_sym_6643 u with h_step_14542
  have h_step_22470 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← hu.eq, Fin.sum_univ_four]
  have h_step_3820 : ∀ i, B i ≠ 0 := fun i => hu.ne _
  have h_step_16480 : B 0 + B 1 = u 0 + u 1 := by
    rcases h_step_49132 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have h_step_41275 : B 2 + B 3 = u 2 + u 3 := by
    rcases h_step_10407 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have h_step_41395 : ∑ i, B i = 0 := by
    rw [Fin.sum_univ_four]; linear_combination h_step_16480 + h_step_41275 + h_step_22470
  have h_step_8086 : B 0 + B 1 ≠ 0 := h_step_16480 ▸ hu.off 0 1 (by decide)
  have h_step_32717 : B 2 + B 3 ≠ 0 := h_step_41275 ▸ hu.off 2 3 (by decide)
  have h_step_9454 : aux_sym_4 S.aux_sym_6643 B = aux_sym_4 S.aux_sym_6643 u := by
    rw [eq_of_valuation_lem_86, eq_of_valuation_lem_86]
    rcases h_step_49132 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h_step_10407 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
      rw [h0, h1, h2, h3] <;> ac_rfl
  have h_step_28801 : aux_sym_4 S.aux_sym_6643 (aux_sym_648 B) = aux_sym_4 S.aux_sym_6643 B := by
    rw [eq_of_valuation_lem_86, eq_of_valuation_lem_86]; simp only [aux_eq_lem_13243]; ac_rfl
  obtain ⟨⟨k, hk⟩, -⟩ := h_step_41593 F S.aux_sym_6643 u
  have h_step_29803 : aux_decl_53 (aux_sym_4 S.aux_sym_6643 u) = N (u k) := by rw [hk, ← h_step_12667]
  have aux_sym_6184 : ∀ j, N (B j) ≤ N (u k) := fun j =>
    (hle _ _).1 (by rw [← hk, ← h_step_9454]; exact (h_step_41593 F S.aux_sym_6643 B).2 j)
  have h_step_23173 : N (B 0 + B 1) < N (u k) := by
    rw [h_step_16480]; exact (hlt _ _).1 (hk ▸ h_step_42270)
  have h_step_13929 : N (B 2 + B 3) < N (u k) := by
    rw [h_step_41275, show u 2 + u 3 = -(u 0 + u 1) by linear_combination h_step_22470,
      AbsoluteValue.map_neg, ← h_step_16480]
    exact h_step_23173
  have h_step_48798 : N (B 0) ≤ N (B 1) := (hle _ _).1 h_step_50702
  have h_step_14646 : N (B 2) ≤ N (B 3) := (hle _ _).1 h_step_4619
  have h_step_50404 : lam D B ≠ 0 := fun h => h_step_14704 (by rw [← aux_sym_6910, h, map_zero])
  obtain ⟨h_step_1054, -⟩ := aux_sym_5944
  have h_step_28710 : aux_decl_53 (aux_sym_5578 D S.aux_sym_6643 u) ≤ N 2 ^ 4 * θ ^ 4 := by
    have h := hmono _ _ h_step_1054
    rw [h_step_40150, h_step_18765, h_step_18765, ← h_step_12667, ← h_step_33779] at h
    refine h.trans (le_of_eq ?_)
    ring
  unfold aux_sym_5578 at h_step_28710
  have h_step_9677 : N (u k) = max (N (B 0)) (max (N (B 1)) (max (N (B 2)) (N (B 3)))) := by
    rw [← h_step_29803, ← h_step_9454, eq_of_valuation_lem_86, h_step_12729, h_step_12729, h_step_12729, ← h_step_12667, ← h_step_12667, ← h_step_12667, ← h_step_12667]
  have h_step_15623 : lam D (aux_sym_648 B) ≠ 0 := by
    rw [eq_of_derivation_lem_211 D B h_step_3820]; exact neg_ne_zero.2 h_step_50404
  have h_step_24846 : ∀ i, aux_sym_648 B i ≠ 0 := by
    intro i; fin_cases i
    exacts [h_step_3820 2, h_step_3820 3, h_step_3820 0, h_step_3820 1]
  have h_step_22944 : ∑ i, aux_sym_648 B i = 0 := by
    rw [Fin.sum_univ_four] at h_step_41395 ⊢
    simp only [aux_eq_lem_13243]
    linear_combination h_step_41395
  have hmem : ∀ b, b ∈ [B, aux_sym_648 B] → b = B ∨ b = aux_sym_648 B := by
    intro b hb; simpa using hb
  by_cases hc : N (B 3) = N (u k)
  ·
    have h23 : N (B 2) = N (B 3) := aux_eq_lem_9612 N h_step_55367 (B 2) (B 3) _ h_step_14646 h_step_13929 hc
    have h_step_45294 : S.aux_sym_6643 (u 2) = S.aux_sym_6643 (u 3) := by
      rw [heqv]
      rcases h_step_10407 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [← h2, ← h3]; exact h23
      · rw [← h2, ← h3]; exact h23.symm
    rw [(ite_eq_left_of_eq_true _ _ (eq_true h_step_45294))] at h_step_28710
    have hn : aux_decl_53 (aux_sym_4 S.aux_sym_6643 B) = N (B 3) := by rw [h_step_9454, h_step_29803, hc]
    have hn' : aux_decl_53 (aux_sym_4 S.aux_sym_6643 (aux_sym_648 B)) = N (B 3) := by rw [h_step_28801, hn]
    obtain ⟨h_step_2164, hω, hwc⟩ := le_of_valuation_lem_192 S.aux_sym_6643 N h_step_12667 B h_step_3820 hn hn' h23
    have hz := le_of_derivation_lem_116 D N B h_step_3820 (N 2) θ _ _ aux_sym_9449 hθ.le h_step_7082 hω h23 _
      (by unfold aux_sym_6603 at h_step_28710; simp only [← h_step_12667, hlt] at h_step_28710; exact h_step_28710)
    have h3 : S.aux_sym_6643 (B 3) = aux_sym_4 S.aux_sym_6643 B :=
      le_antisymm ((h_step_41593 F S.aux_sym_6643 B).2 3) (by rw [h_step_9454, hk]; exact (hle _ _).2 hc.ge)
    obtain ⟨g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, -⟩ :=
      sqrt_le_of_valuation_derivation_lem D S.aux_sym_6643 S.δ0 B Θ h_step_3820 h_step_8086 h_step_50404 h_step_41736 h_step_23845 h_step_8675 h_step_15702 h_step_50702 h3 h_step_9969 h_step_28879
    simp only [← h_step_12667] at g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654
    have h_step_20283 := of_derivation_sum_lem D N h_step_55367 S.δ0 hδ B h_step_41395 h_step_3820 h_step_50404 h_step_15702 θ (wt S.aux_sym_6643 B) aux_sym_799 hθ h_step_21041
      h_step_48798 (hc ▸ aux_sym_6184 1) h23 h_step_2164 hω g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654 hz
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨h_step_48798, h_step_14646, by rw [hwc]; exact h_step_20283.1⟩
    · exact ⟨h_step_14646, h_step_48798, by rw [aux_eq_lem_11244, hwc]; exact h_step_20283.2⟩
  ·
    have h_step_45475 : N (B 1) = N (u k) := by
      have aux_sym_3668 : N (u k) = max (N (B 1)) (N (B 3)) := by
        rw [h_step_9677, max_eq_right h_step_14646, max_eq_right (le_max_of_le_left h_step_48798)]
      rcases max_choice (N (B 1)) (N (B 3)) with h | h
      · rw [aux_sym_3668, h]
      · exact absurd (aux_sym_3668.trans h).symm hc
    have aux_sym_3145 : N (B 0) = N (B 1) := aux_eq_lem_9612 N h_step_55367 (B 0) (B 1) _ h_step_48798 h_step_23173 h_step_45475
    set T := aux_sym_648 B with h_step_23456
    have h_step_41822 : N (T 2) = N (T 3) := aux_sym_3145
    have hn : aux_decl_53 (aux_sym_4 S.aux_sym_6643 T) = N (T 3) := by rw [h_step_28801, h_step_9454, h_step_29803]; exact h_step_45475.symm
    have hn' : aux_decl_53 (aux_sym_4 S.aux_sym_6643 (aux_sym_648 T)) = N (T 3) := by
      rw [aux_eq_lem_11244, h_step_9454, h_step_29803]; exact h_step_45475.symm
    obtain ⟨h_step_2164, hω, hwc⟩ := le_of_valuation_lem_192 S.aux_sym_6643 N h_step_12667 T h_step_24846 hn hn' h_step_41822
    rw [aux_eq_lem_11244] at hwc
    have hz : wt S.aux_sym_6643 T * N (aux_sym_364 D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤
        aux_sym_10288 (N 2) θ * θ := by
      by_cases h_step_45294 : S.aux_sym_6643 (u 2) = S.aux_sym_6643 (u 3)
      · rw [(ite_eq_left_of_eq_true _ _ (eq_true h_step_45294))] at h_step_28710
        have h_step_2177 : N (T 0) = N (T 1) := by
          show N (B 2) = N (B 3)
          rw [heqv] at h_step_45294
          rcases h_step_10407 with ⟨h2, h3⟩ | ⟨h2, h3⟩
          · rw [h2, h3]; exact h_step_45294
          · rw [h2, h3]; exact h_step_45294.symm
        have e : aux_sym_9590 S.aux_sym_6643 u = aux_sym_648 T := (aux_eq_lem_11244 B).symm
        rw [e] at h_step_28710
        unfold aux_sym_6603 at h_step_28710
        simp only [← h_step_12667, hlt] at h_step_28710
        exact le_of_derivation_sum_lem D S.δ0 N T h_step_24846 h_step_22944 h_step_15623 (N 2) θ _ _ aux_sym_9449 hθ.le h_step_7082 hω
          h_step_41822 h_step_2177 h_step_28710
      · rw [(ite_eq_right_of_eq_false _ _ (eq_false h_step_45294))] at h_step_28710
        unfold aux_sym_6603 at h_step_28710
        simp only [← h_step_12667, hlt] at h_step_28710
        exact le_of_derivation_lem_116 D N T h_step_24846 (N 2) θ _ _ aux_sym_9449 hθ.le h_step_7082 hω h_step_41822 _ h_step_28710
    have h3 : S.aux_sym_6643 (T 3) = aux_sym_4 S.aux_sym_6643 T :=
      le_antisymm ((h_step_41593 F S.aux_sym_6643 T).2 3)
        (by rw [h_step_28801, h_step_9454, hk]; exact (hle _ _).2 h_step_45475.ge)
    obtain ⟨g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, -⟩ :=
      sqrt_le_of_valuation_derivation_lem D S.aux_sym_6643 S.δ0 T Θ h_step_24846 h_step_32717 h_step_15623 h_step_41736 h_step_23845 h_step_8675 h_step_15702 h_step_4619 h3 h_step_30539 h_step_28879
    simp only [← h_step_12667] at g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654
    have h_step_20283 := of_derivation_sum_lem D N h_step_55367 S.δ0 hδ T h_step_22944 h_step_24846 h_step_15623 h_step_15702 θ (wt S.aux_sym_6643 T) aux_sym_799 hθ
      h_step_21041 h_step_14646 ((aux_sym_6184 3).trans h_step_45475.ge) h_step_41822 h_step_2164 hω g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654 hz
    rw [aux_eq_lem_11244] at h_step_20283
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨h_step_48798, h_step_14646, by rw [hwc]; exact h_step_20283.2⟩
    · exact ⟨h_step_14646, h_step_48798, by rw [aux_eq_lem_11244, hwc]; exact h_step_20283.1⟩

theorem aux_eq_lem_8280 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [aux_sym_9748, ← WithZero.coe_mul]
  ring

theorem lt_of_derivation_lem_86 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (x y : F) (h : S.aux_sym_6643 x < S.aux_sym_6643 y) : aux_decl_53 (S.aux_sym_6643 x) < aux_decl_53 (S.aux_sym_6643 y) := by
  obtain ⟨-, -, -, hnn, hz, -, -, -, -, hle, -⟩ := valuation_derivation_iff_lem
  have hy : S.aux_sym_6643 y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  by_contra hc
  push Not at hc
  by_cases hx : S.aux_sym_6643 x = 0
  · rw [hx, (hz 0).2 rfl] at hc
    exact hy ((hz _).1 (le_antisymm hc (hnn _)))
  · exact absurd (hle _ _ hy hx (by rw [S.aux_sym_4058, S.aux_sym_4058]) hc) (not_le.2 h)

theorem eq_of_valuation_lem_157 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (m : Γ)
    (hb : ∀ i, w (b i) = m) : aux_sym_4 w b = m :=
  le_antisymm (Finset.sup_le fun i _ => (hb i).le)
    ((hb 0).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))

theorem eq_of_valuation_lem_345 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (m : Γ)
    (hm : m ≠ 0) (hb : ∀ i, w (b i) = m) : wt w b = 1 := by
  obtain ⟨-, -, -, hnn, hz, -⟩ := valuation_derivation_iff_lem
  have hpos : 0 < aux_decl_53 m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  rw [wt, hb, hb, eq_of_valuation_lem_157 w b m hb, Real.mul_rpow hpos.le hpos.le, ← Real.rpow_add hpos,
    show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
  exact div_self (Real.rpow_pos_of_pos hpos _).ne'

theorem eq_of_derivation_lem_176 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0) : lam D (aux_sym_648 u) = -lam D u := by
  have h := D.leibniz (u 1 / u 3) (u 3 / u 1)
  rw [show u 1 / u 3 * (u 3 / u 1) = 1 by field_simp, Derivation.map_one_eq_zero, smul_eq_mul,
    smul_eq_mul] at h
  have e1 : aux_sym_648 u 1 = u 3 := rfl
  have aux_sym_7858 : aux_sym_648 u 3 = u 1 := rfl
  simp only [lam, aux_sym_165]
  rw [e1, aux_sym_7858]
  rw [div_eq_mul_inv, div_eq_mul_inv (D (u 1 / u 3)), inv_div, inv_div]
  linear_combination -h

theorem eq_of_derivation_sum_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (u : Fin 4 → F) (hs : ∑ i, u i = 0) (hu : ∀ i, u i ≠ 0)
    (aux_sym_3145 : S.aux_sym_6643 (u 0 + u 1) < aux_sym_4 S.aux_sym_6643 u) (hM : AuxNs3684 u S) : ∀ i, S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u := by
  have h23 : S.aux_sym_6643 (u 2 + u 3) < aux_sym_4 S.aux_sym_6643 u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by
      rw [Fin.sum_univ_four] at hs
      linear_combination hs
    rw [e, Valuation.map_neg]
    exact aux_sym_3145
  have pair : ∀ a b : F, S.aux_sym_6643 (a + b) < aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 a = aux_sym_4 S.aux_sym_6643 u →
      S.aux_sym_6643 b = aux_sym_4 S.aux_sym_6643 u := by
    intro a b hab ha
    have e : b = (a + b) + -a := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, ha]),
      Valuation.map_neg, ha]
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  obtain ⟨k, hk⟩ := aux_sym_8036
  have key : (S.aux_sym_6643 (u 0) = aux_sym_4 S.aux_sym_6643 u ∨ S.aux_sym_6643 (u 1) = aux_sym_4 S.aux_sym_6643 u) →
      (S.aux_sym_6643 (u 2) = aux_sym_4 S.aux_sym_6643 u ∨ S.aux_sym_6643 (u 3) = aux_sym_4 S.aux_sym_6643 u) → False := by
    intro h1 h2
    have a0 : S.aux_sym_6643 (u 0) = aux_sym_4 S.aux_sym_6643 u := h1.elim id (pair _ _ (by rwa [add_comm]))
    have a1 : S.aux_sym_6643 (u 1) = aux_sym_4 S.aux_sym_6643 u := pair _ _ aux_sym_3145 a0
    have a2 : S.aux_sym_6643 (u 2) = aux_sym_4 S.aux_sym_6643 u := h2.elim id (pair _ _ (by rwa [add_comm]))
    have a3 : S.aux_sym_6643 (u 3) = aux_sym_4 S.aux_sym_6643 u := pair _ _ h23 a2
    fin_cases k
    all_goals first | exact hk a0 | exact hk a1 | exact hk a2 | exact hk a3
  obtain ⟨i, j, hi, hj⟩ := hM
  suffices hc : ∃ c : K, S.aux_sym_6643 (u j / u i - algebraMap K F c) < 1 by
    obtain ⟨c, hc⟩ := hc
    exact hj c hc
  have aux_sym_1930 : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by
    rw [← hi]
    exact (Valuation.ne_zero_iff _).2 (hu i)
  have hlt : ∀ x : F, S.aux_sym_6643 x < aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 (x / u i) < 1 := by
    intro x hx
    rw [Valuation.map_div, hi, div_lt_one₀ (lt_of_le_of_ne zero_le (Ne.symm aux_sym_1930))]
    exact hx
  by_cases hjn : S.aux_sym_6643 (u j) = aux_sym_4 S.aux_sym_6643 u
  · by_cases hij : j = i
    · subst hij
      refine ⟨1, ?_⟩
      rw [div_self (hu j), map_one, sub_self, Valuation.map_zero]
      exact zero_lt_one
    · refine ⟨-1, ?_⟩
      have hsum : S.aux_sym_6643 (u j + u i) < aux_sym_4 S.aux_sym_6643 u := by
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd rfl hij
          | exact aux_sym_3145
          | exact h23
          | (rw [add_comm]; exact aux_sym_3145)
          | (rw [add_comm]; exact h23)
          | exact (key (Or.inl hi) (Or.inl hjn)).elim
          | exact (key (Or.inl hi) (Or.inr hjn)).elim
          | exact (key (Or.inr hi) (Or.inl hjn)).elim
          | exact (key (Or.inr hi) (Or.inr hjn)).elim
          | exact (key (Or.inl hjn) (Or.inl hi)).elim
          | exact (key (Or.inl hjn) (Or.inr hi)).elim
          | exact (key (Or.inr hjn) (Or.inl hi)).elim
          | exact (key (Or.inr hjn) (Or.inr hi)).elim
      have e : u j / u i - algebraMap K F (-1) = (u j + u i) / u i := by
        rw [map_neg, map_one]
        field_simp [hu i]
        ring
      rw [e]
      exact hlt _ hsum
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact hlt _ (lt_of_le_of_ne (Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ j))
      hjn)

theorem eq_zero_of_derivation_lem_90 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (δ : F → F) (b : Fin 4 → F) (m : Γ) (hm : m ≠ 0)
    (hb : ∀ i, S.aux_sym_6643 (b i) = m) :
    aux_sym_9748 (aux_sym_9215 D S.aux_sym_6643 δ b) = 0 ∧ aux_decl_53 (aux_sym_9215 D S.aux_sym_6643 δ b) = aux_decl_53 (S.aux_sym_6643 (aux_sym_3429 D δ b 0)) ^ 4 := by
  obtain ⟨hmul, aux_sym_2075, aux_sym_5406, hnn, hz, -⟩ := valuation_derivation_iff_lem
  have hpos : 0 < aux_decl_53 m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  have hc : ¬ S.aux_sym_6643 (b 0) < S.aux_sym_6643 (b 1) := by rw [hb, hb]; exact lt_irrefl _
  have hnA := eq_of_valuation_lem_157 S.aux_sym_6643 b m hb
  refine ⟨?_, ?_⟩
  · unfold aux_sym_9215
    rw [hnA, ← hb 0, ← map_pow, ← Valuation.map_div]
    exact S.aux_sym_4058 _
  · unfold aux_sym_9215
    rw [if_neg hc, hnA, aux_sym_2075, aux_sym_5406, map_mul, map_mul, map_pow, hmul, hmul, aux_sym_5406, hb 0, hb 1]
    field_simp

theorem le_of_derivation_lem_43 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (L Θ : Γ)
    (hN : aux_sym_5167.AuxNs1603.auxDef_8484 u S L Θ) (aux_sym_5944 : aux_sym_5167.AuxNs1603.auxDef_7717 u S Θ) :
    AuxNs3684 u S → S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ aux_sym_6666 D S.aux_sym_6643 S.δ0 u := by
  intro hM
  have aux_sym_6804 := hN
  obtain ⟨-, -, h_step_23845, h_step_28879, h_step_8675, ⟨-, aux_sym_3145, h_step_9969, -⟩, -⟩ := aux_sym_6804
  obtain ⟨hmul, -, aux_sym_5406, hnn, hz, -, -, hmax, -, hle, -, habs, hap, -⟩ := valuation_derivation_iff_lem
  obtain ⟨aux_sym_4774, hna, h_step_34140⟩ := habs F S.aux_sym_6643
  have aux_sym_3246 := eq_of_derivation_sum_lem S u hu.eq hu.ne aux_sym_3145 hM
  have h_step_50504 : ∀ i, S.aux_sym_6643 (aux_sym_648 u i) = aux_sym_4 S.aux_sym_6643 u := by
    intro i
    fin_cases i <;> simp [aux_sym_648, aux_sym_3246]
  have h_step_3689 : aux_sym_9590 S.aux_sym_6643 u = u := by simp [aux_sym_9590, aux_sym_3246]
  have h_step_2839 : aux_sym_9590 S.aux_sym_6643 (aux_sym_648 u) = aux_sym_648 u := by simp [aux_sym_9590, h_step_50504]
  have aux_sym_1930 : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by
    rw [← aux_sym_3246 0]
    exact (Valuation.ne_zero_iff _).2 (hu.ne 0)
  obtain ⟨aux_sym_799, h_step_54337, h_step_21041, h_step_9480, hb⟩ := sqrt_le_of_derivation_lem K F D u hu S L Θ hN aux_sym_5944
  rw [h_step_3689] at hb h_step_9969
  obtain ⟨-, -, h_step_13458⟩ := hb u (by simp)
  obtain ⟨-, -, h_step_49188⟩ := hb (aux_sym_648 u) (by simp)
  rw [eq_of_valuation_lem_345 S.aux_sym_6643 u _ aux_sym_1930 aux_sym_3246] at h_step_13458
  rw [eq_of_valuation_lem_345 S.aux_sym_6643 (aux_sym_648 u) _ aux_sym_1930 h_step_50504] at h_step_49188
  obtain ⟨aux_sym_6910, htA, -, -, -⟩ := h_step_13458
  obtain ⟨-, h_step_19624, h_step_21401, -, -⟩ := h_step_49188
  have hc' : ¬ aux_decl_53 (S.aux_sym_6643 (aux_sym_648 u 0)) < aux_decl_53 (S.aux_sym_6643 (aux_sym_648 u 1)) := by
    rw [h_step_50504, h_step_50504]
    exact lt_irrefl _
  simp only [one_mul] at htA h_step_19624 h_step_21401
  rw [if_neg hc'] at h_step_21401
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  obtain ⟨-, hsG, -, -, -, h_step_14397⟩ := sqrt_le_of_valuation_derivation_lem D S.aux_sym_6643 S.δ0 u Θ hu.ne (hu.off 0 1 (by decide))
    aux_sym_6910 h2 h_step_23845 h_step_8675 (aux_ne_zero_lem_864 K F) (by rw [aux_sym_3246, aux_sym_3246]) (aux_sym_3246 3) h_step_9969 h_step_28879
  have h_step_29803 : aux_decl_53 (aux_sym_4 S.aux_sym_6643 u) ≠ 0 := fun h => aux_sym_1930 ((hz _).1 h)
  have h_step_49454 := h_step_14397 (lt_of_derivation_lem_86 S _ _ (by rw [aux_sym_3246 1]; exact aux_sym_3145))
  rw [aux_sym_3246 1, aux_sym_3246 3, div_self h_step_29803, Real.sqrt_one, mul_one] at h_step_49454
  have h_step_39059 : auxDef_10858 aux_sym_4774 S.δ0 := by
    have h := hap F S.aux_sym_6643 S.δ0 S.aux_sym_1668
    rwa [show (fun g => aux_decl_53 (S.aux_sym_6643 g)) = ⇑aux_sym_4774 from funext fun g => (h_step_34140 g).symm] at h
  have hD := le_of_derivation_sum_lem_2 D aux_sym_4774 hna S.δ0 h_step_39059 u hu.eq hu.ne (fun i => by rw [h_step_34140, h_step_34140, aux_sym_3246, aux_sym_3246])
    aux_sym_6910
  simp only [← h_step_34140] at htA h_step_19624 h_step_21401 hsG h_step_49454 h_step_21041 h_step_9480 aux_sym_799
  set θ := Real.sqrt (aux_decl_53 Θ) with h_step_34178
  set κ := aux_sym_10288 (aux_sym_4774 2) θ with h_step_27772
  have h_step_18868 : 0 ≤ κ := le_trans h_step_54337.le (le_trans (le_max_right _ _) (le_max_left _ _))
  have aux_sym_9449 : 0 < aux_sym_4774 2 := h_step_21041.2
  have h_step_37396 : θ < 1 := h_step_21041.1
  have h_step_17674 : κ * θ < 1 := by nlinarith
  have h_step_33344 : κ * θ < θ := by nlinarith
  have hneg : ∀ x, aux_sym_4774 (-x) = aux_sym_4774 x := fun x => AbsoluteValue.map_neg aux_sym_4774 x
  have hsub : ∀ x y r, aux_sym_4774 x ≤ r → aux_sym_4774 y ≤ r → aux_sym_4774 (x - y) ≤ r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans (max_le hx (by rwa [hneg]))
  have h_step_25001 : ∀ x y r, aux_sym_4774 x < r → aux_sym_4774 y < r → aux_sym_4774 (x - y) < r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans_lt (max_lt hx (by rwa [hneg]))
  have h_step_12493 : aux_sym_4774 (D (aux_sym_6470 D (aux_sym_648 u)) / lam D u) ≤ κ * θ := by
    have e : D (aux_sym_6470 D (aux_sym_648 u)) / lam D u =
        -(aux_sym_364 D (aux_sym_648 u) 1 - aux_sym_6470 D (aux_sym_648 u) - aux_sym_6470 D (aux_sym_648 u) ^ 2) := by
      rw [aux_sym_364, eq_of_derivation_lem_176 D u (hu.ne 1) (hu.ne 3), div_neg]
      ring
    rw [e, hneg]
    refine hsub _ _ _ (hsub _ _ _ h_step_21401 h_step_19624) ?_
    rw [AbsoluteValue.map_pow]
    nlinarith [aux_sym_4774.nonneg (aux_sym_6470 D (aux_sym_648 u))]
  have hU : aux_sym_4774 (u 1 / u 3) = 1 := by
    rw [map_div₀, h_step_34140, h_step_34140, aux_sym_3246, aux_sym_3246, div_self h_step_29803]
  have hc1 : aux_sym_4774 (1 + aux_sym_6470 D u + aux_sym_6470 D (aux_sym_648 u)) = 1 := by
    have h_step_13577 : aux_sym_4774 (aux_sym_6470 D u + aux_sym_6470 D (aux_sym_648 u)) < aux_sym_4774 1 := by
      rw [AbsoluteValue.map_one]
      exact lt_of_le_of_lt ((hna _ _).trans (max_le htA h_step_19624)) h_step_17674
    rw [add_assoc, IsNonarchimedean.add_eq_left_of_lt hneg h_step_13577 hna, AbsoluteValue.map_one]
  set Y := aux_sym_3429 D S.δ0 u 0 with h_step_47949
  set Y' := aux_sym_3429 D S.δ0 (aux_sym_648 u) 0 with h_step_45242
  set M := aux_sym_4646 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3) with h_step_20107
  have hY : aux_sym_4774 2 * θ ≤ max (aux_sym_4774 Y) (aux_sym_4774 Y') := by
    by_contra hcon
    push Not at hcon
    have h_step_40752 := lt_of_le_of_lt (le_max_left _ _) hcon
    have h_step_33477 := lt_of_le_of_lt (le_max_right _ _) hcon
    have e : (1 + aux_sym_6470 D u + aux_sym_6470 D (aux_sym_648 u)) * M =
        u 1 / u 3 * Y - Y' - (u 0 + u 1) / u 3 * (Y + Y') -
          (u 1 / u 3 * Y - Y' - (1 + aux_sym_6470 D u + aux_sym_6470 D (aux_sym_648 u)) * M -
            (u 0 + u 1) / u 3 * (Y + Y')) := by ring
    have hlt : aux_sym_4774 ((1 + aux_sym_6470 D u + aux_sym_6470 D (aux_sym_648 u)) * M) < aux_sym_4774 2 * θ := by
      rw [e]
      refine h_step_25001 _ _ _ (h_step_25001 _ _ _ (h_step_25001 _ _ _ ?_ h_step_33477) ?_) ?_
      · rw [AbsoluteValue.map_mul, hU, one_mul]
        exact h_step_40752
      · rw [AbsoluteValue.map_mul]
        have h3 : aux_sym_4774 (Y + Y') < aux_sym_4774 2 * θ := (hna _ _).trans_lt (max_lt h_step_40752 h_step_33477)
        have hs1 : aux_sym_4774 ((u 0 + u 1) / u 3) ≤ 1 := hsG.trans h_step_17674.le
        calc _ ≤ 1 * aux_sym_4774 (Y + Y') := mul_le_mul_of_nonneg_right hs1 (aux_sym_4774.nonneg _)
          _ < _ := by rw [one_mul]; exact h3
      · refine hD.trans_lt (mul_lt_mul_of_pos_left ?_ aux_sym_9449)
        exact (max_le (max_le htA h_step_19624) (max_le hsG h_step_12493)).trans_lt h_step_33344
    rw [AbsoluteValue.map_mul, hc1, one_mul, h_step_49454] at hlt
    exact lt_irrefl _ hlt
  have h_step_241 := eq_zero_of_derivation_lem_90 D S S.δ0 u _ aux_sym_1930 aux_sym_3246
  have hya := eq_zero_of_derivation_lem_90 D S S.δ0 (aux_sym_648 u) _ aux_sym_1930 h_step_50504
  have h_step_17688 : aux_sym_6666 D S.aux_sym_6643 S.δ0 u = max (aux_sym_9215 D S.aux_sym_6643 S.δ0 u) (aux_sym_9215 D S.aux_sym_6643 S.δ0 (aux_sym_648 u)) := by
    simp only [aux_sym_6666, aux_sym_7712, h_step_3689, h_step_2839]
  have aux_sym_4786 : 0 ≤ aux_sym_4774 2 * θ := mul_nonneg aux_sym_9449.le h_step_54337.le
  have h_step_23246 : (aux_sym_4774 2 * θ) ^ 4 ≤ aux_decl_53 (aux_sym_6666 D S.aux_sym_6643 S.δ0 u) := by
    rw [h_step_17688, hmax, h_step_241.2, hya.2, ← h_step_34140, ← h_step_34140]
    rcases le_max_iff.1 hY with h | h
    · exact (pow_le_pow_left₀ aux_sym_4786 h 4).trans (le_max_left _ _)
    · exact (pow_le_pow_left₀ aux_sym_4786 h 4).trans (le_max_right _ _)
  have h_step_12308 : aux_decl_53 (S.aux_sym_6643 2 ^ 4 * Θ ^ 2) = (aux_sym_4774 2 * θ) ^ 4 := by
    rw [hmul, aux_sym_5406, aux_sym_5406, ← h_step_34140, mul_pow, show θ ^ 4 = (θ ^ 2) ^ 2 by ring, h_step_34178,
      Real.sq_sqrt (hnn Θ)]
  have h_step_34000 : 0 < (aux_sym_4774 2 * θ) ^ 4 := pow_pos (mul_pos aux_sym_9449 h_step_54337) 4
  have h_step_14704 : S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at h_step_12308
    linarith
  have h_step_12408 : aux_sym_6666 D S.aux_sym_6643 S.δ0 u ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at h_step_23246
    linarith
  have h_step_44981 : aux_sym_9748 (S.aux_sym_6643 2 ^ 4 * Θ ^ 2) = 0 := by
    have h_step_41701 : S.aux_sym_6643 2 ^ 4 ≠ 0 := left_ne_zero_of_mul h_step_14704
    rw [aux_eq_lem_8280 _ _ h_step_41701 (pow_ne_zero _ h_step_23845), ← map_pow, S.aux_sym_4058, pow_two,
      aux_eq_lem_8280 _ _ h_step_23845 h_step_23845, h_step_28879]
    rfl
  have h_step_31202 : aux_sym_9748 (aux_sym_6666 D S.aux_sym_6643 S.δ0 u) = 0 := by
    rw [h_step_17688]
    rcases max_choice (aux_sym_9215 D S.aux_sym_6643 S.δ0 u) (aux_sym_9215 D S.aux_sym_6643 S.δ0 (aux_sym_648 u)) with h | h <;> rw [h]
    · exact h_step_241.1
    · exact hya.1
  exact hle _ _ h_step_14704 h_step_12408 (by rw [h_step_44981, h_step_31202]) (h_step_12308 ▸ h_step_23246)

theorem aux_eq_lem_6639 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x x0 ε : F) (ω M : ℝ) (hω : 0 ≤ ω) (hε : N ε = 1) (h : ω * N (x - ε * x0) ≤ M) :
    max (ω * N x) M = max (ω * N x0) M := by
  have h0 : N (ε * x0) = N x0 := by rw [N.map_mul, hε, one_mul]
  have h1 : N x ≤ max (N (x - ε * x0)) (N x0) := by
    have := hN (x - ε * x0) (ε * x0)
    rwa [sub_add_cancel, h0] at this
  have h2 : N x0 ≤ max (N (x - ε * x0)) (N x) := by
    have := hN (ε * x0 - x) x
    rwa [sub_add_cancel, h0, N.map_sub] at this
  apply le_antisymm
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h1 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h2 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)

theorem aux_eq_lem_7495 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (h2 : N 2 < 1) : N 7 = 1 := by
  have h_step_21241 : N 8 < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ (N.nonneg 2) h2 (by norm_num)
  have ha := hN 7 (-8)
  have hb := hN 8 (-1)
  have e1 : (7 : F) + -8 = -1 := by norm_num
  have e2 : (8 : F) + -1 = 7 := by norm_num
  rw [e1] at ha
  rw [e2] at hb
  simp only [AbsoluteValue.map_neg, AbsoluteValue.map_one] at ha hb
  apply le_antisymm (hb.trans (max_le h_step_21241.le le_rfl))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith

theorem aux_eq_lem_2285 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x : F) (hx : N x < 1) : N (1 + x) = 1 := by
  have ha := hN (1 + x) (-x)
  have hb := hN 1 x
  rw [add_neg_cancel_right, N.map_neg, N.map_one] at ha
  rw [N.map_one] at hb
  apply le_antisymm (hb.trans (max_le le_rfl hx.le))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith

theorem aux_le_lem_9181 (e X t θ κ ω M : ℝ) (hω : 0 ≤ ω) (ht : 0 ≤ t) (hκ : 0 ≤ κ)
    (he : e ≤ t * X) (hX : ω * X ≤ κ * θ) (hM : t * θ ≤ M) : ω * e ≤ κ * M := by
  calc ω * e ≤ ω * (t * X) := mul_le_mul_of_nonneg_left he hω
    _ = t * (ω * X) := by ring
    _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left hX ht
    _ = κ * (t * θ) := by ring
    _ ≤ κ * M := mul_le_mul_of_nonneg_left hM hκ

theorem aux_le_lem_137 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (ω M : ℝ) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a + b) ≤ M := by
  rcases le_max_iff.mp (hN a b) with h | h
  · exact (mul_le_mul_of_nonneg_left h hω).trans ha
  · exact (mul_le_mul_of_nonneg_left h hω).trans hb

theorem eq_of_derivation_lem_520 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : aux_sym_165 D (g * h) = aux_sym_165 D g + aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring


theorem of_derivation_sum_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ δ' : F → F) (hδ : auxDef_10858 N δ)
    (aux_sym_5513 : auxDef_10858 N δ') (hφ : ∃ φ : F, ∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g)
    (b : Fin 4 → F) (hs : ∑ i, b i = 0) (hb : ∀ i, b i ≠ 0) (aux_sym_3145 : N (b 0) ≤ N (b 1))
    (h23 : N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht : N 2 = t) (aux_sym_799 : t < 1) (hθ : 0 < θ)
    (h_step_21041 : θ < 1 ∧ 0 < t) (h_step_18868 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω) (h_step_22505 : 0 ≤ ω')
    (hS : AuxNs6858 N D δ b ω ω' t θ κ) (hS' : AuxNs6858 N D δ (aux_sym_648 b) ω' ω t θ κ)
    (π : Equiv.Perm (Fin 4)) (hπ : π = 1 ∨ (π = Equiv.swap 0 1 ∧ N (b 0) = N (b 1))) (c : F)
    (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) :
    max (ω * N (aux_sym_3429 D δ' (b ∘ π) c)) (κ * aux_sym_8306 N D δ b ω ω' t θ) =
      max (ω * N (aux_sym_3429 D δ b (auxDef_5581 N b))) (κ * aux_sym_8306 N D δ b ω ω' t θ) := by
  obtain ⟨hl, htA, aux_sym_1439, h_step_21802, -⟩ := hS
  obtain ⟨φ, hφ⟩ := hφ
  have h_step_14542 := (ne_zero_of_derivation_lem_25 D N hN δ hδ).2.2.2.2.2.1 δ' φ
  have aux_sym_9449 : 0 ≤ t := by rw [← ht]; exact N.nonneg 2
  have h7 : N 7 = 1 := aux_eq_lem_7495 N hN (by rw [ht]; exact aux_sym_799)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · rw [map_div₀, N.map_one, h7]; norm_num
    · rw [N.map_zero]; norm_num
  have h_step_13727 : t * θ ≤ aux_sym_8306 N D δ b ω ω' t θ := le_max_left _ _
  have h_step_1806 : ∀ e X : ℝ, e ≤ t * X → ω * X ≤ κ * θ → ω * e ≤ κ * aux_sym_8306 N D δ b ω ω' t θ :=
    fun e X he hX => aux_le_lem_9181 e X t θ κ ω _ hω aux_sym_9449 h_step_18868 he hX h_step_13727
  have hmax : ∀ A B : ℝ, ω * A ≤ κ * θ → ω * B ≤ κ * θ → ω * max A B ≤ κ * θ := by
    intro A B hA hB
    rw [mul_max_of_nonneg _ _ hω]
    exact max_le hA hB
  rcases lt_or_eq_of_le aux_sym_3145 with hlt | heq
  · have h_step_13317 : π = 1 := by
      rcases hπ with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    have h_step_39693 : c = 1 / 7 := by
      rcases hc with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    subst h_step_13317 h_step_39693
    rw [if_pos hlt] at aux_sym_1439
    have h_step_52055 : auxDef_5581 N b = 1 / 7 := by unfold auxDef_5581; rw [if_pos hlt]
    rw [Equiv.Perm.coe_one, Function.comp_id, h_step_52055]
    apply aux_eq_lem_6639 N hN _ _ 1 ω _ hω N.map_one
    rw [one_mul]
    have hB := h_step_14542 b (1 / 7) hφ hb hl hc1
    rw [ht] at hB
    exact h_step_1806 _ _ hB (hmax _ _ htA aux_sym_1439)
  obtain ⟨h_step_46097, h_step_43179⟩ := h_step_21802 heq
  rw [if_neg (not_lt.mpr heq.ge)] at aux_sym_1439
  have h_step_52055 : auxDef_5581 N b = 0 := by unfold auxDef_5581; rw [if_neg (not_lt.mpr heq.ge)]
  have h_step_18476 : N (aux_sym_6470 D b ^ 2) ≤ N (aux_sym_6470 D b) := by
    rw [map_pow]; nlinarith [N.nonneg (aux_sym_6470 D b)]
  have h_step_18051 : ∀ c : F, N c ≤ 1 → N (c - 1) ≤ 1 := by
    intro c hc
    have := hN c (-1)
    rw [← sub_eq_add_neg, N.map_neg, N.map_one] at this
    exact this.trans (max_le hc le_rfl)
  have h_step_49930 : ∀ c : F, N c ≤ 1 → ω * N (aux_sym_364 D b c) ≤ κ * θ := by
    intro c hc
    have e : aux_sym_364 D b c = aux_sym_364 D b 1 + (c - 1) * aux_sym_6470 D b ^ 2 := by unfold aux_sym_364; ring
    rw [e]
    have h1 : N ((c - 1) * aux_sym_6470 D b ^ 2) ≤ N (aux_sym_6470 D b) := by
      rw [N.map_mul]
      calc N (c - 1) * N (aux_sym_6470 D b ^ 2) ≤ 1 * N (aux_sym_6470 D b ^ 2) :=
            mul_le_mul_of_nonneg_right (h_step_18051 c hc) (N.nonneg _)
        _ ≤ N (aux_sym_6470 D b) := by rw [one_mul]; exact h_step_18476
    calc ω * N (aux_sym_364 D b 1 + (c - 1) * aux_sym_6470 D b ^ 2)
        ≤ ω * max (N (aux_sym_364 D b 1)) (N (aux_sym_6470 D b)) :=
          mul_le_mul_of_nonneg_left ((hN _ _).trans (max_le_max le_rfl h1)) hω
      _ ≤ κ * θ := hmax _ _ aux_sym_1439 htA
  rw [h_step_52055]
  rcases hπ with h_step_13317 | ⟨h_step_52137, -⟩
  · subst h_step_13317
    rw [Equiv.Perm.coe_one, Function.comp_id]
    apply aux_eq_lem_6639 N hN _ _ 1 ω _ hω N.map_one
    have e : aux_sym_3429 D δ' b c - 1 * aux_sym_3429 D δ b 0 =
        (aux_sym_3429 D δ' b c - aux_sym_3429 D δ b c) + c * aux_sym_6470 D b * (2 * aux_sym_8124 D δ b) := by unfold aux_sym_3429; ring
    rw [e]
    apply aux_le_lem_137 N hN _ _ ω _ hω
    · have hB := h_step_14542 b c hφ hb hl hc1
      rw [ht] at hB
      exact h_step_1806 _ _ hB (hmax _ _ htA (h_step_49930 c hc1))
    · apply h_step_1806 _ (N (aux_sym_6470 D b)) _ htA
      rw [N.map_mul (c * aux_sym_6470 D b), N.map_mul c]
      have := mul_le_mul (mul_le_mul_of_nonneg_right hc1 (N.nonneg (aux_sym_6470 D b))) h_step_43179
        (N.nonneg _) (mul_nonneg zero_le_one (N.nonneg _))
      calc N c * N (aux_sym_6470 D b) * N (2 * aux_sym_8124 D δ b) ≤ 1 * N (aux_sym_6470 D b) * t := this
        _ = t * N (aux_sym_6470 D b) := by ring
  · subst h_step_52137
    have hu1 : N (1 + aux_sym_6470 D b) = 1 := aux_eq_lem_2285 N hN _ h_step_46097
    have h1t : 1 + aux_sym_6470 D b ≠ 0 := by
      intro h; rw [h, N.map_zero] at hu1; norm_num at hu1
    obtain ⟨h_step_2179, h_step_30659⟩ := (sum_ne_zero_of_derivation_lem_2 D δ b c hb hl).2.1 h1t
    have hb' : ∀ i, (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) i ≠ 0 := fun i => hb _
    have hl' : lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) ≠ 0 := by
      have e1 : (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 1 = b 0 := by simp
      have aux_sym_7858 : (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 3 = b 3 := by
        simp [Equiv.swap_apply_of_ne_of_ne]
      have aux_sym_6910 : lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) = aux_sym_165 D (b 0 / b 3) := by
        unfold lam; rw [e1, aux_sym_7858]
      have hq : b 0 / b 3 = b 0 / b 1 * (b 1 / b 3) := by
        field_simp [hb 1, hb 3]
      have aux_sym_3877 : aux_sym_165 D (b 0 / b 1) = aux_sym_6470 D b * lam D b := by
        unfold aux_sym_6470; rw [div_mul_cancel₀ _ hl]
      rw [aux_sym_6910, hq, eq_of_derivation_lem_520 D _ _ (div_ne_zero (hb 0) (hb 1)) (div_ne_zero (hb 1) (hb 3)),
        aux_sym_3877]
      change aux_sym_6470 D b * lam D b + lam D b ≠ 0
      have e : aux_sym_6470 D b * lam D b + lam D b = lam D b * (1 + aux_sym_6470 D b) := by ring
      rw [e]
      exact mul_ne_zero hl h1t
    have h_step_19624 : ω * N (aux_sym_6470 D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1))) ≤ κ * θ := by
      rw [h_step_2179, N.map_neg, map_div₀, hu1, div_one]; exact htA
    have h_step_21401 : ω * N (aux_sym_364 D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c) ≤ κ * θ := by
      rw [h_step_30659]
      have h1 : N (-(aux_sym_364 D b 1 / (1 + aux_sym_6470 D b) ^ 3)) = N (aux_sym_364 D b 1) := by
        rw [N.map_neg, map_div₀, map_pow, hu1, one_pow, div_one]
      have h2 : N ((c - 1) * (aux_sym_6470 D b / (1 + aux_sym_6470 D b)) ^ 2) ≤ N (aux_sym_6470 D b) := by
        rw [div_pow, N.map_mul, map_div₀, map_pow N (1 + aux_sym_6470 D b) 2, hu1, one_pow, div_one]
        calc N (c - 1) * N (aux_sym_6470 D b ^ 2) ≤ 1 * N (aux_sym_6470 D b ^ 2) :=
              mul_le_mul_of_nonneg_right (h_step_18051 c hc1) (N.nonneg _)
          _ ≤ N (aux_sym_6470 D b) := by rw [one_mul]; exact h_step_18476
      calc ω * N (-(aux_sym_364 D b 1 / (1 + aux_sym_6470 D b) ^ 3) + (c - 1) * (aux_sym_6470 D b / (1 + aux_sym_6470 D b)) ^ 2)
          ≤ ω * max (N (aux_sym_364 D b 1)) (N (aux_sym_6470 D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [h1]; exact max_le_max le_rfl h2)) hω
        _ ≤ κ * θ := hmax _ _ aux_sym_1439 htA
    have h_step_21322 : ω * N (D (aux_sym_6470 D b) / lam D b) ≤ κ * θ := by
      have e : D (aux_sym_6470 D b) / lam D b = aux_sym_364 D b 0 + -aux_sym_6470 D b := by unfold aux_sym_364; ring
      rw [e]
      calc ω * N (aux_sym_364 D b 0 + -aux_sym_6470 D b) ≤ ω * max (N (aux_sym_364 D b 0)) (N (aux_sym_6470 D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [N.map_neg])) hω
        _ ≤ κ * θ := hmax _ _ (h_step_49930 0 (by rw [N.map_zero]; norm_num)) htA
    have hε : N (-1 / (1 + aux_sym_6470 D b) ^ 2) = 1 := by
      rw [map_div₀, N.map_neg, N.map_one, map_pow, hu1]; norm_num
    have hE := le_of_derivation_lem_105 D N hN δ hδ b 0 c hb hl h_step_46097 hc1 (by nlinarith)
    have hB := h_step_14542 _ c hφ hb' hl' hc1
    rw [ht] at hE hB
    apply aux_eq_lem_6639 N hN _ _ (-1 / (1 + aux_sym_6470 D b) ^ 2) ω _ hω hε
    have e : aux_sym_3429 D δ' (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c - -1 / (1 + aux_sym_6470 D b) ^ 2 * aux_sym_3429 D δ b 0 =
        (aux_sym_3429 D δ' (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c - aux_sym_3429 D δ (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c) +
        (aux_sym_3429 D δ (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c +
          (aux_sym_3429 D δ b 0 - 2 * aux_sym_8124 D δ b * (D (aux_sym_6470 D b) / (lam D b * (1 + aux_sym_6470 D b)) + (0 + c) * aux_sym_6470 D b)) /
            (1 + aux_sym_6470 D b) ^ 2) +
        2 * aux_sym_8124 D δ b * (D (aux_sym_6470 D b) / (lam D b * (1 + aux_sym_6470 D b)) + (0 + c) * aux_sym_6470 D b) /
          (1 + aux_sym_6470 D b) ^ 2 := by
      ring
    rw [e]
    apply aux_le_lem_137 N hN _ _ ω _ hω
    apply aux_le_lem_137 N hN _ _ ω _ hω
    · exact h_step_1806 _ _ hB (hmax _ _ h_step_19624 h_step_21401)
    · exact h_step_1806 _ _ hE (hmax _ _ htA h_step_21401)
    · apply h_step_1806 _ (max (N (D (aux_sym_6470 D b) / lam D b)) (N (aux_sym_6470 D b))) _ (hmax _ _ h_step_21322 htA)
      rw [map_div₀, map_pow, hu1, one_pow, div_one, N.map_mul]
      have hX : N (D (aux_sym_6470 D b) / (lam D b * (1 + aux_sym_6470 D b)) + (0 + c) * aux_sym_6470 D b) ≤
          max (N (D (aux_sym_6470 D b) / lam D b)) (N (aux_sym_6470 D b)) := by
        refine (hN _ _).trans (max_le_max ?_ ?_)
        · rw [← div_div, map_div₀, hu1, div_one]
        · rw [zero_add, N.map_mul]
          calc N c * N (aux_sym_6470 D b) ≤ 1 * N (aux_sym_6470 D b) :=
                mul_le_mul_of_nonneg_right hc1 (N.nonneg _)
            _ = N (aux_sym_6470 D b) := one_mul _
      exact mul_le_mul h_step_43179 hX (N.nonneg _) aux_sym_9449

theorem aux_eq_lem_4665 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (x y : F) (hω : 0 ≤ ω) (h : ω * N (x - y) ≤ M) :
    max (ω * N x) M = max (ω * N y) M := by
  have h1 : N x ≤ max (N y) (N (x - y)) := by
    have := hN y (x - y); rwa [add_sub_cancel] at this
  have h2 : N y ≤ max (N x) (N (x - y)) := by
    have := hN x (-(x - y)); rwa [neg_sub, add_sub_cancel, AbsoluteValue.map_sub] at this
  have aux_sym_5336 : ω * N x ≤ max (ω * N y) M :=
    (mul_le_mul_of_nonneg_left h1 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  have aux_sym_5555 : ω * N y ≤ max (ω * N x) M :=
    (mul_le_mul_of_nonneg_left h2 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  apply le_antisymm
  · exact max_le aux_sym_5336 (le_max_right _ _)
  · exact max_le aux_sym_5555 (le_max_right _ _)

theorem aux_le_lem_9735 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (a b : F) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a + b) ≤ M :=
  (mul_le_mul_of_nonneg_left (hN a b) hω).trans (by
    rw [mul_max_of_nonneg _ _ hω]; exact max_le ha hb)

theorem aux_le_lem_7801 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (a b : F) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a - b) ≤ M := by
  rw [sub_eq_add_neg]
  exact aux_le_lem_9735 N hN ω M a (-b) hω ha (by rwa [AbsoluteValue.map_neg])

theorem aux_eq_lem_10758 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (s : F) (hs : N s < 1) : N (1 - s) = 1 ∧ N (1 + s) = 1 := by
  have key : ∀ r : F, N r < 1 → N (1 + r) = 1 := by
    intro r hr
    have a1 : N (1 + r) ≤ 1 := (hN 1 r).trans (by rw [map_one]; exact max_le le_rfl hr.le)
    have a2 : (1 : ℝ) ≤ max (N (1 + r)) (N r) := by
      have := hN (1 + r) (-r)
      rwa [add_neg_cancel_right, map_one, AbsoluteValue.map_neg] at this
    rcases le_max_iff.mp a2 with h | h
    · exact le_antisymm a1 h
    · exact absurd h (not_le.mpr hr)
  refine ⟨?_, key s hs⟩
  rw [sub_eq_add_neg]; exact key (-s) (by rwa [AbsoluteValue.map_neg])

theorem aux_eq_lem_11615 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (h2 : N 2 < 1) : N (1 / 7) = 1 := by
  have h_step_21241 : N (2 * 2 * 2) < 1 := by
    rw [map_mul, map_mul]
    have := N.nonneg 2
    nlinarith [mul_le_mul_of_nonneg_left h2.le this]
  have h7 : N 7 = 1 := by
    have e : (7 : F) = -(1 - 2 * 2 * 2) := by norm_num
    rw [e, AbsoluteValue.map_neg]; exact (aux_eq_lem_10758 N hN _ h_step_21241).1
  rw [map_div₀, map_one, h7, div_one]

theorem eq_of_derivation_lem_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  have h : D x = x / y * D y + y * D (x / y) := by
    have := D.leibniz (x / y) y
    rwa [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at this
  unfold aux_sym_165
  rw [h]
  field_simp
  ring

theorem aux_le_lem_2703 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (ω κ θ t M : ℝ) (e f : F)
    (hω : 0 ≤ ω) (h_step_18868 : 0 ≤ κ) (hθ : 0 < θ) (he : ω * N e ≤ κ * θ) (hf : N f ≤ t)
    (hM : t * θ ≤ M) : ω * N (e * f) ≤ κ * M := by
  rw [map_mul, ← mul_assoc]
  have h0 : 0 ≤ ω * N e := mul_nonneg hω (N.nonneg _)
  calc ω * N e * N f ≤ κ * θ * t := mul_le_mul he hf (N.nonneg _) (by positivity)
    _ = κ * (t * θ) := by ring
    _ ≤ κ * M := mul_le_mul_of_nonneg_left hM h_step_18868

theorem aux_le_lem_7831 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (ω M : ℝ) (e f : F)
    (hω : 0 ≤ ω) (he : ω * N e ≤ M) (hf : N f ≤ 1) : ω * N (e * f) ≤ M := by
  rw [map_mul, ← mul_assoc]
  calc ω * N e * N f ≤ ω * N e * 1 :=
        mul_le_mul_of_nonneg_left hf (mul_nonneg hω (N.nonneg _))
    _ = ω * N e := mul_one _
    _ ≤ M := he

theorem aux_eq_lem_2331 {F : Type} (b : Fin 4 → F) :
    (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 ∧ (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 ∧
    (b ∘ Equiv.swap (2 : Fin 4) 3) 2 = b 3 ∧ (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by
  simp [Equiv.swap_apply_def]

theorem aux_eq_lem_16465 {F : Type} (b : Fin 4 → F) :
    aux_sym_648 b 0 = b 2 ∧ aux_sym_648 b 1 = b 3 ∧ aux_sym_648 b 2 = b 0 ∧ aux_sym_648 b 3 = b 1 := by
  simp [aux_sym_648]

theorem eq_of_derivation_lem_626 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hl : lam D u ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * aux_sym_8124 D δ u = δ (u 0 / u 1) / (u 0 / u 1) - δ (u 1 / u 3) / (u 1 / u 3) * aux_sym_6470 D u := by
  have hl' := hl
  unfold lam aux_sym_165 at hl'
  unfold aux_sym_8124 aux_sym_4775 symbol aux_sym_6470 lam aux_sym_165
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hD : D (u 1 / u 3) ≠ 0 := by
    intro h; apply hl'; rw [h, zero_div]
  field_simp

theorem le_of_derivation_lem_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : auxDef_10858 N δ)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (aux_sym_3145 : N (b 0) ≤ N (b 1)) (t θ κ ω ω' : ℝ)
    (ht : N 2 = t) (aux_sym_799 : t < 1) (hθ : 0 < θ) (h_step_18868 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω)
    (h_step_22505 : 0 ≤ ω') (hS : AuxNs6858 N D δ b ω ω' t θ κ) (hS' : AuxNs6858 N D δ (aux_sym_648 b) ω' ω t θ κ)
    (h23 : N (b 2) = N (b 3)) (c : F) (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1)))
    (h2 : (2 : F) ≠ 0) :
    lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = lam D b * (1 - aux_sym_165 D (b 2 / b 3) / lam D b) ∧
    N (aux_sym_165 D (b 2 / b 3) / lam D b) < 1 ∧
    aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) = aux_sym_6470 D b / (1 - aux_sym_165 D (b 2 / b 3) / lam D b) ∧
    (∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω * N (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) x) ≤ κ * θ) ∧
    ω * N (aux_sym_3429 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
      aux_sym_3429 D δ b (auxDef_5581 N b) / (1 - aux_sym_165 D (b 2 / b 3) / lam D b)) ≤ κ * aux_sym_8306 N D δ b ω ω' t θ := by
  obtain ⟨hl, hSt, h_step_40194, h_step_19049, h_step_2639⟩ := hS
  obtain ⟨-, h_step_33940, h_step_6674, h_step_9557, -⟩ := hS'
  obtain ⟨h_step_534, h_step_3736⟩ := h_step_2639 h23
  have ac := aux_eq_lem_16465 b
  have aux_sym_2220 := aux_eq_lem_2331 b
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  have h_step_27741 : N (aux_sym_648 b 0) = N (aux_sym_648 b 1) := by rw [ac.1, ac.2.1, h23]
  have h_step_1343 := (h_step_9557 h_step_27741).1
  have hL' : lam D (aux_sym_648 b) = -lam D b := by
    unfold lam
    rw [ac.2.1, ac.2.2.2, eq_of_derivation_lem_103 D _ _ (hb 3) (hb 1), eq_of_derivation_lem_103 D _ _ (hb 1) (hb 3)]
    ring
  have h_step_19624 : aux_sym_6470 D (aux_sym_648 b) = -(aux_sym_165 D (b 2 / b 3) / lam D b) := by
    unfold aux_sym_6470; rw [hL', ac.1, ac.2.1, div_neg]
  have h_step_2878 : D (aux_sym_165 D (b 2 / b 3) / lam D b) / lam D b =
      aux_sym_364 D (aux_sym_648 b) 1 + aux_sym_165 D (b 2 / b 3) / lam D b - (aux_sym_165 D (b 2 / b 3) / lam D b) ^ 2 := by
    unfold aux_sym_364; rw [h_step_19624, hL', map_neg, neg_div_neg_eq]; ring
  have h_step_19227 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
      lam D b * (1 - aux_sym_165 D (b 2 / b 3) / lam D b) := by
    have e : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = aux_sym_165 D (b 1 / b 2) := by
      unfold lam; rw [aux_sym_2220.2.1, aux_sym_2220.2.2.2]
    rw [e, mul_sub, mul_one, mul_div_cancel₀ _ hl, eq_of_derivation_lem_103 D _ _ (hb 1) (hb 2)]
    unfold lam
    rw [eq_of_derivation_lem_103 D _ _ (hb 1) (hb 3), eq_of_derivation_lem_103 D _ _ (hb 2) (hb 3)]
    ring
  have h_step_54861 : t * θ ≤ aux_sym_8306 N D δ b ω ω' t θ := le_max_left _ _
  have h_step_34086 : auxDef_5581 N (aux_sym_648 b) = 0 := by
    unfold auxDef_5581; simp only [h_step_27741, lt_self_iff_false, ↓reduceIte]
  have h_step_12827 : ω' * N (aux_sym_3429 D δ (aux_sym_648 b) 0) ≤ aux_sym_8306 N D δ b ω ω' t θ := by
    unfold aux_sym_8306; rw [h_step_34086]; exact (le_max_right _ _).trans (le_max_right _ _)
  generalize hL : lam D b = L at *
  generalize h_step_20935 : aux_sym_165 D (b 2 / b 3) / L = aux_sym_1948 at *
  generalize hT : aux_sym_6470 D b = T at *
  have h_step_42117 : N aux_sym_1948 < 1 := by rw [h_step_19624, AbsoluteValue.map_neg] at h_step_1343; exact h_step_1343
  obtain ⟨hu1, -⟩ := aux_eq_lem_10758 N hN aux_sym_1948 h_step_42117
  have aux_sym_8036 : 1 - aux_sym_1948 ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have hu2 : N ((1 - aux_sym_1948) ^ 2) = 1 := by rw [map_pow, hu1, one_pow]
  have h7 := aux_eq_lem_11615 N hN (ht ▸ aux_sym_799)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have h_step_28498 : ω' * N aux_sym_1948 ≤ κ * θ := by
    have := h_step_33940; rwa [h_step_19624, AbsoluteValue.map_neg] at this
  have h_step_14374 : ω' * N (aux_sym_1948 ^ 2) ≤ κ * θ := by
    rw [pow_two]; exact aux_le_lem_7831 N _ _ _ _ h_step_22505 h_step_28498 h_step_42117.le
  have hz' : ω' * N (aux_sym_364 D (aux_sym_648 b) 1) ≤ κ * θ := by
    have := h_step_6674; simp only [h_step_27741, lt_self_iff_false, ↓reduceIte] at this; exact this
  have h_step_37703 : ω' * N (D aux_sym_1948 / L) ≤ κ * θ := by
    rw [h_step_2878]
    exact aux_le_lem_7801 N hN _ _ _ _ h_step_22505 (aux_le_lem_9735 N hN _ _ _ _ h_step_22505 hz' h_step_28498) h_step_14374
  have aux_sym_2909 : ∀ x, aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) = T / (1 - aux_sym_1948) ∧
      aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) x =
        (aux_sym_364 D b x - T * aux_sym_1948 + T * (D aux_sym_1948 / L) / (1 - aux_sym_1948)) / (1 - aux_sym_1948) ^ 2 := by
    intro x
    have := (sum_ne_zero_of_derivation_lem_2 D δ b x hb (by rw [hL]; exact hl)).2.2.1
    rw [hL, h_step_20935, hT] at this
    exact this aux_sym_8036
  have h_step_10103 : ω * N (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by
    rw [(aux_sym_2909 0).1, map_div₀, hu1, div_one]; exact hSt
  have hzb : ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) → ω * N (aux_sym_364 D b x) ≤ κ * θ := by
    intro x hx
    by_cases he : N (b 0) = N (b 1)
    · have hx1 : N x ≤ 1 := by
        rcases hx with rfl | ⟨-, h⟩
        · exact hc1
        · exact h
      have aux_sym_10234 := h_step_40194
      simp only [he, lt_self_iff_false, ↓reduceIte] at aux_sym_10234
      have aux_sym_9572 := (h_step_19049 he).1
      have e : aux_sym_364 D b x = aux_sym_364 D b 1 + T * ((x - 1) * T) := by unfold aux_sym_364; rw [hT]; ring
      rw [e]
      refine aux_le_lem_9735 N hN _ _ _ _ hω aux_sym_10234 (aux_le_lem_7831 N _ _ _ _ hω hSt ?_)
      rw [map_mul]
      have : N (x - 1) ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hx1 le_rfl)
      nlinarith [N.nonneg (x - 1), N.nonneg T]
    · have hx' : x = c := hx.resolve_right (fun h => he h.1)
      have hc' : c = 1 / 7 := hc.resolve_right (fun h => he h.2)
      have hlt : N (b 0) < N (b 1) := lt_of_le_of_ne aux_sym_3145 he
      have aux_sym_10234 := h_step_40194
      simp only [hlt, ↓reduceIte] at aux_sym_10234
      rw [hx', hc']; exact aux_sym_10234
  have h_step_45611 : ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω * N (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) x) ≤ κ * θ := by
    intro x hx
    rw [(aux_sym_2909 x).2, map_div₀, hu2, div_one]
    refine aux_le_lem_9735 N hN _ _ _ _ hω (aux_le_lem_7801 N hN _ _ _ _ hω (hzb x hx)
      (aux_le_lem_7831 N _ _ _ _ hω hSt h_step_42117.le)) ?_
    rw [mul_div_assoc, map_mul, map_div₀, hu1, div_one, ← mul_assoc]
    calc ω * N T * N (D aux_sym_1948 / L) ≤ κ * ω' * N (D aux_sym_1948 / L) :=
          mul_le_mul_of_nonneg_right h_step_3736 (N.nonneg _)
      _ = κ * (ω' * N (D aux_sym_1948 / L)) := by ring
      _ ≤ κ * (κ * θ) := mul_le_mul_of_nonneg_left h_step_37703 h_step_18868
      _ ≤ 1 * (κ * θ) := mul_le_mul_of_nonneg_right hκ.le (mul_nonneg h_step_18868 hθ.le)
      _ = κ * θ := one_mul _
  have hF := le_of_derivation_lem_79 D N hN δ hδ b c hb (by rw [hL]; exact hl) (by rw [hL, h_step_20935]; exact h_step_42117)
    hc1 h2
  rw [hL, h_step_20935, hT] at hF
  have h_step_6836 := (ne_zero_of_derivation_lem_25 D N hN δ hδ).2.2.2.2.2.2 b hb (by rw [hL]; exact hl)
  rw [hL, h_step_20935] at h_step_6836
  have h_step_14397 : ω' * N (aux_sym_4646 D δ (b 1 / b 3) aux_sym_1948) ≤ aux_sym_8306 N D δ b ω ω' t θ := by
    have e : aux_sym_4646 D δ (b 1 / b 3) aux_sym_1948 =
        (aux_sym_4646 D δ (b 1 / b 3) aux_sym_1948 + aux_sym_3429 D δ (aux_sym_648 b) 0) - aux_sym_3429 D δ (aux_sym_648 b) 0 := by ring
    rw [e]
    refine aux_le_lem_7801 N hN _ _ _ _ h_step_22505 ?_ h_step_12827
    calc ω' * N (aux_sym_4646 D δ (b 1 / b 3) aux_sym_1948 + aux_sym_3429 D δ (aux_sym_648 b) 0)
        ≤ ω' * (t * max (N aux_sym_1948) (N (D aux_sym_1948 / L))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left h_step_6836 h_step_22505
      _ = t * max (ω' * N aux_sym_1948) (ω' * N (D aux_sym_1948 / L)) := by
          rw [← mul_max_of_nonneg _ _ h_step_22505]; ring
      _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le h_step_28498 h_step_37703) t0
      _ ≤ t * θ := mul_le_mul_of_nonneg_left (by nlinarith) t0
      _ ≤ _ := h_step_54861
  have h_step_9400 : ω * N (T * aux_sym_4646 D δ (b 1 / b 3) aux_sym_1948 / (1 - aux_sym_1948) ^ 2) ≤
      κ * aux_sym_8306 N D δ b ω ω' t θ := by
    rw [map_div₀, hu2, div_one, map_mul, ← mul_assoc]
    calc ω * N T * N (aux_sym_4646 D δ (b 1 / b 3) aux_sym_1948) ≤ κ * ω' * N (aux_sym_4646 D δ (b 1 / b 3) aux_sym_1948) :=
          mul_le_mul_of_nonneg_right h_step_3736 (N.nonneg _)
      _ = κ * (ω' * N (aux_sym_4646 D δ (b 1 / b 3) aux_sym_1948)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_14397 h_step_18868
  have h_step_46593 : ω * N (aux_sym_3429 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - aux_sym_3429 D δ b c / (1 - aux_sym_1948) -
        T * aux_sym_4646 D δ (b 1 / b 3) aux_sym_1948 / (1 - aux_sym_1948) ^ 2 -
        aux_sym_4646 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      κ * aux_sym_8306 N D δ b ω ω' t θ := by
    calc _ ≤ ω * (t * max (N T) (N (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left hF hω
      _ = t * max (ω * N T) (ω * N (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c)) := by
          rw [← mul_max_of_nonneg _ _ hω]; ring
      _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le hSt (h_step_45611 c (Or.inl rfl))) t0
      _ = κ * (t * θ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_54861 h_step_18868
  have hlast : ω * N (aux_sym_4646 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
      (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      κ * aux_sym_8306 N D δ b ω ω' t θ := by
    rw [mul_comm (aux_sym_4646 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
    exact aux_le_lem_2703 N ω κ θ t _ _ _ hω h_step_18868 hθ
      (aux_le_lem_7801 N hN _ _ _ _ hω (h_step_45611 c (Or.inl rfl)) h_step_10103) h_step_534 h_step_54861
  have hcc : ω * N ((aux_sym_3429 D δ b c - aux_sym_3429 D δ b (auxDef_5581 N b)) / (1 - aux_sym_1948)) ≤
      κ * aux_sym_8306 N D δ b ω ω' t θ := by
    rw [map_div₀, hu1, div_one]
    unfold auxDef_5581
    by_cases hlt : N (b 0) < N (b 1)
    · have hc' : c = 1 / 7 := hc.resolve_right (fun h => (ne_of_lt hlt) h.2)
      simp only [hlt, ↓reduceIte, hc', sub_self, map_zero, mul_zero]
      exact mul_nonneg h_step_18868 (le_trans (mul_nonneg t0 hθ.le) h_step_54861)
    · have he : N (b 0) = N (b 1) := le_antisymm aux_sym_3145 (not_lt.mp hlt)
      simp only [hlt, ↓reduceIte]
      have e : aux_sym_3429 D δ b c - aux_sym_3429 D δ b 0 = T * (c * (2 * aux_sym_8124 D δ b)) := by
        unfold aux_sym_3429; rw [hT]; ring
      rw [e]
      refine aux_le_lem_2703 N ω κ θ t _ _ _ hω h_step_18868 hθ hSt ?_ h_step_54861
      rw [map_mul]
      calc N c * N (2 * aux_sym_8124 D δ b) ≤ 1 * t := mul_le_mul hc1 (h_step_19049 he).2 (N.nonneg _) zero_le_one
        _ = t := one_mul t
  refine ⟨h_step_19227, h_step_42117, (aux_sym_2909 0).1, h_step_45611, ?_⟩
  have e : aux_sym_3429 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - aux_sym_3429 D δ b (auxDef_5581 N b) / (1 - aux_sym_1948) =
      (aux_sym_3429 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - aux_sym_3429 D δ b c / (1 - aux_sym_1948) -
        T * aux_sym_4646 D δ (b 1 / b 3) aux_sym_1948 / (1 - aux_sym_1948) ^ 2 -
        aux_sym_4646 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
      (aux_sym_3429 D δ b c - aux_sym_3429 D δ b (auxDef_5581 N b)) / (1 - aux_sym_1948) +
      T * aux_sym_4646 D δ (b 1 / b 3) aux_sym_1948 / (1 - aux_sym_1948) ^ 2 +
      aux_sym_4646 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
              (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) := by
    ring
  rw [e]
  exact aux_le_lem_9735 N hN _ _ _ _ hω (aux_le_lem_9735 N hN _ _ _ _ hω
    (aux_le_lem_9735 N hN _ _ _ _ hω h_step_46593 hcc) h_step_9400) hlast

theorem aux_eq_lem_10282 {F : Type} (b : Fin 4 → F) :
    ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 ∧
    ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 2 := by
  simp [Equiv.swap_apply_def]

theorem le_of_derivation_lem_137 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : auxDef_10858 N δ)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (t : ℝ) (ht : N 2 = t) (hl : lam D b ≠ 0)
    (aux_sym_7560 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0)
    (hT : aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 - aux_sym_165 D (b 2 / b 3) / lam D b) = aux_sym_6470 D b)
    (aux_sym_9572 : N (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ 1) (hj : N (2 * aux_sym_8124 D δ b) ≤ t)
    (hm : N (aux_sym_4646 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t) :
    N (2 * aux_sym_8124 D δ (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ t := by
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  by_cases h2 : (2 : F) = 0
  · rw [h2, zero_mul, map_zero]; exact t0
  have aux_sym_2220 := aux_eq_lem_2331 b
  have hb2 : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have e1 := eq_of_derivation_lem_626 D δ b hb hl h2
  have e2 := eq_of_derivation_lem_626 D δ _ hb2 aux_sym_7560 h2
  rw [aux_sym_2220.1, aux_sym_2220.2.1, aux_sym_2220.2.2.2] at e2
  have h0 := hb 0; have h1 := hb 1; have h2' := hb 2; have h3 := hb 3
  have hl' := hl
  unfold lam aux_sym_165 at hl'
  have hD : D (b 1 / b 3) ≠ 0 := fun h => hl' (by rw [h, zero_div])
  have h_step_14397 : aux_sym_4646 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) =
      δ (b 2 / b 3) / (b 2 / b 3) -
        δ (b 1 / b 3) / (b 1 / b 3) * (aux_sym_165 D (b 2 / b 3) / lam D b) := by
    unfold aux_sym_4646 lam aux_sym_165
    field_simp
    try ring
  have hE : δ (b 1 / b 3) / (b 1 / b 3) - δ (b 1 / b 2) / (b 1 / b 2) -
      δ (b 2 / b 3) / (b 2 / b 3) =
      (δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
        (b 1 / b 2 * (b 2 / b 3)) := by
    field_simp
    try ring
  have key : 2 * aux_sym_8124 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) = 2 * aux_sym_8124 D δ b +
      aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) * (aux_sym_4646 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) +
      aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) *
        ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
          (b 1 / b 2 * (b 2 / b 3))) := by
    rw [e1, e2, h_step_14397, ← hT]
    linear_combination aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) * hE
  have hd := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
  rw [show b 1 / b 2 * (b 2 / b 3) = b 1 / b 3 by field_simp, ht] at hd
  have h_step_8288 : N ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
      (b 1 / b 2 * (b 2 / b 3))) ≤ t := by
    rw [map_div₀, div_le_iff₀ (N.pos (mul_ne_zero (div_ne_zero h1 h2') (div_ne_zero h2' h3))),
      map_mul]
    exact hd
  rw [key]
  refine (hN _ _).trans (max_le ((hN _ _).trans (max_le hj ?_)) ?_)
  · rw [map_mul]
    nlinarith [N.nonneg (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)),
      N.nonneg (aux_sym_4646 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
  · rw [map_mul]
    nlinarith [N.nonneg (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)),
      N.nonneg ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
        (b 1 / b 2 * (b 2 / b 3)))]

theorem of_derivation_sum_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ δ' : F → F) (hδ : auxDef_10858 N δ)
    (aux_sym_5513 : auxDef_10858 N δ') (hφ : ∃ φ : F, ∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g)
    (b : Fin 4 → F) (hs : ∑ i, b i = 0) (hb : ∀ i, b i ≠ 0) (aux_sym_3145 : N (b 0) ≤ N (b 1))
    (h23 : N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht : N 2 = t) (aux_sym_799 : t < 1) (hθ : 0 < θ)
    (h_step_21041 : θ < 1 ∧ 0 < t) (h_step_18868 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω) (h_step_22505 : 0 ≤ ω')
    (hS : AuxNs6858 N D δ b ω ω' t θ κ) (hS' : AuxNs6858 N D δ (aux_sym_648 b) ω' ω t θ κ)
    (π : Equiv.Perm (Fin 4))
    (hπ : (π = Equiv.swap 2 3 ∧ N (b 2) = N (b 3)) ∨
      (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ N (b 0) = N (b 1) ∧ N (b 2) = N (b 3))) (c : F)
    (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) (h2 : (2 : F) ≠ 0) :
    max (ω * N (aux_sym_3429 D δ' (b ∘ π) c)) (κ * aux_sym_8306 N D δ b ω ω' t θ) =
      max (ω * N (aux_sym_3429 D δ b (auxDef_5581 N b))) (κ * aux_sym_8306 N D δ b ω ω' t θ) := by
  obtain ⟨φ, hφ⟩ := hφ
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  have h7 := aux_eq_lem_11615 N hN (ht ▸ aux_sym_799)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have h_step_54861 : t * θ ≤ aux_sym_8306 N D δ b ω ω' t θ := le_max_left _ _
  have h23 : N (b 2) = N (b 3) := by rcases hπ with ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact h
  obtain ⟨h_step_19227, h_step_42117, h_step_28656, h_step_45611, h_step_20283⟩ :=
    le_of_derivation_lem_102 D N hN δ hδ b hb aux_sym_3145 t θ κ ω ω' ht aux_sym_799 hθ h_step_18868 hκ hω h_step_22505 hS hS' h23 c hc h2
  have hl := hS.1
  obtain ⟨hu1, -⟩ := aux_eq_lem_10758 N hN _ h_step_42117
  have aux_sym_8036 : 1 - aux_sym_165 D (b 2 / b 3) / lam D b ≠ 0 := fun h => by
    rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have aux_sym_7560 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := by rw [h_step_19227]; exact mul_ne_zero hl aux_sym_8036
  have hb2 : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have h_step_39525 : N (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) = N (aux_sym_6470 D b) := by
    rw [h_step_28656, map_div₀, hu1, div_one]
  have h_step_52846 : ω * N (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by rw [h_step_39525]; exact hS.2.1
  have h_step_29065 := (ne_zero_of_derivation_lem_25 D N hN δ hδ).2.2.2.2.2.1 δ' φ
  rcases hπ with ⟨rfl, -⟩ | ⟨rfl, h_step_2163, -⟩
  · have h_step_1806 : ω * N (aux_sym_3429 D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c -
        aux_sym_3429 D δ b (auxDef_5581 N b) / (1 - aux_sym_165 D (b 2 / b 3) / lam D b)) ≤ κ * aux_sym_8306 N D δ b ω ω' t θ := by
      have e : aux_sym_3429 D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c -
          aux_sym_3429 D δ b (auxDef_5581 N b) / (1 - aux_sym_165 D (b 2 / b 3) / lam D b) =
          (aux_sym_3429 D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c - aux_sym_3429 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c) +
          (aux_sym_3429 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
            aux_sym_3429 D δ b (auxDef_5581 N b) / (1 - aux_sym_165 D (b 2 / b 3) / lam D b)) := by ring
      rw [e]
      refine aux_le_lem_9735 N hN _ _ _ _ hω ?_ h_step_20283
      calc _ ≤ ω * (t * max (N (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)))
              (N (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c))) := by
            rw [← ht]; exact mul_le_mul_of_nonneg_left (h_step_29065 _ c hφ hb2 aux_sym_7560 hc1) hω
        _ = t * max (ω * N (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)))
              (ω * N (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) c)) := by
            rw [← mul_max_of_nonneg _ _ hω]; ring
        _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le h_step_52846 (h_step_45611 c (Or.inl rfl))) t0
        _ = κ * (t * θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h_step_54861 h_step_18868
    rw [aux_eq_lem_4665 N hN ω _ _ _ hω h_step_1806, map_div₀, hu1, div_one]
  · have hcomp : b ∘ ⇑(Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) =
        (b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1 := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    rw [hcomp]
    have aux_sym_2220 := aux_eq_lem_2331 b
    have h_step_13790 := aux_eq_lem_10282 b
    have aux_sym_10464 : N (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) < 1 := h_step_39525 ▸ (hS.2.2.2.1 h_step_2163).1
    obtain ⟨-, hv1⟩ := aux_eq_lem_10758 N hN _ aux_sym_10464
    have hne1 : 1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := fun h => by
      rw [h, map_zero] at hv1; exact zero_ne_one hv1
    have aux_sym_3543 : N ((1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) = 1 := by
      rw [map_pow, hv1, one_pow]
    have aux_sym_2752 := (sum_ne_zero_of_derivation_lem_2 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c hb2 aux_sym_7560).2.1 hne1
    have h_step_34830 : ω * N (aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) 1) ≤ κ * θ :=
      h_step_45611 1 (Or.inr ⟨h_step_2163, by simp⟩)
    have hq : ω * N (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
        (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤ κ * θ := by
      rw [map_div₀, hv1, div_one]; exact h_step_52846
    have aux_sym_5980 : N (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
        (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤ 1 := by
      rw [map_div₀, hv1, div_one]; exact aux_sym_10464.le
    have aux_sym_7610 : N (c - 1) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hc1 le_rfl)
    have h_step_46983 : ω * N (aux_sym_364 D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c) ≤
        κ * θ := by
      rw [aux_sym_2752.2]
      refine aux_le_lem_9735 N hN _ _ _ _ hω ?_ ?_
      · rw [AbsoluteValue.map_neg, map_div₀, map_pow, hv1, one_pow, div_one]; exact h_step_34830
      · rw [show (c - 1) * (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
            (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ^ 2 =
            aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) / (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) *
            ((c - 1) * (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
              (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)))) by ring]
        refine aux_le_lem_7831 N _ _ _ _ hω hq ?_
        rw [map_mul]; nlinarith [N.nonneg (c - 1), N.nonneg (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
              (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)))]
    have h_step_6902 : ω * N (aux_sym_6470 D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1)) ≤
        κ * θ := by
      rw [aux_sym_2752.1, AbsoluteValue.map_neg]; exact hq
    have h_step_27671 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) =
        lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) := by
      have e1 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) =
          aux_sym_165 D (b 0 / b 2) := by unfold lam; rw [h_step_13790.1, h_step_13790.2]
      have e2 : aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) =
          aux_sym_165 D (b 0 / b 1) / lam D (b ∘ Equiv.swap (2 : Fin 4) 3) := by
        unfold aux_sym_6470; rw [aux_sym_2220.1, aux_sym_2220.2.1]
      have aux_sym_7858 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = aux_sym_165 D (b 1 / b 2) := by
        unfold lam; rw [aux_sym_2220.2.1, aux_sym_2220.2.2.2]
      rw [e1, e2, mul_add, mul_one, mul_div_cancel₀ _ aux_sym_7560, aux_sym_7858, eq_of_derivation_lem_103 D _ _ (hb 0) (hb 2),
        eq_of_derivation_lem_103 D _ _ (hb 1) (hb 2), eq_of_derivation_lem_103 D _ _ (hb 0) (hb 1)]
      ring
    have h_step_12317 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
      rw [h_step_27671]; exact mul_ne_zero aux_sym_7560 hne1
    have h_step_52102 : ∀ i, ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) i ≠ 0 :=
      fun i => hb _
    have hj2 : N (2 * aux_sym_8124 D δ (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ t :=
      le_of_derivation_lem_137 D N hN δ hδ b hb t ht hl aux_sym_7560 (by rw [h_step_28656, div_mul_cancel₀ _ aux_sym_8036])
        aux_sym_10464.le (hS.2.2.2.1 h_step_2163).2 (hS.2.2.2.2 h23).1
    have hE := le_of_derivation_lem_105 D N hN δ hδ (b ∘ Equiv.swap (2 : Fin 4) 3) c c hb2 aux_sym_7560 aux_sym_10464 hc1
      (N.pos h2)
    have h_step_42392 : ω * N (D (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
        (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
        (c + c) * aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by
      refine aux_le_lem_9735 N hN _ _ _ _ hω ?_ ?_
      · rw [← div_div, map_div₀, hv1, div_one]
        have e : D (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) / lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
            aux_sym_364 D (b ∘ Equiv.swap (2 : Fin 4) 3) 1 - aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) -
              aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) * aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3) := by
          unfold aux_sym_364; ring
        rw [e]
        exact aux_le_lem_7801 N hN _ _ _ _ hω (aux_le_lem_7801 N hN _ _ _ _ hω h_step_34830 h_step_52846)
          (aux_le_lem_7831 N _ _ _ _ hω h_step_52846 aux_sym_10464.le)
      · rw [mul_comm (c + c)]
        refine aux_le_lem_7831 N _ _ _ _ hω h_step_52846 ((hN _ _).trans (max_le hc1 hc1))
    have h_step_1806 : ω * N (aux_sym_3429 D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
        -(aux_sym_3429 D δ b (auxDef_5581 N b) / (1 - aux_sym_165 D (b 2 / b 3) / lam D b)) /
          (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) ≤ κ * aux_sym_8306 N D δ b ω ω' t θ := by
      have e : aux_sym_3429 D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
          -(aux_sym_3429 D δ b (auxDef_5581 N b) / (1 - aux_sym_165 D (b 2 / b 3) / lam D b)) /
            (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 =
          (aux_sym_3429 D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
            aux_sym_3429 D δ ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c) +
          (aux_sym_3429 D δ ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c +
            (aux_sym_3429 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - 2 * aux_sym_8124 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) *
              (D (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
                  (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
                (c + c) * aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3))) /
              (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) +
          2 * aux_sym_8124 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) *
              (D (aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
                  (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
                (c + c) * aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
              (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 -
          (aux_sym_3429 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
            aux_sym_3429 D δ b (auxDef_5581 N b) / (1 - aux_sym_165 D (b 2 / b 3) / lam D b)) /
              (1 + aux_sym_6470 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 := by ring
      rw [e]
      have aux_sym_4595 : ∀ z a a' : F, N z ≤ N 2 * max (N a) (N a') →
          ω * N a ≤ κ * θ → ω * N a' ≤ κ * θ → ω * N z ≤ κ * aux_sym_8306 N D δ b ω ω' t θ := by
        intro z a a' h ha ha'
        calc ω * N z ≤ ω * (t * max (N a) (N a')) := by
              rw [← ht]; exact mul_le_mul_of_nonneg_left h hω
          _ = t * max (ω * N a) (ω * N a') := by rw [← mul_max_of_nonneg _ _ hω]; ring
          _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le ha ha') t0
          _ = κ * (t * θ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h_step_54861 h_step_18868
      refine aux_le_lem_7801 N hN _ _ _ _ hω (aux_le_lem_9735 N hN _ _ _ _ hω
        (aux_le_lem_9735 N hN _ _ _ _ hω ?_ ?_) ?_) ?_
      · exact aux_sym_4595 _ _ _ (h_step_29065 _ c hφ h_step_52102 h_step_12317 hc1) h_step_6902 h_step_46983
      · exact aux_sym_4595 _ _ _ hE h_step_52846 h_step_46983
      · rw [map_div₀, aux_sym_3543, div_one, mul_comm (2 * aux_sym_8124 D δ (b ∘ Equiv.swap (2 : Fin 4) 3))]
        exact aux_le_lem_2703 N ω κ θ t _ _ _ hω h_step_18868 hθ h_step_42392 hj2 h_step_54861
      · rw [map_div₀, aux_sym_3543, div_one]; exact h_step_20283
    rw [aux_eq_lem_4665 N hN ω _ _ _ hω h_step_1806, map_div₀, aux_sym_3543, div_one, AbsoluteValue.map_neg,
      map_div₀, hu1, div_one]


theorem aux_eq_lem_8707 {F : Type} (b : Fin 4 → F) : aux_sym_648 (aux_sym_648 b) = b := by
  funext i; fin_cases i <;> rfl

theorem eq_of_valuation_lem_450 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_9590 w (aux_sym_648 b) = aux_sym_648 (aux_sym_9590 w b) := by
  funext i
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    fin_cases i <;> simp [aux_sym_9590, aux_sym_648, h1, h3, Equiv.swap_apply_def]

theorem eq_of_valuation_lem_11 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    (∃ σ : Perm (Fin 4), aux_sym_9590 w v = v ∘ σ) ∧ ∃ σ : Perm (Fin 4), aux_sym_648 (aux_sym_9590 w v) = v ∘ σ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), aux_sym_9590 w v = v ∘ σ := ⟨_ * _, rfl⟩
  refine ⟨⟨σ, hσ⟩, σ * (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3), ?_⟩
  have e : aux_sym_648 (aux_sym_9590 w v) =
      aux_sym_9590 w v ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4)) := by
    funext i; fin_cases i <;> simp [aux_sym_648, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  rw [e, hσ]; rfl

theorem iff_of_valuation_lem_14 {F : Type} [Field F] (w : Valuation F Γ) (aux_sym_1338 : ∀ g, aux_sym_9748 (w g) = 0)
    (a b : F) : w a < w b ↔ aux_decl_53 (w a) < aux_decl_53 (w b) := by
  obtain ⟨-, -, -, h0, hz, -, hlt, -, -, h_step_23839, -⟩ := valuation_derivation_iff_lem
  refine ⟨fun hab => ?_, hlt _ _⟩
  by_contra hc
  push_neg at hc
  have hb : w b ≠ 0 := (lt_of_le_of_lt zero_le hab).ne'
  by_cases ha : w a = 0
  · rw [ha, (hz 0).mpr rfl] at hc
    exact hb ((hz _).mp (le_antisymm hc (h0 _)))
  · exact absurd (h_step_23839 _ _ hb ha (by rw [aux_sym_1338, aux_sym_1338]) hc) (not_le.mpr hab)

theorem le_of_valuation_lem_119 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (aux_sym_9590 w b 0) ≤ w (aux_sym_9590 w b 1) ∧ w (aux_sym_9590 w b 2) ≤ w (aux_sym_9590 w b 3) := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    simp [aux_sym_9590, h1, h3, Equiv.swap_apply_def] <;>
    exact ⟨by first | exact h1.le | exact not_lt.mp h1, by first | exact h3.le | exact not_lt.mp h3⟩

theorem aux_eq_lem_6026 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (a ^ 4) (b ^ 4) = max a b ^ 4 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 4)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 4)]

theorem le_of_valuation_lem_465 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    0 ≤ wt w b := by
  obtain ⟨-, -, -, h0, -⟩ := valuation_derivation_iff_lem
  exact div_nonneg (Real.rpow_nonneg (mul_nonneg (h0 _) (h0 _)) _) (Real.rpow_nonneg (h0 _) _)

theorem lt_of_valuation_derivation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) :
    aux_decl_53 (aux_sym_9215 D w δ v) =
      (wt w v * aux_decl_53 (w (aux_sym_3429 D δ v (if w (v 0) < w (v 1) then 1 / 7 else 0)))) ^ 4 := by
  obtain ⟨hmul, aux_sym_2075, aux_sym_5406, h0, -⟩ := valuation_derivation_iff_lem
  have hx := mul_nonneg (h0 (w (v 0))) (h0 (w (v 1)))
  have hy := h0 (aux_sym_4 w v)
  have e1 : ((aux_decl_53 (w (v 0)) * aux_decl_53 (w (v 1))) ^ (1 / 4 : ℝ)) ^ 4 = aux_decl_53 (w (v 0)) * aux_decl_53 (w (v 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have e2 : (aux_decl_53 (aux_sym_4 w v) ^ (1 / 2 : ℝ)) ^ 4 = aux_decl_53 (aux_sym_4 w v) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  unfold aux_sym_9215 wt
  rw [aux_sym_2075, map_mul, map_mul, map_pow, hmul, hmul, aux_sym_5406, aux_sym_5406, mul_pow, div_pow, e1, e2]
  ring

theorem eq_of_valuation_lem_61 {F : Type} [Field F] (w w' : Valuation F Γ)
    (aux_sym_2965 : ∀ g, aux_decl_53 (w' g) = aux_decl_53 (w g)) (aux_sym_1338 : ∀ g, aux_sym_9748 (w g) = 0) (b : Fin 4 → F) :
    ∃ π : Perm (Fin 4), aux_sym_9590 w' b = aux_sym_9590 w b ∘ π ∧
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ aux_decl_53 (w (aux_sym_9590 w b 0)) = aux_decl_53 (w (aux_sym_9590 w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ aux_decl_53 (w (aux_sym_9590 w b 2)) = aux_decl_53 (w (aux_sym_9590 w b 3))) ∨
        (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ aux_decl_53 (w (aux_sym_9590 w b 0)) = aux_decl_53 (w (aux_sym_9590 w b 1)) ∧
          aux_decl_53 (w (aux_sym_9590 w b 2)) = aux_decl_53 (w (aux_sym_9590 w b 3))))) := by
  obtain ⟨-, -, -, -, -, hmono, hlt, -⟩ := valuation_derivation_iff_lem
  have hA : ∀ i j, w (b i) < w (b j) → w' (b i) < w' (b j) := fun i j h =>
    hlt _ _ (by rw [aux_sym_2965, aux_sym_2965]; exact (iff_of_valuation_lem_14 w aux_sym_1338 _ _).mp h)
  have hB : ∀ i j, w' (b i) < w' (b j) → ¬ w (b i) < w (b j) →
      aux_decl_53 (w (b i)) = aux_decl_53 (w (b j)) := fun i j h h' => by
    have e1 := hmono _ _ h.le
    rw [aux_sym_2965, aux_sym_2965] at e1
    exact le_antisymm e1 (hmono _ _ (not_lt.mp h'))
  by_cases h1 : w (b 1) < w (b 0)
  · have h_step_48525 := hA _ _ h1
    by_cases h3 : w (b 3) < w (b 2)
    · have h_step_54981 := hA _ _ h3
      exact ⟨1, by funext i; fin_cases i <;> simp [aux_sym_9590, h1, h_step_48525, h3, h_step_54981], Or.inl (Or.inl rfl)⟩
    · by_cases h_step_54981 : w' (b 3) < w' (b 2)
      · have e := hB _ _ h_step_54981 h3
        exact ⟨Equiv.swap 2 3, by
          funext i; fin_cases i <;> simp [aux_sym_9590, h1, h_step_48525, h3, h_step_54981, Equiv.swap_apply_def],
          Or.inr (Or.inl ⟨rfl, by simp [aux_sym_9590, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
      · exact ⟨1, by funext i; fin_cases i <;> simp [aux_sym_9590, h1, h_step_48525, h3, h_step_54981], Or.inl (Or.inl rfl)⟩
  · by_cases h_step_48525 : w' (b 1) < w' (b 0)
    · have e1 := hB _ _ h_step_48525 h1
      by_cases h3 : w (b 3) < w (b 2)
      · have h_step_54981 := hA _ _ h3
        exact ⟨Equiv.swap 0 1, by
          funext i; fin_cases i <;> simp [aux_sym_9590, h1, h_step_48525, h3, h_step_54981, Equiv.swap_apply_def],
          Or.inl (Or.inr ⟨rfl, by simp [aux_sym_9590, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
      · by_cases h_step_54981 : w' (b 3) < w' (b 2)
        · have e := hB _ _ h_step_54981 h3
          exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [aux_sym_9590, h1, h_step_48525, h3, h_step_54981, Equiv.swap_apply_def],
            Or.inr (Or.inr ⟨rfl, by simp [aux_sym_9590, h1, h3, Equiv.swap_apply_def, e1],
              by simp [aux_sym_9590, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨Equiv.swap 0 1, by
            funext i; fin_cases i <;> simp [aux_sym_9590, h1, h_step_48525, h3, h_step_54981, Equiv.swap_apply_def],
            Or.inl (Or.inr ⟨rfl, by simp [aux_sym_9590, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
    · by_cases h3 : w (b 3) < w (b 2)
      · have h_step_54981 := hA _ _ h3
        exact ⟨1, by funext i; fin_cases i <;> simp [aux_sym_9590, h1, h_step_48525, h3, h_step_54981], Or.inl (Or.inl rfl)⟩
      · by_cases h_step_54981 : w' (b 3) < w' (b 2)
        · have e := hB _ _ h_step_54981 h3
          exact ⟨Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [aux_sym_9590, h1, h_step_48525, h3, h_step_54981, Equiv.swap_apply_def],
            Or.inr (Or.inl ⟨rfl, by simp [aux_sym_9590, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨1, by funext i; fin_cases i <;> simp [aux_sym_9590, h1, h_step_48525, h3, h_step_54981],
            Or.inl (Or.inl rfl)⟩

theorem eq_zero_of_valuation_derivation_lem_22 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (aux_sym_2965 : ∀ g, aux_decl_53 (w' g) = aux_decl_53 (w g)) (aux_sym_1338 : ∀ g, aux_sym_9748 (w g) = 0)
    (δ' : F → F) (b : Fin 4 → F) :
    ∃ π : Perm (Fin 4), ∃ c : F,
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ aux_decl_53 (w (aux_sym_9590 w b 0)) = aux_decl_53 (w (aux_sym_9590 w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ aux_decl_53 (w (aux_sym_9590 w b 2)) = aux_decl_53 (w (aux_sym_9590 w b 3))) ∨
        (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ aux_decl_53 (w (aux_sym_9590 w b 0)) = aux_decl_53 (w (aux_sym_9590 w b 1)) ∧
          aux_decl_53 (w (aux_sym_9590 w b 2)) = aux_decl_53 (w (aux_sym_9590 w b 3))))) ∧
      (c = 1 / 7 ∨ (c = 0 ∧ aux_decl_53 (w (aux_sym_9590 w b 0)) = aux_decl_53 (w (aux_sym_9590 w b 1)))) ∧
      aux_decl_53 (aux_sym_9215 D w' δ' (aux_sym_9590 w' b)) = (wt w (aux_sym_9590 w b) * aux_decl_53 (w (aux_sym_3429 D δ' (aux_sym_9590 w b ∘ π) c))) ^ 4 := by
  obtain ⟨-, -, -, -, -, hmono, -, -, -, -, -, -, -, hnA, -⟩ := valuation_derivation_iff_lem
  obtain ⟨π, h_step_33904, hπ⟩ := eq_of_valuation_lem_61 w w' aux_sym_2965 aux_sym_1338 b
  have hs' := (le_of_valuation_lem_119 w' b).1
  rw [h_step_33904] at hs'
  set B := aux_sym_9590 w b with h_step_18648
  have h_step_12413 : aux_decl_53 (w' (B (π 0))) * aux_decl_53 (w' (B (π 1))) = aux_decl_53 (w (B 0)) * aux_decl_53 (w (B 1)) := by
    rw [aux_sym_2965, aux_sym_2965]
    rcases hπ with (rfl | ⟨rfl, -⟩) | (⟨rfl, -⟩ | ⟨rfl, -⟩) <;>
      simp [Equiv.swap_apply_def, mul_comm]
  have h_step_47008 : aux_decl_53 (aux_sym_4 w' (B ∘ π)) = aux_decl_53 (aux_sym_4 w B) := by
    obtain ⟨⟨i, hi⟩, hle⟩ := hnA F w B
    obtain ⟨⟨j, hj⟩, hle'⟩ := hnA F w' (B ∘ π)
    apply le_antisymm
    · rw [hj, aux_sym_2965]; exact hmono _ _ (hle _)
    · rw [hi, show B i = (B ∘ π) (π.symm i) by simp, ← aux_sym_2965]; exact hmono _ _ (hle' _)
  have hwt : wt w' (B ∘ π) = wt w B := by
    unfold wt; rw [h_step_47008]; simp only [Function.comp_apply]; rw [h_step_12413]
  refine ⟨π, if w' ((B ∘ π) 0) < w' ((B ∘ π) 1) then 1 / 7 else 0, hπ, ?_, ?_⟩
  · by_cases hc : w' ((B ∘ π) 0) < w' ((B ∘ π) 1)
    · left; rw [if_pos hc]
    · right
      refine ⟨by rw [if_neg hc], ?_⟩
      have heq : w' ((B ∘ π) 0) = w' ((B ∘ π) 1) := le_antisymm hs' (not_lt.mp hc)
      have e := congrArg aux_decl_53 heq
      rw [aux_sym_2965, aux_sym_2965] at e
      rcases hπ with (rfl | ⟨rfl, h⟩) | (⟨rfl, -⟩ | ⟨rfl, h, -⟩)
      · simpa using e
      · exact h
      · simpa [Equiv.swap_apply_def] using e
      · exact h
  · rw [h_step_33904, lt_of_valuation_derivation_lem_10, hwt, aux_sym_2965]


theorem ne_zero_of_derivation_lem_12 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (L Θ : Γ)
    (hN : aux_sym_5167.AuxNs1603.auxDef_8484 u S L Θ) (aux_sym_5944 : aux_sym_5167.AuxNs1603.auxDef_7717 u S Θ) :
    ∃ Y, Y ≠ 0 ∧ aux_sym_9748 Y = 0 ∧ Y < max (aux_sym_6666 D S.aux_sym_6643 S.δ0 u) (S.aux_sym_6643 2 ^ 4 * Θ ^ 2) ∧
      ∀ d, ∀ b ∈ [u, aux_sym_648 u],
        aux_sym_6360 (max (aux_sym_7712 D (S.w d) (S.δ d) b) Y) = aux_sym_6360 (max (aux_sym_7712 D S.aux_sym_6643 S.δ0 b) Y) := by
  obtain ⟨hmul, -, aux_sym_5406, h0, -, -, hlt, hmax, hlg, -, hex, habs, happ, -, h_step_14244⟩ := valuation_derivation_iff_lem
  obtain ⟨aux_sym_799, hθ, h_step_21041, hκ, hH⟩ := sqrt_le_of_derivation_lem K F D u hu S L Θ hN aux_sym_5944
  obtain ⟨N, h_step_36854, h_step_12667⟩ := habs F S.aux_sym_6643
  set t := aux_decl_53 (S.aux_sym_6643 2) with h_step_26333
  set θ := Real.sqrt (aux_decl_53 Θ) with h_step_22209
  set κ := aux_sym_10288 t θ with h_step_34691
  have h_step_53245 : (⇑N : F → ℝ) = fun g => aux_decl_53 (S.aux_sym_6643 g) := funext h_step_12667
  have ht : N 2 = t := h_step_12667 2
  have h_step_12154 : 0 < t := h_step_21041.2
  have h_step_28070 : 0 < κ := lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _))
  have aux_sym_6035 : auxDef_10858 N S.δ0 := by rw [h_step_53245]; exact happ F S.aux_sym_6643 S.δ0 S.aux_sym_1668
  have h_step_16014 : ∀ d, auxDef_10858 N (S.δ d) := fun d => by
    have e : (fun g => aux_decl_53 (S.w d g)) = (⇑N : F → ℝ) :=
      funext fun g => (h_step_14244 K F D S d g).trans (h_step_12667 g).symm
    rw [← e]; exact happ F (S.w d) (S.δ d) (S.ap d)
  have h_step_20666 : ∀ d, ∃ φ : F, ∀ g, N (S.δ d g - S.δ0 g - φ * D g) ≤ N 2 * N g := fun d => by
    obtain ⟨φ, hφ⟩ := S.compat d
    refine ⟨φ, fun g => ?_⟩
    have e := valuation_derivation_iff_lem.2.2.2.2.2.1 _ _ (hφ g)
    rw [hmul] at e
    simpa only [h_step_12667, Nat.cast_ofNat] using e
  have h_step_52055 : ∀ B : Fin 4 → F,
      auxDef_5581 (⇑N) B = if S.aux_sym_6643 (B 0) < S.aux_sym_6643 (B 1) then (1 / 7 : F) else 0 := fun B => by
    unfold auxDef_5581; rw [h_step_12667, h_step_12667]; exact if_congr (iff_of_valuation_lem_14 S.aux_sym_6643 S.aux_sym_4058 _ _).symm rfl rfl
  have h_step_46109 : ∀ b, aux_decl_53 (aux_sym_7712 D S.aux_sym_6643 S.δ0 b) = (wt S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b) *
      N (aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) (auxDef_5581 (⇑N) (aux_sym_9590 S.aux_sym_6643 b)))) ^ 4 := fun b => by
    rw [h_step_52055, h_step_12667]; exact lt_of_valuation_derivation_lem_10 D S.aux_sym_6643 S.δ0 (aux_sym_9590 S.aux_sym_6643 b)
  simp only [← h_step_12667] at hH
  have h_step_43642 := hH (aux_sym_9590 S.aux_sym_6643 u) (by simp)
  have h_step_35348 := hH (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u)) (by simp)
  have h_step_9400 := aux_eq_lem_8707 (aux_sym_9590 S.aux_sym_6643 u)
  rw [h_step_9400] at h_step_35348
  obtain ⟨aux_sym_2850, h_step_22929⟩ : ∃ M, M = aux_sym_8306 N D S.δ0 (aux_sym_9590 S.aux_sym_6643 u) (wt S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 u))
      (wt S.aux_sym_6643 (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u))) t θ := ⟨_, rfl⟩
  have h_step_52482 : 0 < aux_sym_2850 := by
    rw [h_step_22929]; simp only [aux_sym_8306]; exact lt_of_lt_of_le (mul_pos h_step_12154 hθ) (le_max_left _ _)
  have h_step_30706 : 0 ≤ κ * aux_sym_2850 := (mul_pos h_step_28070 h_step_52482).le
  have key : ∀ B ∈ [aux_sym_9590 S.aux_sym_6643 u, aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u)], ∀ b, aux_sym_9590 S.aux_sym_6643 b = B → ∀ d,
      ∃ X : ℝ, 0 ≤ X ∧ aux_decl_53 (aux_sym_7712 D (S.w d) (S.δ d) b) = (wt S.aux_sym_6643 B * X) ^ 4 ∧
        max (wt S.aux_sym_6643 B * X) (κ * aux_sym_2850) =
          max (wt S.aux_sym_6643 B * N (aux_sym_3429 D S.δ0 B (auxDef_5581 (⇑N) B))) (κ * aux_sym_2850) := by
    intro B hB b h_step_12549 d
    obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), B = u ∘ σ := by
      obtain ⟨⟨σ, hσ⟩, ⟨σ', hσ'⟩⟩ := eq_of_valuation_lem_11 S.aux_sym_6643 u
      rcases List.mem_pair.mp hB with rfl | rfl
      exacts [⟨σ, hσ⟩, ⟨σ', hσ'⟩]
    have hs : ∑ i, B i = 0 := by
      rw [hσ]; simp only [Function.comp_apply]; rw [Equiv.sum_comp σ u]; exact hu.eq
    have h_step_8747 : ∀ i, B i ≠ 0 := fun i => by rw [hσ]; exact hu.ne (σ i)
    have h_step_46701 : N (B 0) ≤ N (B 1) ∧ N (B 2) ≤ N (B 3) ∧
        AuxNs6858 N D S.δ0 B (wt S.aux_sym_6643 B) (wt S.aux_sym_6643 (aux_sym_648 B)) t θ κ ∧
        AuxNs6858 N D S.δ0 (aux_sym_648 B) (wt S.aux_sym_6643 (aux_sym_648 B)) (wt S.aux_sym_6643 B) t θ κ ∧
        aux_sym_8306 N D S.δ0 B (wt S.aux_sym_6643 B) (wt S.aux_sym_6643 (aux_sym_648 B)) t θ = aux_sym_2850 := by
      rcases List.mem_pair.mp hB with rfl | rfl
      · exact ⟨h_step_43642.1, h_step_43642.2.1, h_step_43642.2.2, h_step_35348.2.2, h_step_22929.symm⟩
      · rw [h_step_9400]
        refine ⟨h_step_35348.1, h_step_35348.2.1, h_step_35348.2.2, h_step_43642.2.2, ?_⟩
        rw [h_step_22929]; simp only [aux_sym_8306, h_step_9400]; congr 1; exact max_comm _ _
    obtain ⟨aux_sym_3145, h23, hS, hS', h_step_54861⟩ := h_step_46701
    obtain ⟨π, c, hπ, hc, hy⟩ :=
      eq_zero_of_valuation_derivation_lem_22 D S.aux_sym_6643 (S.w d) (h_step_14244 K F D S d) S.aux_sym_4058 (S.δ d) b
    rw [h_step_12549] at hπ hc hy
    refine ⟨N (aux_sym_3429 D (S.δ d) (B ∘ π) c), N.nonneg _, ?_, ?_⟩
    · rw [← h_step_12667] at hy; exact hy
    · rw [← h_step_54861]
      simp only [← h_step_12667] at hπ hc
      rcases hπ with hπ | hπ
      · exact of_derivation_sum_lem_5 D N h_step_36854 S.δ0 (S.δ d) aux_sym_6035 (h_step_16014 d) (h_step_20666 d) B hs h_step_8747 aux_sym_3145 h23 t θ κ _ _
          ht aux_sym_799 hθ h_step_21041 h_step_28070.le hκ
          (le_of_valuation_lem_465 _ _) (le_of_valuation_lem_465 _ _) hS hS' π hπ c hc
      · exact of_derivation_sum_lem_3 D N h_step_36854 S.δ0 (S.δ d) aux_sym_6035 (h_step_16014 d) (h_step_20666 d) B hs h_step_8747 aux_sym_3145 h23 t θ κ _ _
          ht aux_sym_799 hθ h_step_21041 h_step_28070.le hκ (le_of_valuation_lem_465 _ _) (le_of_valuation_lem_465 _ _) hS hS' π hπ c hc
          (N.pos_iff.mp (by rw [ht]; exact h_step_12154))
  obtain ⟨Y, h_step_33655, h_step_38981, h_step_43639⟩ := hex ((κ * aux_sym_2850) ^ 4) (pow_pos (mul_pos h_step_28070 h_step_52482) 4)
  have aux_sym_8036 : ∀ a : Γ, max a Y ≠ 0 := fun a h => by
    have e := le_max_right a Y
    rw [h] at e
    exact h_step_33655 (le_antisymm e zero_le)
  refine ⟨Y, h_step_33655, h_step_38981, ?_, ?_⟩
  · apply hlt
    have hΘ : aux_decl_53 Θ = θ ^ 2 := (Real.sq_sqrt (h0 Θ)).symm
    simp only [aux_sym_6666]
    rw [h_step_43639, hmax, hmax, h_step_46109, h_step_46109, eq_of_valuation_lem_450,
      hmul, aux_sym_5406, aux_sym_5406, hΘ, aux_eq_lem_6026 _ _ (mul_nonneg (le_of_valuation_lem_465 _ _) (N.nonneg _))
        (mul_nonneg (le_of_valuation_lem_465 _ _) (N.nonneg _)),
      show t ^ 4 * (θ ^ 2) ^ 2 = (t * θ) ^ 4 by ring,
      aux_eq_lem_6026 _ _ (le_max_of_le_left (mul_nonneg (le_of_valuation_lem_465 _ _) (N.nonneg _)))
        (mul_pos h_step_12154 hθ).le, max_comm (max _ _) (t * θ)]
    have e : max (t * θ) (max (wt S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 u) *
        N (aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 u) (auxDef_5581 (⇑N) (aux_sym_9590 S.aux_sym_6643 u))))
        (wt S.aux_sym_6643 (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u)) *
          N (aux_sym_3429 D S.δ0 (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u)) (auxDef_5581 (⇑N) (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u)))))) = aux_sym_2850 := by
      rw [h_step_22929]; rfl
    rw [e, mul_pow]
    exact mul_lt_of_lt_one_left (pow_pos h_step_52482 4) (pow_lt_one₀ h_step_28070.le hκ (by norm_num))
  · intro d b hb
    apply (hlg _ _ (aux_sym_8036 _) (aux_sym_8036 _)).mpr
    have hb' : aux_sym_9590 S.aux_sym_6643 b ∈ [aux_sym_9590 S.aux_sym_6643 u, aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u)] := by
      rcases List.mem_pair.mp hb with rfl | rfl
      · simp
      · rw [eq_of_valuation_lem_450]; simp
    obtain ⟨X, h_step_54353, h_step_49156, h_step_18763⟩ := key _ hb' b rfl d
    rw [hmax, hmax, h_step_43639, h_step_49156, h_step_46109 b,
      aux_eq_lem_6026 _ _ (mul_nonneg (le_of_valuation_lem_465 _ _) h_step_54353) h_step_30706,
      aux_eq_lem_6026 _ _ (mul_nonneg (le_of_valuation_lem_465 _ _) (N.nonneg _)) h_step_30706, h_step_18763]

end AuxNs5743

theorem AuxNs5743 : auxDef_10568 := by
  intro K F _ _ _ _ _ D u hu S L Θ hN aux_sym_5944
  exact ⟨aux_sym_5167.AuxNs1603.AuxNs5743.le_of_derivation_lem_43 K F D u hu S L Θ hN aux_sym_5944,
    aux_sym_5167.AuxNs1603.AuxNs5743.ne_zero_of_derivation_lem_12 K F D u hu S L Θ hN aux_sym_5944⟩

end aux_sym_5167.AuxNs1603
