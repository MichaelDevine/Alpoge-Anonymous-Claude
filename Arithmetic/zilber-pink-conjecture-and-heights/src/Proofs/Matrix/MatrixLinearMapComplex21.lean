import Proofs.Matrix.MatrixComplexFinset2
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_10572
open Matrix Complex Filter Topology aux_sym_9078 aux_sym_9078.AuxNs6879 aux_sym_9078.aux_sym_6091 aux_sym_9078.aux_sym_10572
variable {g r : ℕ}

def aux_sym_10578 (g : ℕ) : (Fin g → ℂ) →ₗ[ℂ] (aux_sym_6975 g → ℂ) where
  toFun z := Sum.elim z 0
  map_add' a b := by ext (i | i) <;> simp
  map_smul' a b := by ext (i | i) <;> simp
theorem eq_of_complex_lem_817 (z : Fin g → ℂ) : aux_sym_10578 g z ∘ .inl = z := rfl
theorem eq_zero_of_complex_lem_118 (z : Fin g → ℂ) : aux_sym_10578 g z ∘ .inr = 0 := rfl
def aux_sym_4578 (τ : aux_sym_3628 g) (x : aux_sym_6975 g → ℂ) (z : Fin g → ℂ) : ℂ := auxDef_12410 τ (x + aux_sym_10578 g z) * ex (-(x ∘ .inr ⬝ᵥ z) / 2)

theorem sum_eq_of_complex_lem_72 (τ : aux_sym_3628 g) (x : aux_sym_6975 g → ℂ) (z : Fin g → ℂ) : aux_sym_4578 τ x z = ∑' n, ex ((aux_sym_7755 n - x ∘ .inr) ⬝ᵥ τ *ᵥ (aux_sym_7755 n - x ∘ .inr) / 2 +
    (aux_sym_7755 n - x ∘ .inr) ⬝ᵥ (x ∘ .inl + z) + x ∘ .inr ⬝ᵥ x ∘ .inl / 2) := by
  rw [aux_sym_4578, auxDef_12410, ← tsum_mul_right]
  congr 1; ext n
  have e1 : (x + aux_sym_10578 g z) ∘ .inl = x ∘ .inl + z := rfl
  have e2 : (x + aux_sym_10578 g z) ∘ .inr = x ∘ .inr := funext fun i => add_zero _
  rw [term, e1, e2, ← aux_lem_32162, dotProduct_add (x ∘ .inr)]
  congr 1; ring
theorem eq_of_complex_lem_415 (τ : aux_sym_3628 g) (x : aux_sym_6975 g → ℂ) : aux_sym_4578 τ x 0 = auxDef_12410 τ x := by simp [aux_sym_4578, aux_eq_lem_5043]
theorem aux_eq_lem_15567 (τ : aux_sym_3628 g) (x : aux_sym_6975 g → ℂ) (z : Fin g → ℂ) : aux_sym_4578 τ (-x) (-z) = aux_sym_4578 τ x z := by
  rw [aux_sym_4578, aux_sym_4578, map_neg, ← neg_add, eq_of_complex_lem_504, show (-x) ∘ Sum.inr = -(x ∘ .inr) from rfl, neg_dotProduct_neg]
theorem eq_of_complex_lem_123 (τ : aux_sym_3628 g) (x : aux_sym_6975 g → ℂ) (z : Fin g → ℂ) (n : AuxStruct24 g) :
    aux_sym_4578 τ (x + aux_sym_7755 n) z = ex (aux_sym_178 n / 2 + aux_sym_165 (J (Fin g) ℤ) (aux_sym_7755 n) x / 2) * aux_sym_4578 τ x z := by
  rw [aux_sym_4578, aux_sym_4578, add_right_comm, eq_of_complex_lem_205, show AuxNs6879.aux_sym_4076 n = ex (aux_sym_178 n / 2) by rw [AuxNs6879.aux_sym_4076, aux_eq_lem_15892]; rfl, mul_right_comm,
    mul_comm (auxDef_12410 _ _), ← mul_assoc, aux_eq_lem_13934, aux_eq_lem_13844 _ (aux_sym_10578 g z), eq_of_complex_lem_817, eq_zero_of_complex_lem_118, show (x + aux_sym_7755 n) ∘ Sum.inr = x ∘ .inr + aux_sym_7755 n ∘ .inr from rfl]
  simp only [← aux_lem_32162, add_dotProduct, dotProduct_zero]
  congr 2; ring
theorem complex_sum_lem_31 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {a b c d y : aux_sym_6975 g → ℂ} {p q s t w : Fin g → ℂ} (e : a + b + c + d + y + y = 0)
    (e' : p + q + s + t + w + w = 0) : 2 ^ g * (aux_sym_4578 τ a p * aux_sym_4578 τ b q * aux_sym_4578 τ c s * aux_sym_4578 τ d t) =
      ∑ m : aux_sym_6975 g → Fin 2, ex (aux_sym_165 (J (Fin g) ℤ) y (aux_sym_7755 (aux_sym_106 m)) / 2) *
        (aux_sym_4578 τ (a + y + (2 : ℂ)⁻¹ • aux_sym_7755 (aux_sym_106 m)) (p + w) * aux_sym_4578 τ (b + y + (2 : ℂ)⁻¹ • aux_sym_7755 (aux_sym_106 m)) (q + w) *
          aux_sym_4578 τ (c + y + (2 : ℂ)⁻¹ • aux_sym_7755 (aux_sym_106 m)) (s + w) * aux_sym_4578 τ (d + y + (2 : ℂ)⁻¹ • aux_sym_7755 (aux_sym_106 m)) (t + w)) := by
  have R := aux_sym_4782 h (a := a + aux_sym_10578 g p) (b := b + aux_sym_10578 g q) (c := c + aux_sym_10578 g s) (d := d + aux_sym_10578 g t) (y := y + aux_sym_10578 g w) (by
    have := congrArg (aux_sym_10578 g) e'
    simp only [map_add, map_zero] at this
    linear_combination e + this)
  have e2 : a ∘ .inr + b ∘ .inr + c ∘ .inr + d ∘ .inr + y ∘ .inr + y ∘ .inr = 0 := congrArg (· ∘ Sum.inr) e
  simp only [aux_sym_4578]
  refine Eq.trans (by ring) ((congrArg (· * (ex (-(a ∘ .inr ⬝ᵥ p) / 2) * ex (-(b ∘ .inr ⬝ᵥ q) / 2) * ex (-(c ∘ .inr ⬝ᵥ s) / 2) *
    ex (-(d ∘ .inr ⬝ᵥ t) / 2))) R).trans ((Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun m _ => ?_)))
  generalize aux_sym_7755 (aux_sym_106 m) = μ
  have u : ∀ x z, x + y + (2 : ℂ)⁻¹ • μ + aux_sym_10578 g (z + w) = x + aux_sym_10578 g z + (y + aux_sym_10578 g w) + (2 : ℂ)⁻¹ • μ := fun x z => by
    rw [map_add]; abel
  have aux_sym_9368 : ∀ x : aux_sym_6975 g → ℂ, (x + y + (2 : ℂ)⁻¹ • μ) ∘ .inr = x ∘ .inr + y ∘ .inr + (2 : ℂ)⁻¹ • μ ∘ .inr := fun _ => rfl
  have r1 := of_complex_lem_727 e2 e'
  have aux_sym_8663 := congrArg (μ ∘ .inr ⬝ᵥ ·) e'
  rw [u, u, u, u, mul_mul_mul_comm (auxDef_12410 _ _), mul_mul_mul_comm (_ * auxDef_12410 _ _), mul_mul_mul_comm (_ * auxDef_12410 _ _), mul_right_comm,
    ← mul_assoc (ex (aux_sym_165 _ y _ / 2)), mul_right_comm (ex (aux_sym_165 _ y _ / 2))]
  simp only [← aux_lem_32162, aux_sym_9368, aux_eq_lem_9143, aux_eq_lem_13844 (aux_sym_10578 g w), add_dotProduct _ (_ • _), smul_dotProduct, dotProduct_add (μ ∘ .inr), eq_of_complex_lem_817, eq_zero_of_complex_lem_118,
    zero_dotProduct, dotProduct_zero, dotProduct_comm w, smul_eq_mul] at aux_sym_8663 ⊢
  congr 2
  linear_combination r1 / 2 + aux_sym_8663 / 4
theorem complex_ne_zero_lem_62 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (x : aux_sym_6975 g → ℂ) (z : Fin g → ℂ) : ∃ m, aux_sym_4578 τ (x + (2 : ℂ)⁻¹ • aux_sym_7755 m) z ≠ 0 := by
  by_contra! z0
  replace z0 : ∀ m, auxDef_12410 τ (x + aux_sym_10578 g z + (2 : ℂ)⁻¹ • aux_sym_7755 m) = 0 := fun m =>
    add_right_comm x _ _ ▸ (mul_eq_zero.1 (z0 m)).resolve_right (aux_ne_zero_lem_866 _)
  generalize x + aux_sym_10578 g z = x at z0
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (aux_ne_zero_lem_284 hτ)
  replace hp : auxDef_12410 τ p ≠ 0 := hp
  have aux_sym_5420 := fun p => ((aux_lem_23408 hτ).2 p (-(x + x))).differentiableOn.analyticOnNhd isOpen_univ
  rcases (aux_sym_5420 (x + x + p)).eq_zero_or_eq_zero_of_mul_eq_zero (aux_sym_5420 p) (fun t _ => by
    have := aux_sym_4782 hτ (a := x + x + p + t • -(x + x)) (b := p + t • -(x + x)) (c := p) (d := -p)
      (y := -(x + (p + t • -(x + x)))) (by abel)
    rw [show x + x + p + t • -(x + x) + -(x + (p + t • -(x + x))) = x by abel] at this
    simpa only [z0, eq_of_complex_lem_504, zero_mul, mul_zero, Finset.sum_const_zero, mul_eq_zero, hp, or_false,
      pow_ne_zero g (two_ne_zero' ℂ), false_or] using this) isPreconnected_univ with w | w
  · exact hp (by simpa only [one_smul, add_neg_cancel_comm] using w 1 trivial)
  · exact hp (by simpa using w 0 trivial)
theorem complex_deriv_lem_167 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (x : aux_sym_6975 g → ℂ) (z v : Fin g → ℂ) :
    Differentiable ℂ fun s : ℂ => aux_sym_4578 τ x (z + s • v) := by
  simp only [aux_sym_4578, map_add, map_smul, ← add_assoc, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact ((aux_lem_23408 h).2 _ _).mul (by fun_prop)

theorem eq_of_complex_lem_637 (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [← zpow_natCast, ← eq_of_complex_lem_256, Int.cast_natCast]
theorem aux_sym_196 {M : ℕ} (h : 0 < M) (k : ℤ) : ∃ n : ℕ, ex (1 / (8 * M ^ 2)) ^ n = ex (k / (2 * M)) := by
  obtain ⟨n, s, e⟩ : ∃ (n : ℕ) (s : ℤ), n = k + 2 * M * s := ⟨(k % (2 * M)).toNat, -(k / (2 * M)), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; ring⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨4 * M * n, (eq_of_complex_lem_637 _ _).trans (eq_of_complex_lem_13 s ?_)⟩
  have e := congrArg (Int.cast : ℤ → ℂ) e
  push_cast at e ⊢
  rw [e]; field_simp; ring
def aux_sym_2291 {M : ℕ} (c : aux_sym_6119 g M) : AuxStruct24 g := fun i => ((c i : ℕ) : ℤ)
def aux_sym_2576 (M : ℕ) (τ : aux_sym_3628 g) (a : AuxStruct24 g) : (Fin g → ℂ) → ℂ := aux_sym_4578 τ ((M : ℂ)⁻¹ • aux_sym_7755 a)
theorem eq_of_complex_lem_1107 (M : ℕ) (τ : aux_sym_3628 g) (a : AuxStruct24 g) (z : Fin g → ℂ) : aux_sym_2576 M τ (-a) (-z) = aux_sym_2576 M τ a z := by
  rw [aux_sym_2576, aux_sym_2576, map_neg, smul_neg, aux_eq_lem_15567]
theorem aux_eq_lem_12928 {M : ℕ} (τ : aux_sym_3628 g) (c : aux_sym_6119 g M) : aux_sym_2576 M τ (aux_sym_2291 c) 0 = aux_sym_9136 M τ c :=
  (eq_of_complex_lem_415 _ _).trans ((aux_eq_lem_7650 τ (aux_sym_2291 c) M).symm.trans (by simp [aux_sym_9136, aux_sym_2291]))
theorem aux_sym_27 {M : ℕ} (h : 0 < M) (a : AuxStruct24 g) : ∃ (c : aux_sym_6119 g M) (k : ℤ), (∀ i, (M : ℤ) ∣ a i - aux_sym_2291 c i) ∧
    ∀ τ z, aux_sym_2576 M τ a z = ex (k / (2 * M)) * aux_sym_2576 M τ (aux_sym_2291 c) z := by
  have m0 : (0 : ℤ) < M := Int.natCast_pos.2 h
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  obtain ⟨c, n, rfl⟩ : ∃ (c : aux_sym_6119 g M) (n : AuxStruct24 g), a = aux_sym_2291 c + (M : ℤ) • n :=
    ⟨fun i => ⟨(a i % M).toNat, (Int.toNat_lt (Int.emod_nonneg _ m0.ne')).2 (Int.emod_lt_of_pos _ m0)⟩, fun i => a i / M,
      funext fun i => (Int.emod_add_mul_ediv _ _).symm.trans
        (congrArg (· + _) (Int.toNat_of_nonneg (Int.emod_nonneg _ m0.ne')).symm)⟩
  refine ⟨c, M * aux_sym_178 n + aux_sym_251 n (aux_sym_2291 c), fun i => ⟨n i, add_sub_cancel_left _ _⟩, fun τ z => ?_⟩
  rw [aux_sym_2576, aux_sym_2576, map_add, complex_eq_lem_731, smul_add, Int.cast_natCast, inv_smul_smul₀ this, eq_of_complex_lem_123, aux_eq_lem_3091, aux_eq_lem_1337]
  congr 2; push_cast; field_simp
theorem aux_sym_8482 {h : ℕ} (h0 : 0 < h) {κ : Type} (a m : κ → ℤ) :
    (((2 * h : ℕ) : ℂ))⁻¹ • aux_sym_7755 (a + (h : ℤ) • m) = (((2 * h : ℕ) : ℂ))⁻¹ • aux_sym_7755 a + (2 : ℂ)⁻¹ • aux_sym_7755 m := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  rw [map_add, complex_eq_lem_731, smul_add, smul_smul]; congr 2; push_cast; field_simp
theorem aux_sym_205 {M : ℕ} (h4 : 4 ∣ M) (h : 0 < M) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (a : AuxStruct24 g) :
    ∃ p : aux_sym_6119 g M, aux_sym_9136 M τ p ≠ 0 ∧ ∀ i, 2 ∣ a i + aux_sym_2291 p i := by
  obtain ⟨q, rfl⟩ : ∃ q, M = 2 * (2 * q) := h4.imp fun _ e => by omega
  obtain ⟨m, hm⟩ := complex_ne_zero_lem_62 hτ ((((2 * (2 * q) : ℕ) : ℂ))⁻¹ • aux_sym_7755 a) 0
  rw [← aux_sym_8482 (by omega)] at hm
  obtain ⟨p, k, d, e⟩ := aux_sym_27 h (a + ((2 * q : ℕ) : ℤ) • m)
  refine ⟨p, aux_eq_lem_12928 τ p ▸ right_ne_zero_of_mul ((e τ 0).symm.trans_ne hm), fun i => ?_⟩
  obtain ⟨t, ht⟩ := d i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht
  push_cast at ht
  exact ⟨2 * q * t - q * m i + aux_sym_2291 p i, by linear_combination ht⟩
theorem aux_lem_16822 {M : ℕ} (h2 : 2 ∣ M) (h : 0 < M) {a b c d s : AuxStruct24 g} (e : a + b + c + d = s + s) :
    ∃ (n : (aux_sym_6975 g → Fin 2) → ℕ) (p : (aux_sym_6975 g → Fin 2) → Fin 4 → aux_sym_6119 g M), ∀ τ ∈ aux_sym_5808 g, ∀ x y z u w, x + y + z + u + w + w = 0 →
      2 ^ g * (aux_sym_2576 M τ a x * aux_sym_2576 M τ b y * aux_sym_2576 M τ c z * aux_sym_2576 M τ d u) = ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
        (aux_sym_2576 M τ (aux_sym_2291 (p η 0)) (-(z + w)) * aux_sym_2576 M τ (aux_sym_2291 (p η 1)) (-(u + w)) * aux_sym_2576 M τ (aux_sym_2291 (p η 2)) (x + w) *
          aux_sym_2576 M τ (aux_sym_2291 (p η 3)) (-(y + w))) := by
  obtain ⟨q, rfl⟩ := h2
  choose C k _ H using aux_sym_27 (g := g) h
  choose N hN using aux_sym_196 h
  let f : AuxStruct24 g → (aux_sym_6975 g → Fin 2) → AuxStruct24 g := fun a η => a + -s + (q : ℤ) • aux_sym_106 η
  refine ⟨fun η => N (aux_sym_251 (-s) (aux_sym_106 η) + k (f a η) + k (-f b η) + k (-f c η) + k (-f d η)),
    fun η => ![C (-f c η), C (-f d η), C (f a η), C (-f b η)], fun τ hτ x y z u w e' => ?_⟩
  refine (complex_sum_lem_31 hτ (y := (((2 * q : ℕ) : ℂ))⁻¹ • aux_sym_7755 (-s)) (by
    simp only [← smul_add, ← map_add]; rw [e]; simp) e').trans (Finset.sum_congr rfl fun η _ => ?_)
  simp only [← smul_add, ← map_add, ← aux_sym_8482 (show 0 < q by omega)]
  change _ * (aux_sym_2576 _ τ (f a η) _ * aux_sym_2576 _ τ (f b η) _ * aux_sym_2576 _ τ (f c η) _ * aux_sym_2576 _ τ (f d η) _) = _ * (aux_sym_2576 _ τ (aux_sym_2291 (C (-f c η))) _ *
    aux_sym_2576 _ τ (aux_sym_2291 (C (-f d η))) _ * aux_sym_2576 _ τ (aux_sym_2291 (C (f a η))) _ * aux_sym_2576 _ τ (aux_sym_2291 (C (-f b η))) _)
  rw [← eq_of_complex_lem_1107 _ _ (f b η), ← eq_of_complex_lem_1107 _ _ (f c η), ← eq_of_complex_lem_1107 _ _ (f d η), H (f a η), H (-f b η), H (-f c η), H (-f d η), hN,
    aux_eq_lem_3684, aux_eq_lem_1337]
  simp only [Int.cast_add, add_div, aux_lem_32162]
  rw [inv_mul_eq_div, div_div, mul_comm _ (2 : ℂ)]
  ring

abbrev aux_sym_5409 {R : Type} (Y : aux_sym_6975 (g + r) → R) : aux_sym_6975 g → R := Y ∘ Sum.map (Fin.castAdd r) (Fin.castAdd r)
abbrev aux_sym_246 {R : Type} (Y : aux_sym_6975 (g + r) → R) : Fin r → R := (Y ∘ .inl) ∘ Fin.natAdd g
abbrev aux_sym_255 {R : Type} (Y : aux_sym_6975 (g + r) → R) : Fin r → R := (Y ∘ .inr) ∘ Fin.natAdd g
theorem eq_of_complex_lem_661 (u v : Fin (g + r) → ℂ) :
    u ⬝ᵥ v = u ∘ Fin.castAdd r ⬝ᵥ v ∘ Fin.castAdd r + u ∘ Fin.natAdd g ⬝ᵥ v ∘ Fin.natAdd g := Fin.sum_univ_add _
theorem eq_of_complex_lem_1002 (X Y : aux_sym_6975 (g + r) → ℂ) :
    aux_sym_165 (J _ ℤ) X Y = aux_sym_165 (J _ ℤ) (aux_sym_5409 X) (aux_sym_5409 Y) + (aux_sym_255 X ⬝ᵥ aux_sym_246 Y - aux_sym_246 X ⬝ᵥ aux_sym_255 Y) := by
  rw [aux_eq_lem_13844, aux_eq_lem_13844, eq_of_complex_lem_661, eq_of_complex_lem_661]
  change -(aux_sym_5409 X ∘ .inl ⬝ᵥ aux_sym_5409 Y ∘ .inr + _) + (aux_sym_5409 X ∘ .inr ⬝ᵥ aux_sym_5409 Y ∘ .inl + _) = _
  ring
def aux_sym_8766 (T : aux_sym_3628 (g + r)) (Y : aux_sym_6975 (g + r) → ℂ) : ℂ :=
  aux_sym_4578 (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (aux_sym_5409 Y) (-(T.submatrix (Fin.castAdd r) (Fin.natAdd g) *ᵥ aux_sym_255 Y)) *
    ex (aux_sym_255 Y ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ aux_sym_255 Y - aux_sym_246 Y) / 2)
theorem sum_eq_of_complex_lem_75 {T : aux_sym_3628 (g + r)} (h : T.IsSymm) (Y : aux_sym_6975 (g + r) → ℂ) (U : (Fin g → ℤ) → Fin (g + r) → ℂ)
    (h1 : ∀ n, U n ∘ Fin.castAdd r = aux_sym_7755 n - aux_sym_5409 Y ∘ .inr) (h2 : ∀ n, U n ∘ Fin.natAdd g = -aux_sym_255 Y) :
    aux_sym_8766 T Y = ∑' n, ex (U n ⬝ᵥ T *ᵥ U n / 2 + U n ⬝ᵥ Y ∘ .inl + Y ∘ .inr ⬝ᵥ Y ∘ .inl / 2) := by
  rw [aux_sym_8766, sum_eq_of_complex_lem_72, ← tsum_mul_right]
  congr 1; ext n
  have a : ∀ {k : ℕ} (f : Fin k → _), (T *ᵥ U n) ∘ f = T.submatrix f (Fin.castAdd r) *ᵥ U n ∘ Fin.castAdd r +
      T.submatrix f (Fin.natAdd g) *ᵥ U n ∘ Fin.natAdd g := fun f => funext fun i => eq_of_complex_lem_661 _ _
  have b : T.submatrix (Fin.natAdd g) (Fin.castAdd r) = (T.submatrix (Fin.castAdd r) (Fin.natAdd g))ᵀ := by
    rw [transpose_submatrix, h.eq]
  rw [← aux_lem_32162, eq_of_complex_lem_661 (U n), eq_of_complex_lem_661 (U n), eq_of_complex_lem_661 (Y ∘ .inr), a, a, b, h1, h2, mulVec_transpose]
  change ex _ = ex (_ + (_ ⬝ᵥ aux_sym_5409 Y ∘ .inl + _) + (aux_sym_5409 Y ∘ .inr ⬝ᵥ aux_sym_5409 Y ∘ .inl + _) / 2)
  generalize aux_sym_7755 n - aux_sym_5409 Y ∘ .inr = u
  simp only [dotProduct_add, dotProduct_sub, mulVec_neg, dotProduct_neg, neg_dotProduct, dotProduct_comm _ (u ᵥ* _),
    ← dotProduct_mulVec]
  congr 1; ring
theorem eq_of_complex_lem_1068 (T : aux_sym_3628 (g + r)) (Y : aux_sym_6975 (g + r) → ℂ) : aux_sym_8766 T (-Y) = aux_sym_8766 T Y := by
  rw [aux_sym_8766, aux_sym_8766, show aux_sym_5409 (-Y) = -aux_sym_5409 Y from rfl, show aux_sym_255 (-Y) = -aux_sym_255 Y from rfl, show aux_sym_246 (-Y) = -aux_sym_246 Y from rfl, mulVec_neg,
    mulVec_neg, aux_eq_lem_15567, ← neg_sub', neg_dotProduct_neg]
theorem eq_of_complex_lem_74 (T : aux_sym_3628 (g + r)) {Y : aux_sym_6975 (g + r) → ℂ} (h : aux_sym_255 Y = 0) :
    aux_sym_8766 T Y = auxDef_12410 (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (aux_sym_5409 Y) := by
  simp [aux_sym_8766, h, eq_of_complex_lem_415, aux_eq_lem_5043]
theorem eq_of_complex_lem_19 (T : aux_sym_3628 (g + r)) (Y : aux_sym_6975 (g + r) → ℂ) {D : aux_sym_6975 (g + r) → ℂ} {n : AuxStruct24 g} (h1 : aux_sym_5409 D = aux_sym_7755 n) (h2 : aux_sym_255 D = 0) :
    aux_sym_8766 T (Y + D) = ex (aux_sym_178 n / 2 + aux_sym_165 (J _ ℤ) D Y / 2) * aux_sym_8766 T Y := by
  rw [aux_sym_8766, aux_sym_8766, show aux_sym_5409 (Y + D) = aux_sym_5409 Y + aux_sym_5409 D from rfl, show aux_sym_255 (Y + D) = aux_sym_255 Y + aux_sym_255 D from rfl,
    show aux_sym_246 (Y + D) = aux_sym_246 Y + aux_sym_246 D from rfl, eq_of_complex_lem_1002, h1, h2, add_zero, eq_of_complex_lem_123, mul_right_comm, mul_comm (aux_sym_4578 _ _ _), ← mul_assoc]
  simp only [← aux_lem_32162, dotProduct_add, dotProduct_sub, zero_dotProduct, dotProduct_comm (aux_sym_246 D)]
  congr 2; ring
section
variable {T : aux_sym_3628 (g + r)} (h : T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ aux_sym_5808 g) {H : AuxStruct24 g → aux_sym_6975 (g + r) → ℂ}
  (h1 : ∀ m, aux_sym_5409 (H m) = aux_sym_7755 m) (h2 : ∀ m, aux_sym_255 (H m) = 0) (h3 : ∀ m, aux_sym_246 (H m) = 0)
include h1 h2 h3
theorem complex_lem_159 (Y : aux_sym_6975 (g + r) → ℂ) (m : AuxStruct24 g) : aux_sym_8766 T (Y + (2 : ℂ)⁻¹ • H m) =
    aux_sym_4578 (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (aux_sym_5409 Y + (2 : ℂ)⁻¹ • aux_sym_7755 m)
      (-(T.submatrix (Fin.castAdd r) (Fin.natAdd g) *ᵥ aux_sym_255 Y)) *
    ex (aux_sym_255 Y ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ aux_sym_255 Y - aux_sym_246 Y) / 2) := by
  rw [aux_sym_8766, show aux_sym_5409 (Y + (2 : ℂ)⁻¹ • H m) = aux_sym_5409 Y + (2 : ℂ)⁻¹ • aux_sym_5409 (H m) from rfl,
    show aux_sym_255 (Y + (2 : ℂ)⁻¹ • H m) = aux_sym_255 Y + (2 : ℂ)⁻¹ • aux_sym_255 (H m) from rfl,
    show aux_sym_246 (Y + (2 : ℂ)⁻¹ • H m) = aux_sym_246 Y + (2 : ℂ)⁻¹ • aux_sym_246 (H m) from rfl, h1, h2, h3, smul_zero, add_zero, add_zero]
include h
theorem complex_ne_zero_lem_14 (Y : aux_sym_6975 (g + r) → ℂ) : ∃ m, aux_sym_8766 T (Y + (2 : ℂ)⁻¹ • H m) ≠ 0 :=
  (complex_ne_zero_lem_62 h _ _).imp fun m a => (complex_lem_159 h1 h2 h3 Y m).trans_ne (mul_ne_zero a (aux_ne_zero_lem_866 _))
theorem complex_sum_eq_lem_34 {a b c d y : aux_sym_6975 (g + r) → ℂ} (e : a + b + c + d + y + y = 0) :
    2 ^ g * (aux_sym_8766 T a * aux_sym_8766 T b * aux_sym_8766 T c * aux_sym_8766 T d) = ∑ m : aux_sym_6975 g → Fin 2, ex (aux_sym_165 (J _ ℤ) y (H (aux_sym_106 m)) / 2) *
      (aux_sym_8766 T (a + y + (2 : ℂ)⁻¹ • H (aux_sym_106 m)) * aux_sym_8766 T (b + y + (2 : ℂ)⁻¹ • H (aux_sym_106 m)) * aux_sym_8766 T (c + y + (2 : ℂ)⁻¹ • H (aux_sym_106 m)) *
        aux_sym_8766 T (d + y + (2 : ℂ)⁻¹ • H (aux_sym_106 m))) := by
  have e1 : aux_sym_5409 a + aux_sym_5409 b + aux_sym_5409 c + aux_sym_5409 d + aux_sym_5409 y + aux_sym_5409 y = 0 := congrArg aux_sym_5409 e
  have e2 : aux_sym_255 a + aux_sym_255 b + aux_sym_255 c + aux_sym_255 d + aux_sym_255 y + aux_sym_255 y = 0 := congrArg aux_sym_255 e
  have aux_sym_7858 : aux_sym_246 a + aux_sym_246 b + aux_sym_246 c + aux_sym_246 d + aux_sym_246 y + aux_sym_246 y = 0 := congrArg aux_sym_246 e
  have x1 : ∀ x, aux_sym_5409 (x + y) = aux_sym_5409 x + aux_sym_5409 y := fun _ => rfl
  have aux_sym_9368 : ∀ x, aux_sym_255 (x + y) = aux_sym_255 x + aux_sym_255 y := fun _ => rfl
  have aux_sym_9616 : ∀ x, aux_sym_246 (x + y) = aux_sym_246 x + aux_sym_246 y := fun _ => rfl
  simp only [complex_lem_159 h1 h2 h3, eq_of_complex_lem_1002, h1, h2, h3, dotProduct_zero, sub_zero, add_zero, x1, aux_sym_9368, aux_sym_9616, mulVec_add, neg_add,
    add_sub_add_comm]
  simp only [aux_sym_8766]
  generalize T.submatrix (Fin.castAdd r) (Fin.natAdd g) = Z, T.submatrix (Fin.natAdd g) (Fin.natAdd g) = W
  have z := congrArg (Z *ᵥ ·) e2
  have w := congrArg (W *ᵥ ·) e2
  simp only [mulVec_add, mulVec_zero] at z w
  have R := complex_sum_lem_31 h e1 (p := -(Z *ᵥ aux_sym_255 a)) (q := -(Z *ᵥ aux_sym_255 b)) (s := -(Z *ᵥ aux_sym_255 c)) (t := -(Z *ᵥ aux_sym_255 d)) (w := -(Z *ᵥ aux_sym_255 y))
    (by linear_combination -z)
  have q := congrArg (fun t => ex (t / 2)) (of_complex_lem_727 e2 (a' := W *ᵥ aux_sym_255 a - aux_sym_246 a) (b' := W *ᵥ aux_sym_255 b - aux_sym_246 b) (c' := W *ᵥ aux_sym_255 c - aux_sym_246 c)
    (d' := W *ᵥ aux_sym_255 d - aux_sym_246 d) (p' := W *ᵥ aux_sym_255 y - aux_sym_246 y) (by linear_combination w - aux_sym_7858))
  simp only [add_div, aux_lem_32162] at q
  refine Eq.trans (by ring) ((congrArg₂ (· * ·) R q.symm).trans ((Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun m _ => by ring)))
end

end aux_sym_2832.aux_sym_10572
