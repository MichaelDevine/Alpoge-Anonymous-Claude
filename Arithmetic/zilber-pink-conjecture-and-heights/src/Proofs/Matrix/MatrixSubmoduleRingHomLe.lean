import Proofs.MvPolynomial.MvpolyPolyMatrix162
import Proofs.Matrix.MatrixTraceLocalizationNeZero
import Proofs.Matrix.MatrixSubmoduleLinearMap116

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B.AuxNs4604
open Matrix Finset aux_sym_2281 aux_sym_2281.B aux_sym_2281.MatrixSubmoduleNs
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_6975 aux_decl_822 aux_sym_108 aux_sym_5808 toR aux_sym_345 aux_sym_7570 AuxNs382 AuxNs459 aux_sym_6390 aux_sym_1764 aux_sym_3740 AuxNs5361 aux_sym_11004 aux_sym_5787 AuxNs1940 AuxNs313 aux_sym_387 AuxNs143)
open AuxNs383 (AuxStruct196 aux_sym_833)
open AuxNs383.AuxNs2791 (aux_lem_12031 aux_lem_33209 aux_lem_7557 aux_lem_17349)
open aux_sym_3620 (aux_sym_6058 E Le aux_sym_302 up aux_sym_8093)
open aux_sym_6671 (MatrixSumStruct aux_sym_8060 aux_sym_2711)
open scoped Nat
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m N B M : ℕ}

theorem aux_sym_713 {ι : Type} {f : ι → ℚ} (h : ∀ i, aux_sym_4554 B (f i)) : ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = B ! * f i ∧ |k i| ≤ (B ! * B : ℕ) := by
  choose s hs using fun i => Nat.dvd_factorial (f i).den_pos (h i).2
  refine ⟨fun i => s i * (f i).num, fun i => ⟨?_, ?_⟩⟩
  · rw [hs i, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.cast_le.2 (Nat.mul_le_mul (Nat.le_of_dvd B.factorial_pos ⟨_, (hs i).trans (mul_comm _ _)⟩) (h i).1)

theorem den (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (aux_sym_9088 : AuxNs5361) (aux_sym_4651 : aux_sym_9078.aux_sym_7320.auxDef_6398) : auxDef_4243 := fun D g m c R ⟨b, _⟩ ⟨aux_sym_533, _, h1, h2⟩ => by
  obtain ⟨κ, aux_sym_5336, aux_sym_5555⟩ := aux_sym_4651 g 1 one_pos R b aux_sym_533 (by rw [inv_one]; exact Nat.one_le_cast.2 (le_trans (by norm_num) b))
  obtain ⟨N, n1, aux_sym_6544⟩ := (aux_sym_5555 c.aux_sym_260 c.τ₀ ((aux_sym_9088 g _).2.1 _ (aux_decl_282 aux_sym_3490 (aux_lem_16505 c l1))).1).2 (R ! * R : ℕ) (Nat.cast_nonneg _) fun A a => by
    have s : ∀ Y ∈ c.aux_sym_260, (∀ i j, aux_sym_4554 R (Y i j)) → Y ∈ Submodule.span ℚ {x | x ∈ (c.aux_sym_260 : Set (AuxNs196 g ℚ)) ∧ ∃ z : AuxNs196 g ℤ, x = aux_sym_2859.aux_sym_3395 z ∧
        ∀ i j, (|z i j| : ℝ) ≤ (R ! * R : ℕ)} := fun Y y h => by
      obtain ⟨k, e⟩ := aux_sym_713 (f := fun p : aux_sym_6975 g × aux_sym_6975 g => Y p.1 p.2) fun p => h _ _
      exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 R.factorial_ne_zero : (R ! : ℚ) ≠ 0)).1 (Submodule.subset_span
        ⟨c.aux_sym_260.smul_mem _ y, of fun i j => k (i, j), Matrix.ext fun i j => (e (i, j)).1.symm, fun i j => by exact_mod_cast (e (i, j)).2⟩)
    obtain ⟨x, w, rfl⟩ := (aux_iff_lem_1141 c A).1 a
    rw [SetLike.mem_coe, aux_eq_lem_11820, sum_eq_lem_212]
    exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (s (c.ρ i) (LieSubalgebra.subset_lieSpan (.inl ⟨i, rfl⟩)) (h1 i)))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (s (c.z i) (LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩)) (h2 i)))
  have r := aux_sym_3620.aux_le_lem_6896 13 R
  refine ⟨N, (show N ≤ (R ! * R + 2) ^ κ by exact_mod_cast aux_sym_6544).trans (up (aux_sym_302 (k := 13) b ?_)), n1⟩
  repeat' first | exact Le.aux_decl_256 r | exact Le.aux_decl_256 aux_sym_5336 | (apply Le.aux_lem_283; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357

def aux_sym_1158 (𝔨 : Lie g) (N B : ℕ) : Prop := ∃ v : aux_decl_822 g ℤ, (∀ a b, |v a b| ≤ B) ∧ ∀ A, aux_sym_345 (aux_sym_387 v A) ∈ 𝔨 ∧ (aux_sym_345 A ∈ 𝔨 → aux_sym_387 v A = (N : ℤ) • A)
theorem aux_sym_2003 (s : ℤ) (A : AuxNs196 g ℤ) : aux_sym_345 (s • A) = (s : ℚ) • aux_sym_345 A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem aux_lem_7144 {𝔨 h_step_22272 : Lie g} (aux_sym_3759 : 0 < N) (p : aux_sym_1158 𝔨 N B) (p' : aux_sym_1158 h_step_22272 N B) (l : (g + g) * (g + g) * (B * B) + N * B < M) {ε ε' : AuxNs196 g ℤ}
    (h1 : AuxNs1940 M ε 1) (h2 : AuxNs1940 M ε' 1) (h : ∀ A ∈ h_step_22272, aux_sym_345 ε * A * aux_sym_345 ε' ∈ 𝔨) : h_step_22272 ≤ 𝔨 := fun X hX => by
  obtain ⟨v, b, p⟩ := p
  obtain ⟨v', b', p'⟩ := p'
  obtain ⟨C, rfl⟩ := aux_sym_9078.aux_sym_6397.aux_sym_4059.1 h1
  obtain ⟨C', rfl⟩ := aux_sym_9078.aux_sym_6397.aux_sym_4059.1 h2
  have n0 : ((N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast aux_sym_3759.ne'
  have k : ∀ A : AuxNs196 g ℤ, aux_sym_345 A ∈ h_step_22272 → (∀ i j, |A i j| ≤ B) → aux_sym_345 A ∈ 𝔨 := fun A a s => by
    obtain ⟨W, e⟩ : ∃ W, (1 + (M : ℤ) • C) * A * (1 + (M : ℤ) • C') = A + (M : ℤ) • W := ⟨C * A * (1 + (M : ℤ) • C') + A * C', by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module⟩
    have u := (p ((1 + (M : ℤ) • C) * A * (1 + (M : ℤ) • C'))).2 (by rw [aux_lem_12031, aux_lem_12031]; exact h _ a)
    rw [e] at u
    refine (𝔨.toSubmodule.smul_mem_iff n0).1 (aux_sym_2003 N A ▸ (?_ : aux_sym_387 v A = (N : ℤ) • A) ▸ (p A).1)
    ext i j
    refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := M) ⟨N * W i j - aux_sym_387 v W i j, ?_⟩ ((abs_sub _ _).trans_lt ((add_le_add
      ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (B * B : ℤ) fun q _ => (abs_mul _ _).trans_le
        (mul_le_mul (b _ _) (s _ _) (abs_nonneg _) (Nat.cast_nonneg _)))) ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (s i j) (abs_nonneg _)))).trans_lt ?_)))
    · have := congrFun₂ u i j
      simp only [aux_sym_387, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_left_comm (v _ _),
        ← mul_sum] at this ⊢
      linear_combination this
    simp only [card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, Nat.abs_cast]
    exact_mod_cast l
  obtain ⟨d, d0, A, e⟩ := AuxNs383.AuxNs2791.aux_lem_739 X
  refine (𝔨.toSubmodule.smul_mem_iff d0).1 (e ▸ (𝔨.toSubmodule.smul_mem_iff n0).1 ?_)
  rw [← aux_sym_2003, ← (p' A).2 (e ▸ h_step_22272.smul_mem d hX), show aux_sym_345 (aux_sym_387 v' A) = ∑ q : aux_sym_6975 g × aux_sym_6975 g, (A q.1 q.2 : ℚ) • aux_sym_345 (of fun i j => v' (i, j) q) from
    Matrix.ext fun i j => by simp [aux_sym_345, aux_sym_387, Matrix.sum_apply, mul_comm]]
  refine sum_mem fun q _ => Submodule.smul_mem _ _ (k _ ?_ fun _ _ => b' _ _)
  rw [show (of fun i j => v' (i, j) q) = aux_sym_387 v' (of fun i j => if (i, j) = q then 1 else 0) from Matrix.ext fun i j => by simp [aux_sym_387]]
  exact (p' _).1
theorem aux_lem_14929 (aux_sym_1247 : AuxNs459) (aux_sym_10256 : aux_sym_3740) (aux_sym_9088 : AuxNs5361) (aux_sym_6849 : aux_sym_11004) {c : ℝ} {C : ℕ} (aux_sym_2767 : aux_sym_3620.AuxNs3778 g c C)
    (red : ∀ σ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, AuxNs143 c (aux_sym_9078.aux_sym_47 γ.1 σ)) {𝔥 : Lie g} {τ₀ : aux_sym_3628 g} (a₀ : aux_sym_7570 𝔥 τ₀) (hN : AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N)
    (l : (g + g) * (g + g) * (C * N ^ 2 * (C * N ^ 2)) + N * (C * N ^ 2) < M) {δ : aux_sym_5458 g} (h_step_24808 : AuxNs1940 M δ.1 1) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_108 𝔥)
    (hτ' : aux_sym_9078.aux_sym_47 δ.1 τ ∈ aux_sym_108 𝔥) : AuxStruct196 𝔥 (aux_sym_833 δ) := fun A hA => by
  obtain ⟨-, -, aux_sym_9307, -⟩ := (aux_sym_9088 g τ₀).2.1 𝔥 a₀
  obtain ⟨a1, a2, -, aux_sym_6438⟩ := aux_sym_1247 g
  obtain ⟨γ, hγ⟩ := red _ hτ'.1
  have k : ∀ (α : aux_sym_5458 g), ∀ σ ∈ aux_sym_108 𝔥, AuxNs143 c (aux_sym_9078.aux_sym_47 α.1 σ) → ∃ 𝔨, aux_sym_1158 𝔨 N (C * N ^ 2) ∧ ∀ X,
      X ∈ 𝔥 ↔ aux_sym_345 α.1 * X * aux_sym_345 α⁻¹.1 ∈ 𝔨 := fun α σ hσ r => by
    obtain ⟨e, -, f⟩ := aux_sym_6849 g _ (a2 α).1
    obtain ⟨𝔨, aux_sym_4629⟩ := e 𝔥
    obtain ⟨-, f1, f2⟩ := f _ _ aux_sym_4629
    have o := (f2 σ hσ.1).1 ((aux_sym_9307 σ).1 hσ)
    obtain ⟨v, b, p⟩ := aux_sym_2767 𝔨 _ N r (a1 _ _ ▸ o) (f1 α rfl N hN)
    refine ⟨𝔨, ⟨v, fun i j => by exact_mod_cast b i j, fun Y => ⟨(p Y).1, fun y => Matrix.ext fun i j => Int.cast_injective (α := ℝ) ?_⟩⟩,
      by rw [← Matrix.inv_eq_left_inv (aux_lem_33209 α)]; exact aux_sym_4629⟩
    simpa [aux_sym_387, aux_sym_345, -zsmul_eq_mul] using congrFun₂ (((aux_sym_10256 g 𝔨 _ o).2.2.2.2.2 N v ⟨hN.1, p⟩).2.1 _ (Submodule.subset_span ⟨_, y, rfl⟩)) i j
  obtain ⟨𝔨, aux_sym_5336, aux_sym_5555⟩ := k γ _ hτ' hγ
  obtain ⟨h_step_22272, aux_sym_3657, aux_sym_9236⟩ := k (γ * δ) τ hτ (by
    rwa [a1, Submonoid.coe_mul, aux_lem_12031, ((aux_sym_6438 _ (a2 δ).1).2 τ hτ.1).2.2 _ (a2 γ).1, ← a1, ← a1])
  have aux_sym_7848 : ∀ α β : aux_sym_5458 g, aux_sym_345 (α * β).1 = aux_sym_345 α.1 * aux_sym_345 β.1 := fun α β => aux_lem_12031 _ _
  have le := aux_lem_7144 hN.1 aux_sym_5336 aux_sym_3657 l (aux_lem_7557 γ (aux_lem_17349 h_step_24808)) (aux_lem_7557 γ h_step_24808) fun X hX => by
    have i := aux_lem_33209 (γ * δ)⁻¹
    rw [inv_inv] at i
    have := (aux_sym_5555 _).1 ((aux_sym_9236 (aux_sym_345 (γ * δ)⁻¹.1 * X * aux_sym_345 (γ * δ).1)).2 (by
      rwa [← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one]))
    simpa only [_root_.mul_inv_rev, aux_sym_7848, mul_assoc] using this
  refine ⟨aux_sym_345 δ.1 * A * aux_sym_345 δ⁻¹.1, (aux_sym_5555 _).2 (by
    simpa only [_root_.mul_inv_rev, aux_sym_7848, mul_assoc] using le ((aux_sym_9236 A).1 hA)), ?_⟩
  have : aux_sym_833 δ = (aux_sym_345 δ.1).map (Rat.castHom ℝ) := by ext i j; simp [aux_sym_833, aux_sym_345]
  rw [this]
  refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (Eq.trans ?_ (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [mul_assoc, aux_lem_33209, mul_one]

theorem matrix_exists_lem_5 (aux_sym_2187 : aux_sym_6390) (lin : aux_sym_556) {L : MatrixSumStruct n} {J₀ : Fin n → ℝ} {c : aux_sym_280 L J₀ g m} (h₀ : J₀ ∈ aux_sym_8060 L) {R : ℕ} (b : aux_sym_6058 R)
    (s1 : (g + g) * (g + g) ≤ R) (s2 : n + m ≤ R) (h1 : ∀ i a b, aux_sym_4554 R (c.ρ i a b)) (h2 : ∀ i a b, aux_sym_4554 R (c.z i a b)) {a : aux_sym_5458 g}
    (z : a ∈ aux_sym_1148 c.aux_sym_260) (h : AuxNs1940 (3 * ((E 1 R)! * R !)) a.1 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, aux_sym_2711 3 X 1 ∧ aux_sym_3505 c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (aux_sym_6975 g × aux_sym_6975 g) (Fin n ⊕ Fin m) ℚ, A = of fun p k => k.elim c.ρ c.z p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨G, g1, g2⟩ := lin _ _ R A b (by simpa using s1) (by simpa using s2) fun p k => by
    subst hA; cases k; exacts [h1 _ _ _, h2 _ _ _]
  have aux_sym_7835 : ∀ u p, (A *ᵥ u) p = (aux_sym_3178 ℚ c (u ∘ .inl) + aux_sym_10856 ℚ c (u ∘ .inr)) p.1 p.2 := fun u p => by
    simp [hA, mulVec, dotProduct, aux_eq_lem_11820, sum_eq_lem_212, Matrix.sum_apply, mul_comm]
  have pi : ∀ x w i, ∑ p, G (.inl i) p * (aux_sym_3178 ℚ c x + aux_sym_10856 ℚ c w) p.1 p.2 = x i := fun x w i => by
    have := aux_eq_lem_14169 c h₀ (aux_lem_13279 c _) (aux_lem_13279 c _) (Matrix.ext fun i j => (aux_sym_7835 (G *ᵥ A *ᵥ Sum.elim x w) (i, j)).symm.trans
      ((by rw [mulVec_mulVec, mulVec_mulVec, g1] : _ = (A *ᵥ Sum.elim x w) (i, j)).trans (aux_sym_7835 _ _)))
    exact (sum_congr rfl fun p _ => congrArg _ (aux_sym_7835 (Sum.elim x w) p).symm).trans (congrFun this i)
  obtain ⟨k, hk⟩ := aux_sym_713 (f := fun p : Fin n × aux_sym_6975 g × aux_sym_6975 g => c.ρ p.1 p.2.1 p.2.2) fun _ => h1 _ _ _
  obtain ⟨l, hl⟩ := aux_sym_713 (f := fun p : Fin n × aux_sym_6975 g × aux_sym_6975 g => G (.inl p.1) p.2) fun _ => g2 _ _
  obtain ⟨V, hV⟩ := aux_sym_9078.aux_sym_6397.aux_sym_4059.1 h
  have r : ∀ j, c.ρ j = aux_sym_3178 ℚ c (Pi.single j 1) + aux_sym_10856 ℚ c 0 := fun j => by
    rw [map_zero, add_zero, aux_sym_3178, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (s : Fin n → ℤ) (w : Fin m → ℝ), aux_sym_4629 ℝ a (toR (c.ρ j)) =
      aux_sym_3178 ℝ c (fun i => ((1 : Matrix _ _ ℤ) i j + 3 * s i : ℤ)) + aux_sym_10856 ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (aux_iff_lem_1141 c _).1 ((((aux_sym_2187 g).2.2 c.aux_sym_260).2.1 (aux_sym_4629 ℚ a (c.ρ j))).1 (by
      rw [aux_eq_lem_2889]
      exact nz z _ (Submodule.subset_span ⟨_, (aux_iff_lem_1141 c _).2 ⟨_, _, r j⟩, rfl⟩)))
    let q : AuxNs196 g ℤ →+* AuxNs196 g ℚ := (Int.castRingHom ℚ).mapMatrix
    obtain ⟨W, hW⟩ : ∃ W, aux_sym_4629 ℚ a (c.ρ j) = c.ρ j + (3 * (E 1 R)! : ℚ) • q W := by
      obtain ⟨K, e1⟩ : ∃ K, q K = (R ! : ℚ) • c.ρ j := ⟨of fun u v => k (j, u, v), Matrix.ext fun u v => (hk (j, u, v)).1⟩
      have e2 : aux_sym_7081 ℚ a = 1 + (3 * ((E 1 R)! * R !) : ℚ) • q V := (congrArg q hV).trans (by
        rw [map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl)
      have aux_sym_7858 : aux_sym_4629 ℚ a (c.ρ j) = c.ρ j + (aux_sym_7081 ℚ a * c.ρ j - c.ρ j * aux_sym_7081 ℚ a) * aux_sym_7081 ℚ a⁻¹ := by
        rw [sub_mul, mul_assoc (c.ρ j), aux_eq_lem_2787, mul_one, add_sub_cancel, aux_eq_lem_3197]
      refine ⟨(V * K - K * V) * a⁻¹.1, ?_⟩
      rw [aux_sym_7858, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = aux_sym_7081 ℚ a⁻¹ from rfl]
      generalize aux_sym_7081 ℚ a⁻¹ = b
      rw [e2]
      simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine ⟨fun i => ∑ p, l (i, p) * W p.1 p.2, fun i => w i, ?_⟩
    rw [← aux_eq_lem_2889, e, aux_eq_lem_1742, aux_eq_lem_799, aux_eq_lem_15426]
    refine congrArg (aux_sym_3178 ℝ c · + _) (funext fun i => (congrArg _ ?_).trans (Rat.cast_intCast _))
    have u := pi (Pi.single j 1) 0 i
    rw [← r] at u
    rw [← pi y w i, ← e, hW]
    simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, sum_add_distrib, u, Int.cast_add, Int.cast_mul, Int.cast_sum, (hl _).1, mul_sum]
    exact congrArg₂ _ (by simp [Pi.single_apply, one_apply]) (sum_congr rfl fun p _ => by simp [q]; ring)
  choose s w hX using h3
  refine ⟨of fun i j => (1 : Matrix _ _ ℤ) i j + 3 * s j i, fun i j => ⟨s j i, add_sub_cancel_left _ _⟩, fun x v => ?_⟩
  obtain ⟨v', e⟩ := aux_eq_lem_9725 h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : ∀ X : Fin n → Fin n → ℤ, (of X).map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X i j : ℝ) := fun X => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show aux_sym_3178 ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]

theorem aux_sym_2926 {T w x y : ℕ} (u1 : y ≤ T) (aux_sym_8753 : x ≤ T) (aux_sym_10939 : w ≤ T) (u4 : g ≤ T) (h_step_45198 : N ≤ T) :
    Le 99 T (((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !))) :=
  have a : Le 3 T (g + g) := (Le.aux_decl_256 u4).add (.aux_decl_256 u4)
  have b : Le 3 T (w * N ^ 2) := (Le.aux_decl_256 aux_sym_10939).mul (Le.pow (j := 0) (.aux_decl_256 h_step_45198) .aux_sym_373)
  have c : Le 5 T (N * (w * N ^ 2)) := (Le.aux_decl_256 h_step_45198).mul b.mono
  have d : Le 7 T (3 * (x ! * y !)) := Le.mul .aux_sym_373 ((Le.aux_lem_357 (j := 3) (.aux_decl_256 aux_sym_8753)).mul (Le.aux_lem_357 (j := 3) (.aux_decl_256 u1)))
  (((((a.mul a).mul (b.mul b)).add c).add .aux_sym_373).mul d).mono
theorem aux_decl_321 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_2187 : aux_sym_6390) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_9088 : AuxNs5361) (aux_sym_6849 : aux_sym_11004) (p : auxDef_2992) (o : auxDef_3747) : auxDef_4076 := by
  rintro lin aux_sym_9054 aux_sym_2767 D g m c R aux_sym_10648 sz ⟨t, t0, t1, red⟩ τ aux_sym_4565
  obtain ⟨N, n1, aux_sym_6544⟩ := aux_sym_9054 D g m c R aux_sym_10648 sz
  obtain ⟨b, ⟨nR, -⟩, -⟩ := aux_sym_10648
  obtain ⟨aux_sym_533, aux_sym_6506, h1, h2⟩ := sz
  have aux_sym_1403 : ∀ {q}, aux_sym_4554 R q → aux_sym_4554 (E 1 R) q := fun h => ⟨aux_sym_8093 1 h.1, aux_sym_8093 1 h.2⟩
  have aux_sym_1252 := fun a => matrix_exists_lem_5 aux_sym_2187 lin D.mem (b.E 1) (aux_sym_3620.aux_sym_10407 b ((((Le.aux_decl_256 aux_sym_533).add (.aux_decl_256 aux_sym_533)).mul ((Le.aux_decl_256 aux_sym_533).add (.aux_decl_256 aux_sym_533)) :
    Le 2 R _).mono)) (aux_sym_3620.aux_sym_10407 b (((Le.aux_decl_256 nR).add (.aux_decl_256 aux_sym_6506) : Le 1 R _).mono)) (fun _ _ _ => aux_sym_1403 (h1 _ _ _))
    (fun _ _ _ => aux_sym_1403 (h2 _ _ _)) (a := a)
  have dl := fun δ τ => aux_lem_14929 aux_sym_1247 aux_sym_10256 aux_sym_9088 aux_sym_6849 (aux_sym_2767 g t R b aux_sym_533 t0 t1) red (aux_decl_282 aux_sym_3490 (aux_lem_16505 c l1)) aux_sym_6544 (Nat.lt_succ_self _) (δ := δ) (τ := τ)
  have u1 : E 1 R ≤ E 16 R := up le_rfl
  have aux_sym_8753 : E 1 (E 1 R) ≤ E 16 R := up (aux_sym_3620.aux_eq_lem_9873 1 1 R).le
  have aux_sym_10939 : E 12 R ≤ E 16 R := up le_rfl
  have u4 := aux_sym_8093 16 aux_sym_533
  generalize E 1 (E 1 R) = x at aux_sym_1252 aux_sym_8753
  generalize E 1 R = y, E 12 R = w at aux_sym_1252 dl u1 aux_sym_10939
  refine ⟨((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !)),
    mul_pos (Nat.succ_pos _) (mul_pos three_pos (mul_pos x.factorial_pos y.factorial_pos)),
    up (aux_sym_302 (k := 16) b (aux_sym_2926 u1 aux_sym_8753 aux_sym_10939 u4 n1)), fun δ h x hx x' hx' e => ?_⟩
  have z : δ ∈ aux_sym_1148 c.aux_sym_260 := Subgroup.subset_closure (dl δ (τ x) (fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans (h i j))
    (aux_sym_4565 x hx).1 (e ▸ (aux_sym_4565 x' hx').1))
  replace h : AuxNs1940 _ δ.1 1 := fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (h i j)
  obtain ⟨X, cg, hX⟩ := aux_sym_1252 δ z h
  obtain ⟨X', -, hX'⟩ := aux_sym_1252 δ⁻¹ (inv_mem z) (aux_lem_17349 h)
  have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans
    ((aux_eq_lem_11082 D.mem (aux_lem_6207 hX hX') (by rw [mul_inv_cancel]; exact aux_lem_19186)).trans aux_eq_lem_9070.symm))
  have aux_sym_1524 := aux_lem_2494 D.mem l1 aux_sym_1247 p o z (γ := ⟨X, X', i, mul_eq_one_comm.1 i⟩) hX
  refine ⟨_, Subgroup.subset_closure ⟨aux_sym_1524, cg⟩, fun y hy => ?_⟩
  have v1 := aux_sym_4565 _ (aux_sym_1524.2.subset ⟨y, hy, rfl⟩)
  have v2 := aux_lem_25202 D.mem l1 aux_sym_1247 p hX (aux_sym_4565 y hy)
  exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)

end aux_sym_4729.B.AuxNs4604
