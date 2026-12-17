import Proofs.NumberField.NumberFieldMatrixSubmodule11
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 linear_map_iff_of_matrix_submodule_lem mem_of_matrix_submodule_lem_8 mem_of_matrix_submodule_lem_16 aux_decl_596 aux_sym_10238 aux_iff_lem_2036 aux_sym_4684 aux_sym_154 pp aux_sym_7290)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def aux_decl_106 (x : ℂ) : ℝ := complexDef_631 ![1, x]
section
variable (h0 : auxDef_6) (k : AuxStruct297) [NumberField k] {x y : ℂ}
include h0
theorem aux_sym_6363 (x : k) : aux_decl_106 x = Height.logHeight₁ x / Module.finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![1, x], 1, one_ne_zero, Function.ne_iff.2 ⟨0, by simp⟩,
    fun i => by fin_cases i <;> simp, by
      rw [Height.logHeight_swap, Height.logHeight₁_eq_logHeight,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]⟩).1
theorem aux_le_lem_4734 (hx : x ∈ k) : 0 ≤ aux_decl_106 x :=
  (aux_sym_6363 h0 k ⟨x, hx⟩).symm ▸ div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem aux_lem_24192 (hx : x ∈ k) (hy : y ∈ k) : aux_decl_106 (x * y) ≤ aux_decl_106 x + aux_decl_106 y := by
  rw [aux_sym_6363 h0 k ⟨x, hx⟩, aux_sym_6363 h0 k ⟨y, hy⟩, ← add_div]
  rw [show x * y = ((⟨x, hx⟩ * ⟨y, hy⟩ : k) : ℂ) from rfl, aux_sym_6363 h0 k]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)
theorem aux_eq_lem_15254 (hx : x ∈ k) (n : ℤ) : aux_decl_106 (x ^ n) = n.natAbs * aux_decl_106 x := by
  rw [aux_sym_6363 h0 k ⟨x, hx⟩, ← mul_div_assoc, ← Height.logHeight₁_zpow, ← aux_sym_6363 h0 k]
  exact congrArg aux_decl_106 (map_zpow₀ (algebraMap k ℂ) ⟨x, hx⟩ n).symm
theorem aux_lem_31490 (hx : x ∈ k) {n : ℤ} (n0 : n ≠ 0) : aux_decl_106 x ≤ aux_decl_106 (x ^ n) := by
  rw [aux_eq_lem_15254 h0 k hx]
  exact le_mul_of_one_le_left (aux_le_lem_4734 h0 k hx) (Nat.one_le_cast.2 (Int.natAbs_pos.2 n0))
variable {k} {κ : Type} [Fintype κ]
theorem aux_sym_8026 (y : κ → k) : ht y = ∑ i, aux_decl_106 (y i) := by simp only [ht, aux_sym_6363 h0 k, Finset.sum_div]
theorem aux_sym_10306 (y : κ → k) (i : κ) : aux_decl_106 (y i) ≤ ht y :=
  aux_sym_8026 h0 y ▸ Finset.single_le_sum (f := fun i => aux_decl_106 (y i)) (fun j _ => aux_le_lem_4734 h0 k (y j).2) (Finset.mem_univ i)
end

theorem aux_decl_388 {a : ℤ} (a0 : a ≠ 0) (b : ℂ) : ∃ S : Finset ℂ, S.card ≤ a.natAbs ∧ ∀ x, x ^ a = b → x ∈ S := by
  have key : ∀ (n : ℕ) (b : ℂ), 0 < n → ∃ S : Finset ℂ, S.card ≤ n ∧ ∀ x, x ^ n = b → x ∈ S := fun n b h =>
    ⟨(Polynomial.nthRoots n b).toFinset, (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n b),
      fun x e => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots h).2 e)⟩
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simpa using key n b (by omega)
  · simpa [inv_eq_iff_eq_inv] using key n b⁻¹ (by omega)
theorem finrank_le_of_complex_lem (k : AuxStruct297) [FiniteDimensional ℚ k] {a : ℤ} (a0 : a ≠ 0) {x : ℂ} (h : x ^ a ∈ k) : ∃ K : AuxStruct297,
    FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * a.natAbs ∧ x ∈ K := by
  classical
  obtain ⟨S, c, m⟩ := aux_decl_388 a0 (x ^ a)
  obtain ⟨K, a, b, d, e⟩ := aux_decl_182 k Unit (fun _ => x) (S.image fun y _ => y) fun σ hσ =>
    Finset.mem_image_of_mem (fun y (_ : Unit) => y) (m _ (by rw [← map_zpow₀, hσ _ h]))
  exact ⟨K, a, b, d.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans c)), e ()⟩
theorem aux_lem_32162 (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem eq_of_complex_lem_256 (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by rw [ex, ex, ← exp_int_mul]; congr 1; ring
theorem aux_ne_zero_lem_866 (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem aux_eq_lem_5043 : ex 0 = 1 := by simp [ex]
theorem eq_of_complex_lem_919 {x : ℂ} (h : x ≠ 0) : ∃ w, ex w = x :=
  ⟨log x / (2 * Real.pi * I), by rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log h]⟩

def aux_sym_7761 {R : Type} [CommRing R] (f : aux_sym_9930 r → R) : AuxNs4330 r R := of fun i j =>
  if i = j then 2 * f ⟨(i, i), le_rfl⟩ else f ⟨(min i j, max i j), min_le_max⟩ - f ⟨(i, i), le_rfl⟩ - f ⟨(j, j), le_rfl⟩
theorem aux_lem_15622 {R : Type} [CommRing R] (f : aux_sym_9930 r → R) : (aux_sym_7761 f).IsSymm := IsSymm.ext fun i j => by
  by_cases e : i = j
  · rw [e]
  · simp only [aux_sym_7761, of_apply, if_neg e, if_neg (Ne.symm e), min_comm j, max_comm j]; ring
theorem aux_eq_lem_6273 {R : Type} [CommRing R] (f : aux_sym_9930 r → R) (m : aux_sym_9930 r) :
    (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : R) else 0) ⬝ᵥ aux_sym_7761 f *ᵥ (fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0) =
      2 * f m := by
  obtain ⟨⟨i, j⟩, h⟩ := m
  rcases eq_or_ne i j with rfl | aux_sym_9412
  · have e : (fun k => if k = i ∨ k = i then (1 : R) else 0) = Pi.single i 1 := by ext k; simp [Pi.single_apply]
    simp only [e, single_dotProduct, mulVec_single_one, col_apply, one_mul]
    simp [aux_sym_7761]
  have e : (fun k => if k = i ∨ k = j then (1 : R) else 0) = Pi.single i 1 + Pi.single j 1 := by
    ext k
    by_cases a : k = i
    · subst a; simp [aux_sym_9412]
    · by_cases b : k = j
      · subst b; simp [a]
      · simp [a, b]
  simp only [e, mulVec_add, add_dotProduct, single_dotProduct, mulVec_single_one, col_apply, Pi.add_apply]
  simp [aux_sym_7761, aux_sym_9412, aux_sym_9412.symm, min_eq_left h, max_eq_right h, min_eq_right h, max_eq_left h]
  ring
def aux_sym_5202 (S : aux_sym_3628 r) (o : aux_sym_6554 r) : ℂ := (fun j => (aux_sym_317 o j : ℂ)) ⬝ᵥ S *ᵥ fun j => (aux_sym_317 o j : ℂ)
theorem eq_of_complex_lem_713 (c : ℂ) (S : aux_sym_3628 r) (o : aux_sym_6554 r) : aux_sym_5202 (c • S) o = c * aux_sym_5202 S o := by simp [aux_sym_5202, smul_mulVec]
theorem aux_eq_zero_lem_655 (S : aux_sym_3628 r) : aux_sym_5202 S none = 0 := by simp [aux_sym_5202, aux_sym_317, dotProduct]
theorem eq_of_complex_lem_968 (f : aux_sym_9930 r → ℂ) (m : aux_sym_9930 r) : aux_sym_5202 (aux_sym_7761 f) (some m) = 2 * f m := by
  rw [← aux_eq_lem_6273]; simp only [aux_sym_5202, aux_sym_317, Option.elim, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one, Rat.cast_zero]

section
variable (E : Ext)
include E
theorem aux_eq_lem_13636 (M : ℕ) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {S : aux_sym_3628 r} (hS : S.IsSymm) (k : aux_sym_3063 g r M) :
    co M (T + aux_sym_161 g S) k = co M T k * ex (aux_sym_5202 S k.1 / 2) := by
  obtain ⟨m, e1, e2, aux_sym_7858, -⟩ := shift E hT hS
  rw [(((E.b.2.1 g r).1 _ m).2.2.2 M k).1, (((E.b.2.1 g r).1 _ hT).2.2.2 M k).1, e1, e2, aux_sym_7858, mul_assoc, ← aux_lem_32162,
    ← add_div, add_mulVec, dotProduct_add]
  rfl
theorem aux_lem_2618 {𝔲 𝔳 : Sub r} (h : 𝔲 ≤ 𝔳) : aux_decl_215 g 𝔲 ≤ aux_decl_215 g 𝔳 := fun _ x =>
  ((aux_iff_lem_1976 E).1 x).elim fun S s => (aux_iff_lem_1976 E).2 ⟨S, h s.1, s.2⟩
theorem aux_lem_7208 {𝔳 : Sub r} (h : aux_sym_9860 𝔳) : auxDef_2385 id (aux_decl_215 g 𝔳) ∧ ∀ N, AuxNs4273 𝔳 N → AuxNs4273 (aux_decl_215 g 𝔳).toSubmodule N := by
  have t : AuxNs2322 (⊥ : Lie 0) (⊥ : Submodule ℚ (aux_sym_2832.aux_sym_8656 0 r ℚ)) 𝔳 := ⟨fun _ _ => Subsingleton.elim _ _, h,
    fun _ _ _ _ => Subsingleton.elim _ _, fun v _ w _ => by rw [Subsingleton.elim v w, aux_sym_6869, sub_self]; exact zero_mem _⟩
  have i : Function.Injective (Fin.elim0 : Fin 0 → Fin g) := fun a => a.elim0
  have e : aux_decl_215 g 𝔳 = aux_sym_9600 (ih r Fin.elim0) (mk false ⊥ ⊥ 𝔳) := LieSubalgebra.ext _ _ fun A => by
    simp [aux_iff_lem_1976 E, aux_iff_lem_1423 (aux_injective_lem_212 i), aux_iff_lem_156 E t, aux_eq_lem_14500, aux_lem_32589]
  rw [e]
  exact ⟨aux_lem_15136 E t i fun _ b => b.elim0, fun N s => aux_lem_21643 (aux_injective_lem_212 i) (aux_lem_2914 E ⟨t, bot_le, bot_le, s⟩)⟩
theorem aux_le_lem_6824 {𝔲 𝔳 : Sub r} (hu : aux_sym_9860 𝔲) {T T₁ : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (le : aux_decl_215 g 𝔳 ≤ aux_sym_2974 𝔲 T)
    (h : T₁ ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔳) T) : aux_sym_2974 (𝔲 ⊔ 𝔳) T₁ ≤ aux_sym_2974 𝔲 T := by
  refine sup_le (((E.aux_sym_2765.2.2.2.2.1 g r).2.2 T₁ h.1).2.1 _ ?_) fun x y => ?_
  · simpa using add_mem (aux_lem_27600 le h.2) (((E.aux_sym_2765.2.2.2.2.1 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1.2.2
  · obtain ⟨_, s0, rfl⟩ := (aux_iff_lem_1976 E).1 y
    obtain ⟨S, s, S', s', rfl⟩ := Submodule.mem_sup.1 s0
    simpa [aux_sym_2974, aux_sym_7463 _ _ _ _ _ _ _ _ E.aux_sym_2765.1] using add_mem ((le_sup_right : aux_decl_215 g 𝔲 ≤ aux_sym_2974 𝔲 T) ((aux_iff_lem_1976 E).2 ⟨S, s, rfl⟩) :
      _ ∈ aux_sym_2974 𝔲 T) (le ((aux_iff_lem_1976 E).2 ⟨S', s', rfl⟩))
theorem aux_eq_lem_5564 {𝔳 : Sub r} (h : aux_sym_9860 𝔳) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {A : AuxNs196 (g + r) ℂ}
    (x : aux_sym_8744 T - A ∈ aux_sym_2832.aux_sym_13 (aux_decl_215 g 𝔳)) : ∃ X ∈ aux_sym_10858 g r, aux_sym_8744 X = A := by
  obtain ⟨S, s, e⟩ := (complex_iff_lem_92 E).1 (neg_mem x)
  obtain ⟨X, a, b⟩ := aux_sym_9066 E hT (aux_lem_6210 h s)
  exact ⟨X, a, by rw [b, ← e]; abel⟩
theorem aux_lem_27902 (aux_sym_629 : auxDef_5463) {𝔲 𝔳 : Sub r} (hu : aux_sym_9860 𝔲) (aux_sym_6589 : aux_sym_9860 𝔳) {N : ℕ} (s : AuxNs4273 𝔳 N) {T T' T₁ T₁' : aux_sym_3628 (g + r)}
    (hT : T ∈ aux_sym_10858 g r) (hT' : T' ∈ aux_sym_10858 g r) (le : aux_decl_215 g 𝔳 ≤ aux_sym_2974 𝔲 T') (h : T₁ ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔳) T)
    (h' : T₁' ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔳) T') {Y : ℝ} (nb : auxDef_11161 (𝔲 ⊔ 𝔳) Y T₁ T₁') : auxDef_11161 𝔲 (N + Y) T T' := by
  obtain ⟨𝔞, N₀, hN, ad, sz, fib⟩ := nb
  obtain ⟨nil, sp⟩ := aux_lem_7208 E (g := g) aux_sym_6589
  have gb : ∀ {X X' : aux_sym_3628 (g + r)}, X ∈ aux_sym_10858 g r → X' ∈ aux_sym_10858 g r →
      aux_sym_2836 X X' ∈ aux_sym_10858 _ _ ∧ aux_sym_8744 (aux_sym_2836 X X') = aux_sym_5776 (aux_sym_8744 X) (aux_sym_8744 X') := fun x y =>
    ⟨((aux_sym_629 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((aux_sym_629 _ r _ r).1 _ _).2.2 (((aux_sym_629 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  obtain ⟨𝔮, par, z, aux_sym_8218⟩ := aux_sym_2472 Function.injective_id nil nil ad.2.1 (aux_lem_21235 sz (Nat.le_add_left N₀ N))
    (sp _ (of_matrix_lem_315 s (Nat.le_add_right N N₀))) (sp _ (of_matrix_lem_315 s (Nat.le_add_right N N₀)))
  simp only [aux_eq_lem_4836, aux_eq_lem_13177] at aux_sym_8218
  refine ⟨𝔮, N + N₀, by push_cast; linarith, ⟨(gb hT hT').1, par, (gb hT hT').2 ▸ (aux_sym_8218 _ _).2
    ⟨_, _, (gb h.1 h'.1).2 ▸ ad.2.2, by simpa using neg_mem h.2, by simpa using neg_mem h'.2⟩⟩, z,
    fun U ⟨mU, hU⟩ W aux_sym_5687 aux_sym_7403 => ⟨aux_sym_5687, ?_⟩⟩
  obtain ⟨A', A, hA, n', n⟩ := (aux_sym_8218 _ _).1 ((gb mU aux_sym_5687).2 ▸ aux_sym_7403.2.2)
  obtain ⟨X', x', rfl⟩ := aux_eq_lem_5564 E aux_sym_6589 mU n'
  obtain ⟨X, x, rfl⟩ := aux_eq_lem_5564 E aux_sym_6589 aux_sym_5687 n
  have := (fib X' ⟨x', by
    convert sub_mem (aux_lem_27600 (aux_lem_2618 E le_sup_left) hU) (aux_lem_27600 (aux_lem_2618 E le_sup_right) (add_mem n' h.2)) using 1
    abel⟩ X x ⟨(gb x' x).1, ad.2.1, (gb x' x).2 ▸ hA⟩).2
  convert add_mem (aux_lem_27600 (aux_le_lem_6824 E hu hT' le h') this) (aux_lem_27600 le (add_mem n h'.2)) using 1
  abel
theorem aux_lem_7414 {𝔲 𝔳 : Sub r} (hu : aux_sym_9860 𝔲) (le : 𝔳 ≤ 𝔲) {N B : ℕ} (s : AuxNs4273 𝔳 N) {T T₁ : aux_sym_3628 (g + r)}
    (hT : T ∈ aux_sym_10858 g r) (h : T₁ ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔳) T) (i : auxDef_12950 𝔲 B T₁) : auxDef_12950 𝔲 (N + B) T := by
  obtain ⟨𝔫, aux_sym_9307, sub, aux_sym_1793, sz⟩ := i
  have aux_sym_6589 : aux_sym_9860 𝔳 := fun S x => hu S (le x)
  obtain ⟨nil, sp⟩ := aux_lem_7208 E (g := g) aux_sym_6589
  obtain ⟨𝔮, par, z, aux_sym_8218⟩ := aux_sym_98 Function.injective_id nil aux_sym_9307.2.1 (aux_lem_21235 sz (Nat.le_add_left B N))
    (sp _ (of_matrix_lem_315 s (Nat.le_add_right N B)))
  simp only [aux_eq_lem_4836, aux_eq_lem_13177] at aux_sym_8218
  have aux_sym_1247 : aux_decl_215 g 𝔳 ≤ aux_sym_2974 𝔲 T := (aux_lem_2618 E le).trans le_sup_right
  have ad : ∀ {𝔩 : Lie (g + r)} {X}, aux_sym_2832.aux_sym_5787 𝔩 X → ∀ a ∈ aux_sym_2832.aux_sym_13 𝔩, aux_sym_8744 X * a - a * aux_sym_8744 X ∈ aux_sym_2832.aux_sym_13 𝔩 := fun x a y =>
    mem_of_submodule_linear_map_lem_2 (LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) _ x.2.2 y
  refine ⟨𝔮, ⟨hT, par, fun A x => ?_⟩, fun X x => ⟨x.1, ?_⟩, fun x => aux_sym_1793 fun X y => ⟨y.1, ?_⟩, z⟩
  · obtain ⟨a, y, n⟩ := (aux_sym_8218 _).1 (aux_sym_4536 x)
    refine (aux_sym_8218 _).2 ⟨_, ad aux_sym_9307 a y, ?_⟩
    have b := mem_of_matrix_submodule_lem_16 (aux_lem_18595 Function.injective_id nil aux_sym_9307.2.1) a ((iff_of_complex_lem_98 (aux_injective_lem_212 Function.injective_id)).2
      ⟨a, y, by rw [aux_eq_lem_4836, aux_eq_lem_13177]⟩) _ h.2
    convert add_mem (ad (((E.aux_sym_2765.2.2.2.2.1 g r).2.2 T hT).2.2.2.2.2 𝔳 aux_sym_6589).2.1 _ n) b using 1
    noncomm_ring
  · obtain ⟨a, y, n⟩ := (aux_sym_8218 _).1 x.2
    obtain ⟨X₁, x₁, e⟩ := aux_eq_lem_5564 E aux_sym_6589 x.1 (A := aux_sym_8744 T₁ + a) (by convert sub_mem n h.2 using 1; abel)
    have := (sub ⟨x₁, by simpa [e] using y⟩).2
    rw [e, add_sub_cancel_left, ← sup_eq_left.2 le] at this
    simpa using add_mem (aux_lem_27600 (aux_le_lem_6824 E hu hT aux_sym_1247 h) this) (aux_lem_27600 aux_sym_1247 n)
  · have := (x ⟨y.1, (aux_sym_8218 _).2 ⟨_, y.2, by simpa using h.2⟩⟩).2
    simpa using sub_mem this (aux_lem_27600 (aux_lem_2618 E le) h.2)
theorem mem_of_subgroup_lem_22 {𝔲 : Sub r} {Γ : Subgroup (aux_sym_5458 (g + r))} (hΓ : ∀ γ ∈ Γ, AuxNs3229 γ) {T T' T₁ T₁' : aux_sym_3628 (g + r)}
    (hT' : T' ∈ aux_sym_10858 g r) (h : T₁ ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T) (h' : T₁' ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T')
    (o : T₁' ∈ aux_sym_1032 Γ (aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T₁)) : T' ∈ aux_sym_1032 Γ (aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T) := by
  obtain ⟨γ, hγ, X, x, rfl⟩ := o
  obtain ⟨-, a, -, b⟩ := E.aux_sym_2765.2.2.2.2.2.1 g r _ ((E.aux_sym_2765.2.1 g r).2.2.1 γ (hΓ γ hγ)).1
  have : T' ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) (aux_sym_47 γ.1 X) := ⟨hT', by simpa using neg_mem h'.2⟩
  rw [(E.fr.hL2 _).1, ← ((b _ _ (a 𝔲)).2.2 X x.1).2.2.1] at this
  obtain ⟨X', x', rfl⟩ := this
  exact ⟨γ, hγ, X', ⟨x'.1, by simpa using add_mem (add_mem x'.2 x.2) h.2⟩, ((E.fr.hL2 _).1 _ _).symm⟩
end
end aux_sym_2832.aux_sym_6662
