import Proofs.NumberField.NumberFieldPolyMatrix41
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 linear_map_iff_of_matrix_submodule_lem mem_of_matrix_submodule_lem_8 mem_of_matrix_submodule_lem_16 aux_decl_596 aux_sym_10238 aux_iff_lem_2036 aux_sym_4684 aux_sym_154 pp aux_sym_7290)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def auxDef_10927 (M : ℕ) (T : aux_sym_3628 (g + r)) (O : ValuationSubring ℂ) (c : aux_sym_6554 r → aux_sym_6119 g M) : Prop :=
  ∀ o c', O.valuation (co M T (o, c')) ≤ O.valuation (co M T (o, c o))
def aux_sym_10120 {M : ℕ} (c : aux_sym_6554 r → aux_sym_6119 g M) (m : aux_sym_9930 r) : aux_sym_3063 g r M × aux_sym_3063 g r M := ((some m, c (some m)), (none, c none))
def AuxNs5964 (M : ℕ) (T : aux_sym_3628 (g + r)) (k : AuxStruct297) (c : aux_sym_6554 r → aux_sym_6119 g M) (a : aux_sym_9930 r → ℤ) (O : ValuationSubring ℂ) : Prop :=
  O.valuation (M : ℂ) = 1 ∧ complexDef_463 M T O ∧ auxDef_10927 M T O c ∧ a ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧ π ≠ 0 ∧
    ∀ m, O.valuation (aux_sym_638 (co M T) (aux_sym_10120 c m)) = O.valuation (π : ℂ) ^ a m
def aux_sym_2730 (a : aux_sym_9930 r → ℤ) : AuxNs4330 r ℚ := (aux_sym_7761 a).map Int.cast

theorem aux_lem_4283 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} {a : ℤ} (a0 : a ≠ 0) (h : x ^ a = 1) : x = 1 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · exact (pow_eq_one_iff_of_nonneg zero_le (by omega)).1 ((zpow_natCast x n).symm.trans h)
  · exact (pow_eq_one_iff_of_nonneg (n := n) zero_le (by omega)).1 (inv_eq_one.1 (by rwa [_root_.zpow_neg, zpow_natCast] at h))
theorem sum_prod_eq_of_finset_lem_13 {Γ ι : Type} [CommGroupWithZero Γ] {x : Γ} (h : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ h]
theorem of_complex_lem_667 {M : ℕ} {T : aux_sym_3628 (g + r)} {O : ValuationSubring ℂ} {c : aux_sym_6554 r → aux_sym_6119 g M} (b : auxDef_10927 M T O c) {a : aux_sym_9930 r → ℤ}
    {γ : O.ValueGroup} (h_step_18614 : γ ≠ 0) (h : ∀ m, O.valuation (aux_sym_638 (co M T) (aux_sym_10120 c m)) = γ ^ a m) {𝔲 : Sub r} {κ : AuxNs4330 r ℚ}
    (hκ : κ ∈ 𝔲) (e : ∀ m, aux_sym_7848 κ m = a m) : ¬ AuxNs104 M 𝔲 T O := by
  rintro ⟨χ, c', h1, h2, h3⟩
  have v : ∀ o, O.valuation (co M T (o, c' o)) = O.valuation (co M T (o, c o)) := fun o => le_antisymm (b _ _) (h2 _ _)
  have z : ∑ m, a m * χ m = 0 := by
    have := h1 κ hκ
    simp only [e, mul_comm (χ _ : ℚ)] at this
    exact_mod_cast this
  refine h3 ?_
  rw [map_prod, ← zpow_zero γ, ← z, ← sum_prod_eq_of_finset_lem_13 h_step_18614]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [map_zpow₀, map_div₀, v, v, ← map_div₀, _root_.zpow_mul, ← h]
  rfl
theorem complex_ne_zero_of_number_field_lem_2 (k : AuxStruct297) [NumberField k] {O : ValuationSubring ℂ} {p : ℕ} (p0 : p ≠ 0) (h : O.valuation (p : ℂ) < 1) :
    ∃ π : k, O.valuation (π : ℂ) < 1 ∧ π ≠ 0 ∧ ∀ x : k, x ≠ 0 → ∃ a : ℤ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ a := by
  obtain ⟨π, a, b, -, c⟩ := aux_sym_6091.aux_sym_5345.aux_sym_4795 (O.comap (algebraMap k ℂ)) (Nat.cast_ne_zero.2 p0)
    ((aux_sym_6091.aux_sym_5345.comap_iff_of_ring_hom_lem_22 _ O _).2 (by rwa [map_natCast]))
  have key : ∀ x ∈ O.comap (algebraMap k ℂ), x ≠ 0 → ∃ n : ℕ,
      O.valuation (algebraMap k ℂ x) = O.valuation (algebraMap k ℂ π) ^ n := fun x m x0 => (c x m x0).imp fun n e => by
    rw [← map_pow] at e
    rw [← map_pow, ← map_pow]
    exact le_antisymm ((aux_sym_6091.aux_sym_5345.comap_lem_5 _ O _ _).1 e.le) ((aux_sym_6091.aux_sym_5345.comap_lem_5 _ O _ _).1 e.ge)
  refine ⟨π, (aux_sym_6091.aux_sym_5345.comap_iff_of_ring_hom_lem_22 _ O _).1 b, a, fun x x0 => ((O.comap (algebraMap k ℂ)).mem_or_inv_mem x).elim (fun m => ?_)
    fun m => ?_⟩
  · obtain ⟨n, e⟩ := key x m x0
    exact ⟨n, e.trans (zpow_natCast _ n).symm⟩
  · obtain ⟨n, e⟩ := key _ m (inv_ne_zero x0)
    rw [map_inv₀, map_inv₀, inv_eq_iff_eq_inv] at e
    exact ⟨-n, e.trans (by rw [_root_.zpow_neg, zpow_natCast]; rfl)⟩
theorem aux_eq_lem_10860 (a : aux_sym_9930 r → ℤ) (m : aux_sym_9930 r) : aux_sym_7848 ((2 : ℚ)⁻¹ • aux_sym_2730 a) m = a m := by
  have : aux_sym_2730 a = aux_sym_7761 fun m => (a m : ℚ) := by ext i j; simp [aux_sym_2730, aux_sym_7761, apply_ite (Int.cast : ℤ → ℚ)]
  rw [aux_sym_7848, smul_mulVec, dotProduct_smul, this, aux_eq_lem_6273, smul_eq_mul]
  ring
theorem submodule_lem_15 (a : aux_sym_9930 r → ℤ) : aux_sym_9860 (Submodule.span ℚ {aux_sym_2730 a}) := fun S h => by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact ((aux_lem_15622 a).map _).smul c
theorem submodule_lem_14 {a : aux_sym_9930 r → ℤ} {n : ℕ} (h : ∀ m, |a m| ≤ n) : AuxNs4273 (Submodule.span ℚ {aux_sym_2730 a}) (3 * n) :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self _, aux_sym_7761 a, fun i j => by
    have x := abs_le.1 (h ⟨(i, i), le_rfl⟩)
    have y := abs_le.1 (h ⟨(j, j), le_rfl⟩)
    have z := abs_le.1 (h ⟨(min i j, max i j), min_le_max⟩)
    simp only [aux_sym_7761, of_apply, abs_le]
    split_ifs <;> omega, rfl⟩)
theorem aux_lem_27832 {𝔩 : Lie (g + r)} {N : ℕ} (h : AuxNs4273 𝔩.toSubmodule N) : aux_sym_1601 𝔩 N := ⟨1, aux_sym_7288.G.aux_sym_9937, le_trans h
  (Submodule.span_mono fun _ x => ⟨x.1, x.2.imp fun _ y => ⟨y.1, y.2.trans (by simp [aux_sym_345])⟩⟩)⟩
theorem submodule_eq_of_complex_lem (E : Ext) (M : ℕ) (a : aux_sym_9930 r → ℤ) {X : aux_sym_3628 (g + r)} (hX : X ∈ aux_sym_10858 g r) {η : ℂ} (h : η ≠ 0) :
    ∃ X₁ ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g (Submodule.span ℚ {aux_sym_2730 a})) X, (∀ i, co M X₁ i = co M X i * η ^ (i.1.elim 0 a : ℤ)) ∧
      ∀ i, aux_sym_638 (co M X₁) i = aux_sym_638 (co M X) i * η ^ ((i.1.1.elim 0 a : ℤ) - i.2.1.elim 0 a) := by
  obtain ⟨w, rfl⟩ := eq_of_complex_lem_919 h
  have e : aux_sym_3549 ℂ (aux_sym_2730 a) = aux_sym_7761 fun m => (a m : ℂ) := by ext i j; simp [aux_sym_2730, aux_sym_7761, apply_ite (Rat.cast : ℚ → ℂ)]
  have c : ∀ i, co M (X + aux_sym_161 g (w • aux_sym_3549 ℂ (aux_sym_2730 a))) i = co M X i * ex w ^ (i.1.elim 0 a : ℤ) := fun ⟨o, c⟩ => by
    rw [e, aux_eq_lem_13636 E M hX ((aux_lem_15622 _).smul w), eq_of_complex_lem_713, ← eq_of_complex_lem_256]
    congr 2
    cases o
    · simp [aux_eq_zero_lem_655]
    · rw [eq_of_complex_lem_968]; simp; ring
  refine ⟨_, ?_, c, fun i => by rw [aux_sym_638, aux_sym_638, c, c, zpow_sub₀ h, div_mul_div_comm]⟩
  rw [(((E.aux_sym_2765.2.2.2.2.1 g r).2.2 X hX).2.2.2.2.2 _ (submodule_lem_15 a)).2.2.2]
  exact ⟨_, Submodule.smul_mem _ w (aux_sym_8489 (Submodule.mem_span_singleton_self _)), rfl⟩

theorem of_number_field_submodule_lem (E : Ext) (h0 : auxDef_6) (wt : aux_sym_10314) {M n q : ℕ} {A W : ℝ} (aux_sym_2105 : 0 < A) (aux_sym_5737 : 0 ≤ W)
    (hq : Fintype.card (aux_sym_3063 g r M) ^ 2 ≤ q) {T T' : aux_sym_3628 (g + r)} {k : AuxStruct297} [NumberField k] {y y'} (hT : aux_sym_7939 M T k y)
    (hT' : aux_sym_7939 M T' k y') (c : aux_sym_6554 r → aux_sym_6119 g M) {a : aux_sym_9930 r → ℤ} (ha : ∀ m, |a m| ≤ n)
    (H : ∀ T₁ ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g (Submodule.span ℚ {aux_sym_2730 a})) T, ∀ T₁' ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g (Submodule.span ℚ {aux_sym_2730 a})) T',
      ∀ (K : AuxStruct297) [NumberField K] z z', aux_sym_7939 M T₁ K z → aux_sym_7939 M T₁' K z' →
      aux_sym_7418 K (fun O => complexDef_221 (aux_sym_638 (co M T₁)) (aux_sym_638 (co M T₁')) O ∧ complexDef_463 M T₁' O ∧ ¬ AuxNs104 M ⊥ T₁' O) (ht z / A + W)) :
    aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (co M T)) (aux_sym_638 (co M T')) O ∧ AuxNs5964 M T' k c a O)
      (n * (n * n * ((1 + q * (2 * n)) * (ht y / A + W)))) := by
  have aux_sym_3129 := aux_sym_6339 y
  refine aux_lem_28305 (by positivity) ?_
  rintro O₁ ⟨-, -, -, -, a0, π₁, -, h_step_47251, v₁⟩
  obtain ⟨m₁, a1⟩ := Function.ne_iff.1 a0
  have aux_sym_5420 : ∀ m, (a m).natAbs ≤ n := fun m => by have := abs_le.1 (ha m); omega
  have z0 : aux_sym_638 (co M T') (aux_sym_10120 c m₁) ≠ 0 := fun e => by
    have := v₁ m₁
    rw [e, map_zero] at this
    exact zpow_ne_zero _ ((map_ne_zero _).2 fun x => h_step_47251 (Subtype.ext x)) this.symm
  obtain ⟨η, aux_sym_5940, hη⟩ : ∃ η : ℂ, η ≠ 0 ∧ η ^ a m₁ = (aux_sym_638 (co M T') (aux_sym_10120 c m₁))⁻¹ := by
    obtain ⟨w, e⟩ := eq_of_complex_lem_919 (inv_ne_zero z0)
    exact ⟨ex (w / a m₁), aux_ne_zero_lem_866 _, by rw [← eq_of_complex_lem_256, mul_div_cancel₀ _ (Int.cast_ne_zero.2 a1), e]⟩
  obtain ⟨T₁', w', c', r'⟩ := submodule_eq_of_complex_lem E M a hT'.1 aux_sym_5940
  obtain ⟨S, cS, aux_sym_6263⟩ := aux_decl_388 a1 (aux_sym_638 (co M T) (aux_sym_10120 c m₁))⁻¹
  have aux_sym_2917 : ∀ (σ : ℂ ≃+* ℂ) x, (aux_sym_638 (co M T') = fun i => σ (aux_sym_638 (co M T) i)) → σ x = η →
      x ^ a m₁ = (aux_sym_638 (co M T) (aux_sym_10120 c m₁))⁻¹ := fun σ x e h => σ.injective (by rw [map_zpow₀, h, hη, e, map_inv₀])
  refine aux_lem_11278 (card_of_prime_complex_lem wt S (fun x O => AuxNs5964 M T' k c a O ∧ ∃ σ, AuxNs3849 O σ ∧
    (aux_sym_638 (co M T') = fun i => σ (aux_sym_638 (co M T) i)) ∧ σ x = η) (fun x _ => aux_lem_28305 (by positivity) ?_)
    fun O _ ⟨⟨σ, i, e⟩, b⟩ => ⟨σ.symm η, aux_sym_6263 _ (aux_sym_2917 σ _ e (σ.apply_symm_apply η)), b, σ, i, e, σ.apply_symm_apply η⟩)
    (fun _ => id) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (cS.trans (aux_sym_5420 m₁))) (by positivity))
  rintro O₂ ⟨-, σ₂, -, e₂, x₂⟩
  have hx := aux_sym_2917 σ₂ x e₂ x₂
  have mk : ∀ i, aux_sym_638 (co M T) i ∈ k := fun i => hT.2.2 i ▸ (y i).2
  have mk' : ∀ i, aux_sym_638 (co M T') i ∈ k := fun i => hT'.2.2 i ▸ (y' i).2
  obtain ⟨K₁, _, l₁, d₁, n₁⟩ := finrank_le_of_complex_lem k a1 (hη ▸ inv_mem (mk' _))
  obtain ⟨K, _, l₂, d₂, n₂⟩ := finrank_le_of_complex_lem K₁ a1 (hx ▸ l₁ (inv_mem (mk _)))
  have := aux_sym_1319 K
  have le := l₁.trans l₂
  obtain ⟨T₁, w, -, r₁⟩ := submodule_eq_of_complex_lem E M a hT.1 (η := x) fun e => aux_sym_5940 (by rw [← x₂, e, map_zero])
  have aux_sym_3055 := H T₁ w T₁' w' K (fun i => ⟨_, mul_mem (le (mk i)) (zpow_mem n₂ _)⟩)
    (fun i => ⟨_, mul_mem (le (mk' i)) (zpow_mem (l₂ n₁) _)⟩) ⟨w.1, le hT.2.1, fun i => (r₁ i).symm⟩
    ⟨w'.1, le hT.2.1, fun i => (r' i).symm⟩
  refine aux_lem_11278 (((wt k).2.2.2 K _ _ (n * n) le).2 (d₂.trans ((Nat.mul_le_mul (d₁.trans
    (Nat.mul_le_mul_left _ (aux_sym_5420 m₁))) (aux_sym_5420 m₁)).trans_eq (by ring))) aux_sym_3055) ?_ ?_
  · rintro O ⟨⟨-, aux_sym_1573, b, -, π, -, -, v⟩, σ, i, e, h⟩
    have one : O.valuation (π : ℂ) * O.valuation η = 1 := aux_lem_4283 a1 (by
      rw [mul_zpow, ← v, ← map_zpow₀, hη, ← map_mul, mul_inv_cancel₀ z0, map_one])
    refine ⟨⟨σ, i, funext fun j => by rw [r', r₁, map_mul, map_zpow₀, h, e]⟩, fun s => by simpa [c'] using aux_sym_1573 s,
      of_complex_lem_667 (c := c) (a := 0) (fun o s => ?_) one_ne_zero (fun m => ?_) (zero_mem _) fun m => by simp [aux_sym_7848]⟩
    · rw [c', c', map_mul, map_mul]
      exact mul_le_mul_left (b o s) _
    · rw [r', map_mul, map_zpow₀, v]
      simp [aux_sym_10120, ← mul_zpow, one]
  · have hx' : aux_decl_106 x ≤ ht y := (aux_lem_31490 h0 K n₂ a1).trans (by
      rw [hx, ← _root_.zpow_neg_one, aux_eq_lem_15254 h0 k (mk _), ← hT.2.2]; simpa using aux_sym_10306 h0 y _)
    have aux_sym_1303 : ∀ o : aux_sym_6554 r, (o.elim 0 a : ℤ).natAbs ≤ n := by rintro (_ | m); exacts [Nat.zero_le n, aux_sym_5420 m]
    have s : ∑ i : aux_sym_3063 g r M × aux_sym_3063 g r M, aux_decl_106 (aux_sym_638 (co M T) i * x ^ ((i.1.1.elim 0 a : ℤ) - i.2.1.elim 0 a)) ≤
        ∑ i, (aux_decl_106 (y i) + 2 * n * ht y) := Finset.sum_le_sum fun i _ => (aux_lem_24192 h0 K (le (mk i)) (zpow_mem n₂ _)).trans (by
      rw [aux_eq_lem_15254 h0 K n₂, hT.2.2]
      refine add_le_add_right (mul_le_mul ?_ hx' (aux_le_lem_4734 h0 K n₂) (by positivity)) _
      exact_mod_cast (Int.natAbs_sub_le _ _).trans ((add_le_add (aux_sym_1303 _) (aux_sym_1303 _)).trans_eq (two_mul n).symm))
    rw [Finset.sum_add_distrib, ← aux_sym_8026 h0, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ← sq, nsmul_eq_mul] at s
    rw [aux_sym_8026 h0, Nat.cast_mul, mul_add (1 + _), ← mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right (s.trans ?_) aux_sym_2105.le)
      (le_mul_of_one_le_left aux_sym_5737 (le_add_of_nonneg_right (by positivity)))) (by positivity)
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hq) (show 0 ≤ 2 * n * ht y by positivity)
    linarith

theorem aux_le_lem_7454 {h h' A Z W q n t : ℝ} (h0 : 0 ≤ h) (aux_sym_2105 : 0 < A) (aux_sym_10725 : 1 ≤ Z) (q0 : 0 ≤ q) (n0 : 0 < n)
    (hn : 3 * q ^ 2 * A ≤ n) (e : h' ≤ q * h) (ht : t ≤ Z * (h / (3 * A * Z) + W)) :
    h / (3 * A * Z) + W + (q * (h' / n) + t) ≤ h / A + (W + Z * W) := by
  have a : h / (3 * A * Z) ≤ h / (3 * A) := div_le_div_of_nonneg_left h0 (by positivity) (by nlinarith)
  have b : Z * (h / (3 * A * Z) + W) = h / (3 * A) + Z * W := by field_simp
  have c : q * (h' / n) ≤ h / (3 * A) := by
    rw [← mul_div_assoc, div_le_div_iff₀ n0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn h0, mul_le_mul_of_nonneg_left e (mul_nonneg q0 aux_sym_2105.le)]
  have d : h / A = 3 * (h / (3 * A)) := by field_simp
  linarith

set_option maxHeartbeats 400000 in
theorem aux_lem_15307 (E : Ext) (h0 : auxDef_6) : aux_sym_7288.auxDef_10554 := by
  intro lw wt aux_sym_10288 _ aux_sym_9404 _ _ _ aux_sym_629 _ rc g
  refine aux_sym_6693 (aux_lem_9112 (lw g) (rc g)) fun M M0 ⟨l, rc⟩ r => ?_
  obtain ⟨cc, rc⟩ := rc r
  obtain ⟨_, _, aux_sym_1573, -⟩ := l.2.1 g (.inl rfl)
  replace aux_sym_9404 := aux_sym_9404 g r M _ _ aux_sym_1573
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (aux_sym_3063 g r M) ^ 2 ≤ q := ⟨_, le_rfl⟩
  have aux_sym_6514 := (((aux_sym_7730.const 3).mul ((aux_sym_7730.const q).pow 2)).mul aux_sym_7730.aux_decl_6).add aux_sym_7730.aux_sym_105
  have h_step_48014 := (((aux_sym_7730.const (Fintype.card (aux_sym_6554 r → aux_sym_6119 g M))).mul (((aux_sym_7730.aux_sym_105.mul aux_sym_6514).add aux_sym_7730.aux_sym_62).pow (Fintype.card (aux_sym_9930 r)))).mul
    (aux_sym_6514.mul ((aux_sym_6514.mul aux_sym_6514).mul (aux_sym_7730.aux_sym_62.add ((aux_sym_7730.const q).mul (aux_sym_7730.aux_sym_105.mul aux_sym_6514)))))).add aux_sym_7730.aux_sym_62
  have aux_sym_5994 := (((aux_sym_7730.const 3).mul aux_sym_7730.aux_decl_6).mul h_step_48014).pow cc
  obtain ⟨c, hc⟩ := ((aux_sym_5994.add (h_step_48014.mul aux_sym_5994)).add (aux_sym_7730.const M)).add ((aux_sym_7730.const 3).mul aux_sym_6514)
  refine ⟨c, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  simp only [Nat.cast_ofNat] at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨n, n0, n1, aux_sym_6544⟩ : ∃ n : ℕ, 0 < n ∧ 3 * (q : ℝ) ^ 2 * A ≤ n ∧ (n : ℝ) ≤ 3 * (q : ℝ) ^ 2 * A + 2 :=
    ⟨⌈3 * (q : ℝ) ^ 2 * A⌉₊ + 1, Nat.succ_pos _, by push_cast; linarith [Nat.le_ceil (3 * (q : ℝ) ^ 2 * A)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * (q : ℝ) ^ 2 * A by positivity)]⟩
  generalize 3 * (q : ℝ) ^ 2 * A + 2 = F at hc aux_sym_6544
  have aux_sym_849 : 0 ≤ F := (Nat.cast_nonneg n).trans aux_sym_6544
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : ℝ, Fintype.card (aux_sym_6554 r → aux_sym_6119 g M) * (2 * F + 1) ^ Fintype.card (aux_sym_9930 r) *
    (F * (F * F * (1 + q * (2 * F)))) + 1 = Z := ⟨_, rfl⟩
  rw [aux_sym_5944] at hc
  have aux_sym_10725 : 1 ≤ Z := aux_sym_5944 ▸ le_add_of_nonneg_left (by positivity)
  have aux_sym_8971 : 2 ≤ 3 * A * Z := by nlinarith
  obtain ⟨B, rc⟩ := rc _ aux_sym_8971
  have aux_sym_5737 : 0 ≤ (3 * A * Z) ^ cc := by positivity
  generalize (3 * A * Z) ^ cc = W at hc rc aux_sym_5737
  have aux_sym_926 : 0 ≤ Z * W := by positivity
  have h_step_27406 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨3 * n + B, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have aux_sym_3129 := aux_sym_6339 y
  have key : ∀ Q : ValuationSubring ℂ → Prop, aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (co M T)) (aux_sym_638 (co M T')) O ∧
      (complexDef_463 M T' O ∧ ¬ AuxNs104 M ⊥ T' O) ∧ Q O) (ht y / (3 * A * Z) + W) →
      (∀ c (a : aux_sym_9930 r → ℤ) O, (∀ m, |a m| ≤ n) → AuxNs5964 M T' k c a O → Q O → aux_decl_215 g (Submodule.span ℚ {aux_sym_2730 a}) ≤ aux_sym_2974 𝔲 T' →
        ∀ T₁ ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g (Submodule.span ℚ {aux_sym_2730 a})) T, ∀ T₁' ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g (Submodule.span ℚ {aux_sym_2730 a})) T',
        ∀ (K : AuxStruct297) [NumberField K] z z', aux_sym_7939 M T₁ K z → aux_sym_7939 M T₁' K z' → aux_sym_7418 K (fun O => complexDef_221 (aux_sym_638 (co M T₁))
          (aux_sym_638 (co M T₁')) O ∧ complexDef_463 M T₁' O ∧ ¬ AuxNs104 M ⊥ T₁' O) (ht z / (3 * A * Z) + W)) →
      aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (co M T)) (aux_sym_638 (co M T')) O ∧ complexDef_463 M T' O ∧ Q O) (ht y / A + A ^ c) := by
    classical
    intro Q aux_sym_3055 H
    refine aux_lem_28305 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => ?_
    have hy := of_ring_hom_complex_lem_42 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq
    have aux_sym_2416 := card_of_prime_complex_lem (Q := fun O => ∃ i, y' i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y' i : ℂ) ≤ O.valuation (π : ℂ) ^ n) (t := ht y' / n) wt (Finset.univ.filter fun i => y' i ≠ 0) _
      (fun i hi => aux_lem_11278 ((wt k).2.2.1 (y' i) n (Finset.mem_filter.1 hi).2 n0) (fun _ => id)
        (div_le_div_of_nonneg_right (aux_sym_6363 h0 k (y' i) ▸ aux_sym_10306 h0 y' i) (Nat.cast_nonneg n)))
      fun O _ ⟨i, a, b⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, b⟩
    have aux_sym_9490 := card_of_prime_complex_lem (Q := fun O => ∃ c, ∃ a : aux_sym_9930 r → ℤ, (∀ m, |a m| ≤ n) ∧ complexDef_221 (aux_sym_638 (co M T)) (aux_sym_638 (co M T')) O ∧ AuxNs5964 M T' k c a O ∧ Q O)
      (t := n * (n * n * ((1 + q * (2 * n)) * (ht y / (3 * A * Z) + W)))) wt
      (Finset.univ ×ˢ Fintype.piFinset fun _ : aux_sym_9930 r => Finset.Icc (-(n : ℤ)) n)
      (fun p O => complexDef_221 (aux_sym_638 (co M T)) (aux_sym_638 (co M T')) O ∧ AuxNs5964 M T' k p.1 p.2 O ∧ Q O)
      (fun p hp => aux_lem_28305 (by positivity) fun O ⟨_, b, d⟩ => by
        have ha : ∀ m, |p.2 m| ≤ n := fun m =>
          abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 m))
        refine aux_lem_11278 (of_number_field_submodule_lem E h0 wt (by linarith) aux_sym_5737 hq hT hT' p.1 ha (H _ _ O ha b d fun x hx => ?_))
          (fun _ x => ⟨x.1, x.2.1⟩) le_rfl
        obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, -, π, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := b
        obtain ⟨_, s, rfl⟩ := (aux_iff_lem_1976 E).1 hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 s
        have := (aux_sym_2832.aux_decl_364 T').smul_mem (t * 2) (aux_sym_10288 g M l r T' k y' O π p.1 _ p.2 hT' aux_sym_8407 aux_sym_6691 aux_sym_9087 aux_sym_7089
          (((aux_lem_15622 p.2).map _).smul _) aux_sym_5404 fun o => ⟨aux_eq_lem_10860 p.2 o, aux_sym_4226 o⟩)
        rw [aux_sym_7385 _ _ _ _ _ E.aux_sym_2765.1, smul_smul] at this
        exact le_sup_left (b := aux_decl_215 g 𝔲) (by simpa [aux_sym_2730] using this))
      fun O _ ⟨c, a, ha, b⟩ => ⟨(c, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun m => Finset.mem_Icc.2 (abs_le.1 (ha m))⟩, b⟩
    refine aux_lem_11278 (of_complex_lem_116 wt M0 (aux_lem_12440 wt aux_sym_3055 (aux_lem_12440 wt (aux_lem_11278 aux_sym_2416 (fun _ => id) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_prod, ← sq])))
      (div_nonneg (aux_sym_6339 y') (Nat.cast_nonneg n)))) aux_sym_9490 fun _ _ => id) ?_)) (fun _ => id)
      ((add_le_add_left (aux_le_lem_7454 aux_sym_3129 (by linarith) aux_sym_10725 q0 (Nat.cast_pos.2 n0) n1 hy ?_) _).trans (by linarith))
    · rintro O ⟨p, hp, vp⟩ ⟨⟨mv, aux_sym_10007, hQ⟩, h_step_51333⟩
      refine or_iff_not_imp_left.2 fun aux_sym_4826 => or_iff_not_imp_left.2 fun aux_sym_10014 => ?_
      obtain ⟨π, h_step_31248, h_step_47251, aux_sym_9748⟩ := complex_ne_zero_of_number_field_lem_2 k hp.ne_zero vp
      have v0 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun x => h_step_47251 (Subtype.ext x)
      have aux_sym_10091 : ∀ o, ∃ s, co M T' (o, s) ≠ 0 ∧ ∀ s', O.valuation (co M T' (o, s')) ≤ O.valuation (co M T' (o, s)) :=
        fun o => by
          obtain ⟨s₀, h₀⟩ := (aux_sym_9404.off T' hT'.1).2 o
          have : Nonempty (aux_sym_6119 g M) := ⟨s₀⟩
          obtain ⟨s, h⟩ := Finite.exists_max fun s => O.valuation (co M T' (o, s))
          exact ⟨s, fun z => h₀ (by simpa [z] using h s₀), h⟩
      choose s s0 hs using aux_sym_10091
      have ne : ∀ o o', y' ((o, s o), (o', s o')) ≠ 0 := fun o o' z =>
        div_ne_zero (s0 o) (s0 o') ((hT'.2.2 ((o, s o), (o', s o'))).symm.trans (congrArg Subtype.val z))
      choose a ha using fun m => aux_sym_9748 (y' (aux_sym_10120 s m)) (ne _ _)
      have ha' := ha
      simp only [hT'.2.2] at ha'
      refine ⟨s, a, fun m => abs_le.2 ⟨le_of_not_gt fun x => aux_sym_10014 ⟨_, ne none (some m), π, h_step_31248, ?_⟩,
        le_of_not_gt fun x => aux_sym_10014 ⟨_, ne (some m) none, π, h_step_31248, ?_⟩⟩, mv, ⟨h_step_51333, aux_sym_10007, hs, fun z => aux_sym_4826 ⟨mv, ⟨aux_sym_10007,
          of_complex_lem_667 hs v0 ha' (zero_mem _) fun m => by simp [aux_sym_7848, z]⟩, hQ⟩, π, h_step_31248, h_step_47251, ha'⟩, hQ⟩
      · rw [hT'.2.2, aux_sym_638, ← inv_div, map_inv₀, ← zpow_natCast]
        exact (congrArg (·⁻¹) (ha' m)).le.trans ((_root_.zpow_neg _ _).ge.trans
          (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_step_31248.le (by omega)))
      · rw [← zpow_natCast]
        exact (ha m).le.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_step_31248.le x.le)
    · have t0 : 0 ≤ ht y / (3 * A * Z) + W := by positivity
      generalize ht y / (3 * A * Z) + W = t at t0
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Finset.card_univ,
        show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega, ← aux_sym_5944]
      push_cast
      calc _ ≤ Fintype.card (aux_sym_6554 r → aux_sym_6119 g M) * (2 * F + 1) ^ Fintype.card (aux_sym_9930 r) *
            (F * (F * F * ((1 + q * (2 * F)) * t))) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨r1, r2⟩ := rc 𝔲 T T' k y y' hu hT hT'
  refine ⟨or_iff_not_imp_right.2 fun nb => aux_lem_11278 (key (fun _ => True) (aux_lem_11278 (r1.resolve_right fun x => nb
      (aux_lem_21254 x (by linarith))) (fun _ x => ⟨x.1, x.2.1⟩) le_rfl) fun c a O ha _ _ le T₁ w T₁' w' K _ z z' p p' => ?_)
      (fun _ x => ⟨x.1, x.2, trivial⟩) le_rfl, or_iff_not_imp_right.2 fun aux_sym_7974 => key _ (r2.resolve_right fun x => aux_sym_7974
      (aux_lem_33427 x (Nat.le_add_left _ _))) fun c a O ha b hQ le T₁ w T₁' w' K _ z z' p p' => ?_⟩
  · exact (rc _ T₁ T₁' K z z' (aux_lem_15937 hu (submodule_lem_15 a)) p p').1.resolve_right fun x => nb (aux_lem_21254
      (aux_lem_27902 E aux_sym_629 hu (submodule_lem_15 a) (submodule_lem_14 ha) hT.1 hT'.1 le w w' x) (by push_cast; linarith))
  have hk : aux_sym_2730 a ∈ 𝔲 := by_contra fun aux_sym_2375 => aux_sym_7974 ⟨_, (((E.aux_sym_2765.2.2.2.2.1 g r).2.2 T' hT'.1).2.2.2.2.2 _ (submodule_lem_15 a)).2.1,
    fun X x => ⟨x.1, aux_lem_27600 le x.2⟩, fun sub => by
      obtain ⟨X, x, e⟩ := aux_sym_9066 E hT'.1 (S := aux_sym_3549 ℂ (aux_sym_2730 a)) (((aux_lem_15622 a).map _).map _)
      obtain ⟨S, s, e'⟩ := (complex_iff_lem_92 E).1 (sub ⟨x, (complex_iff_lem_92 E).2 ⟨_, aux_sym_8489 (Submodule.mem_span_singleton_self _),
        by rw [e, add_sub_cancel_left]⟩⟩).2
      rw [e, add_sub_cancel_left, aux_lem_4175 _ _ _ _ _ _ _ _ E.aux_sym_2765.1] at e'
      exact aux_sym_2375 (mem_of_matrix_submodule_lem_8 (e'.2.2.2 ▸ s)),
    aux_lem_27832 ((aux_lem_7208 E (submodule_lem_15 a)).2 _ (of_matrix_lem_315 (submodule_lem_14 ha) (Nat.le_add_right _ _)))⟩
  have aux_sym_1247 := (Submodule.span_singleton_le_iff_mem _ _).2 hk
  obtain ⟨-, -, aux_sym_5404, -, π, -, aux_sym_7089, aux_sym_4226⟩ := b
  have no := hQ.resolve_right (of_complex_lem_667 aux_sym_5404 ((map_ne_zero _).2 fun x => aux_sym_7089 (Subtype.ext x)) aux_sym_4226 (𝔲.smul_mem _ hk) (aux_eq_lem_10860 a))
  exact aux_lem_11278 ((rc 𝔲 T₁ T₁' K z z' hu p p').2.resolve_right fun x => aux_sym_7974 (aux_lem_7414 E hu aux_sym_1247 (submodule_lem_14 ha) hT'.1 w' x))
    (fun _ x => ⟨x.1, x.2, .inl fun o => no (mem_of_subgroup_lem_22 E (fun γ h => ((aux_sym_9404.mem γ).1 h).1) hT'.1
      ⟨w.1, aux_lem_27600 (aux_lem_2618 E aux_sym_1247) w.2⟩ ⟨w'.1, aux_lem_27600 (aux_lem_2618 E aux_sym_1247) w'.2⟩ o)⟩) le_rfl
end aux_sym_2832.aux_sym_6662
