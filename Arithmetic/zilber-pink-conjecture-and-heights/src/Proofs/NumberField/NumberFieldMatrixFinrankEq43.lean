import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero5
import Proofs.Scheme.SchemeMvpolyMatrixMem
import Proofs.NumberField.NumberFieldPolyMatrixEq14
import Proofs.Galois.GaloisNumberFieldMatrix2
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation5
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2249
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 aux_sym_907 aux_sym_81 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 eq_of_complex_lem_1012 aux_mem_lem_694)
variable {g r M m n : ℕ}
open NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_eq_lem_16431 (g r M : ℕ) : ∃ (m : ℕ) (I : aux_sym_6957 g r M m), ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : aux_sym_3063 g r M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (aux_sym_3063 g r M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem aux_le_lem_8293 {A : ℝ} (h : 2 ≤ A) : ∃ a : ℕ, 2 ≤ a ∧ A ≤ a ∧ ∀ e N : ℕ, N ≤ a ^ e → (N : ℝ) ≤ A ^ (2 * e) := by
  have a1 := Nat.le_ceil A
  have a2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  refine ⟨⌈A⌉₊, by exact_mod_cast h.trans a1, a1, fun e N hN => ?_⟩
  rw [pow_mul]
  exact le_trans (by exact_mod_cast hN) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith : (⌈A⌉₊ : ℝ) ≤ A ^ 2) e)
theorem aux_le_lem_7289 {h A : ℝ} {a n w P : ℕ} (h0 : 0 ≤ h) (A2 : 2 ≤ A) (a1 : A ≤ a) (hP : 2 * a * (n * w) < P) :
    n * (w * (h + 1) / P) ≤ h / A / 2 + 1 := by
  have p1 : (2 * a * (n * w) : ℝ) < P := by exact_mod_cast hP
  have aux_sym_9502 : (0 : ℝ) ≤ n * w := by positivity
  have p2 : 2 * A * (n * w) ≤ P := by nlinarith
  have P0 : (0 : ℝ) < P := lt_of_le_of_lt (by positivity) p1
  have e : h / A / 2 + 1 = (h + 2 * A) / (2 * A) := by field_simp
  rw [e, ← mul_div_assoc, div_le_div_iff₀ P0 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ h + 1), mul_nonneg P0.le (by linarith : 0 ≤ 2 * A - 1)]

section
variable {k : AuxStruct297} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {t t' H : ℝ} {x y : k} {w w' : ℕ}
theorem aux_lem_11278 (h : aux_sym_7418 k P t) (e : ∀ O, Q O → P O) (ht : t ≤ t') : aux_sym_7418 k Q t' := fun S hS =>
  (h S fun v aux_sym_6589 => let ⟨O, a, b⟩ := hS v aux_sym_6589; ⟨O, e O a, b⟩).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
theorem aux_lem_29647 (ht : 0 ≤ t) (h : ∀ O, ¬ P O) : aux_sym_7418 k P t := fun S hS => by
  rw [Finset.eq_empty_of_forall_notMem fun v aux_sym_6589 => let ⟨O, a, _⟩ := hS v aux_sym_6589; h O a, Finset.sum_empty]; positivity
theorem aux_sym_6339 {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
def aux_sym_5258 (H : ℝ) (x : k) (w : ℕ) : Prop := (Module.finrank ℚ k : ℝ) ≤ H ∧ Height.logHeight₁ x ≤ w * H
theorem aux_sym_5258.mono (h : aux_sym_5258 H x w) (e : w ≤ w') : aux_sym_5258 H x w' :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 e) ((Nat.cast_nonneg _).trans h.1))⟩
theorem aux_sym_5258.aux_lem_95 (h : aux_sym_5258 H x w) (e : Height.logHeight₁ y = 0) (w' : ℕ) : aux_sym_5258 H y w' :=
  ⟨h.1, e ▸ mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.1)⟩
theorem aux_sym_5258.mul (h : aux_sym_5258 H x w) (h' : aux_sym_5258 H y w') : aux_sym_5258 H (x * y) (w + w') :=
  ⟨h.1, (Height.logHeight₁_mul_le _ _).trans (by push_cast; linarith [h.2, h'.2])⟩
theorem aux_sym_5258.aux_decl_130 (h : aux_sym_5258 H x w) : aux_sym_5258 H x⁻¹ w := ⟨h.1, (Height.logHeight₁_inv x).trans_le h.2⟩
theorem aux_sym_5258.aux_decl_448 (h : aux_sym_5258 H x w) (h' : aux_sym_5258 H y w') : aux_sym_5258 H (x / y) (w + w') := div_eq_mul_inv x y ▸ h.mul h'.aux_decl_130
theorem aux_sym_5258.pow (h : aux_sym_5258 H x w) (n : ℕ) : aux_sym_5258 H (x ^ n) (n * w) := ⟨h.1, by
  rw [Height.logHeight₁_pow, Nat.cast_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)⟩
theorem aux_sym_5258.aux_sym_60 (h : aux_sym_5258 H x w) (h' : aux_sym_5258 H y w') : aux_sym_5258 H (x - y) (w + w' + 1) := ⟨h.1, by
  have a := Height.logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at a
  have aux_sym_1247 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)) aux_sym_1247
  push_cast; linarith [h.1, h.2, h'.2]⟩
theorem aux_sym_5258.aux_decl_100 {ι : Type} (h : aux_sym_5258 H x w) (s : Finset ι) {f : ι → k} (hf : ∀ i, aux_sym_5258 H (f i) 1) : aux_sym_5258 H (∏ i ∈ s, f i) s.card :=
  ⟨h.1, by simpa using (Height.logHeight₁_prod_le s f).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => (hf i).2)⟩
theorem aux_le_lem_1471 {κ : Type} [Fintype κ] (y : κ → k) : ∃ H, (∀ i, aux_sym_5258 H (y i) 1) ∧
    ∀ (m w : ℕ) (ξ : Fin m → k), (∀ i, aux_sym_5258 H (ξ i) w) → ht ξ ≤ (m * w : ℕ) * (ht y + 1) := by
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have s : ∀ i, Height.logHeight₁ (y i) ≤ ∑ i, Height.logHeight₁ (y i) := fun i => Finset.single_le_sum
    (f := fun i => Height.logHeight₁ (y i)) (fun _ _ => Height.zero_le_logHeight₁ _) (Finset.mem_univ i)
  refine ⟨∑ i, Height.logHeight₁ (y i) + Module.finrank ℚ k, fun i => ⟨?_, ?_⟩, fun m w ξ h => ?_⟩
  · linarith [s i, Height.zero_le_logHeight₁ (y i)]
  · push_cast; linarith [s i]
  · rw [ht, ht, div_add_one d.ne', ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (h i).2).trans_eq ?_) d.le
    simp [mul_assoc]
theorem of_ring_hom_complex_lem_42 (h0 : auxDef_6) (σ : ℂ ≃+* ℂ) (e : σ x = y) : Height.logHeight₁ y = Height.logHeight₁ x := by
  have d : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have aux_sym_4184 : ∀ x : k, complexDef_631 ![(x : ℂ), 1] = Height.logHeight₁ x / Module.finrank ℚ k := fun x =>
    ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun e => one_ne_zero (congrFun e 1),
      fun i => by fin_cases i <;> simp, by rw [← Height.logHeight₁_eq_logHeight, div_mul_cancel₀ _ d]⟩).1
  have := (h0.1 _ ![(x : ℂ), 1]).2.2.1 σ
  rw [show (fun i => σ (![(x : ℂ), 1] i)) = ![(y : ℂ), 1] from funext fun i => by fin_cases i <;> simp [e], aux_sym_4184, aux_sym_4184] at this
  exact (div_left_inj' d).1 this
omit [NumberField k] in
theorem aux_sym_1626 {O O' : ValuationSubring ℂ} (e : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) :
    (O.valuation.comap (algebraMap k ℂ)).IsEquiv (O'.valuation.comap (algebraMap k ℂ)) :=
  comap_lem_9 _ _ fun a => by rw [← ValuationSubring.mem_comap, ← e, ValuationSubring.mem_comap]
omit [NumberField k] in
theorem complex_eq_of_alg_hom_comap_lem {O O' : ValuationSubring ℂ} (e : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ))
    (h : O.valuation (M : ℂ) = 1) : O'.valuation (M : ℂ) = 1 := by
  simpa using (aux_sym_1626 e).eq_one_iff_eq_one (x := (M : k)).1 (by simpa using h)
theorem complex_ne_zero_of_prime_lem_3 {O : ValuationSubring ℂ} {p : ℕ} (pp : p.Prime) (vp : O.valuation (p : ℂ) < 1) : ∃ π : k, π ≠ 0 ∧
    O.valuation (π : ℂ) < 1 ∧ (∀ x : k, O.valuation (x : ℂ) < 1 → O.valuation (x : ℂ) ≤ O.valuation (π : ℂ)) ∧
    ∀ x : k, x ≠ 0 → ∃ b : ℤ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ b := by
  obtain ⟨π, h_step_47251, h_step_31248, aux_sym_4537, ord⟩ := aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_4795 _ (Nat.cast_ne_zero.2 pp.ne_zero)
    ((aux_sym_9078.aux_sym_6091.aux_sym_5345.comap_iff_of_ring_hom_lem_22 (algebraMap k ℂ) O (p : k)).2 (by simpa using vp))
  have key : ∀ x ∈ O.comap (algebraMap k ℂ), x ≠ 0 → ∃ a : ℕ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ a := fun x h x0 => by
    obtain ⟨a, e⟩ := ord x h x0
    rw [← map_pow] at e
    have := le_antisymm ((aux_sym_9078.aux_sym_6091.aux_sym_5345.comap_lem_5 _ O _ _).1 e.le) ((aux_sym_9078.aux_sym_6091.aux_sym_5345.comap_lem_5 _ O _ _).1 e.ge)
    rw [map_pow, map_pow] at this
    exact ⟨a, this⟩
  refine ⟨π, h_step_47251, (aux_sym_9078.aux_sym_6091.aux_sym_5345.comap_iff_of_ring_hom_lem_22 _ O _).1 h_step_31248, fun x h => (aux_sym_9078.aux_sym_6091.aux_sym_5345.comap_lem_5 _ O x π).1
    (aux_sym_4537 _ ((aux_sym_9078.aux_sym_6091.aux_sym_5345.comap_iff_of_ring_hom_lem_22 _ O _).2 h)), fun x x0 => ?_⟩
  rcases (O.comap (algebraMap k ℂ)).mem_or_inv_mem x with h | h
  · obtain ⟨a, e⟩ := key x h x0
    exact ⟨a, by rw [e, _root_.zpow_natCast]⟩
  · obtain ⟨a, e⟩ := key _ h (inv_ne_zero x0)
    refine ⟨-a, ?_⟩
    rw [_root_.zpow_neg, _root_.zpow_natCast, ← e, ← map_inv₀]; simp
end

theorem aux_lem_11128 : aux_sym_9860 (submoduleDef_146 r) := fun S h => by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem aux_lem_25334 (aux_sym_1699 : AuxStruct184) (l : aux_sym_3875) {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) (𝔲 : Sub r) {T T₁ : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r)
    (e : T₁ ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T) : aux_sym_47 γ.1 T₁ ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) (aux_sym_47 γ.1 T) :=
  ((aux_lem_4573 aux_sym_1699 l h ((l.fld_664 g r _ ((l.fld_164 g r).2.2.1 γ h).1).2.1 𝔲)).2.2 T hT).2.2.1 ▸ Set.mem_image_of_mem _ e
theorem aux_eq_lem_9507 (l : aux_sym_3875) {𝔲 : Sub r} (hu : aux_sym_9860 𝔲) {p T : aux_sym_3628 (g + r)} (hp : p ∈ aux_sym_10858 g r) (h : T ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p) :
    aux_sym_2974 𝔲 T = aux_sym_2974 𝔲 p := by
  have a := (((l.fld_1691 g r).2.2 p hp).2.2.2.2.2 𝔲 hu).1
  have b := (((l.fld_1691 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu).1
  have a' := a.aux_lem_26489.1 (aux_subset_lem_45 le_sup_right p h)
  have b' := b.aux_lem_26489.1 (aux_subset_lem_45 le_sup_right T ⟨hp, by simpa using neg_mem h.2⟩)
  exact le_antisymm (sup_le (a'.aux_le_lem_7911 l) le_sup_right) (sup_le (b'.aux_le_lem_7911 l) le_sup_right)
theorem aux_lem_13257 (aux_sym_1699 : AuxStruct184) (l : aux_sym_3875) {X X' : ℝ} {T T₁ : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r)
    (e : T₁ ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g (submoduleDef_146 r)) T) (h : auxDef_13032 X T₁) (hX : X ≤ X') : auxDef_13032 X' T := by
  obtain ⟨γ, N, h1, h2, h3⟩ := h
  refine ⟨γ, N, h1, h2.trans hX, ?_⟩
  have e' := aux_lem_25334 aux_sym_1699 l h1 _ hT e
  have m := aux_sym_9938 aux_sym_1699 l h1 hT
  generalize aux_sym_47 γ.1 T = p at e' m
  generalize aux_sym_47 γ.1 T₁ = p₁ at e' h3
  have aux_sym_7858 := aux_eq_lem_9507 l aux_lem_11128 m e'
  rw [(((l.fld_1691 g r).2.2 p m).2.2.2.2.2 _ aux_lem_11128).2.2.2] at e'
  obtain ⟨S, hS, rfl⟩ := e'
  have aux_sym_4960 : S.IsSymm := by
    clear h3 aux_sym_7858
    induction hS using Submodule.span_induction with
    | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (aux_lem_11128 A hA).map _
    | zero => exact isSymm_zero
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.smul c
  obtain ⟨-, s, -, e⟩ := (l.fld_558 g r).1 p m
  obtain ⟨-, e1, e2, -⟩ := (l.fld_558 g r).2.1 (aux_sym_358 p) m.2 (aux_sym_4028 p) _ (s.add aux_sym_4960)
  rw [← e S] at e1 e2
  unfold AuxNs200 at h3 ⊢
  rwa [e1, e2, aux_sym_7858] at h3
theorem aux_le_lem_5177 (aux_sym_1699 : AuxStruct184) (l : aux_sym_3875) (g r : ℕ) : ∃ N : ℕ, ∀ (𝔲 : Sub r) (γ : aux_sym_5458 (g + r)) (X : ℝ), AuxNs3229 γ → N ≤ X →
    ∀ T ∈ aux_sym_10858 g r, auxDef_11161 𝔲 X T (aux_sym_47 γ.1 T) := by
  obtain ⟨𝔭, p1, p2⟩ := (l.fld_1691 g r).2.1
  obtain ⟨𝔥, hh⟩ := (l.fld_172 g r g r).2.2.2 𝔭 ⊥ 𝔭 (fun A => (p1 A).1) bot_le (fun A _ =>
    (LieSubalgebra.mem_normalizer_iff _ _).2 fun y hy => by
      rw [(LieSubalgebra.mem_bot _).1 hy, lie_zero]; exact zero_mem _) le_rfl
  obtain ⟨N, hN⟩ := (l.aux_sym_3307 (g + g) (r + r)).1 𝔥
  refine ⟨N, fun 𝔲 γ X hγ hX T hT => ?_⟩
  obtain ⟨δ, d1, -, d2⟩ := (l.fld_172 g r g r).2.1 1 γ (fun j => one_mulVec _) hγ
  simp only [aux_sym_324] at d2
  obtain ⟨h_step_36266, aux_sym_4629⟩ := aux_exists_lem_379 (g := g + g) (r := r + r) aux_sym_1699 δ 𝔥
  obtain ⟨s1, -, aux_sym_7098⟩ := aux_lem_4573 aux_sym_1699 l d1 aux_sym_4629
  have a0 : aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2836 T T) := (hh _).2 ⟨T, T, rfl, (p2 T hT).1, (p2 T hT).1, aux_mem_lem_1481 _ hT⟩
  obtain ⟨-, a1, a2, -⟩ := aux_sym_7098 _ a0.1
  refine ⟨h_step_36266, N, hX, d2 T hT T hT ▸ a1 a0, s1 N hN, fun T₀ h₀ T'' _ h => ?_⟩
  obtain ⟨Y, aux_sym_2778, y2⟩ := a2.ge ((a1 a0).aux_lem_26489.2 h)
  obtain ⟨S, S', rfl, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (hh _).1 (a0.aux_lem_26489.1 aux_sym_2778)
  rw [d2 S aux_sym_8407.1 S' aux_sym_6691.1] at y2
  have c := fun j => (aux_eq_lem_11621 j S (aux_sym_47 γ.1 S')).symm.trans ((congrArg (fun A => A.submatrix (aux_sym_9982 j) (aux_sym_9982 j)) y2).trans
    (aux_eq_lem_11621 j T₀ T''))
  obtain rfl : S = T₀ := c false
  obtain rfl : aux_sym_47 γ.1 S' = T'' := c true
  refine ((aux_lem_4573 aux_sym_1699 l hγ (aux_lem_30314 aux_sym_1699 l hγ 𝔲 hT)).2.2 T hT).2.2.1.le (Set.mem_image_of_mem _ ⟨aux_sym_6691.1, ?_⟩)
  rw [← sub_add_sub_cancel _ (aux_sym_8744 S)]
  exact add_mem (aux_lem_27600 bot_le aux_sym_5404.2) (aux_lem_27600 le_sup_right h₀.2)
theorem aux_eq_zero_lem_2034 (r : ℕ) : ∃ aux_sym_8261 : aux_sym_6554 r → ℕ, aux_sym_8261 none = 0 ∧ ∀ o, (aux_sym_8261 o : ℚ) = aux_sym_317 o ⬝ᵥ aux_sym_317 o ∧ aux_sym_8261 o ≤ r ∧ (o ≠ none → 0 < aux_sym_8261 o) := by
  refine ⟨fun o => o.elim 0 fun p => (Finset.univ.filter fun j => j = p.1.1 ∨ j = p.1.2).card, rfl, ?_⟩
  rintro (_ | p)
  · simp [aux_sym_317, dotProduct]
  refine ⟨?_, (Finset.card_filter_le _ _).trans (by simp), fun _ => Finset.card_pos.2 ⟨p.1.1, by simp⟩⟩
  simp only [Option.elim, aux_sym_317, dotProduct, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
end aux_sym_2832.aux_sym_7288.aux_sym_2249
