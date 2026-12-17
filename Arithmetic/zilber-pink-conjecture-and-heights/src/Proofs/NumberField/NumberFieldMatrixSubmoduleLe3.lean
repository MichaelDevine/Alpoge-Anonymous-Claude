import Proofs.Matrix.MatrixTraceSubmodule14
import Proofs.Matrix.MatrixSubmoduleLinearMap120
import Proofs.NumberField.NumberFieldMatrixFinrankEq43
set_option autoImplicit false
noncomputable section

section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2249
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 aux_sym_907 aux_sym_81 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 eq_of_complex_lem_1012 aux_mem_lem_694)
variable {g r M m n : ℕ}
open NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem submodule_le_lem_17 {A : AuxNs196 (g + r) ℚ} (h : auxDef_2505 A) :
    A ∈ Submodule.span ℚ {x | auxDef_2505 x ∧ ∃ B : AuxNs196 (g + r) ℤ, (∀ i j, |B i j| ≤ 2) ∧ aux_sym_345 B = x} := by
  obtain ⟨h1, c, h2⟩ := h
  let W : AuxNs196 (g + r) ℤ := diagonal (Sum.elim 1 (-1))
  have aux_sym_3055 : aux_sym_2941 (aux_sym_345 W) := by
    ext (i | i) (j | j) <;> simp [W, aux_sym_345, J, diagonal_map, one_apply] <;> split_ifs <;> simp
  have aux_sym_2416 : ∀ j, aux_sym_345 W *ᵥ low ℚ g j = low ℚ g j := fun j => by simp [W, aux_sym_345, low, diagonal_map]
  have aux_sym_9490 : ∀ i j, |W i j| ≤ 2 := by
    rintro (i | i) (j | j) <;> simp only [W, diagonal_apply] <;> split_ifs <;> simp
  have aux_sym_733 := J_squared (Fin (g + r)) ℚ
  have aux_sym_6258 : aux_sym_345 (J (Fin (g + r)) ℤ) = J (Fin (g + r)) ℚ := by ext (i | i) (j | j) <;> simp [aux_sym_345, J, one_apply]
  obtain ⟨s, hs⟩ : ∃ s, J (Fin (g + r)) ℚ * (A - c • aux_sym_345 W) = s := ⟨_, rfl⟩
  have s1 : sᵀ = s := by
    rw [← hs, transpose_mul, J_transpose, transpose_sub, transpose_smul, mul_neg, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left aux_sym_3055]
    module
  have s2 : ∀ p j, s p (.inl (Fin.natAdd g j)) = 0 := fun p j => by
    have : s *ᵥ low ℚ g j = 0 := by rw [← hs, ← mulVec_mulVec, sub_mulVec, smul_mulVec, h2, aux_sym_2416, sub_self, mulVec_zero]
    rw [low, mulVec_single_one] at this
    exact congrFun this p
  have e1 : s = ∑ p, ∑ q, s p q • single p q (1 : ℚ) := (matrix_eq_sum_single s).trans (by simp)
  have e : s + s = ∑ p, ∑ q, s p q • (single p q (1 : ℚ) + single q p 1) := by
    have e2 := congrArg transpose e1
    simp only [transpose_sum, transpose_smul, transpose_single, s1] at e2
    simp only [smul_add, Finset.sum_add_distrib]
    rw [← e1, ← e2]
  have eA : A = c • aux_sym_345 W + (-2⁻¹ : ℚ) • (J (Fin (g + r)) ℚ * (s + s)) := by
    rw [← hs, mul_add, ← mul_assoc, aux_sym_733, neg_mul, one_mul]; module
  rw [eA, e, Finset.mul_sum]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨aux_sym_3055, 1, fun j => by rw [aux_sym_2416, one_smul]⟩, W, aux_sym_9490, rfl⟩))
    (Submodule.smul_mem _ _ (sum_mem fun p _ => ?_))
  rw [Finset.mul_sum]
  refine sum_mem fun q _ => ?_
  rw [mul_smul_comm]
  by_cases z : s p q = 0
  · rw [z, zero_smul]; exact zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨?_, 0, fun j => ?_⟩,
    J (Fin (g + r)) ℤ * (single p q 1 + single q p 1), fun a b => ?_, ?_⟩)
  · unfold aux_sym_2941
    rw [transpose_mul, J_transpose, transpose_add, transpose_single, transpose_single, add_comm (single q p _), mul_assoc,
      neg_mul, aux_sym_733, ← mul_assoc, aux_sym_733]
    simp
  · have a : q ≠ .inl (Fin.natAdd g j) := fun e => z (e ▸ s2 p j)
    have b : p ≠ .inl (Fin.natAdd g j) := fun e => z ((congrFun (congrFun s1 p) q).symm.trans (e ▸ s2 q j))
    have z0 : (single p q (1 : ℚ) + single q p 1) *ᵥ low ℚ g j = 0 := by
      rw [low, mulVec_single_one]
      funext x
      simp [single_apply, a, b]
    rw [← mulVec_mulVec, zero_smul, z0, mulVec_zero]
  · have k : ∀ p q, |(J (Fin (g + r)) ℤ * single p q (1 : ℤ) : AuxNs196 (g + r) ℤ) a b| ≤ 1 := fun p q => by
      by_cases e : b = q
      · rw [e, mul_single_apply_same, mul_one]
        rcases a with a | a <;> rcases p with p | p <;> simp [J, one_apply] <;> split_ifs <;> simp
      · simp [e]
    rw [mul_add, Matrix.add_apply]
    linarith [abs_add_le ((J (Fin (g + r)) ℤ * single p q (1 : ℤ) : AuxNs196 (g + r) ℤ) a b)
      ((J (Fin (g + r)) ℤ * single q p (1 : ℤ) : AuxNs196 (g + r) ℤ) a b), k p q, k q p]
  · rw [show aux_sym_345 (J (Fin (g + r)) ℤ * (single p q 1 + single q p 1)) = aux_sym_345 (J (Fin (g + r)) ℤ) *
      aux_sym_345 (single p q 1 + single q p 1) from Matrix.map_mul (f := Int.castRingHom ℚ), aux_sym_6258]
    congr 1
    ext x y
    simp [aux_sym_345, single_apply, apply_ite (Int.cast : ℤ → ℚ)]
open aux_sym_2832.aux_sym_7288.G in
theorem aux_lem_15494 (l : aux_sym_3875) (g r : ℕ) : ∃ 𝔥 : Lie ((g + g) + (r + r)), aux_sym_1601 𝔥 2 ∧ (∀ T ∈ aux_sym_10858 g r, aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2836 T T)) ∧
    ∀ S ∈ aux_sym_10858 g r, ∀ S' ∈ aux_sym_10858 g r, aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2836 S S') → S' ∈ aux_sym_2832.aux_sym_179 ⊥ S := by
  obtain ⟨𝔭, p1, p2⟩ := (l.fld_1691 g r).2.1
  let d : AuxNs196 (g + r) ℚ →ₗ[ℚ] AuxNs196 ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun a => aux_decl_170 fun _ => a, fun a b => aux_eq_lem_9982 fun s t => by simp only [aux_eq_lem_14594, aux_eq_lem_1508]; split_ifs <;> simp⟩,
      fun c a => aux_eq_lem_9982 fun s t => by simp only [aux_eq_lem_8540, aux_eq_lem_1508]; split_ifs <;> simp⟩
  have aux_sym_3558 : ∀ a b, d (a * b) = d a * d b := fun a b => aux_eq_lem_9982 fun s t => by
    change aux_sym_6682 s t (aux_decl_170 fun _ => a * b) = aux_sym_6682 s t ((aux_decl_170 fun _ => a) * aux_decl_170 fun _ => b)
    rw [aux_eq_lem_13399, aux_eq_lem_1508, aux_eq_lem_1508]; split_ifs <;> simp
  have gb : ∀ {S S' : aux_sym_3628 (g + r)}, S ∈ aux_sym_10858 g r → S' ∈ aux_sym_10858 g r →
      aux_sym_2836 S S' ∈ aux_sym_10858 _ _ ∧ aux_sym_8744 (aux_sym_2836 S S') = aux_decl_170 fun j => cond j (aux_sym_8744 S') (aux_sym_8744 S) := fun x y =>
    ⟨((l.fld_172 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((l.fld_172 _ r _ r).1 _ _).2.2 (((l.fld_172 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  refine ⟨aux_decl_596 (fun A => ∃ a ∈ 𝔭, A = d a) ⟨0, zero_mem _, (map_zero d).symm⟩
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, add_mem h k, (map_add d a b).symm⟩)
    (by rintro c _ ⟨a, h, rfl⟩; exact ⟨_, 𝔭.smul_mem c h, (map_smul d c a).symm⟩)
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨a * b - b * a, 𝔭.lie_mem h k, by rw [map_sub, aux_sym_3558, aux_sym_3558]⟩),
    ⟨1, aux_sym_9937, ?_⟩, fun T hT => ⟨(gb hT hT).1, ?_, complex_iff_lem_91.2 fun f => ?_⟩, fun S hS S' hS' h => ⟨hS', complex_iff_lem_91.2 fun f => ?_⟩⟩
  · rintro _ ⟨a, h, rfl⟩
    refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap d _)).2 ?_ (submodule_le_lem_17 ((p1 a).1 h)))
    rintro _ ⟨h1, B, h2, rfl⟩
    refine Submodule.mem_comap.2 (Submodule.subset_span ?_)
    refine ⟨⟨_, (p1 _).2 h1, rfl⟩, aux_decl_170 fun _ => B, fun x y => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := (G.AuxNs119 g r).surjective x
      obtain ⟨y, rfl⟩ := (G.AuxNs119 g r).surjective y
      have k : ∀ s t x y, |aux_decl_170 (fun _ => B) (aux_sym_1143 s x) (aux_sym_1143 t y)| ≤ (2 : ℕ) := fun s t x y => by
        rw [show aux_decl_170 (fun _ => B) (aux_sym_1143 s x) (aux_sym_1143 t y) = _ from congrFun (congrFun (aux_eq_lem_1508 s t fun _ => B) x) y]
        split_ifs
        exacts [h2 x y, by simp]
      rcases x with x | x <;> rcases y with y | y
      exacts [k false false x y, k false true x y, k true false x y, k true true x y]
    · rw [_root_.inv_one, show aux_sym_345 (1 : aux_sym_5458 ((g + g) + (r + r))).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
        one_mul, mul_one]
      exact aux_lem_7538 _ Int.cast_zero _
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨c, hc⟩ := G.aux_iff_lem_698.1 ((p1 a).1 h)
    exact (G.aux_iff_lem_698 (g := g + g) (r := r + r)).2 ⟨c, aux_lem_14277 (A := fun _ => a) fun _ => hc⟩
  · rw [(gb hT hT).2, aux_lem_7538 _ (map_zero f)]
    exact ⟨_, complex_iff_lem_91.1 (p2 T hT).1.2.2 f, rfl⟩
  · obtain ⟨a, -, e⟩ := complex_iff_lem_91.1 h.2.2 f
    rw [(gb hS hS').2, aux_lem_7538 _ (map_zero f)] at e
    have k : ∀ s, (cond s (aux_sym_8744 S') (aux_sym_8744 S)).map f = a := fun s =>
      ((aux_eq_lem_1508 s s _).trans (if_pos rfl)).symm.trans ((congrArg (aux_sym_6682 s s) e).trans ((aux_eq_lem_1508 s s fun _ => a).trans (if_pos rfl)))
    rw [Matrix.map_sub _ (map_sub f), show (aux_sym_8744 S').map f = a from k true, show (aux_sym_8744 S).map f = a from k false, sub_self]
    exact zero_mem _
theorem aux_le_lem_3864 (aux_sym_1699 : AuxStruct184) (l : aux_sym_3875) (g r : ℕ) : ∃ N : ℕ, N = 2 ∧ ∀ (𝔲 : Sub r) (γ : aux_sym_5458 (g + r)) (X : ℝ), AuxNs3229 γ →
    N ≤ X → ∀ T ∈ aux_sym_10858 g r, auxDef_11161 𝔲 X T (aux_sym_47 γ.1 T) := by
  obtain ⟨𝔥, hN, a0, hh⟩ := aux_lem_15494 l g r
  refine ⟨2, rfl, fun 𝔲 γ X hγ hX T hT => ?_⟩
  obtain ⟨δ, d1, -, d2⟩ := (l.fld_172 g r g r).2.1 1 γ (fun j => one_mulVec _) hγ
  simp only [aux_sym_324] at d2
  obtain ⟨h_step_36266, aux_sym_4629⟩ := aux_exists_lem_379 (g := g + g) (r := r + r) aux_sym_1699 δ 𝔥
  obtain ⟨s1, -, aux_sym_7098⟩ := aux_lem_4573 aux_sym_1699 l d1 aux_sym_4629
  refine ⟨h_step_36266, 2, hX, d2 T hT T hT ▸ (aux_sym_7098 _ (a0 T hT).1).2.1 (a0 T hT), s1 2 hN, fun T₀ h₀ T'' h1 h => ?_⟩
  have i := aux_lem_7420 l hγ
  have m := aux_sym_9938 aux_sym_1699 l i h1
  have e := aux_sym_3653 aux_sym_1699 l i h1
  rw [inv_inv] at e
  generalize aux_sym_47 γ⁻¹.1 T'' = S' at m e
  subst e
  have b := ((aux_lem_4573 aux_sym_1699 l (aux_lem_7420 l d1) (aux_lem_2776 δ aux_sym_4629)).2.2 _ h.1).2.1 h
  rw [← d2 T₀ h₀.1 S' m, aux_sym_3653 aux_sym_1699 l d1 (((l.fld_172 g r g r).1 _ _).1.2 ⟨h₀.1, m⟩)] at b
  refine ((aux_lem_4573 aux_sym_1699 l hγ (aux_lem_30314 aux_sym_1699 l hγ 𝔲 hT)).2.2 T hT).2.2.1.le (Set.mem_image_of_mem _ ⟨m, ?_⟩)
  rw [← sub_add_sub_cancel _ (aux_sym_8744 T₀)]
  exact add_mem (aux_lem_27600 bot_le (hh T₀ h₀.1 S' m b).2) (aux_lem_27600 le_sup_right h₀.2)
theorem card_eq_lem_171 (g r M : ℕ) : ∃ (m : ℕ) (I : aux_sym_6957 g r M m), m = 4 * (Fintype.card (aux_sym_3063 g r M) + 1) ∧
    ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : aux_sym_3063 g r M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (aux_sym_3063 g r M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩,
    by rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem aux_le_lem_4142 {A : ℝ} (h : 2 ≤ A) : ∃ a : ℕ, a = ⌈A⌉₊ ∧ 2 ≤ a ∧ A ≤ a ∧ ∀ e N : ℕ, N ≤ a ^ e → (N : ℝ) ≤ A ^ (2 * e) := by
  have a1 := Nat.le_ceil A
  have a2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  refine ⟨⌈A⌉₊, rfl, by exact_mod_cast h.trans a1, a1, fun e N hN => ?_⟩
  rw [pow_mul]
  exact le_trans (by exact_mod_cast hN) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith : (⌈A⌉₊ : ℝ) ≤ A ^ 2) e)
end aux_sym_2832.aux_sym_7288.aux_sym_2249
end
