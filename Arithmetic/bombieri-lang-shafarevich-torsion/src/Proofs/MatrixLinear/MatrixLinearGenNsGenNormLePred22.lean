import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.MatrixLinearGenNs
open Matrix

section gen
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem IsNormLePred22 {κ : Type} (k : ℕ) (a : Matrix κ ι ℤ) (m : ι → ℤ) :
    (fun i => (((a *ᵥ m) i : ℤ) : ZMod k)) = IsAbsPropPred2 (ZMod k) a *ᵥ fun i => ((m i : ℤ) : ZMod k) := by
  ext i; simp [mulVec, dotProduct]

theorem submoduleDef_248 {κ : Type} (k : ℕ) (m : κ → ℤ) : (fun i => ((m i : ℤ) : ZMod k)) = 0 ↔ ∃ q : κ → ℤ, m = k • q := by
  constructor
  · intro h
    choose q hq using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (m i) k).1 (congrFun h i)
    exact ⟨q, funext fun i => by simp [hq i]⟩
  · rintro ⟨q, rfl⟩; ext i; simp

theorem lift (k : ℕ) [NeZero k] (p : ι → ZMod k) : (fun i => (((p i).val : ℤ) : ZMod k)) = p := by
  ext i; simp

theorem proj (k : ℕ) [Fact k.Prime] (H : AddSubgroup (ι → ZMod k)) :
    ∃ P : Matrix ι ι (ZMod k), (∀ p, P *ᵥ p ∈ H) ∧ ∀ p ∈ H, P *ᵥ p = p := by
  let S := AddSubgroup.toZModSubmodule k H
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl S
  refine ⟨LinearMap.toMatrix' (Submodule.projection S q hq), fun p => ?_, fun p hp => ?_⟩
  · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact Submodule.projection_apply_mem hq p
  · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact Submodule.projection_apply_left hq ⟨p, hp⟩

theorem core_arithmetic_eq_lem_17920 {R : Type} [Ring R] (J A B C D : Matrix ι ι R) :
    fromBlocks A B C D * fromBlocks J 0 0 J = fromBlocks J 0 0 J * fromBlocks A B C D ↔
      A * J = J * A ∧ B * J = J * B ∧ C * J = J * C ∧ D * J = J * D := by
  simp [fromBlocks_multiply, fromBlocks_inj]

end gen

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem core_arithmetic_iff_of_matrix_lem_10 (L : WittSubspaceNs1120 Γ ι) (a : Matrix ι ι ℤ) :
    a ∈ Hom L L ⊤ ↔ IsAbsPropPred2 ℝ a * L.j = L.j * IsAbsPropPred2 ℝ a ∧ ∀ s, IsAbsPropPred2 CoreArithmeticNs2548 a * L.ρ s = L.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a :=
  ⟨fun h => ⟨h.1, fun s => h.2 s trivial⟩, fun h => ⟨h.1, fun s _ => h.2 s⟩⟩

theorem matrix_linear_iff_of_matrix_lem_12 (L : WittSubspaceNs1120 Γ ι) (A B C D : Matrix ι ι ℤ) :
    fromBlocks A B C D ∈ Hom (L.core_arithmetic_prop_lem_8 L) (L.core_arithmetic_prop_lem_8 L) ⊤ ↔
      A ∈ Hom L L ⊤ ∧ B ∈ Hom L L ⊤ ∧ C ∈ Hom L L ⊤ ∧ D ∈ Hom L L ⊤ := by
  have e : ∀ (R : Type) [Ring R], IsAbsPropPred2 R (fromBlocks A B C D) = fromBlocks (IsAbsPropPred2 R A) (IsAbsPropPred2 R B) (IsAbsPropPred2 R C) (IsAbsPropPred2 R D) :=
    fun R _ => fromBlocks_map _ _ _ _ _
  have h0 : fromBlocks A B C D ∈ Hom (L.core_arithmetic_prop_lem_8 L) (L.core_arithmetic_prop_lem_8 L) ⊤ ↔
      IsAbsPropPred2 ℝ (fromBlocks A B C D) * fromBlocks L.j 0 0 L.j = fromBlocks L.j 0 0 L.j * IsAbsPropPred2 ℝ (fromBlocks A B C D) ∧
      ∀ s, IsAbsPropPred2 CoreArithmeticNs2548 (fromBlocks A B C D) * fromBlocks (L.ρ s) 0 0 (L.ρ s) =
        fromBlocks (L.ρ s) 0 0 (L.ρ s) * IsAbsPropPred2 CoreArithmeticNs2548 (fromBlocks A B C D) := core_arithmetic_iff_of_matrix_lem_10 (L.core_arithmetic_prop_lem_8 L) _
  rw [h0, e, e, core_arithmetic_eq_lem_17920]
  simp only [core_arithmetic_eq_lem_17920, core_arithmetic_iff_of_matrix_lem_10]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, h⟩
    exact ⟨⟨a, fun s => (h s).1⟩, ⟨b, fun s => (h s).2.1⟩, ⟨c, fun s => (h s).2.2.1⟩, ⟨d, fun s => (h s).2.2.2⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨⟨a, b, c, d⟩, fun s => ⟨ha s, hb s, hc s, hd s⟩⟩

theorem matrix_zmod_mem_lem (L : WittSubspaceNs1120 Γ ι) : (1 : Matrix ι ι ℤ) ∈ Hom L L ⊤ := by
  rw [core_arithmetic_iff_of_matrix_lem_10]; simp

def matrix_linear_eq_lem_9180 (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) : AddSubgroup (ι ⊕ ι → ZMod n) where
  carrier := {p | p ∘ Sum.inl = 0 ∧ p ∘ Sum.inr ∈ H}
  zero_mem' := ⟨rfl, H.zero_mem⟩
  add_mem' {a b} ha hb := ⟨by
    show a ∘ Sum.inl + b ∘ Sum.inl = 0
    rw [ha.1, hb.1, add_zero], H.add_mem ha.2 hb.2⟩
  neg_mem' {a} ha := ⟨by
    show -(a ∘ Sum.inl) = 0
    rw [ha.1, neg_zero], H.neg_mem ha.2⟩

theorem matrix_linear_iff_of_zmod_lem_8 {n : ℕ+} {H : AddSubgroup (ι → ZMod n)} {p : ι ⊕ ι → ZMod n} :
    p ∈ matrix_linear_eq_lem_9180 n H ↔ p ∘ Sum.inl = 0 ∧ p ∘ Sum.inr ∈ H := Iff.rfl

theorem matrix_linear_prop_of_zmod_lem_14 (L : WittSubspaceNs1120 Γ ι) (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) (st : Stab L n H) :
    Stab (L.core_arithmetic_prop_lem_8 L) n (matrix_linear_eq_lem_9180 n H) := by
  intro s p hp
  rw [matrix_linear_iff_of_zmod_lem_8] at hp ⊢
  have e : matrix_linear_exists_lem_470 n ((L.core_arithmetic_prop_lem_8 L).ρ s) = fromBlocks (matrix_linear_exists_lem_470 n (L.ρ s)) 0 0 (matrix_linear_exists_lem_470 n (L.ρ s)) := by
    show (fromBlocks (L.ρ s) 0 0 (L.ρ s)).map _ = _
    rw [fromBlocks_map]; rfl
  rw [e, fromBlocks_mulVec, hp.1]
  refine ⟨?_, ?_⟩
  · ext i; simp
  · simpa using st s _ hp.2

theorem matrix_linear_eq_of_matrix_lem_1248 {R : Type} [AddCommMonoid R] (A B C D : Matrix ι ι R) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

theorem matrix_linear_prop_of_matrix_zmod_lem_2 {n : ℕ+} (H : AddSubgroup (ι → ZMod n)) (x0 : Matrix ι ι ℤ)
    (h1 : ∀ p, IsAbsPropPred2 (ZMod n) x0 *ᵥ p ∈ H) (h2 : ∀ p ∈ H, IsAbsPropPred2 (ZMod n) x0 *ᵥ p = p) :
    CoreArithmeticNs2718 n (matrix_linear_eq_lem_9180 n H) (fromBlocks 0 ((n : ℕ) • (x0 - 1)) x0 0) := by
  intro m hm
  rw [matrix_linear_iff_of_zmod_lem_8] at hm
  obtain ⟨k, hk⟩ := (submoduleDef_248 n (m ∘ Sum.inl)).1 hm.1
  have core_arithmetic_eq_lem_15176 : (fun i => (((m ∘ Sum.inr) i : ℤ) : ZMod n)) ∈ H := hm.2
  have matrix_linear_mem_lem_1776 : IsAbsPropPred2 (ZMod n) (x0 - 1) = IsAbsPropPred2 (ZMod n) x0 - 1 := by
    ext i j; by_cases h : i = j <;> simp [one_apply, h]
  refine ⟨Sum.elim ((x0 - 1) *ᵥ (m ∘ Sum.inr)) (x0 *ᵥ k), ?_, ?_⟩
  · rw [matrix_linear_iff_of_zmod_lem_8]
    refine ⟨?_, ?_⟩
    · show (fun i => ((((x0 - 1) *ᵥ (m ∘ Sum.inr)) i : ℤ) : ZMod n)) = 0
      rw [IsNormLePred22, matrix_linear_mem_lem_1776, sub_mulVec, one_mulVec, h2 _ core_arithmetic_eq_lem_15176, sub_self]
    · show (fun i => (((x0 *ᵥ k) i : ℤ) : ZMod n)) ∈ H
      rw [IsNormLePred22]; exact h1 _
  · rw [fromBlocks_mulVec, hk, zero_mulVec, zero_mulVec, zero_add, add_zero, smul_mulVec, mulVec_smul]
    ext (i | i) <;> rfl

theorem ideal_exists_of_prime_lem (adj : IsMatrixLinearEqZeroPred12) (L : WittSubspaceNs1120 Γ ι) (χ : Γ → CoreArithmeticNs2548) (X : ℕ) (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2040 χ L) (avg : MatrixLinearFormNs (L.core_arithmetic_prop_lem_8 L) ⊤ X) :
    MatrixLinearGenNs L X := by
  intro n H st hn hX
  have : Fact (n : ℕ).Prime := ⟨hn⟩
  have core_arithmetic_lt_lem_222 : ((n : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 n.ne_zero
  obtain ⟨E, hE⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274
  have nd := (adj Γ ι L χ E ⊤ hE).2
  obtain ⟨P, PolynomialRingsNs244, BinaryPolynomial⟩ := proj (n : ℕ) H
  obtain ⟨x0, hx0⟩ : ∃ x0 : Matrix ι ι ℤ, IsAbsPropPred2 (ZMod n) x0 = P :=
    ⟨P.map fun a => ((a.val : ℕ) : ℤ), by ext i j; simp⟩
  obtain ⟨N, MatrixLinearNs996, h_step_hyp_1050, hN⟩ := avg n (matrix_linear_eq_lem_9180 n H) (matrix_linear_prop_of_zmod_lem_14 L n H st)
  obtain ⟨y, hy, matrix_linear_eventually_of_submodule_lem_4, ty⟩ := hN _ (matrix_linear_prop_of_matrix_zmod_lem_2 H x0 (by rw [hx0]; exact PolynomialRingsNs244) (by rw [hx0]; exact BinaryPolynomial))
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, y = fromBlocks A B C D := ⟨_, _, _, _, (fromBlocks_toBlocks y).symm⟩
  obtain ⟨-, hB, hC, -⟩ := (matrix_linear_iff_of_matrix_lem_12 L A B C D).1 hy
  have he : (n : ℕ) • C - B - ((n : ℕ) * N) • (1 : Matrix ι ι ℤ) ∈ Hom L L ⊤ :=
    sub_mem (sub_mem (nsmul_mem hC _) hB) (nsmul_mem (matrix_zmod_mem_lem L) _)
  have e0 := nd _ he (fun w hw => by
    have a1 := ty (fromBlocks 0 w 0 0) ((matrix_linear_iff_of_matrix_lem_12 L _ _ _ _).2 ⟨zero_mem _, hw, zero_mem _, zero_mem _⟩)
    have a2 := ty (fromBlocks 0 0 w 0) ((matrix_linear_iff_of_matrix_lem_12 L _ _ _ _).2 ⟨zero_mem _, zero_mem _, hw, zero_mem _⟩)
    simp only [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, fromBlocks_multiply, matrix_linear_eq_of_matrix_lem_1248,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, trace_zero, Matrix.one_mul] at a1 a2 ⊢
    simp only [nsmul_eq_mul, Nat.cast_mul] at a1 a2 ⊢
    linear_combination a2 - ((n : ℕ) : ℤ) * a1)
  have e1 : (n : ℕ) • C = B + ((n : ℕ) * N) • (1 : Matrix ι ι ℤ) := by
    rw [← sub_eq_zero, ← sub_sub]; exact e0
  have PolynomialRingsNs994 : ∀ p, IsAbsPropPred2 (ZMod n) C *ᵥ p ∈ H := by
    intro p
    obtain ⟨k, rfl⟩ : ∃ k : ι → ℤ, (fun i => ((k i : ℤ) : ZMod n)) = p := ⟨_, lift _ p⟩
    obtain ⟨m', hm', hy'⟩ := matrix_linear_eventually_of_submodule_lem_4 (Sum.elim ((n : ℕ) • k) 0) (by
      rw [matrix_linear_iff_of_zmod_lem_8]
      refine ⟨(submoduleDef_248 n _).2 ⟨k, Sum.elim_comp_inl _ _⟩, ?_⟩
      show (fun i => (((0 : ι → ℤ) i : ℤ) : ZMod n)) ∈ H
      rw [show (fun i => (((0 : ι → ℤ) i : ℤ) : ZMod n)) = 0 from funext fun i => by simp]
      exact H.zero_mem)
    rw [matrix_linear_iff_of_zmod_lem_8] at hm'
    have e2 : ∀ i, (C *ᵥ k) i = m' (Sum.inr i) := by
      intro i
      have := congrFun hy' (Sum.inr i)
      simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero, mulVec_smul,
        Sum.elim_inr, Pi.smul_apply] at this
      simp only [nsmul_eq_mul] at this
      exact Int.eq_of_mul_eq_mul_left core_arithmetic_lt_lem_222 this
    have : IsAbsPropPred2 (ZMod n) C *ᵥ (fun i => ((k i : ℤ) : ZMod n)) = fun i => (((m' ∘ Sum.inr) i : ℤ) : ZMod n) := by
      rw [← IsNormLePred22]; ext i; simp [e2 i]
    rw [this]; exact hm'.2
  have PolynomialRingsNs2000 : ∀ p ∈ H, IsAbsPropPred2 (ZMod n) C *ᵥ p = N • p := by
    intro p hp
    obtain ⟨k, rfl⟩ : ∃ k : ι → ℤ, (fun i => ((k i : ℤ) : ZMod n)) = p := ⟨_, lift _ p⟩
    obtain ⟨m', hm', hy'⟩ := matrix_linear_eventually_of_submodule_lem_4 (Sum.elim 0 k) (by
      rw [matrix_linear_iff_of_zmod_lem_8]; exact ⟨(submoduleDef_248 n _).2 ⟨0, by ext i; simp⟩, hp⟩)
    rw [matrix_linear_iff_of_zmod_lem_8] at hm'
    obtain ⟨q, hq⟩ := (submoduleDef_248 n (m' ∘ Sum.inl)).1 hm'.1
    have hb : ∀ i, (B *ᵥ k) i = ((n : ℕ) : ℤ) * (((n : ℕ) : ℤ) * q i) := by
      intro i
      have h1 := congrFun hy' (Sum.inl i)
      have h2 := congrFun hq i
      simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add,
        Sum.elim_inl, Pi.smul_apply, Function.comp_apply] at h1 h2
      simp only [nsmul_eq_mul] at h1 h2
      rw [h1, h2]
    have hc : ∀ i, (C *ᵥ k) i = ((n : ℕ) : ℤ) * q i + N * k i := by
      intro i
      have := congrFun (congrArg (· *ᵥ k) e1) i
      simp only [smul_mulVec, add_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, hb i] at this
      simp only [nsmul_eq_mul, Nat.cast_mul] at this
      apply Int.eq_of_mul_eq_mul_left core_arithmetic_lt_lem_222
      rw [this]; ring
    rw [← IsNormLePred22]; ext i; simp [hc i]
  have val_fld_4070 : (N : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd MatrixLinearNs996 h; omega
  have hs : ∀ (M : ℕ) p, IsAbsPropPred2 (ZMod n) (M • C) *ᵥ p = M • (IsAbsPropPred2 (ZMod n) C *ᵥ p) := by
    intro M p; rw [← smul_mulVec]; congr 1; ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply]
    simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  refine ⟨((N : ZMod n)⁻¹).val • C, nsmul_mem hC _, fun p => ?_, fun p hp => ?_⟩
  · rw [hs]; exact nsmul_mem (PolynomialRingsNs994 p) _
  · rw [hs, PolynomialRingsNs2000 p hp]; ext i
    simp only [Pi.smul_apply]
    simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, ← mul_assoc, inv_mul_cancel₀ val_fld_4070, one_mul]

end TorsionPoints.P.MatrixLinearGenNs

theorem TorsionPoints.P.mvpoly_poly_ideal_eq_zero_lem_18 (h_step_hyp_51104 : TorsionPoints.AbelianHeightsNs446) (adj : TorsionPoints.IsMatrixLinearEqZeroPred12) : TorsionPoints.IsMvpolyPolyTotDegExistsPred32 :=
  fun _ _ _ _ _ L χ X matrix_linear_eq_of_mvpoly_poly_lem_274 avg => TorsionPoints.P.MatrixLinearGenNs.ideal_exists_of_prime_lem adj L χ X matrix_linear_eq_of_mvpoly_poly_lem_274 avg
