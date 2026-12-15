module
public import Proofs.MatrixLinear.HMatrixLinearNs1586
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart33
public import Proofs.AbelianHeights.CoreArithmeticNs172AbelianHeights82
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart19

@[expose] public section

open Corollaries UpperHalfPlane Matrix Module
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.H
variable {P Q R : MatrixLinearNs718} {σ ρ : ℂ ≃+* ℂ} {N : ℕ} {M M' : matrixZmodDef_32 N} {O : ValuationSubring ℂ}

theorem core_arithmetic_ne_zero_lem_16 (P : MatrixLinearNs718) : P.u ≠ 0 := fun z => discr_ne_zero_lem_16 P.τ (by rw [← P.matrix_linear_eq_lem_10600, z]; simp)
theorem artin_galois_eq_lem_82 (P : MatrixLinearNs718) : discrMatrixDef P.τ = P.c₄ ^ 3 := by
  rw [MatrixLinearNs718.c₄, div_pow, ← pow_mul, P.matrix_linear_eq_lem_10600, core_arithmetic_eq_lem_5230, discr_eq_lem_68, mul_pow, ← pow_mul,
    mul_div_mul_left _ _ (by simp), discrMatrixDef]
theorem core_arithmetic_eq_lem_15928 (P : MatrixLinearNs718) : discrMatrixDef P.τ - 1728 = P.c₆ ^ 2 := by
  have := discr_ne_zero_lem_16 P.τ
  rw [artin_galois_eq_lem_82, MatrixLinearNs718.c₄, MatrixLinearNs718.c₆, div_pow, div_pow, ← pow_mul, ← pow_mul, P.matrix_linear_eq_lem_10600, div_sub' this]
  congr 1; rw [abelianHeightsDef_74]; ring
theorem matrix_linear_lt_lem_92 (τ : ℍ) : ∃ P : MatrixLinearNs718, P.τ = τ :=
  (IsAlgClosed.exists_pow_nat_eq (abelianHeightsDef_74 τ) (n := 6) (by norm_num)).elim fun u h => ⟨⟨τ, u, h⟩, rfl⟩

theorem artin_galois_ne_zero_lem_280 (g : SL(2, ℤ)) (P : MatrixLinearNs718) : ∃ Q : MatrixLinearNs718, Q.τ = g • P.τ ∧ ∀ N, 1 < N → MatrixLinearNs100 (.refl ℂ) P Q N (zmodZmodDef N g.1) := by
  have d : (g.1 1 0 : ℂ) * P.τ + g.1 1 1 ≠ 0 := by simpa [denom] using denom_ne_zero g P.τ
  have a : abelianHeightsDef_246 (g • P.τ) = ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 4 * abelianHeightsDef_246 P.τ := by
    have : ModularForm.E₄ (g • P.τ) = _ := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ (MonoidHom.mem_range.2 ⟨g, rfl⟩) P.τ
    rw [core_arithmetic_eq_lem_5230, core_arithmetic_eq_lem_5230, this, mul_left_comm]; simp [denom, zpow_ofNat]
  have b : abelianHeightsDef_328 (g • P.τ) = ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 6 * abelianHeightsDef_328 P.τ := by
    have : ModularForm.E₆ (g • P.τ) = _ := SlashInvariantForm.slash_action_eqn'' ModularForm.E₆ (MonoidHom.mem_range.2 ⟨g, rfl⟩) P.τ
    rw [discr_eq_lem_38, discr_eq_lem_38, this, mul_left_comm]; simp [denom, zpow_ofNat]
  refine ⟨⟨g • P.τ, ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 2 * P.u, by
    rw [mul_pow, P.matrix_linear_eq_lem_10600, abelianHeightsDef_74, abelianHeightsDef_74, a, b]; ring⟩, rfl, fun N h => ⟨?_, ?_, by simp [det_zmod_eq_lem], fun v _ => ?_⟩⟩
  · simp only [MatrixLinearNs718.c₄, a, mul_pow, ← pow_mul, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]
  · simp only [MatrixLinearNs718.c₆, b, mul_pow, ← pow_mul, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]
  · have := Fact.mk h
    simp only [MatrixLinearNs718.x, CoreArithmeticNs172.abelian_heights_eq_lem_1548 N g, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]

theorem coprime_ne_zero_lem_8 (h : WithoutComplexMultiplication P.τ) : P.c₄ ≠ 0 ∧ P.c₆ ≠ 0 := by
  have a : Nat.card {g : SL(2, ℤ) // g • P.τ = P.τ} ≤ 2 := (Set.ncard_le_ncard (s := {g | g • P.τ = P.τ})
    (t := {1, -1}) fun g k => by
      obtain ⟨n, e⟩ := h g.1 (by have := matrix_linear_eq_lem_12986 g P.τ; rwa [k] at this)
      have := g.2
      rw [e, det_smul, det_one, mul_one, Fintype.card_fin, sq_eq_one_iff] at this
      rcases this with rfl | rfl
      exacts [.inl (Subtype.ext (by simpa using e)), .inr (Subtype.ext (by simpa using e))]).trans
    ((Set.ncard_insert_le _ _).trans (by simp))
  rw [core_arithmetic_eq_lem_4376] at a
  exact ⟨fun z => by simp [artin_galois_eq_lem_82, z] at a, fun z => by
    have := core_arithmetic_eq_lem_15928 P
    rw [z, zero_pow two_ne_zero, sub_eq_zero] at this
    simp [this] at a⟩

theorem abelian_heights_eq_lem_96 (h : WithoutComplexMultiplication P.τ) (e : Q.τ = P.τ) (a : Q.c₄ = P.c₄) (b : Q.c₆ = P.c₆) : Q = P := by
  obtain ⟨c, d⟩ := coprime_ne_zero_lem_8 h
  have := core_arithmetic_ne_zero_lem_16 P
  obtain ⟨τ, v, _⟩ := Q
  obtain rfl : τ = _ := e
  simp only [MatrixLinearNs718.c₄, MatrixLinearNs718.c₆, div_eq_mul_inv] at a b c d
  rw [mul_right_inj' (left_ne_zero_of_mul c), _root_.inv_inj] at a
  rw [mul_right_inj' (left_ne_zero_of_mul d), _root_.inv_inj, pow_succ, a, pow_succ _ 2,
    mul_right_inj' (pow_ne_zero _ this)] at b
  subst b; rfl

theorem abelian_heights_ne_zero_of_matrix_det_lem_4 (h : IsUnit M.det) {a} (ha : a ≠ 0) : M *ᵥ a ≠ 0 := fun z => ha (by
  rw [← one_mulVec a, ← nonsing_inv_mul _ h, ← mulVec_mulVec, z, mulVec_zero])

theorem det_eq_lem_20 (h : MatrixLinearNs100 σ P Q N M) (k : MatrixLinearNs100 ρ Q R N M') : MatrixLinearNs100 (σ.trans ρ) P R N (M' * M) :=
  ⟨(congrArg ρ h.1).trans k.1, (congrArg ρ h.2.1).trans k.2.1, det_mul M' M ▸ k.2.2.1.mul h.2.2.1, fun a ha =>
    (congrArg ρ (h.2.2.2 a ha)).trans ((k.2.2.2 _ (abelian_heights_ne_zero_of_matrix_det_lem_4 h.2.2.1 ha)).trans (by rw [mulVec_mulVec]))⟩

theorem core_arithmetic_eq_lem_7344 (h : MatrixLinearNs100 σ P Q N M) : MatrixLinearNs100 σ.symm Q P N M⁻¹ :=
  have u := isUnit_nonsing_inv_det _ h.2.2.1
  ⟨σ.symm_apply_eq.2 h.1.symm, σ.symm_apply_eq.2 h.2.1.symm, u, fun a ha => σ.symm_apply_eq.2 (by
    rw [h.2.2.2 _ (abelian_heights_ne_zero_of_matrix_det_lem_4 u ha), mulVec_mulVec, mul_nonsing_inv _ h.2.2.1, one_mulVec])⟩

theorem prime_ne_zero_lem_6 (h : MatrixLinearNs100 σ P Q N M) : σ (discrMatrixDef P.τ) = discrMatrixDef Q.τ := by rw [artin_galois_eq_lem_82, artin_galois_eq_lem_82, map_pow, h.1]

theorem core_arithmetic_eq_lem_2598 (h : 1 < N) (P : MatrixLinearNs718) (a) : P.x N (-a) = P.x N a := by
  have := Fact.mk h
  have := CoreArithmeticNs172.abelian_heights_eq_lem_1548 N (-1) a P.τ
  rw [ModularGroup.SL_neg_smul, one_smul] at this
  simp [Matrix.map_neg, neg_mulVec] at this
  rw [MatrixLinearNs718.x, MatrixLinearNs718.x, this]

theorem pm (h : ∀ a, a ≠ 0 → M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a)) : M = M' ∨ M = -M' := by
  have k : ∀ a, M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a) := fun a => by
    by_cases z : a = 0
    exacts [.inl (by simp [z]), h a z]
  by_contra! n
  obtain ⟨a, ha⟩ := not_forall.1 (mt ext_iff_mulVec.2 n.1)
  obtain ⟨b, hb⟩ := not_forall.1 (mt ext_iff_mulVec.2 n.2)
  rw [neg_mulVec] at hb
  rcases k (a + b) with e | e <;> rw [mulVec_add, mulVec_add] at e
  · exact ha (by rwa [(k b).resolve_right hb, add_left_inj] at e)
  · exact hb (by rwa [(k a).resolve_left ha, neg_add, add_right_inj] at e)

theorem core_arithmetic_eq_lem_19122 (S : CoreArithmeticNs82) (n : 1 < N) (h : MatrixLinearNs100 σ P Q N M) (k : MatrixLinearNs100 σ P Q N M') : M = M' ∨ M = -M' :=
  pm fun a ha => (S ⊤ N Q n trivial trivial _ (abelian_heights_ne_zero_of_matrix_det_lem_4 h.2.2.1 ha)).2 _ (abelian_heights_ne_zero_of_matrix_det_lem_4 k.2.2.1 ha) (by
    rw [← h.2.2.2 a ha, ← k.2.2.2 a ha, sub_self]; exact zero_mem _)

theorem core_arithmetic_prop_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {φ A : matrixZmodDef_32 p} (S : CoreArithmeticNs82) (cm : WithoutComplexMultiplication P.τ) (h : ConvexMeasureFixedNs σ P.τ φ)
    (k : MatrixLinearNs100 σ P P p A) : MatrixLinearNs1586 φ A := by
  obtain ⟨P₁, P₂, B, c, e1, e2, r, e⟩ := h
  have := core_arithmetic_ne_zero_lem_16 P
  have := core_arithmetic_ne_zero_lem_16 P₁
  have : MatrixLinearNs100 σ P ⟨P₂.τ, P₂.u * σ (P.u / P₁.u), by
      rw [mul_pow, ← map_pow, div_pow, P.matrix_linear_eq_lem_10600, P₁.matrix_linear_eq_lem_10600, e1, div_self (discr_ne_zero_lem_16 _), map_one, mul_one,
        P₂.matrix_linear_eq_lem_10600]⟩ p B := by
    simp only [MatrixLinearNs100, MatrixLinearNs718.c₄, MatrixLinearNs718.c₆, MatrixLinearNs718.x, mul_pow, ← div_div, e1] at r ⊢
    refine ⟨?_, ?_, r.2.2.1, fun a ha => ?_⟩
    · rw [← r.1, ← map_pow, ← map_div₀]; congr 1; field_simp
    · rw [← r.2.1, ← map_pow, ← map_div₀]; congr 1; field_simp
    · rw [← r.2.2.2 a ha, ← map_div₀]; congr 1; field_simp
  rw [abelian_heights_eq_lem_96 cm (by exact e2) (this.1.symm.trans k.1) (this.2.1.symm.trans k.2.1)] at this
  rcases core_arithmetic_eq_lem_19122 S (Fact.out : p.Prime).one_lt k this with rfl | rfl
  exacts [⟨c, e⟩, ⟨c, by simp [e]⟩]

theorem zmod_prop_lem_32 {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {M : matrixZmodDef_32 (p * q)} (h : MatrixLinearNs100 σ P Q _ M) :
    MatrixLinearNs100 σ P Q p (M.map (ZMod.castHom (dvd_mul_right p q) (ZMod p))) := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero (p * q) := ⟨(mul_pos hp hq).ne'⟩
  have v : ∀ z : ZMod (p * q), (z * q).val = (ZMod.castHom (dvd_mul_right p q) (ZMod p) z).val * q := fun z => by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
    rw [map_natCast, ← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast, Nat.mul_mod_mul_right]
  have x : ∀ (P : MatrixLinearNs718) (a : Fin 2 → ZMod (p * q)),
      P.x p (ZMod.castHom (dvd_mul_right p q) (ZMod p) ∘ a) = P.x _ ((q : ZMod (p * q)) • a) := fun P a => by
    have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    simp only [MatrixLinearNs718.x, zmodZmodDef_50, polynomialRingsDef_88, Pi.smul_apply, smul_eq_mul, mul_comm (q : ZMod (p * q)), v,
      Function.comp_apply]
    congr 2; push_cast; field_simp
  refine ⟨h.1, h.2.1, by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact h.2.2.1.map _, fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := (ZMod.castHom_surjective (dvd_mul_right p q)).comp_left a
  rw [show ∀ f : ZMod (p * q) →+* ZMod p, M.map f *ᵥ (f ∘ a) = f ∘ (M *ᵥ a) from fun f =>
    funext fun i => (RingHom.map_mulVec f M a i).symm, x, x, h.2.2.2 _ fun z => ha (funext fun i => ?_), mulVec_smul]
  have := v (a i)
  rw [mul_comm (a i), show q * a i = 0 from congrFun z i] at this
  simpa [hq.ne'] using this

theorem val_mem_lem_20 {a b : ℂ} (ha : a ∈ O) (hb : b ∈ O.nonunits) : a * b ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hb ⊢
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff a).2 ha)).trans_lt hb

theorem core_arithmetic_ne_zero_lem_358 {a b : ℂ} (h : a * b ∈ O.nonunits) : a ∈ O.nonunits ∨ b ∈ O.nonunits := by
  simp only [ValuationSubring.mem_nonunits_iff, map_mul] at h ⊢
  by_contra! n
  exact h.not_ge (one_le_mul n.1 n.2)

theorem core_arithmetic_ne_zero_lem_206 {z : ℂ} {n : ℕ} (hn : (n : ℂ)⁻¹ ∈ O) (n0 : n ≠ 0) (h : z ^ n = 1) (k : z - 1 ∈ O.nonunits) : z = 1 := by
  by_contra e
  have coeff_exists_lem_24 : z ∈ O := by simpa using add_mem (O.nonunits_subset k) O.one_mem
  have s := (mul_eq_zero.1 ((geom_sum_mul z n).trans (sub_eq_zero.2 h))).resolve_right (sub_ne_zero.2 e)
  have := val_mem_lem_20 hn (sum_mem (S := O.nonunits) (t := Finset.range n) (f := fun i => z ^ i - 1) fun i _ =>
    geom_sum_mul z i ▸ val_mem_lem_20 (sum_mem fun _ _ => pow_mem coeff_exists_lem_24 _) k)
  simp [s, n0, ValuationSubring.mem_nonunits_iff] at this

def IsCoreArithmeticIffPred42 (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (P : MatrixLinearNs718) (N : ℕ) : Prop :=
  ∀ a, a ≠ 0 → σ (P.x N a) - P.x N a ∈ O.nonunits

theorem statement_type_bridge (S : CoreArithmeticNs82) (n : 1 < N) (o : (6 * N : ℂ)⁻¹ ∈ O) (c : P.c₄ ∈ O) (e : Q.τ = P.τ) (h : MatrixLinearNs100 σ P Q N M)
    (i : IsCoreArithmeticIffPred42 O σ P N) : (M ^ 6 = 1 ∨ M ^ 6 = -1) ∧ (Q = P ↔ M = 1 ∨ M = -1) := by
  have := Fact.mk n
  have u := core_arithmetic_ne_zero_lem_16 P
  have z : (Q.u / P.u) ^ 6 = 1 := by rw [div_pow, Q.matrix_linear_eq_lem_10600, P.matrix_linear_eq_lem_10600, e, div_self (discr_ne_zero_lem_16 _)]
  have coeff_exists_lem_24 : Q.u / P.u ∈ O := (O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le (n := 6) (by norm_num)).1
    (by rw [← map_pow, z, map_one])).le
  have k : ∀ a, a ≠ 0 → P.x N (M *ᵥ a) - Q.u / P.u * P.x N a ∈ O.nonunits := fun a ha => by
    have := core_arithmetic_ne_zero_lem_16 Q
    convert val_mem_lem_20 coeff_exists_lem_24 (i a ha) using 1
    rw [h.2.2.2 a ha]; simp only [MatrixLinearNs718.x, e]; field_simp
  have d : ∀ m, IsUnit (M ^ m).det := fun m => det_pow M m ▸ h.2.2.1.pow m
  have w : ∀ m a, a ≠ 0 → P.x N ((M ^ m) *ᵥ a) - (Q.u / P.u) ^ m * P.x N a ∈ O.nonunits := fun m a ha => by
    induction m with
    | zero => simp
    | succ m ih =>
      convert add_mem (k _ (abelian_heights_ne_zero_of_matrix_det_lem_4 (d m) ha)) (val_mem_lem_20 coeff_exists_lem_24 ih) using 1
      rw [mulVec_mulVec, pow_succ']; ring
  have f : ∀ m, (Q.u / P.u) ^ m = 1 → M ^ m = 1 ∨ M ^ m = -1 := fun m r => pm fun a ha => by
    simpa using (S O N P n o c _ (abelian_heights_ne_zero_of_matrix_det_lem_4 (d m) ha)).2 a ha (by simpa [r] using w m a ha)
  refine ⟨f 6 z, fun r => by simpa using f 1 (by simp [r, u]), fun r => ?_⟩
  have t : ∀ a, P.x N (M *ᵥ a) = P.x N a := fun a => by rcases r with r | r <;> simp [r, neg_mulVec, core_arithmetic_eq_lem_2598 n]
  have a0 : (![1, 0] : Fin 2 → ZMod N) ≠ 0 := by simp
  have a1 : (![0, 1] : Fin 2 → ZMod N) ≠ 0 := by simp
  have : Q.u / P.u = 1 := core_arithmetic_ne_zero_lem_206 (n := 6) (by
    convert mul_mem o (natCast_mem O N) using 1
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp; simp) (by norm_num) z ((core_arithmetic_ne_zero_lem_358 (b := P.x N ![1, 0] - P.x N ![0, 1]) (by
      convert sub_mem (k _ a1) (k _ a0) using 1
      rw [t, t]; ring)).resolve_right fun m => by simpa using (S O N P n o c _ a0).2 _ a1 m)
  obtain ⟨τ, v, _⟩ := Q
  obtain rfl : τ = _ := e
  obtain rfl : v = P.u := (div_eq_one_iff_eq u).1 this
  rfl

end AbelianHeightsNs304.H
