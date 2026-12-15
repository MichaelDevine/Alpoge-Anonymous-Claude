import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLinearEq
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
variable {ν ρ : Fin l → ℤ} {Λ Λ' : ArtinGaloisFramesNs l} {S : Set (Fin l → ℤ)} {g g' M : CoreArithmeticNs1920 n R} {y d : IsPolynomialRingsEqPred490 n R} {w w' : coreArithmeticDef_664 l}

theorem Std.matrix_linear_exists_lem_546 (σ : Std H) (Λ ρ ν) : ∃ ω ∈ coreArithmeticDef_392 H Λ, ∀ v, MatrixLinearProductsNs H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : Fin n × Fin n => H.wt p.1 ⬝ᵥ ρ * H.wt p.2 ⬝ᵥ ν
  obtain ⟨_, ⟨ω, h, rfl⟩, IsMatrixLinearLePred76⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ ω ∈ coreArithmeticDef_392 H Λ, ∑ a, H.wt a ⬝ᵥ ρ * ω (H.wt a) ⬝ᵥ ν = z)
    ⟨∑ _a : Fin n, M, by
      rintro _ ⟨ω, h, rfl⟩
      exact Finset.sum_le_sum fun a _ => by obtain ⟨b, e⟩ := (σ.abs_mem_lem_18 h).1 _ ⟨a, rfl⟩; exact e ▸ hM (a, b)⟩ ⟨_, 1, one_mem _, rfl⟩
  refine ⟨ω, h, fun v p => ?_⟩
  obtain ⟨i, rfl⟩ := p.1
  obtain ⟨j, m, μ, c⟩ := σ.matrix_linear_exists_lem_1036 p.matrix_linear_ne_zero_of_matrix_lem_2
  have := IsMatrixLinearLePred76 _ ⟨_, mul_mem h (core_arithmetic_le_lem_3198 c p.2.1), rfl⟩
  simp only [Module.End.mul_apply, core_arithmetic_eq_lem_6166, map_sub, map_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, mul_comm (_ ⬝ᵥ ρ) (_ ⬝ᵥ μ), sub_le_self_iff] at this
  exact (mul_nonneg_iff_of_pos_left (by have := c.sum_eq_lem_1672 ρ; have := mul_pos c.nat_deg_exists_lem_2 p.2.2; omega)).1 this
theorem Std.matrix_linear_eq_lem_13740 (σ : Std H) (h : ∀ b, w (H.wt b) = w' (H.wt b)) : w = w' := AddEquiv.ext fun v => by
  rw [pi_eq_sum_univ' v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by obtain ⟨b, e⟩ := σ.base.1 k; rw [map_zsmul, map_zsmul, ← e, h]
theorem Std.sum_exists_lem_214 (σ : Std H) (hy : y ∈ submoduleDef_222 H R {0}) : ∃ t, ad H.L R y = matrix_linear_le_lem_12 H t := by
  choose s hs using σ.base.1
  refine ⟨fun k => ∑ i, y i * H.L.c i (s k) (s k), (matrix_sum_eq_zero_lem_14 hy).trans (congrArg _ (funext fun a => ?_))⟩
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (em (H.wt i = 0)).elim (fun f => ?_) fun f => by simp [hy i f]
  obtain ⟨t, ht⟩ := σ.matrix_linear_prop_of_mvpoly_poly_lem_16 (y := Pi.single i 1) (matrix_linear_eq_zero_lem_206 (S := {0}) f)
  have e : ∀ a, (H.L.c i a a : ℝ) = ∑ k, H.wt a k * t k := fun a => by simpa [deriv_coeff_nat_deg_eq_lem_10, matrix_linear_le_lem_12, dotProduct] using congrFun₂ ht a a
  rw [show H.L.c i a a = ∑ k, H.wt a k * H.L.c i (s k) (s k) from Int.cast_injective (α := ℝ) (by simp [e, hs, Pi.single_apply])]
  simp [Finset.mul_sum, mul_left_comm]
theorem matrix_linear_mem_lem_2414 (δ : CoreArithmeticNs654 H R) (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (h : CombinatoricsGraphNs4 H w g) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b))
    (hΛ : ∀ b, H.wt b ∈ Λ → w (H.wt b) ∈ Λ') {k} (hk : k ∈ G H Λ ⊤) : g * k * g' ∈ G H Λ' ⊤ :=
  have e' := mul_eq_one_comm.1 e
  have q : ∀ a b, g * a * g' * (g * b * g') = g * (a * b) * g' := fun a b => by simp only [mul_assoc, ← mul_assoc g' g, e', one_mul]
  MatrixLinearNs2.matrix_linear_prop_lem_2156 (P := fun k => g * k * g' ∈ G H Λ' ⊤) (fun u _ => matrix_linear_ne_zero_lem_222 (δ.tor ((hm.mul (MatrixLinearNs2.matrix_linear_ne_zero_lem_616 u)).mul (hm.core_arithmetic_eq_lem_90 e))
      ((q _ _).trans (by rw [MatrixLinearNs2.matrix_linear_eq_lem_11394, mul_one, e])) (fun a b f => (h.mul (MatrixLinearNs2.core_arithmetic_eq_lem_3398 (MatrixLinearNs2.matrix_linear_mem_lem_2716 u))).mul (h.core_arithmetic_eq_lem_90 e) a b
        (by simpa [sub_eq_zero] using f)) fun _ => trivial))
    (fun i a b c _ => by
      obtain ⟨j, f⟩ := hw i
      rw [h.conj hm a f, mul_assoc, e, mul_one]
      exact matrix_linear_le_lem_2054 (f ▸ (map_ne_zero_iff w w.injective).2 a) (f ▸ hΛ i b) trivial) (fun a b c d => q a b ▸ mul_mem c d) hk
theorem abs_mem_lem_186 (h : M - diagonal d ∈ PolynomialRingsNs1658 H R (IsAbsLtPred38 ρ)) (k : ℕ) : M ^ k - diagonal d ^ k ∈ PolynomialRingsNs1658 H R (IsAbsLtPred38 ρ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M ^ (k + 1) - diagonal d ^ (k + 1) = (M ^ k - diagonal d ^ k) * (M - diagonal d) + (M ^ k - diagonal d ^ k) * diagonal d +
      diagonal d ^ k * (M - diagonal d) by rw [pow_succ, pow_succ]; noncomm_ring]
    exact add_mem (add_mem (matrix_abs_lt_lem_56 ih h fun v a w b => (add_pos a b).trans_eq (add_dotProduct v w ρ).symm)
      (matrix_abs_lt_lem_56 ih (matrix_linear_mem_lem_910 (S := {0}) rfl d) (by rintro v a _ rfl; rwa [add_zero])))
      (matrix_abs_lt_lem_56 (diagonal_pow d k ▸ matrix_linear_mem_lem_910 (S := {0}) rfl _) h (by rintro _ rfl v a; rwa [zero_add]))
theorem matrix_linear_mem_lem_1460 (h : M ∈ PolynomialRingsNs1658 H R (IsAbsLtPred38 ρ)) : IsNilpotent M := by
  have h0 : M ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 Set.univ ρ 0) := mono_le_lem_8 h fun _ a => ⟨trivial, a⟩
  have : ∀ k, M ^ (k + 1) ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 Set.univ ρ k) := fun k => by
    induction k with
    | zero => rwa [zero_add, pow_one]
    | succ k ih => rw [pow_succ]; exact core_arithmetic_eq_lem_4456 (S := Set.univ) (j := k) (k := 0) (fun _ _ _ _ => trivial) ih h0
  obtain ⟨k, hk⟩ := Finite.exists_le fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ρ).toNat
  exact ⟨k + 1, Matrix.ext fun a b => this k a b fun c => c.2.not_ge (Int.toNat_le.1 (hk (a, b)))⟩
theorem matrix_linear_exists_lem_1362 (r : PolynomialRingsNs1660 H ⊤ ρ) (hy : y ∈ submoduleDef_222 H R (ArtinGaloisNs2926 ρ)) : ∃ h ∈ submoduleDef_222 H R {0}, y - h ∈ submoduleDef_222 H R (IsAbsLtPred38 ρ) := by
  obtain ⟨v, a, b, c⟩ := matrix_linear_exists_lem_592 (H := H) {0} y
  refine ⟨v, a, neg_sub v y ▸ neg_mem fun i f => (em (H.wt i = 0)).elim (fun e => b i (not_not.2 e)) fun e => ?_⟩
  exact sub_mem (c _ hy) hy i fun t => f (lt_of_le_of_ne t (r i e trivial).symm : 0 < H.wt i ⬝ᵥ ρ)
theorem ArtinGaloisNs636.matrix_linear_mem_lem_2540 [IsReduced R] (γ : ArtinGaloisNs636 H R) (r : PolynomialRingsNs1660 H ⊤ ρ) (hy : y ∈ submoduleDef_222 H R (ArtinGaloisNs2926 ρ)) (h : IsNilpotent (ad H.L R y)) : y ∈ submoduleDef_222 H R (IsAbsLtPred38 ρ) := by
  obtain ⟨v, a, b⟩ := matrix_linear_exists_lem_1362 r hy
  obtain ⟨k, hk⟩ := h
  have := submodule_eq_zero_lem_20 b
  rw [matrix_linear_eq_lem_7996, matrix_sum_eq_zero_lem_14 a] at this
  rwa [γ.inj ((matrix_sum_eq_zero_lem_14 a).trans (diagonal_eq_zero.2 (funext fun s => IsNilpotent.eq_zero ⟨k, by
    simpa [hk, diagonal_pow] using abs_mem_lem_186 this k s s (by simp [IsAbsLtPred38])⟩))), sub_zero] at b
theorem ArtinGaloisNs636.matrix_linear_eq_zero_lem_12 [IsReduced R] (γ : ArtinGaloisNs636 H R) (hy : y ∈ submoduleDef_222 H R {0}) (h : IsNilpotent (ad H.L R y)) : y = 0 :=
  γ.inj ((matrix_sum_eq_zero_lem_14 hy).trans (diagonal_eq_zero.2 (funext fun s => IsNilpotent.eq_zero (h.imp fun k hk => by
    simpa [matrix_sum_eq_zero_lem_14 hy, diagonal_pow] using congrFun₂ hk s s))))
theorem ArtinGaloisNs636.matrix_linear_eq_zero_lem_1342 (γ : ArtinGaloisNs636 H R) (h : ∀ a, -H.wt a ∉ S → (PureShimura.matrix_linear_mem_lem_2370 H.L R *ᵥ y) a = 0) : y ∈ submoduleDef_222 H R S := by
  obtain ⟨v, v1, v2, -⟩ := matrix_linear_exists_lem_592 (H := H) S y
  rwa [← sub_eq_zero.1 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.matrix_linear_mem_lem_2370) (a₂ := 0) (funext fun a => ?_) : v - y = 0)]
  rw [mulVec_zero, Pi.zero_apply]
  exact (em _).elim (fun f => convexMeasureDef_372 v2 (not_not.2 f)) fun f => by rw [mulVec_sub, Pi.sub_apply, convexMeasureDef_372 v1 f, h a f, sub_zero]
theorem matrix_mem_of_det_lem (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (v y : IsPolynomialRingsEqPred490 n R) : (g *ᵥ v) ⬝ᵥ matrix_linear_mem_lem_2370 H.L R *ᵥ y = v ⬝ᵥ matrix_linear_mem_lem_2370 H.L R *ᵥ g' *ᵥ y := by
  conv_rhs => rw [← hm.matrix_linear_mem_lem_2370 e, mulVec_mulVec, mul_assoc, e, mul_one, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem matrix_linear_eq_lem_7498 (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (h : IsNilpotent (ad H.L R y)) : IsNilpotent (ad H.L R (g *ᵥ y)) :=
  h.imp fun k hk => by rw [← mul_one (_ ^ k), ← e, ← mul_assoc, ← (SemiconjBy.pow_right (hm y) k).eq, hk, mul_zero, zero_mul]
variable (H R) in
def MatrixLinearNs556 : Prop := ∀ (f : Fin l → Fin n) a b k, (H.wt a - H.wt b ᵥ* of fun j => H.wt (f j)) k ≠ 0 →
  IsUnit (((H.wt a - H.wt b ᵥ* of fun j => H.wt (f j)) k : ℤ) : R)
theorem polynomial_rings_eq_of_mvpoly_poly_lem_614 : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → MatrixLinearNs556 H R :=
  (Finite.exists_le fun p : (Fin l → Fin n) × Fin n × Fin n × Fin l =>
    ((H.wt p.2.1 - H.wt p.2.2.1 ᵥ* of fun j => H.wt (p.1 j)) p.2.2.2).natAbs).imp fun _ h _ e _ _ u f a b k z =>
      val_mem_lem_76 u z ((h (f, a, b, k)).trans e)

variable {k : Type} [Field k] {g g' : CoreArithmeticNs1920 n k}
theorem ArtinGaloisNs636.matrix_linear_mem_of_submodule_lem_154 (γ : ArtinGaloisNs636 H k) {W : Submodule k (IsPolynomialRingsEqPred490 n k)} {y} (h : ∀ v, (∀ w ∈ W, w ⬝ᵥ PureShimura.matrix_linear_mem_lem_2370 H.L k *ᵥ v = 0) → y ⬝ᵥ PureShimura.matrix_linear_mem_lem_2370 H.L k *ᵥ v = 0) :
    y ∈ W := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W y).1 fun f hf => by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 γ.matrix_linear_mem_lem_2370) fun i => f (Pi.single i 1)
  have : ∀ w, w ⬝ᵥ PureShimura.matrix_linear_mem_lem_2370 H.L k *ᵥ v = f w := fun w => by
    conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
    simp only [core_arithmetic_eq_lem_15176, dotProduct, map_smul, smul_eq_mul]
  exact this y ▸ h v fun w a => (this w).trans ((Submodule.mem_dualAnnihilator f).1 hf w a)
theorem MatrixLinearNs2206.matrix_ne_zero_lem_38 (γ : MatrixLinearNs2206 H k) (μ : MatrixLinearNs556 H k) (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (p : g' ∈ CoreArithmeticNs2718 H k {0}) :
    ∃ V : Matrix (Fin l) (Fin l) ℤ, ∀ a b, g a b ≠ 0 → H.wt a = H.wt b ᵥ* V := by
  choose s hs using γ.submodule_eq_lem_354.base.1
  choose f hf using fun j => MatrixLinearNs2.matrix_exists_lem_158 e (s j)
  refine ⟨of fun j => H.wt (f j), fun a b h => sub_eq_zero.1 (funext fun i => by_contra fun z => (μ f a b i z).ne_zero ?_)⟩
  obtain ⟨y, hy⟩ := γ.tot_deg_ne_zero_lem_2 (core_arithmetic_eq_zero_lem_442 (Pi.single i 1))
  obtain ⟨t, ht⟩ := γ.submodule_eq_lem_354.sum_exists_lem_214 (p y fun _ => γ.coreArithmeticDef_100 (hy ▸ core_arithmetic_mem_lem_682 _))
  have q : ∀ a b, g a b ≠ 0 → (H.wt a i : k) = ∑ j, H.wt b j * t j := fun a b h => mul_left_cancel₀ h (by
    have := congrFun₂ (hm (g' *ᵥ y)) a b
    rw [mulVec_mulVec, e, one_mulVec, ← hy, ht, matrix_linear_le_lem_12, matrix_linear_le_lem_12, mul_diagonal, diagonal_mul, dotProduct_single_one] at this
    exact (mul_comm _ _).trans this.symm)
  simp [vecMul, dotProduct, q a b h, q _ _ (hf _), hs, Pi.single_apply]
theorem MatrixLinearNs2206.prod_eq_lem_2 (γ : MatrixLinearNs2206 H k) (μ : MatrixLinearNs556 H k) (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (p : g ∈ CoreArithmeticNs2718 H k {0}) (p' : g' ∈ CoreArithmeticNs2718 H k {0}) : ∃ w, CombinatoricsGraphNs4 H w g := by
  obtain ⟨V, h⟩ := γ.matrix_ne_zero_lem_38 μ hm e p'
  obtain ⟨V', h'⟩ := γ.matrix_ne_zero_lem_38 μ (hm.core_arithmetic_eq_lem_90 e) (mul_eq_one_comm.1 e) p
  have v : V' * V = 1 := Matrix.ext fun i j => by
    obtain ⟨a, ha⟩ := γ.submodule_eq_lem_354.base.1 i
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.mul_apply.symm.trans (congrFun₂ e a a)).trans_ne (by simp))
    have := h a b (left_ne_zero_of_mul hb)
    rw [h' b a (right_ne_zero_of_mul hb), vecMul_vecMul, ha, single_one_vecMul] at this
    exact (congrFun this j).symm.trans (by simp [Pi.single_apply, one_apply, eq_comm])
  exact ⟨⟨⟨(· ᵥ* V), (· ᵥ* V'), fun a => by simp [mul_eq_one_comm.1 v], fun a => by simp [v]⟩, fun a b => add_vecMul V a b⟩,
    fun a b f => by_contra fun z => f (h a b z)⟩
theorem ArtinGaloisNs636.matrix_linear_exists_of_submodule_lem_32 (γ : ArtinGaloisNs636 H k) (r : PolynomialRingsNs1660 H ⊤ ρ) {Q P : Submodule k (IsPolynomialRingsEqPred490 n k)} (matrixLinearDef_216 : ∀ z ∈ Q, IsNilpotent (ad H.L k z))
    (o' : ∀ v, (∀ w ∈ Q, w ⬝ᵥ PureShimura.matrix_linear_mem_lem_2370 H.L k *ᵥ v = 0) → v ∈ P) {h} (h0 : h ∈ submoduleDef_222 H k {0}) : ∃ y, y - h ∈ submoduleDef_222 H k (IsAbsLtPred38 ρ) ∧ y ∈ P := by
  have o : ∀ v, (∀ w ∈ submoduleDef_222 H k (IsAbsLtPred38 ρ), w ⬝ᵥ PureShimura.matrix_linear_mem_lem_2370 H.L k *ᵥ v = 0) → v ∈ submoduleDef_222 H k (ArtinGaloisNs2926 ρ) := fun v a => γ.matrix_linear_eq_zero_lem_1342 fun b c => by
    simpa using a _ (matrix_linear_eq_zero_lem_206 (b := b) (by simpa [ArtinGaloisNs2926, IsAbsLtPred38] using c))
  obtain ⟨z, a, y, b, c⟩ := Submodule.mem_sup.1 (γ.matrix_linear_mem_of_submodule_lem_154 (y := h) (W := submoduleDef_222 H k (IsAbsLtPred38 ρ) ⊔ submoduleDef_222 H k (ArtinGaloisNs2926 ρ) ⊓ P) fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨p, p1, q, witt_subspace_eq_lem_336, rfl⟩ := Submodule.mem_sup.1 (γ.matrix_linear_mem_of_submodule_lem_154 (y := v) (W := submoduleDef_222 H k (IsAbsLtPred38 ρ) ⊔ Q)
        fun t ht => (matrix_linear_eq_lem_2948 _ _).trans (core_arithmetic_eq_lem_15176 t (Submodule.mem_sup_right ⟨o t fun w a => ht w (Submodule.mem_sup_left a),
          o' _ fun w a => ht _ (Submodule.mem_sup_right a)⟩)))
      have p2 : p ∈ submoduleDef_222 H k (ArtinGaloisNs2926 ρ) := fun i a => p1 i fun b => a (le_of_lt b : 0 ≤ H.wt i ⬝ᵥ ρ)
      have := add_mem p1 (γ.matrix_linear_mem_lem_2540 r ((add_mem_cancel_left p2).1
        (o _ fun w a => core_arithmetic_eq_lem_15176 w (Submodule.mem_sup_left a))) (matrixLinearDef_216 q witt_subspace_eq_lem_336))
      exact Finset.sum_eq_zero fun a _ => (em (H.wt a = 0)).elim (fun c => mul_eq_zero_of_right _ (convexMeasureDef_372 this (by simp [c, IsAbsLtPred38])))
        fun c => mul_eq_zero_of_left (h0 a c) _)
  exact ⟨y, by rw [← c, sub_add_cancel_right]; exact neg_mem a, b.2⟩
theorem ArtinGaloisNs636.tendstoCardNcardDef (γ : ArtinGaloisNs636 H k) (r : PolynomialRingsNs1660 H ⊤ ρ) (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) {h} (h0 : h ∈ submoduleDef_222 H k {0}) :
    ∃ y, y - h ∈ submoduleDef_222 H k (IsAbsLtPred38 ρ) ∧ g' *ᵥ y ∈ submoduleDef_222 H k (ArtinGaloisNs2926 ρ) :=
  γ.matrix_linear_exists_of_submodule_lem_32 r (Q := (submoduleDef_222 H k (IsAbsLtPred38 ρ)).map g.mulVecLin) (P := (submoduleDef_222 H k (ArtinGaloisNs2926 ρ)).comap g'.mulVecLin)
    (by rintro _ ⟨q, a, rfl⟩; exact matrix_linear_eq_lem_7498 hm e (matrix_linear_mem_lem_1460 (submodule_eq_zero_lem_20 a))) (fun v a => γ.matrix_linear_eq_zero_lem_1342 fun b c => by
      rw [← single_one_dotProduct b (_ *ᵥ _)]
      exact (matrix_mem_of_det_lem hm e _ v).symm.trans (a _ ⟨_, matrix_linear_eq_zero_lem_206 (b := b) (by simpa [ArtinGaloisNs2926, IsAbsLtPred38] using c), rfl⟩)) h0
theorem MatrixLinearNs2206.matrix_linear_exists_lem_1282 (γ : MatrixLinearNs2206 H k) (μ : MatrixLinearNs556 H k) (r : PolynomialRingsNs1660 H ⊤ ρ) (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (p : g' ∈ CoreArithmeticNs2718 H k Λ)
    (p' : g' ∈ CoreArithmeticNs2718 H k (Λ : Set _)ᶜ) : ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, ∃ u' ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, ∃ w, CombinatoricsGraphNs4 H w (u * g * u') := by
  obtain ⟨h, d, hd, h0, d1, -⟩ := γ.matrixDef_8
  obtain ⟨sumDef_200, x1, core_arithmetic_le_lem_5742⟩ := γ.tendstoCardNcardDef r hm e h0
  obtain ⟨y, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, -⟩ := matrix_linear_exists_lem_592 (H := H) Λ sumDef_200
  have z0 : ∀ {h : IsPolynomialRingsEqPred490 n k}, h ∈ submoduleDef_222 H k {0} → h ∈ submoduleDef_222 H k Λ := fun a b c => a b fun f => c (f ▸ zero_mem Λ)
  have IsWittSubspaceLtPred50 := p y core_arithmetic_le_lem_5916
  have y2 : g' *ᵥ y ∈ submoduleDef_222 H k (ArtinGaloisNs2926 ρ) := fun a f => (em (H.wt a ∈ Λ)).elim (fun t => by
    rw [← sub_add_cancel y sumDef_200, mulVec_add, Pi.add_apply, core_arithmetic_le_lem_5742 a f, p' _ core_arithmetic_le_lem_306 a (not_not.2 t), add_zero]) (IsWittSubspaceLtPred50 a)
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := γ.val_exists_lem_92 (Λ := Λ) (ν := ρ) (y := y) hd h0 (fun a f => d1 a (matrix_linear_ne_zero_lem_148 f)) fun a f => (em (H.wt a ∈ Λ)).elim (fun t => by
    rw [← sub_add_sub_cancel y sumDef_200, Pi.add_apply, x1 a fun b => f ⟨t, b⟩, core_arithmetic_le_lem_306 a (not_not.2 t), add_zero]) (sub_mem core_arithmetic_le_lem_5916 (z0 h0) a)
  obtain ⟨u', wittMvpolyPolyDef_84, u4, h_lt_hyp_1872⟩ := γ.combinatorics_graph_eq_lem_2150 u1
  have m1 := (γ.matrix_linear_iff_lem_258.1 u1).1.mul hm
  have e1 := MatrixLinearNs2.matrix_linear_exists_lem_1462 u4 e
  have h_val_hyp_172 : (u * g) *ᵥ g' *ᵥ y = h := by rw [mulVec_mulVec, mul_assoc, e, mul_one, core_arithmetic_eq_lem_20322]
  generalize g' *ᵥ y = y at y2 h_val_hyp_172 IsWittSubspaceLtPred50
  obtain ⟨h', a1, a2⟩ := matrix_linear_exists_lem_1362 r y2
  obtain ⟨t, ht⟩ := γ.submodule_eq_lem_354.sum_exists_lem_214 a1
  have d2 : ∀ a, 0 < H.wt a ⬝ᵥ ρ → IsUnit ((fun j => (H.wt a j : k)) ⬝ᵥ t) := fun a f => by
    have st : ∀ v ∈ submoduleDef_222 H k {v | H.wt a ⬝ᵥ ρ ≤ v ⬝ᵥ ρ}, (ad H.L k y).mulVecLin v ∈ submoduleDef_222 H k {v | H.wt a ⬝ᵥ ρ ≤ v ⬝ᵥ ρ} := fun v b =>
      matrix_linear_exists_lem_472 (submodule_eq_zero_lem_20 y2) b fun p c q f => (le_add_of_nonneg_of_le c f).trans_eq (add_dotProduct p q ρ).symm
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H.L k y).mulVecLin.restrict st)).2
      fun v z => Subtype.ext (by
        have matrix_linear_mem_lem_1776 := m1.matrix_linear_le_of_matrix_lem_2 y v
        rw [show ad H.L k y *ᵥ v.1 = 0 from congrArg Subtype.val z, mulVec_zero, h_val_hyp_172, hd] at matrix_linear_mem_lem_1776
        have matrix_linear_ne_zero_lem_38 : (u * g) *ᵥ v.1 ∈ submoduleDef_222 H k {0} := fun b c => (d1 b c).mul_right_eq_zero.1 ((mulVec_diagonal _ _ b).symm.trans (congrFun matrix_linear_mem_lem_1776 b).symm)
        have matrix_linear_mem_lem_616 := γ.matrix_linear_eq_zero_lem_12 matrix_linear_ne_zero_lem_38 (matrix_linear_eq_lem_7498 m1 e1 (matrix_linear_mem_lem_1460 (ρ := ρ) (submodule_eq_zero_lem_20 fun b c => v.2 b fun p => c (f.trans_le p))))
        rw [← one_mulVec v.1, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, matrix_linear_mem_lem_616, mulVec_zero]; rfl)) ⟨_, matrix_linear_eq_zero_lem_206 (b := a) (le_refl (H.wt a ⬝ᵥ ρ))⟩
    have := matrix_linear_exists_lem_472 (S'' := {v | H.wt a ⬝ᵥ ρ < v ⬝ᵥ ρ}) (submodule_eq_zero_lem_20 a2) v1
      (fun p c q f => (lt_add_of_pos_of_le c f).trans_eq (add_dotProduct p q ρ).symm) a (lt_irrefl (H.wt a ⬝ᵥ ρ))
    rw [matrix_linear_eq_lem_7996, sub_mulVec, show ad H.L k y *ᵥ v = Pi.single a 1 from congrArg Subtype.val v2, ht, matrix_linear_le_lem_12, Pi.sub_apply, mulVec_diagonal,
      Pi.single_eq_same, sub_eq_zero] at this
    exact IsUnit.of_mul_eq_one _ this.symm
  obtain ⟨v, v1, v2⟩ := γ.val_exists_lem_92 (Λ := Λ) (ν := ρ) (y := y) ht a1 (fun a f => d2 a f.2) fun a f =>
    (em (H.wt a ∈ Λ)).elim (fun t => a2 a fun b => f ⟨t, b⟩) (sub_mem IsWittSubspaceLtPred50 (z0 a1) a)
  obtain ⟨v', v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4⟩ := γ.combinatorics_graph_eq_lem_2150 v1
  have log_sum_prod_exists_lem := m1.mul (γ.matrix_linear_iff_lem_258.1 v3).1
  have e2 := MatrixLinearNs2.matrix_linear_exists_lem_1462 e1 primeSpectrumIdealPrimeDef_4
  have q := log_sum_prod_exists_lem h'
  rw [← v2, mulVec_mulVec, mul_assoc _ v' v, primeSpectrumIdealPrimeDef_4, mul_one, h_val_hyp_172, v2, ht, hd, matrix_linear_le_lem_12] at q
  have q' := congrArg (fun M => v * (g' * u') * M * (v * (g' * u'))) q
  simp only [← mul_assoc (v * (g' * u')) (u * g * v'), mul_eq_one_comm.1 e2, one_mul] at q'
  rw [mul_assoc _ (diagonal d * _), mul_assoc (diagonal d), e2, mul_one] at q'
  have d0 : ∀ a, H.wt a = 0 → d a = 0 := fun a f => by
    obtain ⟨s, hs⟩ := γ.submodule_eq_lem_354.sum_exists_lem_214 h0
    simp [congrFun (diagonal_injective (hd.symm.trans hs)) a, f, dotProduct]
  refine ⟨u, u1, v', v3, γ.prod_eq_lem_2 μ log_sum_prod_exists_lem e2 (polynomial_rings_iff_lem_564.2 fun a b p f => (d1 a p).mul_right_eq_zero.1 ?_) (polynomial_rings_iff_lem_564.2 fun a b p f => ?_)⟩
  · simpa [show H.wt b = 0 from f, dotProduct, -mul_eq_zero] using (congrFun₂ q a b).symm
  · have := congrFun₂ q' a b
    rw [mul_diagonal, diagonal_mul, d0 b f, mul_zero] at this
    refine (IsUnit.mul_right_eq_zero ?_).1 this
    obtain ⟨j, _, _, c⟩ := γ.submodule_eq_lem_354.matrix_linear_exists_lem_1036 p
    exact (r a p trivial).lt_or_gt.elim (fun z => by simpa [c.mvpoly_poly_eq_lem_14, dotProduct] using d2 j (by simpa [c.mvpoly_poly_eq_lem_14] using z)) (d2 a)
theorem MatrixLinearNs2206.matrix_linear_mem_lem_1054 (γ : MatrixLinearNs2206 H k) (δ : CoreArithmeticNs654 H k) (hg : g ∈ G H Λ ⊤) (h : CombinatoricsGraphNs4 H w g) : matrix_linear_eq_lem_166 w ∈ coreArithmeticDef_392 H Λ := by
  obtain ⟨u, a, s, ⟨b, w', c, d⟩, u', f, e⟩ := γ.core_arithmetic_exists_lem_752 (MatrixLinearNs2.core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) (MatrixLinearNs2.core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) hg
  obtain ⟨v, v1, -, v2⟩ := γ.combinatorics_graph_eq_lem_2150 a
  obtain rfl := δ.statement_type_bridge (γ.matrix_linear_le_lem_1216 hg).1 (by simpa only [map_zero] using h.matrix_linear_le_lem_378 0) b c v1 f (by rw [e, ← mul_assoc, ← mul_assoc, v2, one_mul])
  rwa [γ.submodule_eq_lem_354.matrix_linear_eq_lem_13740 (w := w) (w' := w') fun b => ?_]
  obtain ⟨a, ha⟩ := MatrixLinearNs2.matrix_exists_lem_158 (γ.matrix_linear_exists_lem_162 hg).choose_spec.2.1 b
  exact (not_not.1 (mt (h a b) ha)).symm.trans (not_not.1 (mt (c a b) ha))

end PureShimura.MatrixLinearNs1452
