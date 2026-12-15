import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLe206
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
variable {K : Type} [Field K] {S S' S'' : Set ℤ} {h y v : IsPolynomialRingsEqPred490 n K}

variable (H h) in
def PolynomialRingsNs1928 (S : Set ℤ) : Submodule K (IsPolynomialRingsEqPred490 n K) := .span K {v | ∃ j ∈ S, ad H.L K h *ᵥ v = (j : K) • v}
theorem matrix_linear_eq_lem_6814 {j} (a : j ∈ S) (b : ad H.L K h *ᵥ v = (j : K) • v) : v ∈ PolynomialRingsNs1928 H h S := Submodule.subset_span ⟨j, a, b⟩
theorem card_norm_le_of_coeff_lem {W : Submodule K (IsPolynomialRingsEqPred490 n K)} (e : ∀ j ∈ S, ∀ v, ad H.L K h *ᵥ v = (j : K) • v → v ∈ W) : PolynomialRingsNs1928 H h S ≤ W :=
  Submodule.span_le.2 fun v ⟨j, a, b⟩ => e j a v b
theorem coeff_eq_lem_284 (e : S ⊆ S') : PolynomialRingsNs1928 H h S ≤ PolynomialRingsNs1928 H h S' := Submodule.span_mono fun _ ⟨j, a, b⟩ => ⟨j, e a, b⟩
theorem matrix_linear_mem_of_submodule_lem_36 {M : Type} [AddCommGroup M] [Module K M] (f : IsPolynomialRingsEqPred490 n K →ₗ[K] IsPolynomialRingsEqPred490 n K →ₗ[K] M) {W : Submodule K M}
    (e : ∀ i ∈ S, ∀ j ∈ S', ∀ y v, ad H.L K h *ᵥ y = (i : K) • y → ad H.L K h *ᵥ v = (j : K) • v → f y v ∈ W)
    (hy : y ∈ PolynomialRingsNs1928 H h S) (core_arithmetic_eq_lem_15176 : v ∈ PolynomialRingsNs1928 H h S') : f y v ∈ W :=
  card_norm_le_of_coeff_lem (W := W.comap (f.flip v)) (fun i a y b => card_norm_le_of_coeff_lem (W := W.comap (f y)) (fun j c v d => e i a j c y v b d) core_arithmetic_eq_lem_15176) hy
theorem witt_subspace_eq_lem_222 (e : ∀ i ∈ S, ∀ j ∈ S', i + j ∈ S'') (hy : y ∈ PolynomialRingsNs1928 H h S) (core_arithmetic_eq_lem_15176 : v ∈ PolynomialRingsNs1928 H h S') : ad H.L K y *ᵥ v ∈ PolynomialRingsNs1928 H h S'' :=
  matrix_linear_mem_of_submodule_lem_36 (mulVecBilin K K ∘ₗ matrixDef_478 H.L K) (fun i a j b y v c d => matrix_linear_eq_lem_6814 (e i a j b) (by
    have := congrArg (· *ᵥ v) (matrix_linear_eq_lem_4996 (L := H.L) h y)
    simp only [c, matrix_linear_eq_zero_lem_1314, smul_mulVec, sub_mulVec, ← mulVec_mulVec, d, mulVec_smul] at this
    show ad H.L K h *ᵥ ad H.L K y *ᵥ v = _ • ad H.L K y *ᵥ v
    rw [Int.cast_add, add_smul, this, sub_add_cancel])) hy core_arithmetic_eq_lem_15176
variable [CharZero K]
theorem matrix_linear_eq_zero_lem_48 (e : ∀ i ∈ S, ∀ j ∈ S', i + j ≠ 0) (hy : y ∈ PolynomialRingsNs1928 H h S) (core_arithmetic_eq_lem_15176 : v ∈ PolynomialRingsNs1928 H h S') : y ⬝ᵥ matrix_linear_mem_lem_2370 H.L K *ᵥ v = 0 :=
  (toLinearMap₂'_apply' _ y v).symm.trans (matrix_linear_mem_of_submodule_lem_36 (toLinearMap₂' K (matrix_linear_mem_lem_2370 H.L K)) (W := ⊥) (fun i a j b y v c d => by
    have := matrix_eq_lem_1636 (L := H.L) h y v
    rw [c, d, mulVec_smul, smul_dotProduct, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul, ← Int.cast_add] at this
    exact (toLinearMap₂'_apply' _ y v).trans ((smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 (e i a j b)))) hy core_arithmetic_eq_lem_15176)
theorem matrix_linear_le_lem_1870 : ∃ N : ℕ, ∀ S, PolynomialRingsNs1928 H h S ≤ PolynomialRingsNs1928 H h (S ∩ Set.Ioo (-N) N) := by
  obtain ⟨N, hN⟩ := (((Module.End.finite_hasEigenvalue (toLin' (ad H.L K h))).preimage (Int.cast_injective (α := K)).injOn).image Int.natAbs).bddAbove
  refine ⟨N + 1, fun S => card_norm_le_of_coeff_lem fun j a v b => (em (v = 0)).elim (fun e => e ▸ zero_mem _) fun e => ?_⟩
  have := hN ⟨j, Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 b, e⟩, rfl⟩
  exact matrix_linear_eq_lem_6814 ⟨a, by push_cast; omega, by push_cast; omega⟩ b
theorem MatrixLinearNs2206.witt_subspace_exists_lem_2 (γ : MatrixLinearNs2206 H K) (t : ∀ v, v ∈ PolynomialRingsNs1928 H h Set.univ) :
    ∃ k ∈ G H ⊤ (⊤ : Subring K), ∃ ν, ad H.L K (k *ᵥ h) = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : K) := by
  obtain ⟨N, hN⟩ := matrix_linear_le_lem_1870 (H := H) (h := h)
  have lo : ∀ v, v ∈ PolynomialRingsNs1928 H h (Set.Ici (-N)) := fun v => coeff_eq_lem_284 (fun _ a => a.2.1.le) (hN _ (t v))
  have hi : ∀ j : ℤ, N ≤ j → ∀ v ∈ PolynomialRingsNs1928 H h (Set.Ici j), v = 0 := fun j a v b =>
    card_norm_le_of_coeff_lem (W := ⊥) (fun _ c _ _ => (c.2.2.not_ge (a.trans c.1)).elim) (hN _ b)
  have up : ∀ {z j v}, z ∈ PolynomialRingsNs1928 H h (Set.Ici 1) → v ∈ PolynomialRingsNs1928 H h (Set.Ici j) → ad H.L K z *ᵥ v ∈ PolynomialRingsNs1928 H h (Set.Ici (j + 1)) :=
    witt_subspace_eq_lem_222 fun i a e b => by rw [Set.mem_Ici] at *; omega
  have matrixLinearDef_216 : ∀ z ∈ PolynomialRingsNs1928 H h (Set.Ici 1), IsNilpotent (ad H.L K z) := fun z a => ⟨N + N, Matrix.ext_of_mulVec_single fun b => by
    have : ∀ m : ℕ, ad H.L K z ^ m *ᵥ Pi.single b 1 ∈ PolynomialRingsNs1928 H h (Set.Ici (-N + m)) := fun m => by
      induction m with
      | zero => simpa using lo _
      | succ m ih => rw [pow_succ', ← mulVec_mulVec, Nat.cast_succ, ← add_assoc]; exact up a ih
    rw [zero_mulVec]; exact hi _ (by push_cast; omega) _ (this _)⟩
  have sp : ∀ (j : ℤ) v, ∃ p ∈ PolynomialRingsNs1928 H h (Set.Ici j), ∃ q ∈ PolynomialRingsNs1928 H h (Set.Iio j), p + q = v := fun j v => Submodule.mem_sup.1
    (card_norm_le_of_coeff_lem (fun i _ v b => (le_or_gt j i).elim (fun c => Submodule.mem_sup_left (matrix_linear_eq_lem_6814 (S := Set.Ici j) c b))
      fun c => Submodule.mem_sup_right (matrix_linear_eq_lem_6814 (S := Set.Iio j) c b)) (t v))
  have st : ∀ (j : ℤ), ∀ v ∈ PolynomialRingsNs1928 H h (Set.Ici j), ad H.L K h *ᵥ v - (j : K) • v ∈ PolynomialRingsNs1928 H h (Set.Ici (j + 1)) := fun j v a => by
    have := card_norm_le_of_coeff_lem (W := (PolynomialRingsNs1928 H h (Set.Ici (j + 1))).comap (ad H.L K h - (j : K) • 1).mulVecLin) (fun i b v c => by
      rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, c, ← sub_smul]
      exact (eq_or_lt_of_le (Set.mem_Ici.1 b)).elim (fun e => by simp [e]) fun e =>
        Submodule.smul_mem _ _ (matrix_linear_eq_lem_6814 (Set.mem_Ici.2 (Int.add_one_le_of_lt e)) c)) a
    rwa [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec] at this
  obtain ⟨h0, d, hd, c0, d1, -⟩ := γ.matrixDef_8
  have r := MatrixLinearNs2.core_arithmetic_eq_lem_14434 (Λ := ⊤) γ.submodule_eq_lem_354
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := γ.matrix_linear_exists_of_submodule_lem_32 r matrixLinearDef_216 (P := PolynomialRingsNs1928 H h (Set.Ici 0)) (fun v a => by
    obtain ⟨p, p1, q, witt_subspace_eq_lem_336, rfl⟩ := sp 0 v
    rwa [mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.matrix_linear_mem_lem_2370) (a₁ := q) (a₂ := 0) (funext fun b => by
      obtain ⟨s, s1, z, matrix_linear_mem_lem_1776, e⟩ := sp 1 (Pi.single b 1)
      have := a s s1
      rw [mulVec_add, dotProduct_add, matrix_linear_eq_zero_lem_48 (fun i c j f => by have : 1 ≤ i := c; have : 0 ≤ j := f; omega) s1 p1, zero_add] at this
      rw [mulVec_zero, ← single_one_dotProduct b (_ *ᵥ _), ← e, add_dotProduct, this,
        matrix_linear_eq_zero_lem_48 (fun i c j f => by have : i < 1 := c; have : j < 0 := f; omega) matrix_linear_mem_lem_1776 witt_subspace_eq_lem_336, zero_add, Pi.zero_apply]), add_zero]) c0
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := γ.val_exists_lem_92 (Λ := ⊤) (ν := 1) hd c0 (fun a f => d1 a (matrix_linear_ne_zero_lem_148 f)) fun a f => core_arithmetic_le_lem_1694 a fun b => f ⟨trivial, b⟩
  obtain ⟨u', -, wittMvpolyPolyDef_84, u4⟩ := γ.combinatorics_graph_eq_lem_2150 u1
  have m := (γ.matrix_linear_iff_lem_258.1 u1).1
  have tensorKronecker : ∀ v, ad H.L K y *ᵥ v = 0 → u *ᵥ v ∈ submoduleDef_222 H K {0} := fun v a b c => (d1 b c).mul_right_eq_zero.1 (by
    rw [← mulVec_diagonal, ← hd, ← core_arithmetic_eq_lem_20322, ← m.matrix_linear_le_of_matrix_lem_2, a, mulVec_zero, Pi.zero_apply])
  have s1 : ∀ v ∈ PolynomialRingsNs1928 H h (Set.Ici 1), (ad H.L K y).mulVecLin v ∈ PolynomialRingsNs1928 H h (Set.Ici 1) := fun v =>
    witt_subspace_eq_lem_222 (fun i a e b => by rw [Set.mem_Ici] at *; omega) y2
  obtain ⟨⟨z, matrix_linear_mem_lem_1776⟩, matrix_linear_ne_zero_lem_38⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H.L K y).mulVecLin.restrict s1)).2
    fun v a => Subtype.ext (by
      rw [← one_mulVec v.1, ← u4, ← mulVec_mulVec, γ.matrix_linear_eq_zero_lem_12 (tensorKronecker v.1 (congrArg Subtype.val a)) (matrix_linear_eq_lem_7498 m wittMvpolyPolyDef_84 (matrixLinearDef_216 _ v.2)), mulVec_zero]; rfl))
    ⟨ad H.L K y *ᵥ h, by rw [matrix_eq_lem_1910]; simpa using st 0 y y2⟩
  have c1 := tensorKronecker (h - z) (by rw [mulVec_sub, sub_eq_zero]; exact (congrArg Subtype.val matrix_linear_ne_zero_lem_38).symm)
  obtain ⟨s, hs⟩ := γ.submodule_eq_lem_354.sum_exists_lem_214 c1
  have q : ∀ (i : ℕ) (j : ℤ), N ≤ j + i → ∀ v ∈ PolynomialRingsNs1928 H h (Set.Ici j), ∀ a, (u *ᵥ v) a ≠ 0 → ∃ e : ℤ, j ≤ e ∧ (fun k => (H.wt a k : K)) ⬝ᵥ s = e := fun i => by
    induction i with
    | zero => exact fun j a v b c e => (e (by simp [hi j (by simpa using a) v b])).elim
    | succ i ih =>
      refine fun j a v b c e => (em _).elim (fun f => ⟨j, le_rfl, f⟩) fun f =>
        (ih (j + 1) (by push_cast at a; omega) _ (sub_mem (st j v b) (up matrix_linear_mem_lem_1776 b)) c ?_).imp fun _ p => ⟨by omega, p.2⟩
      rw [sub_right_comm, ← sub_mulVec, ← matrix_linear_eq_lem_7996, mulVec_sub, m.matrix_linear_le_of_matrix_lem_2, hs, matrix_linear_le_lem_12, mulVec_smul, Pi.sub_apply, mulVec_diagonal, Pi.smul_apply,
        smul_eq_mul, ← sub_mul]
      exact mul_ne_zero (sub_ne_zero.2 f) e
  choose b hb using γ.submodule_eq_lem_354.base.1
  choose ν _ hν using fun k => q (N + N) (-N) (by push_cast; omega) _ (lo (u' *ᵥ Pi.single (b k) 1)) (b k) (by simp [mulVec_mulVec, wittMvpolyPolyDef_84, -mulVec_single])
  have e : ∀ a, (fun k => (H.wt a k : K)) ⬝ᵥ s = (H.wt a ⬝ᵥ ν : ℤ) := fun a => by simp [dotProduct, ← hν, hb, Pi.single_apply]
  simp only [matrix_linear_le_lem_12, e] at hs q
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := γ.val_exists_lem_92 (Λ := ⊤) (ν := ν) (y := u *ᵥ h) hs c1 (fun a f => (Int.cast_ne_zero.2 f.2.ne').isUnit) fun a f => by
    rw [← mulVec_sub, sub_sub_cancel]
    exact by_contra fun p => let ⟨_, p1, p2⟩ := q N 1 (by omega) z matrix_linear_mem_lem_1776 a p; f ⟨trivial, p1.trans_eq (Int.cast_injective p2).symm⟩
  exact ⟨_, mul_mem (matrix_linear_le_lem_2096 abelianHeightsDef_260) (matrix_linear_le_lem_2096 u1), ν, by rw [← mulVec_mulVec, complexAnalyticDef_38, hs]⟩
theorem matrix_linear_eq_lem_4906 : IsMatrixLinearExistsPred628 := fun n l H σ => ⟨1, one_pos, fun _ K _ _ h t => by
  obtain ⟨c, -, -, hc⟩ := σ.convexMeasureDef_464
  have γ := hc c le_rfl K (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  rw [matrix_linear_eq_lem_10742 γ.two]
  exact γ.witt_subspace_exists_lem_2 fun v => (iSup_le fun j v a => matrix_linear_eq_lem_6814 (Set.mem_univ j) (Module.End.mem_eigenspace_iff.1 a) : _ ≤ PolynomialRingsNs1928 H h _)
    (t.ge Submodule.mem_top)⟩

end PureShimura.MatrixLinearNs1452
