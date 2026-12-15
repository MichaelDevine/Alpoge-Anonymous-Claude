import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticStruct232
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix74

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix

variable {g n : ℕ} {σ τ : RingAut ℂ} {u v : AddMonoid.End (CoreArithmeticStruct232 g)} {F G H : V (Fin g) → ℂ}
  {a a' a'' : PolynomialRingsStruct384 (Fin g)}

private theorem ConvexMeasureNs1152.right (h : ConvexMeasureNs1152 (v * u) n a a'') (k : ConvexMeasureNs1152 u n a a') : ConvexMeasureNs1152 v n a' a'' :=
  (congrArg v k).symm.trans h

private theorem ConvexMeasureNs1152.computable_eq_lem_36 (h : ConvexMeasureNs1152 v n a a') (one : u * v = 1) : ConvexMeasureNs1152 u n a' a :=
  ConvexMeasureNs1152.right (one ▸ rfl) h

private theorem CoreArithmeticNs3616.mul (h : CoreArithmeticNs3616 τ v G H) (k : CoreArithmeticNs3616 σ u F G) : CoreArithmeticNs3616 (τ * σ) (v * u) F H := by
  intro n n₀ a a'' ha p
  obtain ⟨a', q⟩ := core_arithmetic_exists_lem_716 u (mul_ne_zero two_ne_zero n₀) a
  rw [RingAut.mul_apply, k n n₀ a a' ha q, h n n₀ a' a'' (q.core_arithmetic_mem_lem_24 (by positivity) ha) (p.right q)]

private theorem CoreArithmeticNs3616.core_arithmetic_eq_lem_90 (h : CoreArithmeticNs3616 σ u F G) (one : u * v = 1) : CoreArithmeticNs3616 σ⁻¹ v G F := fun n n₀ a a' ha p => by
  rw [← h n n₀ a' a (p.core_arithmetic_mem_lem_24 (by positivity) ha) (p.computable_eq_lem_36 one)]
  exact σ.symm_apply_apply _

private theorem CoreArithmeticNs2016.mul (h : CoreArithmeticNs2016 τ v) (k : CoreArithmeticNs2016 σ u) : CoreArithmeticNs2016 (τ * σ) (v * u) := by
  intro n n₀ a a'' b b'' ha hb p p'
  obtain ⟨a', q⟩ := core_arithmetic_exists_lem_716 u (mul_ne_zero two_ne_zero n₀) a
  obtain ⟨b', q'⟩ := core_arithmetic_exists_lem_716 u (mul_ne_zero two_ne_zero n₀) b
  rw [RingAut.mul_apply, k n n₀ a a' b b' ha hb q q', h n n₀ a' a'' b' b'' (q.core_arithmetic_mem_lem_24 (by positivity) ha)
    (q'.core_arithmetic_mem_lem_24 (by positivity) hb) (p.right q) (p'.right q')]

private theorem CoreArithmeticNs2016.core_arithmetic_eq_lem_90 (h : CoreArithmeticNs2016 σ u) (one : u * v = 1) : CoreArithmeticNs2016 σ⁻¹ v := by
  intro n n₀ a a' b b' ha hb p p'
  rw [← h n n₀ a' a b' b (p.core_arithmetic_mem_lem_24 (by positivity) ha) (p'.core_arithmetic_mem_lem_24 (by positivity) hb) (p.computable_eq_lem_36 one) (p'.computable_eq_lem_36 one)]
  exact σ.symm_apply_apply _

theorem CoreArithmeticNs2016.inj_exists_lem_2 (h : CoreArithmeticNs2016 σ u) : ∃ v, u * v = 1 ∧ v * u = 1 := by
  have inj : Function.Injective u := (injective_iff_map_eq_zero u).2 fun y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    have m₀ := mul_ne_zero two_ne_zero n₀
    obtain ⟨a', p⟩ := core_arithmetic_exists_lem_716 u m₀ a
    have k : ∀ x : PolynomialRingsStruct384 (Fin g), (2 * n) • (((2 * n : ℕ) : ℚ)⁻¹ • x : PolynomialRingsStruct384 (Fin g)) = x := fun x => by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
    have mem : a' ∈ MatrixLinearNs2444 _ := by
      rw [← QuotientAddGroup.eq_zero_iff, ← k a', QuotientAddGroup.mk_nsmul, ← show _ = _ from p, ← map_nsmul,
        ← QuotientAddGroup.mk_nsmul, k, hy]
    have int : ∀ b ∈ MatrixLinearNs2444 _, IsMatrixSumEqPred2 a b ∈ AddSubgroup.zmultiples 1 := fun b hb => by
      obtain ⟨b', q⟩ := core_arithmetic_exists_lem_716 u m₀ b
      obtain ⟨s, -, hs, -⟩ := CoreArithmeticNs2794.core_arithmetic_eq_lem_23332 mem (one_smul ℕ b' ▸ q.core_arithmetic_mem_lem_24 m₀ (nsmul_mem hb 1))
      have e := h n n₀ a a' b b' hn (nsmul_mem hb n) p q
      obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 (show ex ((IsMatrixSumEqPred2 a b : ℚ) + (IsMatrixSumEqPred2 a b : ℚ)) = 1 from σ.injective (by
        rw [matrix_linear_eq_lem_4958, map_mul, e, hs, ← matrix_linear_eq_lem_4958, ← two_mul, Rat.cast_intCast, sum_prod_mem_lem_78, map_one]))
      refine ⟨z, (zsmul_one z).trans (Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_))⟩
      rw [Rat.cast_intCast]
      linear_combination -hz
    have unit : ∀ i, (Pi.single i 1 : Fin g → ℚ) ∈ AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1 :=
      fun i => AddSubgroup.single_mem_pi i _ |>.2 fun _ => AddSubgroup.mem_zmultiples 1
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨fun i _ => ?_, fun i _ => ?_⟩
    · simpa [IsMatrixSumEqPred2] using int (0, Pi.single i 1) ⟨zero_mem _, unit i⟩
    · simpa [IsMatrixSumEqPred2] using int (Pi.single i 1, 0) ⟨unit i, zero_mem _⟩
  have combinatorics_graph_eq_lem_462 : Function.Surjective u := fun y => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    exact (((CoreArithmeticNs1650.CoreArithmeticNs2796.ncard_abs_eq_zero_lem_18 (g := g) n₀).1.injOn_iff_bijOn_of_mapsTo (f := u) fun y (hy : n • y = 0) =>
      show n • u y = 0 by rw [← map_nsmul, hy, map_zero]).1 inj.injOn).surjOn
        ((QuotientAddGroup.eq_zero_iff _).2 hn : n • (a : CoreArithmeticStruct232 g) = 0) |>.imp fun _ => And.right
  let e := AddEquiv.ofBijective u ⟨inj, combinatorics_graph_eq_lem_462⟩
  exact ⟨e.symm.toAddMonoidHom, AddMonoidHom.ext e.apply_symm_apply, AddMonoidHom.ext e.symm_apply_apply⟩

private theorem matrix_sum_prod_mem_lem {I : Type} (s : Finset I) (x : I → ℚ) : ex (∑ i ∈ s, x i : ℚ) = ∏ i ∈ s, ex (x i) := by
  simp only [ex, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]

private theorem core_arithmetic_prop_of_matrix_lem_94 {h : ℕ} {I : Type} [Fintype I] [DecidableEq I] [MulAction (RingAut ℂ) I]
    (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : ∀ i, MatrixLinearNs1282 (Ω i))
    (m : RingAut ℂ → I → AddMonoid.End (CoreArithmeticStruct232 g)) (one : ∀ i, m 1 i = 1)
    (mul : ∀ σ τ i, m (σ * τ) i = m σ i * m τ (σ⁻¹ • i)) (pair : ∀ σ i, CoreArithmeticNs2016 σ (m σ i))
    {F : I → V (Fin g) → ℂ} (F₀ : ∀ i, F i ≠ 0) (form : ∀ i, MatrixLinearNs1424 (Ω i) (MatrixLinearNs2444 _) (2 ^ 2) (F i))
    (conj : ∀ σ i, ∃ G, MatrixLinearNs1424 (Ω i) (MatrixLinearNs2444 _) (2 ^ 2) G ∧ CoreArithmeticNs3616 σ (m σ i) (F (σ⁻¹ • i)) G) :
    ∃ Y : PolynomialRingsNs1366 h 1 ⊤,
      {y : I → CoreArithmeticStruct232 g | ∀ σ i, m σ i (y (σ⁻¹ • i)) = y i}.encard ≤ Y.finrank_abs_zmod_ne_zero_lem.encard := by
  obtain ⟨Q, hQ⟩ := matrix_linear_eq_lem_11920 ε
  obtain ⟨A, hA⟩ : ∃ A : RingAut ℂ → AddMonoid.End (CoreArithmeticStruct232 h), ∀ σ y i, Q (A σ y) i = m σ i (Q y (σ⁻¹ • i)) :=
    ⟨fun σ => Q.symm.toAddMonoidHom.comp ((AddMonoidHom.pi fun i => (m σ i).comp
      (Pi.evalAddMonoidHom (fun _ => CoreArithmeticStruct232 g) (σ⁻¹ • i))).comp Q.toAddMonoidHom),
      fun σ y i => congrFun (Q.apply_symm_apply _) i⟩
  have core_arithmetic_exists_lem_1016 : ∀ {σ n a a'}, ConvexMeasureNs1152 (A σ) n a a' → ∀ i,
      ConvexMeasureNs1152 (m σ i) n (IsMvpolyPolyCoeffLePred ε (σ⁻¹ • i) a) (IsMvpolyPolyCoeffLePred ε i a') := fun {σ n a a'} p i => by
    have := hA σ ((n : ℚ)⁻¹ • a : PolynomialRingsStruct384 (Fin h)) i
    rw [show _ = _ from p, hQ, hQ] at this
    exact this.symm
  have mem : ∀ {n : ℕ} {a}, n • a ∈ MatrixLinearNs2444 (Fin h) → ∀ i, n • IsMvpolyPolyCoeffLePred ε i a ∈ MatrixLinearNs2444 (Fin g) := fun k i =>
    ⟨fun _ _ => k.1 _ trivial, fun _ _ => k.2 _ trivial⟩
  choose G hG carry using conj
  refine ⟨⟨matrixMatrixDef_74 ε Ω, MatrixLinearNs2444 _, ⟨⟨fun σ => A σ, AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩,
    fun σ τ => AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩, matrix_linear_eq_lem_10476 ε h_step_hyp_61992, one_ne_zero,
    le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_, fun σ => ⟨2, two_ne_zero, _, prod_ne_zero_lem_32 ε F₀, _,
      finrank_prod_eq_lem_10 ε form, finrank_prod_eq_lem_10 ε (hG σ), fun a => ?_⟩⟩,
    Set.encard_le_encard_of_injOn (f := Q.symm) (fun y hy σ => Q.injective (funext fun i => ?_)) Q.symm.injective.injOn⟩
  · exact (hA 1 y i).trans (by rw [one, inv_one, one_smul]; rfl)
  · refine (hA (σ * τ) y i).trans (Eq.trans ?_ (hA σ (A τ y) i).symm)
    rw [hA, mul, _root_.mul_inv_rev, mul_smul]
    rfl
  · obtain ⟨n, n₀, ha⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    obtain ⟨k, k₀, hb⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 b
    refine ⟨2 * (n * k), by positivity, fun a' b' p q => ?_⟩
    rw [sum_eq_lem_2208 ε, sum_eq_lem_2208 ε, matrix_sum_prod_mem_lem, matrix_sum_prod_mem_lem, map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => pair σ i _ (by positivity) _ _ _ _
      (mem (mul_nsmul a n k ▸ nsmul_mem ha k) _) (mem (mul_smul n k b ▸ nsmul_mem hb n) _) (core_arithmetic_exists_lem_1016 p i) (core_arithmetic_exists_lem_1016 q i)
  · obtain ⟨n, n₀, ha⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    refine ⟨2 * n, by positivity, fun a' p => ?_⟩
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => carry σ i n n₀ _ _ (mem ha _) (core_arithmetic_exists_lem_1016 p i)
  · exact (hA σ _ i).trans (by rw [Q.apply_symm_apply, hy])

theorem core_arithmetic_eq_lem_11228 : IsNcardExistsPred26 := by
  classical
  rintro g Γ ⟨Ω₀, L, α, s₀, k₀, le, ge, pairing, conjugate⟩ index
  obtain rfl : L = MatrixLinearNs2444 _ := le.antisymm fun l hl => one_smul ℕ l ▸ ge l hl
  set X : PolynomialRingsNs1366 g 1 Γ := ⟨Ω₀, _, α, s₀, k₀, le, ge, pairing, conjugate⟩
  have := Subgroup.fintypeOfIndexNeZero index
  choose Ω u h_step_hyp_61992 pair coord using fun i : RingAut ℂ ⧸ Γ => core_arithmetic_exists_lem_388 s₀ i.out
  choose v right left using fun i => (pair i).inj_exists_lem_2
  have transport : ∀ i F, MatrixLinearNs1424 Ω₀ (MatrixLinearNs2444 _) (2 ^ 2) F →
      ∃ G, MatrixLinearNs1424 (Ω i) (MatrixLinearNs2444 _) (2 ^ 2) G ∧ CoreArithmeticNs3616 i.out (u i) F G := fun i F hF => by
    obtain ⟨c, -, rfl, -⟩ := X.sum_eq_lem_1220 two_ne_zero even_two hF
    choose G hG carry using fun b : MatrixLinearNs1568 (Fin g) (2 * 1) => coord i (polynomialRingsDef_1072 b) (PolynomialRingsNs458.polynomial_rings_ne_zero_lem_242 two_ne_zero b)
    refine ⟨∑ b, i.out (c b) • G b, (submoduleMatrixDef_4 _ _ _).sum_mem fun b _ => (submoduleMatrixDef_4 _ _ _).smul_mem _ (hG b),
      fun n n₀ a a' ha p => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (carry b n n₀ a a' ha p)
  let γ (σ : RingAut ℂ) (i : RingAut ℂ ⧸ Γ) : Γ := ⟨i.out⁻¹ * (σ * (σ⁻¹ • i).out), QuotientGroup.eq.1 (by
    rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_inv_smul, QuotientGroup.out_eq'])⟩
  have split : ∀ σ i, i.out * ((γ σ i).1 * (σ⁻¹ • i).out⁻¹) = σ := fun σ i => by simp [γ, mul_assoc]
  obtain ⟨ρ, hρ, -⟩ := X.matrix_linear_eq_lem_12966 two_ne_zero even_two
  have base : MatrixLinearNs1424 Ω₀ (MatrixLinearNs2444 _) (2 ^ 2) (wittSubspaceDef_16 Ω₀ 2 0) :=
    X.matrix_linear_prop_lem_704 even_two fun l _ => ⟨0, by simp [IsMatrixSumEqPred2]⟩
  choose F form carry using fun i => transport i _ base
  obtain ⟨Y, hY⟩ := core_arithmetic_prop_of_matrix_lem_94 (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (Finite.equivFinOfCardEq Γ.index_eq_card.symm).symm)) h_step_hyp_61992 (fun σ i => u i * (α (γ σ i) * v (σ⁻¹ • i)))
    (fun i => by rw [show γ 1 i = 1 from Subtype.ext (by simp [γ]), map_one, one_mul, inv_one, one_smul, right])
    (fun σ τ i => by
      rw [show γ (σ * τ) i = γ σ i * γ τ (σ⁻¹ • i) from Subtype.ext (by simp [γ, mul_assoc, mul_smul]), map_mul,
        mul_assoc (u i), mul_assoc (α _) (v _), ← mul_assoc (v _), left, one_mul, _root_.mul_inv_rev, mul_smul,
        mul_assoc])
    (fun σ i => (congrArg (CoreArithmeticNs2016 · _) (split σ i)).mp ((pair i).mul (CoreArithmeticNs2016.mul
      (fun _ n₀ _ _ _ _ => X.core_arithmetic_eq_lem_15688 n₀) ((pair _).core_arithmetic_eq_lem_90 (right _)))))
    (fun i z => matrix_linear_ne_zero_lem_496 s₀ two_ne_zero 0 (matrix_linear_ne_zero_lem_384 s₀ base.1 fun a => by
      obtain ⟨n, n₀, ha⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
      obtain ⟨a', p⟩ := core_arithmetic_exists_lem_716 (u i) (mul_ne_zero two_ne_zero n₀) a
      exact (map_eq_zero i.out).1 ((carry i n n₀ a a' ha p).trans (congrFun z _)))) form fun σ i =>
    (transport i _ (ρ (γ σ i) ⟨_, base⟩).2).imp fun G k => ⟨k.1, (congrArg (CoreArithmeticNs3616 · _ _ _) (split σ i)).mp
      (k.2.mul (CoreArithmeticNs3616.mul (fun _ n₀ _ _ => X.core_arithmetic_eq_lem_3816 (ρ (γ σ i) ⟨_, base⟩).2 (hρ _ _) n₀)
        ((carry _).core_arithmetic_eq_lem_90 (right _))))⟩
  refine ⟨Y, le_trans ?_ hY⟩
  refine Set.encard_le_encard_of_injOn (f := fun y i => u i y) (fun y hy σ i => congrArg (u i)
    ((congrArg (α _) (DFunLike.congr_fun (left _) y)).trans (hy _))) fun x _ y _ e => ?_
  exact (DFunLike.congr_fun (left default) x).symm.trans ((congrArg (v default) (congrFun e default)).trans
    (DFunLike.congr_fun (left default) y))

end CoreArithmeticNs2522
