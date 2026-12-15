import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticNs742
import Proofs.MatrixLinear.CoreArithmeticNs3436SumMem666

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270.CoreArithmeticNs3436
open Matrix BinaryPolynomial
open MatrixLinearNs2372 (AbelianHeightsNs14 artinGaloisDef_1040 PolynomialRingsNs660)
variable {g l : ℕ} [Fact l.Prime]

theorem core_arithmetic_mem_lem_776 {G : Set (AbelianHeightsNs14 g ℚ_[l])} (h : ∀ x ∈ G, matrix_linear_le_lem_12 x = -x) {x : AbelianHeightsNs14 g ℚ_[l]} (m : x ∈ AlgClosureLoc6 G) : matrix_linear_le_lem_12 x ∈ AlgClosureLoc6 G := by
  obtain ⟨⟨x', n⟩, s, p⟩ := m
  have a : ∀ x ∈ Algebra.adjoin ℚ_[l] G, matrix_linear_le_lem_12 x ∈ Algebra.adjoin ℚ_[l] G := fun x m => by
    obtain ⟨y, a, b⟩ := submodule_iff_lem_146 (Q := J (Fin g) ℚ_[l])
      (fun x m => ⟨-x, neg_mem (Algebra.subset_adjoin m), by rw [core_arithmetic_eq_lem_18068, h x m]⟩) m
    rwa [finrank_lt_lem_72 b]
  have k : ∀ {a b : AbelianHeightsNs14 g ℚ_[l]}, (∀ z ∈ G, a * z * b ∈ G) → ∀ z ∈ G, matrix_linear_le_lem_12 b * z * matrix_linear_le_lem_12 a ∈ G := fun e z m => by
    have := h _ (e z m)
    rw [zmod_eq_lem_358, zmod_eq_lem_358, h z m, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    rw [this]; exact e z m
  refine ⟨⟨matrix_linear_le_lem_12 x', a _ n.m, a _ n.m', by rw [← zmod_eq_lem_358, n.symm.i, polynomial_rings_lt_lem_178],
    fun z m => ⟨k (fun z m => (n.g z m).2) z m, k (fun z m => (n.g z m).1) z m⟩⟩, s, fun j => ?_⟩
  have e : ∀ j : ℕ, matrix_linear_le_lem_12 x ^ j = matrix_linear_le_lem_12 (x ^ j) := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, polynomial_rings_lt_lem_178]
    | succ j ih => rw [pow_succ, ih, pow_succ', zmod_eq_lem_358]
  rw [IsSchemesCurvesNeZeroPred10, e, matrix_linear_le_lem_12, ← smul_mul_assoc, ← mul_smul_comm]
  exact matrix_linear_iff_lem_1086 (p j)
theorem core_arithmetic_exists_of_matrix_inj_lem {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Matrix ι ι ℚ_[l] →ₐ[ℚ_[l]] Matrix κ κ ℚ_[l]) (i : Function.Injective Ψ) {G : Set (Matrix ι ι ℚ_[l])}
    {x : Matrix κ κ ℚ_[l]} (m : x ∈ AlgClosureLoc6 (Ψ '' G)) : ∃ a ∈ AlgClosureLoc6 G, Ψ a = x := by
  obtain ⟨⟨x', m, m', e, n⟩, p⟩ := m
  rw [← AlgHom.map_adjoin, Subalgebra.mem_map] at m m'
  obtain ⟨a, m, rfl⟩ := m
  obtain ⟨a', m', rfl⟩ := m'
  refine ⟨a, ⟨⟨a', m, m', i (by rw [map_mul, map_one, e]), fun z c => ?_⟩, matrix_linear_prop_of_matrix_prime_lem Ψ i p⟩, rfl⟩
  simpa only [← map_mul, i.mem_set_image] using n _ ⟨z, c, rfl⟩

theorem card_eq_lem_286 (l1 : MatrixLinearNs2372.coefficientNorm) (val_fld_3346 : F.PolynomialRingsNs1912) (abelianHeightsDef_526 : IsMatrixLinearMemPred40) (r1 : IsMatrixLinearEqPred1190) : IsCardExistsPred140 := fun D g =>
  ⟨(Fintype.card (artinGaloisDef_1040 g)).factorial, fun y U ρ τ i u M M0 => by
  obtain ⟨_, z⟩ := r1 D g
  replace z := z y U ρ τ i u
  have b := u.re.2.2.2.1
  obtain ⟨N, MatrixLinearNs996, o⟩ := core_arithmetic_lt_lem_330 u.re.1.1.2.1 ((val_fld_3346 D U y).2 u.re.1).2.1 (fun x h => (b x h).2) u.im.1 u.im.2.2
  have m0 := (Fintype.card (artinGaloisDef_1040 g)).factorial_pos
  generalize (Fintype.card (artinGaloisDef_1040 g)).factorial = m at m0 o
  replace o : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Submonoid.closure (PolynomialRingsNs1066 U ρ i m l), (N : ℚ_[l]) • x ∈ matrixPrimeDef_6 l :=
    fun l _ => o _ (PadicInt.subring l)
  have L : ∀ l : ℕ, ∃ s : ℕ, ∀ [Fact l.Prime], ∀ x ∈ Submonoid.closure (PolynomialRingsNs1066 U ρ i m l ∪ AlgClosureLoc6 (PolynomialRingsNs1066 U ρ i m l)), IsSchemesCurvesNeZeroPred10 s x := fun l => by
    by_cases p : l.Prime
    swap
    · exact ⟨0, @fun h => (p h.1).elim⟩
    haveI := Fact.mk p
    obtain ⟨Λ, _, ε, e⟩ := MatrixMatrixStruct (Algebra.adjoin ℚ_[l] (PolynomialRingsNs1066 U ρ i m l))
    obtain ⟨_, _, d⟩ := z.dA
    obtain ⟨s, c, c1, c2⟩ := Nat.exists_eq_pow_mul_and_not_dvd MatrixLinearNs996.ne' l p.ne_one
    have c0 : c ≠ 0 := fun e => c1 (e ▸ dvd_zero l)
    obtain ⟨s, h⟩ := ArtinGaloisNs1516.prod_eq_lem_2 ⟨e, by rw [z.subsetLogPrice m l m0]; exact ⟨_, _, d.complexAnalyticDef_134⟩, s, fun x h => by
      have := core_arithmetic_eq_lem_11990 (prime_exists_lem_52 c1) (o l x h)
      rwa [c2, mul_comm, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 c0), Nat.cast_pow,
        ← _root_.zpow_natCast] at this⟩
    exact ⟨s, @fun _ => h⟩
  choose s hs using L
  obtain ⟨B, B', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := matrixDef_52 (fun l _ => Submonoid.closure (PolynomialRingsNs1066 U ρ i m l ∪ {x ∈ AlgClosureLoc6 (PolynomialRingsNs1066 U ρ i m l) | l ∣ M}))
    (N := (∏ l ∈ M.divisors, l ^ s l) * N)
    (Nat.mul_pos (Finset.prod_pos fun l h => pow_pos (Nat.pos_of_mem_divisors h) _) MatrixLinearNs996) fun l _ x h => by
      by_cases d : l ∣ M
      · obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem (fun l => l ^ s l) (Nat.mem_divisors.2 ⟨d, M0.ne'⟩)).mul_right N
        rw [e, mul_comm, Nat.cast_mul, mul_smul, Nat.cast_pow, ← _root_.zpow_natCast]
        exact core_arithmetic_eq_lem_11990 (natCast_mem _ c) (hs l x (Submonoid.closure_mono (Set.union_subset_union_right _ fun _ => And.left) h))
      rw [Nat.cast_mul, mul_smul]
      exact core_arithmetic_eq_lem_11990 (natCast_mem _ _) (o l x (Submonoid.closure_mono (Set.union_subset subset_rfl fun _ a => (d a.2).elim) h))
  obtain ⟨E, e⟩ := card_mem_lem_36 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  have c := (l1 g).1 τ u.re.2.1
  have p : CoreArithmeticInjNs2 y U ρ i (J (Fin g) ℚ) (MatrixLinearNs2372.artinGaloisDef_132 τ) := ⟨u.re.1, u.re.2.2.1, fun x h => ⟨(b x h).1, u.im.2.2 x h, (b x h).2⟩,
    ⟨u.im.1, u.im.2.1⟩, ⟨c.1, by rw [matrix_eq_lem_1980]; exact c.2.2.1, fun x h => (abelianHeightsDef_526 D g U ρ y τ u.re x h).2⟩, u.un, u.artinGaloisDef_132⟩
  obtain ⟨τ', -, u'⟩ := p.matrix_linear_exists_of_matrix_lem_28 E
  have q : ∀ (l : ℕ) [Fact l.Prime], PolynomialRingsNs1066 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) (E.Ψ ℚ i) m l = E.Ψ ℚ_[l] '' PolynomialRingsNs1066 U ρ i m l :=
    fun l _ => matrix_linear_eq_of_matrix_lem_98 (E.Ψ ℚ) (E.Ψ ℚ_[l]) (E.map _) m (PadicInt.subring l)
  have sp : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ PolynomialRingsNs1066 U ρ i m l, matrix_linear_le_lem_12 x = -x := fun l _ x h =>
    matrix_linear_iff_lem_166.1 (matrix_linear_mem_lem_220 u.im.2.1 (fun x h => (b x h).1) m (PadicInt.subring l) x h)
  refine ⟨_, τ', _, ⟨u', m0, fun l _ x h => ?_, fun l _ d x h => ?_⟩, fun r c => ⟨c.1, fun A h k t n => ?_⟩⟩
  · rw [q] at h
    obtain ⟨x, h, rfl⟩ := h
    have := matrix_linear_mem_lem_616 l x (Submonoid.subset_closure (.inl h))
    exact e _ _ x this (by rw [← matrix_linear_le_lem_12, sp l x h, mul_neg, neg_mul]; exact neg_mem this)
  · rw [q] at h
    obtain ⟨x, a, rfl⟩ := core_arithmetic_exists_of_matrix_inj_lem _ (E.inj _) h
    exact e _ _ x (matrix_linear_mem_lem_616 l x (Submonoid.subset_closure (.inr ⟨a, d⟩)))
      (matrix_linear_mem_lem_616 l _ (Submonoid.subset_closure (.inr ⟨core_arithmetic_mem_lem_776 (sp l) a, d⟩)))
  obtain ⟨A, a, rfl⟩ : ∃ a ∈ Algebra.adjoin ℚ (ρ '' U), E.Ψ ℚ a = A := by
    rw [← Subalgebra.mem_map, AlgHom.map_adjoin, Set.image_image]; exact h
  exact c.2 A a (fun x a => E.inj ℚ (by rw [map_mul, map_mul]; exact k x a)) t
    (AlgHom.spectrum_apply_subset (E.Ψ ℂ) (injDef_100 ℂ A) (by rw [← E.map]; exact n))⟩

end PureShimura.MatrixLinearNs1270.CoreArithmeticNs3436
