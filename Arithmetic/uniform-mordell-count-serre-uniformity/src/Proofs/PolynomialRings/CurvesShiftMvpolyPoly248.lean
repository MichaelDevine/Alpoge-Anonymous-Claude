module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart48

@[expose] public section

noncomputable section
namespace Corollaries.Curves

namespace PolynomialRingsShiftNs2

open Polynomial in
def mvpolyPolyDef_248 {L J : Type} [Field L] [DecidableEq J] (j₀ : J) : MvPolynomial J L →ₐ[L] (MvPolynomial J L)[X] :=
  MvPolynomial.aeval fun j => C (MvPolynomial.X j) + if j = j₀ then X else 0

section ConvexMeasureNs2232
variable {L M J : Type} [Field L] [CharZero L] (S' : MatrixLinearDefsNs4 (MvPolynomial J L) M) (w : M → ℤ)

def IsMvpolyPolyCoeffMemPred8 (f : Polynomial (MvPolynomial J L)) (α : M → ℤ) (ρ : ℝ) : Prop :=
  ∀ i : ℕ, f.coeff i ∈ S'.V (α + i • w) ρ

theorem sum_mem_of_mvpoly_poly_lem_92 {ι : Type} (s : Finset ι) (f : ι → Polynomial (MvPolynomial J L)) {α : M → ℤ} {ρ : ℝ}
    (hf : ∀ k ∈ s, IsMvpolyPolyCoeffMemPred8 S' w (f k) α ρ) : IsMvpolyPolyCoeffMemPred8 S' w (∑ k ∈ s, f k) α ρ := fun i => by
  rw [Polynomial.finsetSum_coeff]
  exact Submodule.sum_mem _ fun k hk => hf k hk i

theorem polynomial_rings_prop_of_mvpoly_poly_lem_710 {f g : Polynomial (MvPolynomial J L)} {α β : M → ℤ} {ρ σ : ℝ}
    (hf : IsMvpolyPolyCoeffMemPred8 S' w f α ρ) (hg : IsMvpolyPolyCoeffMemPred8 S' w g β σ) : IsMvpolyPolyCoeffMemPred8 S' w (f * g) (α + β) (ρ + σ) := by
  intro i
  rw [Polynomial.coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hx' : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have key : α + x.1 • w + (β + x.2 • w) = α + β + i • w := by
    rw [← hx', add_smul]
    abel
  have := S'.mul_mem _ _ _ _ _ _ (hf x.1) (hg x.2)
  rwa [key] at this

end ConvexMeasureNs2232

section Shift
variable {L M J : Type} [Field L] [CharZero L] [DecidableEq J] (S : MatrixLinearDefsNs4 L M) (wt : J → M → ℤ)
  (S' : MatrixLinearDefsNs4 (MvPolynomial J L) M) (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) (j₀ : J)
include hS'

theorem coeff_le_lem_66 {a : L} {α : M → ℤ} {ρ : ℝ} (ha : a ∈ S.V α ρ) : MvPolynomial.C a ∈ S'.V α ρ := by
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using ha
  · exact zero_mem _

theorem mvpoly_poly_mem_lem_184 (j : J) : MvPolynomial.X j ∈ S'.V (-wt j) 0 := by
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_X]
  split_ifs with h
  · subst h
    rw [Finsupp.sum_single_index (by simp)]
    simpa using S.one_mem
  · exact zero_mem _

theorem mvpoly_poly_prop_lem_112 {a : L} {α : M → ℤ} {ρ : ℝ} (ha : a ∈ S.V α ρ) :
    IsMvpolyPolyCoeffMemPred8 S' (wt j₀) (mvpolyPolyDef_248 j₀ (MvPolynomial.C a)) α ρ := by
  intro i
  rw [mvpolyPolyDef_248, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
    Polynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using coeff_le_lem_66 S wt S' hS' ha
  · exact zero_mem _

theorem mvpoly_poly_coeff_eq_lem_148 (j : J) : IsMvpolyPolyCoeffMemPred8 S' (wt j₀) (mvpolyPolyDef_248 j₀ (MvPolynomial.X j)) (-wt j) 0 := by
  intro i
  rw [mvpolyPolyDef_248, MvPolynomial.aeval_X, Polynomial.coeff_add, Polynomial.coeff_C]
  by_cases hj : j = j₀
  · subst hj
    simp only [ite_true, Polynomial.coeff_X]
    rcases i with _ | _ | i
    · simpa using mvpoly_poly_mem_lem_184 S wt S' hS' j
    · simpa using S'.one_mem
    · simp
  · simp only [hj, ite_false, Polynomial.coeff_zero, add_zero]
    split_ifs with h
    · subst h
      simpa using mvpoly_poly_mem_lem_184 S wt S' hS' j
    · exact zero_mem _

theorem mvpoly_poly_prop_lem_334 (j : J) (k : ℕ) :
    IsMvpolyPolyCoeffMemPred8 S' (wt j₀) (mvpolyPolyDef_248 j₀ (MvPolynomial.X j ^ k)) (-(k • wt j)) 0 := by
  induction k with
  | zero =>
    intro i
    rw [pow_zero, map_one, Polynomial.coeff_one]
    split_ifs with h
    · subst h
      simpa using S'.one_mem
    · exact zero_mem _
  | succ k ih =>
    have := polynomial_rings_prop_of_mvpoly_poly_lem_710 S' (wt j₀) ih (mvpoly_poly_coeff_eq_lem_148 S wt S' hS' j₀ j)
    rw [pow_succ, map_mul]
    convert this using 1
    · rw [succ_nsmul]
      abel
    · simp

theorem mvpoly_poly_prop_lem_154 (β : J →₀ ℕ) {a : L} {α : M → ℤ} {ρ : ℝ}
    (ha : a ∈ S.V (α + β.sum fun j k => k • wt j) ρ) :
    IsMvpolyPolyCoeffMemPred8 S' (wt j₀) (mvpolyPolyDef_248 j₀ (MvPolynomial.monomial β a)) α ρ := by
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Finset J, IsMvpolyPolyCoeffMemPred8 S' (wt j₀)
      (mvpolyPolyDef_248 j₀ (∏ j ∈ s, MvPolynomial.X j ^ β j)) (-(∑ j ∈ s, β j • wt j)) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro i
      rw [Finset.prod_empty, map_one, Polynomial.coeff_one]
      split_ifs with h
      · subst h
        simpa using S'.one_mem
      · exact zero_mem _
    | insert j s hj ih =>
      have := polynomial_rings_prop_of_mvpoly_poly_lem_710 S' (wt j₀) (mvpoly_poly_prop_lem_334 S wt S' hS' j₀ j (β j)) ih
      rw [Finset.prod_insert hj, map_mul, Finset.sum_insert hj]
      convert this using 1
      · abel
      · simp
  have := polynomial_rings_prop_of_mvpoly_poly_lem_710 S' (wt j₀) (mvpoly_poly_prop_lem_112 S wt S' hS' j₀ ha) (mvpoly_poly_tot_deg_le_lem_206 β.support)
  have e1 : (α + β.sum fun j k => k • wt j) + -∑ j ∈ β.support, β j • wt j = α := by
    rw [Finsupp.sum]
    abel
  rw [e1, add_zero] at this
  rw [MvPolynomial.monomial_eq, map_mul]
  exact this

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1038 {H : MvPolynomial J L} {α : M → ℤ} {ρ : ℝ} (hH : S.Poly wt H α ρ) :
    IsMvpolyPolyCoeffMemPred8 S' (wt j₀) (mvpolyPolyDef_248 j₀ H) α ρ := by
  rw [← MvPolynomial.support_sum_monomial_coeff H, map_sum]
  exact sum_mem_of_mvpoly_poly_lem_92 S' _ _ _ fun β _ => mvpoly_poly_prop_lem_154 S wt S' hS' j₀ β (hH β)

end Shift


section Resultant
variable {L M J : Type} [Field L] [CharZero L] (S' : MatrixLinearDefsNs4 (MvPolynomial J L) M) (w : M → ℤ)

theorem sum_mem_lem_312 (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), i = n ^ 2 + 2 * ∑ i ∈ Finset.range n, i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem polynomial_rings_prop_of_sum_lem_38 (n : ℕ) :
    ∑ i : Fin (n + n), ((i : ℕ) : ℤ) = (n : ℤ) ^ 2 + 2 * ∑ i : Fin n, ((i : ℕ) : ℤ) := by
  have h := sum_mem_lem_312 n
  rw [two_mul n, ← Fin.sum_univ_eq_sum_range (fun i => i) (n + n),
    ← Fin.sum_univ_eq_sum_range (fun i => i) n] at h
  exact_mod_cast h

theorem poly_mem_of_mvpoly_lem (hD : MatrixDetSumStruct12) {f g : Polynomial (MvPolynomial J L)} (n : ℕ) {α : M → ℤ} {ρ : ℝ}
    (hf : IsMvpolyPolyCoeffMemPred8 S' w f α ρ) (hg : IsMvpolyPolyCoeffMemPred8 S' w g α ρ) :
    Polynomial.resultant f g n n ∈ S'.V ((2 * n) • α + n ^ 2 • w) (2 * n * ρ) := by
  have h := hD (MvPolynomial J L) M S' (Fin (n + n)) (Polynomial.sylvester f g n n)
    (fun i => (i : ℕ) • w)
    (fun j => α - (Fin.addCases (motive := fun _ => ℕ) (fun j₁ : Fin n => (j₁ : ℕ)) (fun j₁ : Fin n => (j₁ : ℕ)) j) • w)
    (fun _ => 0) (fun _ => ρ) ?_
  · rw [Polynomial.resultant]
    convert h using 2
    · funext m
      simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, polynomial_rings_prop_of_sum_lem_38, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      push_cast
      simp only [nsmul_eq_mul]
      push_cast
      ring
    · simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  · intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hg _
      · exact zero_mem _
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hf _
      · exact zero_mem _

end Resultant

section CoreArithmeticNs3258
variable {L J : Type} [Field L] [Fintype J] [DecidableEq J] {g : ℕ}

def mvpolyPolySumDef_8 (u : J → Fin g → L) : MvPolynomial (Fin g) L →+* MvPolynomial J L :=
  (MvPolynomial.aeval fun a => ∑ j, MvPolynomial.C (u j a) * MvPolynomial.X j :
    MvPolynomial (Fin g) L →ₐ[L] MvPolynomial J L).toRingHom

theorem polynomial_rings_eq_of_mvpoly_poly_lem_420 (u : J → Fin g → L) (v : Fin g → L) (j₀ : J) (hu : u j₀ = v)
    (H : MvPolynomial (Fin g) L) :
    (Arithmetic2.CoreArithmeticNs3454.mvpolyPolyMvpolyDef_286 v H).map (mvpolyPolySumDef_8 u) = mvpolyPolyDef_248 j₀ (mvpolyPolyDerivDef_50 u H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [Arithmetic2.CoreArithmeticNs3454.mvpolyPolyMvpolyDef_286, mvpolyPolyDerivDef_50, mvpolyPolyDef_248, mvpolyPolySumDef_8]
  | add p q hp hq =>
    rw [Arithmetic2.CoreArithmeticNs3454.mvpolyPolyMvpolyDef_286, mvpolyPolyDerivDef_50] at hp hq ⊢
    rw [map_add, Polynomial.map_add, hp, hq, map_add, map_add]
  | mul_X p a hp =>
    rw [Arithmetic2.CoreArithmeticNs3454.mvpolyPolyMvpolyDef_286, mvpolyPolyDerivDef_50] at hp ⊢
    rw [map_mul, Polynomial.map_mul, hp, map_mul, map_mul]
    congr 1
    simp [mvpolyPolyDef_248, mvpolyPolySumDef_8, mul_add, Finset.sum_add_distrib, mul_ite, Finset.sum_ite_eq', hu,
      Polynomial.C_mul]

theorem poly_eq_of_mvpoly_lem_78 (u : J → Fin g → L) (v : Fin g → L) (j₀ : J) (hu : u j₀ = v) (n : ℕ)
    (H₁ H₂ : MvPolynomial (Fin g) L) :
    mvpolyPolyDerivDef_50 u (Arithmetic2.CoreArithmeticNs3454.mvpolyPolyMvpolyDef_32 n v H₁ H₂) =
      Polynomial.resultant (mvpolyPolyDef_248 j₀ (mvpolyPolyDerivDef_50 u H₁)) (mvpolyPolyDef_248 j₀ (mvpolyPolyDerivDef_50 u H₂)) n n := by
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_420 u v j₀ hu, ← polynomial_rings_eq_of_mvpoly_poly_lem_420 u v j₀ hu, Polynomial.resultant_map_map]
  rfl

end CoreArithmeticNs3258


section ArtinGaloisNs1540
variable {L Ω σ : Type} [Field L] [CharZero L] [Field Ω] [Algebra L Ω]

omit [CharZero L] in
theorem mvpoly_poly_eq_lem_236 (H : MvPolynomial σ L) (z : σ → Ω) (w : σ → L) (t : Ω) :
    (MvPolynomial.aeval (fun a => Polynomial.C (z a) + Polynomial.C (algebraMap L Ω (w a)) * Polynomial.X)
        H).eval t = MvPolynomial.aeval (fun a => z a + t * algebraMap L Ω (w a)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hp, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    ring

theorem mvpoly_poly_eq_lem_582 (H : MvPolynomial σ L) (w : σ → L)
    (hw : ∀ s : L, MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (s * w a)) H = H)
    (z : σ → Ω) (t : Ω) :
    MvPolynomial.aeval (fun a => z a + t * algebraMap L Ω (w a)) H = MvPolynomial.aeval z H := by
  set p := MvPolynomial.aeval
    (fun a => Polynomial.C (z a) + Polynomial.C (algebraMap L Ω (w a)) * Polynomial.X) H with hp
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ s : L, (p - Polynomial.C (MvPolynomial.aeval z H)).IsRoot (algebraMap L Ω s) := by
    intro s
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, hp, mvpoly_poly_eq_lem_236, sub_eq_zero]
    conv_rhs => rw [← hw s]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
    congr 1
    funext a
    simp
  have h0 : p - Polynomial.C (MvPolynomial.aeval z H) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (algebraMap L Ω).injective)
    rintro _ ⟨s, rfl⟩
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 s
  have := congrArg (Polynomial.eval t) h0
  rwa [Polynomial.eval_sub, Polynomial.eval_C, hp, mvpoly_poly_eq_lem_236, Polynomial.eval_zero, sub_eq_zero] at this

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_22 {n : ℕ} (hn : 0 < n) (W : Submodule L (σ → L)) (H : MvPolynomial σ L)
    (hH : H.IsHomogeneous n)
    (hinv : ∀ w ∈ W, MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (w a)) H = H)
    {y : σ → Ω} (hy : y ∈ Submodule.span Ω ((fun w a => algebraMap L Ω (w a)) '' (W : Set (σ → L)))) :
    MvPolynomial.aeval y H = 0 := by
  have key : ∀ x ∈ Submodule.span Ω ((fun w a => algebraMap L Ω (w a)) '' (W : Set (σ → L))),
      ∀ (t : Ω) (z : σ → Ω), MvPolynomial.aeval (z + t • x) H = MvPolynomial.aeval z H := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      intro t z
      have e : z + t • (fun a => algebraMap L Ω (w a)) = fun a => z a + t * algebraMap L Ω (w a) := by
        funext a
        simp
      rw [e]
      exact mvpoly_poly_eq_lem_582 H w (fun s => by simpa using hinv (s • w) (W.smul_mem s hw)) z t
    | zero => intro t z; simp
    | add x x' _ _ hx hx' => intro t z; rw [smul_add, ← add_assoc, hx', hx]
    | smul c x _ hx => intro t z; rw [smul_smul, hx]
  have h := key y hy 1 0
  rw [one_smul, zero_add] at h
  rw [h, MvPolynomial.aeval_zero, MvPolynomial.constantCoeff_eq, hH.coeff_eq_zero (by simpa using hn.ne),
    map_zero]

omit [CharZero L] in
theorem polynomial_rings_mem_of_submodule_lem [Fintype σ] [DecidableEq σ] (W : Submodule L (σ → L)) (v : σ → L)
    (core_arithmetic_eq_lem_15176 : (fun a => algebraMap L Ω (v a)) ∈
      Submodule.span Ω ((fun w a => algebraMap L Ω (w a)) '' (W : Set (σ → L)))) : v ∈ W := by
  by_contra hnot
  obtain ⟨f, hfv, h_mem_hyp_3396⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let ψ : (σ → Ω) →ₗ[Ω] Ω :=
    ∑ a, algebraMap L Ω (f fun b => if a = b then 1 else 0) • LinearMap.proj a
  have hψ : ∀ x : σ → L, ψ (fun a => algebraMap L Ω (x a)) = algebraMap L Ω (f x) := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp [ψ, Algebra.smul_def, mul_comm]
  have hle : Submodule.span Ω ((fun w a => algebraMap L Ω (w a)) '' (W : Set (σ → L))) ≤ LinearMap.ker ψ := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hψ]
    have hw' : f w ∈ W.map f := Submodule.mem_map_of_mem hw
    rw [h_mem_hyp_3396, Submodule.mem_bot] at hw'
    rw [hw', map_zero]
  have h := hle core_arithmetic_eq_lem_15176
  rw [LinearMap.mem_ker, hψ] at h
  exact hfv ((map_eq_zero_iff _ (algebraMap L Ω).injective).mp h)

end ArtinGaloisNs1540

section Invariance
variable {L : Type} [Field L] {g : ℕ}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_392 {G : MvPolynomial (Fin g) L} {a b : Fin g → L}
    (ha : Arithmetic2.CoreArithmeticNs3454.IsMvpolyPolyMvpolyEqPred G a) (hb : Arithmetic2.CoreArithmeticNs3454.IsMvpolyPolyMvpolyEqPred G b) :
    Arithmetic2.CoreArithmeticNs3454.IsMvpolyPolyMvpolyEqPred G (a + b) := by
  unfold Arithmetic2.CoreArithmeticNs3454.IsMvpolyPolyMvpolyEqPred at *
  calc MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C ((a + b) i)) G
      = MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i))
          (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (b i)) G) := by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        congr 1
        congr 1
        funext i
        simp [add_assoc]
    _ = G := by rw [hb, ha]

end Invariance


theorem polynomial_rings_mem_of_mvpoly_poly_lem_62 {L M J : Type} [Field L] [CharZero L] (S' : MatrixLinearDefsNs4 (MvPolynomial J L) M)
    {α : M → ℤ} {ρ : ℝ} (m e : ℕ) {x : MvPolynomial J L} (hx : x ∈ S'.V α ρ) : ((m : L) ^ e) • x ∈ S'.V α ρ := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul L]
  exact nsmul_mem hx _

theorem submodule_exists_of_mvpoly_poly_lem (hD : MatrixDetSumStruct12) (hP : CoeffStruct26) (hh : Arithmetic2.CoreArithmeticNs3454.MvpolyPolyStruct140)
    (hi : Arithmetic2.CoreArithmeticNs3454.PolynomialRingsNs318) (hz : Arithmetic2.CoreArithmeticNs3454.CombinatoricsGraphNs1012) (L : Type) [Field L] [CharZero L]
    (g : ℕ) (W : Submodule L (Fin g → L)) (n : ℕ) (ℋ : Finset (MvPolynomial (Fin g) L)) (v : Fin g → L)
    (hs : SchemesCurvesNs554 W n ℋ) (core_arithmetic_eq_lem_15176 : v ∉ W) :
    ∃ h_step_hyp_15582, SchemesCurvesNs554 (W ⊔ Submodule.span L {v}) (n ^ 2) h_step_hyp_15582 ∧
      ∀ (M J : Type) [Fintype J] (S : MatrixLinearDefsNs4 L M) (wt : J → M → ℤ) (u : J → Fin g → L) (j : J)
        (α : M → ℤ) (ρ : ℝ), u j = v → (∀ H ∈ ℋ, S.Poly wt (mvpolyPolyDerivDef_50 u H) α ρ) →
          ∀ H ∈ h_step_hyp_15582, S.Poly wt (mvpolyPolyDerivDef_50 u H) ((2 * n) • α + n ^ 2 • wt j) (2 * n * ρ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨{1}, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rw [Finset.mem_singleton.mp hH]
      exact MvPolynomial.isHomogeneous_one _ _
    · intro H hH w _
      rw [Finset.mem_singleton.mp hH, map_one]
    · intro y hy
      have := hy 1 (Finset.mem_singleton_self _)
      simp at this
    · intro M J _ S wt u j α ρ _ _ H hH β
      rw [Finset.mem_singleton.mp hH, mvpolyPolyDerivDef_50, map_one, MvPolynomial.coeff_one]
      split_ifs with h
      · subst h
        simpa using S.one_mem
      · exact zero_mem _
  let IsDiffOnDiffNormMemPred : Fin ℋ.card → MvPolynomial (Fin g) L := fun i => (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)
  have h_eq_hyp_2402 : ∀ i, IsDiffOnDiffNormMemPred i ∈ ℋ := fun i => (ℋ.equivFin.symm i).2
  have hsurj : ∀ H ∈ ℋ, ∃ i, IsDiffOnDiffNormMemPred i = H := fun H hH => ⟨ℋ.equivFin ⟨H, hH⟩, by simp [IsDiffOnDiffNormMemPred]⟩
  have witt_subspace_eq_zero_lem_174 : ∀ y : Fin g → AlgebraicClosure L,
      (∀ i, MvPolynomial.aeval y (IsDiffOnDiffNormMemPred i) = 0) ↔ y ∈ Arithmetic2.CoreArithmeticNs3454.mvpolyPolySubmoduleDef_16 (AlgebraicClosure L) W := by
    intro y
    refine ⟨fun h => hs.zeros y fun H hH => ?_, fun h i => ?_⟩
    · obtain ⟨i, rfl⟩ := hsurj H hH
      exact h i
    · exact matrix_linear_eq_zero_of_mvpoly_poly_lem_22 hn W (IsDiffOnDiffNormMemPred i) (hs.homogeneous _ (h_eq_hyp_2402 i)) (hs.invariant _ (h_eq_hyp_2402 i)) h
  obtain ⟨i₁, hv₁⟩ : ∃ i, MvPolynomial.eval v (IsDiffOnDiffNormMemPred i) ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    refine core_arithmetic_eq_lem_15176 (polynomial_rings_mem_of_submodule_lem (Ω := AlgebraicClosure L) W v ((witt_subspace_eq_zero_lem_174 _).mp fun i => ?_))
    have e : ∀ P : MvPolynomial (Fin g) L, MvPolynomial.aeval (fun a => algebraMap L (AlgebraicClosure L) (v a)) P
        = algebraMap L (AlgebraicClosure L) (MvPolynomial.eval v P) := by
      intro P
      induction P using MvPolynomial.induction_on <;> simp_all
    rw [e, hcon i, map_zero]
  let H₂ : Fin (n * ℋ.card) → MvPolynomial (Fin g) L := fun κ =>
    ∑ j : Fin ℋ.card, (((κ : ℕ) + 1 : ℕ) : L) ^ ((j : ℕ) + 1) • IsDiffOnDiffNormMemPred j
  have hH₂ : ∀ κ, (H₂ κ).IsHomogeneous n := fun κ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (hs.homogeneous _ (h_eq_hyp_2402 j)).C_mul _
  have sumDef_264 : ∀ κ, Arithmetic2.CoreArithmeticNs3454.mvpolyPolyMvpolyDef_168 n v (IsDiffOnDiffNormMemPred i₁) IsDiffOnDiffNormMemPred κ = Arithmetic2.CoreArithmeticNs3454.mvpolyPolyMvpolyDef_32 n v (IsDiffOnDiffNormMemPred i₁) (H₂ κ) :=
    fun κ => rfl
  refine ⟨Finset.univ.image (Arithmetic2.CoreArithmeticNs3454.mvpolyPolyMvpolyDef_168 n v (IsDiffOnDiffNormMemPred i₁) IsDiffOnDiffNormMemPred), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro G hG
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    rw [sumDef_264, sq]
    exact hh L g n v _ _ (hs.homogeneous _ (h_eq_hyp_2402 i₁)) (hH₂ κ)
  · intro G hG w hw
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨w₀, hw₀, z, hz', rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have hinv := hi L g n v _ _ (hs.homogeneous _ (h_eq_hyp_2402 i₁)) (hH₂ κ)
    have ti₂ : Arithmetic2.CoreArithmeticNs3454.IsMvpolyPolyMvpolyEqPred (H₂ κ) w₀ := by
      unfold Arithmetic2.CoreArithmeticNs3454.IsMvpolyPolyMvpolyEqPred
      simp only [H₂, map_sum, map_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hs.invariant _ (h_eq_hyp_2402 j) w₀ hw₀]
    rw [sumDef_264]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_392 (hinv.2 w₀ (hs.invariant _ (h_eq_hyp_2402 i₁) w₀ hw₀) ti₂) (hinv.1 c)
  · intro y hy
    exact (hz L (AlgebraicClosure L) g n ℋ.card IsDiffOnDiffNormMemPred W v i₁ (fun j => hs.homogeneous _ (h_eq_hyp_2402 j)) witt_subspace_eq_zero_lem_174 hv₁ y).mp
      fun κ => hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ))
  · intro M J _ S wt u j α ρ hu log_height_finrank_log_le_lem_8 G hG
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨S', hS'⟩ := hP L M S J wt
    have h₁ := polynomial_rings_prop_of_mvpoly_poly_lem_1038 S wt S' hS' j (log_height_finrank_log_le_lem_8 _ (h_eq_hyp_2402 i₁))
    have h₂ : IsMvpolyPolyCoeffMemPred8 S' (wt j) (mvpolyPolyDef_248 j (mvpolyPolyDerivDef_50 u (H₂ κ))) α ρ := by
      refine polynomial_rings_prop_of_mvpoly_poly_lem_1038 S wt S' hS' j ((hS' _ _ _).mp ?_)
      simp only [H₂, mvpolyPolyDerivDef_50, map_sum, map_smul]
      exact Submodule.sum_mem _ fun i _ => polynomial_rings_mem_of_mvpoly_poly_lem_62 S' _ _ ((hS' _ _ _).mpr (log_height_finrank_log_le_lem_8 _ (h_eq_hyp_2402 i)))
    have hres := poly_mem_of_mvpoly_lem S' (wt j) hD n h₁ h₂
    rw [← poly_eq_of_mvpoly_lem_78 u v j hu, ← sumDef_264] at hres
    exact (hS' _ _ _).mp hres

section Transport
variable {L : Type} [Field L] {A B : Type}

theorem mvpoly_poly_eq_lem_2510 {J : Type} [Fintype J] (u : J → B → L) (f : A → B) (H : MvPolynomial A L) :
    mvpolyPolyDerivDef_50 u (MvPolynomial.rename f H) = mvpolyPolyDerivDef_50 (fun j => u j ∘ f) H := by
  rw [mvpolyPolyDerivDef_50, mvpolyPolyDerivDef_50, MvPolynomial.aeval_rename]
  rfl

theorem mvpoly_poly_prop_lem_14 [DecidableEq (MvPolynomial B L)] {W : Submodule L (A → L)} {n : ℕ}
    {ℋ : Finset (MvPolynomial A L)} (e : A ≃ B) (hs : SchemesCurvesNs554 W n ℋ) :
    SchemesCurvesNs554 (W.map (LinearMap.funLeft L L e.symm)) n (ℋ.image (MvPolynomial.rename e)) where
  homogeneous := by
    intro G hG
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hG
    exact (hs.homogeneous H hH).rename_isHomogeneous
  invariant := by
    intro G hG w' hw'
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hw'
    have h := congrArg (MvPolynomial.rename e) (hs.invariant H hH w hw)
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h
    rw [MvPolynomial.aeval_rename]
    convert h using 3
    funext a
    simp
  zeros := by
    intro y hy
    have hy' : y ∘ e ∈ Submodule.span (AlgebraicClosure L)
        ((fun w a => algebraMap L (AlgebraicClosure L) (w a)) '' (W : Set (A → L))) := by
      apply hs.zeros
      intro H hH
      rw [← MvPolynomial.aeval_rename]
      exact hy _ (Finset.mem_image_of_mem _ hH)
    have mvpoly_poly_coeff_eq_lem_106 := Submodule.mem_map_of_mem
      (f := LinearMap.funLeft (AlgebraicClosure L) (AlgebraicClosure L) e.symm) hy'
    rw [Submodule.map_span] at mvpoly_poly_coeff_eq_lem_106
    convert Submodule.span_mono ?_ mvpoly_poly_coeff_eq_lem_106 using 1
    · funext b
      simp
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨LinearMap.funLeft L L e.symm w, Submodule.mem_map_of_mem hw, by funext b; simp⟩

end Transport

end PolynomialRingsShiftNs2

theorem polynomial_rings_prop_lem_330 (hh : Arithmetic2.CoreArithmeticNs3454.MvpolyPolyStruct140) (hi : Arithmetic2.CoreArithmeticNs3454.PolynomialRingsNs318)
    (hz : Arithmetic2.CoreArithmeticNs3454.CombinatoricsGraphNs1012) : PolynomialRingsShiftNs2 := by
  intro hD hP L A _ _ _ W n ℋ v hs core_arithmetic_eq_lem_15176
  classical
  let e := Fintype.equivFin A
  let φ : (A → L) →ₗ[L] (Fin (Fintype.card A) → L) := LinearMap.funLeft L L e.symm
  have h_step_hyp_6570 : φ v ∉ W.map φ := by
    rintro ⟨w, hw, hwv⟩
    have h_step_hyp_38444 : w = v := funext fun a => by simpa [φ] using congrFun hwv (e a)
    exact core_arithmetic_eq_lem_15176 (h_step_hyp_38444 ▸ hw)
  obtain ⟨h_step_hyp_17836, hsF, h_step_hyp_39810⟩ := PolynomialRingsShiftNs2.submodule_exists_of_mvpoly_poly_lem hD hP hh hi hz L _ (W.map φ) n
    (ℋ.image (MvPolynomial.rename e)) (φ v) (PolynomialRingsShiftNs2.mvpoly_poly_prop_lem_14 e hs) h_step_hyp_6570
  refine ⟨h_step_hyp_17836.image (MvPolynomial.rename e.symm), ?_, ?_⟩
  · have hcomp : (LinearMap.funLeft L L e.symm.symm).comp φ = LinearMap.id :=
      LinearMap.ext fun x => funext fun a => by simp [φ]
    have hW : (W.map φ ⊔ Submodule.span L {φ v}).map (LinearMap.funLeft L L e.symm.symm) =
        W ⊔ Submodule.span L {v} := by
      rw [Submodule.map_sup, ← Submodule.map_comp, hcomp, Submodule.map_id, Submodule.map_span,
        Set.image_singleton, ← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
    rw [← hW]
    exact PolynomialRingsShiftNs2.mvpoly_poly_prop_lem_14 e.symm hsF
  · intro M J _ S wt u j α ρ hu log_height_finrank_log_le_lem_8 G hG
    obtain ⟨ArtinGaloisNs928, h_le_hyp_14450, rfl⟩ := Finset.mem_image.mp hG
    rw [PolynomialRingsShiftNs2.mvpoly_poly_eq_lem_2510]
    refine h_step_hyp_39810 M J S wt (fun j => u j ∘ e.symm) j α ρ (by rw [hu]; rfl) ?_ ArtinGaloisNs928 h_le_hyp_14450
    intro H hH
    obtain ⟨H₀, h_step_hyp_334, rfl⟩ := Finset.mem_image.mp hH
    rw [PolynomialRingsShiftNs2.mvpoly_poly_eq_lem_2510]
    convert log_height_finrank_log_le_lem_8 H₀ h_step_hyp_334 using 3
    funext a
    simp

end Corollaries.Curves
