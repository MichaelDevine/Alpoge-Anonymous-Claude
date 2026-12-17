module
public import Proofs.General.AuxModule82

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255

namespace AuxNs6156

open Polynomial in
def auxDef_2243 {L J : Type} [Field L] [DecidableEq J] (j₀ : J) : MvPolynomial J L →ₐ[L] (MvPolynomial J L)[X] :=
  MvPolynomial.aeval fun j => C (MvPolynomial.X j) + if j = j₀ then X else 0

section AuxNs6858
variable {L M J : Type} [Field L] [CharZero L] (S' : AuxNs4650 (MvPolynomial J L) M) (w : M → ℤ)

def mvpolyPolyCoeffDef_29 (f : Polynomial (MvPolynomial J L)) (α : M → ℤ) (ρ : ℝ) : Prop :=
  ∀ i : ℕ, f.coeff i ∈ S'.V (α + i • w) ρ

theorem sum_mem_of_mvpoly_poly_lem_2 {ι : Type} (s : Finset ι) (f : ι → Polynomial (MvPolynomial J L)) {α : M → ℤ} {ρ : ℝ}
    (hf : ∀ k ∈ s, mvpolyPolyCoeffDef_29 S' w (f k) α ρ) : mvpolyPolyCoeffDef_29 S' w (∑ k ∈ s, f k) α ρ := fun i => by
  rw [Polynomial.finsetSum_coeff]
  exact Submodule.sum_mem _ fun k hk => hf k hk i

theorem of_mvpoly_poly_lem_74 {f g : Polynomial (MvPolynomial J L)} {α β : M → ℤ} {ρ σ : ℝ}
    (hf : mvpolyPolyCoeffDef_29 S' w f α ρ) (hg : mvpolyPolyCoeffDef_29 S' w g β σ) : mvpolyPolyCoeffDef_29 S' w (f * g) (α + β) (ρ + σ) := by
  intro i
  rw [Polynomial.coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hx' : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have key : α + x.1 • w + (β + x.2 • w) = α + β + i • w := by
    rw [← hx', add_smul]
    abel
  have := S'.mul_mem _ _ _ _ _ _ (hf x.1) (hg x.2)
  rwa [key] at this

end AuxNs6858

section Shift
variable {L M J : Type} [Field L] [CharZero L] [DecidableEq J] (S : AuxNs4650 L M) (wt : J → M → ℤ)
  (S' : AuxNs4650 (MvPolynomial J L) M) (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) (j₀ : J)
include hS'

theorem aux_mem_lem_841 {a : L} {α : M → ℤ} {ρ : ℝ} (ha : a ∈ S.V α ρ) : MvPolynomial.C a ∈ S'.V α ρ := by
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using ha
  · exact zero_mem _

theorem aux_mem_lem_1690 (j : J) : MvPolynomial.X j ∈ S'.V (-wt j) 0 := by
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_X]
  split_ifs with h
  · subst h
    rw [Finsupp.sum_single_index (by simp)]
    simpa using S.one_mem
  · exact zero_mem _

theorem mvpoly_lem_88 {a : L} {α : M → ℤ} {ρ : ℝ} (ha : a ∈ S.V α ρ) :
    mvpolyPolyCoeffDef_29 S' (wt j₀) (auxDef_2243 j₀ (MvPolynomial.C a)) α ρ := by
  intro i
  rw [auxDef_2243, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
    Polynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using aux_mem_lem_841 S wt S' hS' ha
  · exact zero_mem _

theorem mvpoly_lem_200 (j : J) : mvpolyPolyCoeffDef_29 S' (wt j₀) (auxDef_2243 j₀ (MvPolynomial.X j)) (-wt j) 0 := by
  intro i
  rw [auxDef_2243, MvPolynomial.aeval_X, Polynomial.coeff_add, Polynomial.coeff_C]
  by_cases hj : j = j₀
  · subst hj
    simp only [ite_true, Polynomial.coeff_X]
    rcases i with _ | _ | i
    · simpa using aux_mem_lem_1690 S wt S' hS' j
    · simpa using S'.one_mem
    · simp
  · simp only [hj, ite_false, Polynomial.coeff_zero, add_zero]
    split_ifs with h
    · subst h
      simpa using aux_mem_lem_1690 S wt S' hS' j
    · exact zero_mem _

theorem mvpoly_lem_273 (j : J) (k : ℕ) :
    mvpolyPolyCoeffDef_29 S' (wt j₀) (auxDef_2243 j₀ (MvPolynomial.X j ^ k)) (-(k • wt j)) 0 := by
  induction k with
  | zero =>
    intro i
    rw [pow_zero, map_one, Polynomial.coeff_one]
    split_ifs with h
    · subst h
      simpa using S'.one_mem
    · exact zero_mem _
  | succ k ih =>
    have := of_mvpoly_poly_lem_74 S' (wt j₀) ih (mvpoly_lem_200 S wt S' hS' j₀ j)
    rw [pow_succ, map_mul]
    convert this using 1
    · rw [succ_nsmul]
      abel
    · simp

theorem mvpoly_of_sum_lem (β : J →₀ ℕ) {a : L} {α : M → ℤ} {ρ : ℝ}
    (ha : a ∈ S.V (α + β.sum fun j k => k • wt j) ρ) :
    mvpolyPolyCoeffDef_29 S' (wt j₀) (auxDef_2243 j₀ (MvPolynomial.monomial β a)) α ρ := by
  have aux_sym_8200 : ∀ s : Finset J, mvpolyPolyCoeffDef_29 S' (wt j₀)
      (auxDef_2243 j₀ (∏ j ∈ s, MvPolynomial.X j ^ β j)) (-(∑ j ∈ s, β j • wt j)) 0 := by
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
      have := of_mvpoly_poly_lem_74 S' (wt j₀) (mvpoly_lem_273 S wt S' hS' j₀ j (β j)) ih
      rw [Finset.prod_insert hj, map_mul, Finset.sum_insert hj]
      convert this using 1
      · abel
      · simp
  have := of_mvpoly_poly_lem_74 S' (wt j₀) (mvpoly_lem_88 S wt S' hS' j₀ ha) (aux_sym_8200 β.support)
  have e1 : (α + β.sum fun j k => k • wt j) + -∑ j ∈ β.support, β j • wt j = α := by
    rw [Finsupp.sum]
    abel
  rw [e1, add_zero] at this
  rw [MvPolynomial.monomial_eq, map_mul]
  exact this

theorem of_mvpoly_lem_415 {H : MvPolynomial J L} {α : M → ℤ} {ρ : ℝ} (hH : S.Poly wt H α ρ) :
    mvpolyPolyCoeffDef_29 S' (wt j₀) (auxDef_2243 j₀ H) α ρ := by
  rw [← MvPolynomial.support_sum_monomial_coeff H, map_sum]
  exact sum_mem_of_mvpoly_poly_lem_2 S' _ _ _ fun β _ => mvpoly_of_sum_lem S wt S' hS' j₀ β (hH β)

end Shift


section Resultant
variable {L M J : Type} [Field L] [CharZero L] (S' : AuxNs4650 (MvPolynomial J L) M) (w : M → ℤ)

theorem sum_eq_lem_109 (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), i = n ^ 2 + 2 * ∑ i ∈ Finset.range n, i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem sum_eq_lem_667 (n : ℕ) :
    ∑ i : Fin (n + n), ((i : ℕ) : ℤ) = (n : ℤ) ^ 2 + 2 * ∑ i : Fin n, ((i : ℕ) : ℤ) := by
  have h := sum_eq_lem_109 n
  rw [two_mul n, ← Fin.sum_univ_eq_sum_range (fun i => i) (n + n),
    ← Fin.sum_univ_eq_sum_range (fun i => i) n] at h
  exact_mod_cast h

theorem poly_mem_lem_2 (hD : matrixDetSumDef_12) {f g : Polynomial (MvPolynomial J L)} (n : ℕ) {α : M → ℤ} {ρ : ℝ}
    (hf : mvpolyPolyCoeffDef_29 S' w f α ρ) (hg : mvpolyPolyCoeffDef_29 S' w g α ρ) :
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
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, sum_eq_lem_667, Fin.sum_univ_add]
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

section AuxNs5559
variable {L J : Type} [Field L] [Fintype J] [DecidableEq J] {g : ℕ}

def mvpolyRingHomAlgHomDef_3 (u : J → Fin g → L) : MvPolynomial (Fin g) L →+* MvPolynomial J L :=
  (MvPolynomial.aeval fun a => ∑ j, MvPolynomial.C (u j a) * MvPolynomial.X j :
    MvPolynomial (Fin g) L →ₐ[L] MvPolynomial J L).toRingHom

theorem of_mvpoly_lem_125 (u : J → Fin g → L) (v : Fin g → L) (j₀ : J) (hu : u j₀ = v)
    (H : MvPolynomial (Fin g) L) :
    (aux_sym_5167.aux_sym_9420.auxDef_9124 v H).map (mvpolyRingHomAlgHomDef_3 u) = auxDef_2243 j₀ (aux_sym_6637 u H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [aux_sym_5167.aux_sym_9420.auxDef_9124, aux_sym_6637, auxDef_2243, mvpolyRingHomAlgHomDef_3]
  | add p q hp hq =>
    rw [aux_sym_5167.aux_sym_9420.auxDef_9124, aux_sym_6637] at hp hq ⊢
    rw [map_add, Polynomial.map_add, hp, hq, map_add, map_add]
  | mul_X p a hp =>
    rw [aux_sym_5167.aux_sym_9420.auxDef_9124, aux_sym_6637] at hp ⊢
    rw [map_mul, Polynomial.map_mul, hp, map_mul, map_mul]
    congr 1
    simp [auxDef_2243, mvpolyRingHomAlgHomDef_3, mul_add, Finset.sum_add_distrib, mul_ite, Finset.sum_ite_eq', hu,
      Polynomial.C_mul]

theorem poly_of_mvpoly_lem_8 (u : J → Fin g → L) (v : Fin g → L) (j₀ : J) (hu : u j₀ = v) (n : ℕ)
    (H₁ H₂ : MvPolynomial (Fin g) L) :
    aux_sym_6637 u (aux_sym_5167.aux_sym_9420.mvpolyPolyDef_3 n v H₁ H₂) =
      Polynomial.resultant (auxDef_2243 j₀ (aux_sym_6637 u H₁)) (auxDef_2243 j₀ (aux_sym_6637 u H₂)) n n := by
  rw [← of_mvpoly_lem_125 u v j₀ hu, ← of_mvpoly_lem_125 u v j₀ hu, Polynomial.resultant_map_map]
  rfl

end AuxNs5559


section AuxNs3468
variable {L Ω σ : Type} [Field L] [CharZero L] [Field Ω] [Algebra L Ω]

omit [CharZero L] in
theorem mvpoly_poly_lem_9 (H : MvPolynomial σ L) (z : σ → Ω) (w : σ → L) (t : Ω) :
    (MvPolynomial.aeval (fun a => Polynomial.C (z a) + Polynomial.C (algebraMap L Ω (w a)) * Polynomial.X)
        H).eval t = MvPolynomial.aeval (fun a => z a + t * algebraMap L Ω (w a)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hp, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    ring

theorem mvpoly_alg_hom_eq_lem_15 (H : MvPolynomial σ L) (w : σ → L)
    (hw : ∀ s : L, MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (s * w a)) H = H)
    (z : σ → Ω) (t : Ω) :
    MvPolynomial.aeval (fun a => z a + t * algebraMap L Ω (w a)) H = MvPolynomial.aeval z H := by
  set p := MvPolynomial.aeval
    (fun a => Polynomial.C (z a) + Polynomial.C (algebraMap L Ω (w a)) * Polynomial.X) H with hp
  have aux_sym_5102 : ∀ s : L, (p - Polynomial.C (MvPolynomial.aeval z H)).IsRoot (algebraMap L Ω s) := by
    intro s
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, hp, mvpoly_poly_lem_9, sub_eq_zero]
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
    exact aux_sym_5102 s
  have := congrArg (Polynomial.eval t) h0
  rwa [Polynomial.eval_sub, Polynomial.eval_C, hp, mvpoly_poly_lem_9, Polynomial.eval_zero, sub_eq_zero] at this

theorem aeval_eq_zero_of_mvpoly_lem_10 {n : ℕ} (hn : 0 < n) (W : Submodule L (σ → L)) (H : MvPolynomial σ L)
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
      exact mvpoly_alg_hom_eq_lem_15 H w (fun s => by simpa using hinv (s • w) (W.smul_mem s hw)) z t
    | zero => intro t z; simp
    | add x x' _ _ hx hx' => intro t z; rw [smul_add, ← add_assoc, hx', hx]
    | smul c x _ hx => intro t z; rw [smul_smul, hx]
  have h := key y hy 1 0
  rw [one_smul, zero_add] at h
  rw [h, MvPolynomial.aeval_zero, MvPolynomial.constantCoeff_eq, hH.coeff_eq_zero (by simpa using hn.ne),
    map_zero]

omit [CharZero L] in
theorem mem_of_submodule_alg_hom_lem_3 [Fintype σ] [DecidableEq σ] (W : Submodule L (σ → L)) (v : σ → L)
    (aux_sym_6589 : (fun a => algebraMap L Ω (v a)) ∈
      Submodule.span Ω ((fun w a => algebraMap L Ω (w a)) '' (W : Set (σ → L)))) : v ∈ W := by
  by_contra hnot
  obtain ⟨f, hfv, h_step_44254⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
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
    rw [h_step_44254, Submodule.mem_bot] at hw'
    rw [hw', map_zero]
  have h := hle aux_sym_6589
  rw [LinearMap.mem_ker, hψ] at h
  exact hfv ((map_eq_zero_iff _ (algebraMap L Ω).injective).mp h)

end AuxNs3468

section Invariance
variable {L : Type} [Field L] {g : ℕ}

theorem of_mvpoly_lem_146 {G : MvPolynomial (Fin g) L} {a b : Fin g → L}
    (ha : aux_sym_5167.aux_sym_9420.mvpolyAevalDef_5 G a) (hb : aux_sym_5167.aux_sym_9420.mvpolyAevalDef_5 G b) :
    aux_sym_5167.aux_sym_9420.mvpolyAevalDef_5 G (a + b) := by
  unfold aux_sym_5167.aux_sym_9420.mvpolyAevalDef_5 at *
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


theorem mem_of_mvpoly_lem_32 {L M J : Type} [Field L] [CharZero L] (S' : AuxNs4650 (MvPolynomial J L) M)
    {α : M → ℤ} {ρ : ℝ} (m e : ℕ) {x : MvPolynomial J L} (hx : x ∈ S'.V α ρ) : ((m : L) ^ e) • x ∈ S'.V α ρ := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul L]
  exact nsmul_mem hx _

theorem submodule_eq_of_mvpoly_finset_lem (hD : matrixDetSumDef_12) (hP : aux_decl_931) (hh : aux_sym_5167.aux_sym_9420.mvpolyDef_116)
    (hi : aux_sym_5167.aux_sym_9420.AuxNs1049) (hz : aux_sym_5167.aux_sym_9420.AuxNs6411) (L : Type) [Field L] [CharZero L]
    (g : ℕ) (W : Submodule L (Fin g → L)) (n : ℕ) (ℋ : Finset (MvPolynomial (Fin g) L)) (v : Fin g → L)
    (hs : AuxNs3886 W n ℋ) (aux_sym_6589 : v ∉ W) :
    ∃ h_step_13755, AuxNs3886 (W ⊔ Submodule.span L {v}) (n ^ 2) h_step_13755 ∧
      ∀ (M J : Type) [Fintype J] (S : AuxNs4650 L M) (wt : J → M → ℤ) (u : J → Fin g → L) (j : J)
        (α : M → ℤ) (ρ : ℝ), u j = v → (∀ H ∈ ℋ, S.Poly wt (aux_sym_6637 u H) α ρ) →
          ∀ H ∈ h_step_13755, S.Poly wt (aux_sym_6637 u H) ((2 * n) • α + n ^ 2 • wt j) (2 * n * ρ) := by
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
      rw [Finset.mem_singleton.mp hH, aux_sym_6637, map_one, MvPolynomial.coeff_one]
      split_ifs with h
      · subst h
        simpa using S.one_mem
      · exact zero_mem _
  let aux_sym_9083 : Fin ℋ.card → MvPolynomial (Fin g) L := fun i => (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)
  have h_step_13707 : ∀ i, aux_sym_9083 i ∈ ℋ := fun i => (ℋ.equivFin.symm i).2
  have hsurj : ∀ H ∈ ℋ, ∃ i, aux_sym_9083 i = H := fun H hH => ⟨ℋ.equivFin ⟨H, hH⟩, by simp [aux_sym_9083]⟩
  have aux_sym_6647 : ∀ y : Fin g → AlgebraicClosure L,
      (∀ i, MvPolynomial.aeval y (aux_sym_9083 i) = 0) ↔ y ∈ aux_sym_5167.aux_sym_9420.submoduleAlgHomDef_8 (AlgebraicClosure L) W := by
    intro y
    refine ⟨fun h => hs.zeros y fun H hH => ?_, fun h i => ?_⟩
    · obtain ⟨i, rfl⟩ := hsurj H hH
      exact h i
    · exact aeval_eq_zero_of_mvpoly_lem_10 hn W (aux_sym_9083 i) (hs.homogeneous _ (h_step_13707 i)) (hs.invariant _ (h_step_13707 i)) h
  obtain ⟨i₁, hv₁⟩ : ∃ i, MvPolynomial.eval v (aux_sym_9083 i) ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    refine aux_sym_6589 (mem_of_submodule_alg_hom_lem_3 (Ω := AlgebraicClosure L) W v ((aux_sym_6647 _).mp fun i => ?_))
    have e : ∀ P : MvPolynomial (Fin g) L, MvPolynomial.aeval (fun a => algebraMap L (AlgebraicClosure L) (v a)) P
        = algebraMap L (AlgebraicClosure L) (MvPolynomial.eval v P) := by
      intro P
      induction P using MvPolynomial.induction_on <;> simp_all
    rw [e, hcon i, map_zero]
  let H₂ : Fin (n * ℋ.card) → MvPolynomial (Fin g) L := fun κ =>
    ∑ j : Fin ℋ.card, (((κ : ℕ) + 1 : ℕ) : L) ^ ((j : ℕ) + 1) • aux_sym_9083 j
  have hH₂ : ∀ κ, (H₂ κ).IsHomogeneous n := fun κ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (hs.homogeneous _ (h_step_13707 j)).C_mul _
  have aux_sym_4336 : ∀ κ, aux_sym_5167.aux_sym_9420.mvpolySumDef_22 n v (aux_sym_9083 i₁) aux_sym_9083 κ = aux_sym_5167.aux_sym_9420.mvpolyPolyDef_3 n v (aux_sym_9083 i₁) (H₂ κ) :=
    fun κ => rfl
  refine ⟨Finset.univ.image (aux_sym_5167.aux_sym_9420.mvpolySumDef_22 n v (aux_sym_9083 i₁) aux_sym_9083), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro G hG
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    rw [aux_sym_4336, sq]
    exact hh L g n v _ _ (hs.homogeneous _ (h_step_13707 i₁)) (hH₂ κ)
  · intro G hG w hw
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨w₀, hw₀, z, hz', rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have hinv := hi L g n v _ _ (hs.homogeneous _ (h_step_13707 i₁)) (hH₂ κ)
    have ti₂ : aux_sym_5167.aux_sym_9420.mvpolyAevalDef_5 (H₂ κ) w₀ := by
      unfold aux_sym_5167.aux_sym_9420.mvpolyAevalDef_5
      simp only [H₂, map_sum, map_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hs.invariant _ (h_step_13707 j) w₀ hw₀]
    rw [aux_sym_4336]
    exact of_mvpoly_lem_146 (hinv.2 w₀ (hs.invariant _ (h_step_13707 i₁) w₀ hw₀) ti₂) (hinv.1 c)
  · intro y hy
    exact (hz L (AlgebraicClosure L) g n ℋ.card aux_sym_9083 W v i₁ (fun j => hs.homogeneous _ (h_step_13707 j)) aux_sym_6647 hv₁ y).mp
      fun κ => hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ))
  · intro M J _ S wt u j α ρ hu aux_sym_2965 G hG
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨S', hS'⟩ := hP L M S J wt
    have h₁ := of_mvpoly_lem_415 S wt S' hS' j (aux_sym_2965 _ (h_step_13707 i₁))
    have h₂ : mvpolyPolyCoeffDef_29 S' (wt j) (auxDef_2243 j (aux_sym_6637 u (H₂ κ))) α ρ := by
      refine of_mvpoly_lem_415 S wt S' hS' j ((hS' _ _ _).mp ?_)
      simp only [H₂, aux_sym_6637, map_sum, map_smul]
      exact Submodule.sum_mem _ fun i _ => mem_of_mvpoly_lem_32 S' _ _ ((hS' _ _ _).mpr (aux_sym_2965 _ (h_step_13707 i)))
    have hres := poly_mem_lem_2 S' (wt j) hD n h₁ h₂
    rw [← poly_of_mvpoly_lem_8 u v j hu, ← aux_sym_4336] at hres
    exact (hS' _ _ _).mp hres

section Transport
variable {L : Type} [Field L] {A B : Type}

theorem aux_sym_10567 {J : Type} [Fintype J] (u : J → B → L) (f : A → B) (H : MvPolynomial A L) :
    aux_sym_6637 u (MvPolynomial.rename f H) = aux_sym_6637 (fun j => u j ∘ f) H := by
  rw [aux_sym_6637, aux_sym_6637, MvPolynomial.aeval_rename]
  rfl

theorem mvpoly_linear_map_of_submodule_lem [DecidableEq (MvPolynomial B L)] {W : Submodule L (A → L)} {n : ℕ}
    {ℋ : Finset (MvPolynomial A L)} (e : A ≃ B) (hs : AuxNs3886 W n ℋ) :
    AuxNs3886 (W.map (LinearMap.funLeft L L e.symm)) n (ℋ.image (MvPolynomial.rename e)) where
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
    have aux_sym_5060 := Submodule.mem_map_of_mem
      (f := LinearMap.funLeft (AlgebraicClosure L) (AlgebraicClosure L) e.symm) hy'
    rw [Submodule.map_span] at aux_sym_5060
    convert Submodule.span_mono ?_ aux_sym_5060 using 1
    · funext b
      simp
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨LinearMap.funLeft L L e.symm w, Submodule.mem_map_of_mem hw, by funext b; simp⟩

end Transport

end AuxNs6156

theorem aux_lem_5599 (hh : aux_sym_5167.aux_sym_9420.mvpolyDef_116) (hi : aux_sym_5167.aux_sym_9420.AuxNs1049)
    (hz : aux_sym_5167.aux_sym_9420.AuxNs6411) : AuxNs6156 := by
  intro hD hP L A _ _ _ W n ℋ v hs aux_sym_6589
  classical
  let e := Fintype.equivFin A
  let φ : (A → L) →ₗ[L] (Fin (Fintype.card A) → L) := LinearMap.funLeft L L e.symm
  have h_step_5731 : φ v ∉ W.map φ := by
    rintro ⟨w, hw, hwv⟩
    have h_step_33943 : w = v := funext fun a => by simpa [φ] using congrFun hwv (e a)
    exact aux_sym_6589 (h_step_33943 ▸ hw)
  obtain ⟨h_step_15742, hsF, h_step_35151⟩ := AuxNs6156.submodule_eq_of_mvpoly_finset_lem hD hP hh hi hz L _ (W.map φ) n
    (ℋ.image (MvPolynomial.rename e)) (φ v) (AuxNs6156.mvpoly_linear_map_of_submodule_lem e hs) h_step_5731
  refine ⟨h_step_15742.image (MvPolynomial.rename e.symm), ?_, ?_⟩
  · have hcomp : (LinearMap.funLeft L L e.symm.symm).comp φ = LinearMap.id :=
      LinearMap.ext fun x => funext fun a => by simp [φ]
    have hW : (W.map φ ⊔ Submodule.span L {φ v}).map (LinearMap.funLeft L L e.symm.symm) =
        W ⊔ Submodule.span L {v} := by
      rw [Submodule.map_sup, ← Submodule.map_comp, hcomp, Submodule.map_id, Submodule.map_span,
        Set.image_singleton, ← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
    rw [← hW]
    exact AuxNs6156.mvpoly_linear_map_of_submodule_lem e.symm hsF
  · intro M J _ S wt u j α ρ hu aux_sym_2965 G hG
    obtain ⟨aux_sym_3197, h_step_52251, rfl⟩ := Finset.mem_image.mp hG
    rw [AuxNs6156.aux_sym_10567]
    refine h_step_35151 M J S wt (fun j => u j ∘ e.symm) j α ρ (by rw [hu]; rfl) ?_ aux_sym_3197 h_step_52251
    intro H hH
    obtain ⟨H₀, h_step_265, rfl⟩ := Finset.mem_image.mp hH
    rw [AuxNs6156.aux_sym_10567]
    convert aux_sym_2965 H₀ h_step_265 using 3
    funext a
    simp

end AuxNs3019.AuxNs6255
