import Proofs.CoreArithmetic.CoreArithmeticUnitPart41
import Proofs.CoreArithmetic.CoreArithmeticNs3620PolynomialRingsChain
import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixEqPred44
import Proofs.CoreArithmetic.CoreArithmeticNs2938CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmetic1696
import Proofs.SchemesCurves.SchemesCurvesNs582SchemesCurvesEq
import Proofs.SchemesCurves.CoreArithmeticNs2796MvpolyPolyExists
import Proofs.SchemesCurves.CoreArithmeticNs2796MatrixLinearMvpoly
import Proofs.CoreArithmetic.CoreArithmeticNs598ArtinGaloisFrames

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M : AlgClosureLoc10} {A B C : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A}

def InjTypeclass (Ω : Matrix (Fin g) (Fin g) ℂ) : Subalgebra ℚ (End ℚ (PolynomialRingsStruct384 (Fin g))) :=
  Subalgebra.centralizer ℚ {y | IsMatrixEqPred44 Ω y}

theorem matrix_linear_iff_of_matrix_lem_34 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) {u} : u ∈ InjTypeclass Ω ↔ PolynomialRingsChainNs4 Ω u := by
  exact ⟨fun k => core_arithmetic_eq_lem_8798 h fun y c => (k y c).symm, fun k y c => (c u k).symm⟩

theorem CoreArithmeticNs1276.core_arithmetic_le_lem_36 (h : CoreArithmeticNs1276 A X π) {G : AddSubgroup (SchemesCurvesNs36.CoreArithmeticNs1034 A)} [Finite G] : CoreArithmeticNs598.ArtinGaloisFramesNs (G.comap π) := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  refine ⟨?_, fun a => ?_⟩
  · obtain ⟨-, b, -, hb⟩ := core_arithmetic_eq_lem_9742 (n := Fin g)
    have c : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    refine (Submodule.fg_iff_addSubgroup_fg (AddSubgroup.toIntSubmodule (G.comap π))).1
      ((Submodule.fg_span (Set.finite_range fun i => (Nat.card G : ℚ)⁻¹ • b i)).of_le fun a p => ?_)
    choose z hz using hb (Nat.card G • a) (k (by
      rw [AddMonoidHom.mem_ker, map_nsmul]
      exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨π a, p⟩ : G)))))
    rw [← inv_smul_smul₀ c a, Nat.cast_smul_eq_nsmul, ← b.sum_repr (_ • a), Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [hz, smul_comm, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨n, n₀, q⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    refine ⟨n * m, mul_ne_zero n₀ m₀, ?_⟩
    rw [AddSubgroup.mem_comap, mul_nsmul, l _ q]
    exact zero_mem G

def MatrixLinearNs1496 (π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A) (σ : CoreArithmeticNs92 K) (u u' : End ℚ (PolynomialRingsStruct384 (Fin g))) (N : ℕ) : Prop :=
  ∀ a a', σ • π a = π a' → σ • π (N • u a) = π (N • u' a')

section
variable {σ τ : CoreArithmeticNs92 K} {u u' u'' v v' : End ℚ (PolynomialRingsStruct384 (Fin g))} {N N' : ℕ}

theorem MatrixLinearNs1496.left (h : MatrixLinearNs1496 π σ u u' N) (n : ℕ) : MatrixLinearNs1496 π σ u u' (N * n) := fun a a' e => by
  rw [mul_nsmul, mul_nsmul, map_nsmul, map_nsmul π n, smul_comm, h a a' e]

theorem MatrixLinearNs1496.right (h : MatrixLinearNs1496 π σ u u' N) (n : ℕ) : MatrixLinearNs1496 π σ u u' (n * N) := mul_comm N n ▸ h.left n

theorem MatrixLinearNs1496.add (h : MatrixLinearNs1496 π σ u u' N) (k : MatrixLinearNs1496 π σ v v' N) : MatrixLinearNs1496 π σ (u + v) (u' + v') N := fun a a' e => by
  simp only [LinearMap.add_apply, map_add, smul_add, h a a' e, k a a' e]

theorem MatrixLinearNs1496.mul (h : MatrixLinearNs1496 π σ u u' N) (k : MatrixLinearNs1496 π σ v v' N') : MatrixLinearNs1496 π σ (u * v) (u' * v') (N' * N) :=
  fun a a' e => by simpa only [End.mul_apply, mul_nsmul, map_nsmul u, map_nsmul u'] using h _ _ (k a a' e)

theorem CoreArithmeticNs1276.matrix_linear_exists_lem_622 (h : CoreArithmeticNs1276 A X π) (σ : CoreArithmeticNs92 K) (a : PolynomialRingsStruct384 (Fin g)) : ∃ a', σ • π a = π a' := by
  obtain ⟨m, m₀, k⟩ := (h.core_arithmetic_le_lem_36 (G := ⊥)).full a
  refine (h.combinatorics_graph_eq_lem_462 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀.bot_lt, ?_⟩)).imp fun _ => Eq.symm
  rw [smul_comm, ← map_nsmul, show π (m • a) = 0 from k, smul_zero]

theorem CoreArithmeticNs1276.matrix_linear_eq_lem_5158 (h : CoreArithmeticNs1276 A X π) (p : MatrixLinearNs1496 π σ u u' N) (q : MatrixLinearNs1496 π τ u' u'' N) : MatrixLinearNs1496 π (τ * σ) u u'' N :=
  fun a a' e => by
    obtain ⟨b, f⟩ := h.matrix_linear_exists_lem_622 σ a
    rw [mul_smul, p a b f, q b a' (by rw [← f, ← mul_smul, e])]

theorem CoreArithmeticNs1276.matrix_linear_eq_lem_8044 (h : CoreArithmeticNs1276 A X π) (n : N ≠ 0) (n' : N' ≠ 0) (p : MatrixLinearNs1496 π σ u u' N) (q : MatrixLinearNs1496 π σ u u'' N') :
    u' = u'' := by
  have k (a) : (N * N') • (u' - u'') a ∈ MatrixLinearNs2444 (Fin g) := h.ker.1 (by
    obtain ⟨b, f⟩ := h.matrix_linear_exists_lem_622 σ⁻¹ a
    have f : σ • π b = π a := by rw [← f, smul_inv_smul]
    rw [AddMonoidHom.mem_ker, LinearMap.sub_apply, nsmul_sub, map_sub, ← p.left N' b a f, q.right N b a f,
      sub_self])
  obtain ⟨-, b, -, hb⟩ := core_arithmetic_eq_lem_9742 (n := Fin g)
  refine sub_eq_zero.1 (LinearMap.ext fun a => b.ext_elem fun i => by_contra fun z => ?_)
  rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply] at z
  obtain ⟨w, e⟩ := hb _ (k ((2 * (N * N' : ℕ) * b.repr ((u' - u'') a) i : ℚ)⁻¹ • a)) i
  have c : ((N * N' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero n n')
  rw [map_nsmul, map_smul (u' - u''), map_smul b.repr, Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at e
  have : (2 * w : ℚ) = 1 := by
    rw [← e]
    field_simp
  have : 2 * w = 1 := by exact_mod_cast this
  omega

theorem CoreArithmeticNs1276.matrix_linear_ne_zero_lem_288 (h : CoreArithmeticNs1276 A X π) (u : End ℚ (PolynomialRingsStruct384 (Fin g))) : ∃ N : ℕ, N ≠ 0 ∧ ∀ a, π a = 0 → π (N • u a) = 0 := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  obtain ⟨n, n₀, q⟩ := core_arithmetic_ne_zero_lem_692 u
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a e => by rw [mul_nsmul, l _ (q a (k e))]⟩

theorem CoreArithmeticNs1276.matrix_linear_mem_lem_736 (h : CoreArithmeticNs1276 A X π) (l : u ∈ InjTypeclass X.Ω) (n : N ≠ 0) (k : ∀ a, π a = 0 → π (N • u a) = 0) :
    (∀ σ, ∃ u' ∈ InjTypeclass X.Ω, MatrixLinearNs1496 π σ u u' N) ∧ ∃ S : Finset AlgebraicNumbers, ∀ σ : CoreArithmeticNs92 K, (∀ z ∈ S, σ.1 z = z) →
      MatrixLinearNs1496 π σ u u N := by
  obtain ⟨φ, p, q⟩ := h.mvpoly_poly_exists_of_ideal_prime_lem h (ψ := N • u) ((matrix_linear_iff_of_matrix_lem_34 X.finrankDef_12.sg).1 (nsmul_mem l N)) k
  refine ⟨fun σ => ?_, (SchemesCurvesNs582.schemes_curves_mem_lem_242 p).imp fun S r σ f a a' e => ?_⟩
  · obtain ⟨ψ, r, t⟩ := h.matrix_linear_prop_of_mvpoly_poly_lem_16 h (SchemesCurvesNs582.schemes_curves_prop_lem_1668 p σ)
    refine ⟨(N : ℚ)⁻¹ • ψ, (InjTypeclass X.Ω).smul_mem ((matrix_linear_iff_of_matrix_lem_34 X.finrankDef_12.sg).2 r) _, fun a a' e => ?_⟩
    rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ N (_ • _), smul_inv_smul₀ (Nat.cast_ne_zero.2 n), ← t,
      ← e]
    change _ = σ • φ (σ⁻¹ • σ • π a)
    rw [inv_smul_smul, q]
    rfl
  · change σ • π ((N • u) a) = π ((N • u) a')
    rw [← q, ← q, ← e, r σ f]

end

theorem CoreArithmeticNs1276.arithmeticAction (h : CoreArithmeticNs1276 A X π) : ∃ α : CoreArithmeticNs92 K →* (InjTypeclass X.Ω ≃ₐ[ℚ] InjTypeclass X.Ω), Finite α.range ∧
    ∀ σ (u : InjTypeclass X.Ω), (∀ a, π a = 0 → π (u.1 a) = 0) →
      ∀ a a', σ • π a = π a' → σ • π (u.1 a) = π ((α σ u).1 a') := by
  choose N n k using fun u : InjTypeclass X.Ω => h.matrix_linear_ne_zero_lem_288 u.1
  choose f m r using fun σ (u : InjTypeclass X.Ω) => (h.matrix_linear_mem_lem_736 u.2 (n u) (k u)).1 σ
  have eq {σ} {u u' : InjTypeclass X.Ω} {N'} (n' : N' ≠ 0) (p : MatrixLinearNs1496 π σ u.1 u'.1 N') : (⟨f σ u, m σ u⟩ : InjTypeclass X.Ω) = u' :=
    Subtype.ext (h.matrix_linear_eq_lem_8044 (n u) n' (r σ u) p)
  let F (σ) : InjTypeclass X.Ω →+* InjTypeclass X.Ω :=
    { toFun := fun u => ⟨f σ u, m σ u⟩
      map_one' := eq one_ne_zero fun a a' e => by simpa using e
      map_zero' := eq one_ne_zero fun a a' _ => by simp
      map_mul' := fun u v => eq (mul_ne_zero (n v) (n u)) ((r σ u).mul (r σ v))
      map_add' := fun u v => eq (mul_ne_zero (n u) (n v)) (((r σ u).left _).add ((r σ v).right _)) }
  let F' : CoreArithmeticNs92 K →* InjTypeclass X.Ω →ₐ[ℚ] InjTypeclass X.Ω :=
    { toFun := fun σ => (F σ).toRatAlgHom
      map_one' := AlgHom.ext fun u => eq (n u) fun a a' e => by
        have := k u (a - a') (by rw [map_sub, ← e, one_smul, sub_self])
        rwa [map_sub, nsmul_sub, map_sub, sub_eq_zero, ← one_smul (CoreArithmeticNs92 K) (π _)] at this
      map_mul' := fun σ τ => AlgHom.ext fun u => eq (mul_ne_zero (n u) (n (F τ u)))
        (h.matrix_linear_eq_lem_5158 ((r τ u).left _) ((r σ (F τ u)).right _)) }
  let α := (AlgEquiv.algHomUnitsEquiv ℚ (InjTypeclass X.Ω)).toMonoidHom.comp F'.toHomUnits
  refine ⟨α, ?_, fun σ u i a a' e => ?_⟩
  · classical
    let b := Module.finBasis ℚ (InjTypeclass X.Ω)
    choose S hS using fun i => (h.matrix_linear_mem_lem_736 (b i).2 (n _) (k _)).2
    let T := Finset.univ.biUnion S
    let ρ (σ : CoreArithmeticNs92 K) (z : T) : AlgebraicNumbers := σ.1 z
    have scheme_eq_lem_284 : Function.FactorsThrough α ρ := fun σ τ e => by
      rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
      refine AlgEquiv.toLinearMap_injective (b.ext fun i => eq (n _) (hS i _ fun z p => ?_))
      exact σ.1.symm_apply_eq.2 (congrFun e ⟨z, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, p⟩⟩).symm
    refine (((Set.Finite.pi' fun z : T => MatrixLinearNs730.W.CoreArithmeticNs2938.core_arithmetic_eq_lem_16470 (K := K) z).image (Function.extend ρ α 1)).subset ?_).to_subtype
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, fun z => ⟨σ, rfl⟩, scheme_eq_lem_284.extend_apply _ σ⟩
  · obtain ⟨u', p, q⟩ := (h.matrix_linear_mem_lem_736 (N := 1) u.2 one_ne_zero (by simpa using i)).1 σ
    rw [show α σ u = ⟨u', p⟩ from eq one_ne_zero q]
    simpa using q a a' e

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
