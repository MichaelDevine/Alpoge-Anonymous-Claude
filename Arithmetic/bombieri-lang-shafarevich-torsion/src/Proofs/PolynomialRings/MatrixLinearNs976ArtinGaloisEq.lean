import Proofs.ArtinGalois.MatrixLinearNs976Up
import Proofs.MatrixLinear.MatrixLinearNs976MvpolyPolyEq
import Proofs.PolynomialRings.CoreArithmeticNs768PolynomialRings1956

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs976
open Filter MvPolynomial Set IntermediateField GT

section
variable {k K L ν : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Finite ν] {ξ : ν → K}

theorem artin_galois_eq_lem_9000 (top : adjoin k (range ξ) = ⊤) : ArtinGaloisNs k K := ⟨(finite_range ξ).toFinset, by rw [Finite.coe_toFinset]; exact top⟩

theorem matrix_linear_eq_lem_10552 {S : Set L} (h : adjoin k S = ⊤) : Algebra.IsAlgebraic (adjoin k S) L :=
  ⟨fun z => isAlgebraic_algebraMap (⟨z, h.ge trivial⟩ : adjoin k S)⟩

theorem prime_spectrum_ideal_norm_ideal_le_lem_2 [CharZero k] (sub : UniformBounds.IsMatrixLinearEqPred912) {η : ν → L} (t : adjoin k (range ξ) = ⊤) (t' : adjoin k (range η) = ⊤)
    (h : ∀ P : MvPolynomial ν k, aeval ξ P = 0 ↔ aeval η P = 0) (g : GeneralType k K) : GeneralType k L := by
  obtain ⟨j, rfl⟩ := hom t h
  exact sub k k L K j g (artin_galois_eq_lem_9000 t') (matrix_linear_eq_lem_10552 (top_le_iff.1 (t'.ge.trans (adjoin.mono _ _ _ (range_comp_subset_range _ _)))))

omit [Finite ν] in
theorem matrix_linear_eq_lem_9180 (ξ : ν → K) (P : MvPolynomial ν k) :
    aeval (fun i => (⟨ξ i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (range ξ))) P = 0 ↔ aeval ξ P = 0 :=
  (mvpoly_poly_iff_lem_60 (adjoin k (range ξ)).val (fun i => ⟨ξ i, subset_adjoin k _ ⟨i, rfl⟩⟩) P).symm

theorem mvpoly_poly_iff_lem_142 [CharZero k] (sub : UniformBounds.IsMatrixLinearEqPred912) (t : adjoin k (range ξ) = ⊤) : GeneralType k (adjoin k (range ξ)) ↔ GeneralType k K :=
  ⟨prime_spectrum_ideal_norm_ideal_le_lem_2 sub (polynomial_rings_eq_lem_6746 ξ) t (matrix_linear_eq_lem_9180 ξ), prime_spectrum_ideal_norm_ideal_le_lem_2 sub t (polynomial_rings_eq_lem_6746 ξ) fun P => (matrix_linear_eq_lem_9180 ξ P).symm⟩

def PolynomialRingsNs280 (S : Set (MvPolynomial ν k)) (g : Prop) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : ν → L), adjoin k (range ξ) = ⊤ ∧ CoreArithmeticNs4008 S ξ ∧ (GeneralType k L ↔ g)

variable {S : Set (MvPolynomial ν k)} {g g' : Prop}

omit [Finite ν] in
theorem CoreArithmeticNs4008.matrix_det_sum_eq_lem (h : CoreArithmeticNs4008 S ξ) (e : GeneralType k (adjoin k (range ξ)) ↔ g) : PolynomialRingsNs280 S g :=
  ⟨_, _, _, _, polynomial_rings_eq_lem_6746 ξ, fun P => (matrix_linear_eq_lem_9180 ξ P).trans (h P), e⟩

theorem PolynomialRingsNs280.matrix_linear_eq_of_mvpoly_poly_lem_8 [CharZero k] (sub : UniformBounds.IsMatrixLinearEqPred912) (a : PolynomialRingsNs280 S g) (b : PolynomialRingsNs280 S g') : g ↔ g' := by
  obtain ⟨K, _, _, ξ, t, p, e⟩ := a
  obtain ⟨L, _, _, η, t', p', e'⟩ := b
  exact e.symm.trans (Iff.trans ⟨prime_spectrum_ideal_norm_ideal_le_lem_2 sub t t' fun P => (p P).trans (p' P).symm, prime_spectrum_ideal_norm_ideal_le_lem_2 sub t' t fun P => (p' P).trans (p P).symm⟩ e')

variable [CharZero k] [IsAlgClosed k] (sub : UniformBounds.IsMatrixLinearEqPred912) (down : UniformBounds.MatrixLinearNs2428) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (F : Type) [Field F] [Algebra k F] [IsAlgClosed F]
include sub down sum_iff_lem_44

theorem PolynomialRingsNs280.ext (a : PolynomialRingsNs280 S g) : PolynomialRingsNs280 (MvPolynomial.map (algebraMap k F) '' S) g := by
  obtain ⟨K, _, _, ξ, top, p, e⟩ := a
  obtain ⟨L, _, _, _, _, j, fr⟩ := sum_iff_lem_44.2 k K (artin_galois_eq_lem_9000 top) F
  have le : adjoin k (range ξ) ≤ ((adjoin F (range (j ∘ ξ))).restrictScalars k).comap j :=
    adjoin_le_iff.2 (range_subset_iff.2 fun i => subset_adjoin F (range (j ∘ ξ)) ⟨i, rfl⟩)
  have t' : adjoin F (range (j ∘ ξ)) = ⊤ := top_le_iff.1 (fr.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => le (top.ge trivial))))
  exact ⟨L, _, _, j ∘ ξ, t', p.ext j (sum_iff_lem_44.1 k F L K j (artin_galois_eq_lem_9000 top) polynomial_rings_eq_lem_2166 fr).2.1,
    Iff.trans ⟨down k F L K j (artin_galois_eq_lem_9000 top) fr, fun g => sub k F L K j g (artin_galois_eq_lem_9000 t') (matrix_linear_eq_lem_10552 fr.1)⟩ e⟩

theorem PolynomialRingsNs280.tensor_liouville_le_lem_2 (a : PolynomialRingsNs280 (MvPolynomial.map (algebraMap k F) '' S) g) : PolynomialRingsNs280 S g := by
  obtain ⟨L, _, _, ξ, -, p, -⟩ := id a
  let := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L := .of_algebraMap_eq' rfl
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  exact p.tensor_liouville_le_lem_2.matrix_det_sum_eq_lem (((p.tensor_liouville_le_lem_2.matrix_det_sum_eq_lem Iff.rfl).ext sub down sum_iff_lem_44 F).matrix_linear_eq_of_mvpoly_poly_lem_8 sub a)
end

section
variable {Q k k' ι ν : Type} [Field Q] [CharZero Q] [Field k] [Field k'] [Algebra Q k] [Algebra Q k'] [IsAlgClosed k] [IsAlgClosed k'] [Finite ν]
  {T : Set (MvPolynomial (ι ⊕ ν) Q)} {g : Prop} (sub : UniformBounds.IsMatrixLinearEqPred912) (down : UniformBounds.MatrixLinearNs2428) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144)
include sub down sum_iff_lem_44

theorem matrix_linear_eq_lem_192 (φ : k →ₐ[Q] k') (z : ι → k) : PolynomialRingsNs280 (IsSuppAbsLePred (φ ∘ z) '' T) g ↔ PolynomialRingsNs280 (IsSuppAbsLePred z '' T) g := by
  let := (φ : k →+* k').toAlgebra
  have := charZero_of_injective_algebraMap (algebraMap Q k).injective
  have e : IsSuppAbsLePred (φ ∘ z) '' T = MvPolynomial.map (algebraMap k k') '' (IsSuppAbsLePred z '' T) := by
    rw [image_image]
    exact image_congr fun A _ => (mvpoly_poly_eq_lem_1984 φ z A).symm
  rw [e]
  exact ⟨PolynomialRingsNs280.tensor_liouville_le_lem_2 sub down sum_iff_lem_44 k', PolynomialRingsNs280.ext sub down sum_iff_lem_44 k'⟩

theorem core_arithmetic_eq_lem_90 {c : ι → k} {c' : ι → k'} (h : ∀ P : MvPolynomial ι Q, aeval c P = 0 ↔ aeval c' P = 0) (a : PolynomialRingsNs280 (IsSuppAbsLePred c '' T) g) :
    PolynomialRingsNs280 (IsSuppAbsLePred c' '' T) g := by
  obtain ⟨M, _, _, _, z, φ, φ', rfl, rfl⟩ := MvpolyPolyStruct6 h
  exact (matrix_linear_eq_lem_192 sub down sum_iff_lem_44 φ' z).2 ((matrix_linear_eq_lem_192 sub down sum_iff_lem_44 φ z).1 a)
end

theorem low (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (model : UniformBounds.IsMatrixLinearExistsPred516) (cert : UniformBounds.IsCardLePred120) {k F G E σ κ : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Field G] [Field E]
    {B : ℕ → Type} [∀ n, Field (B n)] {ϖ : (∀ n, B n) →+* G} [∀ n, Algebra k (B n)] [Algebra F E] {π : (ℕ → k) →+* F} (l : MatrixLinearNs2860 π) (prop_fld_1360 : MatrixLinearNs2860 ϖ)
    (ρ : E →+* G) (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) {ξ : ∀ n, σ → B n} [Finite σ] [Fintype κ]
    {y : σ → E} (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) (top : ∀ n, adjoin k (range (ξ n)) = ⊤) {e : κ → σ}
    (b : IsTranscendenceBasis F (y ∘ e)) (tb : ∀ᶠ n in hyperfilter ℕ, IsTranscendenceBasis k (ξ n ∘ e)) (g : GeneralType F E) :
    ∃ n, GeneralType k (B n) := by
  classical
  obtain ⟨D, hD, -⟩ := (matrixLinearDef_1116 F E g.1 κ _ b).1
  obtain ⟨M, x, θ, m, N, finrankDef_12⟩ := model F E g.1 κ _ D hD g
  have this (n) : ∃ D' : κ → Derivation k (B n) (B n), IsTranscendenceBasis k (ξ n ∘ e) → ArtinGaloisNs1316 (ξ n ∘ e) D' := by
    by_cases c : IsTranscendenceBasis k (ξ n ∘ e)
    · exact (matrixLinearDef_1116 k (B n) (artin_galois_eq_lem_9000 (top n)) κ _ c).1.exists.imp fun _ p _ => p
    · exact ⟨0, fun p => (c p).elim⟩
  choose D' hD' using this
  have r (a) (u : E) (f) (p : ϖ f = ρ u) : ρ (D a u) = ϖ fun n => D' n a (f n) := by
    let := ρ.toAlgebra
    let := (ρ.comp (algebraMap F E)).toAlgebra
    have : IsScalarTower F E G := .of_algebraMap_eq' rfl
    choose Δ hΔ using fun a => matrix_linear_eq_lem_9720 l prop_fld_1360 ρ h (fun _ => rfl) fun n => D' n a
    refine (CoreArithmeticNs768.tensor_liouville_le_lem_2 b hD.dual (D' := Δ) (fun a c => (congrArg (Δ a) (hy (e c))).trans ((hΔ a _).trans
      (((prop_fld_1360.eq _ (if a = c then 1 else 0)).2 (tb.mono fun n q => ((hD' n q).dual a c).trans ?_)).trans ?_))) a u).symm.trans
        ((congrArg (Δ a) p.symm).trans (hΔ a f))
    · split_ifs <;> rfl
    · split_ifs <;> simp
  choose x' hx using fun i => prop_fld_1360.combinatorics_graph_eq_lem_462 (ρ (x i))
  obtain ⟨θ', hθ⟩ := prop_fld_1360.combinatorics_graph_eq_lem_462 (ρ θ)
  have matrixLinearDef_1608 : CoreArithmeticNs3798 ϖ ρ (coreArithmeticDef_62 F x) fun n => coreArithmeticDef_62 k fun i => x' i n :=
    ⟨_, inferInstance, x, fun n i => x' i n, rfl, fun _ => rfl, fun i => (hx i).symm⟩
  have matrix_linear_eq_lem_2540 : CoreArithmeticNs3798 ϖ ρ (ArtinGaloisNs2734 F (fun a => D a) x) fun n => ArtinGaloisNs2734 k (fun a => D' n a) fun i => x' i n :=
    ⟨Option κ → Fin M, inferInstance, fun J => deriv_dvd_lem (fun a => D a) (x ∘ J), fun n J => deriv_dvd_lem (fun a => D' n a) ((fun i => x' i n) ∘ J), rfl,
      fun _ => rfl, fun J => det_eq_of_matrix_lem_260 ρ fun a c => by
        cases a with
        | none => exact (hx _).symm
        | some a => exact r a _ _ (hx _)⟩
  have c1 := matrix_linear_eventually_of_submodule_lem l prop_fld_1360 ρ h ((CoreArithmeticNs3798.mvpoly_poly_eq_lem hθ.symm).mul (matrixLinearDef_1608.pow _)) ((matrix_linear_eq_lem_2540.pow _).mul (matrixLinearDef_1608.pow _)) finrankDef_12.cert
  have mem (a) (f) (p : a ∈ insert 1 (range (y ∘ e))) (q : ρ a = ϖ f) : ∀ᶠ n in hyperfilter ℕ, f n ∈ range fun i => x' i n := by
    obtain ⟨i, rfl⟩ := finrankDef_12.mem p
    exact ((prop_fld_1360.eq _ _).1 ((hx i).trans q)).mono fun n z => ⟨i, z⟩
  have c2 := mem 1 1 (.inl rfl) ((map_one ρ).trans (map_one ϖ).symm)
  have matrix_linear_eq_lem_12938 := eventually_all.2 fun a => mem _ _ (.inr ⟨a, rfl⟩) (hy (e a))
  have combinatoricsGraphDef_634 := eventually_all.2 fun i => matrix_linear_eventually_lem_12 l prop_fld_1360 ρ h (ξ := fun n i => x' i n) (fun i => (hx i).symm) (finrankDef_12.top.ge trivial) (hy i)
  have combinatoricsGraphDef_290 := Ultrafilter.eventually_not.2 fun z => finrankDef_12.ne ((map_eq_zero ρ).1 (hθ.symm.trans ((prop_fld_1360.ker θ').2 z)))
  obtain ⟨n, ⟨p0, p1, p2⟩, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := ((tb.and (c1.and c2)).and (matrix_linear_eq_lem_12938.and (combinatoricsGraphDef_634.and combinatoricsGraphDef_290))).exists
  exact ⟨n, (cert k (B n) (artin_galois_eq_lem_9000 (top n)) κ _ (D' n) (hD' n p0) M (fun i => x' i n) (θ' n) m N ⟨insert_subset p2 (range_subset_iff.2 core_arithmetic_ne_zero_lem_70),
    top_le_iff.1 ((top n).ge.trans (adjoin_le_iff.2 (range_subset_iff.2 matrix_linear_le_lem_512))), core_arithmetic_iff_lem_736, finrankDef_12.pos, p1⟩).1⟩

theorem convexMeasureDef_2 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sub : UniformBounds.IsMatrixLinearEqPred912) (model : UniformBounds.IsMatrixLinearExistsPred516) (cert : UniformBounds.IsCardLePred120) (lin_indep_exists_lem : UniformBounds.IsArtinGaloisExistsPred78) {Q k ι ν : Type} [Field Q] [CharZero Q] [Field k]
    [Algebra Q k] [IsAlgClosed k] [Finite ι] [Fintype ν] {T : Set (MvPolynomial (ι ⊕ ν) Q)} {g : Prop} {c : ℕ → ι → k}
    (a : ∀ n, PolynomialRingsNs280 (IsSuppAbsLePred (c n) '' T) g) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra Q F) (z : ι → F),
      (∀ P : MvPolynomial ι Q, aeval z P = 0 ↔ ∀ᶠ n in hyperfilter ℕ, aeval (c n) P = 0) ∧ PolynomialRingsNs280 (IsSuppAbsLePred z '' T) g := by
  choose B schemesCurvesDef_832 core_arithmetic_mem_lem_248 ξ top gp e using a
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, prop_fld_1360, h, hk, hy, t⟩ := ArtinGaloisStruct232 k ξ
  have := charZero_of_injective_algebraMap (algebraMap Q k).injective
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨_, hq⟩ : ∃ _ : Algebra Q F, ∀ r, algebraMap Q F r = π fun _ => algebraMap Q k r :=
    ⟨((algebraMap k F).comp (algebraMap Q k)).toAlgebra, fun r => hk _⟩
  obtain ⟨p, pt⟩ := mvpoly_poly_eq_zero_lem_164 l prop_fld_1360 ρ h hq hy gp
  obtain ⟨κ, _, u, -, b⟩ := InjStruct64 t
  exact ⟨F, _, l.submodule_mem_lem_6, _, fun i => π fun n => c n i, l.artin_galois_eventually_lem_82 (RingHom.id F) (γ := algebraMap Q F) (g := fun _ => algebraMap Q k) hq
    (z := c) (y := fun i => π fun n => c n i) fun _ => rfl, E, _, _, y, t, p,
    fun q => (low matrixLinearDef_1116 model cert l prop_fld_1360 ρ h hy top b (matrix_linear_eventually_of_mvpoly_poly_lem_2 l prop_fld_1360 ρ h hy top pt b) q).elim fun n => (e n).1,
    fun q => (mvpoly_poly_iff_lem_142 sub t).1 (artin_galois_prop_lem_1510 sub lin_indep_exists_lem l prop_fld_1360 ρ h hk hy pt id (fun _ => rfl) fun n => (mvpoly_poly_iff_lem_142 sub (top n)).2 ((e n).2 q))⟩

theorem computable_eq_lem_6 : UniformBounds.IsArtinGaloisEqPred2040 := by
  intro matrixLinearDef_1116 sub down sum_iff_lem_44 model cert lin_indep_exists_lem _ ι ν _ _ T p hp
  by_contra H
  obtain ⟨s, s0, hs⟩ := mvpoly_poly_exists_lem_2 p hp
  obtain ⟨M, _, _, _, hM⟩ := threeSiteGhzOrWittVar ℚ ι
  have key (g : Prop) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra ℚ F) (z : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval z P = 0 ↔ P ∈ p) ∧ PolynomialRingsNs280 (IsSuppAbsLePred z '' T) ¬ g := by
    have this (n) : ∃ c : ι → M, (∀ P ∈ p, aeval c P = 0) ∧ aeval c (s n) ≠ 0 ∧ PolynomialRingsNs280 (IsSuppAbsLePred c '' T) ¬ g := by
      by_contra z
      refine H ⟨s n, s0 n, g, fun k _ _ _ c c1 c2 L _ _ ξ hξ => by_contra fun w => ?_⟩
      obtain ⟨c', e⟩ := hM k c
      refine z ⟨c', fun P m => (e P).1 (c1 P m), mt (e _).2 c2, core_arithmetic_eq_lem_90 sub down sum_iff_lem_44 e (CoreArithmeticNs4008.matrix_det_sum_eq_lem (ξ := ξ) (fun P => (hξ P).trans ?_)
        (iff_not_comm.1 (not_iff.1 w).symm))⟩
      simp only [forall_mem_image, matrix_linear_eq_of_mvpoly_poly_lem_550]
      exact forall_congr' fun x => ⟨fun a b => a fun A m => b m, fun a b => a fun A m => b A m⟩
    choose c c1 c2 matrix_linear_eq_lem_12938 using this
    obtain ⟨F, _, _, _, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := convexMeasureDef_2 matrixLinearDef_1116 sub model cert lin_indep_exists_lem matrix_linear_eq_lem_12938
    refine ⟨F, inferInstance, inferInstance, inferInstance, z, fun P => (matrix_linear_mem_lem_1776 P).trans ⟨fun a => by_contra fun w => ?_, fun m => .of_forall fun n => c1 n P m⟩, matrix_linear_ne_zero_lem_38⟩
    obtain ⟨m, hm⟩ := hs P w
    obtain ⟨n, q, r⟩ := (a.and (mvpoly_poly_eventually_lem_2 m)).exists
    obtain ⟨R, e⟩ := hm n r
    exact c2 n (by rw [e, map_mul, q, zero_mul])
  obtain ⟨F, _, _, _, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := key True
  obtain ⟨F', _, _, _, z', abelianHeightsDef_260, complexAnalyticDef_38⟩ := key False
  have := charZero_of_injective_algebraMap (algebraMap ℚ F').injective
  exact ((core_arithmetic_eq_lem_90 sub down sum_iff_lem_44 (fun P => (matrix_linear_mem_lem_1776 P).trans (abelianHeightsDef_260 P).symm) matrix_linear_ne_zero_lem_38).matrix_linear_eq_of_mvpoly_poly_lem_8 sub complexAnalyticDef_38).2 not_false trivial

end UniformBounds.MatrixLinearNs976
