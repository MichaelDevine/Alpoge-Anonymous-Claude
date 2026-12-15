import Proofs.MatrixLinear.MatrixLinearNs44SubmoduleAbsExists
import Proofs.CoreArithmetic.MatrixLinearNs44CoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearNs160CardAbsLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44
open Matrix Set PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (PolynomialRingsDegreesNs ArtinGaloisNs4)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2)

section
variable {ι : Type} {x y z : ι → ℂ} {d : ℕ} {σ : ℂ ≃+* ℂ}
theorem matrix_linear_eq_lem_3008 (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem matrix_linear_eq_lem_12252 (h : ConvexMeasureNs1122 x y) (h' : ConvexMeasureNs1122 y z) : ConvexMeasureNs1122 x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem matrix_linear_eq_lem_1584 (x0 : x ≠ 0) (sumDef_200 : y ≠ 0) (h : ∀ i j, x i * y j = x j * y i) : ConvexMeasureNs1122 x y := by
  obtain ⟨i, a⟩ := Function.ne_iff.1 x0
  have e : y = (y i / x i) • x := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_comm, ← h, mul_div_cancel_left₀ _ a]
  exact ⟨_, fun b => sumDef_200 (by rw [e, b, zero_smul]), e⟩
def CoreArithmeticNs3204 (K : Set ℂ) (d : ℕ) (x : ι → ℂ) : Prop :=
  ∃ Q : Finset (ι → ℂ), Q.card ≤ d ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∃ w ∈ Q, ConvexMeasureNs1122 (fun i => σ (x i)) w
theorem matrix_linear_exists_lem_382 {s : Set ℂ} (x0 : x ≠ 0) (h : PolynomialRingsDegreesNs (Subfield.closure s) d x) : CoreArithmeticNs3204 s d x := by
  classical
  obtain ⟨L, _, l, m⟩ := h
  obtain ⟨j, a⟩ := Function.ne_iff.1 x0
  refine ⟨Finset.univ.image fun (φ : L →ₐ[Subfield.closure s] ℂ) i => φ ⟨_, m j i⟩,
    Finset.card_image_le.trans ((AlgHom.card _ L ℂ).le.trans l), fun σ k => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ
      ⟨σ.toRingHom.comp L.val.toRingHom, fun r =>
        (Subfield.closure_le (t := RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ))).2 k r.2⟩),
      (σ (x j))⁻¹, inv_ne_zero ((map_ne_zero σ).2 a), funext fun i => ?_⟩⟩
  exact (map_div₀ σ _ _).trans (div_eq_inv_mul _ _)
variable [Fintype ι]
theorem artin_galois_mem_lem_454 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (s : Finset ℂ) (x0 : x ≠ 0) {R : Set (ι → ℂ)} (r : R.Countable)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ w ∈ R, ConvexMeasureNs1122 (fun i => σ (x i)) w) :
    ∃ d, PolynomialRingsDegreesNs (Subfield.closure (s : Set ℂ)) d x ∧ (d : ℕ∞) ≤ R.encard := by
  obtain ⟨-, b, c⟩ := a2 (Subfield.closure (s : Set ℂ)) (Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨d, τ, c1, -, c2, matrix_linear_eq_lem_12938⟩ := c ι x x0 fun i j => b _ ((r.image fun w => w j / w i).mono fun _ ⟨σ, k, e⟩ => by
    obtain ⟨_, u, t, t0, rfl⟩ := h σ fun z m => k z (Subfield.subset_closure m)
    exact ⟨_, u, (mul_div_mul_left _ _ t0).trans (e.trans (map_div₀ σ _ _)).symm⟩)
  choose w u k using fun i => h (τ i) fun z m => c1 i z (Subfield.subset_closure m)
  refine ⟨d, c2, ?_⟩
  simpa using encard_le_encard_of_injOn (s := univ) (f := w) (fun i _ => u i)
    fun i _ j _ e => matrix_linear_eq_lem_12938 i j (matrix_linear_eq_lem_12252 (k i) (matrix_linear_eq_lem_3008 (e ▸ k j)))
theorem mvpoly_poly_supp_le_lem_74 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) {s : Finset ℂ} (x0 : x ≠ 0) (h : CoreArithmeticNs3204 s d x) : PolynomialRingsDegreesNs (Subfield.closure (s : Set ℂ)) d x := by
  obtain ⟨Q, q, h⟩ := h
  obtain ⟨e, ⟨L, a, b, c⟩, l⟩ := artin_galois_mem_lem_454 a2 s x0 Q.countable_toSet h
  rw [encard_coe_eq_coe_finsetCard, Nat.cast_le] at l
  exact ⟨L, a, b.trans (l.trans q), c⟩
theorem artin_galois_exists_lem_6 {T : Type} [Finite T] (H : Submodule ℂ (ι → ℂ)) (w : T → ι → ℂ) (h : ∀ a ∈ H, ∃ t, ∑ i, a i * w t i = 0) :
    ∃ t, ∀ a ∈ H, ∑ i, a i * w t i = 0 :=
  (Subspace.exists_eq_top_of_iUnion_eq_univ (p := fun t => (LinearMap.ker (Fintype.linearCombination ℂ (w t))).comap H.subtype)
    (eq_univ_of_forall fun a => mem_iUnion.2 (h a a.2))).imp fun _ e a u => e.ge (x := ⟨a, u⟩) trivial
end
theorem abelian_heights_eq_lem_8 {G : Type} [Group G] {Λ H : Subgroup G} (f : (Λ.subgroupOf H).FiniteIndex) :
    ∃ T : Finset G, (∀ t ∈ T, t ∈ H) ∧ ∀ γ ∈ H, ∃ t ∈ T, ∃ s ∈ Λ, γ = s * t := by
  refine ⟨(finite_range fun a : H ⧸ Λ.subgroupOf H => a.out⁻¹.1).toFinset, fun t u => ?_, fun γ g => ?_⟩
  · obtain ⟨a, rfl⟩ := (Finite.mem_toFinset _).1 u
    exact a.out⁻¹.2
  · obtain ⟨ρ, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf H) ⟨γ, g⟩⁻¹
    exact ⟨_, (Finite.mem_toFinset _).2 ⟨_, congrArg (fun a : H => a⁻¹.1) e⟩, ρ.1.1, ρ.2, by simp⟩
theorem matrix_linear_prop_of_abs_lem_10 {n : ℕ} {U : MatrixLinearNs1520 n} {X H : ℕ} (h : MatrixLinearNs1724 U X) {γ : matrixLinearDef_768 n} (b : ∀ i j, |γ.1 i j| ≤ H) :
    MatrixLinearNs1724 (U.map (submoduleDef_162 γ).mulVecLin) (n * (H * X)) := Submodule.map_le_iff_le_comap.2 (MatrixLinearNs1450.propIndicator h fun a m c =>
  Submodule.subset_span ⟨⟨_, m, rfl⟩, γ.1 *ᵥ a, (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ a).symm, fun i => MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 (b i) c⟩)

variable {D : PolynomialRingsNs280} {Γ Λ : Subgroup (matrixLinearDef_768 D.n)} {ι κ : Type} [Fintype ι] [Fintype κ] {u : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ} {k : ℕ}
  {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (v : ConvexMeasureNs1330)
include v
theorem matrix_linear_eq_lem_4008 {γ} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1) {y} (m : y ∈ D.X) : D.submoduleDef_14 (arithmeticAction γ y) = (D.submoduleDef_14 y).map (submoduleDef_162 γ).mulVecLin := by
  have := (v.complex_analytic_eq_lem_634 D D _ _ y ((v.lv D 1).2 γ (polynomial_rings_eq_lem_90 v.lv g)) (submodule_eq_zero_lem_40 m).1).2.2.2.1
  rwa [WittSubspaceNs26.matrix_linear_eq_lem_8040] at this
theorem sum_exists_of_submodule_lem_4 (f : IsNcardAbsEqZeroPred D 3 Λ) (l : ∀ i, CoreArithmeticNs1810 D Λ k fun y => u y i) {y} (m : y ∈ D.X) (H : Submodule ℂ (ι → ℂ))
    (h : ∀ a ∈ H, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∑ i, a i * u (arithmeticAction γ y) i = 0) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ a ∈ H, ∑ i, a i * u (arithmeticAction γ y) i = 0 := by
  obtain ⟨T, t, r⟩ := abelian_heights_eq_lem_8 f.2
  obtain ⟨γ, e⟩ := artin_galois_exists_lem_6 H (fun t : T => u (arithmeticAction t.1 y)) fun a w => by
    obtain ⟨γ, g, e⟩ := h a w
    obtain ⟨β, b, s, c, rfl⟩ := r γ g
    have o := polynomial_rings_mem_lem_578 v.lv (t β b) m
    simp only [core_arithmetic_eq_lem_24950, fun i => l i s c _ o, mul_left_comm (a _), ← Finset.mul_sum] at e
    exact ⟨⟨β, b⟩, (mul_eq_zero.1 e).resolve_left (pow_ne_zero _
      (((v.nu D).2 _ le_rfl).mvpoly_poly_matrix_exists_lem_12 ⟨s, matrix_linear_iff_lem_886 v.lv (polynomial_rings_eq_lem_90 v.lv (f.1 c))⟩ o))⟩
  exact ⟨_, t _ γ.2, e⟩
variable (norm_sum_eq_lem_28 : MatrixLinearNs2598) (ar : SchemesCurvesGaloisNs D.L D.y₀ Γ) (c : SchemesCurvesNs954 D Γ k u)
include norm_sum_eq_lem_28 ar c
theorem val_exists_lem_92 (B : D.Base 3 θ 𝒯) : ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∀ p p', ArtinGaloisNs4 D.X θ σ p p' →
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ConvexMeasureNs1122 (fun i => σ (u p i)) (u (arithmeticAction γ p')) := by
  classical
  obtain ⟨-, Λ, le, -, f, -⟩ := (v.primeDef_258 D).2 Γ ar
  have l : ∀ i, CoreArithmeticNs1810 D Λ k fun y => u y i := fun i γ g => (c.finrankDef_12 i).2 γ (le g)
  obtain ⟨N, h⟩ := norm_sum_eq_lem_28 D 3 κ θ 𝒯 three_pos dvd_rfl B Λ k f
  obtain ⟨P, p1, p2⟩ := h ι (fun i y => u y i) fun i => ⟨(c.finrankDef_12 i).1, l i⟩
  refine ⟨P.support.biUnion fun m => (P.coeff m).coeffs, fun σ fx p p' ⟨m, m', t, _, e⟩ => ?_⟩
  have q : map (eval (θ p')) P = t ^ N • map σ.toRingHom (map (eval (θ p)) P) := MvPolynomial.ext _ _ fun j => by
    rw [coeff_smul, coeff_map, coeff_map, coeff_map, e, polynomial_rings_eq_of_mvpoly_poly_lem_856 (p1 j), map_eval,
      show map σ.toRingHom (P.coeff j) = P.coeff j from MvPolynomial.ext _ _ fun i => (coeff_map _ _ _).trans ?_]
    · rfl
    · by_cases z : (P.coeff j).coeff i = 0
      · rw [z, map_zero]
      · exact fx _ (Finset.mem_biUnion.2 ⟨j, mem_support_iff.2 fun o => z (by simp [o]), coeff_mem_coeffs i z⟩)
  obtain ⟨γ, g, o⟩ := sum_exists_of_submodule_lem_4 v f l m' (LinearMap.ker (Fintype.linearCombination ℂ fun i => σ (u p i))) fun a w => (p2 a p' m').1 (by
    have := (p2 (fun i => σ.symm (a i)) p m).2 ⟨1, one_mem _, σ.injective (by
      simpa [core_arithmetic_eq_lem_248, Fintype.linearCombination_apply] using w)⟩
    rw [q, smul_eval, show a = σ.toRingHom ∘ fun i => σ.symm (a i) from funext fun i => (σ.apply_symm_apply _).symm,
      ← map_eval, this, map_zero, mul_zero])
  refine ⟨γ, g, matrix_linear_eq_lem_1584 (fun z => c.ne p m (funext fun i => (map_eq_zero σ).1 (congrFun z i))) (c.ne _ (polynomial_rings_mem_lem_578 v.lv g m'))
    fun i j => sub_eq_zero.1 ?_⟩
  have := o (Pi.single j (σ (u p i)) - Pi.single i (σ (u p j))) (by simp [mul_comm])
  simpa only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using this
theorem matrix_linear_exists_lem_312 (S : WittSubspaceNs1120) : ∃ s : Finset ℂ, ∀ p ∈ D.X, D.sd p = 0 → ∃ d, PolynomialRingsDegreesNs (Subfield.closure (s : Set ℂ)) d (u p) := by
  classical
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have t := (v.t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2
  obtain ⟨s, h⟩ := val_exists_lem_92 v norm_sum_eq_lem_28 ar c B
  have : Countable (CoreArithmeticNs1920 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrixLinearDef_768 D.n) := Units.val_injective.countable
  refine ⟨insert ((S.C D).ζ 3) s, fun p m z => (artin_galois_mem_lem_454 v.a2 _ (c.ne p m) (((v.abs_subset_lem D).1.prod countable_univ).image
    fun q : _ × matrixLinearDef_768 D.n => u (arithmeticAction q.2 q.1)) fun σ fx => ?_).imp fun _ => And.left⟩
  obtain ⟨p', a, b⟩ := (v.spec S D).galois_mem_lem_4 σ (fx _ (Finset.mem_insert_self _ _)) p m
  obtain ⟨γ, -, o⟩ := h σ (fun z w => fx z (Finset.mem_insert_of_mem w)) p p' a
  rw [(t p m).2.1, (t p' a.2.1).2.1, z] at b
  exact ⟨_, ⟨(p', γ), ⟨((v.abs_subset_lem D).2.1 p' a.2.1).2 b, trivial⟩, rfl⟩, o⟩
theorem galois_mem_lem_4 (ms : IsCoreArithmeticLePred84) {S : WittSubspaceNs1120} (artinGaloisDef_132 : IsArtinGaloisEqPred1432 S) (s : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ p ∈ D.X, CoreArithmeticNs3204 s d (u p) →
    ∃ γ ∈ Γ, MatrixLinearNs1724 (D.submoduleDef_14 (arithmeticAction γ p)) ((d + 2) ^ e) := by
  classical
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have t0 := (v.t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2
  have a := norm_abs_le_lem_8 v B
  obtain ⟨s₁, h⟩ := val_exists_lem_92 v norm_sum_eq_lem_28 ar c B
  obtain ⟨g1, Λ, le, f1, f, -⟩ := (v.primeDef_258 D).2 Γ ar
  obtain ⟨R, r1, r2⟩ := abelian_heights_eq_lem_8 (Λ := Λ) (H := Γ) ⟨fun z => f1.2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right g1 z)⟩
  obtain ⟨c₁, k₁, artinGaloisDef_132⟩ := v.matrix_linear_le_lem_512 _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (artinGaloisDef_132 D) (insert ((S.C D).ζ 3) (s ∪ s₁))
  obtain ⟨c₀, PP, c0, re⟩ := v.re D
  choose C artin_galois_le_lem_820 using fun P => MatrixLinearNs160.abs_exists_lem_68 v.artin_galois_le_lem_820 (D := D) P c0
  obtain ⟨m, ms⟩ := ms D
  obtain ⟨-, T, t1, t2⟩ := ar
  obtain ⟨H, hH⟩ := ((t1.prod finite_univ).image fun q : _ × Fin D.n × Fin D.n => (q.1⁻¹.1 q.2.1 q.2.2).natAbs).bddAbove
  obtain ⟨e, he⟩ := MatrixLinearNs1450.polynomialRingsDef_2 (.C D.n * (.C H * (.C (PP.sup C) * (.C c₁ * (.X * .C R.card) ^ k₁) ^ 2 + .C 2) ^ m))
  refine ⟨e, fun d p i ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ => ?_⟩
  obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := artinGaloisDef_132 (d * R.card) p i (mvpoly_poly_supp_le_lem_74 v.a2 (B.model.ne p i) ⟨(Q ×ˢ R).image fun w =>
    (S.C D).θ 3 (arithmeticAction w.2 (Classical.epsilon fun z => z ∈ D.X ∧ ConvexMeasureNs1122 w.1 (u z))), Finset.card_image_le.trans
      ((Finset.card_product _ _).le.trans (Nat.mul_le_mul_right _ witt_subspace_eq_lem_336)), fun σ fx => by
    obtain ⟨p', b, -⟩ := (v.spec S D).galois_mem_lem_4 σ (fx _ (by simp)) p i
    obtain ⟨γ, g, o⟩ := h σ (fun z w => fx z (by simp [w])) p p' b
    obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := core_arithmetic_exists_lem_182 σ fun z w => fx z (by simp [w])
    have o' := matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_3008 complexAnalyticDef_38) o
    obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := Classical.epsilon_spec (p := fun z => z ∈ D.X ∧ ConvexMeasureNs1122 w (u z)) ⟨_, polynomial_rings_mem_lem_578 v.lv g b.2.1, o'⟩
    obtain ⟨β, j, _, rfl, y⟩ := c.sep _ matrix_linear_mem_lem_1776 _ (polynomial_rings_mem_lem_578 v.lv g b.2.1) (matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_3008 matrix_linear_ne_zero_lem_38) o')
    obtain ⟨t, mvpolyPolyDef_950, l, core_arithmetic_eq_lem_9840, rfl⟩ := r2 β j
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product abelianHeightsDef_260 mvpolyPolyDef_950), matrix_linear_eq_lem_12252 b.2.2
      ((B.sep _ b.2.1 _ (polynomial_rings_mem_lem_578 v.lv (g1 (r1 t mvpolyPolyDef_950)) matrix_linear_mem_lem_1776)).2 ⟨_, mul_mem (inv_mem (f.1 core_arithmetic_eq_lem_9840)) g,
        ((core_arithmetic_eq_lem_24950 _ _ _).trans ((congrArg (arithmeticAction l⁻¹) (y.trans (core_arithmetic_eq_lem_24950 _ _ _))).trans (matrix_linear_eq_lem_4446 _ _))).symm⟩)⟩⟩)
  obtain ⟨δ, g, P, j, r⟩ := re p i
  have o := t0 _ r.1
  have cl := fun S s => ((a.snd v).1 S s).1
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := (o.2.2 N).1 ((o.1.2 ⟨(t0 p i).1.1.1, a.core_arithmetic_eq_lem_90 (cl _ (t0 p i).1.1.1) g (t0 p i).1.1.2⟩).antisymm
    ((t0 p i).1.2 ⟨o.1.1.1, (congrArg (· ∈ _) (matrix_linear_eq_lem_4446 δ p)).mp (a.core_arithmetic_eq_lem_90 (cl _ o.1.1.1) (inv_mem g) o.1.1.2)⟩) ▸ polynomial_rings_not_lem_24)
  obtain ⟨t, w, y⟩ := t2 δ (polynomial_rings_eq_lem_90 v.lv g)
  refine ⟨_, y, ?_⟩
  rw [core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_4008 v (by simpa using mul_mem (g1 y) (inv_mem (a.g1 g))) r.1]
  refine MatrixLinearNs1450.mono (matrix_linear_prop_of_abs_lem_10 (H := H) (ms U _ _ u1 core_arithmetic_eq_lem_20322.le (artin_galois_le_lem_820 P U _ N r (L.abelian_heights_eq_lem_404 u1) wittMvpolyPolyDef_84).1) fun i j =>
    (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 (hH ⟨(t, i, j), ⟨w, trivial⟩, rfl⟩))) (le_trans ?_ (he d))
  have := Finset.le_sup (f := C) j
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  gcongr

end PureShimura.MatrixLinearNs44
