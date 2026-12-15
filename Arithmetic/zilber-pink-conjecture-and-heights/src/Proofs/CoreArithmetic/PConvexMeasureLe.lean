import Proofs.ArtinGalois.MatrixLinearNs832LinearRecurrenceNs94
import Proofs.SchemesCurves.PPolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs3844MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsEqPart7
import Proofs.ArtinGalois.FArtinGalois2266
import Proofs.ArtinGalois.CurveReductionValIff282

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.P
open MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.TensorLiouvilleNs16.T
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T}

theorem convex_measure_le_lem_54 (h : ConvexMeasureSitesNs m A) : m.ConvexMeasureSitesNs A := ⟨h.1, h.2.1, h.2.2⟩
theorem polynomial_rings_eq_lem_1228 (h : m.ConvexMeasureSitesNs A) : ConvexMeasureSitesNs m A := ⟨h.op, h.le, h.norm_integral_eq_of_measurable_lem⟩
theorem submodule_matrix_exists_lem_4 {B : Subgroup T.G} (h : A ≤ B) {f : T.R} (a : f ∈ T.polynomial_rings_exists_lem B) : f ∈ T.polynomial_rings_exists_lem A := fun g k => a g (h k)
theorem val_iff_lem_46 {B : Subgroup T.G} (h : A ≤ B) {f : T.R} (a : f ∈ m.B V B) : f ∈ m.B V A := m.val_exists_lem_148.2 ((m.val_exists_lem_148.1 a).imp_left (submodule_matrix_exists_lem_4 h))
theorem core_arithmetic_mem_lem_366 (l : m.ConvexMeasureSitesNs A) {B : Subgroup T.G} (le : B ≤ m.Γ) {k : Type} [CommRing k] [IsDomain k] (φ ψ : m.B V A →+* k)
    (h : ∀ b : m.B V A, b.1 ∈ T.polynomial_rings_exists_lem B → ψ b = φ b) : ∃ g, ∃ a : g ∈ B, ∀ b, ψ b = φ ⟨_, l.artin_galois_exists_of_submodule_lem V (le a) b.2⟩ := by
  letI := l.combinatorics_graph_eq_lem_20; letI := l.arithmeticAction V; haveI := m.artin_galois_eq_lem_8906 l.op; haveI := l.norm_integral_eq_of_measurable_lem
  obtain ⟨⟨_, g, a, rfl⟩, e⟩ := TensorLiouvilleNs16.T.conj (G := (B.subgroupOf m.Γ).map (QuotientGroup.mk' (A.subgroupOf m.Γ))) (.id _) φ ψ
    (by rintro _ rfl; simp) fun b k => ⟨b, rfl, h b fun g a => congrArg Subtype.val (k ⟨_, ⟨g, le a⟩, a, rfl⟩)⟩
  exact ⟨g, a, e⟩
theorem core_arithmetic_eq_lem_24986 : IsMatrixLinearMemPred18 := fun T m A o => ⟨fun L _ _ a b B le h => by
  obtain ⟨A', i, l⟩ := m.matrix_le_lem_144 o
  obtain ⟨g, r, e⟩ := core_arithmetic_mem_lem_366 (V := ⊤) l le (b.comp (Subring.subtype _)) (a.comp (Subring.subtype _)) fun f => h f.1
  exact ⟨g, r, fun f k => e ⟨f, artin_galois_mem_lem_678 (submodule_matrix_exists_lem_4 i k)⟩⟩, fun a ⟨c, k, n⟩ => by
  obtain ⟨x, e⟩ := m.artin_galois_eq_of_prime_lem_122 (SchemesCurvesNs450 (A ⊓ m.Γ)).val (a.comp (Subalgebra.val _)) ((T.up A o).2.1 _ m.op.1) (fun s => s.2)
    (fun s z => (congrArg a z).trans (map_zero a)) (fun i => ⟨_, fun g r => m.core_arithmetic_mem_lem_118 i g r.2⟩) (fun _ => rfl)
    ⟨c, k, (m.core_arithmetic_ne_zero_lem_158 a.toRingHom).1 n⟩
  exact ⟨x, fun f r => e ⟨f, submodule_matrix_exists_lem_4 inf_le_left r⟩⟩⟩
theorem coeff_sum_exists_lem_2 (h : IsMvpolyPolyPropPred34 m V x I τ) : ∃ c ∈ m.χ, T.ev x (complexAnalyticDef_2 m c I) ≠ 0 := h.2.1.imp fun _ a => ⟨a.1, fun z => by simpa [z] using a.2⟩
theorem core_arithmetic_mem_lem_296 (G : ArtinGaloisNs636 m V p) {c} (hc : c ∈ m.χ) (h : T.ev x (complexAnalyticDef_2 m c I) ≠ 0) (o : A ∈ T.Op) (le : A ≤ m.Γ) {σ : Type}
    (τ τ' : T.R →ₐ[AlgebraicNumbers] MvPowerSeries σ ℂ) (a : ∀ f, constantCoeff (τ f) = T.ev x f)
    (a' : ∀ f ∈ T.polynomial_rings_exists_lem A, constantCoeff (τ' f) = T.ev x f) (e : ∀ b, τ' (m.z (I b)) = τ (m.z (I b))) : ∀ f ∈ T.polynomial_rings_exists_lem A, τ' f = τ f := by
  let := Module.compHom ℂ ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype)
  have b' : ∀ f : m.A V ⊤, constantCoeff (τ' f) = T.ev x f := fun f => a' _ (submodule_matrix_exists_lem_4 le (m.artin_galois_mem_lem_1256 f.2))
  have k : ∀ μ (f : m.A V ⊤), coeff μ (τ f - τ' f) = 0 := fun μ => by
    induction μ using WellFoundedLT.induction with
    | ind μ ih =>
      have z : ∀ f : m.A V ⊤, constantCoeff (τ f - τ' f) = 0 := fun f => by rw [map_sub, a, b', sub_self]
      obtain rfl | core_arithmetic_ne_zero_lem_264 := eq_or_ne μ 0
      · exact z
      intro f
      obtain ⟨N, q⟩ := (submoduleDef_8 T m V p G c hc I ℂ).2 (.mk' (fun f => coeff μ (τ f - τ' f)) fun f g => by
        rw [Subring.coe_add, map_add, map_add, add_sub_add_comm, map_add]) (fun f g => by
          have mvpoly_poly_eq_lem_1986 := matrix_det_eq_zero_lem_2 ⊥ (τ f) (τ g - τ' g) core_arithmetic_ne_zero_lem_264 fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
          have polynomial_rings_eq_lem_4406 := matrix_det_eq_zero_lem_2 ⊥ (τ' g) (τ f - τ' f) core_arithmetic_ne_zero_lem_264 fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
          rw [z, zero_mul, sub_zero, AddSubgroup.mem_bot, sub_eq_zero] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
          change coeff μ (τ (f.1 * g.1) - τ' (f.1 * g.1)) = T.ev x f * coeff μ _ + T.ev x g * coeff μ _
          rw [← a, ← b', ← mvpoly_poly_eq_lem_1986, ← polynomial_rings_eq_lem_4406, ← map_add, map_mul, map_mul]
          exact congrArg _ (by ring)) (by
            rintro ⟨_, r⟩ (⟨b, -, rfl⟩ | ⟨b, rfl⟩)
            exacts [by simp, by simp [e]]) f ⟨_, combinatorics_graph_mem_lem_292 G c I⟩ rfl
      exact (mul_eq_zero.1 q).resolve_left (by simpa using fun z => absurd z h)
  haveI := NoZeroDivisors.to_isDomain (MvPowerSeries σ ℂ)
  obtain ⟨g, r, q⟩ := (core_arithmetic_eq_lem_24986 T m A o).1 _ (τ').toRingHom (τ).toRingHom _ le_rfl fun f s => Algebra.adjoin_le
    (S := AlgHom.equalizer τ' τ) (Set.range_subset_iff.2 fun i => (sub_eq_zero.1 (MvPowerSeries.ext fun μ => k μ ⟨_, m.core_arithmetic_mem_lem_880 V i⟩)).symm)
    ((m.full f).1 s)
  have i := A.inv_mem_iff.1 (m.core_arithmetic_eq_lem_24706 (x := x) o le (inv_mem r) fun f s => by
    rw [← artin_galois_eq_lem_146, ← a, ← a' f s]; exact (congrArg constantCoeff (q f s)).symm)
  exact fun f s => (q f s).trans (congrArg τ (s g i))
theorem core_arithmetic_exists_lem_696 : IsTendstoEventuallyPred2 := fun _ _ _ _ G _ _ _ τ o le h τ' a e => let ⟨_, k, n⟩ := coeff_sum_exists_lem_2 h; core_arithmetic_mem_lem_296 G k n o le τ τ' h.2.2.1 a e
theorem core_arithmetic_eq_lem_4546 {σ : ℂ ≃+* ℂ} {Ψ : T.R ≃+* T.R} (h : ∀ (a : AlgebraicNumbers) x, T.ev x (Ψ (algebraMap AlgebraicNumbers _ a)) = σ a) (a : AlgebraicNumbers) :
    ∃ b : AlgebraicNumbers, b.1 = σ a ∧ Ψ (algebraMap AlgebraicNumbers _ a) = algebraMap AlgebraicNumbers _ b :=
  ⟨⟨σ a, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 a.2).algHom (σ : ℂ →+* ℂ).toRatAlgHom)⟩, rfl,
    polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by rw [h, AlgHom.commutes]; rfl⟩
theorem polynomial_rings_eq_lem_1726 {σ : Type} (a : AlgebraicNumbers) : algebraMap AlgebraicNumbers (MvPowerSeries σ ℂ) a = C a.1 := rfl
theorem absDef_436 (G : ArtinGaloisNs636 m V p) (c : IsMvpolyPolyPropPred34 m V x I τ) (o : A ∈ T.Op) (le : A ≤ m.Γ) {σ : ℂ ≃+* ℂ} {Ψ : T.R ≃+* T.R}
    (h : ∀ (a : AlgebraicNumbers) x, T.ev x (Ψ (algebraMap AlgebraicNumbers _ a)) = σ a) (z : ∀ i, Ψ (m.z i) = m.z i) (v : T.CombinatoricsGraphNs820 σ Ψ A x x) :
    ∀ f ∈ T.polynomial_rings_exists_lem A, τ (Ψ f) = map (σ : ℂ →+* ℂ) (τ f) := fun f r => by
  have := core_arithmetic_exists_lem_696 T m V p G A x I τ o le c ⟨(map (σ.symm : ℂ →+* ℂ)).comp ((τ).toRingHom.comp Ψ.toRingHom), fun a => by
      obtain ⟨b, e, e'⟩ := core_arithmetic_eq_lem_4546 h a
      change map (σ.symm : ℂ →+* ℂ) (τ (Ψ (algebraMap AlgebraicNumbers _ a))) = _
      rw [e', AlgHom.commutes, polynomial_rings_eq_lem_1726, polynomial_rings_eq_lem_1726, map_C, e]
      exact congrArg C (σ.symm_apply_apply _)⟩
    (fun f r => show σ.symm (constantCoeff (τ (Ψ f))) = _ by rw [c.2.2.1, v f r, σ.symm_apply_apply]) (fun b => by
      have := v _ (submodule_matrix_exists_lem_4 le (m.core_arithmetic_mem_lem_118 (I b)))
      change map (σ.symm : ℂ →+* ℂ) (τ (Ψ (m.z (I b)))) = _
      rw [z] at this ⊢
      rw [c.2.2.2, map_add, map_C, map_X]
      exact congrArg (C · + _) (σ.symm_apply_eq.2 this)) f r
  rw [← this]
  exact MvPowerSeries.ext fun μ => (σ.apply_symm_apply _).symm
theorem coeff_mem_lem_46 (G : ArtinGaloisNs636 m V p) (c : IsMvpolyPolyPropPred34 m V x I τ) (r : m.WittSubspaceNs42 AlgebraicNumbers x) (f : T.R) (a) : coeff a (τ f) ∈ AlgebraicNumbers := by
  obtain ⟨A, l, h⟩ := m.polynomial_rings_lt_lem_186 fun _ : Unit => f
  refine MatrixLinearNs2372.CoreArithmeticNs3844.finrank_abs_zmod_ne_zero_lem (MatrixLinearNs2372.F.artin_galois_eq_lem_8254 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770) (K := AlgebraicNumbers.toSubfield)
    ((Algebraic.countable ℚ ℂ).mono fun a => mem_algebraicClosure_iff.1).to_subtype fun σ k => ?_
  exact (congrArg (coeff a) (absDef_436 G c l.op l.le (σ := σ) (Ψ := .refl _) (fun a x => ((T.ev x).commutes a).trans (k _ a.2).symm)
    (fun _ => rfl) (fun f _ => (k _ (mem_algebraicClosure_iff.2 (artin_galois_eq_lem_9266 r f))).symm) f (h ()))).symm
theorem coeff_nat_deg_sum_mem_lem_24 : IsCoeffLePred20 := fun _ _ _ _ G _ _ _ c => ⟨coeff_mem_lem_46 G c, fun _ _ _ o le s => absDef_436 G c o le s.1⟩
theorem poly_coeff_nat_deg_mem_lem_2 (f : T.R) : f = ∑ j ∈ Finset.range ((T.artinGaloisDef_1432 f).natDegree + 1), (T.artinGaloisDef_1432 f).coeff j :=
  (artin_galois_eq_lem_9130 f).symm.trans (by simp [Polynomial.eval_eq_sum_range])
theorem core_arithmetic_eq_lem_16304 : IsSumIffPred6 := fun _ m _ _ ⟨_, _, _, _, _, h⟩ => ⟨le_antisymm (fun _ a => h.core_arithmetic_eq_lem_90 (m.val_exists_lem_148.1 a).1 (m.val_exists_lem_148.1 a).2) (m.artin_galois_le_lem_568 le_rfl),
  fun _ f => ⟨m.val_exists_lem_148, fun a => ⟨_, _, fun j => ⟨coeff_eq_lem_306 f j, coeff_mem_lem_16 a j⟩, poly_coeff_nat_deg_mem_lem_2 f⟩⟩⟩
theorem matrix_linear_eq_lem_6310 : IsArtinGaloisExistsPred306 := by
  intro T m E f fin h
  haveI := fin.to_subtype
  obtain ⟨A, l, k⟩ := m.polynomial_rings_lt_lem_186 fun o : Option E => o.elim f (·.1)
  haveI : CharZero T.Ω := charZero_of_injective_ringHom inj_eq_lem_352
  have a : ∀ b ∈ m.A ⊤ ⊤, T.ι b ∈ SchemesCurvesNs922 T ⊤ (.range m.z ∪ E) := m.core_arithmetic_le_lem_2526 (S := (SchemesCurvesNs922 T ⊤ _).toSubring.comap T.ι)
    (fun c _ => Subfield.subset_closure ⟨_, .inl ⟨c, ⟨trivial, trivial⟩, rfl⟩, rfl⟩) fun i => Subfield.subset_closure ⟨_, .inr (.inl ⟨i, rfl⟩), rfl⟩
  have b : ∀ e ∈ E, T.ι e ∈ SchemesCurvesNs922 T ⊤ (.range m.z ∪ E) := fun e r => Subfield.subset_closure ⟨_, .inr (.inr r), rfl⟩
  generalize SchemesCurvesNs922 T ⊤ (.range m.z ∪ E) = L at a b ⊢
  have i : ∀ f, IsAlgebraic L (T.ι f) := fun f => IsIntegral.isAlgebraic ((MatrixLinearNs2372.CurveReduction.artin_galois_iff_lem_806 (algebraMap L T.Ω)).2 fun O c =>
    m.matrix_linear_mem_lem_264 T.ι O (fun y r => c ⟨_, a y r⟩) (m.artin_galois_mem_lem_254 f))
  haveI : Algebra.IsAlgebraic L T.Ω := ⟨fun y => by
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
    exact div_eq_mul_inv (T.ι u) _ ▸ (i u).mul (i v).inv⟩
  haveI : IsAlgClosure L (AlgebraicClosure T.Ω) := ⟨inferInstance, Algebra.IsAlgebraic.trans L T.Ω _⟩
  let j := algebraMap T.Ω (AlgebraicClosure T.Ω)
  obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (j (T.ι f))).2 fun s => by
    obtain ⟨g, r, q⟩ := (core_arithmetic_eq_lem_24986 T m A l.op).1 _ (s.toRingEquiv.toRingHom.comp (j.comp T.ι)) (j.comp T.ι) _ le_rfl fun y r =>
      s.commutes ⟨_, a y (m.submodule_ne_zero_lem_26 r)⟩
    exact (q f (k none)).trans (congrArg _ (h g r fun e t => inj_eq_lem_352 (j.injective ((q e (k (some ⟨e, t⟩))).symm.trans (s.commutes ⟨_, b e t⟩)))))
  exact (j.injective e : y.1 = _) ▸ y.2

end PureShimura.MatrixLinearNs832.P
