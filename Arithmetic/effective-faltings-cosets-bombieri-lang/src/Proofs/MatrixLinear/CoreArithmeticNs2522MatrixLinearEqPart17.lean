import Proofs.MatrixLinear.CoreArithmeticNs2522FinrankLe108Part2
import Proofs.MatrixLinear.CoreArithmeticNs2522DiscrFinrankDvdPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixSumMatrixPart2

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

open Matrix Module

theorem matrix_linear_eq_lem_14072 (K : schemesCurvesDef_174) :
    ∃ χ : primeDef_36 K →* MatrixLinearNs726, MatrixLinearNs316 χ := by
  have c (N : ℕ+) := HasEnoughRootsOfUnity.natCard_rootsOfUnity ArtinGaloisStruct462 N
  refine ⟨MonoidHom.pi fun N => (Units.coeHom _).comp ((modularCyclotomicCharacter ArtinGaloisStruct462 (c N)).comp
    (primeDef_36 K).subtype),
    fun s N ζ h => ?_⟩
  exact modularCyclotomicCharacter.spec ArtinGaloisStruct462 (c N) s.1 (rootsOfUnity.mkOfPowEq ζ h).2

theorem core_arithmetic_mem_lem_374 {κ G Γ : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup G] [Monoid Γ]
    [DistribMulAction Γ G]
    {π : (κ → ℚ) →+ G} (ker : ∀ q, π q = 0 ↔ ∃ m : κ → ℤ, q = fun i => (m i : ℚ))
    (combinatorics_graph_eq_lem_462 : ∀ (N : ℕ+) P, (N : ℕ) • P = 0 → P ∈ π.range) : ∃ ρ : Γ →* Matrix κ κ MatrixLinearNs726,
      ∀ (s : Γ) (N : ℕ+) (m m' : κ → ℤ), s • π (fun i => m i / N) = π (fun i => m' i / N) ↔
        (ρ s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
  have z (N : ℕ+) : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  let ν (N : ℕ+) : (κ → ℤ) →+ G :=
    π.comp (.mk' (fun m i => m i / N) fun a b => by ext; simp [add_div])
  have eq (N : ℕ+) (m m') : ν N m = ν N m' ↔ (fun i => (m i : ZMod N)) = fun i =>
    (m' i : ZMod N) := by
    rw [← sub_eq_zero, ← map_sub, eq_comm (b := fun i => (m' i : ZMod N))]
    simp only [funext_iff, ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine (ker _).trans (.trans (exists_congr fun k => funext_iff.trans (forall_congr' fun i =>
      (div_eq_iff (z N)).trans ?_)) Classical.skolem.symm)
    rw [mul_comm]
    norm_cast
  choose c hc using fun (s : Γ) (N : ℕ+) (j : κ) => show ∃ m, s • ν N (Pi.single j 1) = ν N m by
    have t : (N : ℕ) • s • ν N (Pi.single j 1) = 0 := by
      rw [smul_comm, ← map_nsmul, (eq N _ 0).2 (by ext; simp), map_zero, smul_zero]
    obtain ⟨q, e⟩ := combinatorics_graph_eq_lem_462 N _ t
    obtain ⟨m, k⟩ := (ker _).1 ((π.map_nsmul _ _).trans (e ▸ t))
    exact ⟨m, e.symm.trans (congrArg π (funext fun i => (eq_div_iff (z N)).2 (by
      simpa [mul_comm] using congrFun k i)))⟩
  let r (s : Γ) : Matrix κ κ MatrixLinearNs726 := of fun i j N => c s N j i
  have spec (s : Γ) (N : ℕ+) (m m' : κ → ℤ) : s • ν N m = ν N m' ↔
      (r s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
    have : s • ν N m = ν N (∑ j, m j • c s N j) := by
      conv_lhs => rw [pi_eq_sum_univ' m]
      simp only [map_sum, map_zsmul, Finset.smul_sum, smul_comm s, hc]
    rw [this, eq]
    exact iff_of_eq (congrArg (· = _) (funext fun i => by simp [r, mulVec, dotProduct, mul_comm]))
  have lift (N : ℕ+) (v : κ → ZMod N) : ∃ m : κ → ℤ, v = fun i => (m i : ZMod N) :=
    ⟨fun i => (v i).cast, by simp⟩
  have ext {a b : Matrix κ κ MatrixLinearNs726} (h : ∀ (N : ℕ+) (m : κ → ℤ), a.map (· N) *ᵥ (fun i =>
    (m i : ZMod N)) =
      b.map (· N) *ᵥ fun i => (m i : ZMod N)) : a = b := Matrix.ext fun i j => funext fun N =>
    congrFun₂ (ext_iff_mulVec.2 fun v => (lift N v).elim fun m e => e ▸ h N m) i j
  refine ⟨⟨⟨r, ext fun N m => ?_⟩, fun s t => ext fun N m => ?_⟩, spec⟩
  · rw [(spec 1 N m m).1 (one_smul _ _), Matrix.map_one _ rfl rfl, one_mulVec]
  · obtain ⟨a, ha⟩ := lift N ((r t).map (· N) *ᵥ fun i => (m i : ZMod N))
    obtain ⟨b, hb⟩ := lift N ((r s).map (· N) *ᵥ fun i => (a i : ZMod N))
    rw [show (r s * r t).map (· N) = _ from Matrix.map_mul (f := Pi.evalRingHom _ N),
      ← mulVec_mulVec]
    exact ((spec _ N m b).1 (by rw [mul_smul, (spec t N m a).2 ha, (spec s N a b).2 hb])).trans
      (hb.symm.trans (congrArg _ ha.symm))

theorem matrix_linear_eq_of_submodule_matrix_lem_20 {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) [DiscreteTopology Λ]
    (h : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) :
      ∃ (P : Matrix (Fin g) (ConvexMeasureNs60 g) ℂ) (j : _), MatrixLinearNs2484 P j ∧
      ∀ z, z ∈ Λ ↔ ∃ m : ConvexMeasureNs60 g → ℤ, z = P *ᵥ fun i => (m i : ℂ) := by
  have : DiscreteTopology Λ.toIntSubmodule := ‹_›
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨h⟩
  let b₀ := (finBasisOfFinrankEq ℤ Λ.toIntSubmodule (n := g + g) (by
    simp [ZLattice.rank ℝ, finrank_pi_fintype, mul_two])).reindex finSumFinEquiv.symm
  let b := b₀.ofZLatticeBasis ℝ
  have v (x : ConvexMeasureNs60 g → ℝ) : ((of fun k i => b i k) *ᵥ fun i => (x i : ℂ)) = b.equivFun.symm x := by
    ext k
    simp [mulVec, dotProduct, mul_comm]
  refine ⟨of fun k i => b i k, of fun i k => b.repr (Complex.I • b k) i, ⟨Matrix.ext fun k i =>
    congrFun
    ((v _).trans (b.equivFun.symm_apply_apply _)) k, funext v ▸ b.equivFun.symm.bijective⟩, fun z =>
      ?_⟩
  refine .trans (b := z ∈ Submodule.span ℤ (Set.range b)) (by rw [Basis.ofZLatticeBasis_span]; rfl)
    ((Submodule.mem_span_range_iff_exists_fun ℤ).trans (exists_congr fun m =>
      eq_comm.trans (iff_of_eq
      (congrArg _ (funext fun k => ?_)))))
  simp [mulVec, dotProduct, mul_comm]

theorem matrix_linear_eq_lem_10028 : IsSchemesCurvesExistsPred94 := fun K _ => by
  refine ⟨matrix_linear_eq_lem_14072 K, fun A e => ⟨?_, fun g F N => ?_⟩⟩
  · obtain ⟨U, t, u, x⟩ := core_arithmetic_exists_lem_1310 A (e.comp (algebraMap K ArtinGaloisStruct462))
    obtain ⟨d, s⟩ := schemes_curves_eq_lem_3990 K (AbelianHeightsNs338.matrixDef_248 A) U t _ u ⟨x.1, x.2, x.3, x.4⟩
    obtain ⟨P, j, p, k⟩ := @matrix_linear_eq_of_submodule_matrix_lem_20 _ u.ker d s
    have inj : Function.Injective (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A (i := algebraMap K ArtinGaloisStruct462) e rfl) :=
      inj_prop_lem_244 (AbelianHeightsNs338.matrixDef_248 A) e rfl
    let w : (ConvexMeasureNs60 (schemesCurvesDef_674 A) → ℚ) →+ _ :=
      u.comp (P.mulVecLin.toAddMonoidHom.comp ((Rat.castHom ℂ).toAddMonoidHom.compLeft _))
    have ker (q) : w q = 0 ↔ ∃ m : _ → ℤ, q = fun i => (m i : ℚ) :=
      (k _).trans (exists_congr fun m =>
      ⟨fun o => funext fun i => by
        exact_mod_cast congrFun (p.2.1 (a₁ := fun i => q i) (a₂ := fun i => m i) o) i, fun o => by
          subst o
          exact congrArg _ (funext fun i => by simp)⟩)
    choose τ hτ using fun q => show ∃ R : SchemesCurvesStruct194 A, SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl R = w q by
      refine schemes_curves_eq_lem_2704 (A := AbelianHeightsNs338.matrixDef_248 A)
        (schemes_curves_eq_lem_1518 matrix_eq_lem_1900) rfl
        (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
          (q i).den_nz) ((w.map_nsmul _ _).symm.trans
          ((ker _).2 ⟨fun i => (∏ l ∈ Finset.univ.erase i, (q l).den : ℕ) * (q i).num,
            funext fun i => ?_⟩))
      rw [Pi.smul_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), nsmul_eq_mul,
        Nat.cast_mul, mul_assoc,
        Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]
    let π : (ConvexMeasureNs60 (schemesCurvesDef_674 A) → ℚ) →+ SchemesCurvesStruct194 A :=
      .mk' τ fun a b => inj (by simp only [map_add, hτ])
    obtain ⟨ρ, hρ⟩ := core_arithmetic_mem_lem_374 (Γ := primeDef_36 K) (π := π) (fun q => by
      rw [← ker, ← hτ, map_eq_zero_iff _ inj]
      rfl) fun N R o => by
        obtain ⟨z, hz⟩ := x.surj (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl R)
        obtain ⟨m, q⟩ :=
          (k ((N : ℕ) • z)).1 (by
            rw [AddMonoidHom.mem_ker, map_nsmul, hz, ← map_nsmul, o, map_zero])
        refine ⟨fun i => m i / N,
          inj ((hτ _).trans (.trans (congrArg u (nsmul_right_injective N.ne_zero ?_)) hz))⟩
        beta_reduce
        rw [q, ← map_nsmul]
        exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])
    exact ⟨⟨U, t, u, P, j, π, ρ, rfl, x, p, k, hτ, hρ⟩⟩
  · have inj : Function.Injective (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A (i := algebraMap K ArtinGaloisStruct462) e rfl) :=
      inj_prop_lem_244 (AbelianHeightsNs338.matrixDef_248 A) e rfl
    refine (schemes_curves_mem_lem_170
      (schemes_curves_finite_lem_40 matrix_eq_lem_1900
      (AbelianHeightsNs338.matrixDef_248 A) N.ne_zero)).imp fun Z h s f =>
      ext_iff_mulVec.2 fun v => ?_
    have := (F.prop_fld_370 s N (fun i => (v i).cast) _).1
      (h s f _ (show (N : ℕ) • F.torsion _ = 0 from inj (by
      rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
      exact ⟨fun i => (v i).cast, congrArg _ (funext fun i => by
        simp [mul_div_cancel₀, -ZMod.intCast_cast])⟩)))
    simpa using this

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ}

private theorem matrix_exists_lem_210 {A : Type} [AddCommGroup A] {j : MatrixStruct42 (Fin g) →+ A}
    {σ : RingAut ℂ}
    {φ : artinGaloisDef_994 (e '' K) →* Module.End ℤ A} (h : CombinatoricsGraphNs38.MatrixLinearNs1320 Ω j φ)
      (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (MatrixStruct42 (Fin g))),
      H.PosSemidef ∧
      (∀ a b, B a b = (matrixDef_234 H (matrixDef_640 Ω a) (matrixDef_640 Ω b)).im) ∧
        CombinatoricsGraphNs38.IsIntegralForm j B ∧ CombinatoricsGraphNs38.IsMatrixLinearExistsPred562 j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.complex_analytic_eq_lem_676
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : IsSubmoduleEqPred10 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := witt_subspace_exists_lem_152 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (wittSubspaceDef_170 l) = 0 ↔ ‖P.symm (P (wittSubspaceDef_170 l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i =>
        k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (schemesCurvesDef_86 g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (schemesCurvesDef_86 g i), map_smul,
        map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (abs_le_lem_766 i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × MatrixStruct42 (Fin g)) :=
    ((φ ⟨σ, CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have mvpolyPolySumDef_62 {z a} :
    (z, a) ∈ G ↔ φ ⟨σ, CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : CombinatoricsGraphNs38.PolynomialRingsNs570 Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (CombinatoricsGraphNs38.matrix_linear_exists_lem_876 h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (CombinatoricsGraphNs38.matrix_linear_exists_lem_876 h hσ a).1.elim fun a' k => ⟨P a', mvpolyPolySumDef_62.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [mvpolyPolySumDef_62, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [mvpolyPolySumDef_62, map_zero, map_zero,
      map_eq_zero_iff _ (CombinatoricsGraphNs38.inj_eq_lem_150 _)]; rfl,
    fun x => (h.artin_galois_prop_lem_1672 ⟨σ, CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 hσ⟩ x).imp fun q k =>
      k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, matrix_linear_eq_zero_of_norm_lem_2, -, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := cg.polynomial_rings_exists_of_matrix_lem_6
  let A : LinearMap.BilinForm ℝ (MatrixStruct42 (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (matrixDef_234 H (P a) (P b)).im)
    (fun _ _ _ => by simp [matrixDef_234, mulVec_add]) (fun _ _ _ => by
      simp [matrixDef_234, mulVec_smul])
    (fun _ _ _ => by simp [matrixDef_234]) fun _ _ _ => by simp [matrixDef_234]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := core_arithmetic_exists_lem_182 0 0 G.zero_mem
    exact (witt_subspace_prop_lem_164 h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  have int : CombinatoricsGraphNs38.IsIntegralForm j A :=
    fun a ha b hb => (WittSubspaceNs142.witt_subspace_exists_lem matrix_linear_eq_zero_of_norm_lem_2 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, (WittSubspaceNs142.witt_subspace_exists_lem matrix_linear_eq_zero_of_norm_lem_2 lt t0).1, fun a b => hP ▸ rfl, int,
    CombinatoricsGraphNs38.matrix_linear_prop_lem_674 hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := matrix_linear_ne_zero_lem_334 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha =>
    ⟨⟨CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

def IsMatrixLinearPropPred48 {A : SchemesCurvesPointsNs K} (j : MatrixStruct42 (Fin g) →+ AbelianHeightsNs338.schemesCurvesDef_846 A e)
    (γ : primeDef_158 K) (σ : RingAut ℂ)
    (B : MatrixStruct42 (Fin g) → MatrixStruct42 (Fin g) → ℝ) : Prop :=
  ∀ (n : ℕ) (P Q : SchemesCurvesStruct92 A) a b a' b', n ≠ 0 → n • P = 0 → n • Q = 0 →
    SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl P = j a →
    SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl Q = j b → SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl (γ • P) = j a' →
      SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl (γ • Q) = j b' →
      σ (wittSubspaceDef_304 (16 * wittSubspaceDef_82 a b) ^ (2 * n)) = wittSubspaceDef_304 (B a' b') ^ (2 * n)

open CategoryTheory in
theorem matrix_exists_lem_204 [NumberField K] {A : SchemesCurvesPointsNs K}
    {j : MatrixStruct42 (Fin g) →+ AbelianHeightsNs338.schemesCurvesDef_846 A e} (t : AbelianHeightsNs338.SchemesCurvesNs586 A Ω j)
    (γ : primeDef_158 K) :
    ∃ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) ∧
      (∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (MatrixStruct42 (Fin g))),
        H.PosSemidef ∧
        (∀ a b, B a b = (matrixDef_234 H (matrixDef_640 Ω a) (matrixDef_640 Ω b)).im) ∧
          CombinatoricsGraphNs38.IsIntegralForm j B ∧ IsMatrixLinearPropPred48 j γ σ fun a b => B a b) ∧
      ((∀ P : SchemesCurvesStruct92 A, 8 • P = 0 → γ • P = P) → σ Complex.I = Complex.I →
        IsMatrixLinearPropPred48 j γ σ fun a b => 16 * wittSubspaceDef_82 a b) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := SchemesCurvesPointsNs2.schemesCurvesDef_528 A (i := algebraMap K artinGaloisDef_782) e rfl
  have inj : Function.Injective io := inj_prop_lem_244 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : AbelianHeightsNs338.schemesCurvesDef_846 A e} (q : n • y = 0) : ∃ P, io P = y :=
    schemes_curves_eq_lem_2704
      (schemes_curves_eq_lem_1518 matrix_eq_lem_1900) rfl z q
  have fx (σ : artinGaloisDef_994 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : artinGaloisDef_994 (e '' K) →* Module.End ℤ (AbelianHeightsNs338.schemesCurvesDef_846 A e) :=
    { toFun σ := (AbelianHeightsNs338.schemesCurvesDef_560 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => SchemesCurvesPointsNs2.ext (by
        change schemesCurvesDef_794 (RingHom.id ℂ) ≫ P.schemesCurvesDef = _
        simp [schemesCurvesDef_794])
      map_mul' σ τ := LinearMap.ext fun P => SchemesCurvesPointsNs2.ext (by
        change schemesCurvesDef_794 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.schemesCurvesDef =
          schemesCurvesDef_794 (σ.1 : ℂ →+* ℂ) ≫ schemesCurvesDef_794 (τ.1 : ℂ →+* ℂ) ≫ P.schemesCurvesDef
        simp [schemesCurvesDef_794]) }
  have convexMeasureDef_662 (σ : artinGaloisDef_994 (e '' K)) (ν : primeDef_158 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := SchemesCurvesPointsNs2.ext (by
    change schemesCurvesDef_794 (σ.1 : ℂ →+* ℂ) ≫ schemesCurvesDef_794 e ≫ _ =
      schemesCurvesDef_794 e ≫ schemesCurvesDef_794 (ν.1 : artinGaloisDef_782 →+* artinGaloisDef_782) ≫ _
    rw [← Category.assoc, ← Category.assoc, schemes_curves_eq_lem_1108, schemes_curves_eq_lem_1108]
    congr 2
    exact RingHom.ext q)
  have ga : CombinatoricsGraphNs38.MatrixLinearNs1320 Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := schemes_curves_mem_lem_392 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := artin_galois_eq_lem_2418 e (fx σ)
      rw [convexMeasureDef_662 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.schemes_curves_prop_lem_22 (fx σ)⟩
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_3644 e γ.1
  have polynomial_rings_iff_lem_218 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have key {B} (h : CombinatoricsGraphNs38.IsMatrixLinearExistsPred562 j φ B σ) : IsMatrixLinearPropPred48 j γ σ fun a b => B a b :=
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by
        rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 polynomial_rings_iff_lem_218, by
        rw [← ha, ← ha']; exact convexMeasureDef_662 _ γ hσ P⟩ ⟨CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 polynomial_rings_iff_lem_218, by
          rw [← hb, ← hb']; exact convexMeasureDef_662 _ γ hσ Q⟩
  obtain ⟨H, B, h₁, h₂, h₃, h₄⟩ := matrix_exists_lem_210 ga polynomial_rings_iff_lem_218
  refine ⟨σ, hσ, ⟨H, B, h₁, h₂, h₃, key h₄⟩, fun f i =>
    key (AbelianHeightsNs338.matrix_linear_prop_of_matrix_lem_220 ga ⟨σ,
      CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 polynomial_rings_iff_lem_218⟩ (fun a ha => ?_) i)⟩
  rw [map_nsmul] at ha
  obtain ⟨P, hP⟩ := alg (by decide) ha
  rw [← hP, convexMeasureDef_662 _ γ hσ, f P (inj (by rw [map_nsmul, hP, ha, map_zero]))]

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix
open scoped ComplexOrder

variable {K : artinGaloisDef_1604} {A : SchemesCurvesStruct128 K} {e : artinGaloisDef_782 →+* ℂ} {g : ℕ}
    {F : SchemesCurvesNs684 A e g} {χ : primeDef_36 K →* MatrixLinearNs726}
  {s : primeDef_36 K} {σ : RingAut ℂ} {E D : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ}

private theorem MatrixLinearNs316.matrix_linear_eq_lem_130 (h : MatrixLinearNs316 χ) (hσ : ∀ z, σ (e z) = e (s.1 z)) (N : ℕ+)
    {w : ℂ}
    (hw : w ^ (N : ℕ) = 1) : σ w = w ^ (χ s N).val := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot artinGaloisDef_782 N
  obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective e.injective).eq_pow_of_pow_eq_one hw
  rw [map_pow, hσ, h s N ζ hζ.pow_eq_one, map_pow, pow_right_comm]

theorem matrix_linear_prop_lem_580 (h : MatrixLinearNs316 χ) (hσ : ∀ z,
    σ (e z) = e (s.1 z)) {j : MatrixStruct42 (Fin g) →+ AbelianHeightsNs338.schemesCurvesDef_846 (AbelianHeightsNs338.matrixDef_248 A) e}
    {T : (ConvexMeasureNs60 g → ℝ) →ₗ[ℝ] MatrixStruct42 (Fin g)} (hj : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i =>
      (x i : ℂ)))
    (hE : ∀ x y, wittSubspaceDef_82 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) {B} (hD : ∀ x y,
      B (T x) (T y) = x ⬝ᵥ D.map (↑) *ᵥ y)
    (pair : IsMatrixLinearPropPred48 (A := AbelianHeightsNs338.matrixDef_248 A) j ⟨s.1, s.2⟩ σ B) (N : ℕ+) :
      ∃ R : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ,
      R.map (↑) = (F.law s).map (· (16 * N)) ∧ R.map (↑) = (F.law s).map (· N) ∧
        ∀ i k, (16 * N : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((χ s N).val * E i k) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ+, n = 16 * N := ⟨_, rfl⟩
  have cast : (n : ℕ) = 16 * N := by rw [hn]; rfl
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  obtain ⟨R, hR⟩ : ∃ R : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, R.map (↑) = (F.law s).map (· n) :=
    ⟨of fun i k => (F.law s i k n).val, by ext; simp⟩
  have col (M : ℕ+) :
    R.map (↑) = (F.law s).map (· M) ↔ ∀ k, s • F.torsion (fun i => (1 : Matrix _ _ ℤ) i k / M) =
      F.torsion fun i => R i k / M := by
    simp only [F.prop_fld_370, ← ext_iff, funext_iff]
    exact forall_comm.trans (forall₂_congr fun k i => by
      simp [mulVec, dotProduct, one_apply, eq_comm])
  have law := (col n).1 hR
  have pt (m : ConvexMeasureNs60 g → ℤ) :
    SchemesCurvesPointsNs2.schemesCurvesDef_528 (AbelianHeightsNs338.matrixDef_248 A) e rfl (F.torsion fun i => m i / n) =
      j (T ((n : ℝ)⁻¹ • fun i => (m i : ℝ))) :=
    (F.map_torsion _).trans ((hj _).trans (congrArg (fun v =>
      F.exp (F.period *ᵥ v)) (funext fun i => by
      simp [div_eq_inv_mul]))).symm
  have kill (m : ConvexMeasureNs60 g → ℤ) : (n : ℕ) • F.torsion (fun i => m i / n) = 0 :=
    inj_prop_lem_244 (AbelianHeightsNs338.matrixDef_248 A) e rfl
      (((congrArg _ (map_nsmul F.torsion _ _).symm).trans
      ((F.map_torsion _).trans ((F.kernel _).2 ⟨m, congrArg _ (funext fun i => by
        simp [mul_div_cancel₀])⟩))).trans (map_zero _).symm)
  refine ⟨R, hn ▸ hR, (col N).2 fun k => ?_, fun i k => ?_⟩
  · have up (m : ConvexMeasureNs60 g → ℤ) : (fun i => (m i / N : ℚ)) = 16 • fun i => (m i / n : ℚ) :=
      funext fun i => by
      simp only [cast, Pi.smul_apply, nsmul_eq_mul]
      push_cast
      field_simp
    rw [up fun i => R i k, up fun i => (1 : Matrix _ _ ℤ) i k, map_nsmul, map_nsmul, smul_comm, law]
  have root := Complex.isPrimitiveRoot_exp n n.ne_zero
  have value (c z : ℤ) : wittSubspaceDef_304 (c * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * z) : ℝ)) ^ (2 * n : ℕ) =
      (Complex.exp (2 * Real.pi * Complex.I / n) ^ c) ^ z := by
    rw [wittSubspaceDef_304, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul, cast]
    congr 1
    push_cast
    field_simp
  have := pair n _ _ _ _ _ _ n.ne_zero (kill _) (kill _) (pt _) (pt _) ((congrArg _ (law i)).trans
    (pt _))
    ((congrArg _ (law k)).trans (pt _))
  have entry (X Y : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) :
    (fun a => (X a i : ℝ)) ⬝ᵥ Y.map (↑) *ᵥ (fun a => (X a k : ℝ)) =
      (Xᵀ * Y * X) i k := by
    rw [Matrix.mul_assoc]
    simp only [mul_apply, dotProduct, mulVec, map_apply, transpose_apply, Int.cast_sum,
      Int.cast_mul]
  simp only [hE, hD, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, entry,
    transpose_one, Matrix.one_mul,
    Matrix.mul_one] at this
  replace this :=
    ((congrArg σ (value 16 _)).symm.trans this).trans ((congrArg (wittSubspaceDef_304 · ^ _) (by simp)).trans
    (value 1 ((Rᵀ * D * R) i k)))
  generalize Complex.exp _ = ζ at root this
  rw [map_zpow₀, h.matrix_linear_eq_lem_130 hσ N (by rw [← root.pow_eq_one, cast, pow_mul]; rfl), ← zpow_natCast,
    ← _root_.zpow_mul,
    ← _root_.zpow_mul, zpow_one] at this
  have := (root.zpow_eq_one_iff_dvd _).1 ((zpow_sub₀ (root.ne_zero n.ne_zero) _ _).trans
    ((div_eq_one_iff_eq (zpow_ne_zero _ (root.ne_zero n.ne_zero))).2 this.symm))
  rwa [cast] at this

theorem matrix_linear_prop_of_matrix_lem_178 (h : ∀ N : ℕ+, ∃ R : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ,
    R.map (↑) = (F.law s).map (· N) ∧ ∀ i k, (16 * N : ℤ) ∣ (Rᵀ * (16 • D) * R) i k - 16 *
      ((χ s N).val * E i k)) :
    MatrixLinearNs1224 (F.law s) (χ s) E D := by
  ext i k N
  obtain ⟨R, hR, h⟩ := h N
  have := h i k
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sub,
    mul_dvd_mul_iff_left (by norm_num), ← ZMod.intCast_eq_intCast_iff_dvd_sub] at this
  replace hR (a b) : F.law s a b N = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using this.symm

theorem matrix_linear_eq_lem_11408 : IsSchemesCurvesEqPred280 := fun K _ A e g F χ hχ E k hE => by
  obtain ⟨Ω, N, C, h_step_hyp_61992, hN, hP, hC⟩ := matrix_det_exists_lem_32 F.val_fld_1082 hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) (R : Type) [CommRing R] :
    (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have h_det_hyp_84 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := h_step_hyp_61992.complex_analytic_eq_lem_676
  let T : (ConvexMeasureNs60 g → ℝ) →ₗ[ℝ] MatrixStruct42 (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ matrixDef_640 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, matrixDef_640]
    congr 3 <;> exact funext fun i => by simp [T, matrixDef_856, mulVec, dotProduct]
  have h_step_hyp_7594 (m : ConvexMeasureNs60 g → ℤ) :
    T (fun i => m i) = wittSubspaceDef_170 ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, wittSubspaceDef_170, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : MatrixStruct42 (Fin g) →+ AbelianHeightsNs338.schemesCurvesDef_846 (AbelianHeightsNs338.matrixDef_248 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ matrixDef_640 Ω a) := by rw [← hper]; rfl
  have h_step_hyp_26426 (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : ConvexMeasureNs60 g → ℤ) : j (T fun i => m i) = 0 := (h_step_hyp_26426 _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : AbelianHeightsNs338.SchemesCurvesNs586 (AbelianHeightsNs338.matrixDef_248 A) Ω j := ⟨F.dim_eq, h_step_hyp_61992, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact schemes_curves_iff_lem_120.2 ⟨_, (P.injective (by
        rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (h_step_hyp_7594 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 h_det_hyp_84, fun l hl => by
      obtain ⟨l, rfl⟩ := schemes_curves_iff_lem_120.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [h_step_hyp_7594, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        show wittSubspaceDef_170 _ = C.det • wittSubspaceDef_170 l by
        ext <;> simp [wittSubspaceDef_170], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩, hN, hj⟩
  have hsym (x y) : wittSubspaceDef_82 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum,
        Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [T, wittSubspaceDef_82, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have scale (X : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) : (16 • X).map ((↑) : ℤ → ℝ) = (16 : ℝ) • X.map (↑) :=
    ext fun a b => Int.cast_mul 16 (X a b)
  refine ⟨fun s => ?_, fun s h₁ h₂ => ?_⟩
  · obtain ⟨σ, hσ, ⟨H, B, mvpoly_poly_eq_lem_416, hB, int, pair⟩, -⟩ := matrix_exists_lem_204 t ⟨s.1, s.2⟩
    choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
    replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
      rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_,
        toBilin'_toMatrix']
      · rfl
      ext a b
      have u (a : ConvexMeasureNs60 g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
        funext fun i => by simp [Pi.single_apply]
      simp [← hD, u]
    have lift := matrix_linear_prop_lem_580 hχ hσ h_step_hyp_26426 hsym hD pair
    obtain ⟨E', h_exp_le_hyp_114⟩ : ∃ E', of D = 16 • E' := by
      obtain ⟨R, hR, -, h⟩ := lift 1
      have unit : IsUnit (R.map ((↑) : ℤ → ZMod 16)) :=
        (show _ = _ from hR) ▸ ((Group.isUnit s).map F.law).map
          (Pi.evalRingHom _ (16 * 1)).mapMatrix
      have : (R.map (↑))ᵀ * (of D).map ((↑) : ℤ → ZMod 16) * R.map (↑) = 0 := by
        ext a b
        simpa [mul_apply] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).2
          ((dvd_sub_left (dvd_mul_right _ _)).1 (h a b))
      rw [unit.mul_left_eq_zero, ((isUnit_transpose _).2 unit).mul_right_eq_zero] at this
      choose E' h_exp_le_hyp_114 using fun a b => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 (congrFun₂ this a b)
      exact ⟨of E', ext fun a b => (h_exp_le_hyp_114 a b).trans (nsmul_eq_mul _ _).symm⟩
    rw [h_exp_le_hyp_114] at lift hD
    have conj := matrix_linear_prop_of_matrix_lem_178 (s := s) fun N => (lift N).imp fun _ h => h.2
    replace hD (x y) :
      16 * (x ⬝ᵥ E'.map (↑) *ᵥ y) = (matrixDef_234 H (matrixDef_640 Ω (T x))
      (matrixDef_640 Ω (T y))).im := by
      rw [← hB, hD, scale, smul_mulVec,
        dotProduct_smul, smul_eq_mul]
    have re (x y) :
      16 * (x ⬝ᵥ (F.complexᵀ * E'.map (↑)) *ᵥ y) = (matrixDef_234 H (matrixDef_640 Ω (T x))
      (matrixDef_640 Ω (T y))).re := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hD,
        show matrixDef_640 Ω (T (F.complex *ᵥ x)) =
        Complex.I • matrixDef_640 Ω (T x) from inj (by
          rw [mulVec_smul, hT, hT, ← smul_mulVec, ← F.val_fld_1082.1, ← mulVec_mulVec]
          exact congrArg _ (funext fun i => by simp [mulVec, dotProduct]))]
      simp [matrixDef_234, mulVec_smul]
    have single (X : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ) (a b) :
      X a b = Pi.single a 1 ⬝ᵥ X *ᵥ Pi.single b 1 := by simp
    refine ⟨E', ext fun a b => Int.cast_injective (α := ℝ) (mul_left_cancel₀ (by
      norm_num : (16 : ℝ) ≠ 0) ?_),
      (PosSemidef.of_dotProduct_mulVec_nonneg (ext fun a b => mul_left_cancel₀ (by
        norm_num : (16 : ℝ) ≠ 0) ?_)
        fun x => nonneg_of_mul_nonneg_right
          ((Complex.nonneg_iff.1 (mvpoly_poly_eq_lem_416.dotProduct_mulVec_nonneg _)).1.trans_eq
          (re x x).symm) (by norm_num)).posDef_iff_det_ne_zero.2 ?_, conj⟩
    · have := (congrArg (16 * ·) (single (E'.map (↑)) b a)).trans (hD _ _)
      rw [witt_subspace_eq_lem_1926 mvpoly_poly_eq_lem_416.1, Complex.conj_im, ← hD, ← single] at this
      simpa using this
    · rw [conjTranspose_apply, star_trivial, single (_ * _) a b, single (_ * _) b a, re, re,
        witt_subspace_eq_lem_1926 mvpoly_poly_eq_lem_416.1, Complex.conj_re]
    rw [det_mul, cast]
    refine mul_ne_zero det.1 (Int.cast_ne_zero.2 fun z => det.2 (zero_dvd_iff.1 (MatrixLinearNs726.discr_finrank_dvd_lem ?_)))
    have := congrArg Matrix.det conj
    rw [det_mul, det_mul, det_smul, cast, cast, z, Int.cast_zero, mul_zero, zero_mul, eq_comm,
      (((Group.isUnit s).map χ).pow _).mul_right_eq_zero] at this
    simp [this]
  obtain ⟨σ, hσ, -, pair⟩ := matrix_exists_lem_204 t ⟨s.1, s.2⟩
  refine matrix_linear_prop_of_matrix_lem_178 fun N => (matrix_linear_prop_lem_580 hχ hσ h_step_hyp_26426 hsym (fun x y => ?_)
    (pair (fun Q hQ => ?_) ?_) N).imp fun _ h => h.2
  · rw [hsym, scale, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  · obtain ⟨z, hz⟩ := F.val_fld_6328.surj (SchemesCurvesPointsNs2.schemesCurvesDef_528 (AbelianHeightsNs338.matrixDef_248 A) e rfl Q)
    obtain ⟨m, hm⟩ := (F.kernel (16 • z)).1 ((map_nsmul _ _ _).trans ((congrArg _ hz).trans
      (((map_nsmul (SchemesCurvesPointsNs2.schemesCurvesDef_528 (AbelianHeightsNs338.matrixDef_248 A) e rfl) 16 Q).symm.trans (by
        rw [show 16 = 2 * 8 from rfl, mul_smul, hQ, smul_zero, map_zero]
        rfl)))))
    obtain rfl : F.torsion (fun i => m i / (16 : ℕ+)) = Q :=
      inj_prop_lem_244 (AbelianHeightsNs338.matrixDef_248 A) e rfl
      ((F.map_torsion _).trans ((congrArg _ (nsmul_right_injective (show 16 ≠ 0 by norm_num) (by
        beta_reduce
        rw [hm, ← mulVec_smul]
        exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])))).trans hz))
    exact (F.prop_fld_370 s 16 m m).2 (by rw [h₁, one_mulVec])
  · rw [hχ.matrix_linear_eq_lem_130 (s := s) hσ 16 (by
      rw [show ((16 : ℕ+) : ℕ) = 4 * 4 from rfl, pow_mul, Complex.I_pow_four, one_pow]), h₂]
    exact pow_one _

end CoreArithmeticNs2522

end
