import Proofs.CoreArithmetic.CoreArithmeticUnitPart7

namespace CoreArithmeticNs2522

open Matrix ArtinGaloisNs790 SchemesCurvesNs286 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs1168.K CoreArithmeticNs3620 CoreArithmeticNs3620.J CoreArithmeticNs3620.J.MatrixLinearNs1932 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796
open SchemesCurvesNs546 (IsIdealAbsExistsPred abs_le_lem_1890 artin_galois_le_lem_2234)
open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ}

private theorem matrix_exists_lem_210 {A : Type} [AddCommGroup A] {j : V (Fin g) →+ A} {σ : RingAut ℂ}
    {φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K) →* Module.End ℤ A} (h : PolynomialRingsNs2238 Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))), H.PosSemidef ∧
      (∀ a b, B a b = (coreArithmeticDef_20 H (convex_measure_exists_lem_240 Ω a) (convex_measure_exists_lem_240 Ω b)).im) ∧ MatrixLinearNs1932.Int j B ∧ CoreArithmeticInjNs2 j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.polynomial_rings_prop_lem_1754
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : AbelianHeightsNs22 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := WittSubspaceNs1196.schemes_curves_iff_lem_202 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0 ↔ ‖P.symm (P (polynomial_rings_ne_zero_of_matrix_abs_lem l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (IsIdealAbsExistsPred g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (IsIdealAbsExistsPred g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (abs_le_lem_1890 i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, abs_exists_lem hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have mvpolyPolySumDef_62 {z a} : (z, a) ∈ G ↔ φ ⟨σ, abs_exists_lem hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : MatrixLinearNs774 Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (matrix_linear_exists_lem_1026 h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (matrix_linear_exists_lem_1026 h hσ a).1.elim fun a' k => ⟨P a', mvpolyPolySumDef_62.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [mvpolyPolySumDef_62, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [mvpolyPolySumDef_62, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.artin_galois_prop_lem_1672 ⟨σ, abs_exists_lem hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, matrix_linear_eq_zero_of_norm_lem_2, -, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := cg.convexMeasureDef_116
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (coreArithmeticDef_20 H (P a) (P b)).im)
    (fun _ _ _ => by simp [coreArithmeticDef_20, mulVec_add]) (fun _ _ _ => by simp [coreArithmeticDef_20, mulVec_smul])
    (fun _ _ _ => by simp [coreArithmeticDef_20]) fun _ _ _ => by simp [coreArithmeticDef_20]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := core_arithmetic_exists_lem_182 0 0 G.zero_mem
    exact (witt_subspace_eq_lem_3548 h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  have int : MatrixLinearNs1932.Int j A := fun a ha b hb => (MatrixLinearNs948.nat_deg_exists_lem_2 matrix_linear_eq_zero_of_norm_lem_2 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, (MatrixLinearNs948.nat_deg_exists_lem_2 matrix_linear_eq_zero_of_norm_lem_2 lt t0).1, fun a b => hP ▸ rfl, int, matrix_linear_prop_lem_90 hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := matrix_linear_ne_zero_lem_334 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha => ⟨⟨abs_exists_lem hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

def IsMatrixLinearPropPred48 {A : SchemesCurvesNs602 K} (j : V (Fin g) →+ CoreArithmeticNs2664 A e) (γ : CoreArithmeticNs92 K) (σ : RingAut ℂ)
    (B : V (Fin g) → V (Fin g) → ℝ) : Prop :=
  ∀ (n : ℕ) (P Q : SchemesCurvesNs36.CoreArithmeticNs1034 A) a b a' b', n ≠ 0 → n • P = 0 → n • Q = 0 → SchemesCurvesNs36.ArtinGaloisNs1088.map A e rfl P = j a →
    SchemesCurvesNs36.ArtinGaloisNs1088.map A e rfl Q = j b → SchemesCurvesNs36.ArtinGaloisNs1088.map A e rfl (γ • P) = j a' → SchemesCurvesNs36.ArtinGaloisNs1088.map A e rfl (γ • Q) = j b' →
      σ (ex (16 * sym a b) ^ (2 * n)) = ex (B a' b') ^ (2 * n)

open CategoryTheory in
theorem matrix_exists_lem_204 [NumberField K] {A : SchemesCurvesNs602 K} {j : V (Fin g) →+ CoreArithmeticNs2664 A e} (t : SchemesCurvesNs116 A Ω j) (γ : CoreArithmeticNs92 K) :
    ∃ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) ∧
      (∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))), H.PosSemidef ∧
        (∀ a b, B a b = (coreArithmeticDef_20 H (convex_measure_exists_lem_240 Ω a) (convex_measure_exists_lem_240 Ω b)).im) ∧ MatrixLinearNs1932.Int j B ∧ IsMatrixLinearPropPred48 j γ σ fun a b => B a b) ∧
      ((∀ P : SchemesCurvesNs36.CoreArithmeticNs1034 A, 8 • P = 0 → γ • P = P) → σ Complex.I = Complex.I →
        IsMatrixLinearPropPred48 j γ σ fun a b => 16 * sym a b) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := SchemesCurvesNs36.ArtinGaloisNs1088.map A (i := algebraMap K AlgebraicNumbers) e rfl
  have inj : Function.Injective io := SchemesCurvesNs36.inj_prop_lem_106 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : CoreArithmeticNs2664 A e} (q : n • y = 0) : ∃ P, io P = y :=
    SchemesCurvesNs36.artin_galois_eq_lem_10586 (SchemesCurvesNs36.schemes_curves_eq_lem_2082 sumDef_10) rfl z q
  have fx (σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K) →* Module.End ℤ (CoreArithmeticNs2664 A e) :=
    { toFun σ := (val_lt_lem_128 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => SchemesCurvesNs36.ArtinGaloisNs1088.ext (by
        change SchemesCurvesNs36.specMap (RingHom.id ℂ) ≫ P.artinGaloisDef_16 = _
        simp [SchemesCurvesNs36.specMap])
      map_mul' σ τ := LinearMap.ext fun P => SchemesCurvesNs36.ArtinGaloisNs1088.ext (by
        change SchemesCurvesNs36.specMap ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.artinGaloisDef_16 =
          SchemesCurvesNs36.specMap (σ.1 : ℂ →+* ℂ) ≫ SchemesCurvesNs36.specMap (τ.1 : ℂ →+* ℂ) ≫ P.artinGaloisDef_16
        simp [SchemesCurvesNs36.specMap]) }
  have convexMeasureDef_662 (σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K)) (ν : CoreArithmeticNs92 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := SchemesCurvesNs36.ArtinGaloisNs1088.ext (by
    change SchemesCurvesNs36.specMap (σ.1 : ℂ →+* ℂ) ≫ SchemesCurvesNs36.specMap e ≫ _ =
      SchemesCurvesNs36.specMap e ≫ SchemesCurvesNs36.specMap (ν.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ _
    rw [← Category.assoc, ← Category.assoc, SchemesCurvesNs36.SchemesCurvesNs34.schemes_curves_eq_lem_1962, SchemesCurvesNs36.SchemesCurvesNs34.schemes_curves_eq_lem_1962]
    congr 2
    exact RingHom.ext q)
  have ga : J.PolynomialRingsNs2238 Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.combinatorics_graph_eq_lem_462 _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := SchemesCurvesNs36.abs_exists_of_matrix_lem_2 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := artin_galois_eq_lem_5200 e (fx σ)
      rw [convexMeasureDef_662 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.IsCombinatoricsGraphNePred (fx σ)⟩
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_7044 e γ.1
  have polynomial_rings_iff_lem_218 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have key {B} (h : CoreArithmeticInjNs2 j φ B σ) : IsMatrixLinearPropPred48 j γ σ fun a b => B a b :=
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨MatrixLinearNs1932.abs_exists_lem polynomial_rings_iff_lem_218, by rw [← ha, ← ha']; exact convexMeasureDef_662 _ γ hσ P⟩ ⟨MatrixLinearNs1932.abs_exists_lem polynomial_rings_iff_lem_218, by rw [← hb, ← hb']; exact convexMeasureDef_662 _ γ hσ Q⟩
  obtain ⟨H, B, h₁, h₂, h₃, h₄⟩ := matrix_exists_lem_210 ga polynomial_rings_iff_lem_218
  refine ⟨σ, hσ, ⟨H, B, h₁, h₂, h₃, key h₄⟩, fun f i => key (matrix_linear_prop_of_matrix_lem_258 ga ⟨σ, MatrixLinearNs1932.abs_exists_lem polynomial_rings_iff_lem_218⟩ (fun a ha => ?_) i)⟩
  rw [map_nsmul] at ha
  obtain ⟨P, hP⟩ := alg (by decide) ha
  rw [← hP, convexMeasureDef_662 _ γ hσ, f P (inj (by rw [map_nsmul, hP, ha, map_zero]))]

end CoreArithmeticNs2522
