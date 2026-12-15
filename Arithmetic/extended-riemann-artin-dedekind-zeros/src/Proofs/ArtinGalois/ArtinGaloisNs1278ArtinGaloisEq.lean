module
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs212.ArtinGaloisNs1278

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_5538 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {X : towerBound → Γ} (hX : MatrixLinearNs1134 X) (e : Γ ≃ Δ) :
    MatrixLinearNs1134 fun o => e (X o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hX
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (X o) = c) = fun o => X o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem artin_galois_eq_lem_4630 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (x : convexMeasureDef_696 D q)
    (j : D) : b.repr (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 b x) j = ((x j).val : ℤ) := by
  rw [AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem zmod_eq_lem_1100 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (M : ℕ)
    (x : convexMeasureDef_696 D q) : zmodDef_370 b M (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 b x) = fun j => ((x j).val : ZMod M) := by
  funext j
  simp only [zmodDef_370, artin_galois_eq_lem_4630 b, Int.cast_natCast]

theorem zmod_eq_of_coprime_inj_lem {N Q : ℕ} [NeZero (N * Q)] (h_ne_zero_hyp_118 : N.Coprime Q) :
    Function.Injective fun x : ZMod (N * Q) => (((x.val : ZMod Q)), ((x.val : ZMod N))) := by
  intro x y hxy
  simp only [Prod.mk.injEq] at hxy
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff] at hxy
  have h : x.val ≡ y.val [MOD N * Q] := (Nat.modEq_and_modEq_iff_modEq_mul h_ne_zero_hyp_118).1 ⟨hxy.2, hxy.1⟩
  apply ZMod.val_injective
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

theorem artin_galois_eq_of_coprime_lem (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] {q' : ℕ} [NeZero q']
    (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q') (hU : MatrixLinearNs1134 fun o b => artinGaloisDef_1172 b o) (r N : ℕ) [NeZero N]
    (hq : q' = N * E.P ^ r) (hN : N.Coprime E.P) :
    MatrixLinearNs1134 fun o => ((fun b => E.tensor_liouville_le_lem_2 r (artinGaloisDef_1172 b) o), fun b => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o)) := by
  subst hq
  have h_ne_zero_hyp_118 : N.Coprime (E.P ^ r) := Nat.Coprime.pow_right r hN
  let f : (ι → convexMeasureDef_696 E.w.D (N * E.P ^ r)) → (ι → convexMeasureDef_696 E.w.D (E.P ^ r)) × (ι → convexMeasureDef_696 E.w.D N) :=
    fun x => (fun b j => ((x b j).val : ZMod (E.P ^ r)), fun b j => ((x b j).val : ZMod N))
  have hinj : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq] at hxy
    funext b j
    exact zmod_eq_of_coprime_inj_lem h_ne_zero_hyp_118 (Prod.ext (congrFun (congrFun hxy.1 b) j) (congrFun (congrFun hxy.2 b) j))
  have hcard : Fintype.card (ι → convexMeasureDef_696 E.w.D (N * E.P ^ r)) =
      Fintype.card ((ι → convexMeasureDef_696 E.w.D (E.P ^ r)) × (ι → convexMeasureDef_696 E.w.D N)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ]
    rw [← mul_pow, ← mul_pow, mul_comm (E.P ^ r) N]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have h := artin_galois_eq_lem_5538 hU e
  convert h using 2 with o
  simp only [e, Equiv.ofBijective_apply, f, SchemesCurvesNs564.tensor_liouville_le_lem_2, zmod_eq_lem_1100]
