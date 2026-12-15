import Proofs.PolynomialRings.JMatrixLinearNs1568

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.J
open Matrix PureShimura PureShimura.MatrixLinearNs2048
open K (CoreArithmeticNs1070 coreArithmeticDef_2880 coreArithmeticDef_1832 absDef)
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is AlgebraicNumbers)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem)
open M (polynomial_rings_eq_lem_4492 MatrixLinearNs14 GeneralPosition IsMultiplicativeSpectrumPoint PolynomialRingsNs90)
variable {F : ℕ → ℕ} (H : PolynomialRingsNs2228 F) {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {K : MatrixLinearNs826.CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {ψ : T.F →+* μ.M} (abs_exists_lem_148 : IsMatrixLinearExistsPred478 μ o m ψ)
  {n N R : ℕ} {a : MatrixLinearNs1998 m n} {c : MatrixLinearNs2048.MatrixLinearNs44 μ n} (hc : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) {x ξ : T.X} {ε : T.F →+* ℂ}
  {g : T.G} {π : T.F →+* T.F} {π' : μ.M ≃ₐ[ℂ] μ.M} (pl : μ.MatrixLinearNs760 (o.mat g) π') (h_step_hyp_8034 : ∀ f, ψ (π f) = π' (ψ f))
  {κ : ArtinGaloisJoinNs n → ArtinGaloisJoinNs n → T.F} {j : Matrix (ArtinGaloisJoinNs n) (Fin N) T.F} {w : Fin N → List (Fin n)} {b : Fin N → Fin n} {I : MatrixLinearNs1568 (ArtinGaloisJoinNs n) n N}
variable (I w b) in
def coreArithmeticDef_770 : Prop := (I.IsCombinatoricsGraphLePred60 = fun i u u' => absDef_16 u' = i :: absDef_16 u ∧ u'.2 = u.2) ∧ (I.z = fun b => (fun _ => none, b)) ∧
  ∀ k, absDef_16 (I.β k) = w k ∧ (I.β k).2 = b k
theorem core_arithmetic_exists_lem_620 (h : ∀ i, (w i).length ≤ 2) (b : Fin N → Fin n) : ∃ I, coreArithmeticDef_770 w b I := by
  choose β h1 h2 using fun k => polynomial_rings_eq_of_abs_lem_4 (w k) (Nat.le_succ_of_le (h k)) (b k)
  choose val_fld_6250 h3 h4 using fun l k => polynomial_rings_eq_of_abs_lem_4 (l :: w k) (Nat.succ_le_succ (h k)) (b k)
  exact ⟨⟨_, _, β, val_fld_6250, fun l k => show absDef_16 (val_fld_6250 l k) = l :: absDef_16 (β k) ∧ (val_fld_6250 l k).2 = (β k).2 by rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩⟩,
    rfl, rfl, fun k => ⟨h1 k, h2 k⟩⟩
include hc h_step_hyp_8034 in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 {Γ e} : PolynomialRingsNs1582 I (fun o => (j.map (core_arithmetic_eq_lem_6 π a.d o)).map ψ) (ψ ∘ card_le_lem_444 a.d κ (π ∘ a.t)) Γ e ↔
    PolynomialRingsNs1582 I (fun o => (j.map ψ).map (core_arithmetic_eq_lem_6 π'.toRingHom (fun i => (c.δ i).restrictScalars ℤ) o))
      (card_le_lem_444 (fun i => (c.δ i).restrictScalars ℤ) ((of κ).map ψ) fun b => π' (c.t b)) Γ e := by
  refine iff_of_eq (congrArg₂ (PolynomialRingsNs1582 I · · Γ e) (funext fun o => Matrix.ext fun u i => ?_) (funext fun i => ?_))
  · rcases o with (_ | _) | l
    exacts [rfl, h_step_hyp_8034 _, (hc l).2 _]
  · rcases i with ⟨_ | l, u, v⟩ | ⟨p, l⟩
    exacts [rfl, (hc l).2 _, ((hc l).2 _).trans (congrArg (c.δ l) ((h_step_hyp_8034 _).trans (congrArg π' (hc p).1)))]
include hc pl h_step_hyp_8034 in
theorem core_arithmetic_exists_of_matrix_sum_lem (wi : coreArithmeticDef_770 w b I) {V : Matrix (Fin N) (Fin D.n) μ.M} {W : Matrix (Fin D.n) (Fin N) μ.M}
    (artinGaloisDef_1574 : j.map ψ * V = of fun u => c.row (absDef_16 u) u.2) (matrixDetDef_36 : V * W = 1) (hκ : ∀ u, (π' ∘ c.row (absDef_16 u) u.2) ᵥ*
      (coeff_deg_sum_mem_lem (o.mat g)).map (algebraMap ℂ μ.M) = ∑ v, ψ (κ u v) • c.row (absDef_16 v) v.2) :
    ∃ Γ e, PolynomialRingsNs1582 I (fun o => (j.map (core_arithmetic_eq_lem_6 π a.d o)).map ψ) (ψ ∘ card_le_lem_444 a.d κ (π ∘ a.t)) Γ e := by
  have k : ∀ u, (π' ∘ c.row (absDef_16 u) u.2) ᵥ* (coeff_deg_sum_mem_lem (o.mat g)).map (algebraMap ℂ μ.M) =
      ((of κ).map ψ * of fun u : ArtinGaloisJoinNs n => c.row (absDef_16 u) u.2) u := fun u =>
    (hκ u).trans (vecMul_eq_sum ((of κ).map ψ u) (of fun u : ArtinGaloisJoinNs n => c.row (absDef_16 u) u.2)).symm
  have tensorKronecker := fun u => (k u).symm.trans (P.matrix_linear_eq_of_det_lem_74 c (P.matrix_det_eq_lem_236 g) pl (absDef_16 u) u.2).symm
  simp only [polynomial_rings_eq_of_mvpoly_poly_lem_4 hc h_step_hyp_8034]
  refine core_arithmetic_eq_of_matrix_lem_106 (g := (coeff_deg_sum_mem_lem (o.mat g)).map (algebraMap ℂ μ.M)) artinGaloisDef_1574 matrixDetDef_36 (fun i u u' h => ?_) (funext k) (fun p => ?_) fun i r => ?_
  · rw [wi.1] at h
    change c.δ i ∘ c.row (absDef_16 u) u.2 = c.row (absDef_16 u') u'.2
    rw [h.1, h.2]
    rfl
  · rw [tensorKronecker, wi.2.1]
    exact P.sum_exists_lem_66 (c := c) (c' := P.pull c (P.matrix_det_eq_lem_236 g) pl) p
  · refine (congrArg (c.δ i ∘ ·) (tensorKronecker (I.β r))).trans ((P.sum_eq_lem_2072 (c := P.pull c (P.matrix_det_eq_lem_236 g) pl) (c' := c) i _).trans
      (Finset.sum_congr rfl fun l _ => ?_))
    have h := I.h l r
    rw [wi.1] at h
    rw [tensorKronecker, h.1, h.2]
    rfl
include abs_exists_lem_148 hc pl h_step_hyp_8034 in
theorem deriv_coeff_eq_zero_of_diff_has_deriv_lem (schemes_curves_eq_lem_2204 : IsTendstoEventuallyPred2) (wi : coreArithmeticDef_770 w b I) (iso : D.MatrixLinearNs62 D (o.mat g)) (norm_sum_eq_lem_28 : ArtinGaloisNs2082 D (o.mat g) (o.pr x)) (polynomial_rings_eq_lem_3886 : c.MatrixLinearNs2330 (o.pr x)) (hx : a.ArtinGaloisNs846 x)
    (core_arithmetic_iff_lem_206 : ∀ f z, Val m.Γ x f z → IsSchemesCurvesMemPred16 (ψ f)) (h_exists_hyp_320 : ∀ u v, ∃ z, Val ⊥ x (κ u v) z) {v : Matrix (ArtinGaloisJoinNs n) (Fin N) ℂ}
    (core_arithmetic_eq_lem_15176 : ∀ u i, Val m.Γ x (j u i) (v u i)) (IsNormLePred22 : CoreArithmeticNs966 I v) (q : Qq I (fun o => (j.map (core_arithmetic_eq_lem_6 π a.d o)).map ε, ε ∘ card_le_lem_444 a.d κ (π ∘ a.t))) :
    ∃ Z : CoreArithmeticNs1920 N T.F, Z * j.submatrix I.β id = 1 ∧ ((j * Z).map ψ * of fun i => c.row (w i) (b i)) = of fun u => c.row (absDef_16 u) u.2 := by
  have h_val_lt_hyp_20 : ∀ f z, Val ⊥ x f z → Val ⊥ x (π f) z := fun f z h => by
    rw [abs_exists_lem_148.val] at h ⊢
    have k := (pl (ψ f)).2 _ polynomial_rings_eq_lem_3886.1
    rw [norm_sum_eq_lem_28.1] at k
    rw [h_step_hyp_8034]
    exact ⟨k.1.2 h.1, (k.2 (k.1.2 h.1)).trans h.2⟩
  have h_step_hyp_10530 : ∀ i f, (∃ z, Val ⊥ x f z) → ∃ z, Val ⊥ x (a.d i f) z := fun i f ⟨z, h⟩ =>
    ⟨_, (abs_exists_lem_148.val _ _ _).2 ⟨(hc i).2 f ▸ (polynomial_rings_eq_lem_3886.2 i).2 _ ((abs_exists_lem_148.val _ _ _).1 h).1, rfl⟩⟩
  choose val_iff_lem_160 hd using fun i u k => linear_recurrence_exists_lem_94 m a x hx i _ _ (core_arithmetic_eq_lem_15176 u k)
  choose k' hk using show ∀ i, ∃ z, Val ⊥ x (card_le_lem_444 a.d κ (π ∘ a.t) i) z by
    rintro (⟨_ | l, u, v⟩ | ⟨p, l⟩)
    exacts [h_exists_hyp_320 u v, h_step_hyp_10530 l _ (h_exists_hyp_320 u v), h_step_hyp_10530 l _ ⟨_, h_val_lt_hyp_20 _ _ (P.tensor_liouville_eq_zero_lem_4 (polynomial_rings_eq_lem_452 a hx p))⟩]
  obtain ⟨-, Γ, e, Z, E, z⟩ := finrank_exists_of_card_abs_lem (I := I) ε (w := fun o => j.map (core_arithmetic_eq_lem_6 π a.d o)) (w' := Sum.elim (fun _ => v) fun i => of (val_iff_lem_160 i)) (by
    rintro ((_ | _) | l) u i
    exacts [P.tensor_liouville_eq_zero_lem_4 (core_arithmetic_eq_lem_15176 u i), h_val_lt_hyp_20 _ _ (P.tensor_liouville_eq_zero_lem_4 (core_arithmetic_eq_lem_15176 u i)), P.tensor_liouville_eq_zero_lem_4 (hd l u i)]) hk (fun _ => IsNormLePred22.1) q
  have E' := (polynomial_rings_eq_of_mvpoly_poly_lem_4 hc h_step_hyp_8034).1 (E.map ψ)
  have mvpolyPolyDef_182 : ∀ f : linearRecurrenceDef_30 T ⊥ x, ψ f ∈ μ.O (o.pr x) := fun f => ((abs_exists_lem_148.val _ _ _).1 (linear_recurrence_iff_lem_72 f)).1
  have z' : (Z.map (↑)).map ψ * (j.map ψ).submatrix I.β id = 1 :=
    (Matrix.map_mul (f := ψ)).symm.trans ((congrArg (·.map ψ) z).trans (Matrix.map_one _ ψ.map_zero ψ.map_one))
  let Q : MatrixLinearNs1610 μ.M N n := ⟨c.t, fun i => (c.δ i).restrictScalars ℤ, 0, 0, fun i => ((Γ i).map (↑)).map ψ, (j.map ψ).submatrix I.z id, 0⟩
  have idealSubmoduleDef := IsAbsExistsPred204 Q (j := j.map ψ) (fun p => congrArg (j.map ψ) (congrFun wi.2.1 p)) fun i u u' h => E'.1 i u u' (wi.1 ▸ h)
  have matrix_linear_eq_lem_8048 : (of fun i => Q.mvpoly_poly_ideal_eq_zero_lem_10 (w i) (b i)) = (j.map ψ).submatrix I.β id :=
    funext fun i => (congrArg₂ Q.mvpoly_poly_ideal_eq_zero_lem_10 (wi.2.2 i).1 (wi.2.2 i).2).symm.trans (idealSubmoduleDef _)
  obtain ⟨X, hX⟩ := IsNormLePred22.2
  refine ⟨Z.map (↑), z, funext fun u => ?_⟩
  have U := schemes_curves_eq_lem_2204 D K μ n c N _ π' _ Q ((e.map (↑)).map ψ) ((Z.map (↑)).map ψ) w b iso norm_sum_eq_lem_28 pl polynomial_rings_eq_lem_3886
    (fun i => ⟨rfl, (hc i).1 ▸ core_arithmetic_iff_lem_206 _ _ (polynomial_rings_eq_lem_452 a hx i), fun _ => rfl⟩)
    (fun i p => ⟨⟨((abs_exists_lem_148.val _ _ _).1 (P.tensor_liouville_eq_zero_lem_4 (core_arithmetic_eq_lem_15176 _ _))).1, core_arithmetic_iff_lem_206 _ _ (core_arithmetic_eq_lem_15176 _ _)⟩, fun k => ⟨mvpolyPolyDef_182 _, fun γ h σ s => ?_, mvpolyPolyDef_182 _, mvpolyPolyDef_182 _,
      fun γ h σ s => ?_⟩⟩)
    (by rw [matrix_linear_eq_lem_8048]; exact z')
    (P.card_exists_of_matrix_lem_2 ((congrArg (· * X) (Matrix.ext fun p k => ((abs_exists_lem_148.val _ _ _).1 (P.tensor_liouville_eq_zero_lem_4 (core_arithmetic_eq_lem_15176 (I.z p) k))).2)).trans hX))
    (flat E' z' fun i f => (P.sum_eq_lem_792 (P.pull c (P.matrix_det_eq_lem_236 g) pl) c i _).trans
      (Finset.sum_congr rfl fun l _ => congrArg _ (P.det_eq_lem_286 _ _)))
    ((congrArg (submatrix · I.z id) E'.2.1).trans E'.2.2.1) (absDef_16 u) u.2
  · rw [idealSubmoduleDef] at U
    rw [Matrix.map_mul]
    exact U.symm
  · refine congrFun₂ (witt_subspace_exists_lem_116 σ.toRingHom z' (Matrix.ext fun _ _ => core_arithmetic_iff_lem_206 _ _ (core_arithmetic_eq_lem_15176 _ _) γ h σ s) ?_) p k
    rw [show (j.map ψ).submatrix I.β id * Q.Γ i = _ from (E.map ψ).artinGaloisDef_1432 i]
    exact Matrix.ext fun _ _ => (map_sub σ _ _).trans (congrArg₂ _ (core_arithmetic_iff_lem_206 _ _ (core_arithmetic_eq_lem_15176 _ _) γ h σ s) (core_arithmetic_iff_lem_206 _ _ (hd _ _ _) γ h σ s))
  · refine congrFun₂ (witt_subspace_exists_lem_116 σ.toRingHom z' (Matrix.ext fun _ _ => core_arithmetic_iff_lem_206 _ _ (core_arithmetic_eq_lem_15176 _ _) γ h σ s) ?_) p k
    rw [mul_eq_one_comm.1 z']
    exact Matrix.map_one _ (map_zero _) (map_one _)

include H abs_exists_lem_148 hc pl h_step_hyp_8034 in
theorem small (schemes_curves_eq_lem_2204 : IsTendstoEventuallyPred2) (h0 : MatrixLinearNs14 m R) (idealNormIdealDiscrDef_2 : N ≤ R) (gp : CoreArithmeticNs4008 ξ ε) (iso : D.MatrixLinearNs62 D (o.mat g)) (norm_sum_eq_lem_28 : ArtinGaloisNs2082 D (o.mat g) (o.pr x))
    (polynomial_rings_eq_lem_3886 : c.MatrixLinearNs2330 (o.pr x)) (hx : a.ArtinGaloisNs846 x) (core_arithmetic_iff_lem_206 : ∀ f z, Val m.Γ x f z → IsSchemesCurvesMemPred16 (ψ f)) (pb : PolynomialRingsNs1260 g π)
    (coreArithmeticDef_584 : ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c) {p : (m.κ → ℂ) → ℂ} (hp : MatrixLinearNs2040 ℂ R p) (h_step_hyp_44194 : ∀ x, T.ev x (m.J a.I) = p (polynomial_rings_eq_lem_4492 m x))
    (matrixLinearDef_1608 : IsArtinGaloisEqPred1018 ℂ R (polynomial_rings_eq_lem_4492 m x)) (r1 : ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (polynomial_rings_eq_lem_4492 m ξ)) (r2 : ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (polynomial_rings_eq_lem_4492 m (g • ξ)))
    {Q : MatrixLinearNs1610 (linearRecurrenceDef_30 T m.Γ x) N n} (ok : Q.ConvexMeasureSitesNs2) (re : MatrixLinearNs2048.Real c Q (ψ.comp (linearRecurrenceDef_30 T m.Γ x).subtype) (of fun i => c.row (w i) (b i)))
    (hw : ∀ i, (w i).length ≤ 2 ∧ Q.mvpoly_poly_ideal_eq_zero_lem_10 (w i) (b i) = Pi.single i 1) {Y : CoreArithmeticNs1920 N (linearRecurrenceDef_30 T m.Γ x)}
    (kl : (of fun i => c.row (w i) (b i)) * (matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ *
      Y.map (ψ.comp (linearRecurrenceDef_30 T m.Γ x).subtype) = 1)
    (hj : ∀ u k, ψ (j u k) = matrixMatrixDef_4 c (absDef_16 u) u.2 (w k) (b k) ∧ ArtinGaloisNs2824 R m a (fun _ => True) (j u k))
    (h_step_hyp_9364 : ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) fun u v => ε (κ u v)) (h_exists_hyp_320 : ∀ u v, ∃ z, Val ⊥ x (κ u v) z) (hκ : ∀ u, (π' ∘ c.row (absDef_16 u) u.2) ᵥ*
      (coeff_deg_sum_mem_lem (o.mat g)).map (algebraMap ℂ μ.M) = ∑ v, ψ (κ u v) • c.row (absDef_16 v) v.2) :
    ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 H.g h0.1).convex_measure_le_lem_54 28) (polynomial_rings_eq_lem_4492 m ξ) (of fun (u : ArtinGaloisJoinNs n) k => ε (Q.mvpoly_poly_ideal_eq_zero_lem_10 (absDef_16 u) u.2 k)) := by
  obtain ⟨I, wi⟩ := core_arithmetic_exists_lem_620 (fun i => (hw i).1) b
  have u0 := fun i => (coreArithmeticDef_1832 H.g h0.1).up (Nat.zero_le i)
  have := fun i => H.matrixMatrixDef_114.coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g h0.1).abs_lt_lem_418 i)
  have := polynomial_rings_ne_zero_lem_12 H h0.1 h0.2.1
  have := polynomial_rings_ne_zero_lem_12 H h0.1 (a.hn.trans_le h0.2.2.2.1)
  have := polynomial_rings_ne_zero_lem_12 H h0.1 idealNormIdealDiscrDef_2
  have wittSubspaceDef_592 := fun i => polynomial_rings_le_lem_8 H h0.1 (Fintype.card (ArtinGaloisJoinNs n)) i
  have h_step_hyp_54526 : a.ArtinGaloisNs846 ξ := one_smul T.G ξ ▸ polynomial_rings_eq_lem_3570 a gp.1 hx 1
  obtain ⟨r, hr⟩ : ∃ r, r = of fun u : ArtinGaloisJoinNs n => Q.mvpoly_poly_ideal_eq_zero_lem_10 (absDef_16 u) u.2 := ⟨_, rfl⟩
  have e1 : r.map (ψ.comp (linearRecurrenceDef_30 T m.Γ x).subtype) * (of fun i => c.row (w i) (b i)) = of fun u => c.row (absDef_16 u) u.2 :=
    hr ▸ funext fun u => P.matrix_linear_eq_lem_6964 re _ _
  have e2 : j.map ψ = (of fun u : ArtinGaloisJoinNs n => c.row (absDef_16 u) u.2) * ((matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ) :=
    Matrix.ext fun u k => (hj u k).1
  have tr := fun V W => core_arithmetic_exists_of_matrix_sum_lem (j := j) (V := V) (W := W) (κ := κ) hc pl h_step_hyp_8034 wi
  have logFinPlaceDef := fun j v => deriv_coeff_eq_zero_of_diff_has_deriv_lem (j := j) (v := v) (ε := ε) abs_exists_lem_148 hc pl h_step_hyp_8034 schemes_curves_eq_lem_2204 wi iso norm_sum_eq_lem_28 polynomial_rings_eq_lem_3886 hx core_arithmetic_iff_lem_206 h_exists_hyp_320
  generalize (of fun i => c.row (w i) (b i)) = 𝓔 at *
  have matrix_linear_eq_lem_9940 : j.map ψ * Y.map (ψ.comp (linearRecurrenceDef_30 T m.Γ x).subtype) = r.map (ψ.comp (linearRecurrenceDef_30 T m.Γ x).subtype) := by
    rw [e2, ← e1, Matrix.mul_assoc _ 𝓔, Matrix.mul_assoc, ← Matrix.mul_assoc 𝓔, kl, Matrix.mul_one]
  have matrix_linear_eq_lem_662 : j * Y.map (↑) = r.map (↑) := Matrix.map_injective ψ.injective ((Matrix.map_mul (f := ψ)).trans matrix_linear_eq_lem_9940)
  replace tr := tr (Y.map (ψ.comp (linearRecurrenceDef_30 T m.Γ x).subtype) * 𝓔) ((matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ * 𝓔ᵀ) (by rw [← Matrix.mul_assoc, matrix_linear_eq_lem_9940, e1])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc 𝓔, mul_eq_one_comm.1 kl]) hκ
  have hC : ∀ v : Matrix (ArtinGaloisJoinNs n) (Fin N) ℂ, (∀ u i, Val ⊥ x (j u i) (v u i)) → CoreArithmeticNs966 I v := fun v core_arithmetic_eq_lem_15176 => by
    have := (linearRecurrenceDef_204 T m.Γ x).charZero
    obtain ⟨X, hX⟩ := convexMeasureDef_36 ok
    have e : v * Y.map (linearRecurrenceDef_204 T m.Γ x) = r.map (linearRecurrenceDef_204 T m.Γ x) := Matrix.ext fun u k => linear_recurrence_eq_lem_438
      (sum_mem_lem_4 _ fun i => linear_recurrence_eq_lem_120 (core_arithmetic_eq_lem_15176 u i) (P.tensor_liouville_eq_zero_lem_4 (linear_recurrence_iff_lem_72 (Y i k))))
      ((congrArg (Val ⊥ x · _) (congrFun₂ matrix_linear_eq_lem_662 u k)).mpr (P.tensor_liouville_eq_zero_lem_4 (linear_recurrence_iff_lem_72 (r u k))))
    have one := Matrix.map_one (n := Fin N) _ (linearRecurrenceDef_204 T m.Γ x).map_zero (linearRecurrenceDef_204 T m.Γ x).map_one
    have rβ : r.submatrix I.β id = 1 := funext fun k => by
      rw [hr]
      change Q.mvpoly_poly_ideal_eq_zero_lem_10 (absDef_16 (I.β k)) (I.β k).2 = _
      rw [(wi.2.2 k).1, (wi.2.2 k).2, (hw k).2]
      exact funext fun l => (Pi.single_apply k 1 l).trans (if_congr eq_comm rfl rfl)
    have separable_eq_lem_16 : r.submatrix I.z id = Q.l := by rw [hr, wi.2.1]; rfl
    refine ⟨(isUnit_det_of_right_inverse ((congrArg (submatrix · I.β id) e).trans
      ((congrArg (·.map (linearRecurrenceDef_204 T m.Γ x)) rβ).trans one))).ne_zero, Y.map (linearRecurrenceDef_204 T m.Γ x) * X.map (linearRecurrenceDef_204 T m.Γ x), ?_⟩
    rw [← Matrix.mul_assoc, show v.submatrix I.z id * Y.map (linearRecurrenceDef_204 T m.Γ x) = Q.l.map (linearRecurrenceDef_204 T m.Γ x) from (congrArg (submatrix · I.z id) e).trans
      (congrArg (·.map (linearRecurrenceDef_204 T m.Γ x)) separable_eq_lem_16), ← Matrix.map_mul, hX]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have IsMvpolyPolyCoeffNeZeroPred := core_arithmetic_eq_lem_154 H h0.1 0 (card_le_lem_80 _ (fun b : Fin n => a.I (b.cast a.hn).succ) (a.I 0)) (card_le_lem_720 h0.2.1) r2
  rw [← funext fun b => linear_recurrence_eq_lem_438 (gp.2 _) ((coreArithmeticDef_584 _ _ _).2 (P.tensor_liouville_eq_zero_lem_4 (polynomial_rings_eq_lem_452 a (polynomial_rings_eq_lem_3570 a gp.1 hx g) b)))] at IsMvpolyPolyCoeffNeZeroPred
  have matrix_linear_exists_lem_470 := fun i => H.matrix_linear_exists_lem_470 T m _ (polynomial_rings_le_lem_500 h0 (u0 i)) ξ ε gp n a
  obtain ⟨j', ⟨v, core_arithmetic_eq_lem_15176, IsNormLePred22⟩, q, rj⟩ := spec H a (polynomial_rings_le_lem_500 h0 (u0 6)) gp hx pb coreArithmeticDef_584 (fun j => (hp j).imp fun _ h => ⟨PolynomialRingsNs274.polynomial_rings_eq_lem_1320 h.1 (u0 _), h.2⟩)
    h_step_hyp_44194 (fun j => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (matrixLinearDef_1608 j) (u0 _)) (matrix_linear_eq_lem_7370 r1 (u0 _)) (matrix_linear_eq_lem_7370 r2 (u0 _)) (wittSubspaceDef_592 5).le ((Fintype.card_fin N).trans_le (idealNormIdealDiscrDef_2.trans (u0 _)))
    (polynomial_rings_le_lem_8 H h0.1 (Fintype.card (tensorLiouvilleDef_74 (ArtinGaloisJoinNs n) n)) 5).le (fun u k => (hj u k).2.imp fun _ h => ⟨h.1.trans (u0 _), h.2⟩)
    (k := card_le_lem_444 a.d κ (π ∘ a.t)) (polynomial_rings_eq_lem_1738.2 (by
      rintro (⟨_ | l, u, v⟩ | ⟨p, l⟩)
      exacts [matrix_linear_eq_lem_7370 (polynomial_rings_eq_lem_1738.1 (polynomial_rings_eq_lem_1738.1 h_step_hyp_9364 u) v) (u0 _), matrix_linear_eq_lem_7370 (matrix_linear_exists_lem_470 5 l _ h_step_hyp_54526 (matrix_linear_eq_lem_7370 (polynomial_rings_eq_lem_1738.1 (polynomial_rings_eq_lem_1738.1 h_step_hyp_9364 u) v) (u0 _)))
        ((coreArithmeticDef_1832 H.g h0.1).computable_eq_lem_30 5).ge, matrix_linear_eq_lem_7370 (matrix_linear_exists_lem_470 5 l _ h_step_hyp_54526 (polynomial_rings_eq_lem_1738.1 IsMvpolyPolyCoeffNeZeroPred p)) ((coreArithmeticDef_1832 H.g h0.1).computable_eq_lem_30 5).ge]))
    (PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 (polynomial_rings_eq_lem_2930 (coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g h0.1).abs_lt_lem_418 (1 + 1))) I) (polynomial_rings_le_lem_80 H h0.1 2 30))
    (PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 (matrix_exists_lem_56 (coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g h0.1).abs_lt_lem_418 (1 + 1))) I) (polynomial_rings_le_lem_80 H h0.1 2 36)) hC
    fun x' w' k' h1 h2 d => (finrank_exists_of_card_abs_lem ψ (w := fun o => j.map (core_arithmetic_eq_lem_6 π a.d o)) h1 h2 d fun _ => tr).1
  obtain ⟨Z, z, matrix_linear_eq_lem_8308⟩ := logFinPlaceDef j' v core_arithmetic_eq_lem_15176 IsNormLePred22 q
  have core_arithmetic_eq_lem_18972 : j' * Z = r.map (↑) := Matrix.map_injective ψ.injective (by
    have := congrArg (· * (matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ * 𝓔ᵀ * Y.map (ψ.comp (linearRecurrenceDef_30 T m.Γ x).subtype)) (matrix_linear_eq_lem_8308.trans e1.symm)
    simp only [Matrix.mul_assoc] at this kl
    rwa [kl, Matrix.mul_one, Matrix.mul_one] at this)
  have := core_arithmetic_eq_lem_154 H h0.1 (22 + 1) (matrix_sum_eq_lem_64 _ I) (card_le_lem_720 h0.2.1) (matrix_linear_eq_lem_7370 rj (Function.iterate_add_apply F 17 6 R).ge)
  rw [inv_eq_left_inv (A := (j'.map ε).submatrix I.β id) (B := Z.map ε) ((Matrix.map_mul (f := ε)).symm.trans
    ((congrArg (·.map ε) z).trans (Matrix.map_one _ ε.map_zero ε.map_one))), ← Matrix.map_mul, core_arithmetic_eq_lem_18972, hr] at this
  exact this
end PureShimuraBounds.C.J
