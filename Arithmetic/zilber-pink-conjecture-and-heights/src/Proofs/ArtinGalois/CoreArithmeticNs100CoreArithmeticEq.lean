import Proofs.SchemesCurves.CoreArithmeticNs100ConvexMeasureMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.CoreArithmeticNs100
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 IsLocalRing
open Subring (inclusion)
open MatrixLinearNs2048 (MatrixLinearNs62 ArtinGaloisNs2926)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {l N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} {p : ℕ} [hp : Fact p.Prime] {v : CoreArithmeticNs226 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.ArtinGaloisNs2300 v M R} {δ' : W.ArtinGaloisNs2300 v M' R'} {a : ComplexAnalyticNs64 v C s M} {b : ComplexAnalyticNs64 v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : IsPolynomialRingsEqPred490 D.n ℝ} {α : CoreArithmeticNs1920 D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
  (A : W.SchemesCurvesNs726 H N) (P : W.PolynomialRingsNs172 N v)
include A P

theorem core_arithmetic_eq_lem_236 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (polynomial_rings_eq_lem_4160 : IsMatrixLinearIffPred150) (core_arithmetic_eq_lem_1822 : IsPrimeExistsPred118) (matrix_linear_mem_lem_1994 : IsSchemesCurvesExistsPred64) (h : ConvexMeasureNs74 a δ ι) (r : a.R) (n : ¬ (p : a.R) ∣ r) :
    ∃ a' ∈ W.IsAbsExistsPred2 v M, ∃ η, PolynomialRingsNs2010 a a' r η := by
  obtain ⟨r₀, e⟩ := h.cp.2.2.1 r
  have matrixLinearDef_1292 := artin_galois_eq_lem_3604 schemes_curves_eq_lem_1186 δ.matrixLinearDef_1292 (a := r₀) fun u => n (by simpa using e.add (val_iff_lem_160 ι u))
  set h_eq_hyp_66 := algebraMap R (Localization.Away r₀) with e₀
  obtain ⟨x, y, t, -⟩ := (polynomial_rings_eq_lem_4160 _ _ _ _ W _ H _ A p v P M R δ).2.2.2 _ h_eq_hyp_66 matrixLinearDef_1292 1 fun u =>
    ((Ideal.Quotient.isDomain_iff_prime _).1 matrixLinearDef_1292.2.2).ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 u))
  obtain ⟨a', ι', h'⟩ := mk A P tendsto_eq_lem_400 core_arithmetic_eq_lem_1822 (push δ h_eq_hyp_66 matrixLinearDef_1292 x t)
  obtain ⟨η, e', -⟩ := lift tendsto_eq_lem_400 h a'.tendsto_eq_lem_400 (ι'.comp h_eq_hyp_66)
  have c : ∀ q, η (ι q) = ι' (h_eq_hyp_66 q) := RingHom.congr_fun e'
  have d := c r₀ ▸ val_abs_ne_zero_lem_4 η e
  refine ⟨a', convex_measure_mem_lem_12 h', η, statement_type_bridge A P matrix_linear_mem_lem_1994 h' h (h_eq_hyp_66 := h_eq_hyp_66) ⟨rfl, rfl, fun _ => rfl⟩ (fun _ _ t => t) e',
    core_arithmetic_exists_lem_1170 a'.tendsto_eq_lem_400 ((IsLocalization.Away.algebraMap_isUnit r₀).map ι') d, fun q => ?_, fun q u => ?_, fun x y E u => ?_, fun T _ f k u => ?_⟩
  · obtain ⟨q₁, e₁⟩ := h'.cp.2.2.1 q
    obtain ⟨k, q₀, e₂⟩ := IsLocalization.Away.surj r₀ q₁
    refine ⟨ι q₀, k, ?_⟩
    convert ((d.trans (sub_dvd_pow_sub_pow _ _ k)).mul_right q).add (e₁.mul_left (ι' (h_eq_hyp_66 r₀) ^ k)) using 1
    rw [c, e₀, ← e₂, map_mul, map_pow]; ring
  · obtain ⟨q₀, e₁⟩ := h.cp.2.2.1 q
    simpa using e₁.add (val_iff_lem_160 ι (((schemes_curves_eq_lem_1186 _ R _ δ.matrixLinearDef_1292.1).2.2.2.1 _ h_eq_hyp_66).2 p (artin_galois_dvd_lem_6 r₀) δ.matrixLinearDef_1292 matrixLinearDef_1292 q₀ (h'.cp.2.2.2 _
      (by simpa [c] using u.sub (val_abs_ne_zero_lem_4 η e₁)))))
  · have := (h.on _ _ _).1 u
    rw [RingHom.comp_assoc, e'] at this
    exact (h'.on _ _ _).2 this
  · have u₀ : IsUnit ((f.comp ι) r₀) := core_arithmetic_exists_lem_1170 k u (dvd_sub_comm.1 (val_abs_ne_zero_lem_4 f e))
    obtain ⟨f', e₁, h_step_hyp_23422⟩ := lift tendsto_eq_lem_400 h' k (IsLocalization.Away.lift r₀ u₀)
    refine ⟨f', cont_eq_zero_lem tendsto_eq_lem_400 h k ?_, fun g u => h_step_hyp_23422 g (IsLocalization.ringHom_ext (Submonoid.powers r₀) ?_)⟩
    · rw [RingHom.comp_assoc, e', ← RingHom.comp_assoc, e₁, IsLocalization.Away.lift_comp]
    · rw [IsLocalization.Away.lift_comp, RingHom.comp_assoc, ← e', ← RingHom.comp_assoc, u]
theorem artin_galois_iff_lem_518 (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (schemes_curves_eq_lem_1740 : IsCoprimeExistsPred2) (new : IsCoprimeExistsPred8) (core_arithmetic_eq_lem_1822 : IsPrimeExistsPred118) {φ : W.S j →+* R} {g} (measurableDef_2 : φ.Etale) (is : MatrixLinearNs62 (W.P j) W.𝒬 φ g) {x : R →+* v.V}
    (t : W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v (x.comp φ))) : ∃ a ∈ W.IsAbsExistsPred2 v 3, ∃ (ψ : R →+* a.R) (x' : a.R →+* v.V), x'.comp ψ = x ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - ψ r₀) ∧
      (∀ ξ y E, a.ArtinGaloisNs2186 ξ y E ↔ W.ArtinGaloisNs1088 y ((polynomialRingsDef_562 v (ξ.comp ψ)).comp φ) ∧ E = g.map (polynomialRingsDef_562 v (ξ.comp ψ)) * W.E j y) ∧
      ∀ b, a.t b = ψ (φ ((W.P j).t b)) ∧ ArtinGaloisNs2926 (W.P j) (ψ.comp φ) (g.map ψ) (a.d b) (a.A b) := by
  obtain ⟨Q, _, δ, η, x', rfl, coreArithmeticDef_1410, eg, c, rfl, t', k⟩ := (new _ _ _ _ W _ H _ A p v P).2.1 3 j _ (schemes_curves_eq_lem_1740 _ _ _ _ W _ H _ A p v P j).1 _ y R φ g x
    (core_arithmetic_eq_of_prime_lem_4 P (Nat.coprime_one_left p)).2 t measurableDef_2 is rfl
  have c' : ∀ r : δ.S, δ.lam r = η (φ ⟨r, coreArithmeticDef_1410.le r.2⟩) := fun r => (c ⟨r, _⟩).symm
  obtain ⟨a, ι, h⟩ := mk A P tendsto_eq_lem_400 core_arithmetic_eq_lem_1822 δ
  obtain ⟨z, rfl, -⟩ := on tendsto_eq_lem_400 P h t'
  refine ⟨a, convex_measure_mem_lem_12 h, ι.comp η, z, rfl, fun r => ?_, fun ξ y E => (h.on ξ y E).trans (and_congr ⟨fun t r => ?_, fun t r => ?_⟩ (by rw [eg]; rfl)),
    fun b => ?_⟩
  · obtain ⟨q, e⟩ := h.cp.2.2.1 r
    obtain ⟨_, m, e'⟩ := k q
    obtain ⟨r₀, rfl⟩ := (sup_le le_rfl fun _ ⟨r, e⟩ => ⟨_, (c' r).symm.trans e⟩ : η.range ⊔ δ.lam.range ≤ η.range) m
    exact ⟨r₀, by simpa using e.add (val_abs_ne_zero_lem_4 ι e')⟩
  · exact (congrArg (fun z => W.PolynomialRingsNs1928 y r (ξ (ι z) : ℂ)) (c r)).mpr (t ⟨r.1, _⟩)
  · exact (congrArg (fun z => W.PolynomialRingsNs1928 y r (ξ (ι z) : ℂ)) (c' r)).mpr (t ⟨r.1, _⟩)
  · have := h.t b
    rwa [← show η.comp φ = δ.φ from RingHom.ext c, eg] at this
theorem IsConvexMeasureLePred (sat : IsMatrixLinearEventuallyPred20) (h : ConvexMeasureNs74 a δ ι) {f} (co : SchemesCurvesNs6 a i f) : ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale := by
  obtain ⟨s1, -, witt_subspace_eq_lem_2272, -⟩ := sat _ _ _ _ W _ H _ A p v P M R δ a ι h
  obtain ⟨F, measurableDef_2, IsArtinGaloisLtPred82⟩ := a.measurableDef_2
  set π := Ideal.Quotient.mk (Ideal.span {(p : a.R)})
  let ψ := π.comp (ι.comp δ.φ)
  let f₀ : _ → W.S δ.j := fun l => ⟨_, A.schemes_curves_mem_lem_286 l⟩
  let κ := W.κ.codRestrict (W.S δ.j) A.schemes_curves_mem_lem_20
  have r : ∀ l, π (f l) * ψ (f₀ i) = ψ (f₀ l) := fun l => (map_mul π _ _).symm.trans (congrArg π ((witt_subspace_eq_lem_2272 f₀ fun _ => rfl).2 i f co l))
  have abelianHeightsDef_260 := (r (W.i δ.j)).trans ((congrArg ψ (Subtype.ext (div_self (A.prod_ne_zero_lem_6 _)))).trans (map_one ψ))
  have m : ∀ l, π (f l) ∈ Subring.closure (Set.range fun j => π (f j)) := fun l => Subring.subset_closure ⟨l, rfl⟩
  have submodule_eq_lem_196 := m (W.i δ.j)
  generalize π (f (W.i δ.j)) = w at abelianHeightsDef_260 submodule_eq_lem_196
  have fl : ∀ l, π (f l) = w * ψ (f₀ l) := fun l => by rw [← r l]; linear_combination (-π (f l)) * abelianHeightsDef_260
  have matrix_le_lem_204 : ∀ b (T : Subring _), ψ (κ b) ∈ T := fun b T => by
    obtain ⟨z, u⟩ := matrix_le_lem_204 A P b
    have : (p : a.R) ∣ ι (δ.φ (κ b)) - z := by_contra fun n => by
      obtain ⟨x, y, E, t, k⟩ := s1 _ n
      rw [map_sub, map_intCast] at k
      exact poly_ideal_prime_mem_lem_2 v (isUnit_of_dvd_unit (u y _ ((matrix_linear_exists_lem_586 h t).tensor_liouville_le_lem_2 δ.primeDef_224.le (κ b))) k)
    exact ((Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 this)).trans (map_intCast π z)).symm ▸ intCast_mem T z
  obtain ⟨e, sc⟩ := A.matrix_eq_lem_1402 δ.j
  let h₀ : W.S δ.j := ⟨_, A.schemes_curves_mem_lem_284 δ.j⟩
  have mU : w ^ e * ψ h₀ ∈ Subring.closure (Set.range fun j => π (f j)) := by
    rw [show h₀ = eval₂ κ f₀ (W.U δ.j) from Subtype.ext (eval₂_comp_left (W.S δ.j).subtype κ f₀ _).symm, eval₂_comp_left, ← sc]
    exact eval₂_mem (fun _ _ => matrix_le_lem_204 _ _) fun l => (fl l ▸ m l :)
  obtain ⟨-, n', h'⟩ := (A.convex_measure_le_lem_3748 (j := δ.j)).1 le_rfl
  have n1 : (N : a.R ⧸ _) * ψ ⟨_, n'⟩ = 1 := by
    rw [← map_natCast ψ, ← map_mul, ← map_one ψ]; exact congrArg ψ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))
  have h1 : ψ h₀ * ψ ⟨_, h'⟩ = 1 := by rw [← map_mul, ← map_one ψ]; exact congrArg ψ (Subtype.ext (mul_inv_cancel₀ (A.gen _).2.1))
  have e1 : N * w * (w ^ e * ψ h₀) * ψ (⟨_, n'⟩ * f₀ i ^ (e + 1) * ⟨_, h'⟩) = 1 := by
    have := congrArg (· ^ (e + 1)) abelianHeightsDef_260
    simp only [map_mul, map_pow, one_pow] at this ⊢
    exact Eq.trans (by ring) ((congrArg₂ (· * ·) (congrArg₂ (· * ·) n1 h1) this).trans (by simp))
  refine ⟨Units.mkOfMulEqOne _ _ e1, mul_mem (mul_mem (natCast_mem _ _) submodule_eq_lem_196) mU, ?_⟩
  have le := Subring.closure_mono (Set.subset_insert (Units.mkOfMulEqOne _ _ e1)⁻¹.1 (Set.range fun j => π (f j)))
  have core_arithmetic_iff_lem_206 : ∀ c c' b, c * c' = N * w * (w ^ e * ψ h₀) → c' ∈ Subring.closure (Set.range fun j => π (f j)) → c * b = 1 →
      b ∈ Subring.closure (insert (Units.mkOfMulEqOne _ _ e1)⁻¹.1 (Set.range fun j => π (f j))) := fun c c' b u k o => by
    convert mul_mem (le k) (Subring.subset_closure (Set.mem_insert _ _)) using 1
    rw [← u, mul_assoc] at e1
    exact left_inv_eq_right_inv ((mul_comm _ _).trans o) e1
  refine schemes_curves_prop_lem_880 (i := map (Int.castRingHom (ZMod p))) (ψ := ψ) (map_surjective _ ZMod.intCast_surjective) (ringHom_ext' (RingHom.ext_int _ _) fun b => ?_)
    (A.measurableDef_2 δ.j).1 measurableDef_2 abelianHeightsDef_260 (le submodule_eq_lem_196) (fun q => Subring.mem_comap.1 (schemes_curves_mem_lem_372 A _ (fun b => Subring.mem_comap.2 (matrix_le_lem_204 b _)) (fun l => ?_) (fun c _ b o u => ?_) q)) fun T u u' => Subring.closure_le.2
      (Set.insert_subset (u' _) (Set.range_subset_iff.2 fun l => (fl l).symm ▸ mul_mem u (u' _)))
  · simp only [RingHom.comp_apply, map_X, IsArtinGaloisLtPred82, eval₂Hom_X', (h.t b).1, ψ]
  · exact Subring.mem_comap.2 (r l ▸ mul_mem (le (m l)) (core_arithmetic_iff_lem_206 w (N * _) _ (by ring) (mul_mem (natCast_mem _ _) mU) abelianHeightsDef_260) :)
  · have o := (map_mul ψ _ _).symm.trans ((congrArg ψ o).trans (map_one ψ))
    rcases u with rfl | rfl
    · exact core_arithmetic_iff_lem_206 _ (w * _) _ (by rw [map_natCast]; ring) (mul_mem submodule_eq_lem_196 mU) o
    · exact core_arithmetic_iff_lem_206 (ψ h₀) (N * w ^ (e + 1)) _ (by ring) (mul_mem (natCast_mem _ _) (pow_mem submodule_eq_lem_196 _)) o
omit A P

theorem IsCoreArithmeticLePred4 (conn : MatrixLinearNs2048.IsConvexMeasureExistsPred152) (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (abs_exists_lem_488 : SchemesCurvesStruct180) (schemes_curves_eq_lem_1740 : IsCoprimeExistsPred2) (polynomial_rings_eq_lem_4160 : IsMatrixLinearIffPred150) (new : IsCoprimeExistsPred8) (core_arithmetic_eq_lem_1822 : IsPrimeExistsPred118) (matrix_linear_mem_lem_1994 : IsSchemesCurvesExistsPred64)
    (sat : IsMatrixLinearEventuallyPred20) : ArtinGaloisNs674 := by
  intro D C s K W l H N A p hp v P 𝒢 ok
  refine ⟨?_, fun g m x y E t => ?_, fun e i y e0 c k => ?_, ?_⟩
  · rintro M a ⟨R, _, δ, ι, h⟩
    exact core_arithmetic_eq_lem_236 A P schemes_curves_eq_lem_1186 tendsto_eq_lem_400 polynomial_rings_eq_lem_4160 core_arithmetic_eq_lem_1822 matrix_linear_mem_lem_1994 h
  · obtain ⟨j, φ, g₀, h⟩ := ok.2.1 g m
    obtain ⟨a, u, ψ, x', e, k, o, c⟩ := artin_galois_iff_lem_518 A P tendsto_eq_lem_400 schemes_curves_eq_lem_1740 new core_arithmetic_eq_lem_1822 h.measurableDef_2.1 h.measurableDef_2.2 (x := x) ((h.on _ _ _).1 t).1
    have measurableDef_2 : ∀ b, ψ (g.t b) = a.t b := fun b => by rw [(c b).1, (h.t b).1]
    refine ⟨a, u, ψ, x', e, fun b => ⟨measurableDef_2 b, congrFun (((conn s _ _ (W.P j) (ψ.comp φ) (A.measurableDef_2 j).2.1 (matrix_det_eq_lem_296 (A.measurableDef_2 j).2.2.1 (ψ.comp φ)) _
      (MatrixLinearNs2048.artin_galois_prop_lem_1306 h.measurableDef_2.2.1 ψ)).1 _ (c b).2.1).unique (sum_eq_lem_1688 (h.t b).2 ψ fun r => ?_) (c b).2)⟩, k, fun ξ y E => (o ξ y E).trans (h.on _ _ _).symm⟩
    have z : MatrixLinearNs2828 g.t := (funext fun b => (h.t b).1 : g.t = φ ∘ _) ▸ ((schemes_curves_eq_lem_1186 _ _ _ (A.measurableDef_2 j).1).2.2.2.1 _ φ).1.2 h.measurableDef_2.1
    have := ((deriv_sum_eq_of_coeff_lem _ _ _ z).2 g.d g.dt).2 _ ψ ((a.d b).toLinearMap.toAddMonoidHom.comp ψ.toAddMonoidHom) (fun r r' => by
      simp [mul_comm]) r
    simpa [measurableDef_2, a.dt] using this
  · haveI := artin_galois_eq_lem_8920 v.V
    haveI := (CharP.charP_iff_prime_eq_zero hp.out).2 (val_eq_zero_lem_4 v)
    obtain ⟨j, ε, t⟩ := (new _ _ _ _ W _ H _ A p v P).1 y ⟨i, c⟩
    have q : ∀ l, residue _ (⟨_, c.2.2.1 l⟩ : v.V) ^ p ^ e = residue _ ⟨_, c.2.2.1 l⟩ := fun l => by
      rw [← map_pow, ← sub_eq_zero, ← map_sub]; exact val_lt_of_mvpoly_poly_lem_10.2 (k l)
    have n := A.complex_analytic_ne_zero_lem_72 t.convex_measure_mem_lem_12 t.le
    have r : ∀ l, residue _ (ε ⟨_, A.schemes_curves_mem_lem_286 l⟩) * residue _ (⟨_, c.2.2.1 (W.i j)⟩ : v.V) = residue _ (⟨_, c.2.2.1 l⟩ : v.V) := fun l =>
      (map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext ((congrArg (· * _) (schemes_curves_mem_lem_324 A t (c := ⟨_, A.schemes_curves_mem_lem_286 l⟩) rfl)).trans (div_mul_div_cancel₀ n))))
    obtain ⟨R, _, φ, g, z, measurableDef_2, is, complexAnalyticDef_58, abelianHeightsDef_16⟩ := A.mvpoly_poly_iff_of_prime_lem j p e hp.out e0 _ ((residue _).comp ε) (schemes_curves_mem_lem_372 A (RingHom.eqLocus ((iterateFrobenius _ p e).comp
      ((residue _).comp ε)) ((residue _).comp ε)) (fun b => by
        obtain ⟨z, u⟩ := matrix_le_lem_204 A P b
        have := (artin_galois_eq_lem_3120 (u y _ (t ⟨_, A.schemes_curves_mem_lem_20 b⟩))).trans (map_intCast _ z)
        exact (congrArg (iterateFrobenius _ p e) this).trans ((map_intCast _ z).trans this.symm)) (fun l => by
        have := q l
        rw [← r l, mul_pow, q] at this
        exact mul_right_cancel₀ (right_ne_zero_of_mul (r i ▸ abelianHeightsDef_410.2 (by simp [c.2.1]))) this) fun a u b o _ =>
      left_inv_eq_right_inv (a := residue _ (ε a)) ((congrArg (_ * ·) u.symm).trans (by rw [← map_mul, mul_comm, o, map_one]))
        (by rw [RingHom.comp_apply, ← map_mul, ← map_mul, o, map_one, map_one]))
    obtain ⟨x, ⟨rfl, rfl⟩, -⟩ := (abs_exists_lem_488 _ _ φ measurableDef_2).1 v.V ε z complexAnalyticDef_58
    obtain ⟨a, u, ψ, x', rfl, w, o, -⟩ := artin_galois_iff_lem_518 A P tendsto_eq_lem_400 schemes_curves_eq_lem_1740 new core_arithmetic_eq_lem_1822 measurableDef_2 is t
    refine ⟨a, u, x', _, (o _ _ _).2 ⟨t, rfl⟩, fun f => (val_lt_of_mvpoly_poly_lem_10 (a := x' f ^ p ^ e - x' f)).1 ?_⟩
    obtain ⟨r₀, w⟩ := w f
    rw [map_sub, map_pow, artin_galois_eq_lem_3120 (val_abs_ne_zero_lem_4 x' w)]
    exact sub_eq_zero.2 (abelianHeightsDef_16 r₀)
  · rintro M a ⟨R, _, δ, ι, h⟩ i f
    exact IsConvexMeasureLePred A P sat h

end PureShimura.PolynomialRingsNs526.CoreArithmeticNs100
