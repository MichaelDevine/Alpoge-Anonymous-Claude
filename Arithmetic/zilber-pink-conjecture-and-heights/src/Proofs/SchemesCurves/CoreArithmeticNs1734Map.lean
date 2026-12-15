import Proofs.CoreArithmetic.CoreArithmeticNs1734MatrixLinearIff
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280 TrivSqZeroExt
section
variable {p n l m : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {R A A' : Type} [CommRing R] [CommRing A] [CommRing A'] {a : CoreArithmeticNs812 n m R}
theorem SchemesCurvesNs588.map {I : Ideal A} {I' : Ideal A'} {x x' : R →+* A} {Y} (h : SchemesCurvesNs588 H a I x x' Y) (f : A →+* A') (hf : I ≤ I'.comap f) :
    SchemesCurvesNs588 H a I' (f.comp x) (f.comp x') (Y.map f) := by
  obtain ⟨h1, q, h2, h3⟩ := h
  refine ⟨fun r => (map_sub f _ _ ▸ Ideal.mem_comap.1 (hf (h1 r)) :), fun J => f (q J), fun J => by simpa using congrArg f (h2 J),
    fun k => (h3 k).mono fun N h i j => ?_⟩
  have := Ideal.le_comap_pow f k (Ideal.pow_right_mono hf k (h i j))
  simpa [Matrix.sum_apply] using this
theorem CoreArithmeticNs2796.map {φ : A →+* A} {φ' : A' →+* A'} {x : R →+* A} {G} (h : CoreArithmeticNs2796 p H a φ x G) (f : A →+* A')
    (e : f.comp φ = φ'.comp f) : CoreArithmeticNs2796 p H a φ' (f.comp x) (G.map f) := by
  obtain ⟨Y, t, rfl⟩ := h
  have := t.map f (I' := Ideal.span {(p : A')}) ((Ideal.span_singleton_le_iff_mem _).2
    (Ideal.mem_comap.2 (map_natCast f p ▸ Ideal.mem_span_singleton_self _)))
  rw [← RingHom.comp_assoc x φ f, e] at this
  exact ⟨_, this, Matrix.map_mul⟩
theorem matrix_linear_eq_lem_128 {κ ι : Type} [Field κ] [Fintype ι] {I : Ideal R} (π : R →+* κ) (d : Fin m → Derivation ℤ R R) (t : Fin m → R)
    (dt : ∀ i j, d i (t j) = if i = j then 1 else 0) (hI : ∀ r ∈ I, π r = 0 ∧ ∀ i, π (d i r) = 0) (f : ι → R) (h : (R ⧸ I)ˣ)
    (h1 : h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk I (f j)))
    (h2 : (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk I (f j)))).subtype.Etale) :
    ∃ s : Fin m → ι, π (Matrix.of fun i j => d i (f (s j))).det ≠ 0 := by
  classical
  let M : Matrix (Fin m) ι κ := .of fun i j => π (d i (f j))
  have li : LinearIndependent κ M.row := Fintype.linearIndependent_iff.2 fun c hc k => by
    let φ : (Fin m → κ) → R →+* TrivSqZeroExt κ κ := fun c =>
      { toFun := fun r => inl (π r) + inr (∑ i, c i * π (d i r))
        map_one' := by simp
        map_mul' := fun r s => by
          ext
          · simp
          · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_mul, fst_add, fst_inl, fst_inr, add_zero, Derivation.leibniz, map_add,
              smul_eq_mul, map_mul, op_smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        map_zero' := by simp
        map_add' := fun r s => by ext <;> simp [mul_add, Finset.sum_add_distrib] }
    let ψ := fun c => Ideal.Quotient.lift I (φ c) fun r h => by simp [φ, (hI r h).1, (hI r h).2]
    have e1 : Set.EqOn (ψ c) (ψ 0) (Set.range fun j => Ideal.Quotient.mk I (f j)) := by
      rintro _ ⟨j, rfl⟩
      have := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp [ψ, φ, show ∑ i, c i * π (d i (f j)) = 0 from this]
    have e2 := RingHom.eqOn_set_closure (s := insert h⁻¹.1 _) fun x m => m.elim
      (fun f => f ▸ left_inv_eq_right_inv (a := ψ c h) (by rw [← map_mul, h.inv_mul, map_one])
        (by rw [RingHom.eqOn_set_closure e1 h1, ← map_mul, h.mul_inv, map_one])) fun f => e1 f
    let S := Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk I (f j)))
    haveI : Algebra.Etale S (R ⧸ I) := h2
    letI : Algebra S (TrivSqZeroExt κ κ) := ((ψ 0).comp S.subtype).toAlgebra
    have := Algebra.FormallyUnramified.ext' (R := S) (fstHom κ κ κ).toRingHom ⟨2, by
      rw [sq, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      intro r hr s hs
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp [show r.fst = 0 from hr, show s.fst = 0 from hs]⟩
      ⟨ψ c, fun s => e2 s.2⟩ ⟨ψ 0, fun _ => rfl⟩ fun x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp [ψ, φ]
    simpa [ψ, φ, dt, apply_ite π] using congrArg snd (DFunLike.congr_fun this (Ideal.Quotient.mk I (t k)))
  obtain ⟨ι', s, hs, e, h_eq_hyp_3382⟩ := exists_linearIndependent' κ M.col
  haveI := Fintype.ofInjective s hs
  have c : Fintype.card ι' = m := by
    rw [← finrank_span_eq_card h_eq_hyp_3382, e, ← rank_eq_finrank_span_cols, li.rank_matrix, Fintype.card_fin]
  let g := (Fintype.equivFinOfCardEq c).symm
  refine ⟨s ∘ g, ?_⟩
  rw [RingHom.map_det]
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (h_eq_hyp_3382.comp g g.injective))).ne_zero
end
theorem Loc.mvpoly_poly_eq_lem {p : ℕ} (e : Loc p) {x : ℂ} (h : e.v.ν x = 1) : e.w.V.valuation x = 1 :=
  ((ValuationSubring.valuation_le_one_iff _ _).2 ((e.matrixDetDef_36 x).2 h.le)).antisymm (not_lt.1 fun a => (e.core_arithmetic_le_lem_36.1 a).ne h)

theorem ArtinGaloisStruct12 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (witt_subspace_eq_lem_800 : IsCoreArithmeticExistsPred112) (fb : IsFinrankExistsPred178) (sum_exists_of_matrix_lem_2 : TensorLiouvilleNs180.IsMatrixDetExistsPred64) (grp : IsMatrixLinearExistsPred648) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred52) : IsConvexMeasureEqPred2 := fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, -, witt_subspace_eq_lem_800⟩ := witt_subspace_eq_lem_800 D C g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨matrix_linear_eq_lem_12938, -, sum_exists_of_matrix_lem_2⟩ := sum_exists_of_matrix_lem_2 D C g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_290, -, core_arithmetic_eq_lem_1400⟩ := core_arithmetic_eq_lem_1400 D C g IsCoreArithmeticExistsPred526
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + 1, by omega, fun p hp e eg hc y u ⟨hy, ⟨T, hT, hν⟩, hq⟩ m0 => ?_⟩
  obtain ⟨γ, h_zmod_eq_hyp_30, IsSubmoduleAbsExistsPred58⟩ := (grp p e eg (by omega)).2.2.2.1 _ _ _ m0
  replace witt_subspace_eq_lem_800 := witt_subspace_eq_lem_800 p e eg (by omega) 3
  replace sum_exists_of_matrix_lem_2 := sum_exists_of_matrix_lem_2 p e eg (by omega) 3
  replace core_arithmetic_eq_lem_1400 := (core_arithmetic_eq_lem_1400 p e eg (by omega)).2
  subst eg
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₁, h1⟩ := Function.ne_iff.1 (B.model.ne y hy)
  haveI : Nonempty _ := ⟨i₁⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => e.v.ν (C.θ 3 y i)
  have h2 : 0 < e.v.ν (C.θ 3 y i) := (e.v.ν.pos h1).trans_le (hi i₁)
  have h3 : ∀ j, e.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := fun j => by rw [map_div₀]; exact div_le_one_of_le₀ (hi j) h2.le
  have ch : CoreArithmeticNs3762.CoreArithmeticNs812 e.w C i y := ⟨hy, e.v.ν.pos_iff.1 h2, fun j => (e.matrixDetDef_36 _).2 (h3 j), T, hT, fun j hj => e.mvpoly_poly_eq_lem (by
    rw [PolynomialRingsNs1684.val_iff_lem_8, (ciSup_le hi).antisymm (le_ciSup (Finite.bddAbove_range fun i => e.v.ν (C.θ 3 y i)) i),
      ← div_eq_one_iff_eq (pow_pos h2 _).ne', ← map_pow, ← map_div₀, ← Finset.prod_const, ← Finset.prod_div_distrib,
      ← Finset.mul_prod_erase _ _ hj, map_mul] at hν
    exact (h3 j).antisymm (hν.ge.trans (mul_le_of_le_one_right (e.v.ν.nonneg _)
      ((e.matrixDetDef_36 _).1 (prod_mem fun k _ => (e.matrixDetDef_36 _).2 (h3 k))))))⟩
  have fx : ∀ i j, e.v.σ (C.θ 3 y i / C.θ 3 y j) = C.θ 3 y i / C.θ 3 y j := fun i j => sub_eq_zero.1 (e.v.ν.eq_zero.1
    ((le_of_forall_pos_le_add fun ε h => by
      obtain ⟨q, k⟩ := hq i j _ (half_pos h)
      have := e.v.ν.sub_le (e.v.σ (C.θ 3 y i / C.θ 3 y j)) q (C.θ 3 y i / C.θ 3 y j)
      rw [e.v.ν.map_sub q, show ∀ a, e.v.σ a - (q : ℂ) = e.v.σ (a - q) from fun a => by rw [map_sub, map_ratCast], (e.v.fr _).1] at this
      linarith).antisymm (e.v.ν.nonneg _)))
  obtain ⟨a, ha, x, E, on, fr⟩ := e.val_fld_2590.val_lt_fld 1 i y one_pos ch fun j => e.core_arithmetic_le_lem_36.2 (by
    have := (e.v.fr _).2 (h3 j)
    rw [pow_one]
    rwa [fx, e.v.ν.map_sub] at this)
  obtain ⟨i₀, f, co, -⟩ := e.val_fld_2590.fn 3 a ha
  let σ' : e.w.V →+* e.w.V := (e.v.σ.toRingHom.comp e.w.V.subtype).codRestrict e.w.V fun a =>
    (e.matrixDetDef_36 _).2 ((e.v.fr _).1.trans_le ((e.matrixDetDef_36 _).1 a.2))
  have matrixLinearDef_1608 : σ'.comp x = x := by
    obtain ⟨y₁, E₁, matrix_linear_le_lem_2040⟩ := e.val_fld_2590.all a ha (σ'.comp x)
    have k := co _ _ _ on
    have linear_recurrence_eq_lem_486 := co _ _ _ matrix_linear_le_lem_2040
    obtain ⟨γ₀, convexMeasureDef_642, e0⟩ := (B.sep y₁ linear_recurrence_eq_lem_486.1.1 y hy).1 ⟨_, div_ne_zero k.1.2.1 linear_recurrence_eq_lem_486.1.2.1, funext fun j => by
      have : C.θ 3 y₁ j / C.θ 3 y₁ i₀ = C.θ 3 y j / C.θ 3 y i₀ := by rw [← linear_recurrence_eq_lem_486.2, ← fx, ← k.2]; rfl
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, mul_div_cancel₀ _ k.1.2.1]⟩
    refine ((a.matrix_linear_eq_lem_10600 x y E on y).1 ⟨i, ch, ch, fun _ _ _ => by simp⟩).unique ⟨⟨E₁ * CoreArithmeticNs3762.coeff_deg_sum_mem_lem (submoduleDef_162 γ₀)⁻¹, ((a.fr _ _ _ matrix_linear_le_lem_2040).2.2 _ _).2
      ⟨γ₀, convexMeasureDef_642, e0, by rw [← K.matrix_eq_lem_2290, Matrix.mul_assoc, ← matrix_eq_lem_2252, K.core_arithmetic_eq_lem_21856 (K.matrix_linear_mem_lem_924 convexMeasureDef_642), matrix_mem_lem_142, Matrix.mul_one]⟩⟩, fun r => ?_⟩
      ⟨⟨E, on⟩, fun _ => by simp⟩
    have := Valuation.map_add_lt _ (fr r) (e.core_arithmetic_le_lem_36.2 ((e.v.fr _).2 ((e.matrixDetDef_36 _).1 (x r).2)))
    rw [pow_one, sub_add_sub_cancel', Valuation.map_sub_swap] at this
    exact this
  obtain ⟨h, h4, h5⟩ := e.val_fld_2590.eta 3 a ha i₀ f co
  have p0 : (p : IsLocalRing.ResidueField e.w.V) = 0 := (map_natCast (IsLocalRing.residue _) p).symm.trans
    ((IsLocalRing.residue_eq_zero_iff _).2 ((e.w.V.valuation_lt_one_iff _).2 e.w.lt))
  obtain ⟨s, hs⟩ := matrix_linear_eq_lem_128 ((IsLocalRing.residue _).comp x) a.d a.t a.dt (fun r hr => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    simp [p0]) f h h4 h5
  obtain ⟨ξ, rfl⟩ := sum_exists_of_matrix_lem_2 a ha x (fun j => f (s j)) ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hs) fun j =>
    ⟨⟨⟨x (f (s j)), (e.hK.2 _).2 fun ε h => ((co _ _ _ on).2 (s j)).symm ▸ (hq _ _ ε h).elim fun q k =>
      ⟨q, SubfieldClass.ratCast_mem _ q, k⟩⟩, (x _).2⟩, rfl⟩
  have h_step_hyp_55662 : e.artinGaloisDef_1360.comp ξ = ξ := RingHom.ext fun r => Subtype.ext (Subtype.ext ((e.hK.1 _).trans
    (congrArg Subtype.val (DFunLike.congr_fun matrixLinearDef_1608 r))))
  obtain ⟨φ, hφ⟩ := (witt_subspace_eq_lem_800 a ha).1
  obtain ⟨⟨G, mvpolyPolyAbsDef_50, h_mem_hyp_1778⟩, wittMvpolyDef_14⟩ := fb ⊤ p e.μ hp.out (by omega) (fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    show |e.H.wt i ⬝ᵥ e.μ| ≤ 1
    rw [abs_le]
    omega) _ _ _ ((witt_subspace_eq_lem_800 a ha).2 φ hφ).1 _ e.artinGaloisDef_1360 ξ (coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.1 (coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.2.1
  have coreArithmeticDef_1832 : G.map e.artinGaloisDef_1360 = G := h_mem_hyp_1778 _ (by have := mvpolyPolyAbsDef_50.map e.artinGaloisDef_1360 rfl; rwa [h_step_hyp_55662] at this)
  have u : IsUnit (G.map e.W.subtype) := by
    obtain ⟨k, a, rfl⟩ := (wittMvpolyDef_14 G mvpolyPolyAbsDef_50).1
    rw [Matrix.map_mul, coeffDef_30, diagonal_map (map_zero _)]
    refine (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => Ne.isUnit ?_)).mul (a.1.1.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have core_arithmetic_eq_lem_4396 : ∀ k ∈ matrix_linear_exists_lem_1216 D p 3, ∀ h, h = 1 → ArtinGaloisNs1958 (⟨y, k, E⟩ : ArtinGaloisNs1088 e) a (e.ι.comp ξ) h := fun k hk h e1 =>
    ⟨ha, ⟨⟨i, ch⟩, hk.1⟩, _, Eq.rfl' _, hk, E, on, by rw [e1, Matrix.one_mul]⟩
  have mk : MatrixLinearNs2044 (⟨y, 1, E⟩ : ArtinGaloisNs1088 e) 1 ((p : e.K) • (G.map e.W.subtype)⁻¹) := ⟨one_mem _, a, ξ,
    core_arithmetic_eq_lem_4396 1 K.core_arithmetic_mem_lem_1244 _ (Matrix.map_one _ (map_zero _) (map_one _)), φ, G, hφ, mvpolyPolyAbsDef_50, by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.smul_mul, (matrix_det_eq_zero_lem_8 u).2]⟩
  have wn := (core_arithmetic_eq_lem_1400 _ _ _ mk).2.1
  rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at wn
  refine ⟨E, _, γ, IsSubmoduleAbsExistsPred58, rfl, ⟨1, one_mem _, isUnit_one, matrix_linear_iff_of_matrix_lem_60.2 blockTriangular_one, mk⟩, ?_, h_zmod_eq_hyp_30, ⟨a, _, _, 1, core_arithmetic_eq_lem_4396 1 K.core_arithmetic_mem_lem_1244 _ rfl,
    core_arithmetic_eq_lem_4396 _ (K.matrix_mem_lem_130 K.core_arithmetic_mem_lem_1244 h_zmod_eq_hyp_30) _ (Matrix.map_one _ (map_zero _) (map_one _)),
    fun r => (congrArg Subtype.val (DFunLike.congr_fun matrixLinearDef_1608 r)).symm, y, _, γ, E, m0, IsSubmoduleAbsExistsPred58, ?_⟩, wn⟩
  · rw [Nat.cast_smul_eq_nsmul]
    refine (map_nsmul e.σ.toRingHom.mapMatrix p _).trans (congrArg (p • ·) ((map_inv' u e.σ.toRingHom).trans (congrArg _ ?_)))
    exact congrArg (·.map e.W.subtype) coreArithmeticDef_1832
  · rw [show γ * (1 : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) = 1 * γ by simp]
    exact Eq.rfl' _

end PureShimura.CoreArithmeticNs1734
