import Proofs.SchemesCurves.ArtinGaloisNs1838MatrixLinearExists
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticMem
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 MvPolynomial
open Lie (MatrixLinearNs34)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over IsDisjointExistsPred12)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
variable {p m : ℕ} {R A B W O κ' : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing W] [CommRing O]
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L N M : ℕ} {κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
theorem abs_lt_lem_92 (w : IsNcardAbsExistsPred22) (el : IsIdealExistsPred70) (tensor_liouville_eq_lem : SumStruct6) (cl : IsAbsEventuallyPred4) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsExistsPred264) (measurableDef_2 : IsCoreArithmeticEqPred1028) (up : IsPolynomialRingsEqPred1406) : IsCoreArithmeticMemPred52 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up (
  core_arithmetic_eq_lem_10648 IsMvpolyPolyCoeffNeZeroPred <| core_arithmetic_eq_lem_10648 measurableDef_2 <| core_arithmetic_eq_lem_10648 up <| core_arithmetic_eq_of_prime_lem_110 fun D 𝒞 p _ e _ h3 _ up _ measurableDef_2 _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ M matrixDef_390 a m O _ j φ ⟨o, _, _, k⟩ N a' m' c polynomial_rings_eq_of_matrix_lem_166 η g κ x _ x' Γ matrix_linear_eventually_lem_124 _ _ _ P i f h => by
  obtain ⟨U, x₀, t₀, u⟩ := coreArithmeticDef_8 complexAnalyticDef_134 (core_arithmetic_eq_lem_20546 w e.toLoc) ⟨a'.matrix_linear_eq_zero_of_norm_lem_2, a'.tendsto_eq_lem_400⟩ (artin_galois_eq_lem_10162 a')
  obtain ⟨y₀, core_arithmetic_le_lem_1694, rfl⟩ := u O j (x'.comp η) o.2
  obtain ⟨B, _, ι, ζ, h1, h2, h4, h5⟩ := complexAnalyticDef_134 p _ _ U.S η combinatorics_graph_prop_lem_2 ⟨c.matrix_linear_eq_zero_of_norm_lem_2, c.tendsto_eq_lem_400⟩ (measurableDef_2 M matrixDef_390 c polynomial_rings_eq_of_matrix_lem_166 M matrixDef_390 a' m' η g 1 core_arithmetic_mem_lem_76 matrix_linear_eventually_lem_124) x₀ U.pad.1
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := h5 O y₀ x' o.2 core_arithmetic_le_lem_1694.symm
  have ev : ∀ (T : Type) [CommRing T] (z : B →+* T) (ξ : a.R →+* T) (Δ : CoreArithmeticNs1920 e.s.N T), (f.eval₂ (C.comp (ι.comp U.j)) (Sum.elim (X ∘ Sum.inl)
      (Sum.elim (C.comp ζ) fun l => (g⁻¹.1.map (C.comp ζ) * of fun r s => X (Sum.inr (r, s)) :
        CoreArithmeticNs1920 e.s.N (MvPolynomial (a.R ⊕ Fin e.s.N × Fin e.s.N) B)) l.1 l.2))).eval₂ z (Sum.elim ξ fun l => Δ l.1 l.2) =
      val e a c (z.comp (ι.comp U.j)) ξ (z.comp ζ) (g⁻¹.1.map (z.comp ζ) * Δ) f := fun T _ z ξ Δ =>
    (hom_eval₂ f _ (eval₂Hom z _) _).trans (congrArg₂ f.eval₂ (RingHom.ext fun _ => eval₂Hom_C _ _ _) (funext (by
      rintro (_ | _ | _) <;> simp [Matrix.mul_apply])))
  have core_arithmetic_iff_lem_206 : ∀ (T : Type) [CommRing T] (z : c.R →+* T) (s : GL (Fin e.s.N) c.R) (Δ : CoreArithmeticNs1920 e.s.N T), s⁻¹.1.map z * (s.1.map z * Δ) = Δ :=
    fun T _ z s Δ => by rw [← mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero z) (map_one z), one_mul]
  have := schemes_curves_prop_of_mvpoly_poly_lem_68 el tensor_liouville_eq_lem cl (core_arithmetic_eq_lem_20546 w e.toLoc) ⟨a'.matrix_linear_eq_zero_of_norm_lem_2, a'.tendsto_eq_lem_400⟩ (artin_galois_eq_lem_10162 a') (U := U.up ι h1 h2) (x := ζ.comp η)
    (fun l => (DFunLike.congr_fun h4 _).trans (congrArg ι (t₀ l))) o k y (Sum.elim x fun l : Fin e.s.N × Fin e.s.N => (g.1.map (y.comp ζ) * Γ) l.1 l.2)
    {s | ∃ α r, ∃ (ξ : a.R →+* e.W) (Δ : CoreArithmeticNs1920 e.s.N e.W), s.2 = Sum.elim ξ (fun l : Fin e.s.N × Fin e.s.N => Δ l.1 l.2) ∧ AbsVariant e N α r ∧
      CoreArithmeticNs1322 e N a a' κ α r (e.ι.comp ξ) (e.ι.comp s.1) (Δ.map e.ι)} i (fun F q => by
      have := schemes_curves_dvd_of_coprime_lem_2 IsMvpolyPolyCoeffNeZeroPred matrixDef_390 m m' P i (rename (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)) F) fun α r ξ val_fld_48 Δ s t =>
        (q (val_fld_48, _) ⟨α, r, ξ, Δ, rfl, s, t⟩).trans (dvd_of_eq (by
          rw [val, eval₂_rename]; exact congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))
      rw [val, eval₂_rename] at this
      exact this.trans (dvd_of_eq (congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))) _ (by
      rintro ⟨val_fld_48, _⟩ ⟨α, r, ξ, Δ, rfl, s, t⟩ z q (rfl : _ = val_fld_48)
      refine Dvd.dvd.trans (schemes_curves_dvd_lem_10 e.toLoc ?_) (ev _ z ξ Δ).symm.dvd
      obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c polynomial_rings_eq_of_matrix_lem_166 η g (e.ι.comp (z.comp ζ)) _ _ matrix_linear_eventually_lem_124 t.2.1
      rw [map_pow, map_natCast, artin_galois_eq_lem_8756, show z.comp (ι.comp U.j) = _ from q]
      refine h α r _ _ _ s (core_arithmetic_prop_lem_2022 h3 (dvd_mul_right _ _) matrix_linear_eventually_lem_124 n ?_)
      rwa [← core_arithmetic_iff_lem_206 _ (z.comp ζ) g⁻¹ Δ, Matrix.map_mul] at t)
  rwa [ev, core_arithmetic_iff_lem_206] at this)
def IsPolynomialRingsMemPred28 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e _ => IsPrimePrimeLtPred e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ,
  MatrixLinearNs1720 p O → (polynomial_rings_eq_lem_4420 p O).IsMaximal → ArtinGaloisNs2456 e N a a' κ j x x' Γ → CoreArithmeticInjNs2 e a j x
theorem abs_lt_lem_20 (w : IsNcardAbsExistsPred22) (el : IsIdealExistsPred70) (tensor_liouville_eq_lem : SumStruct6) (cl : IsAbsEventuallyPred4) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (sum_eq_lem_1098 : IsAbsSumLePred38) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsExistsPred264) (nb : IsPrimeExistsPred236) : IsPolynomialRingsMemPred28 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up (
  core_arithmetic_eq_lem_10648 IsMvpolyPolyCoeffNeZeroPred <| core_arithmetic_eq_lem_10648 nb <| core_arithmetic_eq_of_prime_lem_110 fun D 𝒞 p _ e _ h3 _ nb _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ M matrixDef_390 a m a' m' N κ O _ j x x' Γ o k P => by
  obtain ⟨U, x₀, t₀, u⟩ := coreArithmeticDef_8 complexAnalyticDef_134 (core_arithmetic_eq_lem_20546 w e.toLoc) ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ (artin_galois_eq_lem_10162 a)
  obtain ⟨y₀, rfl, rfl⟩ := u O j x o.2
  obtain ⟨V, π, y, h1, h2, rfl⟩ := val_mem_lem (core_arithmetic_eq_lem_20546 w e.toLoc) sum_eq_lem_1098 o.2 k.isPrime y₀
  rw [h1.combinatoricsGraphDef_306] at P ⊢
  by_contra n
  refine k.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  simpa using schemes_curves_prop_of_mvpoly_poly_lem_68 el tensor_liouville_eq_lem cl (core_arithmetic_eq_lem_20546 w e.toLoc) ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ (artin_galois_eq_lem_10162 a) (x := π.comp x₀) (fun l => (congrArg π (t₀ l)).trans (h1.2 l)) o k y _
    {s | ∃ r E, a.ArtinGaloisNs2186 (e.ι.comp s.1) r E} 1 (fun F q => schemes_curves_dvd_of_coprime_lem_2 IsMvpolyPolyCoeffNeZeroPred matrixDef_390 m m' P 1 F fun α r ξ val_fld_48 Δ _ ⟨_, _, E, _, t, _⟩ => q (ξ, _) ⟨r, E, t⟩) 1
    fun s ⟨r, E, t⟩ z q v => (n ⟨_, r, E, t, fun c d => by
      obtain ⟨b, hb⟩ := ((nb M matrixDef_390 a m).1 c d).2 V.S V.j (π.comp x₀) V.pad h2
      exact ⟨b, congrArg e.ι ((DFunLike.congr_fun q b).symm.trans ((congrArg z hb).trans (DFunLike.congr_fun v c))),
        (congrArg y hb).symm⟩⟩).elim)
def IsPolynomialRingsExistsPred500 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e _ => IsPrimePrimeLtPred e fun a => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ x G k, SchemesCurvesNs752 p φ φ (RingHom.id O) →
  CoreArithmeticInjNs2 e a j x → MatrixLinearNs1196 e a φ x G → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) → ∃ (J : mvpolyPolySuppDef_14 e) (φ₀ : _) (I : matrixLinearDef_1556 a J φ₀ k) (T : Type) (_ : CommRing T) (ψ : T →+* T)
    (i : O →+* T) (z : J.S →+* T), CoreArithmeticNs3762.Lift a φ₀ ∧ CoreArithmeticNs1070 a J I.x ∧ SchemesCurvesNs752 p φ ψ i ∧ i.comp x = z.comp I.x ∧ i.comp j = z.comp J.j
theorem abs_lt_lem_96 (w : IsNcardAbsExistsPred22) (sum_eq_lem_1098 : IsAbsSumLePred38) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) (un : IsPolyValExistsPred2) (nb : IsPrimeExistsPred236) (hf : IsCoreArithmeticMemPred54) : IsPolynomialRingsExistsPred500 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up (
  core_arithmetic_eq_lem_10648 nb <| core_arithmetic_eq_lem_10648 hf <| core_arithmetic_eq_of_prime_lem_110 fun D 𝒞 p _ e _ h3 _ hf _ nb M matrixDef_390 a m O _ j φ x G k o P F u => by
  obtain ⟨-, ⟨U, x₀, n₀, q⟩, nb⟩ := nb M matrixDef_390 a m
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := q O j x o.1.2 P
  obtain ⟨φ₀, l, -⟩ := id F
  obtain ⟨V, π, h1, h2, -, -, h5⟩ := (sum_eq_lem_1098 p _ _ U (core_arithmetic_eq_lem_20546 w e.toLoc)).2.2.2.2.1 (artin_galois_exists_of_poly_lem e.H e.μ ((e.Φ a φ₀).map x₀))
  obtain ⟨v, rfl, -⟩ := h5 O y o.1.2 (det_abs_le_lem_6 y ▸ hf _ a m O φ _ G φ₀ o.1 o.2.2.1 l F u)
  obtain ⟨J, I, π', ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩, -⟩ := (nb V _ (n₀.pull h1)).2.2 φ₀ k l (h2.imp fun _ u => u.trans (det_abs_le_lem_6 π).symm)
  let := π'.toAlgebra
  have : Module.Finite V.S J.S := matrix_linear_le_lem_2088
  have := o.2.1.isPrime
  obtain ⟨Q, -, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((polynomial_rings_eq_lem_4420 p O).comap v) (⊥ : Ideal J.S) fun r h =>
    mem_span_singleton.2 (schemes_curves_dvd_lem_12 v (matrix_linear_lt_lem_352 r ⟨0, (show π' r = 0 from h).trans (mul_zero _).symm⟩))
  obtain ⟨T, _, ψ, i, z, r1, r2, -⟩ := un.1 p _ _ O π' combinatorics_graph_prop_lem_2 J.pad ((matrix_linear_eq_lem_9940 p _ _ V (core_arithmetic_eq_lem_20546 w e.toLoc)).1 _ _ t1) φ v Q o witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  exact ⟨J, φ₀, I, T, _, ψ, i, z, l, t2 ▸ (n₀.pull h1).pull t1, r1, by rw [t2, ← RingHom.comp_assoc _ π', r2]; rfl,
    by rw [h1.combinatoricsGraphDef_306, ← t1.combinatoricsGraphDef_306, r2]; rfl⟩)
end PureShimura.ArtinGaloisNs1838
