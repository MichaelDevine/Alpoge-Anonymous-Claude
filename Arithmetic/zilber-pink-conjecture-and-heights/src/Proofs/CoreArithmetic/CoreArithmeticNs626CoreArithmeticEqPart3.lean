import Proofs.CoreArithmetic.CoreArithmeticNs626SumEq20
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.PolynomialRings.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2402IdealPrimeAbs
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs626
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem IsDisjointExistsPred12 coreArithmeticDef_830 ArtinGaloisNs950)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L N k : ℕ} {a a' : CoreArithmeticNs3552 e L}
  {S B A : Type} [CommRing S] [CommRing B] [CommRing A] {𝓗 : Set (CoreArithmeticNs1920 D.n ℚ)} (ι : a.R →+* B) (ι' : a'.R →+* B) {ω : B} {ζ : e.w.V} (c : CoreArithmeticNs1920 e.s.N B)
  (x : a.R →+* S) (x' : a'.R →+* S) (Γ : CoreArithmeticNs1920 e.s.N S)
variable {ι ι' c x x' Γ}
open MvPowerSeries in
theorem core_arithmetic_eq_lem_6872 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) : IsPolyExistsPred28 := fun D 𝒞 g _ => (ideal_prime_abs_le_lem g.hH.1).core_arithmetic_eq_lem_240 fun c h => ⟨h.1, by
  rintro p _ e rfl l M matrixDef_390 a m a' m' N κ
  have := (e.val_fld_2590.phi _ a m).1
  have := a.tendsto_eq_lem_400
  have := matrix_linear_prop_of_mvpoly_poly_lem_2 a.matrix_linear_eq_zero_of_norm_lem_2
  have := (e.w.V.subtype.comp e.ι).charZero
  by_cases n : ∃ α₀, IsNormLePred52 (3 * M) (matrix_linear_prop_lem_860 p α₀) κ
  swap
  · exact ⟨1, one_ne_zero, fun α _ _ _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim⟩
  obtain ⟨α₀, g⟩ := n
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.val_fld_2590.tg M matrixDef_390 a m a' m' (2 * N) False α₀
  obtain ⟨P, P0, hP⟩ := witt_subspace_eq_of_mvpoly_poly_lem ι (Sum.elim (ι' ∘ a'.t) fun l : _ × _ => c l.1 l.2) (Sum.elim 1 fun _ => p ^ k) (Sum.elim 1 fun _ => p ^ (2 * N))
    (Sum.rec (fun _ => one_ne_zero) fun _ => (a.matrix_linear_eq_zero_of_norm_lem_2.pow k).ne_zero)
    (Sum.rec (fun l => (T.alg _ (.inl ⟨l, rfl⟩)).1) fun l => (T.alg _ (.inr ⟨l.1, l.2, rfl⟩)).1)
  refine ⟨P, P0, fun α y x x' Γ ht f fl ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := matrix_iff_lem_116 (k := k) t
  obtain ⟨z, -, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, rfl⟩ := (T.matrix_linear_nonempty_lem_12 _ _ c').2 ⟨α, (IsSubmoduleIffPred (det_lt_of_coprime_lem matrixDef_390) g).2 ⟨t1, t2, False.elim⟩, y, E, E', o, o', c1⟩
  have b : CoreArithmeticNs158 (2 * N) k ι ι' c x x' Γ (e.w.V.subtype.comp (e.ι.comp constantCoeff)) (e.w.V.subtype.comp z) :=
    ⟨congrArg e.w.V.subtype.comp matrix_linear_mem_lem_1776.symm, congrArg e.w.V.subtype.comp matrix_linear_ne_zero_lem_38.symm, c2.symm, (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero).isUnit,
      by rw [RingHom.map_det]; exact val_mem_lem_76 o' t1 t⟩
  have v := @matrix_det_eq_lem_252 e.W _ (Fin e.s.m) _ _ (fun u => ∀ (A : Type) [CommRing A] (s : _ →+* A) β, CoreArithmeticNs158 (2 * N) k ι ι' c x x' Γ s β → s u = 0)
    (fun u h => Subtype.ext (Subtype.ext (h ℂ _ _ b))) fun u i hu A _ s β o => by
    obtain ⟨j, d, o'⟩ := matrix_linear_eq_lem_192 T ((h.2 p _ combinatorics_graph_prop_lem_2 l (CoreArithmeticNs3984.core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658)).2 _ _ a.tendsto_eq_lem_400 (Ideal.mem_span_singleton_self _)) m m'
      (MatrixLinearNs1352.IsWittSubspaceLtPred2 (coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.1) f fl (sumDef_4 (pderiv i)) i (fun j => by
        obtain ⟨c, h⟩ := ht j
        show pderiv i _ = _
        simp [h, pderiv_X, Pi.single_apply, eq_comm]) o
    exact (o.2.2.2.1.pow j).mul_right_eq_zero.1 ((ideal_eq_lem_454 s _ (sumDef_4 (pderiv i)) u).symm.trans (congrArg TrivSqZeroExt.snd (hu _ _ _ o')))
  refine ⟨fun i => v fun A _ s β o => ?_, fun i j => v fun A _ s β o => ?_⟩ <;> rw [Polynomial.hom_eval₂, o.1]
  · exact hP (.inl i) A β _ (congrArg _ (RingHom.congr_fun o.2.1 _))
  · exact hP (.inr (i, j)) A β _ (by simpa using congrFun₂ o.2.2.1 i j)⟩
end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs626
