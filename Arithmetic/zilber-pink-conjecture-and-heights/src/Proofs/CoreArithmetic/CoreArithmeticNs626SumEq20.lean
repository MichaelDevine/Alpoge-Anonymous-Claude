import Proofs.PolynomialRings.CoreArithmeticNs626TensorLiouville20
import Proofs.WittSubspace.CoreArithmeticNs3984WittSubspaceEq
import Proofs.CoreArithmetic.MatrixLinearNs1352CoreArithmeticMem
import Proofs.WittSubspace.SchemesCurvesNs588AbelianHeightsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs626
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem IsDisjointExistsPred12 coreArithmeticDef_830 ArtinGaloisNs950)

theorem sum_eq_lem_20 {n l m : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ} {A : Type} [CommRing A] (G : CoreArithmeticNs1734.CoreArithmeticNs2402.ArtinGaloisNs636 H μ A) {Γ c Γ' c' X : CoreArithmeticNs1920 n A} {q r t : A} {u v : Fin m → A}
    {Y : Fin m → IsPolynomialRingsEqPred490 n A} (lw : Fin m → Fin n) (hl : ∀ j, H.wt (lw j) ⬝ᵥ μ < 0) (sumDef_80 : IsUnit (of fun i j => Y i (lw j)).det)
    (h1 : Γ' + Γ * X = ad H.L A (∑ j, u j • Y j) * Γ) (h2 : c' + c * t • X = ad H.L A (∑ j, v j • Y j) * c) (h : q • Γ = r • c)
    (f : CoreArithmeticNs3732 H μ Γ) (f1 : CoreArithmeticNs3732 H μ Γ') (f2 : CoreArithmeticNs3732 H μ c') (un : IsUnit (q • Γ).det) : t • u = v ∧ q • t • Γ' = r • c' := by
  have E : ad H.L A (∑ j, (t • u - v) j • Y j) * q • Γ = q • t • Γ' - r • c' := by
    have : ∑ j, (t • u - v) j • Y j = t • ∑ j, u j • Y j - ∑ j, v j • Y j := by
      simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_assoc]
    rw [this, L.matrix_linear_eq_lem_7996, L.matrix_linear_eq_zero_lem_1314, sub_mul, smul_mul_assoc, mul_smul_comm, ← h1, h, mul_smul_comm, ← h2, smul_add r, ← smul_mul_assoc, ← h]
    simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_comm t q]
    abel
  have F : CoreArithmeticNs3732 H μ (q • t • Γ' - r • c') := fun i j k => by simp [f1 i j k, f2 i j k]
  rw [← E] at F
  have s := G.schemesCurvesDef_666 (matrix_linear_iff_of_matrix_lem_60.1 (linear_recurrence_eq_of_det_lem_2 (fun i j k => by simp [f i j k]) un.isRegular F))
  have z : t • u - v = 0 := vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 sumDef_80) (Eq.trans (funext fun j => by_contra fun k =>
    (hl j).not_ge (s (lw j) fun z => k ((Finset.sum_apply _ _ _).symm.trans z))) (zero_vecMul _).symm)
  rw [z] at E
  exact ⟨sub_eq_zero.1 z, sub_eq_zero.1 (E.symm.trans (by simp [L.sum_eq_zero_lem_176]))⟩
def sumDef_4 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (d : Derivation R A A) : MatrixLinearRingNs4 A :=
  .mk' d.toLinearMap.toAddMonoidHom.toIntLinearMap d.leibniz
theorem val_eq_lem_8 {n l m : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R] (s : A →+* B) (x : R →+* A) (u : Fin m → A)
    (Y : Fin m → IsPolynomialRingsEqPred490 n R) : (ad H.L A (∑ j, u j • fun r => x (Y j r))).map s = ad H.L B (∑ j, s (u j) • fun r => s.comp x (Y j r)) :=
  (matrix_sum_eq_lem_132 s _).symm.trans (congrArg _ (funext fun r => by simp [Finset.sum_apply]))
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L N k : ℕ} {a a' : CoreArithmeticNs3552 e L}
  {S B A : Type} [CommRing S] [CommRing B] [CommRing A] {𝓗 : Set (CoreArithmeticNs1920 D.n ℚ)} (ι : a.R →+* B) (ι' : a'.R →+* B) {ω : B} {ζ : e.w.V} (c : CoreArithmeticNs1920 e.s.N B)
  (x : a.R →+* S) (x' : a'.R →+* S) (Γ : CoreArithmeticNs1920 e.s.N S)
theorem IsMatrixLinearLePred {g : CoreArithmeticNs1920 e.s.N A} : CoreArithmeticNs3762.CoreArithmeticNs3732 g ↔ CoreArithmeticNs3732 e.H e.μ g := forall₂_congr fun i j => imp_congr_left (by
  have := e.hH.2.2 i
  have := e.hH.2.2 j
  rw [Fin.lt_def]
  omega)
theorem log_card_sum_le_lem (m : a ∈ e.𝒜 L) (h : MatrixLinearNs1720 p S) (δ : MatrixLinearRingNs4 S) (f) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  have := h.2
  let ⟨_, l⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e m
  SchemesCurvesNs588.SchemesCurvesNs856.log_card_sum_le_lem (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e m l).measurableDef_2 (Ideal.mem_span_singleton_self (p : S)) (δ := δ.toLinearMap.toAddMonoidHom.comp x)
    (fun f g => (congrArg δ (map_mul x f g)).trans (δ.leibniz _ _)) a.dt f
variable (N k) in
def CoreArithmeticNs158 (s : S →+* A) (β : B →+* A) : Prop := s.comp x = β.comp ι ∧ s.comp x' = β.comp ι' ∧
  (p : A) ^ k • Γ.map s = (p : A) ^ N • c.map β ∧ IsUnit (p : A) ∧ IsUnit (s Γ.det)
variable {ι ι' c x x' Γ}
theorem matrix_linear_eq_lem_192 (T : coreArithmeticDef_830 a a' 𝓗 B ι ι' ω ζ k c) (G : CoreArithmeticNs1734.CoreArithmeticNs2402.ArtinGaloisNs636 e.H e.μ a.R) (m : a ∈ e.𝒜 L) (m' : a' ∈ e.𝒜 L) (h : MatrixLinearNs1720 p S) (f : CoreArithmeticNs3732 e.H e.μ Γ)
    (g : CoreArithmeticNs2402 a a' x x' Γ) (δ : MatrixLinearRingNs4 S) (i) (t : ∀ j, δ (x (a.t j)) = if i = j then 1 else 0) {s : S →+* A} {β}
    (o : CoreArithmeticNs158 N k ι ι' c x x' Γ s β) : ∃ (j : ℕ) (d : MatrixLinearRingNs4 B), CoreArithmeticNs158 N k ι ι' c x x' Γ (det_sum_exists_lem s (p ^ j) δ) (det_sum_exists_lem β 1 d) := by
  obtain ⟨j, d, d1, d2, d3⟩ := T.deriv_sum_eq_of_coeff_lem i
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704⟩ := o
  have h1 := congrArg s.mapMatrix (g (.id _) (.id _) δ)
  have h2 := congrArg β.mapMatrix d3
  rw [← e.hH.2.1, PureShimura.L.matrix_linear_eq_zero_lem_1314] at h2
  simp only [ConvexMeasureNs1330.complex_analytic_eq_lem_4, t, map_add, map_mul, RingHom.mapMatrix_apply, val_eq_lem_8, witt_subspace_eq_lem_6, ← polynomial_rings_le_lem_1078] at h1 h2
  simp only [apply_ite s, map_one, map_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, matrix_linear_le_lem_2040] at h1
  rw [← matrix_sum_eq_lem_132] at h2
  have sumDef_80 := a'.sumDef_80.map (s.comp x')
  rw [RingHom.map_det] at sumDef_80
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := sum_eq_lem_20 (G.map (β.comp ι)) (Y := fun j r => s.comp x' (a'.A j r)) (fun j => (e.s.low j).1) (fun j => by
      have := e.hH.2.2 (e.s.low j).1
      rw [(e.s.low j).2] at this
      simp at this
      omega) sumDef_80 h1 h2 core_arithmetic_le_lem_1400 (IsCoreArithmeticEqPred1214 f s) (fun i j l => by simp [f i j l])
    (fun i j l => by simp [IsMatrixLinearLePred.1 T.lie.1 i j l]) (by
      rw [det_smul]
      rw [RingHom.map_det] at core_arithmetic_le_lem_1704
      exact ((core_arithmetic_le_lem_2942.pow _).pow _).mul core_arithmetic_le_lem_1704)
  have witt_subspace_eq_lem_336 := RingHom.congr_fun matrix_linear_le_lem_2040
  have core_arithmetic_exists_lem_182 := RingHom.congr_fun polynomial_rings_le_lem_1078
  have matrix_linear_ne_zero_lem_334 := congrFun linear_recurrence_eq_lem_486
  simp only [RingHom.comp_apply, Pi.smul_apply, smul_eq_mul] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
  refine ⟨j, d, RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_, RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_,
    Matrix.ext fun u v => TrivSqZeroExt.ext ?_ ?_, TrivSqZeroExt.isUnit_iff_isUnit_fst.2 core_arithmetic_le_lem_2942,
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by rwa [convex_measure_eq_lem_1302])⟩
  · simp [convex_measure_eq_lem_1302, witt_subspace_eq_lem_336]
  · simp [ideal_eq_lem_454, log_card_sum_le_lem x m h δ r, t, d1, witt_subspace_eq_lem_336]
  · simp [convex_measure_eq_lem_1302, core_arithmetic_exists_lem_182]
  · simp only [RingHom.comp_apply, ideal_eq_lem_454, log_card_sum_le_lem x' m' h δ r, d2 r, map_sum, map_mul, Finset.mul_sum, ← mul_assoc, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, one_mul, mul_comm]
  · simpa [convex_measure_eq_lem_1302] using congrFun₂ core_arithmetic_le_lem_1400 u v
  · simpa [convex_measure_eq_lem_1302, ideal_eq_lem_454] using congrFun₂ linear_recurrence_eq_lem_500 u v
open MvPowerSeries in
theorem diff_on_diff_exists_of_poly_lem (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) : IsPolyExistsPred36 := fun D 𝒞 g _ => (IsMatrixLinearPropPred g.hH.1).imp fun c h => ⟨h.1, by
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
