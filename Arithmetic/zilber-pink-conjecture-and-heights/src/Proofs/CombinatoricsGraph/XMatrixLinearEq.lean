import Proofs.CombinatoricsGraph.MCombinatoricsGraphEq
import Proofs.MatrixLinear.XMatrixLinearEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs228.X
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832 PureShimura.L PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv WittSubspaceNs24 matrixMatrixDef_106 coeff_deg_sum_mem_lem)

theorem matrix_linear_eq_lem_12738 {F : ℕ → ℕ} {𝒮 : WittSubspaceNs1120} (matrixLinearDef_1292 : PureShimuraBounds.PolynomialRingsNs712 F) (linear_recurrence_eq_lem_228 : MatrixLinearNs806.PolynomialRingsNs2176) (matrix_linear_eq_lem_5674 : IsSubmoduleLtPred) (combinatoricsGraphDef_234 : IsPrimeZmodExistsPred14) (matrix_linear_eq_lem_12938 : IsFinrankSubmodulePrimeExistsPred) (norm_iff_lem_82 : PureShimuraBounds.M.IsSubmoduleLtPred F) (nb : PureShimuraBounds.M.ConvexMeasureNs918 F)
    (tor : PureShimuraBounds.M.IsFinrankNcardAbsLePred8 F) : PureShimuraBounds.M.IsPolynomialRingsIffPred (PureShimuraBounds.IsCombinatoricsGraphLePred60 F) 𝒮 := fun D 𝔱 ρ C M T o m R matrixLinearDef_666 submoduleDef_176 => by
  classical
  have one := matrixLinearDef_666.1
  have is := submoduleDef_176.is
  obtain ⟨sd, -, primeDef_224, -⟩ := submoduleDef_176.sz
  obtain ⟨M0, LinearRecurrenceNs110, IsMatrixLinearExistsPred124⟩ := id primeDef_224
  have convexMeasureDef_126 := one.2.1
  obtain ⟨E, E', t, i, h_step_hyp_49130, h_eq_hyp_766, coreArithmeticDef_222, dg⟩ := matrix_linear_exists_lem_1150 ρ
  have h_eq_hyp_1880 := dg _ _ ρ.cen.2.2
  have dq : ∀ {S : Subring ℂ} {X : CoreArithmeticNs1920 D.n ℂ} {l : _ → ℂ}, MatrixLinearNs36 S E → MatrixLinearNs36 S E' → (∀ j, X *ᵥ ρ.e j = l j • ρ.e j) → MatrixLinearNs36 S X → ∀ j, l j ∈ S :=
    fun a a' e h j => t.apply_symm_apply j ▸ (matrix_linear_iff_lem_1086 i a a').1 (dg _ _ e ▸ h) (t.symm j)
  have := matrixLinearDef_1292.complex_analytic_eq_lem_4 sd.1
  have n0 : D.n ≤ R := sd.2.1.1
  have nn : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le n0
  have artinGaloisDef_678 : ∀ x y, PureShimuraBounds.PolynomialRingsNs410 R (E x y) := fun x y => coreArithmeticDef_222 x y ▸ matrixLinearDef_666.2.2.1 _ (x, ())
  have h_eq_hyp_4246 := matrixLinearDef_1292.cont_measurable_matrix_eq_lem artinGaloisDef_678 i nn
  have polynomialRingsDef_692 : ∀ σ, PureShimuraBounds.PolynomialRingsNs410 (F (F (F R))) (ρ.a σ) := fun σ => by
    have := matrixLinearDef_1292.complex_analytic_eq_of_matrix_lem_20 (matrixLinearDef_1292.complex_analytic_eq_of_matrix_lem_20 h_eq_hyp_4246 (E' := coeff_deg_sum_mem_lem (matrixMatrixDef_106 ρ.ω)) (fun x y => (PureShimuraBounds.M.poly_coeff_nat_deg_eq_lem (matrixLinearDef_666.2.2.2 x y)).up) (by omega)) (fun x y => (artinGaloisDef_678 x y).up) (by omega)
      (by omega) (t.symm (σ, 0)) (t.symm (σ, 0))
    rwa [matrixLinearDef_906, h_eq_hyp_1880, ← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one, diagonal_apply_eq, Function.comp, t.apply_symm_apply] at this
  have mv : ∀ {p} {v : CoreArithmeticNs226 p} {b z}, p.Prime → PureShimuraBounds.PolynomialRingsNs410 b z → b < p → z ∈ v.V := fun hp h o => PureShimuraBounds.M.matrix_linear_mem_lem_436 h _ hp o _ (CoreArithmeticNs226.lt _)
  have fr : ∀ p (v : CoreArithmeticNs226 p), p.Prime → PureShimuraBounds.IsCombinatoricsGraphLePred60 F R < p → (M < p ∧ MatrixLinearNs36 v.V.toSubring E ∧ MatrixLinearNs36 v.V.toSubring E') ∧ (matrix_linear_mem_lem_2370 D.L ℂ).det⁻¹ ∈ v.V ∧
      ∀ σ δ, WittSubspaceNs24 v 𝔱 M (ρ.e (σ, 1)) δ → δ ∈ ρ.H v.V p M σ := fun p v hp l => ⟨⟨by omega, fun x y => mv hp (artinGaloisDef_678 x y) (by omega),
    fun x y => mv hp (h_eq_hyp_4246 x y) (by omega)⟩, mv hp (PureShimuraBounds.PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem (matrixLinearDef_1292.det_eq_of_matrix_lem_126 (PureShimuraBounds.M.combinatorics_graph_eq_lem_4186 matrixLinearDef_1292 sd) (by omega))) (by omega), fun σ δ h => by
      simpa using (nb D 𝔱 ρ M R sd matrixLinearDef_666 primeDef_224 p hp (by omega) _ v.lt σ).2 v.lt 1 1 1 δ (Nat.coprime_one_left p) (matrix_iff_lem_14 one_pos) (mul_one 1)
        (.one_left _) (by simpa using h)⟩
  obtain ⟨ν, nu⟩ : ∃ ν : T.G →* CoreArithmeticNs1920 D.n ℂ, ∀ g, ν g = coeff_deg_sum_mem_lem (o.mat g) := ⟨(Rat.castHom ℂ).mapMatrix.toMonoidHom.comp o.mat, fun _ => rfl⟩
  choose d₀ hk using fun g => (o.inj.2 _).1 ⟨g, rfl⟩
  have polynomial_rings_eq_lem : ∀ g, o.mat g⁻¹ = (o.mat g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
  have lv : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, o.mat g = matrixMatrixDef_106 γ.1 := fun g => by simpa using is.core_arithmetic_eq_of_matrix_lem_476 g
  have ex : ∀ s ∈ submoduleDef_162 '' (D.core_arithmetic_eq_of_matrix_lem_476 M : Set (matrixLinearDef_768 D.n)), ∃ g ∈ m.Γ, ν g = coeff_deg_sum_mem_lem s := by
    rintro _ ⟨γ, h, rfl⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, matrix_linear_mem_lem_924 h⟩
    exact ⟨g, (lv g).2 ⟨γ, h, e⟩, (nu g).trans (congrArg coeff_deg_sum_mem_lem e)⟩
  have ΓK : ∀ S, m.Γ ≤ K ν S := fun S =>
    have : ∀ g ∈ m.Γ, MatrixLinearNs36 S (ν g) := fun g h => by obtain ⟨γ, -, e⟩ := (lv g).1 h; rw [nu, e]; exact matrix_linear_iff_lem_600 _
    fun g h => ⟨this g h, this _ (inv_mem h)⟩
  have op : ∀ S (c : ℕ), 0 < c → m.Γ ⊓ J ν S c ∈ T.Op := fun S c c0 => (o.op _).2 ⟨M * c, mul_pos M0 c0, fun g γ h e => by
    obtain ⟨a, b⟩ := ((card_abs_eq_lem_4 D _).1 γ).1 h
    have q := (lv g).2 ⟨γ, Subgroup.subset_closure ⟨a, MatrixLinearNs806.core_arithmetic_eq_lem_21510 (dvd_mul_right _ _) b⟩, e⟩
    choose Y z using MatrixLinearNs806.core_arithmetic_eq_lem_21510 (dvd_mul_left c M) b
    refine ⟨q, ΓK S q, _, matrix_linear_iff_lem_600 (of Y), ?_⟩
    rw [nu, e, matrixLinearDef_906, matrixLinearDef_906, ← sub_eq_iff_eq_add']
    ext x y
    simpa [one_apply] using congrArg (Int.cast : ℤ → ℂ) (z x y)⟩
  have norm_sum_eq_lem_28 : ∀ S c, c ∈ S → ((m.Γ ⊓ J ν S c).subgroupOf m.Γ).Normal := fun S c h =>
    ⟨fun a b g => ⟨(g * a * g⁻¹).2, combinatorics_graph_le_lem_284 h (ΓK S g.2) b.2⟩⟩
  have absSumDef_12 : ∀ {p} {v : CoreArithmeticNs226 p} {g}, (matrix_linear_mem_lem_2370 D.L ℂ).det⁻¹ ∈ v.V → MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem (o.mat g)) → g ∈ K ν v.V.toSubring :=
    fun k h => ⟨nu _ ▸ h, by rw [nu, polynomial_rings_eq_lem]; exact matrix_mem_of_det_lem k (hk _) h⟩
  let Z : Subgroup T.G := ⟨⟨⟨{g | Commute (o.mat g) (matrixMatrixDef_106 ρ.ω)}, fun a b => by simpa using Commute.mul_left a b⟩, by simp⟩,
    fun {g} a => show Commute _ _ from polynomial_rings_eq_lem g ▸ matrix_linear_eq_lem_3344 (hk g) a⟩
  let Y : Subgroup T.G := ⟨⟨⟨{g | ∀ a ∈ 𝔱, o.mat g *ᵥ a = a}, fun a b x h => by rw [map_mul, ← mulVec_mulVec, b x h, a x h]⟩, by simp⟩,
    fun {g} a x h => by conv_lhs => rw [← a x h, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]⟩
  have tensorPower : ∀ {g} {l : _ → ℂ}, (∀ j, coeff_deg_sum_mem_lem (o.mat g) *ᵥ ρ.e j = l j • ρ.e j) → ∀ N j, coeff_deg_sum_mem_lem (o.mat (g ^ N)) *ᵥ ρ.e j = l j ^ N • ρ.e j :=
    fun e N j => by rw [← nu, map_pow, nu]; exact submodule_abs_mem_lem (e j) N
  intro r hr matrix_linear_iff_lem_120 W lw _ matrix_linear_eq_lem_2540
  obtain ⟨w, rfl⟩ : ∃ w : CoreArithmeticNs226 r, w.V = W := ⟨⟨W, lw⟩, rfl⟩
  have tr : ∀ h, CoreArithmeticNs966 𝔱 h → ∃ δ, WittSubspaceNs24 w 𝔱 M h δ :=
    tor D _ 𝔱 M R ⟨sd, one.1, sd.2.2, matrixLinearDef_666.2.1⟩ M0 IsMatrixLinearExistsPred124 r hr (by omega) _ lw lw (PureShimuraBounds.M.prime_val_le_of_abs_lem matrix_linear_eq_lem_2540 (by omega))
  obtain ⟨⟨h_le_hyp_3450, b, b'⟩, tensorKronecker, core_arithmetic_le_lem_4974⟩ := fr r w hr matrix_linear_iff_lem_120
  have c0 := m.op.2 _ (op w.V.toSubring r hr.pos)
  have c1 : (m.Γ ⊓ J ν w.V.toSubring r).relIndex m.Γ ≤ r ^ (D.n * D.n) := by
    have := Fact.mk hr
    choose γ _ e using fun g : m.Γ => (lv g).1 g.2
    refine (Nat.card_le_card_of_injective (fun q (x : Fin D.n × Fin D.n) => (((γ q.out).1 x.1 x.2 : ℤ) : ZMod r)) fun q q' h =>
      Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 ?_)).trans_eq (by simp)
    choose Y z using fun x y => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun h (x, y))
    have f : ν q'.out = ν q.out + (r : ℂ) • coeff_deg_sum_mem_lem (matrixMatrixDef_106 (of Y)) := by
      rw [nu, nu, e, e, matrixLinearDef_906, matrixLinearDef_906, matrixLinearDef_906, ← sub_eq_iff_eq_add']
      ext x y
      simpa using congrArg (Int.cast : ℤ → ℂ) (z x y)
    exact ⟨(q.out⁻¹ * q'.out).2, ΓK _ (q.out⁻¹ * q'.out).2, _, (ΓK _ q.out.2).2.mul (matrix_linear_iff_lem_600 (of Y)), show ν (q.out.1⁻¹ * q'.out.1) = _ by
      rw [map_mul, f, mul_add, ← map_mul, inv_mul_cancel, map_one, mul_smul_comm]⟩
  refine PureShimuraBounds.M.matrix_linear_eq_of_prime_lem_28 (PureShimuraBounds.M.prime_eq_lem_202 (PureShimuraBounds.M.coprime_lt_lem_6 (PureShimuraBounds.IsCombinatoricsGraphLePred60 F r))) (fun p v hp pl δ Δ hΔ hδ => ?_) le_rfl
  have := matrixLinearDef_1292.complex_analytic_eq_lem_4 (R := r) (show 65536 ≤ r by omega)
  have := matrixLinearDef_1292.mul R n0 n0
  have := matrixLinearDef_1292.pow r (a := r) (c := D.n * D.n)
  have pr : r < p := by omega
  have pc := c1.trans_lt (show _ < p by omega)
  obtain ⟨⟨pM, a, a'⟩, k, h_step_hyp_51960⟩ := fr p v hp (by omega)
  have u := fun σ τ => mv (v := v) hp (PureShimuraBounds.PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem (matrixLinearDef_1292.matrix_linear_le_lem_990 (polynomialRingsDef_692 σ) (polynomialRingsDef_692 τ))) (by omega)
  have sp : ∀ j (A B : CoreArithmeticNs1920 D.n ℂ), (∀ s ∈ submoduleDef_162 '' (D.core_arithmetic_eq_of_matrix_lem_476 M : Set (matrixLinearDef_768 D.n)), MatrixLinearNs36 v.V.toSubring (A * coeff_deg_sum_mem_lem s * B)) →
      MatrixLinearNs36 v.V.toSubring (A * coeff_deg_sum_mem_lem (ad D.L ℚ (Pi.single j 1)) * B) := fun j A B h x y => by
    obtain ⟨S, c, m, q⟩ := norm_iff_lem_82 D M R sd primeDef_224 convexMeasureDef_126 j
    rw [q, show coeff_deg_sum_mem_lem (∑ γ ∈ S, c γ • submoduleDef_162 γ) = ∑ γ ∈ S, (c γ : ℂ) • coeff_deg_sum_mem_lem (submoduleDef_162 γ) from (map_sum (Rat.castHom ℂ).mapMatrix _ _).trans
      (Finset.sum_congr rfl fun γ _ => Matrix.ext fun _ _ => Rat.cast_mul _ _), Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun γ w => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h _ ⟨γ, (m γ w).1, rfl⟩).smul (mv hp (PureShimuraBounds.M.poly_coeff_nat_deg_eq_lem (m γ w).2) (by omega)) x y
  have co := (Nat.coprime_primes hr hp).2 pr.ne
  have matrixDef_390 := (Nat.coprime_of_lt_prime M0.ne' pM hp).symm
  have IsCoreArithmeticEqPred2478 := fun j => pow_mem (natCast_mem w.V.toSubring r) j
  have primeDef_258 : ∀ j, ConvexMeasureSitesNs m (m.Γ ⊓ J ν w.V.toSubring (r ^ j)) ∧ ¬ p ∣ (m.Γ ⊓ J ν w.V.toSubring (r ^ j)).relIndex m.Γ := fun j => by
    have q := op w.V.toSubring _ (pow_pos hr.pos j)
    rw [Nat.cast_pow] at q
    have := norm_sum_eq_lem_28 _ _ (natCast_mem w.V.toSubring r)
    exact ⟨⟨q, inf_le_left, norm_sum_eq_lem_28 _ _ (IsCoreArithmeticEqPred2478 j)⟩, fun d => (hp.dvd_mul.1 (IsArtinGaloisLtPred2 hp (norm_sum_eq_lem_28 _ _ (IsCoreArithmeticEqPred2478 j)) (m.op.2 _ q) (fun γ h => ⟨pow_mem h _, by
      rw [pow_mul]; exact prime_abs_exists_lem (((m.Γ ⊓ J ν w.V.toSubring r).subgroupOf m.Γ).pow_index_mem ⟨γ, h⟩).2 j⟩) d)).elim
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero c0) pc) fun d => Nat.not_dvd_of_pos_of_lt hr.pos pr (hp.dvd_of_dvd_pow d)⟩
  have h_le_hyp_2798 : m.Γ ≤ Δ ⊓ Z := fun g h => by
    obtain ⟨γ, h, e⟩ := (lv g).1 h
    exact ⟨(hΔ g).2 (e ▸ ⟨⟨0, matrix_linear_mem_lem_924 h⟩, matrix_eq_lem_350 ▸ coprime_eq_lem_22 (((card_abs_eq_lem_4 D M).1 γ).1 h).2⟩), show Commute _ _ from
      e ▸ (matrix_eq_lem_1324 ..).symm.trans ((congrArg matrixMatrixDef_106 (matrix_linear_eq_lem_7170 linear_recurrence_eq_lem_228 LinearRecurrenceNs110 h ρ.cen.2.1)).trans (matrix_eq_lem_1324 ..))⟩
  have IsMvpolyPolyCardExistsPred10 : ∀ η ∈ Δ ⊓ Z, ∃ j, MatrixLinearNs36 w.V.toSubring ((r : ℂ) ^ j • ν η) ∧ MatrixLinearNs36 w.V.toSubring ((r : ℂ) ^ j • ν η⁻¹) := fun η h =>
    ((hΔ η).1 h.1).1.imp fun j h => by rw [nu, nu, polynomial_rings_eq_lem, ← Nat.cast_pow]; exact ⟨artin_galois_eq_lem_6298 h, artin_galois_eq_lem_6298 (core_arithmetic_eq_lem_25606 h)⟩
  have h_eq_hyp_5978 := fun i => h_step_hyp_51960 _ _ (hδ i).1
  have abelianHeightsDef_376 := fun i => combinatorics_graph_eq_of_prime_coprime_lem (v := w) hr co.symm (h_eq_hyp_5978 i).1
  have h_eq_hyp_1430 := fun i => absSumDef_12 tensorKronecker ((abelianHeightsDef_376 i).le prime_val_exists_lem_2)
  choose x hx x1 core_arithmetic_le_lem_5742 using fun i => matrix_linear_eq_lem_11854 ρ (h_eq_hyp_5978 i).1 (hδ i).1.2.1
  have lm : ∀ σ, ∀ η ∈ Δ ⊓ Z, ∀ β, MatrixLinearNs2806 ρ v σ (o.mat β) → MatrixLinearNs2806 ρ v σ (o.mat (η * β)) := fun σ η h β ⟨⟨d, c, e⟩, f, n⟩ => by
    obtain ⟨j, q⟩ := ((hΔ η).1 h.1).1
    have z := absSumDef_12 k ((combinatorics_graph_eq_of_prime_coprime_lem hp (co.pow_left j) q).le prime_val_exists_lem_2)
    refine ⟨⟨_, (co.pow_left j).mul_left c, by rw [map_mul, mul_assoc]; exact complex_analytic_prop_lem_10 q e⟩, ?_,
      fun y => n (nu _ ▸ ((mul_mem_cancel_left z).1 (absSumDef_12 k y)).1)⟩
    rw [map_mul, matrix_eq_lem_2252, ← mul_assoc, matrix_linear_eq_lem_4246 h.2, mul_assoc, ← nu η]; exact z.1.mul f
  have logHeightFinrankDef_2 : ∀ {σ β}, β ∈ ρ.H v.V p M σ → MatrixLinearNs2806 ρ v σ β := fun h => ⟨⟨1, p.coprime_one_left, (one_mul p).symm ▸ h.1⟩, (exp_norm_iff_lem_2.1 h).2.2.2⟩
  have key : ∀ i β, o.mat β ∈ ρ.H v.V p M (ρ.J (Fin.cast o.can.2 i)) → ∀ η ∈ Δ ⊓ Z, ∀ j, ∃ γ ∈ m.Γ ⊓ J ν w.V.toSubring (r ^ j),
      β * (γ * η) * β⁻¹ ∈ Δ ⊓ Z := fun s β h η g j => by
    obtain ⟨S, MatrixLinearNs1998, s1, s2, witt_subspace_eq_lem_2272⟩ := card_le_of_mvpoly_poly_lem_20 ρ k combinatoricsGraphDef_234 matrix_linear_eq_lem_12938 i h_eq_hyp_1880 a a' u hp (hr.two_le.trans_lt pr).ne' (ρ.J (s.cast o.can.2))
    choose! y hy using fun s (h : ∃ β : T.G, MatrixLinearNs1998 (o.mat β) s) => h
    have q := logHeightFinrankDef_2 (polynomial_rings_eq_lem β ▸ matrix_linear_mem_lem_2530 k h)
    obtain ⟨γ, c, z⟩ := matrix_linear_exists_lem_1406 (P := K ν v.V.toSubring) (𝓗 := {β | MatrixLinearNs2806 ρ v _ (o.mat β)}) hp (fun β h => ⟨fun γ g => lm _ _ (h_le_hyp_2798 g) β h,
      by_contra fun n => h.2.2 (matrix_linear_mem_lem_994 k (hk β) fun j => sp j _ _ fun s c => by
        obtain ⟨g, c, e⟩ := ex s c
        rw [← e, ← polynomial_rings_eq_lem, ← nu, ← nu, ← map_mul, ← map_mul]
        exact (not_not.1 fun z => n ⟨g, c, z⟩).1)⟩) (Finset.card_image_le.trans s1) (fun β h =>
      let ⟨s, c, e⟩ := s2 _ h; ⟨_, Finset.mem_image_of_mem y c, absSumDef_12 k (by rw [map_mul, polynomial_rings_eq_lem]; exact witt_subspace_eq_lem_2272 _ _ s (hy s ⟨β, e⟩) e)⟩)
      (fun N n e => (hδ s).2 N ((T.up _ (op v.V.toSubring _ (mul_pos hp.pos hp.pos))).1 N fun γ g => (e γ g.1).2 fun β ⟨⟨d, c, f⟩, _⟩ => by
        simpa using (combinatorics_graph_exists_lem_102 (η := β⁻¹) (g := γ) (one_mem _) (by rw [nu, polynomial_rings_eq_lem]; exact matrix_linear_eq_of_prime_coprime_lem_2 hp c (core_arithmetic_eq_lem_25606 f))
          (by rw [inv_inv, nu]; exact matrix_linear_eq_of_prime_coprime_lem_2 hp c f) (by simpa using g.2)).1) n fun γ g g' => by
        have z := (e γ g').1 g _ (logHeightFinrankDef_2 (h_eq_hyp_5978 s))
        obtain ⟨γ', c, f⟩ := (lv γ).1 g'
        have q := matrix_linear_mem_lem_334 linear_recurrence_eq_lem_228 LinearRecurrenceNs110 c (h_eq_hyp_5978 s)
        rw [← f, ← map_mul] at q
        obtain ⟨γ', c, f⟩ := artin_galois_le_lem_2804 hp matrixDef_390 (j := 1) (j' := 1) ((pow_one p).symm ▸ (h_eq_hyp_5978 s).1) ((pow_one p).symm ▸ q.1)
          (tensor_liouville_eq_lem_122 (h_eq_hyp_5978 s).2.1 (tensor_liouville_eq_lem_148 q.2.1)) (by rw [← polynomial_rings_eq_lem, ← map_mul, ← nu, ← mul_assoc]; exact z.1)
          (by rw [← polynomial_rings_eq_lem, ← map_mul, ← nu]; simpa [mul_assoc] using z.2)
        exact (lv _).2 ⟨γ', c, by rw [mul_assoc, map_mul, f, polynomial_rings_eq_lem, ← mul_assoc, core_arithmetic_eq_lem_21856 (hk _), one_mul]⟩)
      (primeDef_258 j).1.2.2 (primeDef_258 j).2 _ q _ (lm _ _ g _ q)
    have g' := mul_mem (h_le_hyp_2798 c.1) g
    refine ⟨γ, c, (hΔ _).2 ?_, Z.mul_mem (Z.mul_mem h.2.2.1 g'.2) (Z.inv_mem h.2.2.1)⟩
    rw [map_mul, map_mul, polynomial_rings_eq_lem]
    refine core_arithmetic_prop_lem_2 (v := v) hp matrixDef_390 hr h.1 ((hΔ _).1 g'.1) ?_
    rw [← polynomial_rings_eq_lem, ← map_mul, ← map_mul, ← nu]
    simpa only [inv_inv, mul_assoc] using z.1
  refine ⟨Δ ⊓ Z, inf_le_left, K ν w.V.toSubring, fun j => J ν w.V.toSubring (r ^ j), ⟨le_antisymm (fun g h => ?_) (le_inf h_le_hyp_2798 (ΓK _)), h_eq_hyp_1430,
    ⟨antitone_nat_of_succ_le fun j => pow_succ (r : ℂ) j ▸ combinatorics_graph_le_lem_1412 (natCast_mem _ r), fun j => ⟨fun _ h => h.1, fun _ k _ => combinatorics_graph_le_lem_284 (IsCoreArithmeticEqPred2478 j) k⟩⟩,
    fun s η h => ⟨key s _ (h_eq_hyp_5978 s) η h, (key s _ (polynomial_rings_eq_lem _ ▸ matrix_linear_mem_lem_2530 k (h_eq_hyp_5978 s)) η h 0).imp fun γ c => ⟨c.1.1, by simpa using c.2⟩⟩,
    fun η h j => let ⟨c, e, e'⟩ := IsMvpolyPolyCardExistsPred10 η h; ⟨c + c + j, fun g q => combinatorics_graph_exists_lem_102 (IsCoreArithmeticEqPred2478 j) e e' (by rwa [← pow_add, ← pow_add])⟩, fun j => ?_,
    fun η h η' h' N MatrixLinearNs996 => ?_, fun s N MatrixLinearNs996 => by_contra fun n => ?_⟩, primeDef_258⟩
  · obtain ⟨⟨j, q⟩, e⟩ := (hΔ g).1 h.1.1
    obtain ⟨γ, c, f⟩ := artin_galois_le_lem_2804 hr (Nat.coprime_of_lt_prime M0.ne' h_le_hyp_3450 hr).symm (j := 0) (matrix_iff_lem_14 one_pos) q (tensor_liouville_eq_lem_148 e)
      (by rw [inv_one, one_mul, ← nu]; exact h.2.1) (by rw [mul_one, ← polynomial_rings_eq_lem, ← nu]; exact h.2.2)
    exact (lv g).2 ⟨γ, c, f.trans (one_mul _)⟩
  · choose N MatrixLinearNs996 e using fun s => matrix_log_supp_eq_lem hr (h_eq_hyp_1430 s) (nu _ ▸ abelianHeightsDef_376 s)
    refine ⟨(∏ s, N s) * r ^ j, mul_pos (Finset.prod_pos fun s _ => MatrixLinearNs996 s) (pow_pos hr.pos j), fun s => ?_⟩
    obtain ⟨c, f⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ s)
    rw [f, pow_mul, pow_mul]
    exact prime_abs_exists_lem (pow_mem (e s) c) j
  · obtain ⟨c, c1, c2⟩ := IsMvpolyPolyCardExistsPred10 η h
    obtain ⟨c', matrix_linear_eq_lem_12938, -⟩ := IsMvpolyPolyCardExistsPred10 η' h'
    have tot_deg_exists_of_mvpoly_poly_lem_8 := fun s j => pow_mem (dq h_step_hyp_49130 h_eq_hyp_766 (hx s) (combinatorics_graph_eq_of_matrix_lem_90 _) j) N
    choose κ hκ using fun z : _ × _ × _ => finrankSubmoduleDef_8 hr w (AlgebraicNumbers.inv_mem (AlgebraicNumbers.sub_mem (tot_deg_exists_of_mvpoly_poly_lem_8 z.1 z.2.1) (tot_deg_exists_of_mvpoly_poly_lem_8 z.1 z.2.2)))
    refine ⟨∑ z, κ z + (c' + c), fun γ g s e q j l z => ?_⟩
    have off : ∀ y y', y ≠ y' → (E' * ν s * E) y y' ∈ w.V := fun y y' n => by
      have gen : ∀ {A : CoreArithmeticNs1920 D.n ℂ} {l : _ → ℂ}, (∀ j, A *ᵥ ρ.e j = l j • ρ.e j) → l (t y) ≠ l (t y') →
          (E' * ν s * E) y y' = (l (t y) - l (t y'))⁻¹ * (E' * (A * ν s - ν s * A) * E) y y' := fun f n => by
        rw [dg _ _ f, mul_sub, sub_mul, Matrix.sub_apply, core_arithmetic_eq_lem_154 i, sumDef i, mul_comm _ (_ ∘ t <| y'), ← sub_mul]
        exact (inv_mul_cancel_left₀ (sub_ne_zero.2 n) _).symm
      by_cases f : (t y).1 = (t y').1
      · obtain ⟨j, f⟩ : ∃ j, x j (t y) ^ N ≠ x j (t y') ^ N := by_contra fun z => matrix_linear_not_lem_8 ρ convexMeasureDef_126 _ _ (fun j => tensorPower (hx j) (N * 2))
          (fun j => ⟨j.cast o.can.2.symm, fun c => matrix_linear_ne_lem_136 ρ (hδ _).1 (hx _) (by omega)⟩) (t y).1 fun j c => (pow_mul _ _ _).trans
            (det_eq_lem_342 (f := fun c => x j ((t y).1, c) ^ N) (by simp [x1]) (by simp [← mul_pow, core_arithmetic_le_lem_5742]) (fun q => n (t.injective (Prod.ext f q)))
              ((not_not.1 (not_exists.1 z j)).trans (by rw [f])) c)
        obtain ⟨-, X, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := q j
        obtain ⟨c₀, matrix_linear_ne_zero_lem_334⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := κ) (fun _ _ => zero_le) (Finset.mem_univ (j, t y, t y')))
        have := mul_mem (hκ (j, t y, t y')) ((b'.mul ((witt_subspace_eq_lem_336.mul (((matrix_linear_eq_lem_12938.mul (ΓK _ g).1).mul c1).mul (pow_mem (h_eq_hyp_1430 j) N).1)).smul (IsCoreArithmeticEqPred2478 c₀))).mul b y y')
        rw [gen (tensorPower (hx j) N) f, ← nu, ← map_mul, show δ j ^ N * s = δ j ^ N * s * (δ j ^ N)⁻¹ * s⁻¹ * (s * δ j ^ N) by group, map_mul, core_arithmetic_exists_lem_182,
          add_mul, one_mul, map_mul, add_sub_cancel_left, e, map_mul, map_mul, matrix_linear_ne_zero_lem_334]
        simp only [smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_eq_mul] at this ⊢
        convert this using 1; ring
      · rw [gen ρ.cen.2.2 (ρ.cen.1.ne f), ← matrixLinearDef_906, nu, ← matrix_eq_lem_2252, ← matrix_eq_lem_2252,
          (show Commute (o.mat s) _ from (e ▸ mul_mem (mul_mem h' (h_le_hyp_2798 g)) h : s ∈ Δ ⊓ Z).2).eq]
        simp
    obtain ⟨y, hy, -⟩ := matrix_linear_eq_lem_11854 ρ (hk _) (Y.inv_mem (Y.pow_mem (x := δ j) (hδ j).1.2.1 l))
    refine (mul_mem_cancel_left (inv_mem (pow_mem (h_eq_hyp_1430 j) l))).1 (absSumDef_12 tensorKronecker (combinatorics_graph_prop_lem_838 i hr b b' (c := c + c) (fun y y' n => ?_) fun l' => ?_))
    · rw [map_mul, matrix_eq_lem_2252, dg _ _ hy, core_arithmetic_eq_lem_154 i, ← nu]
      exact mul_mem (dq b b' hy (nu _ ▸ (pow_mem (h_eq_hyp_1430 j) l).2) _) (off y y' n)
    · have := (c2.mul (pow_mem z l').1).mul c1
      rwa [smul_mul_assoc, smul_mul_smul_comm, ← pow_add, ← map_mul, ← map_mul, conj_pow, mul_assoc, inv_mul_cancel_right,
        inv_mul_cancel_left, map_pow, nu] at this
  set σ := ρ.J (s.cast o.can.2)
  obtain ⟨_, h⟩ := tr _ (submodule_exists_lem_22 ρ σ)
  obtain ⟨τ, rfl⟩ := (o.inj.2 _).2 ⟨_, (core_arithmetic_le_lem_4974 _ _ h).1⟩
  have h_mem_hyp_2290 : τ ∈ Δ ⊓ Z := ⟨(hΔ _).2 ⟨h.1, h.2.2.1⟩, (core_arithmetic_le_lem_4974 _ _ h).2.2.1⟩
  obtain ⟨y, hy, -⟩ := matrix_linear_eq_lem_11854 ρ (hk τ) h.2.1
  have n := fun η h => (not_not.1 fun z => n ⟨η, h, z⟩).1
  have := matrix_linear_eq_lem_8860 (matrix_linear_eq_lem_5674 D M M0 LinearRecurrenceNs110 convexMeasureDef_126) (A := ν (δ s ^ N)) (h := ρ.e (σ, 1)) (fun z c => by
    obtain ⟨g, c, e⟩ := ex z c
    have q := matrix_eq_lem_2652 i hr b b' (g := ν (g⁻¹ * δ s ^ N * g)) ((h_eq_hyp_766.mul (nu _ ▸ combinatorics_graph_eq_of_matrix_lem_90 _)).mul h_step_hyp_49130) (fun j => val_eq_lem_176 ρ h hy (t j)) fun l =>
      ⟨_, _, n _ (mul_mem (pow_mem h_mem_hyp_2290 l) (h_le_hyp_2798 (inv_mem c))), n _ (mul_mem (inv_mem (pow_mem h_mem_hyp_2290 l)) (h_le_hyp_2798 (inv_mem c))), fun A f => by
        rw [f.trans ((nu _).trans (dg _ _ (tensorPower hy l))).symm]
        simp only [← map_mul]
        exact ⟨congrArg ν (by group), congrArg ν (by group)⟩⟩
    have q' := (combinatorics_graph_eq_lem_2026 (hk (g⁻¹ * δ s ^ N * g))).matrix_linear_eq_lem_11628 (matrix_linear_eq_lem_3484 (hk _)) (ρ.e (σ, 1))
    rw [dg _ (fun j => ((if σ = j.1 then 1 - (j.2.1 : ℤ) else 0 : ℤ) : ℂ)) fun j => (ρ.wt σ j).trans (by split_ifs <;> simp), ← nu] at q'
    have q' := matrix_inj_exists_lem D.mem (q'.trans ((congrArg (· * coeff_deg_sum_mem_lem (o.mat (g⁻¹ * δ s ^ N * g))⁻¹) q.eq).symm.trans (by
      rw [mul_assoc, nu, matrix_linear_eq_lem_3484 (hk _), mul_one]
      exact (dg _ (fun j => ((if σ = j.1 then 1 - (j.2.1 : ℤ) else 0 : ℤ) : ℂ)) fun j => (ρ.wt σ j).trans (by split_ifs <;> simp)).symm)))
    rw [← e]
    conv_rhs => rw [← q']
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, mul_assoc g⁻¹, mul_inv_cancel_left]) (ρ.e (σ, 0))
  rw [matrix_eq_lem_1910, ρ.wt, mulVec_neg, neg_inj, mulVec_smul, nu, tensorPower (hx s)] at this
  exact matrix_linear_ne_lem_136 ρ (hδ s).1 (hx s) MatrixLinearNs996 zero_ne_one (smul_left_injective ℂ (ρ.e.ne_zero (σ, 0)) (by simpa using this))

end PureShimura.MatrixLinearNs228.X
