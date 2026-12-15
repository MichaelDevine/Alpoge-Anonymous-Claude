module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart28
public import Proofs.ArtinGalois.CurveReductionArtinGalois1256
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart6
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGalois2234
public import Proofs.ArtinGalois.CurveReductionLeMvpolyPolyPart2

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module ArtinGaloisNs1868.V ArtinGaloisNs2170

namespace Arithmetic2.CurveReduction

variable {F K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [CoreArithmeticNs2252 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] {η : Frame F K}

namespace Frame

private theorem artin_galois_prop_of_coeff_lem {R E : Type*} [CommRing R] [Field E] [Algebra R E] {p : E[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {v : E} (core_arithmetic_eq_lem_15176 : p.eval₂ (RingHom.id E) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, injDef_100⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R E) E)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at core_arithmetic_eq_lem_15176
  exact isIntegral_trans v ⟨q, injDef_100, core_arithmetic_eq_lem_15176⟩

private theorem artin_galois_prop_lem_2636 {z u : K} (hz : Transcendental F z)
    (h : ∀ P : CoreArithmeticNs226 k L, 0 ≤ P.nat_deg_exists_lem (algebraMap K L z) → 0 ≤ P.nat_deg_exists_lem (algebraMap K L u)) :
    IsIntegral (Algebra.adjoin F {z}) u := by
  set A := Algebra.adjoin F {z}
  have hA : ∀ y ∈ Algebra.adjoin k {algebraMap K L z}, IsIntegral A y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact isIntegral_algebraMap (R := A) (x := (⟨z, Algebra.self_mem_adjoin_singleton F z⟩ : A))
    | algebraMap c =>
      exact ((Algebra.IsIntegral.isIntegral (R := F) c).map (IsScalarTower.toAlgHom F k L)).tower_top
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  obtain ⟨p, pm, hp⟩ := (witt_subspace_iff_lem (artin_galois_eq_lem_8542 k L hz) _).2 h
  have hu : IsIntegral A (algebraMap K L u) :=
    artin_galois_prop_of_coeff_lem
      (pm.map (algebraMap (Algebra.adjoin k {algebraMap K L z}) L))
      (fun i => by rw [coeff_map]; exact hA (p.coeff i : L) (p.coeff i).2)
      (by rw [eval₂_map, RingHom.id_comp]; exact hp)
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K L) (algebraMap K L).injective).1 hu

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
private theorem artin_galois_le_lem_2586 (P : CoreArithmeticNs226 k L) {t : L} (ht : P.1 t ≤ 1) (Q : k[X]) :
    0 ≤ P.nat_deg_exists_lem (aeval t Q) := by
  have hc (a : k) : P.1 (algebraMap k L a) ≤ 1 := (P.val_eq_zero_lem_16 _).1 (by rw [P.artin_galois_ne_zero_lem_566])
  rw [CoreArithmeticNs226.val_eq_zero_lem_16]
  induction Q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hc a
  | add p q hp hq => rw [map_add]; exact (P.1.map_add _ _).trans (max_le hp hq)
  | monomial n a _ =>
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow]
    exact mul_le_one' (hc a) (pow_le_one' ht _)

theorem artin_galois_prop_lem_1390 {D : ℕ} {u : K}
    (h : ∀ P : CoreArithmeticNs226 k L, D * min 0 (P.nat_deg_exists_lem (algebraMap K L η.T)) ≤ P.nat_deg_exists_lem (algebraMap K L u)) : η.MatrixLinearNs102 D u := by
  have hT := η.transcendental
  have val_fld_2864 : algebraMap K L η.T ≠ 0 := (_root_.map_ne_zero _).2 hT.ne_zero
  refine ⟨artin_galois_prop_lem_2636 k L hT fun P hP => ?_, ?_⟩
  · have := h P
    rwa [min_eq_left hP, mul_zero] at this
  rcases eq_or_ne u 0 with rfl | hu
  · rw [zero_div]
    exact isIntegral_zero
  refine artin_galois_prop_lem_2636 k L (fun c => hT (IsAlgebraic.inv_iff.1 c)) fun P hP => ?_
  rw [map_inv₀, ← zpow_neg_one, CoreArithmeticNs226.artin_galois_eq_zero_lem_668] at hP
  rw [map_div₀, map_pow, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg,
    P.artin_galois_ne_zero_lem_4 ((_root_.map_ne_zero _).2 hu) (zpow_ne_zero _ val_fld_2864), CoreArithmeticNs226.artin_galois_eq_zero_lem_668]
  have := h P
  rw [min_eq_right (by linarith)] at this
  linarith

theorem artin_galois_prop_lem_1362 {x g : K} (hx : Transcendental F x) (hμ : η.μ = g * matrixLinearDef_196 F η.T x) {D : ℕ}
    (h : ∀ P : CoreArithmeticNs226 k L, artinGaloisDef_216 k (algebraMap K L η.T) P + D * min 0 (P.nat_deg_exists_lem (algebraMap K L η.T)) ≤
      P.nat_deg_exists_lem (algebraMap K L g)) {w : ℕ} {s : K} (hs : s ∈ submoduleDef_2 F k L x w) :
    η.MatrixLinearNs102 (w * D) (η.triv w s) := by
  have hsep := artin_galois_eq_lem_8542 k L η.transcendental
  have hmem : algebraMap K L (s * matrixLinearDef_196 F η.T x ^ w) ∈ submoduleDef_316 k (algebraMap K L η.T) w :=
    artin_galois_iff_lem_2.1 ((artin_galois_iff_lem_846 hx η.transcendental).1 hs)
  have he : η.triv w s = s * matrixLinearDef_196 F η.T x ^ w * g ^ w := by rw [artin_galois_eq_lem_9534, hμ]; ring
  refine artin_galois_prop_lem_1390 k L fun P => ?_
  rw [he, map_mul (algebraMap K L) _ (g ^ w), map_pow (algebraMap K L) g]
  rcases eq_or_ne (algebraMap K L (s * matrixLinearDef_196 F η.T x ^ w) * algebraMap K L g ^ w) 0 with h0 | h0
  · rw [h0, show P.nat_deg_exists_lem (0 : L) = 0 by simp [CoreArithmeticNs226.nat_deg_exists_lem]]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
  have hb := (artin_galois_iff_lem_798 h1).1 hmem P
  rw [Finsupp.smul_apply, smul_eq_mul, artin_galois_ne_zero_lem_34 hsep] at hb
  rw [P.artin_galois_ne_zero_lem_4 h1 h2, ← zpow_natCast (algebraMap K L g), CoreArithmeticNs226.artin_galois_eq_zero_lem_668]
  have := mul_le_mul_of_nonneg_left (h P) (show (0 : ℤ) ≤ w by positivity)
  rw [Nat.cast_mul]
  nlinarith

theorem artin_galois_prop_of_nat_deg_lem {x : K} (hx : Transcendental F x) {Λ : F[X]}
    (hμ : η.μ = aeval η.T Λ * matrixLinearDef_196 F η.T x) {D : ℕ} (hD : Λ.natDegree ≤ D + 1)
    (h : ∀ P : CoreArithmeticNs226 k L, P.1 (algebraMap K L η.T) ≤ 1 →
      P.nat_deg_exists_lem (algebraMap K L η.T - algebraMap k L (P.ev (algebraMap K L η.T))) = 1 ∨
        aeval (P.ev (algebraMap K L η.T)) Λ = 0)
    {w : ℕ} {s : K} (hs : s ∈ submoduleDef_2 F k L x w) : η.MatrixLinearNs102 (w * D) (η.triv w s) := by
  have hT := η.transcendental
  have hsep := artin_galois_eq_lem_8542 k L hT
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  set t := algebraMap K L η.T with ht
  have matrix_linear_mem_lem_1702 : Transcendental k t := hsep.1
  have h_le_hyp_6862 : Λ ≠ 0 := by
    rintro rfl
    exact η.val_fld_3840 (by rw [hμ, map_zero, zero_mul])
  set h_eq_hyp_4864 := Λ.map (algebraMap F k)
  have h_ne_zero_hyp_632 : h_eq_hyp_4864 ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F k).injective).2 h_le_hyp_6862
  have coeff_ne_zero_of_val_lem : aeval t h_eq_hyp_4864 ≠ 0 := fun e => matrix_linear_mem_lem_1702 ⟨h_eq_hyp_4864, h_ne_zero_hyp_632, e⟩
  refine artin_galois_prop_lem_1362 k L hx hμ (fun P => ?_) hs
  rw [← aeval_algebraMap_apply, ← ht, ← aeval_map_algebraMap k]
  rcases le_or_gt 0 (P.nat_deg_exists_lem t) with h0 | h0
  · rw [min_eq_left h0, mul_zero, add_zero]
    have hle : P.1 t ≤ 1 := (P.val_eq_zero_lem_16 t).1 h0
    have hsub : t - algebraMap k L (P.ev t) ≠ 0 := fun e =>
      matrix_linear_mem_lem_1702 (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap _)
    have hpos : 0 < P.nat_deg_exists_lem (t - algebraMap k L (P.ev t)) := (P.val_lt_lem_2 hsub).2 (P.schemes_curves_le_lem_178 hle)
    have hdx : artinGaloisDef_216 k t P = P.nat_deg_exists_lem (t - algebraMap k L (P.ev t)) - 1 := by
      have hd : matrixLinearDef_196 k P.u t = matrixLinearDef_196 k P.u (t - algebraMap k L (P.ev t)) := by
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      rw [artinGaloisDef_216, hd, (artin_galois_ne_zero_lem_544 P hsub (by exact_mod_cast hpos.ne')).2]
    rcases h P hle with h1 | h1
    · rw [hdx, h1, sub_self]
      exact artin_galois_le_lem_2586 k L P hle h_eq_hyp_4864
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : h_eq_hyp_4864.IsRoot (P.ev t) := by rw [IsRoot, eval_map_algebraMap]; exact h1
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 witt_subspace_prop_of_mvpoly_poly_lem_138
    have e : aeval t h_eq_hyp_4864 = (t - algebraMap k L (P.ev t)) * aeval t R := by
      rw [hR, map_mul, map_sub, aeval_X, aeval_C]
    rw [e] at coeff_ne_zero_of_val_lem ⊢
    rw [P.artin_galois_ne_zero_lem_4 hsub (mul_ne_zero_iff.1 coeff_ne_zero_of_val_lem).2, hdx]
    have := artin_galois_le_lem_2586 k L P hle R
    linarith
  rw [min_eq_right h0.le]
  have hdx : artinGaloisDef_216 k t P = P.nat_deg_exists_lem t - 1 := by
    rw [artinGaloisDef_216, (artin_galois_ne_zero_lem_544 P matrix_linear_mem_lem_1702.ne_zero (by exact_mod_cast h0.ne)).2]
  have hΛ : (Λ.natDegree : ℤ) * P.nat_deg_exists_lem t ≤ P.nat_deg_exists_lem (aeval t h_eq_hyp_4864) := by
    rcases Nat.eq_zero_or_pos h_eq_hyp_4864.natDegree with hn | hn
    · rw [← natDegree_map (algebraMap F k), hn, Nat.cast_zero, zero_mul, eq_C_of_natDegree_eq_zero hn,
        aeval_C, P.artin_galois_ne_zero_lem_566]
    have := congrArg (fun D => D P) (nat_deg_eq_lem_130 t hn)
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
      Finsupp.smul_apply, smul_eq_mul, supp_eq_lem_4] at this
    rw [max_eq_left (show (0 : ℤ) ≤ -P.nat_deg_exists_lem t by linarith), natDegree_map] at this
    have := le_max_left (-P.nat_deg_exists_lem (aeval t h_eq_hyp_4864)) 0
    nlinarith
  rw [hdx]
  have hD' : (Λ.natDegree : ℤ) ≤ D + 1 := by exact_mod_cast hD
  nlinarith

end Frame

end Arithmetic2.CurveReduction
