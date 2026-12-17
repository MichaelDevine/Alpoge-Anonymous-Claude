module
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleEq6
public import Proofs.Galois.GaloisIntermediateFieldDerivation2
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq17
public import Proofs.IntermediateField.IntermediateFieldPolyTrace8
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe16

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module aux_sym_6463.V AuxNs4718

namespace aux_sym_5167.aux_sym_3096

variable {F K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [aux_sym_6047 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] {η : Frame F K}

namespace Frame

private theorem of_poly_coeff_lem_13 {R E : Type*} [CommRing R] [Field E] [Algebra R E] {p : E[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {v : E} (aux_sym_6589 : p.eval₂ (RingHom.id E) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, aux_sym_7848⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R E) E)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at aux_sym_6589
  exact isIntegral_trans v ⟨q, aux_sym_7848, aux_sym_6589⟩

private theorem of_alg_hom_lem_190 {z u : K} (hz : Transcendental F z)
    (h : ∀ P : aux_sym_360 k L, 0 ≤ P.aux_sym_61 (algebraMap K L z) → 0 ≤ P.aux_sym_61 (algebraMap K L u)) :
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
  obtain ⟨p, pm, hp⟩ := (aux_iff_lem_56 (alg_hom_lem_174 k L hz) _).2 h
  have hu : IsIntegral A (algebraMap K L u) :=
    of_poly_coeff_lem_13
      (pm.map (algebraMap (Algebra.adjoin k {algebraMap K L z}) L))
      (fun i => by rw [coeff_map]; exact hA (p.coeff i : L) (p.coeff i).2)
      (by rw [eval₂_map, RingHom.id_comp]; exact hp)
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K L) (algebraMap K L).injective).1 hu

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem aeval_le_of_poly_lem_6 (P : aux_sym_360 k L) {t : L} (ht : P.1 t ≤ 1) (Q : k[X]) :
    0 ≤ P.aux_sym_61 (aeval t Q) := by
  have hc (a : k) : P.1 (algebraMap k L a) ≤ 1 := (P.aux_lem_29087 _).1 (by rw [P.alg_hom_eq_zero_lem_20])
  rw [aux_sym_360.aux_lem_29087]
  induction Q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hc a
  | add p q hp hq => rw [map_add]; exact (P.1.map_add _ _).trans (max_le hp hq)
  | monomial n a _ =>
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow]
    exact mul_le_one' (hc a) (pow_le_one' ht _)

theorem of_alg_hom_lem_103 {D : ℕ} {u : K}
    (h : ∀ P : aux_sym_360 k L, D * min 0 (P.aux_sym_61 (algebraMap K L η.T)) ≤ P.aux_sym_61 (algebraMap K L u)) : η.AuxNs314 D u := by
  have hT := η.transcendental
  have aux_sym_4786 : algebraMap K L η.T ≠ 0 := (_root_.map_ne_zero _).2 hT.ne_zero
  refine ⟨of_alg_hom_lem_190 k L hT fun P hP => ?_, ?_⟩
  · have := h P
    rwa [min_eq_left hP, mul_zero] at this
  rcases eq_or_ne u 0 with rfl | hu
  · rw [zero_div]
    exact isIntegral_zero
  refine of_alg_hom_lem_190 k L (fun c => hT (IsAlgebraic.inv_iff.1 c)) fun P hP => ?_
  rw [map_inv₀, ← zpow_neg_one, aux_sym_360.aux_eq_lem_11419] at hP
  rw [map_div₀, map_pow, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg,
    P.aux_lem_136 ((_root_.map_ne_zero _).2 hu) (zpow_ne_zero _ aux_sym_4786), aux_sym_360.aux_eq_lem_11419]
  have := h P
  rw [min_eq_right (by linarith)] at this
  linarith

theorem of_alg_hom_lem_97 {x g : K} (hx : Transcendental F x) (hμ : η.μ = g * aux_sym_1376 F η.T x) {D : ℕ}
    (h : ∀ P : aux_sym_360 k L, auxDef_1521 k (algebraMap K L η.T) P + D * min 0 (P.aux_sym_61 (algebraMap K L η.T)) ≤
      P.aux_sym_61 (algebraMap K L g)) {w : ℕ} {s : K} (hs : s ∈ aux_decl_58 F k L x w) :
    η.AuxNs314 (w * D) (η.triv w s) := by
  have hsep := alg_hom_lem_174 k L η.transcendental
  have hmem : algebraMap K L (s * aux_sym_1376 F η.T x ^ w) ∈ submoduleDef_147 k (algebraMap K L η.T) w :=
    aux_lem_49.1 ((aux_iff_lem_2022 hx η.transcendental).1 hs)
  have he : η.triv w s = s * aux_sym_1376 F η.T x ^ w * g ^ w := by rw [aux_eq_lem_15035, hμ]; ring
  refine of_alg_hom_lem_103 k L fun P => ?_
  rw [he, map_mul (algebraMap K L) _ (g ^ w), map_pow (algebraMap K L) g]
  rcases eq_or_ne (algebraMap K L (s * aux_sym_1376 F η.T x ^ w) * algebraMap K L g ^ w) 0 with h0 | h0
  · rw [h0, show P.aux_sym_61 (0 : L) = 0 by simp [aux_sym_360.aux_sym_61]]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
  have hb := (aux_iff_lem_1910 h1).1 hmem P
  rw [Finsupp.smul_apply, smul_eq_mul, aux_eq_lem_946 hsep] at hb
  rw [P.aux_lem_136 h1 h2, ← zpow_natCast (algebraMap K L g), aux_sym_360.aux_eq_lem_11419]
  have := mul_le_mul_of_nonneg_left (h P) (show (0 : ℤ) ≤ w by positivity)
  rw [Nat.cast_mul]
  nlinarith

theorem of_poly_alg_hom_lem_2 {x : K} (hx : Transcendental F x) {Λ : F[X]}
    (hμ : η.μ = aeval η.T Λ * aux_sym_1376 F η.T x) {D : ℕ} (hD : Λ.natDegree ≤ D + 1)
    (h : ∀ P : aux_sym_360 k L, P.1 (algebraMap K L η.T) ≤ 1 →
      P.aux_sym_61 (algebraMap K L η.T - algebraMap k L (P.ev (algebraMap K L η.T))) = 1 ∨
        aeval (P.ev (algebraMap K L η.T)) Λ = 0)
    {w : ℕ} {s : K} (hs : s ∈ aux_decl_58 F k L x w) : η.AuxNs314 (w * D) (η.triv w s) := by
  have hT := η.transcendental
  have hsep := alg_hom_lem_174 k L hT
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  set t := algebraMap K L η.T with ht
  have aux_sym_6778 : Transcendental k t := hsep.1
  have h_step_24673 : Λ ≠ 0 := by
    rintro rfl
    exact η.fld_1693 (by rw [hμ, map_zero, zero_mul])
  set h_step_28237 := Λ.map (algebraMap F k)
  have h_step_18075 : h_step_28237 ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F k).injective).2 h_step_24673
  have aux_sym_8036 : aeval t h_step_28237 ≠ 0 := fun e => aux_sym_6778 ⟨h_step_28237, h_step_18075, e⟩
  refine of_alg_hom_lem_97 k L hx hμ (fun P => ?_) hs
  rw [← aeval_algebraMap_apply, ← ht, ← aeval_map_algebraMap k]
  rcases le_or_gt 0 (P.aux_sym_61 t) with h0 | h0
  · rw [min_eq_left h0, mul_zero, add_zero]
    have hle : P.1 t ≤ 1 := (P.aux_lem_29087 t).1 h0
    have hsub : t - algebraMap k L (P.ev t) ≠ 0 := fun e =>
      aux_sym_6778 (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap _)
    have hpos : 0 < P.aux_sym_61 (t - algebraMap k L (P.ev t)) := (P.aux_lem_281 hsub).2 (P.aux_lem_12156 hle)
    have hdx : auxDef_1521 k t P = P.aux_sym_61 (t - algebraMap k L (P.ev t)) - 1 := by
      have hd : aux_sym_1376 k P.u t = aux_sym_1376 k P.u (t - algebraMap k L (P.ev t)) := by
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      rw [auxDef_1521, hd, (aux_ne_zero_lem_743 P hsub (by exact_mod_cast hpos.ne')).2]
    rcases h P hle with h1 | h1
    · rw [hdx, h1, sub_self]
      exact aeval_le_of_poly_lem_6 k L P hle h_step_28237
    have aux_sym_5102 : h_step_28237.IsRoot (P.ev t) := by rw [IsRoot, eval_map_algebraMap]; exact h1
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 aux_sym_5102
    have e : aeval t h_step_28237 = (t - algebraMap k L (P.ev t)) * aeval t R := by
      rw [hR, map_mul, map_sub, aeval_X, aeval_C]
    rw [e] at aux_sym_8036 ⊢
    rw [P.aux_lem_136 hsub (mul_ne_zero_iff.1 aux_sym_8036).2, hdx]
    have := aeval_le_of_poly_lem_6 k L P hle R
    linarith
  rw [min_eq_right h0.le]
  have hdx : auxDef_1521 k t P = P.aux_sym_61 t - 1 := by
    rw [auxDef_1521, (aux_ne_zero_lem_743 P aux_sym_6778.ne_zero (by exact_mod_cast h0.ne)).2]
  have hΛ : (Λ.natDegree : ℤ) * P.aux_sym_61 t ≤ P.aux_sym_61 (aeval t h_step_28237) := by
    rcases Nat.eq_zero_or_pos h_step_28237.natDegree with hn | hn
    · rw [← natDegree_map (algebraMap F k), hn, Nat.cast_zero, zero_mul, eq_C_of_natDegree_eq_zero hn,
        aeval_C, P.alg_hom_eq_zero_lem_20]
    have := congrArg (fun D => D P) (poly_aeval_eq_lem_24 t hn)
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
      Finsupp.smul_apply, smul_eq_mul, aux_eq_lem_1001] at this
    rw [max_eq_left (show (0 : ℤ) ≤ -P.aux_sym_61 t by linarith), natDegree_map] at this
    have := le_max_left (-P.aux_sym_61 (aeval t h_step_28237)) 0
    nlinarith
  rw [hdx]
  have hD' : (Λ.natDegree : ℤ) ≤ D + 1 := by exact_mod_cast hD
  nlinarith

end Frame

end aux_sym_5167.aux_sym_3096
