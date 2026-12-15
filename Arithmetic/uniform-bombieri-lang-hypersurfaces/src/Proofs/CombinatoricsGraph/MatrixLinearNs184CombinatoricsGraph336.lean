import Mathlib
import Proofs.PolynomialRings.MatrixLinearNs184PolyNatDeg
import Proofs.MatrixLinear.MatrixLinearNs184CoeffEq530

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open Polynomial

variable {L : Type} [Field L]

namespace C

noncomputable def combinatoricsGraphDef_336 {W : Type*} [AddCommGroup W] [Module L W] (towerBound : L[X][X])
    (mvpolyPolyIdealDef_138 : W →ₗ[L] L[X][X]) (r s : ℕ) : (W × submoduleDef_298 (L := L) r s) →ₗ[L] L[X][X] :=
  mvpolyPolyIdealDef_138.comp (LinearMap.fst L W (submoduleDef_298 r s)) - (LinearMap.mulLeft L towerBound).comp
    ((submoduleDef_298 r s).subtype.comp (LinearMap.snd L W (submoduleDef_298 r s)))

theorem combinatorics_graph_prop_lem_918 {W : Type*} [AddCommGroup W] [Module L W] (towerBound : L[X][X])
    (mvpolyPolyIdealDef_138 : W →ₗ[L] L[X][X]) (r s : ℕ) (x : W × submoduleDef_298 (L := L) r s) :
    combinatoricsGraphDef_336 towerBound mvpolyPolyIdealDef_138 r s x = mvpolyPolyIdealDef_138 x.1 - towerBound * (x.2 : L[X][X]) := rfl

noncomputable def combinatoricsGraphDef_68 : L[X] →ₗ[L] L[X][X] where
  toFun u := C u
  map_add' u v := map_add C u v
  map_smul' c u := by simp [Polynomial.smul_C]

noncomputable def combinatoricsGraphDef_470 (G : L[X][X]) (r s n : ℕ) :
    (submoduleDef_298 (L := L) r s × degreeLT L n) →ₗ[L] L[X][X] :=
  (LinearMap.mulRight L G).comp ((submoduleDef_298 r s).subtype.comp (LinearMap.fst L _ _)) -
    combinatoricsGraphDef_68.comp ((degreeLT L n).subtype.comp (LinearMap.snd L _ _))

theorem combinatorics_graph_eq_of_deg_lem (G : L[X][X]) (r s n : ℕ) (c : submoduleDef_298 (L := L) r s × degreeLT L n) :
    combinatoricsGraphDef_470 G r s n c = (c.1 : L[X][X]) * G - C (c.2 : L[X]) := rfl

noncomputable def injDef_4 (towerBound : L[X][X]) (r s : ℕ) : submoduleDef_298 (L := L) r s →ₗ[L] L[X][X] :=
  (LinearMap.mulLeft L towerBound).comp (submoduleDef_298 r s).subtype

theorem combinatorics_graph_eq_lem_590 (towerBound : L[X][X]) (r s : ℕ) (R : submoduleDef_298 (L := L) r s) :
    injDef_4 towerBound r s R = towerBound * (R : L[X][X]) := rfl

end C

theorem SchemesCurvesNs34 {towerBound : L[X][X]} (h_submodule_mem_hyp_12 : towerBound ≠ 0) {p q : ℕ} (hp : polyNatDegDef towerBound ≤ p) (hq : natDegDef_22 towerBound ≤ q)
    {W : Type*} [AddCommGroup W] [Module L W] (mvpolyPolyIdealDef_138 : W →ₗ[L] L[X][X])
    (hps : ∀ c, mvpolyPolyIdealDef_138 c ∈ box p q)
    (hW : (p + 1) * (q + 1) - (p + 1 - polyNatDegDef towerBound) * (q + 1 - natDegDef_22 towerBound) < Module.finrank L W) :
    ∃ c, c ≠ 0 ∧ towerBound ∣ mvpolyPolyIdealDef_138 c := by
  classical
  set a := polyNatDegDef towerBound
  set b := natDegDef_22 towerBound
  have hmem : ∀ x : W × MatrixLinearNs184.C.submoduleDef_298 (L := L) (p - a) (q - b),
      mvpolyPolyIdealDef_138 x.1 - towerBound * (x.2 : L[X][X]) ∈ MatrixLinearNs184.C.submoduleDef_298 (L := L) p q := by
    intro x
    have h1 := MatrixLinearNs184.C.matrix_linear_mem_lem_1666 (p := a) (q := b) ⟨le_rfl, le_rfl⟩
      (MatrixLinearNs184.C.submodule_iff_lem_196.mp x.2.2)
    have h2 := MatrixLinearNs184.C.matrix_linear_subset_lem_60 (L := L) (by omega : a + (p - a) ≤ p) (by omega : b + (q - b) ≤ q) h1
    exact (MatrixLinearNs184.C.submoduleDef_298 p q).sub_mem (hps x.1) h2
  obtain ⟨T, hT⟩ : ∃ T : (W × MatrixLinearNs184.C.submoduleDef_298 (L := L) (p - a) (q - b)) →ₗ[L]
      MatrixLinearNs184.C.submoduleDef_298 (L := L) p q, ∀ x, (T x : L[X][X]) = mvpolyPolyIdealDef_138 x.1 - towerBound * (x.2 : L[X][X]) :=
    ⟨LinearMap.codRestrict _ (MatrixLinearNs184.C.combinatoricsGraphDef_336 towerBound mvpolyPolyIdealDef_138 (p - a) (q - b)) hmem, fun x => rfl⟩
  have hpos : 0 < Module.finrank L W := lt_of_le_of_lt (Nat.zero_le _) hW
  have : FiniteDimensional L W := Module.finite_of_finrank_pos hpos
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hle : Module.finrank L (LinearMap.range T) ≤ (p + 1) * (q + 1) := by
    rw [← MatrixLinearNs184.CoreArithmeticNs100 (L := L) p q]
    exact Submodule.finrank_le _
  rw [Module.finrank_prod, MatrixLinearNs184.CoreArithmeticNs100] at hrn
  have det_exists_lem_30 : 0 < Module.finrank L (LinearMap.ker T) := by
    have e : p - a + 1 = p + 1 - a := by omega
    have e' : q - b + 1 = q + 1 - b := by omega
    rw [e, e'] at hrn
    generalize Module.finrank L (LinearMap.ker T) = K at hrn ⊢
    generalize Module.finrank L (LinearMap.range T) = PolynomialRingsNs1660 at hrn hle
    generalize Module.finrank L W = F at hrn hW
    generalize (p + 1) * (q + 1) = X at hle hW
    generalize (p + 1 - a) * (q + 1 - b) = Y at hrn hW
    omega
  have coeff_ne_zero_of_val_lem : LinearMap.ker T ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at det_exists_lem_30
    exact lt_irrefl 0 det_exists_lem_30
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
  rw [LinearMap.mem_ker] at hx
  have hx' : mvpolyPolyIdealDef_138 x.1 - towerBound * (x.2 : L[X][X]) = 0 := by
    have := congrArg Subtype.val hx
    rw [hT] at this
    simpa using this
  refine ⟨x.1, ?_, ⟨x.2, sub_eq_zero.mp hx'⟩⟩
  intro h1
  apply hx0
  have h2 : towerBound * (x.2 : L[X][X]) = 0 := by
    rw [h1, map_zero, zero_sub, neg_eq_zero] at hx'
    exact hx'
  have h3 : (x.2 : L[X][X]) = 0 := (mul_eq_zero.mp h2).resolve_left h_submodule_mem_hyp_12
  exact Prod.ext h1 (Subtype.ext h3)

namespace C

theorem card_le_lem_602 {m : ℕ} {towerBound : L[X][X]} (h_submodule_mem_hyp_12 : MatrixLinearNs232 m towerBound) (Z : Finset (L × L))
    (IsConvexMeasureExistsPred82 : ∀ z ∈ Z, z ∈ polyAbsDef towerBound) (S : Finset L) (hS : ∀ z ∈ Z, z.1 ∈ S) :
    Z.card ≤ S.card * natDegDef_22 towerBound := by
  classical
  calc Z.card ≤ natDegDef_22 towerBound * (Z.image Prod.fst).card := by
        apply Finset.card_le_mul_card_image
        intro x _
        have : ((Z.filter fun z => z.1 = x).image Prod.snd).card =
            (Z.filter fun z => z.1 = x).card := by
          apply Finset.card_image_of_injOn
          intro matrix_linear_mem_lem_1776 matrix_linear_eq_lem_13028 matrix_linear_ne_zero_lem_38 hz2 h
          rw [Finset.mem_coe, Finset.mem_filter] at matrix_linear_eq_lem_13028 hz2
          exact Prod.ext (matrix_linear_eq_lem_13028.2.trans hz2.2.symm) h
        rw [← this]
        apply MatrixLinearNs184.C.card_le_lem_380 h_submodule_mem_hyp_12 x
        intro y hy
        simp only [Finset.mem_image, Finset.mem_filter] at hy
        obtain ⟨z, ⟨hz, hzx⟩, rfl⟩ := hy
        subst hzx
        exact IsConvexMeasureExistsPred82 z hz
    _ ≤ natDegDef_22 towerBound * S.card := by
        apply Nat.mul_le_mul_left
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        exact hS z hz
    _ = S.card * natDegDef_22 towerBound := Nat.mul_comm _ _

end C

theorem ArtinGaloisNs674 {m : ℕ} {towerBound : L[X][X]} (h_submodule_mem_hyp_12 : MatrixLinearNs232 m towerBound) {p q : ℕ} {G : L[X][X]}
    (hG : G ∈ box p q) (hdvd : ¬ towerBound ∣ G) (Z : Finset (L × L))
    (IsConvexMeasureExistsPred82 : ∀ z ∈ Z, z ∈ polyAbsDef towerBound ∧ z ∈ polyAbsDef G) : Z.card ≤ m ^ 2 * (p + q) := by
  classical
  have polynomial_rings_lt_lem_106 := h_submodule_mem_hyp_12.2.1
  have ham := h_submodule_mem_hyp_12.2.2.1
  have hb1 := h_submodule_mem_hyp_12.2.2.2.1
  have artin_galois_exists_lem_376 := h_submodule_mem_hyp_12.2.2.2.2
  have hm : 1 ≤ m := polynomial_rings_lt_lem_106.trans ham
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    set g := G.coeff 0 with h_step_hyp_50890
    have h_ne_zero_hyp_1506 : G = C g := eq_C_of_natDegree_le_zero hG.2
    have hg : g ≠ 0 := by
      intro h
      apply hdvd
      rw [h_ne_zero_hyp_1506, h, C_0]
      exact dvd_zero _
    have h_nat_deg_le_hyp_24 : g.natDegree ≤ p := by
      have := hG.1
      rw [h_ne_zero_hyp_1506] at this
      unfold polyNatDegDef at this
      rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective] at this
      exact this
    have h1 := MatrixLinearNs184.C.card_le_lem_602 h_submodule_mem_hyp_12 Z (fun z hz => (IsConvexMeasureExistsPred82 z hz).1) g.roots.toFinset (by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
      have := (IsConvexMeasureExistsPred82 z hz).2
      change G.evalEval z.1 z.2 = 0 at this
      rw [h_ne_zero_hyp_1506, evalEval_C] at this
      exact this)
    have h2 : g.roots.toFinset.card ≤ p :=
      ((Multiset.toFinset_card_le _).trans (card_roots' g)).trans h_nat_deg_le_hyp_24
    calc Z.card ≤ _ := h1
      _ ≤ p * m := Nat.mul_le_mul h2 artin_galois_exists_lem_376
      _ ≤ m ^ 2 * (p + 0) := by
          rw [add_zero]
          nlinarith [Nat.mul_le_mul_left (p * m) hm]
  · set a := polyNatDegDef towerBound with h_step_hyp_7092
    set b := natDegDef_22 towerBound with h_step_hyp_47810
    set n := p * b + a * q with hn
    have hpn : p ≤ n := le_trans (Nat.le_mul_of_pos_right p hb1) (Nat.le_add_right _ _)
    have han : a ≤ n := le_trans (Nat.le_mul_of_pos_right a hq) (Nat.le_add_left _ _)
    obtain ⟨mvpolyPolyIdealDef_138, h_step_hyp_36154⟩ : ∃ mvpolyPolyIdealDef_138 : (MatrixLinearNs184.C.submoduleDef_298 (L := L) (n - p) (b - 1) × degreeLT L (n + 1))
        →ₗ[L] L[X][X], ∀ c, mvpolyPolyIdealDef_138 c = (c.1 : L[X][X]) * G - C (c.2 : L[X]) :=
      ⟨MatrixLinearNs184.C.combinatoricsGraphDef_470 G (n - p) (b - 1) (n + 1), fun c => rfl⟩
    have hps : ∀ c, mvpolyPolyIdealDef_138 c ∈ box n (q + b - 1) := by
      intro c
      rw [h_step_hyp_36154]
      have h1 : (c.1 : L[X][X]) * G ∈ box n (q + b - 1) := by
        have := MatrixLinearNs184.C.matrix_linear_mem_lem_1666 (MatrixLinearNs184.C.submodule_iff_lem_196.mp c.1.2) hG
        exact MatrixLinearNs184.C.matrix_linear_subset_lem_60 (by omega) (by omega) this
      have h2 : (C (c.2 : L[X]) : L[X][X]) ∈ box n (q + b - 1) := by
        have := MatrixLinearNs184.C.nat_deg_le_lem_236 (MatrixLinearNs184.C.nat_deg_le_of_deg_lem_2 c.2.2)
        exact MatrixLinearNs184.C.matrix_linear_subset_lem_60 le_rfl (Nat.zero_le _) this
      exact (MatrixLinearNs184.C.submoduleDef_298 n (q + b - 1)).sub_mem h1 h2
    have h_mem_hyp_3396 : Module.finrank L (MatrixLinearNs184.C.submoduleDef_298 (L := L) (n - p) (b - 1) × degreeLT L (n + 1)) =
        (n - p + 1) * (b - 1 + 1) + (n + 1) := by
      rw [Module.finrank_prod, MatrixLinearNs184.CoreArithmeticNs100, (Polynomial.degreeLTEquiv L (n + 1)).finrank_eq,
        Module.finrank_fin_fun]
    have hW : (n + 1) * (q + b - 1 + 1) - (n + 1 - a) * (q + b - 1 + 1 - b) <
        Module.finrank L (MatrixLinearNs184.C.submoduleDef_298 (L := L) (n - p) (b - 1) × degreeLT L (n + 1)) := by
      rw [h_mem_hyp_3396]
      have e1 : q + b - 1 + 1 = q + b := by omega
      have e2 : q + b - b = q := by omega
      have matrix_linear_eq_lem_9940 : b - 1 + 1 = b := by omega
      rw [e1, e2, matrix_linear_eq_lem_9940]
      have hle : (n + 1 - a) * q ≤ (n + 1) * (q + b) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_add_right _ _)
      have ha' : a ≤ n + 1 := by omega
      have hnz : (n : ℤ) = p * b + a * q := by rw [hn]; push_cast; ring
      zify [hle, ha', hpn]
      nlinarith [hnz]
    obtain ⟨c, hc0, hc⟩ := MatrixLinearNs184.SchemesCurvesNs34 (MatrixLinearNs184.C.MatrixLinearNs232.matrix_linear_ne_zero_lem_18 h_submodule_mem_hyp_12) (p := n) (q := q + b - 1) han (by omega) mvpolyPolyIdealDef_138 hps hW
    rw [h_step_hyp_36154] at hc
    have hR : (c.2 : L[X]) ≠ 0 := by
      intro h_step_hyp_14068
      apply hc0
      have hP : (c.1 : L[X][X]) = 0 := by
        rw [h_step_hyp_14068, C_0, sub_zero] at hc
        have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp h_submodule_mem_hyp_12.1
        rcases hprime.dvd_or_dvd hc with h | h
        · obtain ⟨S, hS⟩ := h
          by_contra coeff_ne_zero_of_val_lem
          have hS0 : S ≠ 0 := by
            rintro rfl
            rw [mul_zero] at hS
            exact coeff_ne_zero_of_val_lem hS
          have := (MatrixLinearNs184.C.submodule_iff_lem_196.mp c.1.2).2
          rw [hS, MatrixLinearNs184.C.nat_deg_mem_lem_2 (MatrixLinearNs184.C.MatrixLinearNs232.matrix_linear_ne_zero_lem_18 h_submodule_mem_hyp_12) hS0] at this
          omega
        · exact absurd h hdvd
      exact Prod.ext (Subtype.ext (by simpa using hP)) (Subtype.ext (by simpa using h_step_hyp_14068))
    have hroots : ∀ z ∈ Z, z.1 ∈ (c.2 : L[X]).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hR, IsRoot.def]
      have h1 := evalEval_dvd z.1 z.2 hc
      have h_step_hyp_63040 : towerBound.evalEval z.1 z.2 = 0 := (IsConvexMeasureExistsPred82 z hz).1
      have h_step_hyp_8710 : G.evalEval z.1 z.2 = 0 := (IsConvexMeasureExistsPred82 z hz).2
      rw [h_step_hyp_63040, zero_dvd_iff, evalEval_sub, evalEval_mul, evalEval_C, h_step_hyp_8710, mul_zero, zero_sub,
        neg_eq_zero] at h1
      exact h1
    have hcard := MatrixLinearNs184.C.card_le_lem_602 h_submodule_mem_hyp_12 Z (fun z hz => (IsConvexMeasureExistsPred82 z hz).1) _ hroots
    have hrc : (c.2 : L[X]).roots.toFinset.card ≤ n :=
      ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans
        (MatrixLinearNs184.C.nat_deg_le_of_deg_lem_2 c.2.2)
    calc Z.card ≤ _ := hcard
      _ ≤ n * b := Nat.mul_le_mul_right _ hrc
      _ = p * (b * b) + q * (a * b) := by rw [hn]; ring
      _ ≤ p * (m * m) + q * (m * m) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul artin_galois_exists_lem_376 artin_galois_exists_lem_376))
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul ham artin_galois_exists_lem_376))
      _ = m ^ 2 * (p + q) := by ring

namespace C

noncomputable def combinatoricsGraphDef_354 (Z : Set (L × L)) : L[X][X] →ₗ[L] (Z → L) where
  toFun G := fun z => G.evalEval z.1.1 z.1.2
  map_add' := by
    intro G H
    funext z
    exact evalEval_add _ _ G H
  map_smul' := by
    intro c G
    funext z
    simp [evalEval_smul]

theorem combinatorics_graph_eq_lem_4422 (Z : Set (L × L)) (G : L[X][X]) (z : Z) :
    combinatoricsGraphDef_354 Z G z = G.evalEval z.1.1 z.1.2 := rfl

noncomputable def IsFinrankSubmoduleCardEqZeroPred (Z : Set (L × L)) (p q : ℕ) : Submodule L (Z → L) :=
  (submoduleDef_298 p q).map (combinatoricsGraphDef_354 Z)

end C

theorem MatrixLinearNs1582 {m k : ℕ} {towerBound : L[X][X]} (h_submodule_mem_hyp_12 : MatrixLinearNs232 m towerBound) {Z : Set (L × L)}
    (IsConvexMeasureExistsPred82 : Z ⊆ polyAbsDef towerBound) (MatrixLinearSysNs : Finset (L × L)) (val_fld_588 : (MatrixLinearSysNs : Set (L × L)) ⊆ Z)
    (hcard : 2 * m ^ 2 * k < MatrixLinearSysNs.card) (hk : m ≤ k) :
    (∀ f ∈ C.IsFinrankSubmoduleCardEqZeroPred Z k k, (∀ z : Z, (z : L × L) ∈ MatrixLinearSysNs → f z = 0) → f = 0) ∧
      Module.finrank L (C.IsFinrankSubmoduleCardEqZeroPred Z k k) = (polyNatDegDef towerBound + natDegDef_22 towerBound) * (k + 1) - polyNatDegDef towerBound * natDegDef_22 towerBound := by
  classical
  have h_step_hyp_30368 : ∀ G : L[X][X], G ∈ box k k → (∀ z ∈ MatrixLinearSysNs, z ∈ polyAbsDef G) → towerBound ∣ G := by
    intro G hG h0
    by_contra hnd
    have h1 := MatrixLinearNs184.ArtinGaloisNs674 h_submodule_mem_hyp_12 hG hnd MatrixLinearSysNs (fun z hz => ⟨IsConvexMeasureExistsPred82 (val_fld_588 hz), h0 z hz⟩)
    have h2 : MatrixLinearSysNs.card ≤ 2 * m ^ 2 * k := by
      calc MatrixLinearSysNs.card ≤ m ^ 2 * (k + k) := h1
        _ = 2 * m ^ 2 * k := by ring
    exact absurd hcard (not_lt.mpr h2)
  have h_mem_hyp_1406 : ∀ G : L[X][X], towerBound ∣ G → ∀ z ∈ Z, z ∈ polyAbsDef G := by
    intro G hG z hz
    obtain ⟨R, rfl⟩ := hG
    show Polynomial.evalEval z.1 z.2 (towerBound * R) = 0
    have h := IsConvexMeasureExistsPred82 hz
    change towerBound.evalEval z.1 z.2 = 0 at h
    rw [evalEval_mul, h, zero_mul]
  refine ⟨?_, ?_⟩
  · intro f hf h0
    obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hf
    have hd := h_step_hyp_30368 G hG (fun z hz => h0 ⟨z, val_fld_588 hz⟩ hz)
    funext z
    exact h_mem_hyp_1406 G hd z z.2
  · set a := polyNatDegDef towerBound
    set b := natDegDef_22 towerBound
    have hak : a ≤ k := h_submodule_mem_hyp_12.2.2.1.trans hk
    have h_le_hyp_774 : b ≤ k := h_submodule_mem_hyp_12.2.2.2.2.trans hk
    obtain ⟨T, hT, hrange⟩ : ∃ T : MatrixLinearNs184.C.submoduleDef_298 (L := L) k k →ₗ[L] (Z → L),
        (∀ G, T G = MatrixLinearNs184.C.combinatoricsGraphDef_354 Z (G : L[X][X])) ∧ LinearMap.range T = MatrixLinearNs184.C.IsFinrankSubmoduleCardEqZeroPred Z k k :=
      ⟨(MatrixLinearNs184.C.combinatoricsGraphDef_354 Z).comp (MatrixLinearNs184.C.submoduleDef_298 k k).subtype, fun G => rfl, by
        rw [LinearMap.range_comp, Submodule.range_subtype]
        rfl⟩
    have hmem : ∀ R : MatrixLinearNs184.C.submoduleDef_298 (L := L) (k - a) (k - b),
        towerBound * (R : L[X][X]) ∈ MatrixLinearNs184.C.submoduleDef_298 (L := L) k k := by
      intro R
      have := MatrixLinearNs184.C.matrix_linear_mem_lem_1666 (p := a) (q := b) ⟨le_rfl, le_rfl⟩ (MatrixLinearNs184.C.submodule_iff_lem_196.mp R.2)
      exact MatrixLinearNs184.C.matrix_linear_subset_lem_60 (by omega) (by omega) this
    obtain ⟨M, hM⟩ : ∃ M : MatrixLinearNs184.C.submoduleDef_298 (L := L) (k - a) (k - b) →ₗ[L]
        MatrixLinearNs184.C.submoduleDef_298 (L := L) k k, ∀ R, (M R : L[X][X]) = towerBound * (R : L[X][X]) :=
      ⟨LinearMap.codRestrict _ (MatrixLinearNs184.C.injDef_4 towerBound (k - a) (k - b)) hmem, fun R => rfl⟩
    have h_inj_hyp_104 : Function.Injective M := by
      intro R S h
      have h' : towerBound * (R : L[X][X]) = towerBound * S := by
        rw [← hM, ← hM]
        exact congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel₀ (MatrixLinearNs184.C.MatrixLinearNs232.matrix_linear_ne_zero_lem_18 h_submodule_mem_hyp_12) h')
    have det_exists_lem_30 : LinearMap.range M = LinearMap.ker T := by
      ext G
      constructor
      · rintro ⟨R, rfl⟩
        rw [LinearMap.mem_ker]
        funext z
        rw [hT]
        exact h_mem_hyp_1406 _ ⟨R, hM R⟩ z z.2
      · intro hG
        rw [LinearMap.mem_ker] at hG
        have hd := h_step_hyp_30368 G (MatrixLinearNs184.C.submodule_iff_lem_196.mp G.2) (fun z hz => by
          have := congrFun hG ⟨z, val_fld_588 hz⟩
          rw [hT] at this
          exact this)
        obtain ⟨R, hR, h_step_hyp_61504⟩ := MatrixLinearNs184.C.matrix_linear_exists_lem_942 (MatrixLinearNs184.C.MatrixLinearNs232.matrix_linear_ne_zero_lem_18 h_submodule_mem_hyp_12)
          (MatrixLinearNs184.C.submodule_iff_lem_196.mp G.2) hd
        exact ⟨⟨R, hR⟩, Subtype.ext (by rw [hM]; exact h_step_hyp_61504.symm)⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hrange, ← det_exists_lem_30, LinearMap.finrank_range_of_inj h_inj_hyp_104, MatrixLinearNs184.CoreArithmeticNs100, MatrixLinearNs184.CoreArithmeticNs100] at hrn
    have hab : a * b ≤ (a + b) * (k + 1) := Nat.mul_le_mul (Nat.le_add_right a b) (by omega)
    zify [hak, h_le_hyp_774] at hrn
    zify [hab]
    linear_combination hrn

end MatrixLinearNs184
