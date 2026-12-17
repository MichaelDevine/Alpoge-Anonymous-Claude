import Proofs.General.AuxLemmas912

noncomputable section

open scoped LaurentSeries
open Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs495.AuxNs4495
open AuxNs3968 AuxNs3968.AuxNs204

variable {R : Type} [CommRing R]

private def mvpolyPolyAlgHomDef_17 : MvPolynomial (Fin 2) R →ₐ[R] R[X][X] := MvPolynomial.aeval ![C X, X]

private def mvpolyPolyRingHomDef_12 : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem eq_of_poly_lem_114 (p : R[X][X]) : mvpolyPolyAlgHomDef_17 (mvpolyPolyRingHomDef_12 p) = p := by
  have h : (mvpolyPolyAlgHomDef_17.toRingHom.comp mvpolyPolyRingHomDef_12 : R[X][X] →+* R[X][X]) = RingHom.id _ := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r
      simp [mvpolyPolyRingHomDef_12, mvpolyPolyAlgHomDef_17, Polynomial.algebraMap_apply]
    · simp [mvpolyPolyRingHomDef_12, mvpolyPolyAlgHomDef_17]
    · simp [mvpolyPolyRingHomDef_12, mvpolyPolyAlgHomDef_17]
  exact RingHom.congr_fun h p

private theorem mvpoly_eq_lem_89 (G : MvPolynomial (Fin 2) R) :
    mvpolyPolyAlgHomDef_17 (MvPolynomial.pderiv 1 G) = derivative (mvpolyPolyAlgHomDef_17 G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [mvpolyPolyAlgHomDef_17, Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, derivative_mul, hp]
    fin_cases n <;> simp [mvpolyPolyAlgHomDef_17, MvPolynomial.pderiv_X] <;> ring

private theorem mvpoly_ring_hom_eq_lem_14 {T : Type} [CommRing T] [Algebra R T] (y z : T) (G : MvPolynomial (Fin 2) R) :
    eval₂ (eval₂RingHom (algebraMap R T) y) z (mvpolyPolyAlgHomDef_17 G) = MvPolynomial.aeval ![y, z] G := by
  have h : ((eval₂RingHom (eval₂RingHom (algebraMap R T) y) z).comp mvpolyPolyAlgHomDef_17.toRingHom :
      MvPolynomial (Fin 2) R →+* T) = (MvPolynomial.aeval ![y, z]).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [mvpolyPolyAlgHomDef_17, Polynomial.algebraMap_apply]
    · fin_cases i <;> simp [mvpolyPolyAlgHomDef_17]
  exact RingHom.congr_fun h G

private theorem mvpoly_ring_hom_eq_of_poly_lem {T : Type} [CommRing T] [Algebra R T] (y z : T) (p : R[X][X]) :
    MvPolynomial.aeval ![y, z] (mvpolyPolyRingHomDef_12 p) = eval₂ (eval₂RingHom (algebraMap R T) y) z p := by
  have h : ((MvPolynomial.aeval ![y, z]).toRingHom.comp mvpolyPolyRingHomDef_12 : R[X][X] →+* T) =
      eval₂RingHom (eval₂RingHom (algebraMap R T) y) z := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r
      simp [mvpolyPolyRingHomDef_12]
    · simp [mvpolyPolyRingHomDef_12]
    · simp [mvpolyPolyRingHomDef_12]
  exact RingHom.congr_fun h p

private theorem mvpoly_eq_lem_226 (m : Fin 2 →₀ ℕ) (c : R) :
    mvpolyPolyAlgHomDef_17 (MvPolynomial.monomial m c) = C (C c * X ^ (m 0)) * X ^ (m 1) := by
  simp only [mvpolyPolyAlgHomDef_17, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_apply, C_mul, C_pow,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

private theorem poly_of_mvpoly_laurent_lem_2 {a b : ℕ} (ha : 0 < a) {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (hF : auxDef_10224 a b y z F) : (mvpolyPolyAlgHomDef_17 F).Monic := by
  classical
  obtain ⟨G, hG⟩ : ∃ G, G = F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b := ⟨_, rfl⟩
  have hFG : F = MvPolynomial.X 1 ^ a + (G - MvPolynomial.X 0 ^ b) := by rw [hG]; ring
  have aux_sym_8921 : (mvpolyPolyAlgHomDef_17 G).degree < a := by
    rw [G.as_sum, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_)
    intro m hm
    have hw := hF.2 m (hG ▸ hm)
    have hm1 : m 1 < a := by
      by_contra h
      push Not at h
      have : a * b ≤ m 1 * b := Nat.mul_le_mul_right _ h
      omega
    rw [mvpoly_eq_lem_226]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast hm1)
  have h_step_54353 : (mvpolyPolyAlgHomDef_17 (MvPolynomial.X 0 ^ b : MvPolynomial (Fin 2) R)).degree < a := by
    have : mvpolyPolyAlgHomDef_17 (MvPolynomial.X 0 ^ b : MvPolynomial (Fin 2) R) = C (X ^ b) := by simp [mvpolyPolyAlgHomDef_17, C_pow]
    rw [this]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast ha)
  have hX1 : mvpolyPolyAlgHomDef_17 (MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) R) = X ^ a := by
    simp [mvpolyPolyAlgHomDef_17]
  rw [hFG, map_add, map_sub, hX1]
  exact monic_X_pow_add (lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt aux_sym_8921 h_step_54353))

private theorem aux_lem_6058 (T : Type) [CommRing T] [Algebra R T] [Subsingleton T] :
    Algebra.Smooth R T := by
  rw [← RingHom.smooth_algebraMap]
  let ψ : Localization.Away (0 : R) →+* T :=
    IsLocalization.Away.lift (0 : R) (g := algebraMap R T) (isUnit_of_subsingleton _)
  have hψ : Function.Bijective ψ := by
    have : Subsingleton (Localization.Away (0 : R)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0 : R)) ⟨1, pow_one _⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun t => ⟨0, Subsingleton.elim _ _⟩⟩
  have h : algebraMap R T = ψ.comp (algebraMap R (Localization.Away (0 : R))) :=
    RingHom.ext fun _ => Subsingleton.elim _ _
  rw [h]
  exact (RingHom.Smooth.holdsForLocalizationAway _ (0 : R)).comp (RingHom.Smooth.of_bijective hψ)

set_option maxHeartbeats 800000 in
theorem mvpoly_localization_of_laurent_lem_2 (hS : AuxNs347) [IsDomain R] {g : ℕ} {D : AuxStruct209 R g} {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) {y z : R⸨X⸩} (hy : y ∈ D.ring) (hz : z ∈ D.ring) (h_step_50446 : AuxNs2916 a y)
    (h_step_9658 : AuxNs2916 b z) {F : MvPolynomial (Fin 2) R} (hF : auxDef_10224 a b y z F)
    (h_step_28198 : ∀ x ∈ D.ring, MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F) * x ∈
      Algebra.adjoin R ({y, z} : Set R⸨X⸩)) :
    Algebra.Smooth R (Localization.Away
      (MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] (MvPolynomial.pderiv 1 F))) := by
  classical
  set P : D.ring := MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] (MvPolynomial.pderiv 1 F) with h_step_45036
  have hcoe : ∀ G : MvPolynomial (Fin 2) R,
      ((MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] G : D.ring) : R⸨X⸩) = MvPolynomial.aeval ![y, z] G := by
    intro G
    have aux_sym_6589 : (fun i => D.ring.val (![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    change D.ring.val _ = _
    rw [MvPolynomial.comp_aeval_apply, aux_sym_6589]
  by_cases hP0 : P = 0
  · have : Subsingleton (Localization.Away P) :=
      IsLocalization.subsingleton (M := Submonoid.powers P) ⟨1, by simp [hP0]⟩
    exact aux_lem_6058 _
  set T := Localization.Away P
  set aux_sym_10145 : T := algebraMap D.ring T ⟨y, hy⟩
  set aux_sym_4812 : T := algebraMap D.ring T ⟨z, hz⟩
  let _ : Algebra R[X] T := (eval₂RingHom (algebraMap R T) aux_sym_10145).toAlgebra
  have hST : algebraMap R[X] T = eval₂RingHom (algebraMap R T) aux_sym_10145 := rfl
  have : IsScalarTower R R[X] T := IsScalarTower.of_algebraMap_eq fun r => by
    rw [hST, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coe_eval₂RingHom, eval₂_C]
  let ev : R[X][X] →+* D.ring := eval₂RingHom (eval₂RingHom (algebraMap R D.ring) ⟨y, hy⟩) ⟨z, hz⟩
  have hcomp : (algebraMap D.ring T).comp (eval₂RingHom (algebraMap R D.ring) ⟨y, hy⟩) = algebraMap R[X] T := by
    refine Polynomial.ringHom_ext' ?_ ?_
    · ext r
      simp [hST, ← IsScalarTower.algebraMap_apply]
    · simp [hST, aux_sym_10145]
  have key : ∀ p : R[X][X], aeval aux_sym_4812 p = algebraMap D.ring T (ev p) := by
    intro p
    rw [aeval_def, ← hcomp]
    exact (Polynomial.hom_eval₂ p _ _ _).symm
  have aux_sym_398 : ∀ G : MvPolynomial (Fin 2) R, ev (mvpolyPolyAlgHomDef_17 G) = MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] G :=
    fun G => mvpoly_ring_hom_eq_lem_14 _ _ G
  let aux_sym_5514 : StandardEtalePair R[X] :=
    { f := mvpolyPolyAlgHomDef_17 F, monic_f := poly_of_mvpoly_laurent_lem_2 ha hF, g := derivative (mvpolyPolyAlgHomDef_17 F), cond := ⟨1, 0, 1, by ring⟩ }
  have h_step_12339 : aeval aux_sym_4812 aux_sym_5514.g = algebraMap D.ring T P := by
    change aeval aux_sym_4812 (derivative (mvpolyPolyAlgHomDef_17 F)) = _
    rw [key, ← mvpoly_eq_lem_89, aux_sym_398]
  have aux_sym_5060 : aux_sym_5514.HasMap aux_sym_4812 := by
    refine ⟨?_, ?_⟩
    · change aeval aux_sym_4812 (mvpolyPolyAlgHomDef_17 F) = 0
      rw [key, aux_sym_398]
      have h0 : MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] F = 0 := Subtype.ext (by rw [hcoe]; exact hF.1)
      rw [h0, map_zero]
    · rw [h_step_12339]
      exact IsLocalization.Away.algebraMap_isUnit P
  let φ := aux_sym_5514.lift aux_sym_4812 aux_sym_5060
  have h_step_33376 : Function.Injective (algebraMap D.ring T) :=
    IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors hP0)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let aux_sym_7730 : StandardEtalePresentation R[X] aux_sym_5514.Ring :=
      { P := aux_sym_5514, x := aux_sym_5514.X, hasMap := aux_sym_5514.hasMap_X, lift_bijective := by
          rw [aux_sym_5514.lift_X_left]
          exact Function.bijective_id }
    obtain ⟨p, n, hpn⟩ := aux_sym_7730.exists_mul_aeval_x_g_pow_eq_aeval_x w
    have h1 : aeval aux_sym_4812 p = 0 := by
      have := congrArg φ hpn
      rw [map_mul, hw, zero_mul, ← Polynomial.aeval_algHom_apply] at this
      have hx : φ aux_sym_7730.x = aux_sym_4812 := aux_sym_5514.lift_X aux_sym_4812 aux_sym_5060
      rw [hx] at this
      exact this.symm
    rw [key] at h1
    have h2 : ev p = 0 := h_step_33376 (by rw [h1, map_zero])
    have h3 : MvPolynomial.aeval ![y, z] (mvpolyPolyRingHomDef_12 p) = 0 := by
      rw [← hcoe, mvpoly_ring_hom_eq_of_poly_lem]
      exact congrArg Subtype.val h2
    have h4 : mvpolyPolyAlgHomDef_17 F ∣ p := by
      have := (hS.relation R a b y z ha hb hab h_step_50446 h_step_9658).2.2.1 F (mvpolyPolyRingHomDef_12 p) hF h3
      simpa [eq_of_poly_lem_114] using map_dvd mvpolyPolyAlgHomDef_17 this
    obtain ⟨c, rfl⟩ := h4
    have h5 : aeval aux_sym_5514.X (mvpolyPolyAlgHomDef_17 F * c) = 0 := by
      rw [map_mul]
      have : aeval aux_sym_5514.X aux_sym_5514.f = 0 := aux_sym_5514.hasMap_X.1
      rw [show aux_sym_5514.f = mvpolyPolyAlgHomDef_17 F from rfl] at this
      rw [this, zero_mul]
    have aux_sym_10106 : w * aeval aux_sym_5514.X aux_sym_5514.g ^ n = 0 := by rw [show aux_sym_7730.g = aux_sym_5514.g from rfl, show aux_sym_7730.x = aux_sym_5514.X from rfl] at hpn; rw [hpn, h5]
    exact ((aux_sym_5514.hasMap_X.2.pow n).mul_left_eq_zero).1 aux_sym_10106
  have hsurj : Function.Surjective φ := by
    have hAB : Algebra.adjoin R ({y, z} : Set R⸨X⸩) ≤ D.ring :=
      Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hy, Set.singleton_subset_iff.2 hz⟩)
    have hA : ∀ c (hc : c ∈ Algebra.adjoin R ({y, z} : Set R⸨X⸩)),
        algebraMap D.ring T ⟨c, hAB hc⟩ ∈ φ.range := by
      intro c hc
      induction hc using Algebra.adjoin_induction with
      | mem c hc =>
        rcases hc with rfl | rfl
        · exact ⟨algebraMap R[X] aux_sym_5514.Ring X, (φ.commutes X).trans (by rw [hST, coe_eval₂RingHom, eval₂_X])⟩
        · exact ⟨aux_sym_5514.X, aux_sym_5514.lift_X aux_sym_4812 aux_sym_5060⟩
      | algebraMap r =>
        refine ⟨algebraMap R[X] aux_sym_5514.Ring (C r), (φ.commutes (C r)).trans ?_⟩
        rw [hST, coe_eval₂RingHom, eval₂_C, IsScalarTower.algebraMap_apply R D.ring T]
        rfl
      | add c d hc hd h_step_33523 h_step_5647 =>
        have : (⟨c + d, hAB (add_mem hc hd)⟩ : D.ring) = ⟨c, hAB hc⟩ + ⟨d, hAB hd⟩ := rfl
        rw [this, map_add]
        exact add_mem h_step_33523 h_step_5647
      | mul c d hc hd h_step_33523 h_step_5647 =>
        have : (⟨c * d, hAB (mul_mem hc hd)⟩ : D.ring) = ⟨c, hAB hc⟩ * ⟨d, hAB hd⟩ := rfl
        rw [this, map_mul]
        exact mul_mem h_step_33523 h_step_5647
    obtain ⟨L, hL⟩ : ∃ L, algebraMap D.ring T P * L = 1 ∧ L ∈ φ.range := by
      refine ⟨φ ↑aux_sym_5514.hasMap_X.2.unit⁻¹, ?_, ⟨_, rfl⟩⟩
      rw [← h_step_12339]
      have hx : φ aux_sym_5514.X = aux_sym_4812 := aux_sym_5514.lift_X aux_sym_4812 aux_sym_5060
      rw [← hx, Polynomial.aeval_algHom_apply, ← map_mul, IsUnit.mul_val_inv, map_one]
    have hb' : ∀ x : D.ring, algebraMap D.ring T x ∈ φ.range := by
      intro x
      have hx := h_step_28198 x x.2
      have hPx : (⟨_, hAB hx⟩ : D.ring) = P * x :=
        Subtype.ext (by rw [Subalgebra.coe_mul, h_step_45036, hcoe])
      have h1 := hA _ hx
      rw [hPx] at h1
      have : algebraMap D.ring T x = algebraMap D.ring T (P * x) * L := by
        rw [map_mul, mul_comm (algebraMap D.ring T P), mul_assoc, hL.1, mul_one]
      rw [this]
      exact mul_mem h1 hL.2
    intro t
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers P) t
    obtain ⟨n, hn⟩ := s.2
    have : IsLocalization.mk' T x s = algebraMap D.ring T x * L ^ n := by
      rw [IsLocalization.mk'_eq_iff_eq_mul, ← hn, mul_assoc, map_pow, ← mul_pow, mul_comm L, hL.1, one_pow,
        mul_one]
    change ∃ a, φ a = IsLocalization.mk' T x s
    rw [this]
    exact mul_mem (hb' x) (pow_mem hL.2 n)
  have e : aux_sym_5514.Ring ≃ₐ[R[X]] T := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have : Algebra.Smooth R[X] T := Algebra.Smooth.of_equiv e
  have : Algebra.Smooth R R[X] := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv R Unit)
  exact Algebra.Smooth.comp R R[X] T

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs495.AuxNs4495
