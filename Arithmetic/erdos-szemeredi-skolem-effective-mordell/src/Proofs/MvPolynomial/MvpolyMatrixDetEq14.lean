module
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Smooth.Local

@[expose] public section

open MvPolynomial

namespace AuxNs5190

variable {A V : Type*} [CommRing A] [Fintype V] [DecidableEq V]

private theorem mvpoly_sum_eq_of_ideal_lem {T : Type*} [CommRing T] (f g : MvPolynomial V A →+* T)
    (K : Ideal T) (hK : ∀ x ∈ K, ∀ y ∈ K, x * y = 0) (hC : ∀ a, f (C a) = g (C a))
    (hX : ∀ v, f (X v) - g (X v) ∈ K) (G : MvPolynomial V A) :
    f G - g G = ∑ v, g (pderiv v G) * (f (X v) - g (X v)) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add p r hp hr =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, ← hp, ← hr]
    ring
  | mul_X p w hp =>
    have h_step_48447 : f p - g p ∈ K := hp ▸ Ideal.sum_mem _ fun v _ ↦ K.mul_mem_left _ (hX v)
    have key : ∑ v, g (pderiv v (p * X w)) * (f (X v) - g (X v)) =
        g (X w) * ∑ v, g (pderiv v p) * (f (X v) - g (X v)) + g p * (f (X w) - g (X w)) := by
      simp only [pderiv_mul, pderiv_X, map_add, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun v _ ↦ by ring
      · simp [Pi.single_apply]
    rw [key, ← hp, map_mul, map_mul]
    linear_combination hK _ h_step_48447 _ (hX w)

theorem ideal_mem_of_mvpoly_matrix_lem [IsNoetherianRing A]
    (I : Ideal (MvPolynomial V A)) (b : Finset V) (t : MvPolynomial V A)
    (h : (aeval (fun v : {v // v ∉ b} ↦
      algebraMap (MvPolynomial V A ⧸ I) (Localization.Away (Ideal.Quotient.mk I t))
        (Ideal.Quotient.mk I (X v))) :
      MvPolynomial {v // v ∉ b} A →ₐ[A] Localization.Away (Ideal.Quotient.mk I t)).toRingHom.Etale)
    (q : Ideal (MvPolynomial V A)) [q.IsPrime] (hq : I ≤ q) (ht : t ∉ q)
    (eqn : b → MvPolynomial V A) (h_step_32307 : ∀ i, eqn i ∈ I)
    (aux_sym_6395 : (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det ∉ q) :
    ∃ u ∉ q, ∀ G ∈ I, u * G ∈ Ideal.span (Set.range eqn) := by
  set J := Ideal.span (Set.range eqn) with aux_sym_5952
  set φ := (aeval (fun v : {v // v ∉ b} ↦
      algebraMap (MvPolynomial V A ⧸ I) (Localization.Away (Ideal.Quotient.mk I t))
        (Ideal.Quotient.mk I (X v))) :
      MvPolynomial {v // v ∉ b} A →ₐ[A] Localization.Away (Ideal.Quotient.mk I t)).toRingHom
    with hφ
  let R := Localization.AtPrime q
  let L : Ideal (MvPolynomial V A) := J ⊔ I ^ 2
  let T := R ⧸ L.map (algebraMap _ R)
  let aux_sym_3610 : MvPolynomial V A →+* T := (Ideal.Quotient.mk _).comp (algebraMap _ R)
  let K : Ideal T := (I.map (algebraMap _ R)).map (Ideal.Quotient.mk _)
  have h_step_48209 : K * K = ⊥ := by
    rw [← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, ← Ideal.map_mul]
    exact Ideal.map_mono (le_sup_of_le_right (pow_two I).ge)
  have hK : ∀ x ∈ K, ∀ y ∈ K, x * y = 0 := fun x hx y hy ↦ by
    simpa [h_step_48209] using Ideal.mul_mem_mul hx hy
  have h_step_25603 : IsNilpotent K := ⟨2, by rw [pow_two, h_step_48209]; rfl⟩
  have hfI : ∀ x ∈ I, aux_sym_3610 x ∈ K := fun x hx ↦ Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx)
  have hunit : ∀ x ∉ q, IsUnit (aux_sym_3610 x) := fun x hx ↦
    (IsLocalization.map_units R (⟨x, hx⟩ : q.primeCompl)).map (Ideal.Quotient.mk _)
  let aux_sym_6713 : MvPolynomial V A ⧸ I →+* T ⧸ K :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk K).comp aux_sym_3610)
      fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hfI x hx)
  have hg0 : IsUnit (aux_sym_6713 (Ideal.Quotient.mk I t)) := (hunit t ht).map (Ideal.Quotient.mk K)
  let aux_sym_2037 : Localization.Away (Ideal.Quotient.mk I t) →+* T ⧸ K :=
    IsLocalization.Away.lift (S := Localization.Away (Ideal.Quotient.mk I t)) _ hg0
  let h_step_50479 : MvPolynomial V A →+* Localization.Away (Ideal.Quotient.mk I t) :=
    (algebraMap _ _).comp (Ideal.Quotient.mk I)
  have h_step_41663 : ∀ x, aux_sym_2037 (h_step_50479 x) = Ideal.Quotient.mk K (aux_sym_3610 x) := fun x ↦ by
    simp [aux_sym_2037, h_step_50479, aux_sym_6713, IsLocalization.Away.lift_eq]
  have h_step_36650 : φ = h_step_50479.comp (rename Subtype.val).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun v ↦ ?_
    · simp [hφ, h_step_50479, IsScalarTower.algebraMap_apply A (MvPolynomial V A ⧸ I)
        (Localization.Away (Ideal.Quotient.mk I t))]
      rfl
    · simp [hφ, h_step_50479]
  let _ : Algebra (MvPolynomial {v // v ∉ b} A) (Localization.Away (Ideal.Quotient.mk I t)) :=
    φ.toAlgebra
  have : Algebra.Etale (MvPolynomial {v // v ∉ b} A)
      (Localization.Away (Ideal.Quotient.mk I t)) := h
  let _ : Algebra (MvPolynomial {v // v ∉ b} A) T := (aux_sym_3610.comp (rename Subtype.val).toRingHom).toAlgebra
  let h_step_54973 : Localization.Away (Ideal.Quotient.mk I t) →ₐ[MvPolynomial {v // v ∉ b} A] T ⧸ K :=
    { aux_sym_2037 with
      commutes' := fun p ↦ by
        change aux_sym_2037 (φ p) = Ideal.Quotient.mk K (aux_sym_3610 (rename Subtype.val p))
        rw [h_step_36650]
        exact h_step_41663 _ }
  let σ := Algebra.FormallySmooth.lift K h_step_25603 h_step_54973
  let g₁ : MvPolynomial V A →+* T := σ.toRingHom.comp h_step_50479
  have hdiff : ∀ x, aux_sym_3610 x - g₁ x ∈ K := fun x ↦ by
    rw [← Ideal.Quotient.eq]
    change _ = Ideal.Quotient.mk K (σ (h_step_50479 x))
    rw [Algebra.FormallySmooth.mk_lift]
    exact (h_step_41663 x).symm
  have hP : ∀ p, g₁ (rename Subtype.val p) = aux_sym_3610 (rename Subtype.val p) := fun p ↦ by
    change σ (h_step_50479.comp (rename Subtype.val).toRingHom p) = _
    rw [← h_step_36650]
    exact σ.commutes p
  have h_step_34406 : ∀ x ∈ I, g₁ x = 0 := fun x hx ↦ by
    change σ (algebraMap _ _ (Ideal.Quotient.mk I x)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero, map_zero]
  have h_step_23171 : ∀ i, aux_sym_3610 (eqn i) = 0 := fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_map_of_mem _ (le_sup_left (a := J) (Ideal.subset_span ⟨i, rfl⟩)))
  have h_step_44749 : ∀ a, aux_sym_3610 (C a) = g₁ (C a) := fun a ↦ by
    simpa using (hP (C a)).symm
  have hout : ∀ v ∉ b, aux_sym_3610 (X v) - g₁ (X v) = 0 := fun v aux_sym_6589 ↦ by
    have e := hP (X ⟨v, aux_sym_6589⟩)
    rw [rename_X] at e
    rw [e, sub_self]
  have hmul : Matrix.mulVec ((Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).map g₁)
      (fun j : b ↦ aux_sym_3610 (X (j : V)) - g₁ (X (j : V))) = 0 := by
    funext i
    have e := mvpoly_sum_eq_of_ideal_lem aux_sym_3610 g₁ K hK h_step_44749 (fun v ↦ hdiff _) (eqn i)
    rw [h_step_23171 i, h_step_34406 _ (h_step_32307 i), sub_zero, ← Finset.sum_subset (Finset.subset_univ b)
      fun v _ aux_sym_6589 ↦ by rw [hout v aux_sym_6589, mul_zero], ← Finset.sum_coe_sort b] at e
    simpa [Matrix.mulVec, dotProduct] using e.symm
  have h_step_40818 : IsUnit ((Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).map g₁).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have hn : IsNilpotent (g₁ (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det -
        aux_sym_3610 (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det) :=
      have hm : g₁ (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det -
          aux_sym_3610 (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det ∈ K := by
        rw [← neg_sub]
        exact K.neg_mem (hdiff _)
      ⟨2, by rw [pow_two]; exact hK _ hm _ hm⟩
    simpa using hn.isUnit_add_left_of_commute (hunit _ aux_sym_6395) (Commute.all _ _)
  have aux_sym_6647 := Matrix.eq_zero_of_det_mem_nonZeroDivisors_of_mulVec_eq_zero
    h_step_40818.mem_nonZeroDivisors hmul
  have hfg : aux_sym_3610 = g₁ := by
    refine MvPolynomial.ringHom_ext h_step_44749 fun v ↦ ?_
    by_cases aux_sym_6589 : v ∈ b
    · exact sub_eq_zero.mp (congr_fun aux_sym_6647 ⟨v, aux_sym_6589⟩)
    · exact sub_eq_zero.mp (hout v aux_sym_6589)
  have h_step_23094 : I.map (algebraMap _ R) ≤ J.map (algebraMap _ R) ⊔
      I.map (algebraMap _ R) • I.map (algebraMap _ R) := by
    rw [Ideal.smul_eq_mul, ← Ideal.map_mul, ← Ideal.map_sup, ← pow_two]
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    have : aux_sym_3610 x = 0 := by rw [hfg]; exact h_step_34406 x hx
    exact Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp this)
  have hIJ : I.map (algebraMap _ R) ≤ J.map (algebraMap _ R) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot
      (Ideal.FG.map (IsNoetherian.noetherian I) _) ?_ h_step_23094
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top,
      ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hq
  have hw : ∀ x ∈ I, ∃ w ∈ q.primeCompl, w * x ∈ J := fun x hx ↦ by
    obtain ⟨⟨y, s⟩, aux_sym_3988⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl R).mp
      (hIJ (Ideal.mem_map_of_mem _ hx))
    rw [← map_mul] at aux_sym_3988
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists q.primeCompl R).mp aux_sym_3988
    exact ⟨c * s, q.primeCompl.mul_mem c.2 s.2, by
      rw [show (c : MvPolynomial V A) * s * x = c * (x * s) by ring, hc]
      exact J.mul_mem_left _ y.2⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  choose! w hwq h_step_54908 using fun x (hx : x ∈ s) ↦ hw x (hs ▸ Ideal.subset_span hx)
  refine ⟨∏ x ∈ s, w x, q.primeCompl.prod_mem fun x hx ↦ hwq x hx, fun G hG ↦ ?_⟩
  have hle : I ≤ J.colon {∏ x ∈ s, w x} := by
    rw [← hs, Ideal.span_le]
    intro x hx
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem w hx
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, hc,
      show x * (w x * c) = c * (w x * x) by ring]
    exact J.mul_mem_left _ (h_step_54908 x hx)
  have := Submodule.mem_colon_singleton.mp (hle hG)
  rwa [smul_eq_mul, mul_comm] at this

end AuxNs5190
