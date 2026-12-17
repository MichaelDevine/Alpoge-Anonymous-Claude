import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.MvPolynomial.MvpolyPolyIdeal13
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly24
import Proofs.MvPolynomial.MvpolyPolyIdeal3
import Proofs.General.AuxLemmas501
import Proofs.Derivation.DerivationMvpolyMatrix46
import Proofs.MvPolynomial.MvpolyLinIndepIdeal
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly49

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.AuxNs5951.MvpolyPolyNs16

open MvPolynomial

noncomputable section

theorem mvpoly_le_of_ideal_lem {K : Type} [Field K] {σ : Type} [Finite σ] (p : Ideal (MvPolynomial σ K))
    (hp : p.IsPrime) (hdim : ringKrullDim (MvPolynomial σ K ⧸ p) ≤ 1) :
    Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1 := by
  have := hp
  have : IsDomain (MvPolynomial σ K ⧸ p) := Ideal.Quotient.isDomain p
  have : Ring.KrullDimLE 1 (MvPolynomial σ K ⧸ p) :=
    Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K (MvPolynomial σ K ⧸ p)
  let _ : Algebra (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := g.toRingHom.toAlgebra
  letI : SMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := Algebra.toSMul
  have : IsScalarTower K (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    ⟨fun x => hint x⟩
  have : FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hs : s ≤ 1 := by
    by_contra hs
    push Not at hs
    let i0 : Fin s := ⟨0, by omega⟩
    let aux_sym_7635 : Fin s := ⟨1, hs⟩
    have aux_sym_3145 : aux_sym_7635 ≠ i0 := by simp [i0, aux_sym_7635, Fin.ext_iff]
    let h_step_7997 : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K := aeval (Function.update X i0 0)
    let h_step_48764 : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K :=
      aeval (Function.update (Function.update X i0 0) aux_sym_7635 0)
    have hcomp : h_step_48764 = h_step_48764.comp h_step_7997 := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = i0
      · subst hj
        simp [h_step_7997, h_step_48764, Function.update_apply]
      · simp [h_step_7997, h_step_48764, Function.update_apply, hj]
    have hle : RingHom.ker h_step_7997 ≤ RingHom.ker h_step_48764 := by
      intro f hf
      rw [RingHom.mem_ker] at hf ⊢
      rw [hcomp, AlgHom.comp_apply, hf, map_zero]
    have aux_sym_8036 : RingHom.ker h_step_7997 ≠ RingHom.ker h_step_48764 := by
      intro h
      have h2 : X aux_sym_7635 ∈ RingHom.ker h_step_48764 := by
        rw [RingHom.mem_ker]
        simp [h_step_48764]
      rw [← h, RingHom.mem_ker] at h2
      simp [h_step_7997, aux_sym_3145] at h2
    have hbot : RingHom.ker h_step_7997 ≠ ⊥ := by
      intro h
      have h1 : X i0 ∈ RingHom.ker h_step_7997 := by
        rw [RingHom.mem_ker]
        simp [h_step_7997]
      rw [h, Ideal.mem_bot] at h1
      exact X_ne_zero i0 h1
    have := RingHom.ker_isPrime h_step_7997
    have hc0 : (⊥ : Ideal (MvPolynomial σ K ⧸ p)).under (MvPolynomial (Fin s) K) = ⊥ := by
      rw [Ideal.under_def]; exact Ideal.comap_bot_of_injective _ hinj
    obtain ⟨Q, -, hQ, aux_sym_9943⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker h_step_7997)
      (⊥ : Ideal (MvPolynomial σ K ⧸ p)) (by rw [hc0]; exact bot_le)
    have h_step_42869 : Q ≠ ⊥ := by
      intro h
      rw [h, hc0] at aux_sym_9943
      exact hbot aux_sym_9943.symm
    have := hQ.isMaximal_of_ne_bot h_step_42869
    have hm := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := MvPolynomial (Fin s) K) Q
    rw [aux_sym_9943] at hm
    exact aux_sym_8036 (hm.eq_of_le (RingHom.ker_isPrime h_step_48764).ne_top hle)
  have aux_sym_6778 := trdeg_add_eq K (MvPolynomial (Fin s) K) (A := MvPolynomial σ K ⧸ p)
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] at aux_sym_6778
  rw [← aux_sym_6778]
  simp only [Cardinal.mk_fin, Cardinal.lift_id]
  exact_mod_cast hs

theorem poly_ring_hom_lem_5 {K R : Type} [Field K] [CommRing R] [Algebra K R] (a y : R)
    (H : Polynomial (Polynomial K)) :
    Polynomial.aevalTower (Polynomial.aeval (R := K) a) y H =
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K R) a) y := by
  have h : ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) =
      Polynomial.eval₂RingHom (algebraMap K R) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  show H.eval₂ ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) y = _
  rw [h]

theorem mvpoly_poly_ne_zero_of_ideal_lem_2 {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K))
    (aux_sym_6778 : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K) :
    ∃ H : Polynomial (Polynomial K), H ≠ 0 ∧
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  by_contra hcon
  push Not at hcon
  let ψ := (Ideal.Quotient.mkₐ K p).comp
    (Polynomial.aevalTower (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F)
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra aux_sym_8036
    apply hcon P aux_sym_8036
    have h : Ideal.Quotient.mk p (Polynomial.aevalTower
        (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F P) = 0 := hP
    rw [← poly_ring_hom_lem_5]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  have h2 := trdeg_le_of_injective ψ hinj
  rw [aux_sym_1422.E.AuxNs6361.poly_eq_lem_117] at h2
  have h3 := h2.trans aux_sym_6778
  norm_num at h3

theorem poly_eval_ne_zero_of_ideal_lem {K R : Type} [Field K] [CommRing R] (p : Ideal R) (hp : p.IsPrime)
    (φ : Polynomial K →+* R) (F : R) (hF : F ∉ p) :
    ∀ (d : ℕ) (H : Polynomial (Polynomial K)), H.natDegree = d → H ≠ 0 → H.eval₂ φ F ∈ p →
      ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧ φ w + F * G.eval₂ φ F ∈ p := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro H hd hH hmem
    have hsplit : H.eval₂ φ F = F * H.divX.eval₂ φ F + φ (H.coeff 0) := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add H]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
    by_cases h0 : H.coeff 0 = 0
    · have aux_sym_2075 : H.divX ≠ 0 := by
        intro h
        rw [Polynomial.divX_eq_zero_iff, h0, map_zero] at h
        exact hH h
      have h_step_25680 : H.divX.eval₂ φ F ∈ p := by
        rw [hsplit, h0, map_zero, add_zero] at hmem
        exact (hp.mem_or_mem hmem).resolve_left hF
      have aux_sym_8921 : H.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hd]
        have hpos : 0 < H.natDegree := by
          by_contra hz
          push Not at hz
          have hc := Polynomial.eq_C_of_natDegree_eq_zero (p := H) (by omega)
          rw [h0, map_zero] at hc
          exact hH hc
        omega
      exact ih _ aux_sym_8921 H.divX rfl aux_sym_2075 h_step_25680
    · refine ⟨H.coeff 0, H.divX, h0, ?_⟩
      rw [hsplit] at hmem
      rwa [add_comm] at hmem

theorem mvpoly_poly_ne_zero_of_ideal_lem {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K)) (hp : p.IsPrime)
    (aux_sym_6778 : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K)
    (hF : F ∉ p) :
    ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧
      Polynomial.aeval (X v : MvPolynomial σ K) w +
        F * G.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  obtain ⟨H, hH, hmem⟩ := mvpoly_poly_ne_zero_of_ideal_lem_2 p aux_sym_6778 v F
  obtain ⟨w, G, hw, hG⟩ := poly_eval_ne_zero_of_ideal_lem p hp _ F hF _ H rfl hH hmem
  refine ⟨w, G, hw, ?_⟩
  rw [Polynomial.aeval_def]
  exact hG

theorem poly_ring_hom_lem_2 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (P : Polynomial (Polynomial K)) (a y : S) :
    Polynomial.evalEval a y (P.map (Polynomial.mapRingHom (algebraMap K S))) =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) a) y := by
  have hc : (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (algebraMap K S)) =
      Polynomial.eval₂RingHom (algebraMap K S) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  unfold Polynomial.evalEval
  rw [Polynomial.eval_map]
  have h2 := Polynomial.hom_eval₂ P (Polynomial.mapRingHom (algebraMap K S))
    (Polynomial.evalRingHom a) (Polynomial.C y)
  rw [Polynomial.coe_evalRingHom] at h2
  rw [h2, hc]
  simp

theorem aux_lem_32293 : aux_sym_2662.AuxNs5951.aux_sym_9258 := by
  intro n k p hp v _ F hF
  have aux_sym_6778 := mvpoly_le_of_ideal_lem p hp.1 hp.2.1.le
  obtain ⟨w, G, hw, hG⟩ := mvpoly_poly_ne_zero_of_ideal_lem p hp.1 aux_sym_6778 v F hF
  refine ⟨w, -G, hw, ?_⟩
  rw [poly_ring_hom_lem_2, Polynomial.eval₂_neg, mul_neg, sub_neg_eq_add]
  exact hG

theorem mvpoly_poly_lem_66 {K S : Type} [Field K] [CommRing S] [Algebra K S] {σ : Type}
    (P : σ → S) (v : σ) (w : Polynomial K) (F : MvPolynomial σ K) (G : Polynomial (Polynomial K)) :
    MvPolynomial.aeval P (Polynomial.aeval (X v : MvPolynomial σ K) w -
        F * Polynomial.evalEval (X v) F
          (G.map (Polynomial.mapRingHom (algebraMap K (MvPolynomial σ K))))) =
      Polynomial.aeval (P v) w - MvPolynomial.aeval P F *
        G.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) (P v)) (MvPolynomial.aeval P F) := by
  rw [map_sub, map_mul, poly_ring_hom_lem_2, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  congr 2
  have h2 := Polynomial.hom_eval₂ G (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v))
    ((MvPolynomial.aeval P : MvPolynomial σ K →ₐ[K] S) : MvPolynomial σ K →+* S) F
  simp only [RingHom.coe_coe] at h2
  rw [h2]
  congr 1
  apply Polynomial.ringHom_ext
  · intro b
    simp
  · simp

theorem aux_lem_20816 (h_step_20556 : aux_sym_9258) {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) (hp : mvpolyIdealDef_13 p) (F : mvpolyDef_295 n k)
    (hF : F ∉ p) (v : Fin n ⊕ Fin k) : ∃ w : Polynomial aux_sym_1422.aux_sym_4014, w ≠ 0 ∧
      ∀ P ∈ AuxNs2107 p, MvPolynomial.aeval P F = 0 → Polynomial.aeval (P v) w = 0 := by
  by_cases aux_sym_6589 : v ∈ aux_sym_1629 p
  · obtain ⟨w, G, hw, hG⟩ := h_step_20556 n k p hp v aux_sym_6589 F hF
    refine ⟨w, hw, fun P hP h_step_50015 => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ hG
    rw [mvpoly_poly_lem_66, h_step_50015, zero_mul, sub_zero] at h
    exact h
  · have hv' : ∃ a : aux_sym_1422.aux_sym_4014, (MvPolynomial.X v - MvPolynomial.C a : mvpolyDef_295 n k) ∈ p := by
      by_contra hc
      push Not at hc
      exact aux_sym_6589 hc
    obtain ⟨a, ha⟩ := hv'
    refine ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, fun P hP _ => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ ha
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact h

theorem poly_complex_eq_zero_lem (w : Polynomial aux_sym_1422.aux_sym_4014) (hw : w ≠ 0) :
    {z : ℂ | Polynomial.aeval z w = 0}.Finite := by
  have hm : w.map (algebraMap aux_sym_1422.aux_sym_4014 ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap aux_sym_1422.aux_sym_4014 ℂ).injective).2 hw
  refine (Polynomial.finite_setOfPred_isRoot hm).subset ?_
  intro z hz
  have hz' : Polynomial.aeval z w = 0 := hz
  show Polynomial.IsRoot _ z
  rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hz'

theorem of_poly_complex_lem_7 (w : Polynomial aux_sym_1422.aux_sym_4014) (hw : w ≠ 0) (z : ℂ)
    (hz : Polynomial.aeval z w = 0) : IsAlgebraic ℚ z := by
  rw [Polynomial.aeval_def] at hz
  obtain ⟨b, hb⟩ := aux_sym_1422.E.AuxNs6361.alg_hom_complex_eq_of_poly_lem_5 w hw z hz
  rw [← hb]
  exact mem_algebraicClosure_iff.1 b.2

theorem aux_lem_9144 (h_step_20556 : aux_sym_9258) : aux_sym_9505 := by
  intro n k p hp F hF
  choose w hw hwP using aux_lem_20816 h_step_20556 p hp F hF
  refine ⟨?_, fun P hP h_step_50015 v => of_poly_complex_lem_7 (w v) (hw v) _ (hwP v P hP h_step_50015)⟩
  refine (Set.Finite.pi (t := fun v => {z : ℂ | Polynomial.aeval z (w v) = 0})
    (fun v => poly_complex_eq_zero_lem (w v) (hw v))).subset ?_
  intro P hP
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  exact fun v => hwP v P hP.1 hP.2

theorem aux_lem_10429 : aux_sym_2662.AuxNs5951.aux_sym_9505 := aux_lem_9144 aux_lem_32293

theorem aux_lem_18465 (h_step_20556 : aux_sym_9258) : idealComplexDef_12 := by
  intro n k p hp hex x
  obtain ⟨i, hi⟩ := hex
  have hi' : ∀ a : aux_sym_1422.aux_sym_4014, (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : mvpolyDef_295 n k) ∉ p := hi
  by_cases hc : ∃ a : aux_sym_1422.aux_sym_4014, algebraMap aux_sym_1422.aux_sym_4014 ℂ a = x i
  · obtain ⟨a, ha⟩ := hc
    refine ((aux_lem_9144 h_step_20556 n k p hp _ (hi' a)).1).subset ?_
    intro P hP
    refine ⟨hP.1, ?_⟩
    have h2 : P (Sum.inl i) = x i := congrFun hP.2 i
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, h2, ha, sub_self]
  · push Not at hc
    have key : ∀ j : Fin k, ∃ q : Polynomial ℂ, q ≠ 0 ∧
        ∀ P ∈ AuxNs2107 p, complexDef_34 P = x → q.eval (P (Sum.inr j)) = 0 := by
      intro j
      obtain ⟨w, G, hw, hG⟩ := h_step_20556 n k p hp _ hi _ (hp.2.2 j)
      let Hp : Polynomial (Polynomial aux_sym_1422.aux_sym_4014) := Polynomial.C w - Polynomial.X * G
      have hHp : Hp ≠ 0 := by
        intro h
        have h0 := congrArg (fun q => q.coeff 0) h
        simp only [Hp, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          sub_zero, Polynomial.coeff_zero] at h0
        exact hw h0
      refine ⟨Hp.map (Polynomial.eval₂RingHom (algebraMap aux_sym_1422.aux_sym_4014 ℂ) (x i)),
        aux_sym_1422.E.AuxNs6361.poly_ring_hom_ne_zero_lem Hp hHp (x i) hc, fun P hP hx => ?_⟩
      have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
      have h := hP' _ hG
      rw [mvpoly_poly_lem_66, MvPolynomial.aeval_X] at h
      have h2 : P (Sum.inl i) = x i := congrFun hx i
      rw [h2] at h
      rw [Polynomial.eval_map]
      simp only [Hp, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact h
    choose q hq h_step_38416 using key
    let t : Fin n ⊕ Fin k → Set ℂ :=
      fun v => Sum.elim (fun j => ({x j} : Set ℂ)) (fun j => {z | (q j).eval z = 0}) v
    refine (Set.Finite.pi (t := t) ?_).subset ?_
    · intro v
      cases v with
      | inl j => exact Set.finite_singleton _
      | inr j =>
        refine (Polynomial.finite_setOfPred_isRoot (hq j)).subset ?_
        intro z hz
        exact hz
    · intro P hP
      simp only [Set.mem_pi, Set.mem_univ, true_implies]
      intro v
      cases v with
      | inl j =>
        show P (Sum.inl j) ∈ ({x j} : Set ℂ)
        exact congrFun hP.2 j
      | inr j => exact h_step_38416 j P hP.1 hP.2

theorem aux_lem_28252 : aux_sym_2662.AuxNs5951.idealComplexDef_12 := aux_lem_18465 aux_lem_32293

theorem alg_hom_complex_eq_of_ideal_lem {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ mvpolyIdealAlgHomDef_4 p) :
    ∃ x ∈ aux_sym_1422.aux_sym_2823 (aux_sym_861 p), ∀ i : Fin n, algebraMap aux_sym_1422.aux_sym_4014 ℂ (x i) = P (Sum.inl i) := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  refine ⟨fun i => Q (Sum.inl i), ?_, fun i => rfl⟩
  intro F hF
  have h := hQ _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.eval_rename] at h
  exact h

theorem aux_lem_11055 : aux_sym_2662.AuxNs5951.idealDef_115 := by
  intro n k p hp
  refine ⟨fun i c hc => ?_, fun i i' N hii' => ?_⟩
  · obtain ⟨P, hP, aux_sym_8036⟩ := hp.1 i c hc
    obtain ⟨x, hx, hxP⟩ := alg_hom_complex_eq_of_ideal_lem p P hP
    exact ⟨x, hx, by rw [hxP]; exact aux_sym_8036⟩
  · obtain ⟨P, hP, aux_sym_8036⟩ := hp.2.1 i i' N hii'
    obtain ⟨x, hx, hxP⟩ := alg_hom_complex_eq_of_ideal_lem p P hP
    exact ⟨x, hx, by rw [hxP, hxP]; exact aux_sym_8036⟩

theorem aux_lem_6097 : aux_sym_2662.AuxNs5951.idealDef_42 := by
  intro n k p hp hnc
  have hc : ∀ i : Fin n, ∃ a : aux_sym_1422.aux_sym_4014,
      (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : mvpolyDef_295 n k) ∈ p := by
    intro i
    by_contra h
    push Not at h
    exact hnc i h
  choose a ha using hc
  have hV : ∀ P ∈ mvpolyIdealAlgHomDef_4 p, ∀ i, P (Sum.inl i) = algebraMap aux_sym_1422.aux_sym_4014 ℂ (a i) := by
    rintro P ⟨Q, hQ, -, rfl⟩ i
    have h := hQ _ (ha i)
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h
    show algebraMap aux_sym_1422.aux_sym_4014 ℂ (Q (Sum.inl i)) = _
    rw [h]
  have hG : ∀ P ∈ AuxNs2107 p, ∀ i, P (Sum.inl i) = algebraMap aux_sym_1422.aux_sym_4014 ℂ (a i) := by
    intro P hP i
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ (ha i)
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h
    exact h
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hP, i, i', i₂, i₂', -, hc1, -⟩
  unfold aux_sym_1422.auxDef_12854 at hc1
  split_ifs at hc1 with hii
  · rw [show complexDef_34 P i = algebraMap aux_sym_1422.aux_sym_4014 ℂ (a i) from hG P hP i] at hc1
    obtain ⟨P', hP', aux_sym_8036⟩ := hp.1 i _ hc1
    exact aux_sym_8036 (hV P' hP' i)
  · obtain ⟨N, hN⟩ := hc1
    rw [show complexDef_34 P i = algebraMap aux_sym_1422.aux_sym_4014 ℂ (a i) from hG P hP i,
      show complexDef_34 P i' = algebraMap aux_sym_1422.aux_sym_4014 ℂ (a i') from hG P hP i'] at hN
    obtain ⟨P', hP', aux_sym_8036⟩ := hp.2.1 i i' N hii
    apply aux_sym_8036
    rw [hV P' hP' i, hV P' hP' i']
    exact hN

theorem aux_lem_29719 : aux_sym_2662.AuxNs5951.auxDef_12917 := by
  intro h_step_18094 hcon hns h_step_5657 h_step_23817 hconst A B hA hU n k p hp h_step_37127
  by_cases hi : ∃ i : Fin n, Sum.inl i ∈ aux_sym_1629 p
  · obtain ⟨hprime, hdim⟩ := hcon n k p hp hi
    have hfin := h_step_18094 A B hA hU aux_sym_1422.aux_sym_4014 n (aux_sym_861 p) hprime hdim (hns n k p h_step_37127)
    refine (hfin.biUnion (t := fun x => {P | P ∈ AuxNs2107 p ∧ complexDef_34 P = x})
      (fun x _ => h_step_23817 n k p hp hi x)).subset ?_
    intro P hP
    obtain ⟨h_step_9001, aux_sym_7635, h_step_17682, aux_sym_4725, h_step_48197, aux_sym_8036, h1, h2⟩ := hP
    simp only [Set.mem_iUnion]
    exact ⟨complexDef_34 P, ⟨h_step_5657 n k p P h_step_9001, aux_sym_7635, h_step_17682, aux_sym_4725, h_step_48197, aux_sym_8036, h1, h2⟩, h_step_9001, rfl⟩
  · push Not at hi
    rw [hconst n k p h_step_37127 hi]
    exact Set.finite_empty

theorem of_mvpoly_ideal_lem_35 {σ : Type} (Q : Ideal (MvPolynomial σ aux_sym_1422.aux_sym_4014)) (hQ : Q.IsPrime)
    (a : σ → aux_sym_1422.aux_sym_4014) (ha : ∀ i, MvPolynomial.X i - MvPolynomial.C (a i) ∈ Q) : Q.IsMaximal := by
  have hsub : ∀ g : MvPolynomial σ aux_sym_1422.aux_sym_4014, g - MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add g h hg hh =>
      convert Q.add_mem hg hh using 1
      simp only [map_add]
      ring
    | mul_X g i hg =>
      have e : g * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval a (g * MvPolynomial.X i)) =
          (g - MvPolynomial.C (MvPolynomial.eval a g)) * MvPolynomial.X i +
            MvPolynomial.C (MvPolynomial.eval a g) * (MvPolynomial.X i - MvPolynomial.C (a i)) := by
        simp only [map_mul, MvPolynomial.eval_X]
        ring
      rw [e]
      exact Q.add_mem (Q.mul_mem_right _ hg) (Q.mul_mem_left _ (ha i))
  have heq : Q = RingHom.ker (MvPolynomial.eval a) := by
    ext g
    rw [RingHom.mem_ker]
    constructor
    · intro hg
      by_contra aux_sym_8036
      apply hQ.ne_top
      have hC : MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
        have h := Q.sub_mem hg (hsub g)
        simpa using h
      exact Q.eq_top_of_isUnit_mem hC ((isUnit_iff_ne_zero.2 aux_sym_8036).map MvPolynomial.C)
    · intro hg
      have h := hsub g
      rwa [hg, map_zero, sub_zero] at h
  rw [heq]
  exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp⟩)

theorem of_mvpoly_ideal_lem_14 {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) (hp : mvpolyIdealDef_13 p)
    (Q : Ideal (MvPolynomial (Fin n) aux_sym_1422.aux_sym_4014)) (hQ : Q.IsPrime) (hle : aux_sym_861 p ≤ Q)
    (f : MvPolynomial (Fin n) aux_sym_1422.aux_sym_4014) (h_step_34161 : f ∈ Q) (hfp : f ∉ aux_sym_861 p) : Q.IsMaximal := by
  have h_step_7450 := mvpoly_le_of_ideal_lem p hp.1 hp.2.1.le
  have hpX := of_ideal_lem_53 p hp
  have h_step_55561 : Algebra.trdeg aux_sym_1422.aux_sym_4014 (MvPolynomial (Fin n) aux_sym_1422.aux_sym_4014 ⧸ aux_sym_861 p) ≤ 1 := by
    refine le_trans (trdeg_le_of_injective (Ideal.quotientMapₐ p
      (MvPolynomial.rename (R := aux_sym_1422.aux_sym_4014) (Sum.inl : Fin n → Fin n ⊕ Fin k)) le_rfl) ?_) h_step_7450
    exact Ideal.quotientMap_injective' (H := le_rfl) le_rfl
  have hx : ∀ i : Fin n, ∃ a : aux_sym_1422.aux_sym_4014, (MvPolynomial.X i - MvPolynomial.C a) ∈ Q := by
    intro i
    obtain ⟨w, G, hw, hG⟩ := mvpoly_poly_ne_zero_of_ideal_lem (aux_sym_861 p) hpX h_step_55561 i f hfp
    have h_step_46369 : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) aux_sym_1422.aux_sym_4014) w ∈ Q := by
      have h1 := hle hG
      have h2 := Q.mul_mem_right
        (G.eval₂ (Polynomial.eval₂RingHom (algebraMap aux_sym_1422.aux_sym_4014 (MvPolynomial (Fin n) aux_sym_1422.aux_sym_4014))
          (MvPolynomial.X i)) f) h_step_34161
      have h3 := Q.sub_mem h1 h2
      simpa using h3
    rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at h_step_46369
    rcases hQ.mem_or_mem h_step_46369 with h | h
    · exfalso
      apply hQ.ne_top
      refine Q.eq_top_of_isUnit_mem h ?_
      rw [Polynomial.aeval_C]
      exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
    · obtain ⟨q, hq, h_step_3981⟩ := (hQ.multiset_prod_mem_iff_exists_mem _).1 h
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
      refine ⟨r, ?_⟩
      simpa using h_step_3981
  choose a ha using hx
  exact of_mvpoly_ideal_lem_35 Q hQ a ha

theorem aux_eq_lem_2529 {d : WithBot ℕ∞} (h1 : d ≤ 1) (h0 : ¬ d ≤ 0) : d = 1 := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd bot_le h0
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h_step_48525 : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe, top_le_iff] at h_step_48525
      exact ENat.top_ne_one h_step_48525.symm
    | coe m =>
      norm_cast at h1 h0 ⊢
      omega

theorem aux_lem_21622 : aux_sym_2662.AuxNs5951.mvpolyIdealDef_37 := by
  intro n k p hp hex
  obtain ⟨i0, aux_sym_8999⟩ := hex
  have h_step_3861 : ∀ a : aux_sym_1422.aux_sym_4014, (MvPolynomial.X (Sum.inl i0) - MvPolynomial.C a : mvpolyDef_295 n k) ∉ p := aux_sym_8999
  have hpX := of_ideal_lem_53 p hp
  refine ⟨hpX, ?_⟩
  have : IsDomain (MvPolynomial (Fin n) aux_sym_1422.aux_sym_4014 ⧸ aux_sym_861 p) := Ideal.Quotient.isDomain _
  have h_step_22516 : Ring.KrullDimLE 1 (MvPolynomial (Fin n) aux_sym_1422.aux_sym_4014 ⧸ aux_sym_861 p) := by
    rw [Ring.krullDimLE_one_iff_of_noZeroDivisors]
    intro I hI hIp
    let Q := I.comap (Ideal.Quotient.mk (aux_sym_861 p))
    have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨z, hzI, h_step_18726⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h_step_34161 : f ∈ Q := hzI
    have hfp : f ∉ aux_sym_861 p := fun h => h_step_18726 (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have h_step_50818 : aux_sym_861 p ≤ Q := fun g hg => by
      show Ideal.Quotient.mk _ g ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hg]
      exact I.zero_mem
    have h_step_30683 := of_mvpoly_ideal_lem_14 p hp Q hQp h_step_50818 f h_step_34161 hfp
    have hk : RingHom.ker (Ideal.Quotient.mk (aux_sym_861 p)) ≤ Q := by
      rw [Ideal.mk_ker]
      exact h_step_50818
    have aux_sym_5060 := Ideal.IsMaximal.map_of_surjective_of_ker_le
      (f := Ideal.Quotient.mk (aux_sym_861 p)) Ideal.Quotient.mk_surjective hk
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at aux_sym_5060
  have hnot : ¬ Ring.KrullDimLE 0 (MvPolynomial (Fin n) aux_sym_1422.aux_sym_4014 ⧸ aux_sym_861 p) := by
    intro h0
    have h_step_16375 := Ring.KrullDimLE.isField_of_isDomain (R := MvPolynomial (Fin n) aux_sym_1422.aux_sym_4014 ⧸ aux_sym_861 p)
    have hmax : (aux_sym_861 p).IsMaximal := Ideal.Quotient.maximal_of_isField _ h_step_16375
    obtain ⟨x, hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := aux_sym_1422.aux_sym_4014)).1 hmax
    have hm : MvPolynomial.X i0 - MvPolynomial.C (x i0) ∈ aux_sym_861 p := by
      rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
    have h := Ideal.mem_comap.1 hm
    exact h_step_3861 (x i0) (by simpa using h)
  have h1 : ringKrullDim (MvPolynomial (Fin n) aux_sym_1422.aux_sym_4014 ⧸ aux_sym_861 p) ≤ 1 := by
    exact_mod_cast Ring.krullDimLE_iff.1 h_step_22516
  have h0 : ¬ ringKrullDim (MvPolynomial (Fin n) aux_sym_1422.aux_sym_4014 ⧸ aux_sym_861 p) ≤ 0 := fun h =>
    hnot (Ring.krullDimLE_iff.2 (by exact_mod_cast h))
  exact aux_eq_lem_2529 h1 h0

theorem aux_lem_17265 : aux_sym_2662.AuxNs5951.auxDef_9163 := fun _ => aux_lem_21622

theorem aux_lem_27326 : aux_sym_2662.aux_sym_10006 :=
  aux_lem_29719 aux_sym_1422.Top.aux_lem_21926 aux_lem_21622 aux_lem_11055 aux_sym_2662.AuxNs5951.aux_lem_3946
    aux_lem_28252 aux_lem_6097

end

end aux_sym_2662.AuxNs5951.MvpolyPolyNs16
