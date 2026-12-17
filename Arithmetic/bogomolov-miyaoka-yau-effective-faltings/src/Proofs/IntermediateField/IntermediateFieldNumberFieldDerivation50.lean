module
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.MvPolynomial.MvpolyLinearMapRingHom5
public import Proofs.MvPolynomial.MvpolyPolyRingHom52
public import Proofs.Derivation.DerivationPolySubmoduleEq2
public import Proofs.MvPolynomial.MvpolyPolyRingHomIff2
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly97
public import Proofs.MvPolynomial.MvpolyPolyRingHomMem

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Module MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs6488

private theorem aux_lem_8450 {S : AuxNs1802} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.AuxNs3915 g θ) :
    S.AuxNs3915 g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, h_step_34433, h_step_41775⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, h_step_34433.mono h, h_step_41775⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem of_finset_lem_246 {S : AuxNs1802} {g g' : ℕ} (h : g ≤ g') {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {δ : S.G.AuxStruct13 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (hδ : S.AuxNs3565 g δ o b T) : S.AuxNs3565 g' δ o b T :=
  ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono h⟩



theorem alg_hom_lem_5 {S : AuxNs1802} {L : Type} [Field L] [Algebra S.k L] (σ : L ≃ₐ[S.k] L) (a : S.G.AuxStruct13 L) :
    S.G.map S.homogeneous (σ.symm : L →ₐ[S.k] L) (S.G.map S.homogeneous (σ : L →ₐ[S.k] L) a) = a := by
  rw [S.G.aux_eq_lem_195 S.homogeneous]
  refine AuxNs3590.AuxStruct13.AuxNs346.ext (S.G.aux_lem_17408 S.homogeneous _ (AuxNs3590.AuxStruct13.aux_lem_21389 a)) ?_
  convert AuxNs3590.AuxStruct13.aux_lem_21389 a using 1
  funext l
  simp

theorem alg_hom_lem_88 {S : AuxNs1802} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {P : S.G.AuxStruct13 Ω} {ξ : Fin (S.r + 1) → Ω} (hP : P.AuxNs346 ξ) (σ : Ω ≃ₐ[S.k] Ω) (hσ : ∀ l, σ (ξ l) = ξ l)
    (s : S.G.AuxStruct13 S.E) (τ : S.E ≃ₐ[S.k] S.E) :
    S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (P - S.const Ω (S.aux_sym_47 τ s)) =
      P - S.const Ω (S.aux_sym_47 (σ.restrictNormal S.E * τ) s) := by
  have hP' : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) P = P := by
    refine AuxNs3590.AuxStruct13.AuxNs346.ext (S.G.aux_lem_17408 S.homogeneous _ hP) ?_
    convert hP using 1
    funext l
    exact hσ l
  have hc : (σ : Ω →ₐ[S.k] Ω).comp (IsScalarTower.toAlgHom S.k S.E Ω) =
      (IsScalarTower.toAlgHom S.k S.E Ω).comp (σ.restrictNormal S.E : S.E →ₐ[S.k] S.E) :=
    AlgHom.ext fun e => (σ.restrictNormal_commutes S.E e).symm
  rw [map_sub, hP', S.aux_sym_10662, Module.End.mul_apply]
  congr 1
  change S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _) =
    S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) (S.G.map S.homogeneous
      (σ.restrictNormal S.E : S.E →ₐ[S.k] S.E) _)
  rw [S.G.aux_eq_lem_195 S.homogeneous, S.G.aux_eq_lem_195 S.homogeneous, hc]


theorem aux_eq_lem_14811 {S : AuxNs1802} {L : Type} [Field L] [Algebra S.k L] {a : S.G.AuxStruct13 L}
    {x y : Fin (S.r + 1) → L} {o : Fin (S.r + 1)} (hx : a.AuxNs346 x) (hy : a.AuxNs346 y) (hxo : x o = 1) (hyo : y o = 1) :
    x = y := by
  obtain ⟨u, -, rfl⟩ := hx.aux_lem_11091 hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

private theorem eq_of_derivation_lem_124 {S : AuxNs1802} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (D : Derivation S.E K K) (A B : S.G.AuxStruct13 K) :
    S.derivationDef_128 D (A - B) = S.derivationDef_128 D A - S.derivationDef_128 D B := by
  funext a
  simp [AuxNs1802.derivationDef_128, map_sub]

private theorem eq_zero_of_derivation_lem_93 {S : AuxNs1802} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (D : Derivation S.E K K) (p : S.G.AuxStruct13 S.E) : S.derivationDef_128 D (S.const K p) = 0 := by
  obtain ⟨o, x, ho, hx⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous p
  have hm := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) hx
  have hfo : S.ω.auxDef_5983 o fun l => (IsScalarTower.toAlgHom S.k S.E K) (x l) :=
    ⟨ho.1, show (IsScalarTower.toAlgHom S.k S.E K) (x o) = 1 by rw [ho.2.1, map_one],
      fun j => by rw [AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5, ho.2.2 j, map_zero]⟩
  funext b
  change S.G.aux_sym_198 S.homogeneous b (D.restrictScalars S.k) (S.G.map S.homogeneous _ p) = 0
  rw [S.G.aux_lem_11449 S.homogeneous b _ hm hfo]
  simp [AuxNs3590.aux_sym_42]

private theorem aux_lem_26421 (hAC : AuxNs4208) {S : AuxNs1802} {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P δ ε : S.G.AuxStruct13 Ω} {H : AddSubgroup (S.G.AuxStruct13 S.E)}
    (hH : S.aux_sym_2671 δ = H) (h_step_8873 : H ≤ S.aux_sym_9847 P) (hε : δ.AuxNs3351 S.E ε) : S.AuxNs5559 P ε := by
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.aux_lem_2460 P
  have hst : S.aux_sym_9847 P = S.aux_sym_9847 P₀ := by
    rw [← hP₀, AuxNs1802.aux_sym_9847, AuxNs1802.aux_sym_9847, S.eq_of_alg_hom_lem_17]
  have aux_sym_446 : S.mvpolyAevalDef_87 (S.aux_sym_9847 P₀) ε := by
    have h1 := (S.aux_iff_lem_537 δ ε).2 hε
    rw [hH] at h1
    intro q e hq h_step_17180
    exact h1 q e hq fun p hp => h_step_17180 p (hst ▸ h_step_8873 hp)
  have key : S.AuxNs5559 (S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀) ε := by
    simpa only [AuxNs1802.AuxNs5559, S.derivation_alg_hom_iff_lem_2] using hAC S K₀ Ω P₀ ε hgen aux_sym_446
  rwa [hP₀] at key

private theorem aux_lem_3958 {C Ω α : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} {m : ℕ} {x : C}
    (h : aux_sym_9536 m (fun i => algebraMap C Ω (u i)) (algebraMap C Ω x)) : aux_sym_9536 m u x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap C Ω).injective ?_⟩
  rw [map_zero, ← hz, aeval_eq_of_mvpoly_ring_hom_lem_11]
  have e : (fun i : Option α => algebraMap C Ω (i.elim x u)) =
      fun o => o.elim (algebraMap C Ω x) fun i => algebraMap C Ω (u i) := by
    funext o
    cases o <;> rfl
  rw [e]

private theorem of_ring_hom_alg_hom_lem_7 {C Ω α : Type} [Field C] [Field Ω] [Algebra C Ω] (f : Ω →+* Ω) {u : α → C}
    {m : ℕ} {x x' : C} (h : aux_sym_9536 m u x) (hx : algebraMap C Ω x' = f (algebraMap C Ω x))
    (hu : ∀ i, f (algebraMap C Ω (u i)) = algebraMap C Ω (u i)) : aux_sym_9536 m u x' := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap C Ω).injective ?_⟩
  have h1 := aeval_eq_of_mvpoly_ring_hom_lem_11 (f.comp (algebraMap C Ω)) (fun o => o.elim x u) H
  rw [hz, map_zero] at h1
  rw [map_zero, aeval_eq_of_mvpoly_ring_hom_lem_11]
  have e : (fun i : Option α => algebraMap C Ω (i.elim x' u)) =
      fun i => (f.comp (algebraMap C Ω)) (i.elim x u) := by
    funext o
    cases o with
    | none => exact hx
    | some i => exact (hu i).symm
  rw [e]
  exact h1.symm


private theorem prod_of_mvpoly_poly_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g r : ℕ} (hr : r + 1 ≤ g)
    (R : Fin (r + 1) → Polynomial (MvPolynomial (Fin (r + 1)) ℤ)) (hR : ∀ l, AuxNs4315 (G^[2] g) (R l)) :
    aux_sym_388 (G^[3] g) (∏ l, (R l).leadingCoeff) := by
  have h := aux_sym_388.aux_decl_100 Finset.univ (fun l => (R l).leadingCoeff) fun l _ => (hR l).2 (R l).natDegree
  refine h.mono ?_
  rw [Finset.card_univ, Fintype.card_fin, Function.iterate_succ_apply' G 2 g]
  have hm : g ≤ G^[2] g := hG.aux_sym_582 2 g
  calc (r + 1) * G^[2] g ≤ G^[2] g * G^[2] g := Nat.mul_le_mul_right _ (hr.trans hm)
    _ ≤ (G^[2] g + 2) ^ 2 := by nlinarith
    _ ≤ (G^[2] g + 2) ^ (G^[2] g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G^[2] g) := hG.2 _

theorem derivation_mvpoly_ne_zero_lem_2 {G : ℕ → ℕ} (hAC : AuxNs4208) (hG : aux_sym_8606 G) (hT : AuxNs210 G) (hRS : polyCardCoeffDef G)
    (h_step_10666 : auxDef_4734 G) (h_step_12641 : mvpolyPolyFinsetDef_24 G)
    (S : AuxNs1802) (g : ℕ) (θ : S.k) (hS : S.AuxNs3915 g θ) (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] (Z : S.G.AuxStruct13 K₀) (h_step_41578 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (aux_sym_5944 : S.AuxNs3565 g Z h_step_41578 ζ T₀) (h_step_18853 : S.aux_sym_2671 Z = Set.univ)
    (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.AuxStruct13 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.AuxNs5504 g θ P o ξ C) :
    ∃ q : MvPolynomial (Fin (S.r + 1)) ℤ, aux_sym_388 (G^[3] g) q ∧ aeval ζ q ≠ 0 ∧
      ∀ (s : S.G.AuxStruct13 S.E) (aux_sym_7479 : Fin (S.r + 1) → S.E), s.AuxNs346 aux_sym_7479 →
        (∀ l, aux_sym_6190 (G^[4] g) fun _ : Unit => aux_sym_7479 l) →
        (∀ τ, ∃ x, (P - S.const Ω (S.aux_sym_47 τ s)).AuxNs346 x ∧ x h_step_41578 = 1 ∧ aeval x q ≠ 0) →
        ∃ A : Finset (S.G.AuxStruct13 Ω), A.Nonempty ∧ A.card ≤ G^[20] g ∧
          (∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ a ∈ A, S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a ∈ A) ∧
          (∀ a ∈ A, ∃ (a' : S.G.AuxStruct13 C) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → C),
            a = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a' ∧ S.ω.auxDef_5983 o' y ∧ a'.AuxNs346 y ∧
              ∀ l, aux_sym_9536 (G^[20] g) Γ.u (y l)) ∧
          (∀ a ∈ A, ∀ (D : Derivation S.E Ω Ω) i,
            ∑ b, Γ.lam i b • S.derivationDef_128 D a b = ∑ b, Γ.lam i b • S.derivationDef_128 D P b) ∧
          ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
            (∀ τ, ∃ x, (P - S.const Ω (S.aux_sym_47 τ s)).AuxNs346 x ∧ x h_step_41578 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
              (aeval x q)⁻¹ ∈ O) →
            ∀ a ∈ A, ∃ x, a.AuxNs346 x ∧ AuxNs5239 S.ω.Λ O x := by
  classical
  obtain ⟨Q, η, H, δ, o', b, T, -, -, -, -, hδ, hH, h_step_8873, h_step_353⟩ := h_step_10666 S g θ hS Ω C P o ξ Γ
  have h_step_47354 : g ≤ G g := (hG.aux_sym_117 g).le
  obtain ⟨R, K₁, _, _, _, κ, hR, aux_sym_8119⟩ :=
    h_step_12641 S (G g) θ (aux_lem_8450 h_step_47354 hS) K₀ Z h_step_41578 ζ T₀ (of_finset_lem_246 h_step_47354 aux_sym_5944) h_step_18853 Ω δ o' b T h_step_353
  have h_step_2433 : ∀ l, AuxNs4315 (G^[2] g) (R l) := fun l => (hR l).1
  have h_step_47391 : S.r + 1 ≤ g := by have := Γ.card; omega
  refine ⟨∏ l, (R l).leadingCoeff, prod_of_mvpoly_poly_lem hG h_step_47391 R h_step_2433, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => (hR l).2
  intro s aux_sym_7479 hs aux_sym_3988 aux_sym_6778
  have hlc : ∀ x : Fin (S.r + 1) → Ω, aeval x (∏ l, (R l).leadingCoeff) ≠ 0 → ∀ l, aeval x (R l).leadingCoeff ≠ 0 :=
    fun x hx l => by
      rw [map_prod] at hx
      exact Finset.prod_ne_zero_iff.1 hx l (Finset.mem_univ _)
  set X : (S.E ≃ₐ[S.k] S.E) → S.G.AuxStruct13 Ω := fun τ => P - S.const Ω (S.aux_sym_47 τ s) with hX
  set aux_sym_9112 : (S.E ≃ₐ[S.k] S.E) → Set (S.G.AuxStruct13 Ω) := fun τ =>
    {a | κ.AuxNs3351 S.E a ∧ δ.AuxNs3351 S.E (X τ - a) ∧ ∃ y, a.AuxNs346 y ∧ y h_step_41578 = 1}
  set aux_sym_9152 : Set (S.G.AuxStruct13 Ω) := {a | ∃ τ y, a.AuxNs346 y ∧ y h_step_41578 = 1 ∧ ∀ x, (X τ).AuxNs346 x → x h_step_41578 = 1 →
    ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0}
  set A' : Set (S.G.AuxStruct13 Ω) := {a | ∃ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) ∧ ∃ τ, ∃ a₀ ∈ aux_sym_9112 τ,
    a = S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a₀}
  have h_step_21298 : ∀ τ, aux_sym_9112 τ ⊆ aux_sym_9152 := by
    rintro τ a ⟨h_step_21035, h_step_48822, y, hay, hyo⟩
    exact ⟨τ, y, hay, hyo, fun x hx hxo l => (aux_sym_8119 Ω (X τ) x hx hxo).1 a y h_step_21035 h_step_48822 hay hyo l⟩
  have h_step_24340 : ∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ a ∈ aux_sym_9152,
      S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a ∈ aux_sym_9152 := by
    rintro σ hσ a ⟨τ, y, hay, hyo, aux_sym_5102⟩
    have h_step_3801 := alg_hom_lem_88 Γ.aux_sym_10975 σ hσ s
    have h_step_8897 : ∀ τ', S.G.map S.homogeneous (σ.symm : Ω →ₐ[S.k] Ω)
        (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (X τ')) = X τ' := fun τ' => alg_hom_lem_5 σ _
    refine ⟨σ.restrictNormal S.E * τ, fun l => σ (y l), S.G.aux_lem_17408 S.homogeneous (σ : Ω →ₐ[S.k] Ω) hay,
      by simp [hyo],
      fun x hx hxo l => ?_⟩
    have hx' : (X τ).AuxNs346 fun l => σ.symm (x l) := by
      rw [← h_step_8897 τ, h_step_3801 τ]
      exact S.G.aux_lem_17408 S.homogeneous (σ.symm : Ω →ₐ[S.k] Ω) hx
    have e : (σ : Ω →+* Ω).comp
        (aeval (fun l => σ.symm (x l)) : MvPolynomial (Fin (S.r + 1)) ℤ →ₐ[ℤ] Ω).toRingHom =
          (aeval x : MvPolynomial (Fin (S.r + 1)) ℤ →ₐ[ℤ] Ω).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp
      · intro i
        simp
    have h0 := congrArg (σ : Ω →+* Ω) (aux_sym_5102 _ hx' (by simp [hxo]) l)
    rw [map_zero, Polynomial.hom_eval₂, e] at h0
    exact h0
  have h_step_47199 : A' ⊆ aux_sym_9152 := by
    rintro _ ⟨σ, hσ, τ, a₀, ha₀, rfl⟩
    exact h_step_24340 σ hσ a₀ (h_step_21298 τ ha₀)
  obtain ⟨h_step_22551, h_step_55122⟩ : aux_sym_9152.Finite ∧ aux_sym_9152.ncard ≤ G^[20] g := by
    obtain ⟨U, hUc, hU⟩ := alg_hom_finset_eq_zero_of_mvpoly_lem P hs aux_sym_3988 h_step_41578 R (fun l => (h_step_2433 l).1) fun τ => by
      obtain ⟨x, hx, hxo, hq⟩ := aux_sym_6778 τ
      exact ⟨x, hx, hxo, hlc x hq⟩
    let f : S.G.AuxStruct13 Ω → Fin (S.r + 1) → Ω := fun a =>
      if h : ∃ y, a.AuxNs346 y ∧ y ∈ U then Classical.choose h else 0
    have hf : ∀ a ∈ aux_sym_9152, a.AuxNs346 (f a) ∧ f a ∈ U := by
      rintro a ⟨τ, y, hay, -, aux_sym_5102⟩
      have h : ∃ y, a.AuxNs346 y ∧ y ∈ U := ⟨y, hay, hU τ y aux_sym_5102⟩
      simp only [f, dif_pos h]
      exact Classical.choose_spec h
    have hmaps : Set.MapsTo f aux_sym_9152 U := fun a ha => (hf a ha).2
    have hinj : Set.InjOn f aux_sym_9152 := fun a ha a' ha' e =>
      AuxNs3590.AuxStruct13.AuxNs346.ext (hf a ha).1 (e ▸ (hf a' ha').1)
    refine ⟨Set.Finite.of_injOn hmaps hinj U.finite_toSet,
      (Set.ncard_le_ncard_of_injOn f hmaps hinj U.finite_toSet).trans ?_⟩
    rw [Set.ncard_coe_finset]
    exact hUc.trans (aux_le_lem_7569 hG h_step_47391)
  have h_step_50686 : A'.Finite := h_step_22551.subset h_step_47199
  have h_step_55890 : (aux_sym_9112 1).Nonempty := by
    obtain ⟨x, hx, hxo, hq⟩ := aux_sym_6778 1
    obtain ⟨a, y, h_step_21035, h_step_48822, hay, hyo⟩ := (aux_sym_8119 Ω (X 1) x hx hxo).2 inferInstance (hlc x hq)
    exact ⟨a, h_step_21035, h_step_48822, y, hay, hyo⟩
  have h_step_39492 : ∀ τ, (aux_sym_9112 τ).Finite := fun τ => h_step_22551.subset (h_step_21298 τ)
  have hPQ : P = δ + S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q := by rw [hδ]; abel
  have h_step_1820 : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) δ := by
    have h1 := (S.aux_iff_lem_537 δ δ).2 fun _ _ _ h => h
    rwa [hH] at h1
  have h_step_45297 : ∀ h ∈ H, h ∈ S.aux_sym_9847 δ := fun h hh => (S.aux_iff_lem_1318 δ h).2 fun p hp => by
    rw [hH] at hp ⊢
    exact H.add_mem hp hh
  have hstab : ∀ τ (φ : Ω ≃ₐ[C] Ω), ∀ a ∈ aux_sym_9112 τ,
      S.G.map S.homogeneous (((φ : Ω →ₐ[C] Ω).restrictScalars S.E).restrictScalars S.k) a ∈ aux_sym_9112 τ := by
    rintro τ φ a ⟨h_step_21035, h_step_48822, y, hay, hyo⟩
    set h_step_9124 : Ω →ₐ[S.E] Ω := (φ : Ω →ₐ[C] Ω).restrictScalars S.E with h_step_41144
    refine ⟨h_step_21035.trans (AuxNs3590.AuxStruct13.aux_sym_1130 (AlgHom.id S.E Ω) Function.injective_id h_step_9124 a.1.rep
      (AuxNs3590.AuxStruct13.aux_lem_21389 a) (S.G.aux_lem_17408 S.homogeneous (h_step_9124.restrictScalars S.k) (AuxNs3590.AuxStruct13.aux_lem_21389 a))),
      ?_, fun l => φ (y l), S.G.aux_lem_17408 S.homogeneous (h_step_9124.restrictScalars S.k) hay, by simp [hyo]⟩
    have hε : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) (X τ - a) := by
      have h1 := (S.aux_iff_lem_537 δ _).2 h_step_48822
      rwa [hH] at h1
    have aux_sym_446 : S.mvpolyAevalDef_87 (S.aux_sym_9847 δ) (X τ - a - δ) := by
      intro q e hq h_step_17180
      exact MvpolyPolyNs65.aux_lem_31734 S H hε h_step_1820 q e hq fun p hp => h_step_17180 p (h_step_45297 p hp)
    have key := AuxNs4208.of_alg_hom_lem_198 S δ (X τ - a - δ) aux_sym_446 (AlgHom.id S.E Ω) h_step_9124
    have aux_sym_8526 : S.G.map S.homogeneous ((AlgHom.id S.E Ω).restrictScalars S.k) δ = δ :=
      AuxNs3590.AuxStruct13.AuxNs346.ext (S.G.aux_lem_17408 S.homogeneous _ (AuxNs3590.AuxStruct13.aux_lem_21389 δ)) (AuxNs3590.AuxStruct13.aux_lem_21389 δ)
    have h_step_24649 : S.G.map S.homogeneous (h_step_9124.restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q := by
      have e : (h_step_9124.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k C Ω) = IsScalarTower.toAlgHom S.k C Ω :=
        AlgHom.ext fun c => φ.commutes c
      rw [S.G.aux_eq_lem_195 S.homogeneous, e]
    have h_step_47058 : S.G.map S.homogeneous (h_step_9124.restrictScalars S.k) (S.const Ω (S.aux_sym_47 τ s)) =
        S.const Ω (S.aux_sym_47 τ s) := by
      change S.G.map S.homogeneous (h_step_9124.restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _
      have e : (h_step_9124.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E Ω) =
          IsScalarTower.toAlgHom S.k S.E Ω := AlgHom.ext fun e => h_step_9124.commutes e
      rw [S.G.aux_eq_lem_195 S.homogeneous, e]
    rw [aux_sym_8526, map_sub, map_sub] at key
    convert key using 1
    simp only [hX]
    rw [map_sub, h_step_47058, hPQ, map_add, h_step_24649]
    abel
  have aux_sym_3171 : ∀ τ, ∀ a ∈ aux_sym_9112 τ, ∃ (a' : S.G.AuxStruct13 C) (y : Fin (S.r + 1) → C),
      a = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a' ∧ S.ω.auxDef_5983 h_step_41578 y ∧ a'.AuxNs346 y ∧
        ∀ l, aux_sym_9536 (G^[20] g) Γ.u (y l) := by
    intro τ a ha
    obtain ⟨h_step_21035, h_step_48822, y, hay, hyo⟩ := ha
    let c : S.G.AuxStruct13 Ω → Fin (S.r + 1) → Ω := fun a' =>
      if h : ∃ y', a'.AuxNs346 y' ∧ y' h_step_41578 = 1 then Classical.choose h else 0
    have hc : ∀ a' y', a'.AuxNs346 y' → y' h_step_41578 = 1 → c a' = y' := fun a' y' h1 h2 => by
      have h : ∃ y', a'.AuxNs346 y' ∧ y' h_step_41578 = 1 := ⟨y', h1, h2⟩
      simp only [c, dif_pos h]
      exact aux_eq_lem_14811 (Classical.choose_spec h).1 h1 (Classical.choose_spec h).2 h2
    have h_step_32025 : ∀ l, y l ∈ (algebraMap C Ω).range := fun l => by
      refine aux_mem_lem_906 Γ.u Γ.closure (y l) (((h_step_39492 τ).image fun a' => c a' l).subset ?_)
      rintro _ ⟨φ, rfl⟩
      refine ⟨_, hstab τ φ a ⟨h_step_21035, h_step_48822, y, hay, hyo⟩, ?_⟩
      show c _ l = φ (y l)
      rw [hc _ (fun l => φ (y l))
        (S.G.aux_lem_17408 S.homogeneous (((φ : Ω →ₐ[C] Ω).restrictScalars S.E).restrictScalars S.k) hay) (by simp [hyo])]
    choose y' hy' using h_step_32025
    have hι := (algebraMap C Ω).injective
    have h_step_17688 : ∀ l, (IsScalarTower.toAlgHom S.k C Ω) (y' l) = y l := fun l => hy' l
    have h_step_47111 : S.ω.auxDef_5983 h_step_41578 y' := ⟨aux_sym_5944.1.1, hι (by rw [hy', hyo, map_one]), fun i => hι (by
      rw [map_zero, ← IsScalarTower.toAlgHom_apply S.k C Ω, ← AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5]
      simp only [h_step_17688]
      exact hay.aeval_lem_2 S.homogeneous i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : S.G.AuxStruct13 C, a'.AuxNs346 y' :=
      AuxNs3590.AuxStruct13.aux_sym_4080 S.homogeneous h_step_47111.2.2 ⟨h_step_41578, aux_sym_5944.1.1, by rw [h_step_47111.2.1]; exact one_ne_zero⟩
    have aux_sym_5060 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a').AuxNs346 y := by
      have h1 := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) ha'
      simp only [h_step_17688] at h1
      exact h1
    obtain ⟨x, hx, hxo, hq⟩ := aux_sym_6778 τ
    have h_step_26995 : (S.aux_sym_47 τ s).AuxNs346 fun l => τ (aux_sym_7479 l) := S.G.aux_lem_17408 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hs
    refine ⟨a', y', AuxNs3590.AuxStruct13.AuxNs346.ext hay aux_sym_5060, h_step_47111, ha', fun l => ?_⟩
    have h := aux_lem_26023 hG hT hRS hS Γ h_step_26995 (fun l => aux_lem_20419 τ (aux_sym_3988 l)) hx hxo (R l) (h_step_2433 l)
      (hlc x hq l) ((aux_sym_8119 Ω (X τ) x hx hxo).1 a y h_step_21035 h_step_48822 hay hyo l) ((Γ.closure (y l)).1 ⟨y' l, hy' l⟩)
    rw [← hy' l] at h
    exact (aux_lem_3958 h).mono (hG.aux_sym_3857 (by norm_num) le_rfl)
  have h_step_6578 : ∀ τ, ∀ a ∈ aux_sym_9112 τ, ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.derivationDef_128 D a b = ∑ b, Γ.lam i b • S.derivationDef_128 D P b := by
    rintro τ a ⟨-, h_step_48822, -⟩ D i
    have h1 : ∑ b, Γ.lam i b • S.derivationDef_128 D (X τ - a) b = 0 :=
      aux_lem_26421 hAC hH h_step_8873 h_step_48822 (Γ.lam i) (fun v aux_sym_6589 => (Γ.constant v).2 aux_sym_6589 i) D
    have e : a = P - S.const Ω (S.aux_sym_47 τ s) - (X τ - a) := by simp [hX]
    rw [e, eq_of_derivation_lem_124, eq_of_derivation_lem_124, eq_zero_of_derivation_lem_93]
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, smul_sub, Finset.sum_sub_distrib, h1]
  have h_step_12610 : ∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ (a' : S.G.AuxStruct13 C) (o' : Fin (S.r + 1))
      (y : Fin (S.r + 1) → C), S.ω.auxDef_5983 o' y → a'.AuxNs346 y → (∀ l, aux_sym_9536 (G^[20] g) Γ.u (y l)) →
      ∃ (a'' : S.G.AuxStruct13 C) (y' : Fin (S.r + 1) → C),
        S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a') =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a'' ∧ S.ω.auxDef_5983 o' y' ∧ a''.AuxNs346 y' ∧
          ∀ l, aux_sym_9536 (G^[20] g) Γ.u (y' l) := by
    intro σ hσ a' o' y hy h_step_30927 aux_sym_3988
    have hu : ∀ i, σ (algebraMap C Ω (Γ.u i)) = algebraMap C Ω (Γ.u i) := fun i => by
      obtain ⟨p₁, p₂, -, -, h0, he⟩ := Γ.quot i
      have hw : ∀ f : MvPolynomial (Option (Fin (S.r + 1))) ℤ,
          σ (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) =
            aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f := fun f => by
        rw [show σ (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) =
          (σ : Ω →+* Ω) (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) from rfl,
          aeval_eq_of_mvpoly_ring_hom_lem_11]
        have e : (fun j : Option (Fin (S.r + 1)) => (σ : Ω →+* Ω) (j.elim (algebraMap S.k Ω θ) ξ)) =
            fun j => j.elim (algebraMap S.k Ω θ) ξ := by
          funext j
          cases j with
          | none => exact σ.commutes θ
          | some l => exact hσ l
        rw [e]
      have h1 := congrArg σ he
      rw [map_mul, hw, hw] at h1
      exact mul_left_cancel₀ h0 (h1.trans he.symm)
    have hfix : ∀ z ∈ gen (fun i => algebraMap C Ω (Γ.u i)), σ z = z := by
      intro z hz
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hu i
      | algebraMap x => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    let σ' : Ω →ₐ[gen (fun i => algebraMap C Ω (Γ.u i))] Ω :=
      { (σ : Ω →+* Ω) with commutes' := fun r => hfix r r.2 }
    have h_step_32025 : ∀ l, σ (algebraMap C Ω (y l)) ∈ (algebraMap C Ω).range := fun l =>
      (Γ.closure _).2 (((Γ.closure _).1 ⟨y l, rfl⟩).algHom σ')
    choose z hz using h_step_32025
    have hι := (algebraMap C Ω).injective
    have h_step_45611 : ∀ l, (IsScalarTower.toAlgHom S.k C Ω) (z l) =
        ((σ : Ω →ₐ[S.k] Ω).comp (IsScalarTower.toAlgHom S.k C Ω)) (y l) := fun l => hz l
    have aux_sym_1439 : S.ω.auxDef_5983 o' z := ⟨hy.1, hι (by rw [hz, hy.2.1, map_one, map_one]), fun i => hι (by
      rw [map_zero, ← IsScalarTower.toAlgHom_apply S.k C Ω, ← AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5]
      simp only [h_step_45611]
      rw [AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5, hy.2.2 i, map_zero])⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : S.G.AuxStruct13 C, a''.AuxNs346 z :=
      AuxNs3590.AuxStruct13.aux_sym_4080 S.homogeneous aux_sym_1439.2.2 ⟨o', aux_sym_1439.1, by rw [aux_sym_1439.2.1]; exact one_ne_zero⟩
    refine ⟨a'', z, ?_, aux_sym_1439, ha'', fun l => of_ring_hom_alg_hom_lem_7 (σ : Ω →+* Ω) (aux_sym_3988 l) (hz l) hu⟩
    refine AuxNs3590.AuxStruct13.AuxNs346.ext (S.G.aux_lem_17408 S.homogeneous _ (S.G.aux_lem_17408 S.homogeneous _ h_step_30927)) ?_
    have h1 := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) ha''
    simp only [h_step_45611] at h1
    exact h1
  have hint : ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
      (∀ τ, ∃ x, (X τ).AuxNs346 x ∧ x h_step_41578 = 1 ∧ aeval x (∏ l, (R l).leadingCoeff) ≠ 0 ∧ (∀ l, x l ∈ O) ∧
        (aeval x (∏ l, (R l).leadingCoeff))⁻¹ ∈ O) →
      ∀ a ∈ aux_sym_9152, ∃ x, a.AuxNs346 x ∧ AuxNs5239 S.ω.Λ O x := by
    rintro O - h_step_33725 a ⟨τ, y, hay, hyo, aux_sym_5102⟩
    obtain ⟨x, hx, hxo, aux_sym_2439, h_step_30374, h_step_54392⟩ := h_step_33725 τ
    have h_step_29086 : ∀ f : MvPolynomial (Fin (S.r + 1)) ℤ, aeval x f ∈ O := fun f => by
      induction f using MvPolynomial.induction_on with
      | C c => simpa using O.toSubring.intCast_mem c
      | add f f' hf hf' => rw [map_add]; exact O.add_mem _ _ hf hf'
      | mul_X f i hf => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hf (h_step_30374 i)
    have aux_sym_8036 : ∀ j, aeval x (R j).leadingCoeff ≠ 0 := hlc x aux_sym_2439
    have h_step_47056 : ∀ l, (aeval x (R l).leadingCoeff)⁻¹ ∈ O := fun l => by
      have hm := Finset.mul_prod_erase Finset.univ (fun j => aeval x (R j).leadingCoeff) (Finset.mem_univ l)
      have hpe : ∏ j ∈ Finset.univ.erase l, aeval x (R j).leadingCoeff ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => aux_sym_8036 j
      have e : (aeval x (R l).leadingCoeff)⁻¹ = (aeval x (∏ l, (R l).leadingCoeff))⁻¹ *
          ∏ j ∈ Finset.univ.erase l, aeval x (R j).leadingCoeff := by
        rw [map_prod, ← hm, mul_inv, mul_assoc, inv_mul_cancel₀ hpe, mul_one]
      rw [e]
      exact O.mul_mem _ _ h_step_54392 (O.toSubring.prod_mem fun j _ => h_step_29086 _)
    have h_step_33697 : ∀ l, y l ∈ O := fun l => by
      have hlm : ((R l).map (aeval x).toRingHom).leadingCoeff = aeval x (R l).leadingCoeff :=
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (aux_sym_8036 l)
      refine mem_of_poly_coeff_lem_2 O ((R l).map (aeval x).toRingHom) (fun k => ?_) (by rw [hlm]; exact h_step_47056 l)
        (by rw [hlm]; exact aux_sym_8036 l) ?_
      · rw [Polynomial.coeff_map]
        exact h_step_29086 _
      · rw [Polynomial.eval_map]
        exact aux_sym_5102 x hx hxo l
    exact ⟨y, hay, h_step_41578, aux_sym_5944.1.1, by rw [hyo]; exact one_ne_zero, fun l => by rw [hyo, div_one]; exact h_step_33697 l⟩
  have hrefl : ∀ a : S.G.AuxStruct13 Ω, S.G.map S.homogeneous ((AlgEquiv.refl : Ω ≃ₐ[S.k] Ω) : Ω →ₐ[S.k] Ω) a = a :=
    fun a => AuxNs3590.AuxStruct13.AuxNs346.ext (S.G.aux_lem_17408 S.homogeneous _ (AuxNs3590.AuxStruct13.aux_lem_21389 a))
      (AuxNs3590.AuxStruct13.aux_lem_21389 a)
  refine ⟨h_step_50686.toFinset, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := h_step_55890
    exact ⟨a, h_step_50686.mem_toFinset.2 ⟨AlgEquiv.refl, fun _ => rfl, 1, a, ha, (hrefl a).symm⟩⟩
  · rw [← Set.ncard_eq_toFinset_card A' h_step_50686]
    exact (Set.ncard_le_ncard h_step_47199 h_step_22551).trans h_step_55122
  · intro σ hσ a ha
    rw [h_step_50686.mem_toFinset] at ha ⊢
    obtain ⟨σ', hσ', τ, a₀, ha₀, rfl⟩ := ha
    refine ⟨σ'.trans σ, fun l => by simp [hσ', hσ], τ, a₀, ha₀, ?_⟩
    rw [S.G.aux_eq_lem_195 S.homogeneous]
    rfl
  · intro a ha
    rw [h_step_50686.mem_toFinset] at ha
    obtain ⟨σ, hσ, τ, a₀, ha₀, rfl⟩ := ha
    obtain ⟨a', y, rfl, hy, h_step_30927, aux_sym_3988⟩ := aux_sym_3171 τ a₀ ha₀
    obtain ⟨a'', y', e, hy', h_step_22693, h_step_53602⟩ := h_step_12610 σ hσ a' h_step_41578 y hy h_step_30927 aux_sym_3988
    exact ⟨a'', h_step_41578, y', e, hy', h_step_22693, h_step_53602⟩
  · intro a ha D i
    rw [h_step_50686.mem_toFinset] at ha
    obtain ⟨σ, hσ, τ, a₀, ha₀, rfl⟩ := ha
    exact alg_hom_sum_of_derivation_lem_2 Γ σ hσ a₀ (h_step_6578 τ a₀ ha₀) D i
  · intro O hO h_step_33725 a ha
    exact hint O hO h_step_33725 a (h_step_47199 (h_step_50686.mem_toFinset.1 ha))

end AuxNs6488

end AuxNs3019.AuxNs3294
