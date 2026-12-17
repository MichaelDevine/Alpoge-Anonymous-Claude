module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.IntermediateField.IntermediateFieldMvpolyIdealEq6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3869
open MvPolynomial

variable {S : AuxNs1802} {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem aeval_eq_of_mvpoly_lem_114 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Finite σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  have := Fintype.ofFinite σ
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem eval_eq_of_mvpoly_lem_23 {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {x y : Fin (S.r + 1) → S.E}
    {u : S.E} (h : (fun l => eval x (w l)) = u • y) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ}
    (hF : F.IsHomogeneous d) : eval x (bind₁ w F) = u ^ d * eval y F := by
  change aeval x (bind₁ w F) = u ^ d * aeval y F
  have h' : (fun i => aeval x (w i)) = u • y := h
  rw [aeval_bind₁, h', aeval_eq_of_mvpoly_lem_114 hF]

omit [Algebra S.k K] [IsScalarTower S.k S.E K] in
theorem mvpoly_alg_hom_lem_8 {κ : Type} (c : κ → S.E) (P : MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ)
    (u : Fin (S.r + 1) → K) :
    aeval u (aeval (Sum.elim X fun i => C (c i)) P : MvPolynomial (Fin (S.r + 1)) S.E) =
      aeval (Sum.elim u fun i => algebraMap S.E K (c i)) P := by
  rw [← AlgHom.restrictScalars_apply ℤ, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun s => ?_)
  rcases s with i | i <;> simp

variable (S) in
theorem of_alg_hom_lem_128 (H : Set (S.G.AuxStruct13 S.E)) (f : K →ₐ[S.E] L) {X : S.G.AuxStruct13 K} (h : S.mvpolyAevalDef_87 H X) :
    S.mvpolyAevalDef_87 H (S.G.map S.homogeneous (f.restrictScalars S.k) X) := by
  intro q e hq h_step_17180
  have h1 := h q e hq h_step_17180
  obtain ⟨u, hu, hrep⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091
    (S.G.aux_lem_17408 S.homogeneous (f.restrictScalars S.k) (AuxNs3590.AuxStruct13.aux_lem_21389 X))
    (AuxNs3590.AuxStruct13.aux_lem_21389 (S.G.map S.homogeneous (f.restrictScalars S.k) X))
  rw [hrep, aeval_eq_of_mvpoly_lem_114 hq]
  have h2 : aeval (fun l => (f.restrictScalars S.k) (X.1.rep l)) q = f (aeval X.1.rep q) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  rw [h2, h1, map_zero, mul_zero]

variable (S) in
theorem aux_lem_5266 (H : Set (S.G.AuxStruct13 S.E)) {s : S.G.AuxStruct13 S.E} (hs : s ∈ H) : S.mvpolyAevalDef_87 H (S.const K s) := by
  have h0 : S.mvpolyAevalDef_87 H s := fun q e hq h_step_17180 => h_step_17180 s hs
  have h1 := of_alg_hom_lem_128 S H (Algebra.ofId S.E K) h0
  have h2 : (Algebra.ofId S.E K).restrictScalars S.k = IsScalarTower.toAlgHom S.k S.E K := AlgHom.ext fun _ => rfl
  rwa [h2] at h1

omit [IsScalarTower S.k S.E K] in
theorem aux_mem_lem_2679 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    {δ : S.G.AuxStruct13 M} {H : AddSubgroup (S.G.AuxStruct13 S.E)} (hH : S.aux_sym_2671 δ = H) {X : S.G.AuxStruct13 K}
    (hX : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) X) {p : S.G.AuxStruct13 S.E} (hp : X.AuxNs3351 S.E p) : p ∈ H := by
  have h : S.mvpolyAevalDef_87 (S.aux_sym_2671 δ) p := fun q e hq h_step_17180 => hp q e hq (hX q e hq (by rwa [← hH]))
  have h' : p ∈ S.aux_sym_2671 δ := (S.aux_iff_lem_537 δ p).1 h
  rwa [hH] at h'

variable {x : Fin (S.r + 1) → S.E} {ζ : Fin (S.r + 1) → K} {J : AddSubgroup (S.G.AuxStruct13 K × S.G.AuxStruct13 S.E)}

theorem mem_of_mvpoly_aeval_lem_6
    (aux_sym_5952 : ∀ (Q : S.G.AuxStruct13 K) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.AuxNs346 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.AuxStruct13 S.E, q.AuxNs346 (fun l => eval x (a l)) ∧ (Q, q) ∈ J) (c : S.G.AuxStruct13 S.E) :
    (S.const K c, c) ∈ J := by
  obtain ⟨b, hb, hcb⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_175 (AuxNs3590.AuxStruct13.aux_lem_21389 c)
  have hc : (S.const K c).AuxNs346 fun l => aeval ζ (C (c.1.rep l)) := by
    simp only [aeval_C]
    exact S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (AuxNs3590.AuxStruct13.aux_lem_21389 c)
  obtain ⟨q, hq, h_step_53014⟩ := aux_sym_5952 _ _ hc b hb (by simpa using hcb)
  have hq' : q.AuxNs346 c.1.rep := by simpa using hq
  rwa [AuxNs3590.AuxStruct13.AuxNs346.ext hq' (AuxNs3590.AuxStruct13.aux_lem_21389 c)] at h_step_53014

omit [IsScalarTower S.k S.E K] in
theorem mem_of_mvpoly_aeval_lem_2
    (aux_sym_5952 : ∀ (Q : S.G.AuxStruct13 K) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.AuxNs346 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.AuxStruct13 S.E, q.AuxNs346 (fun l => eval x (a l)) ∧ (Q, q) ∈ J)
    {Z : S.G.AuxStruct13 K} {p : S.G.AuxStruct13 S.E} (aux_sym_5944 : Z.AuxNs346 ζ) (hp : p.AuxNs346 x) {o : Fin (S.r + 1)} (hΛ : S.ω.Λ o = ∅)
    (hxo : x o = 1) : (Z, p) ∈ J := by
  obtain ⟨q, hq, h_step_53014⟩ := aux_sym_5952 Z (fun l => X l) (by simpa using aux_sym_5944) o hΛ (by simp [hxo])
  have hq' : q.AuxNs346 x := by simpa using hq
  rwa [AuxNs3590.AuxStruct13.AuxNs346.ext hq' hp] at h_step_53014

end AuxNs3019.AuxNs3294.AuxNs3869
