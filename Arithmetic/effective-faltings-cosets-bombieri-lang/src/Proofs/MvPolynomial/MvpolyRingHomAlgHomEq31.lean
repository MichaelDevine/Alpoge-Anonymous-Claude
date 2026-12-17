module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4625
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem alg_hom_eq_of_mvpoly_aeval_lem_3 {E Ω ι : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field Ω] [Algebra E Ω]
    (W : ι → Ω) (aux_sym_7894 : ι → E) (hspec : AuxNs2546 E W aux_sym_7894) {M : ℕ}
    (hrel : ∀ h : MvPolynomial ι ℤ, aux_sym_388 M h → aeval aux_sym_7894 h = 0 → aeval W h = 0) (j : ι)
    (hj : aux_sym_6190 M fun _ : Unit => aux_sym_7894 j) : W j = algebraMap E Ω (aux_sym_7894 j) := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := hj
  have h1 : aeval W (rename (fun _ : Unit => j) H) = 0 :=
    hrel _ (h_step_53716.rename _) (by rw [aeval_rename]; exact h_step_21811)
  rw [aeval_rename] at h1
  have hint : IsIntegral E (W j) := by
    refine IsAlgebraic.isIntegral (not_not.1 fun aux_sym_6778 => h_step_8519 ?_)
    have hind : AlgebraicIndependent E fun _ : Unit => W j := algebraicIndependent_unique_type_iff.2 aux_sym_6778
    have h2 : aeval (fun _ : Unit => W j) (MvPolynomial.map (algebraMap ℤ E) H) = 0 := by
      rw [aeval_map_algebraMap]; exact h1
    have h3 := algebraicIndependent_iff.1 hind _ h2
    exact MvPolynomial.map_injective _ (RingHom.injective_int _) (by rw [h3, map_zero])
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one E _
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint))
  have h2 := hspec (X j - C c) (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h2
  rw [← hc, h2]
  rfl

theorem aeval_of_mvpoly_lem_96 {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    aeval y (AuxNs4389.aux_sym_9076 θ q) = aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) y) q := by
  rw [AuxNs4389.aux_sym_9076]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem aux_lem_5089 (S : AuxNs1802) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {w : Fin (S.r + 1) → S.E}
    (ho : S.ω.auxDef_5983 o ξ) (h : AuxNs2546 S.E ξ w) : S.ω.auxDef_5983 o w := by
  refine ⟨ho.1, ?_, fun i => ?_⟩
  · have := h (X o - 1) (by rw [map_sub, aeval_X, map_one, ho.2.1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
  · have e : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (x : Fin (S.r + 1) → L),
        aeval x (MvPolynomial.map (algebraMap S.k S.E) (S.ρ i)) = aeval x (S.ρ i) := fun x =>
      aeval_map_algebraMap _ _ _
    have := h _ (by rw [e, ho.2.2 i])
    rwa [e] at this

theorem aux_lem_631 (S : AuxNs1802) (σ : S.E ≃ₐ[S.k] S.E) (j : ℕ) : S.aux_sym_47 σ ^ j = S.aux_sym_47 (σ ^ j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, S.aux_sym_324]
  | succ j ih => rw [pow_succ, ih, pow_succ, S.aux_sym_10662]

theorem of_alg_hom_lem_151 (S : AuxNs1802) (σ : S.E ≃ₐ[S.k] S.E) {x : S.G.AuxStruct13 S.E} {w : Fin (S.r + 1) → S.E} (h : x.AuxNs346 w) :
    (S.aux_sym_47 σ x).AuxNs346 fun l => σ (w l) :=
  S.G.aux_lem_17408 S.homogeneous (σ : S.E →ₐ[S.k] S.E) h

theorem of_alg_hom_lem_196 (S : AuxNs1802) (σ : S.E ≃ₐ[S.k] S.E) {o : Fin (S.r + 1)} {w : Fin (S.r + 1) → S.E}
    (ho : S.ω.auxDef_5983 o w) : S.ω.auxDef_5983 o fun l => σ (w l) := by
  refine ⟨ho.1, show σ (w o) = 1 by rw [ho.2.1, map_one], fun i => ?_⟩
  rw [← AlgHom.coe_ofClass σ, ← MvPolynomial.comp_aeval_apply]
  exact (congrArg σ (ho.2.2 i)).trans (map_zero σ)

theorem of_mvpoly_alg_hom_lem_5 (S : AuxNs1802) {g : ℕ} {θ : S.k} (hS : S.AuxNs3915 g θ) {Ω₁ ι : Type} [Field Ω₁]
    [Algebra S.k Ω₁] (W : ι → Ω₁) (aux_sym_7894 : ι → S.E) {M : ℕ} (h_step_56129 : 2 + g ≤ M)
    (hrel : ∀ h : MvPolynomial ι ℤ, aux_sym_388 M h → aeval aux_sym_7894 h = 0 → aeval W h = 0) (h_step_3085 : ι)
    (h_step_15602 : W h_step_3085 = algebraMap S.k Ω₁ θ) (h_step_43386 : aux_sym_7894 h_step_3085 = algebraMap S.k S.E θ) (aux_sym_2944 : Fin (S.r + 1) → ι)
    {o : Fin (S.r + 1)} (ho : S.ω.auxDef_5983 o fun l => aux_sym_7894 (aux_sym_2944 l)) : S.ω.auxDef_5983 o fun l => W (aux_sym_2944 l) := by
  obtain ⟨_, ⟨-, -, -, -, -, -, h_step_38953, -⟩, -⟩ := hS
  refine ⟨ho.1, ?_, fun i => ?_⟩
  · have h1 : aux_sym_7894 (aux_sym_2944 o) = 1 := ho.2.1
    have h := hrel (X (aux_sym_2944 o) - 1) (((mvpoly_lem_226 _).aux_sym_60 (aux_sym_413 _)).mono (by omega))
      (by rw [map_sub, aeval_X, map_one, h1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  · obtain ⟨q, hq, h_step_12378⟩ := h_step_38953 i
    let f : Option (Fin (S.r + 1)) → ι := fun o' => o'.elim h_step_3085 aux_sym_2944
    have e : ∀ {L : Type} [Field L] [Algebra S.k L] (v : ι → L), v h_step_3085 = algebraMap S.k L θ →
        aeval v (rename f q) = aeval (fun l => v (aux_sym_2944 l)) (S.ρ i) := by
      intro L _ _ v aux_sym_6589
      rw [aeval_rename, ← h_step_12378, aeval_of_mvpoly_lem_96]
      refine congrArg (fun y => aeval y q) (funext fun o' => ?_)
      cases o' <;> simp [f, aux_sym_6589]
    have h := hrel (rename f q) ((hq.rename f).mono (by omega)) (by rw [e aux_sym_7894 h_step_43386, ho.2.2 i])
    rwa [e W h_step_15602] at h

end AuxNs3019.AuxNs3294.AuxNs4625
