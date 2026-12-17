module
public import Proofs.MvPolynomial.MvpolySubmoduleAlgHom17
import Proofs.MvPolynomial.MvpolyAlgHomCoeffEqZero
import Proofs.WittVector.WittMvpolySubmoduleMem29

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (K) in
def aux_sym_378 (v : Fin 3) : MvPolynomial (Fin 2) K := ![X 0, X 1, X 0 + X 1] v

private theorem aux_sym_6770 (v : Fin 3) : (aux_sym_378 K v).IsHomogeneous 1 := by
  fin_cases v
  · exact isHomogeneous_X K 0
  · exact isHomogeneous_X K 1
  · exact (isHomogeneous_X K 0).add (isHomogeneous_X K 1)

private theorem aux_lem_27625 (G' : ℕ) : ((aux_sym_378 K 1 * aux_sym_378 K 2) ^ G').IsHomogeneous (2 * G') := by
  have h := ((aux_sym_6770 (K := K) 1).mul (aux_sym_6770 2)).pow G'
  rwa [one_add_one_eq_two] at h

theorem aux_sym_4531 {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) {v : Fin 3}
    (aux_sym_6589 : v ≠ 0) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous (2 * G' - δ) ∧ q₂.IsHomogeneous (2 * G' - G) ∧
      (aux_sym_378 K 1 * aux_sym_378 K 2) ^ G' = h * q₁ + aux_sym_378 K v ^ G * q₂ := by
  fin_cases v
  · exact absurd rfl aux_sym_6589
  · exact AuxNs2845.mvpoly_eq_lem_25 h0 hh h1 h2
  · exact AuxNs2845.mvpoly_eq_lem_128 h0 hh h1 h2

variable (p K m) in
def aux_sym_9571 (G' : ℕ) : AuxStruct4 K (auxDef_13604 (m + 1)) := aux_sym_240 p K m (aux_sym_2528 p _ K ((aux_sym_378 K 1 * aux_sym_378 K 2) ^ G'))

theorem aux_mem_lem_917 (G' : ℕ) {ω : Fin 7 → ℝ} {τ : ℝ} (h0 : ω 0 ≤ τ) (h1 : ω 1 ≤ τ) :
    aux_sym_9571 p K m G' ∈ submoduleDef_45 p _ K ω (τ * (2 * G')) := by
  have h := AuxNs2845.mem_of_mvpoly_lem_24 (p := p) (m := m) (aux_lem_27625 (K := K) G') h0 h1
  rwa [show ((2 * G' : ℕ) : ℝ) = 2 * G' by push_cast; ring] at h

theorem aux_ne_zero_lem_329 [CharP K p] (G' : ℕ) {z : Fin 7 → ℤ} (h1 : ¬ (p : ℤ) ∣ z 1) (h2 : ¬ (p : ℤ) ∣ z 0 + z 1) :
    ev K _ (wittDef_21 p K z) (aux_sym_9571 p K m G') ≠ 0 := by
  have aux_sym_6094 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have key : (ev K _ (0 : aux_sym_3628 p (Fin 7) K)).comp ((aux_sym_79 _ K (wittDef_21 p K z)).comp ((aux_sym_240 p K m).comp (aux_sym_2528 p _ K))) =
      aeval fun i : Fin 2 => ((z (i.castLE (by norm_num)) : ℤ) : K) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AuxNs2845.aux_eq_lem_15640,
      AuxNs2845.aux_eq_lem_14417, aux_lem_19101, map_add, map_pow, constantCoeff_X, aeval_X, map_intCast,
      zero_pow aux_sym_6094, add_zero]
  have aux_sym_398 : ev K _ (wittDef_21 p K z) (aux_sym_9571 p K m G') =
      aeval (fun i : Fin 2 => ((z (i.castLE (by norm_num)) : ℤ) : K)) ((aux_sym_378 K 1 * aux_sym_378 K 2) ^ G') := by
    rw [← key, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, alg_hom_eq_lem_264, aux_sym_3628.eq_of_ring_hom_lem_69, add_zero]
    rfl
  rw [aux_sym_398]
  have aux_sym_10234 : ((z 1 : ℤ) : K) ≠ 0 := fun h => h1 ((CharP.intCast_eq_zero_iff K p _).1 h)
  have hz2 : ((z 0 : ℤ) : K) + ((z 1 : ℤ) : K) ≠ 0 := fun h =>
    h2 ((CharP.intCast_eq_zero_iff K p _).1 (by push_cast; exact h))
  change aeval _ ((X 1 * (X 0 + X 1)) ^ G') ≠ 0
  simp only [map_pow, map_mul, map_add, aeval_X]
  exact pow_ne_zero _ (mul_ne_zero aux_sym_10234 hz2)

theorem mem_of_mvpoly_submodule_lem_6 [CharP K p] {v : Fin 3} (aux_sym_6589 : v ≠ 0) {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0)
    (hh : h.IsHomogeneous δ) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') {𝒬 : Submodule K (AuxStruct4 K (auxDef_2553 2 (m + 1)))}
    {μ θ g N : ℝ} (hθ : 0 ≤ θ) (hμ0 : 0 ≤ μ) (hμ : 𝒬 ≤ submoduleDef_45 p _ K 1 μ)
    (hc : aux_sym_2528 p _ K h ∈ Submodule.span K {x | ∃ P ∈ 𝒬, ∃ A ∈ submoduleDef_45 p _ K 1 (δ : ℝ), x = P * A})
    {𝒦 : Submodule K (AuxStruct4 K (auxDef_13604 (m + 1)))}
    (hK : ∀ P ∈ 𝒬, ∀ R, R ∈ submoduleDef_45 p _ K 1 (2 * G' + θ) → R ∈ submoduleDef_41 p _ K (aux_sym_5845 {4, 5, 6}) θ →
      R ∈ submoduleDef_45 p _ K (aux_sym_5845 {0, 1}) (4 * θ) → aux_sym_240 p K m P * R ∈ 𝒦)
    (hg : g + 3 * θ < G) (hN : μ + 2 * G' + θ ≤ N) {Q : AuxStruct4 K (auxDef_13604 (m + 1))} (hQ : Q ∈ submoduleDef_41 p _ K 1 θ) :
    aux_sym_9571 p K m G' * Q ∈ 𝒦 ⊔ (submoduleFinsetIInfDef p K m v (3 * θ) ⊓ aux_sym_8139 p _ K N) ⊔ (submoduleDef_80 p _ K (aux_sym_5845 {6}) g ⊓ aux_sym_8139 p _ K N) := by
  obtain ⟨q₁, q₂, hq₁, hq₂, hf⟩ := aux_sym_4531 h0 hh aux_sym_6589 h1 h2
  have hsplit : aux_sym_9571 p K m G' * Q =
      aux_sym_240 p K m (aux_sym_2528 p _ K h * aux_sym_2528 p _ K q₁) * Q + aux_sym_240 p K m (aux_sym_2528 p _ K (aux_sym_378 K v)) ^ G * (aux_sym_240 p K m (aux_sym_2528 p _ K q₂) * Q) := by
    rw [aux_sym_9571, hf, map_add, map_mul, map_mul, map_pow, map_add, map_mul, map_mul, map_pow]
    ring
  rw [hsplit]
  refine Submodule.add_mem _ ?_ ?_
  ·
    have h_step_53413 : aux_sym_2528 p _ K q₁ ∈ submoduleDef_45 p (auxDef_2553 2 (m + 1)) K 1 ((2 * G' - δ : ℕ) : ℝ) := by
      intro a ha
      exact le_of_eq (mem_of_mvpoly_lem_114 (fun _ => Nat.succ_pos m) hq₁ ha)
    have hcast : (δ : ℝ) + ((2 * G' - δ : ℕ) : ℝ) = 2 * G' := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hgen : ∀ x ∈ Submodule.span K {x | ∃ P ∈ 𝒬, ∃ A ∈ submoduleDef_45 p _ K 1 (δ : ℝ), x = P * A},
        aux_sym_240 p K m (x * aux_sym_2528 p _ K q₁) * Q ∈ 𝒦 ⊔ (submoduleFinsetIInfDef p K m v (3 * θ) ⊓ aux_sym_8139 p _ K N) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨P, hP, A, hA, rfl⟩ := hx
        have hA' : A * aux_sym_2528 p _ K q₁ ∈ submoduleDef_45 p (auxDef_2553 2 (m + 1)) K 1 (2 * G' : ℝ) := hcast ▸ aux_sym_3570 hA h_step_53413
        rw [mul_assoc]
        exact AuxNs2845.mem_of_submodule_lem_95 v (hμ hP) hA' (fun R hR₁ hR₂ h_step_44588 => hK P hP R hR₁ hR₂ h_step_44588) hN hQ
      | zero => simp
      | add x y _ _ hx hy =>
        rw [add_mul, map_add, add_mul]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [smul_mul_assoc, map_smul, smul_mul_assoc]
        exact Submodule.smul_mem _ c hx
    exact Submodule.mem_sup_left (hgen _ hc)
  ·
    have h_step_36367 : aux_sym_240 p K m (aux_sym_2528 p _ K q₂) ∈ submoduleDef_45 p _ K 1 ((1 : ℝ) * ((2 * G' - G : ℕ) : ℝ)) :=
      AuxNs2845.mem_of_mvpoly_lem_24 hq₂ le_rfl le_rfl
    have hW := aux_mem_lem_2493 h_step_36367 hQ
    have h_step_27925 : (G : ℝ) + (1 * ((2 * G' - G : ℕ) : ℝ) + θ) ≤ N := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    have h3 := AuxNs2845.aux_mem_lem_1000 (m := m) v hg h_step_27925 hW
    exact SetLike.le_def.1 (sup_le_sup_right le_sup_right _) h3

end aux_sym_4249.AuxNs4096.aux_sym_9450
