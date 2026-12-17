import Proofs.WittVector.WittMvpolyMatrix3

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private lemma aux_le_lem_5885 (hS : aux_sym_280.wittPrimeDef_11) (a b : ℝ) :
    submoduleDef_114 p K n x a * submoduleDef_114 p K n x b ≤ submoduleDef_114 p K n x (a + b) :=
  Submodule.mul_le.mpr fun _ hy _ hz => (hS p K n η S x).2.2.1 a b _ _ hy hz

private lemma mem_of_submodule_lem_92 (hS : aux_sym_280.wittPrimeDef_11) {T : Submodule K S} {y z : S} {a b d : ℝ}
    (hy : y ∈ T * submoduleDef_114 p K n x a) (hz : z ∈ submoduleDef_114 p K n x b) (hd : a + b ≤ d) :
    y * z ∈ T * submoduleDef_114 p K n x d := by
  have h := Submodule.mul_mem_mul hy hz
  rw [mul_assoc] at h
  exact mul_le_mul_right ((aux_le_lem_5885 hS a b).trans ((hS p K n η S x).1 hd)) T h
end Lemmas

private lemma aux_le_lem_3869 {X a b : ℕ} (hX : 2 ≤ X) (ha : a ≤ 9) (hb : b ≤ 9) :
    X ^ a + X ^ b ≤ X ^ 10 := by
  have h0 : 0 < X := by omega
  have h1 := Nat.pow_le_pow_right h0 ha
  have h2 := Nat.pow_le_pow_right h0 hb
  have h3 : 2 * X ^ 9 ≤ X ^ 10 := by
    rw [pow_succ X 9, mul_comm (X ^ 9) X]
    exact Nat.mul_le_mul_right _ hX
  omega

theorem aux_lem_28273 : aux_sym_280.wittPrimeDef_11 → wittMatrixPrimeDef_8 → wittMatrixSubmoduleDef_3 →
    wittMatrixSubmoduleDef_5 → wittMatrixSubmoduleDef_4 := by
  intro hS h_step_19766 hBe h_step_7433 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u y v w 𝔅 I hΓ hk hQ h_step_41530 hδ
    ht hx aux_sym_6589 hu hxs aux_sym_3988 h_step_16022 hI
  obtain ⟨u₁, hu₁, -⟩ := hu.2
  have h_step_10179 : wittMatrixCardDef p m Γ θ D k c ε N δ Q e x u' t u y v w :=
    ⟨hΓ, hk, hQ, h_step_41530, hδ, ht, hx, aux_sym_6589, hu, hxs, aux_sym_3988⟩
  obtain ⟨M, hsum, hidx, hw, h_step_34892⟩ := h_step_19766 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w h_step_10179 hu₁
  have aux_sym_8976 := hBe p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 h_step_10179 hu₁ h_step_16022
  have h_step_44887 := h_step_7433 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 h_step_10179 hu₁ aux_sym_8976
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have h_step_35146 : N + δ ≤ k + 1 := by omega
  have h_step_3053 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have h_step_13688 : ((c + k + 2) ^ 5 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    aux_le_lem_3869 (by omega) (by norm_num) (by norm_num)
  have h_step_36089 : ((c + k + 2) ^ 6 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    aux_le_lem_3869 (by omega) (by norm_num) (by norm_num)
  have h_step_42629 : ((k + 2) ^ 5 : ℕ) + ((k + 2) ^ 5 : ℕ) ≤ ((k + 2) ^ 10 : ℕ) :=
    aux_le_lem_3869 (by omega) (by norm_num) (by norm_num)
  rw [hsum I hI, Finset.mul_sum]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hM : M J I = 0
  · simp [hM]
  have hJI := hidx J I hM
  by_cases aux_sym_5952 : index p m Γ J < θ * p ^ m
  · apply Submodule.mem_sup_right
    have h1 := aux_sym_8976 J aux_sym_5952
    have h2 := hw J I (N + δ) h_step_35146
    rw [mul_left_comm]
    exact mem_of_submodule_lem_92 hS h1 h2 (by exact_mod_cast h_step_13688)
  · push_neg at aux_sym_5952
    have h1 := h_step_44887 J (lt_of_le_of_lt hJI hI)
    have h2 := h_step_34892 J I (by omega)
    have h3 := hw J I δ (by omega)
    have hsplit : u.coeff 0 ^ ((N + δ) * p ^ m) *
        ((wittOptionDef_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) =
        (u.coeff 0 ^ (N * p ^ m) * (wittOptionDef_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J) *
          (u.coeff 0 ^ (δ * p ^ m) * M J I) := by
      rw [add_mul, pow_add]; ring
    rw [hsplit]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [← hab, add_mul]
    exact Submodule.add_mem_sup (mem_of_submodule_lem_92 hS ha h2 (by exact_mod_cast h_step_42629))
      (mem_of_submodule_lem_92 hS hb h3 (by exact_mod_cast h_step_36089))

end aux_sym_5167.AuxNs1036
