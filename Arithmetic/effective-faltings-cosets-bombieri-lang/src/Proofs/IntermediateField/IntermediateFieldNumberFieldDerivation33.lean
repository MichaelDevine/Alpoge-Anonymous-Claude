module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem15
public import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEqZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6077
open NumberField Height Module MvPolynomial aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

private theorem matrix_det_of_derivation_lem_6 {K : Type} [Field K] [CharZero K] {p m d : ℕ} (V : Fin p → Fin m → K) (z : Fin m → K)
    (b b' : Basis (Fin d) K (Derivation ℚ K K)) (J : Fin d → Fin p) :
    (Matrix.of fun i t => ∑ l, V (J i) l * b' t (z l)).det =
      (Matrix.of fun i t => ∑ l, V (J i) l * b t (z l)).det * (b.toMatrix b').det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i t
  have h : ∀ x, b' t x = ∑ u, b.toMatrix b' u t * b u x := by
    intro x
    conv_lhs => rw [← b.sum_toMatrix_smul_self b' t]
    rw [AuxNs4535.sum_eq_of_derivation_lem_32]
    simp [smul_eq_mul]
  simp only [Matrix.of_apply, Matrix.mul_apply, h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => by ring

private theorem det_ne_zero_lem_21 {K M : Type} [Field K] [AddCommGroup M] [Module K M] {d : ℕ}
    (b b' : Basis (Fin d) K M) : (b.toMatrix b').det ≠ 0 := by
  have h := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip b')
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

theorem aux_lem_8703 (S : AuxNs1802) (g : ℕ) (θ : S.k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ)
    (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.auxDef_5983 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.aux_sym_42 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (h_step_48534 : ∀ D, AuxNs2099 w D → D = 0)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))))) (aux_sym_8036 : T₀.Nonempty)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => aux_sym_104 θ lam y t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => aux_sym_104 θ lam y t))
      (aux_sym_104 θ lam y i)) {d : ℕ}
    (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    (j₀ : Fin N) :
    ∃ J : Fin (d + 1) → Fin d → Fin p, aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 (J 0) ≠ 0 ∧
      AlgebraicIndependent ℚ fun s : Fin d =>
        aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 (J s.succ) / aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 (J 0) := by
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let V : Fin p → Fin (S.r + 1) → gen (aux_sym_104 θ lam y) := coeff S θ lam y hθ n o j₀
  let z : Fin (S.r + 1) → gen (aux_sym_104 θ lam y) := aux_sym_296 S θ lam y j₀
  have aux_sym_1930 : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have h_step_16462 : ∀ D : Derivation S.E C C, w D = fun i => ∑ l, (V i l : C) * D (z l : C) := by
    intro D
    funext i
    have h := (hy j₀).2.2.2 D i
    rw [nsmul_eq_mul] at h
    have h2 : w D i = (n j₀ : C)⁻¹ * ∑ b, lam (i, b) • S.ω.aux_sym_42 b (o j₀) (fun l => y (j₀, l)) D := by
      rw [h, inv_mul_cancel_left₀ aux_sym_1930]
    rw [h2]
    simp only [AuxNs3590.aux_sym_42, Algebra.smul_def, Finset.mul_sum, V, z, coeff, algHomAevalSumDef, aux_sym_296, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have aux_sym_446 : ∀ (D D' : Derivation S.E C C) i, D (w D' i) - D' (w D i) = w ⁅D, D'⁆ i := by
    intro D D' i
    have aux_sym_6589 : ∀ X : Derivation S.E C C,
        (n j₀ : C) * w X i = ∑ b, lam (i, b) • S.ω.aux_sym_42 b (o j₀) (fun l => y (j₀, l)) X := fun X => by
      rw [← nsmul_eq_mul]; exact ((hy j₀).2.2.2 X i).symm
    have hc : ∀ b, D (S.ω.aux_sym_42 b (o j₀) (fun l => y (j₀, l)) D') - D' (S.ω.aux_sym_42 b (o j₀) (fun l => y (j₀, l)) D) =
        S.ω.aux_sym_42 b (o j₀) (fun l => y (j₀, l)) (⁅D, D'⁆ : Derivation S.E C C) := by
      intro b
      have h_step_55675 : (⇑(⁅D.restrictScalars S.k, D'.restrictScalars S.k⁆ : Derivation S.k C C) : C → C) = ⇑(⁅D, D'⁆ : Derivation S.E C C) :=
        funext fun a => by simp [Derivation.commutator_apply]
      have h := S.closed C (o j₀) (fun l => y (j₀, l)) (hy j₀).2.2.1 b (D.restrictScalars S.k)
        (D'.restrictScalars S.k)
      rw [h_step_55675] at h
      exact h
    have hmul : ∀ (X : Derivation S.E C C) (c : C), X ((n j₀ : C) * c) = (n j₀ : C) * X c := fun X c => by
      simp [Derivation.leibniz, Derivation.map_natCast, smul_eq_mul]
    refine mul_left_cancel₀ aux_sym_1930 ?_
    rw [mul_sub, ← hmul, ← hmul, aux_sym_6589, aux_sym_6589, aux_sym_6589, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.map_smul, Derivation.map_smul, ← smul_sub, hc]
  have h_step_3109 : ∀ D, w D = 0 → AuxNs2099 w D := fun D hD u => ⟨⁅D, u⁆, funext fun i => by
    have h := aux_sym_446 D u i
    rw [hD] at h
    simpa using h⟩
  have hinj : ∀ D : Derivation S.E C C, (fun i => ∑ l, (V i l : C) * D (z l : C)) = 0 → D = 0 :=
    fun D h => h_step_48534 D (h_step_3109 D (by rw [h_step_16462]; exact h))
  have h_step_44985 : ∀ D, AuxNs2099 (fun (D : Derivation S.E C C) i => ∑ l, (V i l : C) * D (z l : C)) D → D = 0 :=
    fun D h => h_step_48534 D (by rw [funext h_step_16462]; exact h)
  have h_step_20476 : ∃ D : Derivation S.E C C, D ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := aux_sym_8036
    let x : gen (aux_sym_104 θ lam y) := ⟨aux_sym_104 θ lam y t₀, IntermediateField.subset_adjoin _ _ ⟨t₀, rfl⟩⟩
    have aux_sym_6778 : Transcendental ℚ (aux_sym_104 θ lam y t₀) := hind.transcendental ⟨t₀, ht₀⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y)), δ x ≠ 0 := by
      by_contra h
      push_neg at h
      have h1 : IsAlgebraic (⊥ : IntermediateField ℚ (gen (aux_sym_104 θ lam y))) x :=
        AuxNs4389.of_intermediate_field_derivation_lem_5 ⊥ fun D _ => h D
      haveI : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ (gen (aux_sym_104 θ lam y))) :=
        Algebra.IsAlgebraic.of_finite ℚ _
      exact aux_sym_6778 ((h1.restrictScalars ℚ).algHom (gen (aux_sym_104 θ lam y)).val)
    obtain ⟨Δ, hΔ⟩ := AuxNs4535.aux_lem_544 (gen (aux_sym_104 θ lam y)) hE δ
    refine ⟨Δ, fun h0 => hδ (Subtype.ext ?_)⟩
    have h := hΔ x
    rw [h0] at h
    simpa using h.symm
  have hfg : ∃ (m : ℕ) (ξ : Fin m → gen (aux_sym_104 θ lam y)), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤ :=
    ⟨_, _, intermediate_field_eq_lem_6 (aux_sym_104 θ lam y)⟩
  obtain ⟨h_step_43780, h_step_3091, h_step_37870⟩ :=
    AuxNs4535.derivation_sum_ne_zero_of_intermediate_field_lem (gen (aux_sym_104 θ lam y)) hfg hE V z h_step_20476 hinj h_step_44985
  have hK : (⊤ : IntermediateField ℚ (gen (aux_sym_104 θ lam y))).FG :=
    ⟨Finset.univ.image (aux_sym_313 (aux_sym_104 θ lam y)), by simpa using intermediate_field_eq_lem_6 (aux_sym_104 θ lam y)⟩
  obtain ⟨d', aux_sym_4505, J, -, h_step_35628, h_step_24572⟩ := AuxNs4535.derivation_matrix_ne_zero_of_intermediate_field_lem hK V z h_step_43780 h_step_3091 h_step_37870
  have hd : d' = d := by
    have h1 := Module.finrank_eq_card_basis aux_sym_1508
    have h2 := Module.finrank_eq_card_basis aux_sym_4505
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst hd
  have hP := det_ne_zero_lem_21 aux_sym_1508 aux_sym_4505
  have hm : ∀ s, (Matrix.of fun i t => ∑ l, V (J s i) l * aux_sym_4505 t (z l)).det =
      aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 (J s) * (aux_sym_1508.toMatrix aux_sym_4505).det :=
    fun s => matrix_det_of_derivation_lem_6 V z aux_sym_1508 aux_sym_4505 (J s)
  refine ⟨J, fun h => h_step_35628 (by rw [hm, h, zero_mul]), ?_⟩
  have h_step_55675 : (fun s : Fin _ => aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 (J s.succ) / aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 (J 0)) =
      fun s => (Matrix.of fun i t => ∑ l, V (J s.succ i) l * aux_sym_4505 t (z l)).det /
        (Matrix.of fun i t => ∑ l, V (J 0 i) l * aux_sym_4505 t (z l)).det := by
    funext s
    rw [hm, hm, mul_div_mul_right _ _ hP]
  rw [h_step_55675]
  exact h_step_24572

end AuxNs3019.AuxNs3294.AuxNs6077
