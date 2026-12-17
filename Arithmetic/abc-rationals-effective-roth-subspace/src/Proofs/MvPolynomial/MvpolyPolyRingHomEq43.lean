import Proofs.MvPolynomial.MvpolyPolyAlgHom53
import Proofs.MvPolynomial.MvpolyPolyMatrix138

noncomputable section
namespace aux_sym_4781.AuxNs1710.aux_sym_7744
open aux_sym_5167
open D Polynomial

variable {F : Type} [Field F]

private theorem eval_eq_lem_105 {K : Type} [Field K] (P : AuxStruct153 K) (s : K) :
    (aux_sym_3584 P).eval s = MvPolynomial.eval ![1, s] P := by
  have key : (Polynomial.evalRingHom s).comp aux_sym_3584 = MvPolynomial.eval ![1, s] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [aux_sym_3584]
    · intro i
      fin_cases i <;> simp [aux_sym_3584]
  exact RingHom.congr_fun key P

private theorem aux_sym_4309 {K : Type} [Field K] (g : Fin 2 → AuxStruct153 K) (v : Fin 2 → K) (P : AuxStruct153 K) :
    MvPolynomial.eval v (MvPolynomial.aeval g P) =
        MvPolynomial.eval (fun i => MvPolynomial.eval v (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem mvpoly_eq_zero_of_alg_hom_eval_lem {D : ℕ} {Δ Φ : AuxStruct153 F} (hΔ : Δ.IsHomogeneous D) (h_step_36501 : Δ ≠ 0)
    (hz : ∀ x z : AlgebraicClosure F, x ≠ 0 ∨ z ≠ 0 →
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Δ) = 0 →
        MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Φ) ≠ 0)
    {h : AuxStruct153 F} (h1 : h ∣ Δ) (h2 : h ∣ Φ) : h.totalDegree = 0 := by
  by_contra aux_sym_8921
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin 2)
      (algebraMap F (AlgebraicClosure F))) :=
    MvPolynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
  set Δ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Δ with h_step_49070
  set Φ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Φ with h_step_43071
  set h' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) h with hh'
  have h_step_45935 : Δ' ≠ 0 := fun h0 => h_step_36501 (hinj (by rw [← h_step_49070, h0, map_zero]))
  have h_step_16212 : Δ'.IsHomogeneous D := hΔ.map _
  have h_step_5920 : aux_sym_3584 Δ' ≠ 0 := fun h0 =>
    h_step_45935 (eq_of_mvpoly_lem_57 h_step_16212 (MvPolynomial.isHomogeneous_zero _ _ D) (by rw [h0, map_zero]))
  obtain ⟨c, hc⟩ : ∃ c, (aux_sym_3584 Δ').eval c ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h_step_5920 (Polynomial.funext fun r => by simp [hc r])
  rw [eval_eq_lem_105] at hc
  set g : Fin 2 → AuxStruct153 (AlgebraicClosure F) :=
    ![MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1] with hg
  have h_step_14939 : ∀ P : AuxStruct153 (AlgebraicClosure F),
      MvPolynomial.aeval ![MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 0, MvPolynomial.X 0]
        (MvPolynomial.aeval g P) = P := by
    intro P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    conv_rhs => rw [← MvPolynomial.aeval_X_left_apply P]
    congr 2
    funext i
    fin_cases i <;> simp [hg]
  have hgh : ∀ i, (g i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have h_step_52627 : (MvPolynomial.aeval g Δ').IsHomogeneous (1 * D) := h_step_16212.aeval g hgh
  have aux_sym_3145 : MvPolynomial.eval ![0, 1] (MvPolynomial.aeval g Δ') ≠ 0 := by
    have aux_sym_1515 : (fun i => MvPolynomial.eval ![0, 1] (g i)) = ![1, c] := by
      funext i
      fin_cases i <;> simp [hg]
    rw [aux_sym_4309, aux_sym_1515]
    exact hc
  have hdvd : MvPolynomial.aeval g h' ∣ MvPolynomial.aeval g Δ' :=
    map_dvd _ (map_dvd (MvPolynomial.map (algebraMap F (AlgebraicClosure F))) h1)
  have hpos : (MvPolynomial.aeval g h').totalDegree ≠ 0 := by
    intro h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have aux_sym_5060 : h' = MvPolynomial.C ((MvPolynomial.aeval g h').coeff 0) := by
      rw [← h_step_14939 h', h0]
      simp
    have hC : h = MvPolynomial.C (h.coeff 0) := hinj (by
      rw [← hh', aux_sym_5060, MvPolynomial.map_C]
      congr 1
      simpa [hh', MvPolynomial.coeff_map] using
          (congrArg (fun p : AuxStruct153 (AlgebraicClosure F) => p.coeff 0) aux_sym_5060).symm)
    exact aux_sym_8921 (by rw [hC, MvPolynomial.totalDegree_C])
  have hle := mvpoly_poly_le_of_eval_lem h_step_52627 aux_sym_3145 hdvd
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (aux_sym_3584 (MvPolynomial.aeval g h')) (fun hd => by
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 hd.le
    omega)
  have aux_sym_2202 : (fun i => MvPolynomial.eval ![1, t] (g i)) = ![t, 1 + c * t] := by
    funext i
    fin_cases i <;> simp [hg]
  have aux_sym_6647 : MvPolynomial.eval ![t, 1 + c * t] h' = 0 := by
    rw [← aux_sym_2202, ← aux_sym_4309, ← eval_eq_lem_105]
    exact ht
  have hnz : t ≠ 0 ∨ 1 + c * t ≠ 0 := by
    by_cases aux_sym_9449 : t = 0
    · right
      simp [aux_sym_9449]
    · exact Or.inl aux_sym_9449
  obtain ⟨q, hq⟩ := h1
  obtain ⟨r, hr⟩ := h2
  refine hz t (1 + c * t) hnz ?_ ?_
  · rw [h_step_49070, hq, map_mul, map_mul, ← hh', aux_sym_6647, zero_mul]
  · rw [h_step_43071, hr, map_mul, map_mul, ← hh', aux_sym_6647, zero_mul]

end aux_sym_4781.AuxNs1710.aux_sym_7744
