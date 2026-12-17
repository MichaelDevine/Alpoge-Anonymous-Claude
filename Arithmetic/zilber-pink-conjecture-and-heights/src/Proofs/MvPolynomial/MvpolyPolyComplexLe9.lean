import Proofs.MvPolynomial.MvpolyMatrixRingHom40
import Proofs.MvPolynomial.MvpolyPolyComplexEq7
import Proofs.MvPolynomial.MvpolyMatrixDet216
import Proofs.MvPolynomial.MvpolyPolyMatrixEq86

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_6445.AuxNs2714
open aux_sym_6671 MvPolynomial
open aux_sym_10278 (aux_sym_4509 AuxNs5727)
open aux_sym_10278.J (aux_iff_lem_1079)
variable {D : AuxStruct54} {κ : Type} [Fintype κ] {k : ℕ} {a b : aux_sym_3583 D.n ℝ → κ → ℂ}

theorem aux_sym_94 {r w : ℕ} {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} (W : AuxStruct23.aux_sym_7418 D 3 θ w) (d : aux_sym_9049 D k b) :
    ∃ C : ℝ, ∀ y ∈ D.X, ∀ i, ‖θ y i‖ ^ k ≤ C * ‖b y‖ ^ w := by
  choose C hC using fun i => d.2 w (fun y => θ y i ^ k) (mul_comm w k ▸ (W.2 k _).2 ⟨X i ^ k, isHomogeneous_X_pow i k, by simp⟩)
  obtain ⟨C', h⟩ := Finite.exists_le C
  exact ⟨C', fun y m i => (norm_pow _ _).ge.trans ((hC i y m).trans (mul_le_mul_of_nonneg_right (h i) (by positivity)))⟩
theorem aux_sym_9049.aux_sym_82 (aux_sym_10261 : auxDef_369) (d : aux_sym_9049 D k b) {y} (m : y ∈ D.X) : b y ≠ 0 := fun z => by
  obtain ⟨r, θ, 𝒯, B⟩ := aux_sym_10261 D 3 (by decide) dvd_rfl
  obtain ⟨w, W⟩ := B.full
  obtain ⟨C, h⟩ := aux_sym_94 W d
  refine B.model.ne y m (funext fun i => norm_eq_zero.1 (pow_eq_zero_iff d.1.ne' |>.1 (le_antisymm ?_ (by positivity))))
  simpa [z, W.1.ne'] using h y m i
theorem complex_eq_lem_124 (lv : F.aux_sym_3085) (aux_sym_10261 : auxDef_369) (it : AuxStruct23.AuxNs2474) (ho : AuxStruct23.complexContinuousNormDef_2) {Γ Y} (L : AuxNs5727 D Γ Y)
    (h : ∀ i, aux_sym_4509 D Γ 1 k (a · i) ∧ aux_sym_4509 D Γ 1 k (b · i)) (d : aux_sym_9049 D k b) (e : ∀ y ∈ D.X, ∀ i j, a y i * b y j = a y j * b y i) :
    ∃ t : ℂ, ∀ y ∈ D.X, a y = t • b y := by
  simp only [aux_iff_lem_1079] at h
  obtain ⟨r, θ, 𝒯, B⟩ := aux_sym_10261 D 3 (by decide) dvd_rfl
  obtain ⟨w, W⟩ := B.full
  have I := fun j u m => it D 3 _ θ 𝒯 (by decide) dvd_rfl B w j Γ u m W ⟨L.1, ⟨L.2.1.ne'⟩⟩
  have n := fun y => aux_sym_9049.aux_sym_82 aux_sym_10261 d (y := y)
  obtain ⟨C, hC⟩ := aux_sym_94 W d
  have aux_sym_2926 : ∀ i, ∃ c : ℝ, ∀ y ∈ D.X, ‖a y i‖ ≤ max 1 c * ‖b y‖ := fun i => by
    obtain ⟨P, m, p⟩ := I k (fun y => a y i ^ w) ((AuxStruct23.aux_sym_5355 D).pow_mem (h i).1.1 w) fun γ g y u =>
      (congrArg (· ^ w) ((h i).1.2 γ g y u)).trans (by ring)
    refine (aux_sym_8370 m (max 1 C)).imp fun c hc y u => ?_
    have ρ := norm_pos_iff.2 (n y u)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((‖b y‖ : ℂ) ^ w)⁻¹ d.1
    have q : ‖s‖ ^ k = (‖b y‖ ^ w)⁻¹ := by rw [← norm_pow, hs, norm_inv, norm_pow, Complex.norm_real, norm_norm]
    have := hc _ ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => aux_sym_638 d.1 (by
      rw [Pi.smul_apply, norm_smul, mul_pow, q, inv_mul_le_iff₀' (by positivity)]; exact hC y u j)) _ (p s y u)
    rw [norm_mul, norm_pow, norm_pow, q, ← div_eq_inv_mul, ← div_pow] at this
    exact (div_le_iff₀ ρ).1 (aux_sym_638 W.1 this)
  choose c hc using aux_sym_2926
  obtain ⟨c', l⟩ := Finite.exists_le c
  choose α dα eα using fun i => (h i).1.1.1
  choose β h_step_27517 eβ using fun i => (h i).2.1.1
  obtain ⟨φ, h_step_7180, h_step_34247⟩ := aux_sym_10745 dα h_step_27517 (Set.forall_mem_image.2 fun y u => (Function.ne_iff.1 (n y u)).imp fun i v => (eβ i y u).symm.trans_ne v)
    (Set.forall_mem_image.2 fun y u i j => by rw [← eα i y u, ← eα j y u, ← eβ i y u, ← eβ j y u]; exact e y u i j)
  have f : ∀ y ∈ D.X, a y = φ (D.co D.y₀ y) • b y := fun y u => funext fun i =>
    (eα i y u).trans ((h_step_34247 _ ⟨y, u, rfl⟩ i).trans (congrArg _ (eβ i y u).symm))
  have H : D.aux_sym_8435 fun y => φ (D.co D.y₀ y) := ⟨φ, h_step_7180, fun _ _ => rfl⟩
  obtain ⟨P, m, p⟩ := I 0 _ ⟨H, max 1 c', 0, fun y u => by
      rw [pow_zero, mul_one, ← mul_le_mul_iff_left₀ (norm_pos_iff.2 (n y u)), ← norm_smul, ← f y u]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (hc i y u).trans (by gcongr; exact l i)⟩ fun γ g y u => by
    have v := AuxStruct23.aux_sym_9938 lv (L.1 g) u
    obtain ⟨i, z⟩ := Function.ne_iff.1 (n _ v)
    refine mul_right_cancel₀ z ((congrFun (f _ v) i).symm.trans (((h i).1.2 γ g y u).trans ?_))
    show _ * a y i = _
    rw [show b (aux_sym_47 γ y) i = _ * b y i from (h i).2.2 γ g y u, show a y i = _ * b y i from congrFun (f y u) i]
    ring
  refine ⟨φ (D.co D.y₀ D.y₀), fun y u => (f y u).trans (congrArg (· • _) (isPreconnected_connectedComponentIn.constant_of_mapsTo
    (Polynomial.finite_setOfPred_isRoot (m.map (eval 0)).ne_zero).isDiscrete ((ho D).2.1 _ H).1 (fun x v => ?_) u
      (mem_connectedComponentIn D.mem)))⟩
  simpa using p 0 x v
theorem aux_sym_5205 (lv : F.aux_sym_3085) (aux_sym_10261 : auxDef_369) (it : AuxStruct23.AuxNs2474) (ho : AuxStruct23.complexContinuousNormDef_2) : complexDef_605 := fun _ _ _ _ _ _ _ => complex_eq_lem_124 lv aux_sym_10261 it ho

end aux_sym_4729.aux_sym_6445.AuxNs2714
