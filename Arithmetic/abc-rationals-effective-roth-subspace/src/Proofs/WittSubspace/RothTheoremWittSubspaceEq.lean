import Proofs.WittSubspace.RothTheoremWittPrime20
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private theorem witt_subspace_eq_of_witt_prime_lem_8 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ}
    {n : ℕ} {f g : WittVector p (CoreArithmeticNs16 K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    idealWittPrimeDef p K dep n f t = idealWittPrimeDef p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) :=
    MvPolynomial.algHom_ext fun v => by
      simp only [ev, aeval_X]
      exact h v.1.2 v.2
  rw [idealWittPrimeDef, idealWittPrimeDef, he]

private theorem witt_subspace_mem_lem_182 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoreArithmeticNs16 K dep}
        (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) : Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

private theorem matrix_linear_le_of_prime_lem_40 {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (h : k ≤ k') : submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r := by
  have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
  exact Submodule.map_mono (inf_le_inf_left _ fun x hx => witt_subspace_mem_lem_182 hk hx)

private theorem witt_subspace_le_of_submodule_lem_8 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ}
    {M N M' N' : Submodule K (CoreArithmeticNs16 K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

private theorem witt_subspace_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {n : ℕ} (K : ℕ) :
    primeDef_38 p n (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K) =
      IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K := by
  have hu : primeDef_38 p n ((threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1).coeff 0) =
      (threeSiteGhzOrWittVar p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1).coeff 0 := by
    have := congrArg (fun w => WittVector.coeff w 0)
      (WittSubspaceNs372.witt_eq_lem_10 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (φ := Fin.castSucc)
        (dep := fun _ : Fin 3 => n) (h_step_hyp_6540 := wittPrimeDef_20 n) (fun _ => rfl) 1)
    simp only [WittVector.map_coeff] at this
    exact this
  rw [map_pow, IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow, hu]

theorem witt_subspace_prop_of_witt_mvpoly_lem_28 (hS : IsMvpolyPolyPrimeLePred34) (core_arithmetic_eq_lem_23628 : IsWittPrimeCoeffNeZeroPred2)
    (h5 : IsWittPrimeLePred2) {p : ℕ} [Fact p.Prime]
    {n d k K g e t₀ ν : ℕ} {κ lam s γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)} {τ : Fin 3 → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (h_finite_hyp_214 : ∀ j < n, (wittIdealPrimeDef p n F).coeff j = (∏ i, wittWittPrimeDef p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 e)
    (h_lt_hyp_282 : ∀ i, Q ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (hκ : 0 ≤ κ) (val_fld_4140 : 0 ≤ lam)
        (hs : 0 ≤ s)
    (h_le_hyp_8702 : 0 ≤ τ 0) (h_le_hyp_8384 : τ 0 ≤ (1 + s) * lam) (hτ1 : 0 ≤ τ 1) (h_le_hyp_11068 : τ 1 ≤ (1 + s) * lam)
    (hτ2 : 0 ≤ τ 2) (h_le_hyp_5944 : τ 2 ≤ (d * (1 + s) - κ) * lam)
    (I : CombinatoricsGraphNs4 (wittPrimeDef_20 n)) (hI : (t₀ : ℝ) + deg_ne_lem p 1 I ≤ ν) :
    ∃ P ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyMvpolyDef_270 p n F) τ
        (IsMvpolyPolyPropPred64 (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) γ₁)
            (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (IsMvpolyPolyPropPred188 j f)) ^ IsMvpolyPolyPropPred134 K
            g j f) 1,
      primeDef_38 p n
          (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K * D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q) - P ∈
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (K + e) (mvpolyPolyMvpolyDef_270 p n F) * IsSubmoduleAbsLePred p (fun _ : Fin 3 => n)
            (MatrixLinearNs370.AlgClosureLoc6 p) 1 (K + e) := by
  have h0 : ∀ l, 1 ≤ wittPrimeDef_20 n l := fun _ => hn
  have h_step_hyp_53686 : 0 ≤ deg_ne_lem p 1 I := witt_subspace_le_lem_98 (fun _ => zero_le_one) I
  have hk' : (K : ℝ) + e ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h_discr_eq_hyp_4 : ∀ i, D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q ∈
      idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n (α i) (β i)) (t₀ : ℝ) := by
    intro i
    have := h5 p n (α i) (β i) Q ν ((ν : ℝ) - t₀) I (h_lt_hyp_282 i) (by linarith)
    rwa [sub_sub_cancel] at this
  have h_step_hyp_47186 : D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((e : ℝ) - deg_ne_lem p 1 I) :=
    witt_subspace_mem_lem_86 I hQ
  have hA : IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K * D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q ∈
      idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittIdealPrimeDef p n F) (t₀ : ℝ) := by
    rw [witt_subspace_eq_of_witt_prime_lem_8 h_finite_hyp_214]
    have h_ne_zero_hyp_922 := core_arithmetic_eq_lem_23628 p n d t₀ α β (D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q)
        ((e : ℝ) - deg_ne_lem p 1 I) hn hd hprim hind h_step_hyp_47186 h_discr_eq_hyp_4
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ h_ne_zero_hyp_922
  have h_step_hyp_17542 : IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1
      (K : ℝ) := by
    rw [← map_pow]
    exact witt_subspace_mem_of_mvpoly_poly_lem_142 h0 (isHomogeneous_X_pow _ _)
  have h_step_hyp_12108 := witt_subspace_mem_lem_150 h_step_hyp_17542 h_step_hyp_47186
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ F _ _ κ lam s τ hn hF h_step_hyp_12108
      (by push_cast; linarith) hA hκ val_fld_4140 hs
    h_le_hyp_8702 h_le_hyp_8384 hτ1 h_le_hyp_11068 hτ2 h_le_hyp_5944
  rw [Nat.cast_add] at hP
  have h_le_hyp_8260 : (K : ℝ) + ((e : ℝ) - deg_ne_lem p 1 I) ≤ (K : ℝ) + e := by linarith
  refine ⟨P, ?_, witt_subspace_le_of_submodule_lem_8 le_rfl (fun x hx => witt_subspace_mem_lem_182 h_le_hyp_8260 hx) hR⟩
  have h_mem_hyp_1110 : P ∈ IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k : ℝ) :=
    witt_subspace_mem_lem_182 hk' (Submodule.mem_inf.1 hP).1
  have hE : (1 + s) * ((K : ℝ) + ((e : ℝ) - deg_ne_lem p 1 I)) ≤ (1 + s) * ((K : ℝ) + e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_mem_hyp_1184 : P ∈ IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - κ * ((t₀ : ℝ) - 1))) :=
    witt_subspace_mem_lem_182 (mul_le_mul_of_nonneg_left (by linarith) val_fld_4140) (Submodule.mem_inf.1 hP).2
  have val_fld_3162 : primeDef_38 p n (D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q) ∈ IsSubmoduleAbsLePred p (fun _ : Fin 3 => n)
      (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k : ℝ) :=
    WittSubspaceNs372.witt_subspace_mem_lem_462 (φ := Fin.castSucc) (fun _ => rfl)
      (witt_subspace_mem_lem_182 (by linarith) (supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 h_step_hyp_47186 a ha).le))
  have hcases : ∀ (M : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin 3 => n))
      (u : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin 3 => n),
      (u = IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K ∨ u = 1) →
      P ∈ (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {u} ⊔ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k
          (mvpolyPolyMvpolyDef_270 p n F) ⊔ M) *
        IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k : ℝ) := by
    intro M u hu
    rcases hu with rfl | rfl
    · have h1 : primeDef_38 p n
        (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K * D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q) ∈
          (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K} ⊔
            submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyMvpolyDef_270 p n F) ⊔ M) * IsSubmoduleAbsLePred p (fun _ : Fin 3 => n)
                (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k : ℝ) := by
        rw [map_mul, witt_subspace_eq_of_prime_lem_4]
        exact witt_subspace_le_of_submodule_lem_8 (le_sup_left.trans le_sup_left) le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) val_fld_3162)
      have h2 : primeDef_38 p n
          (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K * D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q) - P ∈
          (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K} ⊔
            submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyMvpolyDef_270 p n F) ⊔ M) * IsSubmoduleAbsLePred p (fun _ : Fin 3 => n)
                (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k : ℝ) :=
        witt_subspace_le_of_submodule_lem_8
            ((matrix_linear_le_of_prime_lem_40 (mvpolyPolyMvpolyDef_270 p n F) hk).trans (le_sup_right.trans le_sup_left))
          (fun x hx => witt_subspace_mem_lem_182 (h_le_hyp_8260.trans hk') hx) hR
      have h3 := sub_mem h1 h2
      rwa [sub_sub_cancel] at h3
    · have := Submodule.mul_mem_mul
        (Submodule.mem_span_singleton_self (1 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin 3 => n)) h_mem_hyp_1110
      rw [one_mul] at this
      exact witt_subspace_le_of_submodule_lem_8 (le_sup_left.trans le_sup_left) le_rfl this
  first | simp only [null] | skip
  refine Submodule.mem_sup_right
      (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_mem_hyp_1110, h_mem_hyp_1184⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩)
  refine hcases _ _ ?_
  fin_cases f <;> simp [IsMvpolyPolyPropPred188, IsMvpolyPolyPropPred134]

end ExplicitBounds.RothTheorem
