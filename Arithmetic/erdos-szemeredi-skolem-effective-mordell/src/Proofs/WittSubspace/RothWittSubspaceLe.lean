module
public import Proofs.MatrixLinear.RothMvpolyPoly1302
public import Proofs.WittSubspace.RothWittSubspaceEqPart4
import Proofs.WittSubspace.PolynomialRingsNs1992TensorLiouvilleEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private theorem witt_subspace_le_of_submodule_lem_8 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (CoreArithmeticNs16 K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

theorem mvpoly_poly_eq_of_prime_lem_24 {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (B : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) :
    primeDef_244 p n R (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K * B) =
      IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (PolynomialRingsStruct234 R) ℤ)) ^ K *
        primeDef_244 p n R B := by
  have core_arithmetic_le_lem_1142 : 0 < n := hn
  have hu : primeDef_244 p n R (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1)) =
      IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 1)) := by
    rw [IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, PolynomialRingsNs1992.witt_coeff_le_lem_6 (p := p) (dep := wittPrimeDef_20 n) ⟨((1 : Fin 2), 0), core_arithmetic_le_lem_1142⟩,
      PolynomialRingsNs1992.witt_coeff_le_lem_6 (p := p) (dep := fun _ : PolynomialRingsStruct234 R => n) ⟨((Sum.inl 1 : PolynomialRingsStruct234 R), 0), core_arithmetic_le_lem_1142⟩]
    simp only [map_pow, primeDef_244]
    exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
  rw [map_mul, map_pow, hu, map_X]

theorem witt_subspace_prop_of_witt_mvpoly_lem_6 (hS : IsMvpolyPolyPrimeLePred28) (hY : IsMvpolyPolySubmoduleLePred4) (hE : IsMvpolyPolySubmoduleLePred2) (core_arithmetic_eq_lem_23628 : IsWittPrimeCoeffNeZeroPred10) (h5 : IsWittPrimeLePred6)
    {p : ℕ} [Fact p.Prime] {n d k R K g e t₀ ν : ℕ} {lam s M γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)} {τ : PolynomialRingsStruct234 R → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (h_finite_hyp_214 : ∀ j < n, (wittIdealPrimeDef p n F).coeff j = (∏ i, wittWittPrimeDef p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 e)
    (h_lt_hyp_282 : ∀ i, Q ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (h_mem_hyp_4110 : R * (K + e) ≤ k) (ht₀ : 3 ≤ t₀) (val_fld_4140 : 0 ≤ lam) (hs : 0 ≤ s)
    (hM : 0 ≤ M) (h_log_hyp_324 : M ≤ d * (1 + s)) (hτ : ∀ l, 0 ≤ τ l) (h_le_hyp_8702 : τ (Sum.inl 0) ≤ (1 + s) * lam)
    (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) (hτ2 : τ (Sum.inl 2) ≤ M * lam)
    (I : CombinatoricsGraphNs4 (wittPrimeDef_20 n)) (hI : (t₀ : ℝ) + deg_ne_lem p 1 I ≤ ν) :
    ∃ P ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F) τ
        (IsMvpolyPolyPropPred64 (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) γ₁)
        (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyDef_512 R j f)) ^
          absDef_68 R (n - 1) K g t₀ j f) 1,
      primeDef_244 p n R (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K * D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q) - P ∈
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (K + e) (mvpolyPolyDef_1302 p n R F) *
          IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (K + e) := by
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
    rw [witt_subspace_eq_of_witt_prime_lem_4 h_finite_hyp_214]
    have h_ne_zero_hyp_922 := core_arithmetic_eq_lem_23628 p n d t₀ α β (D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q) ((e : ℝ) - deg_ne_lem p 1 I) hn hd hprim hind h_step_hyp_47186 h_discr_eq_hyp_4
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ h_ne_zero_hyp_922
  have h_step_hyp_17542 : IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (K : ℝ) := by
    rw [← map_pow]
    exact witt_subspace_mem_of_mvpoly_poly_lem_142 h0 (isHomogeneous_X_pow _ _)
  have h_step_hyp_12108 := witt_subspace_mem_lem_150 h_step_hyp_17542 h_step_hyp_47186
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ R F _ _ lam s M τ hn hd hF h_step_hyp_12108 (by push_cast; linarith) hA val_fld_4140 hs hM
    h_log_hyp_324 hτ h_le_hyp_8702 hτ1 hτ2
  rw [Nat.cast_add] at hP hR
  obtain ⟨hP', h_step_hyp_1450⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, h_step_hyp_37492⟩ := Submodule.mem_inf.1 hP'
  refine ⟨P, ?_, hR⟩
  have h_mem_hyp_1110 : P ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k : ℝ) :=
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hP1 a ha).trans hk'
  have h_le_hyp_8260 : (K : ℝ) + ((e : ℝ) - deg_ne_lem p 1 I) ≤ (K : ℝ) + e := by linarith
  have h_mem_hyp_1184 : P ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) :=
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h_step_hyp_37492 a ha).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left h_le_hyp_8260 (by linarith)) _) val_fld_4140)
  have h_step_hyp_43784 : primeDef_244 p n R (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K * D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q) - P ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F) * IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k :=
    witt_subspace_le_of_submodule_lem_8 (artin_galois_le_of_prime_lem_20 _ hk) (fun x hx => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hx a ha).trans hk') hR
  have hB : primeDef_244 p n R (D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q) ∈
      IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((k - K : ℕ) : ℝ) := by
    have hle : (e : ℝ) - deg_ne_lem p 1 I ≤ ((k - K : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      linarith
    exact WittSubspaceNs372.witt_subspace_mem_lem_462 (φ := mvpolyPolyDef_292 R) (fun _ => rfl)
      (supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 h_step_hyp_47186 a ha).le.trans hle)
  have h_ne_zero_hyp_810 : P ∈ (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
      {IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (PolynomialRingsStruct234 R) ℤ)) ^ K} ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F)) * IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
    have h1 := hY p n k R K F _ hn (by omega) hB
    rw [← mvpoly_poly_eq_of_prime_lem_24 hn] at h1
    have h2 := sub_mem h1 (witt_subspace_le_of_submodule_lem_8 le_sup_right le_rfl h_step_hyp_43784)
    rwa [sub_sub_cancel] at h2
  have hg : ((t₀ - 2 : ℕ) : ℝ) + 1 = (t₀ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h_tot_deg_le_hyp_60 : P ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((K : ℝ) + e) ⊓
      IsSubmoduleAbsLePred4 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_618 R) (((t₀ - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, h_step_hyp_1450⟩
  have h_exp_eq_hyp_8 : ∀ e' : Fin R, ((e' : ℕ) + 1 : ℝ) * ((K : ℝ) + e) ≤ k := fun e' => by
    have h1 : ((e' : ℕ) + 1) * (K + e) ≤ k := (Nat.mul_le_mul_right _ e'.isLt).trans h_mem_hyp_4110
    exact_mod_cast h1
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_mem_hyp_1110, h_mem_hyp_1184⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)⟩)
  · exact witt_subspace_le_of_submodule_lem_8 le_sup_left le_rfl h_ne_zero_hyp_810
  · have hU : IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p)
        (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyDef_512 R 0 (Sum.inl 1))) ^
          absDef_68 R (n - 1) K g t₀ 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n)) h_mem_hyp_1110
    rw [one_mul] at h1
    simp only [hU]
    exact witt_subspace_le_of_submodule_lem_8 (le_sup_left.trans le_sup_left) le_rfl h1
  · exact witt_subspace_le_of_submodule_lem_8 le_sup_left le_rfl (hE p n k R F (t₀ - 2) e' _ P hn (h_exp_eq_hyp_8 e') h_tot_deg_le_hyp_60)

end Arithmetic2.Roth
