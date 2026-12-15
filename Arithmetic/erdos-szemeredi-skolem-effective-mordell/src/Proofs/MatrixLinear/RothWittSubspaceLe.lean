module
public import Proofs.MatrixLinear.RothMvpolyPoly1302
public import Proofs.WittSubspace.RothWittSubspaceEqPart4
public import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
import Proofs.WittSubspace.PolynomialRingsNs1992TensorLiouvilleEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private theorem witt_subspace_le_of_submodule_lem_8 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (CoreArithmeticNs16 K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

theorem matrix_linear_prop_of_mvpoly_poly_lem_450 (hB : MvpolyPolyTotDegStruct44) {p : ℕ} [Fact p.Prime] {n k R K e H δ t₀ : ℕ}
    {c lam s γ₀ : ℝ} {F : MvPolynomial (Fin 2) ℤ} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)}
    {f : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)} {τ : PolynomialRingsStruct234 R → ℝ} (hn : 1 ≤ n) (core_arithmetic_eq_zero_lem_46 : f ≠ 0)
    (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H) (hk : 5 * H + e ≤ k) (hQ : Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 e)
    (h_eq_hyp_4562 : IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) f ∈ IsIdealSuppAbsExistsPred p c Q)
    (h0 : ∀ I : CombinatoricsGraphNs4 (wittPrimeDef_20 n), deg_ne_lem p 1 I ≤ c →
      ∃ P ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F) τ (IsMvpolyPolyPropPred64 γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyDef_512 R j f)) ^
            absDef_68 R (n - 1) K (3 * H) t₀ j f) 1,
        primeDef_244 p n R (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K * D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q) - P ∈
          submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (K + e) (mvpolyPolyDef_1302 p n R F) *
            IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (K + e))
    (h_le_hyp_8702 : τ (Sum.inl 0) ≤ (1 + s) * lam) (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) :
    IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      null p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F) τ (IsMvpolyPolyPropPred64 γ₀ (lam * (4 * H * (1 + s))))
        (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyDef_512 R j f)) ^
          absDef_68 R (n - 1) K (3 * H) t₀ j f) 2 := by
  have h_le_hyp_14672 : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have core_arithmetic_le_lem_1142 : 0 < n := hn
  have h_step_hyp_27370 : ∀ l : PolynomialRingsStruct234 R, IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X l) =
      X (⟨(l, 0), core_arithmetic_le_lem_1142⟩ : ConvexMeasureNs106 fun _ : PolynomialRingsStruct234 R => n) ^ p ^ (n - 1) := fun l => by
    rw [IsPolynomialRingsExistsPred102, aeval_X, PolynomialRingsNs1992.witt_coeff_le_lem_6 (p := p) (dep := fun _ : PolynomialRingsStruct234 R => n) ⟨(l, 0), core_arithmetic_le_lem_1142⟩]
    rfl
  have h_zmod_eq_hyp_14 : ∀ ω : PolynomialRingsStruct234 R → ℝ,
      IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        submoduleAbsDef_16 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) ω (((2 * H : ℕ) : ℝ) * (ω (Sum.inl 0) + ω (Sum.inl 1))) :=
    fun ω => by
      rw [map_mul]
      exact supp_abs_exists_lem_4 (witt_subspace_mem_lem_150 (witt_subspace_mem_of_prime_lem_26 ω (l := Sum.inl 0) hn) (witt_subspace_mem_of_prime_lem_26 ω (l := Sum.inl 1) hn)) _
  have h_eq_hyp_2418 : ∀ g : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p), primeDef_244 p n R (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) g) =
      IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (rename (mvpolyPolyDef_292 R) g) := fun g => by
    have h : (primeDef_244 p n R).comp (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) =
        (IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p)).comp (rename (mvpolyPolyDef_292 R)) := by
      refine algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, h_step_hyp_27370,
        IsPolynomialRingsExistsPred102, aeval_X, PolynomialRingsNs1992.witt_coeff_le_lem_6 (p := p) (dep := wittPrimeDef_20 n) ⟨(i, 0), core_arithmetic_le_lem_1142⟩, map_pow, primeDef_244]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    exact DFunLike.congr_fun h g
  have h_step_hyp_34348 : ∀ {γ : ℝ} {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)}, P ∈ IsSubmoduleAbsLePred p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ →
      primeDef_244 p n R P ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ := fun hP =>
    WittSubspaceNs372.witt_subspace_mem_lem_462 (φ := mvpolyPolyDef_292 R) (fun _ => rfl) hP
  have hmono : ∀ {γ γ' : ℝ} {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n}, γ ≤ γ' →
      P ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ →
      P ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ' := fun h hP =>
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hP a ha).trans h
  have core : ∀ a : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p), a.totalDegree ≤ 4 * H →
      primeDef_244 p n R (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (a * (X 1 ^ (H - δ) * f))) ∈
        (submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F) ⊔
          null p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F) τ (IsMvpolyPolyPropPred64 γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyDef_512 R j f)) ^
              absDef_68 R (n - 1) K (3 * H) t₀ j f) 1) *
          IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
    intro a ha
    have hfe : IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) f ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 δ :=
      witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => hn) hf
    have h_mem_hyp_2074 := submodule_abs_exists_lem_22 hQ hfe h_eq_hyp_4562
    set c₀ := IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (a * (X 1 ^ (H - δ) * f)) =
        c₀ * IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) f = B at h_mem_hyp_2074 ⊢
    induction h_mem_hyp_2074 using Submodule.span_induction with
    | zero => rw [mul_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add c₀, map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := primeDef_244 p n R (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1 ^ (H - δ - K) * a) * A) with hC
      have deriv_coeff_nat_deg_le_lem_6 : (X 1 : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) ^ (H - δ) = X 1 ^ K * X 1 ^ (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : primeDef_244 p n R (c₀ * (D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q * A)) =
          primeDef_244 p n R (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K * D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q) * C := by
        rw [hC, ← map_mul (primeDef_244 p n R), hc₀, deriv_coeff_nat_deg_le_lem_6]
        congr 1
        simp only [map_mul, map_pow]
        ring
      have h_step_hyp_45570 : C ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine h_step_hyp_34348 (supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 (witt_subspace_mem_lem_190 (matrix_linear_mem_of_mvpoly_poly_lem_12 (fun _ => hn)
          (m := H - δ - K + 4 * H) ?_) hA) b hb).trans ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel (primeDef_244 p n R (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K *
        D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q)) P, add_mul]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := matrix_linear_mem_of_submodule_lem_122 hR h_step_hyp_45570
        have h2 : submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (K + e) (mvpolyPolyDef_1302 p n R F) *
            IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F) *
              IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k :=
          witt_subspace_le_of_submodule_lem_8 (artin_galois_le_of_prime_lem_20 _ (by omega)) fun x hx => hmono (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this) hx
        exact witt_subspace_le_of_submodule_lem_8 le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (hmono ?_ h_step_hyp_45570)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (MatrixLinearNs370.AlgClosureLoc6 p) f δ H core_arithmetic_eq_zero_lem_46 hf (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
            {IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (mvpolyPolyDef_292 R w)) ^ (3 * H)} ⊔
          submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F) ⊔
          null p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F) τ (IsMvpolyPolyPropPred64 γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyDef_512 R j f)) ^
              absDef_68 R (n - 1) K (3 * H) t₀ j f) 1) *
          IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
    intro w a b ha hb hw
    have hE : IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
        primeDef_244 p n R (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (a * (X 1 ^ (H - δ) * f))) +
          IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (mvpolyPolyDef_292 R w)) ^ (3 * H) *
            primeDef_244 p n R (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) b) := by
      have e1 : IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
          primeDef_244 p n R (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [h_eq_hyp_2418]
        simp only [map_pow, map_mul, rename_X]
        rfl
      have e2 : primeDef_244 p n R (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X w ^ (3 * H))) =
          IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (mvpolyPolyDef_292 R w)) ^ (3 * H) := by
        rw [h_eq_hyp_2418]
        simp only [map_pow, rename_X]
      rw [e1, hw, map_add, map_add, map_mul (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) b, map_mul (primeDef_244 p n R), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _ (witt_subspace_le_of_submodule_lem_8 (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (hmono ?_ (h_step_hyp_34348 (matrix_linear_mem_of_mvpoly_poly_lem_12 (fun _ => hn) hb)))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  have h_step_hyp_7792 : IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k :=
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 (h_zmod_eq_hyp_14 1) a ha).le.trans (by
      simp only [Pi.one_apply]
      push_cast
      nlinarith)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_step_hyp_7792, ?_⟩, ?_⟩)
  · refine supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 (h_zmod_eq_hyp_14 τ) a ha).le.trans ?_
    show ((2 * H : ℕ) : ℝ) * (τ (Sum.inl 0) + τ (Sum.inl 1)) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h_le_hyp_8702 hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p)
          (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyDef_512 R 1 (Sum.inl 0))) ^
            absDef_68 R (n - 1) K (3 * H) t₀ 1 (Sum.inl 0) =
          IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (mvpolyPolyDef_292 R 0)) ^ (3 * H) := by
        show IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 0))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p)
          (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyDef_512 R 1 (Sum.inl 1))) ^
            absDef_68 R (n - 1) K (3 * H) t₀ 1 (Sum.inl 1) =
          IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (mvpolyPolyDef_292 R 1)) ^ (3 * H) := by
        show IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have hU : IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p)
          (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyDef_512 R 1 (Sum.inr e'))) ^
            absDef_68 R (n - 1) K (3 * H) t₀ 1 (Sum.inr e') = 1 := pow_zero _
      have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
        (1 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n)) h_step_hyp_7792
      rw [one_mul] at h1
      simp only [hU]
      exact witt_subspace_le_of_submodule_lem_8 (le_sup_left.trans le_sup_left) le_rfl h1

end Arithmetic2.Roth
