import Proofs.ArtinGalois.ComplexAnalyticNs108PrimeLt
import Proofs.ArtinGalois.CurveReductionValIff282
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L]

theorem witt_subspace_mem_lem_138 {σ : Type} {T : σ → L} {N : ℕ} (hN : 0 < N) {a : L} (h : (N : L) * a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) : a ∈ mvpolyPolyDef_588 T := by
  have MatrixLinearNs996 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have : a = (((N : ℚ)⁻¹ : ℚ) : L) * (N * a) := by push_cast; field_simp
  rw [this]
  exact mul_mem (CurveReduction.mvpoly_poly_mem_lem_24 T _) (CurveReduction.artin_galois_mem_lem_1018 h)

theorem mvpoly_poly_le_lem_312 (w : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : mvpolyPolyDef_574 w (finSuccEquiv n i) = w i := by simp [mvpolyPolyDef_574]

theorem CoreArithmeticNs1474.mono {I : CoreArithmeticNs30 g M m} {c₀ : MatrixLinearNs1568 g M} {T : Fin (n + 1) → L} {ξ : Fin m → L} {Y Y' : ℕ}
    {J : MvPolynomial (Fin (n + 1)) ℤ} {S : Set (MatrixLinearNs1090 g n m)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + g))} {ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint g}
    (h : CoreArithmeticNs1474 I c₀ T ξ Y J S Γ ρ) (hY : Y ≤ Y') : CoreArithmeticNs1474 I c₀ T ξ Y' J S Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  exact { h with
    size := ⟨h.size.1.trans hR, h.size.2.trans (Real.exp_le_exp.2 hR)⟩
    deg := h.deg.trans hY
    val_fld_2222 := fun w => let ⟨A, a, b⟩ := h.val_fld_2222 w; ⟨A, a.trans hR, b⟩ }

def sum_eq_lem_20 (l : ℕ) (c₀ : MatrixLinearNs1568 g M) (q : TensorLiouvilleUltraNs (g + g) (Fin m)) : (Fin m → ℂ) × (ArtinGaloisFramesNs g → ℂ) × (ArtinGaloisFramesNs g → ℂ) :=
  (q.2, subsetEqualIndicator l c₀ (lin_indep_iff_of_mvpoly_poly_lem q), subsetEqualIndicator l c₀ (matrix_linear_iff_of_mvpoly_poly_lem_2 q))

variable (G : GeneralPosition g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def GeneralPosition.x (i : Fin m) : G.K T ξ := ⟨ξ i, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))⟩
def GeneralPosition.a (a : ArtinGaloisFramesNs g) : G.K T ξ := ⟨G.U a, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨a, rfl⟩))⟩
def GeneralPosition.b (a : ArtinGaloisFramesNs g) : G.K T ξ := ⟨G.U' a, IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)⟩

theorem artin_galois_iff_lem_296 {c₀ : MatrixLinearNs1568 g M} {l : ℕ} {σ σ' : L ≃ₐ[CoreArithmeticNs98 T] L} {p p' : MatrixLinearNs1090 g n m}
    (h : IsPolynomialRingsPropPred40 G c₀ l T ξ (fun a => G.j (σ a)) p) (h' : IsPolynomialRingsPropPred40 G c₀ l T ξ (fun a => G.j (σ' a)) p') :
    tensor_liouville_le_lem_2 (G.K T ξ) σ = tensor_liouville_le_lem_2 (G.K T ξ) σ' ↔ sum_eq_lem_20 l c₀ p.2 = sum_eq_lem_20 l c₀ p'.2 := by
  constructor
  · intro e
    have e' : ∀ x : G.K T ξ, G.j (σ x) = G.j (σ' x) := fun x => congrArg G.j (DFunLike.congr_fun e x)
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
    · exact (h.2.1 i).trans ((e' (G.x T ξ i)).trans (h'.2.1 i).symm)
    · exact (h.2.2.2 a).1.symm.trans ((e' (G.a T ξ a)).trans (h'.2.2.2 a).1)
    · exact (h.2.2.2 a).2.symm.trans ((e' (G.b T ξ a)).trans (h'.2.2.2 a).2)
  · intro e
    refine IntermediateField.adjoin_algHom_ext (CoreArithmeticNs98 T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
    · exact (h.2.1 i).symm.trans ((congrFun (congrArg (·.1) e) i).trans (h'.2.1 i))
    · exact (h.2.2.1 k).trans (h'.2.2.1 k).symm
    · exact (h.2.2.2 a).1.trans ((congrFun (congrArg (·.2.1) e) a).trans (h'.2.2.2 a).1.symm)
    · exact (h.2.2.2 a).2.trans ((congrFun (congrArg (·.2.2) e) a).trans (h'.2.2.2 a).2.symm)
end

theorem artin_galois_eq_lem_7948 (hA : IsPolynomialRingsExistsPred286) {g M : ℕ} (lv : ConvexMeasureSitesNs g M) {c₀ : MatrixLinearNs1568 g M} {γ : IsMultiplicativeSpectrumPoint g} (hγ : γ ∈ artin_galois_exists_of_submodule_lem g M ∧ TensorLiouvilleNs68 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) {τ τ' : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (h0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0) (h' : τ' ∈ absDef_314 g) (h_deriv_hyp_28 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' c₀ ≠ 0)
    (e : subsetEqualIndicator l c₀ τ = subsetEqualIndicator l c₀ τ') : subsetEqualIndicator l c₀ (arithmeticAction γ.1 τ) = subsetEqualIndicator l c₀ (arithmeticAction γ.1 τ') := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ hγ.1 hγ.2
  funext b
  have hb : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := ((hk τ h h0).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := ((hk τ' h' h_deriv_hyp_28).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [hb] at a1 a2
  rw [e, a2] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

theorem convex_measure_eq_lem_6736 {g : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint g) (N : ℕ) (hN : 0 < N) :
    ∃ H : Subgroup Γ, H.Normal ∧ H.FiniteIndex ∧ ∀ h ∈ H, ∀ j, TensorLiouvilleNs68 N (ρ j h).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  let f : Bool → Γ →* AbelianHeightsNs14 g (ZMod N) := fun j =>
    (RingHom.mapMatrix (Int.castRingHom (ZMod N))).toMonoidHom.comp ((symplecticGroup (Fin g) ℤ).subtype.comp (ρ j))
  let ψ := (Pi.monoidHom f).toHomUnits
  refine ⟨ψ.ker, inferInstance, inferInstance, fun h hh j a b => ?_⟩
  have e : f j h = 1 := congrFun (congrArg Units.val (MonoidHom.mem_ker.1 hh)) j
  have e2 : (((ρ j h).1 a b : ℤ) : ZMod N) = (1 : AbelianHeightsNs14 g (ZMod N)) a b := congrFun (congrFun e a) b
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, e2, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem poly_exp_le_lem {d : Type} (r : ℝ) (y : d → ℂ) : IsMvpolyPolyAnalyticExistsPred4 r y (fun _ => 1) ∧ IsTendstoExistsPred4 (fun _ => 1) 0 := by
  refine ⟨⟨analyticOnNhd_const, Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C _, fun u _ => by simp⟩,
    1, one_ne_zero, ?_⟩
  simp only [ex, Rat.cast_zero, zero_mul, mul_zero, Complex.exp_zero, div_one]
  exact tendsto_const_nhds

theorem artin_galois_le_of_exp_lem {X K e c CoreArithmeticNs1070 : ℕ} (hX : 2 ≤ X) (h : (CoreArithmeticNs1070 : ℝ) ≤ Real.exp ((((X ^ (e + 1) : ℕ) : ℝ) + K) ^ c)) :
    CoreArithmeticNs1070 ≤ 2 ^ (X + K) ^ ((e + 1) * c + 1) := by
  have a : X ^ (e + 1) + K ≤ (X + K) ^ (e + 1) :=
    le_trans (Nat.add_le_add_left (Nat.le_self_pow (by omega) K) _) (pow_add_pow_le (by omega) (by omega) (by omega))
  have b : 2 * (X ^ (e + 1) + K) ^ c ≤ (X + K) ^ ((e + 1) * c + 1) := by
    rw [pow_succ' (X + K), pow_mul]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left a _)
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) b)
  have d : Real.exp (((X ^ (e + 1) + K) ^ c : ℕ) : ℝ) ≤ 4 ^ (X ^ (e + 1) + K) ^ c := by
    rw [← mul_one ((_ : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have : (CoreArithmeticNs1070 : ℝ) ≤ 2 ^ (2 * (X ^ (e + 1) + K) ^ c) := by
    rw [pow_mul]
    refine h.trans (le_trans (le_of_eq ?_) (d.trans (le_of_eq (by norm_num))))
    push_cast; rfl
  exact_mod_cast this
end MatrixLinearNs2372.ComplexAnalyticNs108
