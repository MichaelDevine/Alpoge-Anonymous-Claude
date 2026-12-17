import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly29
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L]

theorem aux_mem_lem_694 {σ : Type} {T : σ → L} {N : ℕ} (hN : 0 < N) {a : L} (h : (N : L) * a ∈ aux_decl_700 T) : a ∈ aux_sym_4464 T := by
  have aux_sym_3759 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have : a = (((N : ℚ)⁻¹ : ℚ) : L) * (N * a) := by push_cast; field_simp
  rw [this]
  exact mul_mem (aux_sym_3096.aux_mem_lem_207 T _) (aux_sym_3096.aux_mem_lem_2043 h)

theorem eq_of_complex_lem_1012 (w : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : aux_sym_4323 w (finSuccEquiv n i) = w i := by simp [aux_sym_4323]

theorem AuxNs2555.mono {I : AuxStruct7 g M m} {c₀ : aux_sym_6119 g M} {T : Fin (n + 1) → L} {ξ : Fin m → L} {Y Y' : ℕ}
    {J : MvPolynomial (Fin (n + 1)) ℤ} {S : Set (aux_sym_4230 g n m)} {Γ : Subgroup (aux_sym_5458 (g + g))} {ρ : Bool → Γ →* aux_sym_5458 g}
    (h : AuxNs2555 I c₀ T ξ Y J S Γ ρ) (hY : Y ≤ Y') : AuxNs2555 I c₀ T ξ Y' J S Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  exact { h with
    size := ⟨h.size.1.trans hR, h.size.2.trans (Real.exp_le_exp.2 hR)⟩
    deg := h.deg.trans hY
    fld_984 := fun w => let ⟨A, a, b⟩ := h.fld_984 w; ⟨A, a.trans hR, b⟩ }

def aux_sym_110 (l : ℕ) (c₀ : aux_sym_6119 g M) (q : AuxNs473 (g + g) (Fin m)) : (Fin m → ℂ) × (AuxStruct24 g → ℂ) × (AuxStruct24 g → ℂ) :=
  (q.2, aux_decl_215 l c₀ (aux_decl_162 q), aux_decl_215 l c₀ (aux_decl_177 q))

variable (G : AuxStruct27 g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def AuxStruct27.x (i : Fin m) : G.K T ξ := ⟨ξ i, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))⟩
def AuxStruct27.a (a : AuxStruct24 g) : G.K T ξ := ⟨G.U a, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨a, rfl⟩))⟩
def AuxStruct27.b (a : AuxStruct24 g) : G.K T ξ := ⟨G.U' a, IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)⟩

theorem aux_iff_lem_792 {c₀ : aux_sym_6119 g M} {l : ℕ} {σ σ' : L ≃ₐ[AuxNs187 T] L} {p p' : aux_sym_4230 g n m}
    (h : complexDef_312 G c₀ l T ξ (fun a => G.j (σ a)) p) (h' : complexDef_312 G c₀ l T ξ (fun a => G.j (σ' a)) p') :
    aux_sym_81 (G.K T ξ) σ = aux_sym_81 (G.K T ξ) σ' ↔ aux_sym_110 l c₀ p.2 = aux_sym_110 l c₀ p'.2 := by
  constructor
  · intro e
    have e' : ∀ x : G.K T ξ, G.j (σ x) = G.j (σ' x) := fun x => congrArg G.j (DFunLike.congr_fun e x)
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
    · exact (h.2.1 i).trans ((e' (G.x T ξ i)).trans (h'.2.1 i).symm)
    · exact (h.2.2.2 a).1.symm.trans ((e' (G.a T ξ a)).trans (h'.2.2.2 a).1)
    · exact (h.2.2.2 a).2.symm.trans ((e' (G.b T ξ a)).trans (h'.2.2.2 a).2)
  · intro e
    refine IntermediateField.adjoin_algHom_ext (AuxNs187 T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
    · exact (h.2.1 i).symm.trans ((congrFun (congrArg (·.1) e) i).trans (h'.2.1 i))
    · exact (h.2.2.1 k).trans (h'.2.2.1 k).symm
    · exact (h.2.2.2 a).1.trans ((congrFun (congrArg (·.2.1) e) a).trans (h'.2.2.2 a).1.symm)
    · exact (h.2.2.2 a).2.trans ((congrFun (congrArg (·.2.2) e) a).trans (h'.2.2.2 a).2.symm)
end

theorem aux_lem_25334 (hA : auxDef_8036) {g M : ℕ} (lv : AuxNs34 g M) {c₀ : aux_sym_6119 g M} {γ : aux_sym_5458 g} (hγ : γ ∈ aux_sym_472 g M ∧ AuxNs1940 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) {τ τ' : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (h0 : aux_sym_9136 M τ c₀ ≠ 0) (h' : τ' ∈ aux_sym_5808 g) (h_step_51736 : aux_sym_9136 M τ' c₀ ≠ 0)
    (e : aux_decl_215 l c₀ τ = aux_decl_215 l c₀ τ') : aux_decl_215 l c₀ (aux_sym_47 γ.1 τ) = aux_decl_215 l c₀ (aux_sym_47 γ.1 τ') := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ hγ.1 hγ.2
  funext b
  have hb : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := ((hk τ h h0).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := ((hk τ' h' h_step_51736).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [hb] at a1 a2
  rw [e, a2] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

theorem aux_lem_29259 {g : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* aux_sym_5458 g) (N : ℕ) (hN : 0 < N) :
    ∃ H : Subgroup Γ, H.Normal ∧ H.FiniteIndex ∧ ∀ h ∈ H, ∀ j, AuxNs1940 N (ρ j h).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  let f : Bool → Γ →* AuxNs196 g (ZMod N) := fun j =>
    (RingHom.mapMatrix (Int.castRingHom (ZMod N))).toMonoidHom.comp ((symplecticGroup (Fin g) ℤ).subtype.comp (ρ j))
  let ψ := (Pi.monoidHom f).toHomUnits
  refine ⟨ψ.ker, inferInstance, inferInstance, fun h hh j a b => ?_⟩
  have e : f j h = 1 := congrFun (congrArg Units.val (MonoidHom.mem_ker.1 hh)) j
  have e2 : (((ρ j h).1 a b : ℤ) : ZMod N) = (1 : AuxNs196 g (ZMod N)) a b := congrFun (congrFun e a) b
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, e2, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem of_complex_lem_350 {d : Type} (r : ℝ) (y : d → ℂ) : aux_sym_9484 r y (fun _ => 1) ∧ complexTendstoNhdsDef_5 (fun _ => 1) 0 := by
  refine ⟨⟨analyticOnNhd_const, Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C _, fun u _ => by simp⟩,
    1, one_ne_zero, ?_⟩
  simp only [ex, Rat.cast_zero, zero_mul, mul_zero, Complex.exp_zero, div_one]
  exact tendsto_const_nhds

theorem le_of_exp_lem_10 {X K e c aux_sym_2733 : ℕ} (hX : 2 ≤ X) (h : (aux_sym_2733 : ℝ) ≤ Real.exp ((((X ^ (e + 1) : ℕ) : ℝ) + K) ^ c)) :
    aux_sym_2733 ≤ 2 ^ (X + K) ^ ((e + 1) * c + 1) := by
  have a : X ^ (e + 1) + K ≤ (X + K) ^ (e + 1) :=
    le_trans (Nat.add_le_add_left (Nat.le_self_pow (by omega) K) _) (pow_add_pow_le (by omega) (by omega) (by omega))
  have b : 2 * (X ^ (e + 1) + K) ^ c ≤ (X + K) ^ ((e + 1) * c + 1) := by
    rw [pow_succ' (X + K), pow_mul]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left a _)
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) b)
  have d : Real.exp (((X ^ (e + 1) + K) ^ c : ℕ) : ℝ) ≤ 4 ^ (X ^ (e + 1) + K) ^ c := by
    rw [← mul_one ((_ : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have : (aux_sym_2733 : ℝ) ≤ 2 ^ (2 * (X ^ (e + 1) + K) ^ c) := by
    rw [pow_mul]
    refine h.trans (le_trans (le_of_eq ?_) (d.trans (le_of_eq (by norm_num))))
    push_cast; rfl
  exact_mod_cast this
end aux_sym_9078.aux_sym_6091
