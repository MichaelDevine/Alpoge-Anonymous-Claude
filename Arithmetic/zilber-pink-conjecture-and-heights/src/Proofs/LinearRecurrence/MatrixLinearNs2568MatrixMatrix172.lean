import Mathlib
import Proofs.MatrixLinear.BinaryPolynomialMatrixLinearStruct116

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.MatrixLinearNs2568
open Matrix LieAlgebra LieModule Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section h_step_hyp_12620
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

abbrev matrixMatrixDef_172 (𝔨 : LieSubalgebra F (Matrix ι ι F)) : 𝔨 →ₗ⁅F⁆ Module.End F (ι → F) :=
  (Matrix.toLinAlgEquiv' (R := F) (n := ι)).toAlgHom.toLieHom.comp 𝔨.incl

@[reducible] def matrixMatrixDef_206 (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieRingModule 𝔨 (ι → F) :=
  LieRingModule.compLieHom _ (matrixMatrixDef_172 𝔨)
attribute [local instance] matrixMatrixDef_206
theorem matrix_eq_lem_1628 (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieModule F 𝔨 (ι → F) := LieModule.compLieHom _ (matrixMatrixDef_172 𝔨)
attribute [local instance] matrix_eq_lem_1628

theorem submodule_matrix_mem_lem_34 {𝔨 : LieSubalgebra F (Matrix ι ι F)} (x : 𝔨) (v : ι → F) : ⁅x, v⁆ = (x : Matrix ι ι F) *ᵥ v := rfl

variable (𝔨 : LieSubalgebra F (Matrix ι ι F))

def submoduleSubmoduleDef_2 (g : GL ι F) (h : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨) (W : LieSubmodule F 𝔨 (ι → F)) :
    LieSubmodule F 𝔨 (ι → F) :=
  { W.toSubmodule.map g.1.mulVecLin with
    lie_mem := fun {x v} core_arithmetic_eq_lem_15176 => by
      obtain ⟨w, hw, rfl⟩ := core_arithmetic_eq_lem_15176
      refine ⟨((g⁻¹ : GL ι F).1 * x.1 * g.1) *ᵥ w, W.lie_mem (x := ⟨_, h x.1 x.2⟩) hw, ?_⟩
      show g.1 *ᵥ (((g⁻¹ : GL ι F).1 * x.1 * g.1) *ᵥ w) = x.1 *ᵥ (g.1 *ᵥ w)
      rw [mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul] }

theorem inj_eq_lem_18 (g : GL ι F) : Function.Injective g.1.mulVecLin := fun a b e => by
  have := congrArg ((g⁻¹ : GL ι F).1 *ᵥ ·) e
  simpa [mulVec_mulVec] using this

theorem linear_recurrence_iff_of_submodule_lem_2 (g : GL ι F) (h) {W W' : LieSubmodule F 𝔨 (ι → F)} :
    submoduleSubmoduleDef_2 𝔨 g h W ≤ submoduleSubmoduleDef_2 𝔨 g h W' ↔ W ≤ W' := by
  rw [← LieSubmodule.toSubmodule_le_toSubmodule, ← LieSubmodule.toSubmodule_le_toSubmodule]
  exact Submodule.map_le_map_iff_of_injective (inj_eq_lem_18 g) _ _

theorem linear_recurrence_eq_of_submodule_lem (g₁ g₂ : GL ι F) (e : g₂.1 * g₁.1 = 1) (h₁ h₂) (W : LieSubmodule F 𝔨 (ι → F)) :
    submoduleSubmoduleDef_2 𝔨 g₂ h₂ (submoduleSubmoduleDef_2 𝔨 g₁ h₁ W) = W := by
  ext v
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hw' : g₂.1 *ᵥ (g₁.1 *ᵥ w) = w := by rw [mulVec_mulVec, e, one_mulVec]
    show g₂.1 *ᵥ (g₁.1 *ᵥ w) ∈ W
    rw [hw']
    exact hw
  · intro core_arithmetic_eq_lem_15176
    refine ⟨g₁.1 *ᵥ v, ⟨v, core_arithmetic_eq_lem_15176, rfl⟩, ?_⟩
    show g₂.1 *ᵥ (g₁.1 *ᵥ v) = v
    rw [mulVec_mulVec, e, one_mulVec]

def submoduleDef_260 (g : GL ι F) (h : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨) (h' : ∀ x ∈ 𝔨, g.1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨) :
    LieSubmodule F 𝔨 (ι → F) ≃o LieSubmodule F 𝔨 (ι → F) where
  toFun := submoduleSubmoduleDef_2 𝔨 g h
  invFun := submoduleSubmoduleDef_2 𝔨 g⁻¹ (by simpa using h')
  left_inv W := linear_recurrence_eq_of_submodule_lem 𝔨 g g⁻¹ (Units.inv_mul g) _ _ W
  right_inv W := linear_recurrence_eq_of_submodule_lem 𝔨 g⁻¹ g (Units.mul_inv g) _ _ W
  map_rel_iff' := linear_recurrence_iff_of_submodule_lem_2 𝔨 g h

def IsSubmoduleAbsLePred16 : LieSubmodule F 𝔨 (ι → F) := sSup {W | IsAtom W}

theorem linear_recurrence_le_lem_62 (g : GL ι F) (h : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨)
    (h' : ∀ x ∈ 𝔨, g.1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨) : submoduleSubmoduleDef_2 𝔨 g h (IsSubmoduleAbsLePred16 𝔨) ≤ IsSubmoduleAbsLePred16 𝔨 := by
  show submoduleDef_260 𝔨 g h h' (IsSubmoduleAbsLePred16 𝔨) ≤ _
  rw [IsSubmoduleAbsLePred16, OrderIso.map_sSup]
  exact iSup₂_le fun W hW => le_sSup (((submoduleDef_260 𝔨 g h h').isAtom_iff W).2 hW)

theorem linear_recurrence_eq_of_submodule_matrix_lem_2 {𝔲 : LieSubalgebra F (Matrix ι ι F)} (hk : 𝔨 ≤ 𝔲) [ComplementedLattice (LieSubmodule F 𝔲 (ι → F))]
    (Γ : Subgroup (GL ι F)) (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (hst : ∀ S : Submodule F (ι → F), (∀ g ∈ Γ, S.map g.1.mulVecLin = S) → ∀ x ∈ 𝔲, S.map x.mulVecLin ≤ S) :
    IsSubmoduleAbsLePred16 𝔨 = ⊤ := by
  have hS : ∀ g ∈ Γ, (IsSubmoduleAbsLePred16 𝔨).toSubmodule.map g.1.mulVecLin = (IsSubmoduleAbsLePred16 𝔨).toSubmodule := by
    intro g hg
    have h1 : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨 := by simpa using hΓ g⁻¹ (Γ.inv_mem hg)
    have h2 : ∀ x ∈ 𝔨, g.1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨 := hΓ g hg
    have h2' : ∀ x ∈ 𝔨, ((g⁻¹)⁻¹ : GL ι F).1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨 := by simpa using h2
    have h_eq_hyp_8490 : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * ((g⁻¹)⁻¹ : GL ι F).1 ∈ 𝔨 := by simpa using h1
    have witt_subspace_le_of_fin_place_ideal_lem_2 : submoduleSubmoduleDef_2 𝔨 g h1 (IsSubmoduleAbsLePred16 𝔨) ≤ IsSubmoduleAbsLePred16 𝔨 := linear_recurrence_le_lem_62 𝔨 g h1 h2
    have matrix_linear_le_lem_2210 : submoduleSubmoduleDef_2 𝔨 g⁻¹ h2' (IsSubmoduleAbsLePred16 𝔨) ≤ IsSubmoduleAbsLePred16 𝔨 := linear_recurrence_le_lem_62 𝔨 g⁻¹ h2' h_eq_hyp_8490
    have core_arithmetic_eq_lem_11026 : IsSubmoduleAbsLePred16 𝔨 ≤ submoduleSubmoduleDef_2 𝔨 g h1 (IsSubmoduleAbsLePred16 𝔨) := by
      calc IsSubmoduleAbsLePred16 𝔨 = submoduleSubmoduleDef_2 𝔨 g h1 (submoduleSubmoduleDef_2 𝔨 g⁻¹ h2' (IsSubmoduleAbsLePred16 𝔨)) :=
            (linear_recurrence_eq_of_submodule_lem 𝔨 g⁻¹ g (Units.mul_inv g) _ _ _).symm
        _ ≤ _ := (linear_recurrence_iff_of_submodule_lem_2 𝔨 g h1).2 matrix_linear_le_lem_2210
    exact congrArg LieSubmodule.toSubmodule (le_antisymm witt_subspace_le_of_fin_place_ideal_lem_2 core_arithmetic_eq_lem_11026)
  let S : LieSubmodule F 𝔲 (ι → F) :=
    { (IsSubmoduleAbsLePred16 𝔨).toSubmodule with
      lie_mem := fun {x v} core_arithmetic_eq_lem_15176 => hst _ hS x.1 x.2 ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ }
  obtain ⟨C, hC⟩ := exists_isCompl S
  let C' : LieSubmodule F 𝔨 (ι → F) :=
    { C.toSubmodule with
      lie_mem := fun {x v} core_arithmetic_eq_lem_15176 => C.lie_mem (x := ⟨x.1, hk x.2⟩) core_arithmetic_eq_lem_15176 }
  rw [eq_top_iff]
  intro v _
  obtain ⟨s, hs, c, hc, rfl⟩ := (LieSubmodule.mem_sup _ _ _).1 (hC.sup_eq_top.ge (LieSubmodule.mem_top v))
  have hc0 : c = 0 := by
    rcases IsAtomic.eq_bot_or_exists_atom_le C' with h | ⟨a, ha, hle⟩
    · have hc' : c ∈ C' := hc
      rw [h] at hc'
      exact (LieSubmodule.mem_bot c).1 hc'
    · exfalso
      apply ha.1
      rw [eq_bot_iff]
      intro w hw
      have abelianHeightsDef_260 : w ∈ S := (le_sSup ha : a ≤ IsSubmoduleAbsLePred16 𝔨) hw
      have complexAnalyticDef_38 : w ∈ C := hle hw
      have complexAnalyticDef_128 : w ∈ S ⊓ C := (LieSubmodule.mem_inf _ _ _).2 ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩
      rw [hC.inf_eq_bot] at complexAnalyticDef_128
      exact (LieSubmodule.mem_bot w).2 ((LieSubmodule.mem_bot w).1 complexAnalyticDef_128)
  subst hc0
  have hs' : s ∈ IsSubmoduleAbsLePred16 𝔨 := hs
  simpa using hs'

section
variable {L M : Type} [LieRing L] [LieAlgebra F L] [AddCommGroup M] [Module F M] [FiniteDimensional F M]
  [LieRingModule L M] [LieModule F L M] [IsAlgClosed F] [CharZero F]

theorem linear_recurrence_prop_lem_20 {n : L} (h : n ∈ lowerCentralSeries F L L 1) (c : ∀ y : L, ⁅n, ⁅n, y⁆⁆ = 0) :
    IsNilpotent (toEnd F L M n) := by
  have z : ∀ χ, (toEnd F L M n).maxGenEigenspace χ ≤ (toEnd F L M n).maxGenEigenspace 0 := fun χ => by
    rcases eq_or_ne χ 0 with rfl | d
    · exact le_rfl
    let G : LieSubmodule F L M := ⟨(toEnd F L M n).maxGenEigenspace χ, fun {y m} k => by
      simpa using lie_mem_maxGenEigenspace_toEnd (χ₁ := (0 : F)) (y := y)
        ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨2, by simp [pow_two, c]⟩) k⟩
    have q : LinearMap.trace F G (toEnd F L G n - χ • 1) = 0 := (LinearMap.isNilpotent_trace_of_isNilpotent
      (Module.End.isNilpotent_iff_of_finite.2 fun m => ((Module.End.mem_maxGenEigenspace _ _ _).1 m.2).imp fun k a =>
        Subtype.ext (Eq.trans (by
          clear a
          induction k with
          | zero => rfl
          | succ k i => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← i]; rfl) a))).eq_zero
    rw [map_sub, trace_toEnd_eq_zero_of_mem_lcs F L G le_rfl h, map_smul, LinearMap.trace_one] at q
    have : finrank F G = 0 := by simpa [d] using q
    exact ((Submodule.finrank_eq_zero (S := G.toSubmodule)).1 this).le.trans bot_le
  refine Module.End.isNilpotent_iff_of_finite.2 fun m => ?_
  simpa using (Module.End.mem_maxGenEigenspace _ _ _).1
    (iSup_le z ((Module.End.iSup_maxGenEigenspace_eq_top _).ge (Submodule.mem_top (x := m))))
end

theorem submodule_eq_of_ideal_lem_2 [ComplementedLattice (LieSubmodule F 𝔨 (ι → F))] (I : LieIdeal F 𝔨)
    (hI : ∀ b ∈ I, IsNilpotent (toEnd F 𝔨 (ι → F) b)) : ⁅I, (⊤ : LieSubmodule F 𝔨 (ι → F))⁆ = ⊥ := by
  set K := ⁅I, (⊤ : LieSubmodule F 𝔨 (ι → F))⁆ with hK
  obtain ⟨C, hC⟩ := exists_isCompl K
  have e : K = ⁅I, K ⊔ C⁆ := by rw [hC.sup_eq_top]
  rw [LieSubmodule.lie_sup] at e
  have h_le_hyp_2146 : ⁅I, C⁆ = ⊥ := by
    rw [eq_bot_iff, ← hC.inf_eq_bot]
    exact le_inf ((LieSubmodule.lie_le_iff _ _ _).2 fun x hx m _ => LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top m))
      ((LieSubmodule.lie_le_iff _ _ _).2 fun x _ m hm => C.lie_mem hm)
  rw [h_le_hyp_2146, sup_bot_eq] at e
  have core_arithmetic_eq_lem_7230 : ∀ j, K ≤ I.lcs (ι → F) j := by
    intro j
    induction j with
    | zero => exact le_top.trans (by rw [LieIdeal.lcs_zero])
    | succ j ih =>
      rw [LieIdeal.lcs_succ, e]
      exact (LieSubmodule.lie_le_iff _ _ _).2 fun x hx m hm => LieSubmodule.lie_mem_lie hx (ih hm)
  have hnil : LieModule.IsNilpotent I (ι → F) :=
    (LieModule.isNilpotent_iff_forall' (R := F)).2 fun b => hI b.1 b.2
  obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent F I (ι → F)
  rw [eq_bot_iff]
  intro v core_arithmetic_eq_lem_15176
  have hv' := core_arithmetic_eq_lem_7230 k core_arithmetic_eq_lem_15176
  rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_lcs_eq, hk] at hv'
  have h0 : v = 0 := by simpa using hv'
  simp [h0]

theorem linear_recurrence_eq_zero_of_ideal_submodule_lem [IsAlgClosed F] [CharZero F] [ComplementedLattice (LieSubmodule F 𝔨 (ι → F))]
    (A : LieIdeal F 𝔨) (hA : IsLieAbelian A) (a : 𝔨) (ha : a ∈ A) (x : 𝔨) : ⁅x, a⁆ = 0 := by
  let I : LieIdeal F 𝔨 := ⁅(⊤ : LieIdeal F 𝔨), A⁆
  have hI : ∀ b ∈ I, IsNilpotent (toEnd F 𝔨 (ι → F) b) := by
    intro b hb
    have h_mvpoly_poly_mem_hyp_4 : b ∈ A := ((LieSubmodule.lie_le_iff _ _ _).2 fun y _ m hm => A.lie_mem hm) hb
    refine linear_recurrence_prop_lem_20 ?_ fun y => ?_
    · rw [lowerCentralSeries_succ, lowerCentralSeries_zero]
      exact ((LieSubmodule.lie_le_iff _ _ _).2 fun y hy m _ => LieSubmodule.lie_mem_lie hy (LieSubmodule.mem_top m)) hb
    · have h1 : ⁅b, y⁆ ∈ A := lie_mem_left F 𝔨 A b y h_mvpoly_poly_mem_hyp_4
      exact congrArg Subtype.val (trivial_lie_zero A A ⟨b, h_mvpoly_poly_mem_hyp_4⟩ ⟨_, h1⟩)
  have h := submodule_eq_of_ideal_lem_2 𝔨 I hI
  have hx : ⁅x, a⁆ ∈ I := LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) ha
  have hz : ∀ v : ι → F, ((⁅x, a⁆ : 𝔨) : Matrix ι ι F) *ᵥ v = 0 := fun v => by
    have := LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top v)
    rw [h] at this
    exact (LieSubmodule.mem_bot _).1 this
  apply Subtype.ext
  have : Matrix.toLin' ((⁅x, a⁆ : 𝔨) : Matrix ι ι F) = Matrix.toLin' 0 :=
    LinearMap.ext fun v => by simpa using hz v
  simpa using Matrix.toLin'.injective this

theorem linear_recurrence_prop_of_submodule_lem [IsAlgClosed F] [CharZero F] [ComplementedLattice (LieSubmodule F 𝔨 (ι → F))]
    (hz : ∀ a : 𝔨, (∀ x : 𝔨, ⁅x, a⁆ = 0) → a = 0) : IsKilling F 𝔨 := by
  have : HasTrivialRadical F 𝔨 := (hasTrivialRadical_iff_no_abelian_ideals F 𝔨).2 fun A hA =>
    eq_bot_iff.2 fun a ha => (LieSubmodule.mem_bot a).2 (hz a fun x => linear_recurrence_eq_zero_of_ideal_submodule_lem 𝔨 A hA a ha x)
  infer_instance

theorem submodule_prop_of_matrix_lem (hw : IsSubmoduleEqPred) [CharZero F] {𝔲 : LieSubalgebra F (Matrix ι ι F)} (hu : IsKilling F 𝔲) (hk : 𝔨 ≤ 𝔲)
    (Γ : Subgroup (GL ι F)) (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (h_step_hyp_10712 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) : ComplementedLattice (LieSubmodule F 𝔨 (ι → F)) := by
  haveI := hw F 𝔲 hu (ι → F)
  refine complementedLattice_of_sSup_atoms_eq_top (linear_recurrence_eq_of_submodule_matrix_lem_2 𝔨 hk Γ hΓ fun S hS x hx => ?_)
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro v _
    rw [Subsingleton.elim v 0]
    exact S.zero_mem
  refine h_step_hyp_10712 S ?_ x hx
  calc ((fun γ : GL ι F => S.map γ.1.mulVecLin) '' Γ).encard ≤ ({S} : Set (Submodule F (ι → F))).encard :=
        Set.encard_le_encard (by rintro _ ⟨g, hg, rfl⟩; exact hS g hg)
    _ = 1 := Set.encard_singleton S
    _ ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos

end h_step_hyp_12620

theorem linear_recurrence_prop_of_submodule_matrix_lem_2 (hw : IsSubmoduleEqPred) (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
    (𝔱 𝔥 𝔫 𝔲 : LieSubalgebra F (Matrix ι ι F)) (Γ : Subgroup (GL ι F)) (hu : LieAlgebra.IsKilling F 𝔲)
    (h1 : 𝔱 ≤ 𝔥) (h2 : 𝔥 ≤ 𝔫) (h3 : 𝔫 ≤ 𝔲) (h5 : ∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0)
    (core_arithmetic_eq_lem_23628 : ∀ t ∈ 𝔱, (∀ x ∈ 𝔫, ⁅t, x⁆ = 0) → t = 0)
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔫, γ.1 * x * γ⁻¹.1 ∈ 𝔫)
    (h_step_hyp_10712 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) : LieAlgebra.IsKilling F 𝔫 := by
  haveI := submodule_prop_of_matrix_lem 𝔫 hw hu h3 Γ hΓ h_step_hyp_10712
  refine linear_recurrence_prop_of_submodule_lem 𝔫 fun a ha => ?_
  have hat : a.1 ∈ 𝔱 := (h5 a.1 a.2).2 fun t ht => by
    simpa using congrArg Subtype.val (ha ⟨t, h2 (h1 ht)⟩)
  exact Subtype.ext (core_arithmetic_eq_lem_23628 a.1 hat fun x hx => by
    have h' : ⁅x, a.1⁆ = 0 := by simpa using congrArg Subtype.val (ha ⟨x, hx⟩)
    rw [← lie_skew, h', neg_zero])

section h_step_hyp_49522
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
attribute [local instance] matrixMatrixDef_206 matrix_eq_lem_1628

def matrixMatrixDef_134 (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieSubalgebra F (Matrix ι ι F) where
  carrier := {z | (∀ x ∈ 𝔨, z * x = x * z) ∧ ∀ c : Matrix ι ι F, (∀ x ∈ 𝔨, c * x = x * c) → z * c = c * z}
  add_mem' := fun {a b} ha hb => ⟨fun x hx => by rw [add_mul, mul_add, ha.1 x hx, hb.1 x hx],
    fun c hc => by rw [add_mul, mul_add, ha.2 c hc, hb.2 c hc]⟩
  zero_mem' := ⟨fun x _ => by simp, fun c _ => by simp⟩
  smul_mem' := fun t {a} ha => ⟨fun x hx => by rw [smul_mul_assoc, mul_smul_comm, ha.1 x hx],
    fun c hc => by rw [smul_mul_assoc, mul_smul_comm, ha.2 c hc]⟩
  lie_mem' := fun {a b} ha hb => by
    have e : ⁅a, b⁆ = 0 := by rw [Ring.lie_def, ha.2 b hb.1, sub_self]
    rw [e]
    exact ⟨fun x _ => by simp, fun c _ => by simp⟩

theorem linear_recurrence_eq_of_matrix_lem_28 {𝔨 : LieSubalgebra F (Matrix ι ι F)} {a b : Matrix ι ι F} (ha : a ∈ matrixMatrixDef_134 𝔨)
    (hb : b ∈ matrixMatrixDef_134 𝔨) : a * b = b * a := ha.2 b hb.1

instance h_step_hyp_23730 (𝔨 : LieSubalgebra F (Matrix ι ι F)) : IsLieAbelian (matrixMatrixDef_134 𝔨) :=
  ⟨fun a b => Subtype.ext (by
    show ⁅a.1, b.1⁆ = 0
    rw [Ring.lie_def, linear_recurrence_eq_of_matrix_lem_28 a.2 b.2, sub_self])⟩

theorem matrix_eq_lem_2296 (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieRing.IsNilpotent (matrixMatrixDef_134 𝔨) := inferInstance
attribute [local instance] matrix_eq_lem_2296

theorem linear_recurrence_eq_of_matrix_lem_20 {g g' a b : Matrix ι ι F} (h1 : g * g' = 1) (h : a * b = b * a) :
    (g' * a * g) * (g' * b * g) = (g' * b * g) * (g' * a * g) := by
  have e : ∀ p q : Matrix ι ι F, (g' * p * g) * (g' * q * g) = g' * (p * q) * g := fun p q => by
    rw [show g' * p * g * (g' * q * g) = g' * p * (g * g') * q * g by simp only [mul_assoc], h1, mul_one]
    simp only [mul_assoc]
  rw [e, e, h]

theorem matrix_mem_lem_84 {g g' : Matrix ι ι F} (h2 : g' * g = 1) (p : Matrix ι ι F) : g' * (g * p * g') * g = p := by
  rw [← mul_assoc, ← mul_assoc, h2, one_mul, mul_assoc, h2, mul_one]

theorem linear_recurrence_mem_of_matrix_lem_6 {𝔨 : LieSubalgebra F (Matrix ι ι F)} {g g' : Matrix ι ι F} (h1 : g * g' = 1) (h2 : g' * g = 1)
    (hg : ∀ x ∈ 𝔨, g * x * g' ∈ 𝔨) (hg' : ∀ x ∈ 𝔨, g' * x * g ∈ 𝔨) {z : Matrix ι ι F} (hz : z ∈ matrixMatrixDef_134 𝔨) :
    g' * z * g ∈ matrixMatrixDef_134 𝔨 := by
  refine ⟨fun x hx => ?_, fun c hc => ?_⟩
  · have := linear_recurrence_eq_of_matrix_lem_20 h1 (hz.1 _ (hg x hx))
    rwa [matrix_mem_lem_84 h2] at this
  · have hc' : ∀ x ∈ 𝔨, (g * c * g') * x = x * (g * c * g') := fun x hx => by
      have := linear_recurrence_eq_of_matrix_lem_20 h2 (hc _ (hg' x hx))
      rwa [matrix_mem_lem_84 h1] at this
    have := linear_recurrence_eq_of_matrix_lem_20 h1 (hz.2 _ hc')
    rwa [matrix_mem_lem_84 h2] at this

section
variable (𝔷 : LieSubalgebra F (Matrix ι ι F)) [LieRing.IsNilpotent 𝔷]

theorem matrix_eq_zero_lem_282 (χ : 𝔷 → F) (v : ι → F) : v ∈ genWeightSpace (ι → F) χ ↔
    ∀ z : 𝔷, ∃ k : ℕ, ((z.1 - χ z • (1 : Matrix ι ι F)) ^ k) *ᵥ v = 0 := by
  rw [mem_genWeightSpace]
  refine forall_congr' fun z => exists_congr fun k => ?_
  show ((toEnd F 𝔷 (ι → F) z - χ z • (1 : Module.End F (ι → F))) ^ k) v = 0 ↔ _
  have e : toEnd F 𝔷 (ι → F) z - χ z • (1 : Module.End F (ι → F)) =
      Matrix.toLinAlgEquiv' (R := F) (n := ι) (z.1 - χ z • 1) := by
    rw [map_sub, map_smul, map_one]
    rfl
  rw [e, ← map_pow]
  rfl

omit [LieRing.IsNilpotent 𝔷] in
theorem matrix_eq_lem_426 {g g' z : Matrix ι ι F} (h1 : g * g' = 1) (c : F) (k : ℕ) (v : ι → F) :
    ((z - c • (1 : Matrix ι ι F)) ^ k) *ᵥ (g *ᵥ v) = g *ᵥ (((g' * z * g - c • (1 : Matrix ι ι F)) ^ k) *ᵥ v) := by
  have hs : SemiconjBy g (g' * z * g - c • (1 : Matrix ι ι F)) (z - c • (1 : Matrix ι ι F)) := by
    unfold SemiconjBy
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, ← mul_assoc, ← mul_assoc, h1, one_mul]
  rw [mulVec_mulVec, mulVec_mulVec, (hs.pow_right k).eq]

theorem linear_recurrence_mem_of_matrix_lem_4 {g g' : Matrix ι ι F} (h1 : g * g' = 1) (IsConvexMeasureExistsPred82 : ∀ z ∈ 𝔷, g' * z * g ∈ 𝔷) (χ : 𝔷 → F)
    {v : ι → F} (core_arithmetic_eq_lem_15176 : v ∈ genWeightSpace (ι → F) χ) :
    g *ᵥ v ∈ genWeightSpace (ι → F) (fun z : 𝔷 => χ ⟨g' * z.1 * g, IsConvexMeasureExistsPred82 z.1 z.2⟩) :=
  (matrix_eq_zero_lem_282 𝔷 _ _).2 fun z => by
    obtain ⟨k, hk⟩ := (matrix_eq_zero_lem_282 𝔷 χ v).1 core_arithmetic_eq_lem_15176 ⟨g' * z.1 * g, IsConvexMeasureExistsPred82 z.1 z.2⟩
    exact ⟨k, (matrix_eq_lem_426 h1 _ k v).trans ((congrArg (g *ᵥ ·) hk).trans (mulVec_zero g))⟩
end

def IsSubmoduleMatrixCardLePred (𝔨 : LieSubalgebra F (Matrix ι ι F)) (χ : matrixMatrixDef_134 𝔨 → F) : Submodule F (ι → F) :=
  (genWeightSpace (ι → F) χ).toSubmodule

theorem linear_recurrence_le_of_submodule_matrix_lem [CharZero F] {𝔨 𝔲 : LieSubalgebra F (Matrix ι ι F)} (Γ : Subgroup (GL ι F))
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (h_step_hyp_10712 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) (χ : matrixMatrixDef_134 𝔨 → F) :
    ∀ x ∈ 𝔲, (IsSubmoduleMatrixCardLePred 𝔨 χ).map x.mulVecLin ≤ IsSubmoduleMatrixCardLePred 𝔨 χ := by
  classical
  by_cases h0 : IsSubmoduleMatrixCardLePred 𝔨 χ = ⊥
  · intro x _
    simp [h0]
  have hind : iSupIndep (IsSubmoduleMatrixCardLePred 𝔨) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace F (matrixMatrixDef_134 𝔨) (ι → F))
  letI := hind.fintypeNeBotOfFiniteDimensional
  have hcard := hind.subtype_ne_bot_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hcard
  intro x hx
  refine h_step_hyp_10712 (IsSubmoduleMatrixCardLePred 𝔨 χ) ?_ x hx
  calc ((fun γ : GL ι F => (IsSubmoduleMatrixCardLePred 𝔨 χ).map γ.1.mulVecLin) '' Γ).encard
      ≤ (Set.range fun i : {χ // IsSubmoduleMatrixCardLePred 𝔨 χ ≠ ⊥} => IsSubmoduleMatrixCardLePred 𝔨 i.1).encard := Set.encard_le_encard ?_
    _ ≤ (Set.univ : Set {χ // IsSubmoduleMatrixCardLePred 𝔨 χ ≠ ⊥}).encard := by rw [← Set.image_univ]; exact Set.encard_image_le _ _
    _ = Fintype.card {χ // IsSubmoduleMatrixCardLePred 𝔨 χ ≠ ⊥} := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    _ ≤ Fintype.card ι := by exact_mod_cast hcard
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ' : ∀ x ∈ 𝔨, (γ⁻¹ : GL ι F).1 * x * γ.1 ∈ 𝔨 := by simpa using hΓ γ⁻¹ (Γ.inv_mem hγ)
  have IsConvexMeasureExistsPred82 : ∀ z ∈ matrixMatrixDef_134 𝔨, (γ⁻¹ : GL ι F).1 * z * γ.1 ∈ matrixMatrixDef_134 𝔨 := fun z hz =>
    linear_recurrence_mem_of_matrix_lem_6 (Units.mul_inv γ) (Units.inv_mul γ) (hΓ γ hγ) hγ' hz
  have hZ' : ∀ z ∈ matrixMatrixDef_134 𝔨, γ.1 * z * (γ⁻¹ : GL ι F).1 ∈ matrixMatrixDef_134 𝔨 := fun z hz =>
    linear_recurrence_mem_of_matrix_lem_6 (Units.inv_mul γ) (Units.mul_inv γ) hγ' (hΓ γ hγ) hz
  set χ' : matrixMatrixDef_134 𝔨 → F := fun z => χ ⟨(γ⁻¹ : GL ι F).1 * z.1 * γ.1, IsConvexMeasureExistsPred82 z.1 z.2⟩ with hχ'
  have hχ : (fun z : matrixMatrixDef_134 𝔨 => χ' ⟨γ.1 * z.1 * (γ⁻¹ : GL ι F).1, hZ' z.1 z.2⟩) = χ := by
    funext z
    exact congrArg χ (Subtype.ext (matrix_mem_lem_84 (Units.inv_mul γ) z.1))
  have he : (IsSubmoduleMatrixCardLePred 𝔨 χ).map γ.1.mulVecLin = IsSubmoduleMatrixCardLePred 𝔨 χ' := by
    apply le_antisymm
    · rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
      exact linear_recurrence_mem_of_matrix_lem_4 (matrixMatrixDef_134 𝔨) (Units.mul_inv γ) IsConvexMeasureExistsPred82 χ core_arithmetic_eq_lem_15176
    · intro u hu
      refine ⟨(γ⁻¹ : GL ι F).1 *ᵥ u, ?_, ?_⟩
      · have := linear_recurrence_mem_of_matrix_lem_4 (matrixMatrixDef_134 𝔨) (Units.inv_mul γ) hZ' χ' hu
        rw [hχ] at this
        exact this
      · show γ.1 *ᵥ ((γ⁻¹ : GL ι F).1 *ᵥ u) = u
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have coeff_ne_zero_of_val_lem : IsSubmoduleMatrixCardLePred 𝔨 χ' ≠ ⊥ := by
    rw [← he]
    intro hb
    apply h0
    rw [eq_bot_iff]
    intro v core_arithmetic_eq_lem_15176
    have hm : γ.1.mulVecLin v ∈ (IsSubmoduleMatrixCardLePred 𝔨 χ).map γ.1.mulVecLin := ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    rw [hb, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact inj_eq_lem_18 γ (hm.trans (map_zero _).symm)
  exact ⟨⟨χ', coeff_ne_zero_of_val_lem⟩, he.symm⟩

theorem linear_recurrence_mem_of_submodule_matrix_lem_6 [CharZero F] [IsAlgClosed F] {𝔨 𝔲 : LieSubalgebra F (Matrix ι ι F)} (Γ : Subgroup (GL ι F))
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (h_step_hyp_10712 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) {z : Matrix ι ι F} (hz : z ∈ matrixMatrixDef_134 𝔨)
    (hs : Module.End.IsSemisimple (Matrix.toLin' z)) : ∀ x ∈ 𝔲, z * x = x * z := by
  intro x hx
  have mvpoly_poly_supp_mem_lem_114 : ∀ (χ : matrixMatrixDef_134 𝔨 → F) (v : ι → F), v ∈ genWeightSpace (ι → F) χ → z *ᵥ v = χ ⟨z, hz⟩ • v := by
    intro χ v core_arithmetic_eq_lem_15176
    have h1 : v ∈ (toEnd F (matrixMatrixDef_134 𝔨) (ι → F) ⟨z, hz⟩).maxGenEigenspace (χ ⟨z, hz⟩) :=
      (Module.End.mem_maxGenEigenspace _ _ _).2 ((mem_genWeightSpace _ _ _).1 core_arithmetic_eq_lem_15176 ⟨z, hz⟩)
    have hs' : (toEnd F (matrixMatrixDef_134 𝔨) (ι → F) ⟨z, hz⟩).IsSemisimple := hs
    rw [hs'.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at h1
    exact h1
  have htop := iSup_genWeightSpace_eq_top F (matrixMatrixDef_134 𝔨) (ι → F)
  have core_arithmetic_eq_lem_7230 : ∀ v : ι → F, z *ᵥ (x *ᵥ v) = x *ᵥ (z *ᵥ v) := by
    intro v
    have core_arithmetic_eq_lem_15176 : v ∈ (⨆ χ : matrixMatrixDef_134 𝔨 → F, genWeightSpace (ι → F) χ) := by
      rw [htop]
      exact LieSubmodule.mem_top v
    refine LieSubmodule.iSup_induction (fun χ => genWeightSpace (ι → F) χ)
      (motive := fun v => z *ᵥ (x *ᵥ v) = x *ᵥ (z *ᵥ v)) core_arithmetic_eq_lem_15176 ?_ ?_ ?_
    · intro χ w hw
      have hxw : x *ᵥ w ∈ genWeightSpace (ι → F) χ := linear_recurrence_le_of_submodule_matrix_lem Γ hΓ h_step_hyp_10712 χ x hx ⟨w, hw, rfl⟩
      rw [mvpoly_poly_supp_mem_lem_114 χ _ hxw, mvpoly_poly_supp_mem_lem_114 χ w hw, mulVec_smul]
    · simp
    · intro a b ha hb
      simp only [mulVec_add, ha, hb]
  have e : Matrix.toLin' (z * x) = Matrix.toLin' (x * z) :=
    LinearMap.ext fun v => by simpa [mulVec_mulVec] using core_arithmetic_eq_lem_7230 v
  exact Matrix.toLin'.injective e

theorem poly_matrix_prod_eq_zero_lem [CharZero F] {c : ℕ} {x : Matrix ι ι F} (h : MatrixLinearNs2588 c x) : Module.End.IsSemisimple (Matrix.toLin' x) := by
  have hp : Polynomial.aeval x (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C (i : F))) = 0 := by
    have h' : Polynomial.aeval x (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0 := h
    rw [← Polynomial.aeval_map_algebraMap F] at h'
    simpa [Polynomial.map_prod] using h'
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := ∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C (i : F))) ?_ ?_
  · apply Polynomial.Separable.squarefree
    rw [Polynomial.separable_prod_X_sub_C_iff']
    intro a _ b _ e
    exact_mod_cast e
  · have := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := F) (n := ι)).toAlgHom x
      (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C (i : F)))
    rw [hp, map_zero] at this
    exact this

theorem matrix_prop_of_submodule_lem_2 [CharZero F] {𝔱 : LieSubalgebra F (Matrix ι ι F)} (hab : ∀ s ∈ 𝔱, ∀ t ∈ 𝔱, s * t = t * s)
    (mvpoly_poly_submodule_exists_lem_6 : 𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, MatrixLinearNs2588 c x}) {x : Matrix ι ι F} (hx : x ∈ 𝔱) :
    Module.End.IsSemisimple (Matrix.toLin' x) := by
  have hle : Submodule.span F {x ∈ 𝔱 | ∃ c, MatrixLinearNs2588 c x} ≤ 𝔱.toSubmodule := Submodule.span_le.2 fun y hy => hy.1
  have hx' := mvpoly_poly_submodule_exists_lem_6 hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨_, c, hc⟩ := hy
    exact poly_matrix_prod_eq_zero_lem hc
  | zero =>
    rw [map_zero]
    exact Module.End.isSemisimple_zero
  | add a b ha hb iha ihb =>
    rw [map_add]
    refine Module.End.IsSemisimple.add_of_commute ?_ iha ihb
    exact (map_mul (Matrix.toLinAlgEquiv' (R := F) (n := ι)) a b).symm.trans
      ((congrArg _ (hab a (hle ha) b (hle hb))).trans (map_mul _ b a))
  | smul t a ha iha =>
    rw [map_smul]
    exact Module.End.IsSemisimple_smul t iha

end h_step_hyp_49522

theorem linear_recurrence_prop_of_submodule_matrix_lem_4 (hw : IsSubmoduleEqPred) (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
    (𝔱 𝔥 𝔫 𝔲 : LieSubalgebra F (Matrix ι ι F)) (Γ : Subgroup (GL ι F)) (hu : LieAlgebra.IsKilling F 𝔲)
    (h1 : 𝔱 ≤ 𝔥) (h2 : 𝔥 ≤ 𝔫) (h3 : 𝔫 ≤ 𝔲) (h4 : 𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, MatrixLinearNs2588 c x})
    (h5 : ∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) (core_arithmetic_eq_lem_23628 : ∀ t ∈ 𝔱, (∀ x ∈ 𝔫, ⁅t, x⁆ = 0) → t = 0)
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔥, γ.1 * x * γ⁻¹.1 ∈ 𝔥)
    (h_step_hyp_10712 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) : LieAlgebra.IsKilling F 𝔥 := by
  have hab : ∀ s ∈ 𝔱, ∀ t ∈ 𝔱, s * t = t * s := fun s hs t ht => by
    have e : t * s - s * t = 0 := by simpa [Ring.lie_def] using (h5 s (h2 (h1 hs))).1 hs t ht
    exact (sub_eq_zero.1 e).symm
  haveI := submodule_prop_of_matrix_lem 𝔥 hw hu (h2.trans h3) Γ hΓ h_step_hyp_10712
  refine linear_recurrence_prop_of_submodule_lem 𝔥 fun a ha => ?_
  have h_step_hyp_57348 : ∀ x ∈ 𝔥, a.1 * x = x * a.1 := fun x hx => by
    have e : x * a.1 - a.1 * x = 0 := by simpa [Ring.lie_def] using congrArg Subtype.val (ha ⟨x, hx⟩)
    exact (sub_eq_zero.1 e).symm
  have hat : a.1 ∈ 𝔱 := (h5 a.1 (h2 a.2)).2 fun t ht => by
    rw [Ring.lie_def, h_step_hyp_57348 t (h1 ht), sub_self]
  have IsConvexMeasureExistsPred82 : a.1 ∈ matrixMatrixDef_134 𝔥 := ⟨h_step_hyp_57348, fun c hc => (hc a.1 a.2).symm⟩
  have hu' := linear_recurrence_mem_of_submodule_matrix_lem_6 Γ hΓ h_step_hyp_10712 IsConvexMeasureExistsPred82 (matrix_prop_of_submodule_lem_2 hab h4 hat)
  exact Subtype.ext (core_arithmetic_eq_lem_23628 a.1 hat fun x hx => by rw [Ring.lie_def, hu' x (h3 hx), sub_self])

section h_step_hyp_8028
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

theorem linear_recurrence_eq_zero_of_matrix_lem_2 [CharZero F] [IsAlgClosed F] {t : Matrix ι ι F} (ht : Module.End.IsSemisimple (Matrix.toLin' t))
    {x : Matrix ι ι F} (h : ⁅t, ⁅t, x⁆⁆ = 0) : ⁅t, x⁆ = 0 := by
  set y := ⁅t, x⁆ with hy
  have h_step_hyp_46168 : t * y = y * t := by
    have := h
    rw [Ring.lie_def, sub_eq_zero] at this
    exact this
  have core_arithmetic_eq_lem_15176 : ∀ μ : F, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' t) μ, y *ᵥ v = 0 := by
    intro μ v core_arithmetic_eq_lem_15176
    have hv' : t *ᵥ v = μ • v := by simpa using Module.End.mem_eigenspace_iff.1 core_arithmetic_eq_lem_15176
    have e1 : y *ᵥ v = t *ᵥ (x *ᵥ v) - μ • (x *ᵥ v) := by
      rw [hy, Ring.lie_def, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv', mulVec_smul]
    have e2 : t *ᵥ (y *ᵥ v) = μ • (y *ᵥ v) := by
      rw [mulVec_mulVec, h_step_hyp_46168, ← mulVec_mulVec, hv', mulVec_smul]
    have hm : x *ᵥ v ∈ Module.End.maxGenEigenspace (Matrix.toLin' t) μ := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨2, ?_⟩
      rw [pow_two, Module.End.mul_apply]
      have a1 : (Matrix.toLin' t - μ • (1 : Module.End F (ι → F))) (x *ᵥ v) = y *ᵥ v := by
        rw [e1]
        simp
      rw [a1]
      simp [e2]
    rw [ht.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at hm
    rw [e1]
    have : t *ᵥ (x *ᵥ v) = μ • (x *ᵥ v) := by simpa using hm
    rw [this, sub_self]
  have htop := ht.iSup_eigenspace_eq_top
  have core_arithmetic_eq_lem_7230 : ∀ v, y *ᵥ v = 0 := by
    intro v
    have abs_sum_le_lem_246 : v ∈ ⨆ μ : F, Module.End.eigenspace (Matrix.toLin' t) μ := by
      rw [htop]
      exact Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun v => y *ᵥ v = 0) _ abs_sum_le_lem_246 (fun μ w hw => core_arithmetic_eq_lem_15176 μ w hw) (by simp) ?_
    intro a b ha hb
    rw [mulVec_add, ha, hb, add_zero]
  exact Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using core_arithmetic_eq_lem_7230 v)

abbrev IsSubmoduleMatrixAbsIffPred (𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)) : LieSubalgebra F 𝔫 := 𝔱.comap 𝔫.incl

theorem linear_recurrence_prop_of_submodule_matrix_lem_6 [CharZero F] [IsAlgClosed F] {𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)} (h : 𝔱 ≤ 𝔫)
    (mvpoly_poly_submodule_exists_lem_6 : 𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, MatrixLinearNs2588 c x})
    (h5 : ∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) : (IsSubmoduleMatrixAbsIffPred 𝔱 𝔫).IsCartanSubalgebra := by
  have hab : ∀ s ∈ 𝔱, ∀ t ∈ 𝔱, s * t = t * s := fun s hs t ht => by
    have e : t * s - s * t = 0 := by simpa [Ring.lie_def] using (h5 s (h hs)).1 hs t ht
    exact (sub_eq_zero.1 e).symm
  haveI : IsLieAbelian (IsSubmoduleMatrixAbsIffPred 𝔱 𝔫) := ⟨fun a b => by
    apply Subtype.ext
    apply Subtype.ext
    show a.1.1 * b.1.1 - b.1.1 * a.1.1 = 0
    rw [hab a.1.1 a.2 b.1.1 b.2, sub_self]⟩
  refine ⟨inferInstance, le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)⟩
  rw [LieSubalgebra.mem_normalizer_iff'] at hx
  show x.1 ∈ 𝔱
  refine (h5 x.1 x.2).2 fun t ht => ?_
  have hm : ⁅t, x.1⁆ ∈ 𝔱 := hx ⟨t, h ht⟩ ht
  have h2 : ⁅t, ⁅t, x.1⁆⁆ = 0 := by
    rw [Ring.lie_def, hab t ht _ hm, sub_self]
  exact linear_recurrence_eq_zero_of_matrix_lem_2 (matrix_prop_of_submodule_lem_2 hab mvpoly_poly_submodule_exists_lem_6 ht) h2
end h_step_hyp_8028

section h_step_hyp_5910
variable {F ι : Type} [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
attribute [local instance] matrixMatrixDef_206 matrix_eq_lem_1628

theorem linear_recurrence_eq_of_submodule_lem_2 {p q : Submodule F (ι → F)} (hpq : IsCompl p q) (f : Module.End F (ι → F))
    (hp : ∀ v ∈ p, f v ∈ p) (hq : ∀ v ∈ q, f v ∈ q) : f * p.projection q hpq = p.projection q hpq * f := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (show v ∈ p ⊔ q by rw [hpq.sup_eq_top]; exact Submodule.mem_top)
  simp only [Module.End.mul_apply, map_add, Submodule.projection_apply_of_mem_left hpq ha,
    Submodule.projection_apply_of_mem_right hpq hb, Submodule.projection_apply_of_mem_left hpq (hp a ha),
    Submodule.projection_apply_of_mem_right hpq (hq b hb), map_zero, add_zero]

variable (𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)) [(IsSubmoduleMatrixAbsIffPred 𝔱 𝔫).IsCartanSubalgebra]
local notation "𝐇" => IsSubmoduleMatrixAbsIffPred 𝔱 𝔫

theorem matrix_eq_zero_lem_150 (μ : 𝐇 → F) (v : ι → F) : v ∈ genWeightSpace (ι → F) μ ↔
    ∀ h : 𝐇, ∃ k : ℕ, ((h.1.1 - μ h • (1 : Matrix ι ι F)) ^ k) *ᵥ v = 0 := by
  rw [mem_genWeightSpace]
  refine forall_congr' fun h => exists_congr fun k => ?_
  show ((toEnd F 𝐇 (ι → F) h - μ h • (1 : Module.End F (ι → F))) ^ k) v = 0 ↔ _
  have e : toEnd F 𝐇 (ι → F) h - μ h • (1 : Module.End F (ι → F)) =
      Matrix.toLinAlgEquiv' (R := F) (n := ι) (h.1.1 - μ h • 1) := by
    rw [map_sub, map_smul, map_one]
    rfl
  rw [e, ← map_pow]
  rfl

def submoduleDef_48 (S : Set (𝐇 → F)) : Submodule F (ι → F) := ⨆ μ ∈ S, (genWeightSpace (ι → F) μ).toSubmodule

theorem submodule_eq_lem_192 (S : Set (𝐇 → F)) : IsCompl (submoduleDef_48 𝔱 𝔫 S) (submoduleDef_48 𝔱 𝔫 Sᶜ) := by
  have hind : iSupIndep fun μ : 𝐇 → F => (genWeightSpace (ι → F) μ).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace F 𝐇 (ι → F))
  refine ⟨hind.disjoint_biSup_biSup disjoint_compl_right, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  have htop : (⨆ μ : 𝐇 → F, (genWeightSpace (ι → F) μ).toSubmodule) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top F 𝐇 (ι → F), LieSubmodule.top_toSubmodule]
  rw [← htop]
  refine iSup_le fun μ => ?_
  by_cases h : μ ∈ S
  · exact le_sup_of_le_left (le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) h)
  · exact le_sup_of_le_right (le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) (show μ ∈ Sᶜ from h))

theorem linear_recurrence_mem_lem_146 (S : Set (𝐇 → F)) (f : Module.End F (ι → F)) (σ : (𝐇 → F) → (𝐇 → F))
    (hσ : ∀ μ, σ μ ∈ S ↔ μ ∈ S)
    (hf : ∀ μ, ∀ v ∈ genWeightSpace (ι → F) μ, f v ∈ genWeightSpace (ι → F) (σ μ)) :
    (∀ v ∈ submoduleDef_48 𝔱 𝔫 S, f v ∈ submoduleDef_48 𝔱 𝔫 S) ∧ ∀ v ∈ submoduleDef_48 𝔱 𝔫 Sᶜ, f v ∈ submoduleDef_48 𝔱 𝔫 Sᶜ := by
  have key : ∀ T : Set (𝐇 → F), (∀ μ, σ μ ∈ T ↔ μ ∈ T) → submoduleDef_48 𝔱 𝔫 T ≤ (submoduleDef_48 𝔱 𝔫 T).comap f :=
    fun T hT => iSup₂_le fun μ hμ v core_arithmetic_eq_lem_15176 =>
      le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) ((hT μ).2 hμ) (hf μ v core_arithmetic_eq_lem_15176)
  exact ⟨fun v core_arithmetic_eq_lem_15176 => key S hσ core_arithmetic_eq_lem_15176, fun v core_arithmetic_eq_lem_15176 => key Sᶜ (fun μ => not_congr (hσ μ)) core_arithmetic_eq_lem_15176⟩

def matrixDef_398 (S : Set (𝐇 → F)) : Matrix ι ι F :=
  LinearMap.toMatrix' ((submoduleDef_48 𝔱 𝔫 S).projection (submoduleDef_48 𝔱 𝔫 Sᶜ) (submodule_eq_lem_192 𝔱 𝔫 S))

theorem matrix_eq_lem_662 (S : Set (𝐇 → F)) : Matrix.toLin' (matrixDef_398 𝔱 𝔫 S) =
    (submoduleDef_48 𝔱 𝔫 S).projection (submoduleDef_48 𝔱 𝔫 Sᶜ) (submodule_eq_lem_192 𝔱 𝔫 S) :=
  Matrix.toLin'_toMatrix' _

theorem linear_recurrence_eq_of_matrix_lem_24 (S : Set (𝐇 → F)) (x : Matrix ι ι F) (σ : (𝐇 → F) → (𝐇 → F)) (hσ : ∀ μ, σ μ ∈ S ↔ μ ∈ S)
    (hf : ∀ μ, ∀ v ∈ genWeightSpace (ι → F) μ, x *ᵥ v ∈ genWeightSpace (ι → F) (σ μ)) :
    matrixDef_398 𝔱 𝔫 S * x = x * matrixDef_398 𝔱 𝔫 S := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, matrix_eq_lem_662]
  obtain ⟨h1, h2⟩ := linear_recurrence_mem_lem_146 𝔱 𝔫 S (Matrix.toLin' x) σ hσ (fun μ v core_arithmetic_eq_lem_15176 => by simpa using hf μ v core_arithmetic_eq_lem_15176)
  exact (linear_recurrence_eq_of_submodule_lem_2 _ _ h1 h2).symm

theorem matrix_eq_lem_2724 (S : Set (𝐇 → F)) : Module.End.IsSemisimple (Matrix.toLin' (matrixDef_398 𝔱 𝔫 S)) := by
  classical
  rw [matrix_eq_lem_662]
  set p := (submoduleDef_48 𝔱 𝔫 S).projection (submoduleDef_48 𝔱 𝔫 Sᶜ) (submodule_eq_lem_192 𝔱 𝔫 S) with hp
  have coreArithmeticDef_2274 : p * p = p := LinearMap.ext fun v =>
    Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ v)
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := ∏ i ∈ ({0, 1} : Finset F), (Polynomial.X - Polynomial.C i)) ?_ ?_
  · apply Polynomial.Separable.squarefree
    rw [Polynomial.separable_prod_X_sub_C_iff']
    exact Set.injOn_id _
  · rw [Finset.prod_pair zero_ne_one]
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_zero, sub_zero, map_one]
    rw [mul_sub, mul_one, coreArithmeticDef_2274, sub_self]
end h_step_hyp_5910

section h_step_hyp_56062
variable {F ι : Type} [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
attribute [local instance] matrixMatrixDef_206 matrix_eq_lem_1628
variable (𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)) [(IsSubmoduleMatrixAbsIffPred 𝔱 𝔫).IsCartanSubalgebra]
local notation "𝐇" => IsSubmoduleMatrixAbsIffPred 𝔱 𝔫

def submoduleMatrixDef_16 (𝔥 : LieSubalgebra F (Matrix ι ι F)) (h1 : 𝔱 ≤ 𝔥) : LieSubmodule F 𝐇 𝔫 where
  carrier := {y | y.1 ∈ 𝔥}
  add_mem' := fun ha hb => 𝔥.add_mem ha hb
  zero_mem' := 𝔥.zero_mem
  smul_mem' := fun c _ ha => 𝔥.smul_mem c ha
  lie_mem := fun {h _} hy => 𝔥.lie_mem (h1 h.2) hy

def IsMatrixAbsMatrixExistsPred (𝔥 : LieSubalgebra F (Matrix ι ι F)) : AddSubgroup (𝐇 → F) :=
  AddSubgroup.closure {χ | ∃ e ∈ rootSpace 𝐇 χ, e ≠ 0 ∧ e.1 ∈ 𝔥}

def IsMatrixAbsMatrixIffPred (𝔥 : LieSubalgebra F (Matrix ι ι F)) (μ₀ : 𝐇 → F) : Set (𝐇 → F) := {μ | μ - μ₀ ∈ IsMatrixAbsMatrixExistsPred 𝔱 𝔫 𝔥}

theorem linear_recurrence_iff_of_matrix_lem (𝔥 : LieSubalgebra F (Matrix ι ι F)) (μ₀ χ : 𝐇 → F) (hχ : χ ∈ IsMatrixAbsMatrixExistsPred 𝔱 𝔫 𝔥) (μ : 𝐇 → F) :
    χ + μ ∈ IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ₀ ↔ μ ∈ IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ₀ := by
  show χ + μ - μ₀ ∈ IsMatrixAbsMatrixExistsPred 𝔱 𝔫 𝔥 ↔ μ - μ₀ ∈ IsMatrixAbsMatrixExistsPred 𝔱 𝔫 𝔥
  rw [add_sub_assoc]
  exact (IsMatrixAbsMatrixExistsPred 𝔱 𝔫 𝔥).add_mem_cancel_left hχ

theorem linear_recurrence_mem_of_matrix_lem_8 (𝔥 : LieSubalgebra F (Matrix ι ι F)) (h1 : 𝔱 ≤ 𝔥) (h2 : 𝔥 ≤ 𝔫) (μ₀ : 𝐇 → F) :
    matrixDef_398 𝔱 𝔫 (IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ₀) ∈ matrixMatrixDef_134 𝔥 := by
  refine ⟨fun x hx => ?_, fun c hc => ?_⟩
  · have hX : (⟨x, h2 hx⟩ : 𝔫) ∈ submoduleMatrixDef_16 𝔱 𝔫 𝔥 h1 := hx
    rw [LieModule.eq_iSup_inf_genWeightSpace (N := submoduleMatrixDef_16 𝔱 𝔫 𝔥 h1)] at hX
    exact LieSubmodule.iSup_induction _
      (motive := fun y : 𝔫 => matrixDef_398 𝔱 𝔫 (IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ₀) * y.1 = y.1 * matrixDef_398 𝔱 𝔫 (IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ₀)) hX
      (fun χ y hy => by
        obtain ⟨h_le_hyp_5110, h_step_hyp_3004⟩ := (LieSubmodule.mem_inf _ _ _).1 hy
        by_cases hy0 : y = 0
        · subst hy0
          simp
        refine linear_recurrence_eq_of_matrix_lem_24 𝔱 𝔫 _ y.1 (fun μ => (χ : 𝐇 → F) + μ)
          (linear_recurrence_iff_of_matrix_lem 𝔱 𝔫 𝔥 μ₀ χ (AddSubgroup.subset_closure ⟨y, h_step_hyp_3004, hy0, h_le_hyp_5110⟩)) ?_
        intro μ v core_arithmetic_eq_lem_15176
        exact lie_mem_genWeightSpace_of_mem_genWeightSpace h_step_hyp_3004 core_arithmetic_eq_lem_15176)
      (by simp)
      (fun a b ha hb => by
        show matrixDef_398 𝔱 𝔫 _ * (a.1 + b.1) = (a.1 + b.1) * matrixDef_398 𝔱 𝔫 _
        rw [mul_add, add_mul, ha, hb])
  · refine linear_recurrence_eq_of_matrix_lem_24 𝔱 𝔫 _ c (fun μ => μ) (fun μ => Iff.rfl) ?_
    intro μ v core_arithmetic_eq_lem_15176
    show c *ᵥ v ∈ genWeightSpace (ι → F) μ
    rw [matrix_eq_zero_lem_150] at core_arithmetic_eq_lem_15176 ⊢
    intro h
    obtain ⟨k, hk⟩ := core_arithmetic_eq_lem_15176 h
    refine ⟨k, ?_⟩
    have hcomm : Commute c (h.1.1 - μ h • (1 : Matrix ι ι F)) := by
      unfold Commute SemiconjBy
      rw [mul_sub, sub_mul, hc h.1.1 (h1 h.2), mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [mulVec_mulVec, ← (hcomm.pow_right k).eq, ← mulVec_mulVec, hk, mulVec_zero]

theorem linear_recurrence_mem_of_matrix_lem (𝔥 : LieSubalgebra F (Matrix ι ι F))
    (hP : ∀ μ₀ : 𝐇 → F, ∀ x ∈ 𝔫, matrixDef_398 𝔱 𝔫 (IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ₀) * x = x * matrixDef_398 𝔱 𝔫 (IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ₀))
    (α : Weight F 𝐇 𝔫) : (α : 𝐇 → F) ∈ IsMatrixAbsMatrixExistsPred 𝔱 𝔫 𝔥 := by
  obtain ⟨e, he, he0⟩ := α.exists_ne_zero
  have hex : ∃ μ : 𝐇 → F, ∃ w ∈ genWeightSpace (ι → F) μ, e.1 *ᵥ w ≠ 0 := by
    by_contra hno
    push_neg at hno
    apply he0
    have core_arithmetic_eq_lem_7230 : ∀ v : ι → F, e.1 *ᵥ v = 0 := by
      intro v
      have core_arithmetic_eq_lem_15176 : v ∈ ⨆ μ : 𝐇 → F, genWeightSpace (ι → F) μ := by
        rw [iSup_genWeightSpace_eq_top F 𝐇 (ι → F)]
        exact LieSubmodule.mem_top v
      exact LieSubmodule.iSup_induction _ (motive := fun v => e.1 *ᵥ v = 0) core_arithmetic_eq_lem_15176 (fun μ w hw => hno μ w hw)
        (mulVec_zero _) (fun a b ha hb => by rw [mulVec_add, ha, hb, add_zero])
    apply Subtype.ext
    exact Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using core_arithmetic_eq_lem_7230 v)
  obtain ⟨μ, w, hw, h_step_hyp_55148⟩ := hex
  by_contra hα
  have hμ : μ ∈ IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ := by
    show μ - μ ∈ IsMatrixAbsMatrixExistsPred 𝔱 𝔫 𝔥
    rw [sub_self]
    exact zero_mem _
  have h_step_hyp_60128 : w ∈ submoduleDef_48 𝔱 𝔫 (IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ) :=
    le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) hμ hw
  have h_eq_hyp_372 : e.1 *ᵥ w ∈ submoduleDef_48 𝔱 𝔫 (IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ)ᶜ := by
    refine le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule)
      (show (α : 𝐇 → F) + μ ∈ (IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ)ᶜ from ?_) (lie_mem_genWeightSpace_of_mem_genWeightSpace he hw)
    intro hm
    apply hα
    have : (α : 𝐇 → F) + μ - μ ∈ IsMatrixAbsMatrixExistsPred 𝔱 𝔫 𝔥 := hm
    simpa using this
  have hc := congrArg (fun M => M *ᵥ w) (hP μ e.1 e.2)
  rw [← mulVec_mulVec, ← mulVec_mulVec] at hc
  have p1 : matrixDef_398 𝔱 𝔫 (IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ) *ᵥ w = w := by
    have := congrArg (fun f => f w) (matrix_eq_lem_662 𝔱 𝔫 (IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ))
    simp only [Matrix.toLin'_apply] at this
    rw [this]
    exact Submodule.projection_apply_of_mem_left _ h_step_hyp_60128
  have p2 : matrixDef_398 𝔱 𝔫 (IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ) *ᵥ (e.1 *ᵥ w) = 0 := by
    have := congrArg (fun f => f (e.1 *ᵥ w)) (matrix_eq_lem_662 𝔱 𝔫 (IsMatrixAbsMatrixIffPred 𝔱 𝔫 𝔥 μ))
    simp only [Matrix.toLin'_apply] at this
    rw [this]
    exact Submodule.projection_apply_of_mem_right _ h_eq_hyp_372
  rw [p1, p2] at hc
  exact h_step_hyp_55148 hc.symm
end h_step_hyp_56062

section h_step_hyp_38356
theorem linear_recurrence_mem_lem_8 {ι K M N : Type} [Fintype ι] [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced] (S : Set ι)
    (hneg : ∀ i ∈ S, ∀ k, P.root k = -P.root i → k ∈ S)
    (matrix_linear_le_lem_250 : ∀ i ∈ S, ∀ j ∈ S, ∀ k, P.root k = P.root i + P.root j → k ∈ S) :
    ∀ (l : List ι), (∀ j ∈ l, j ∈ S) → ∀ i, P.root i = (l.map P.root).sum → i ∈ S := by
  classical
  let B := P.posRootForm ℤ
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  intro hl i hi
  have hsum : B.posForm ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩
      ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩ =
      (l.map fun j => B.posForm ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩
        ⟨P.root j, Submodule.subset_span (Set.mem_range_self j)⟩).sum := by
    apply (algebraMap ℤ K).injective_int
    rw [B.algebraMap_posForm, map_list_sum, List.map_map]
    simp only [Function.comp_def, B.algebraMap_posForm]
    show B.form (P.root i) (P.root i) = _
    rw [hi, map_list_sum, List.map_map]
    rfl
  have hpos := B.zero_lt_posForm_apply_root i
  rw [hsum] at hpos
  have aux : ∀ l' : List ℤ, (∀ x ∈ l', x ≤ 0) → l'.sum ≤ 0 := fun l' h => by
    induction l' with
    | nil => simp
    | cons a t ih =>
      rw [List.sum_cons]
      exact add_nonpos (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
  obtain ⟨j, hjl, hj⟩ : ∃ j ∈ l, 0 < P.pairingIn ℤ i j := by
    by_contra hno
    push_neg at hno
    have : (l.map fun j => B.posForm ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩
        ⟨P.root j, Submodule.subset_span (Set.mem_range_self j)⟩).sum ≤ 0 :=
      aux _ fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact (B.posForm_apply_root_root_le_zero_iff i j).2 (hno j hj)
    exact absurd hpos (not_lt.2 this)
  by_cases hij : i = j
  · exact hij ▸ hl j hjl
  obtain ⟨k, hk⟩ := P.root_sub_root_mem_of_pairingIn_pos hj hij
  have h_step_hyp_4030 := List.perm_cons_erase hjl
  have hk' : P.root k = ((l.erase j).map P.root).sum := by
    rw [hk, hi, (h_step_hyp_4030.map P.root).sum_eq, List.map_cons, List.sum_cons, add_sub_cancel_left]
  have hlen : (l.erase j).length < n := by
    rw [← hn, List.length_erase_of_mem hjl]
    exact Nat.pred_lt (List.length_pos_of_mem hjl).ne'
  have h_step_hyp_19120 := ih _ hlen (l.erase j) rfl (fun x hx => hl x (List.mem_of_mem_erase hx)) k hk'
  exact matrix_linear_le_lem_250 k h_step_hyp_19120 j (hl j hjl) i (by rw [hk]; abel)
end h_step_hyp_38356

end PureShimura.BinaryPolynomial.MatrixLinearNs2568
