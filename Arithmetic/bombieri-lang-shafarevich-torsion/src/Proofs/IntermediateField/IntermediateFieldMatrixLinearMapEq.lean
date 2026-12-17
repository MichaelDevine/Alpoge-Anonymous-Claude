module
public import Proofs.General.AuxLemmas259
public import Proofs.Scheme.SchemeSheafIntermediateFieldEq

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open Filter AlgebraicGeometry

namespace AuxNs2208

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem complex_eq_lem_429 (c : ℚ) (q : Fin g ⊕ Fin g → ℚ) : (c : ℂ) • aux_sym_5201 τ q = aux_sym_5201 τ fun j => c * q j := by
  simp only [aux_sym_5201, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

theorem aux_lem_8407 (q q' : Fin g ⊕ Fin g → ℚ) : aux_sym_5201 τ (fun j => q j + q' j) = aux_sym_5201 τ q + aux_sym_5201 τ q' := by
  simp only [aux_sym_5201, ← Matrix.mulVec_add]
  congr 1
  funext j
  simp

theorem of_complex_lem_501 {M : ℕ} {p p' : Fin g → ℂ} (h : AuxNs5872 τ M p) (h' : AuxNs5872 τ M p') :
    AuxNs5872 τ M (p + p') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  refine ⟨n + n', ?_⟩
  rw [← aux_lem_8407]
  congr 1
  funext j
  simp only [Pi.add_apply]
  push_cast
  ring

theorem of_complex_lem_90 {m M : ℕ} (hmM : m ∣ M) {p : Fin g → ℂ} (h : AuxNs5872 τ M p) : AuxNs5872 τ m p := by
  obtain ⟨k, rfl⟩ := hmM
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => k * n j, ?_⟩
  congr 1
  funext j
  push_cast
  ring

theorem complex_lem_350 {M : ℕ} {p : Fin g → ℂ} (h : AuxNs5872 τ M p) : AuxNs5872 τ 4 ((4 : ℂ) • p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => M * n j, ?_⟩
  have := complex_eq_lem_429 (τ := τ) 4 fun j => (M : ℚ) * n j
  push_cast at this ⊢
  rw [this]

theorem of_complex_lem_211 (m : ℕ) {p : Fin g → ℂ} (h : AuxNs5872 τ 1 p) : AuxNs5872 τ m (m • p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨n, ?_⟩
  have := complex_eq_lem_429 (τ := τ) (m : ℚ) fun j => ((1 : ℕ) : ℚ) * n j
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  push_cast at this ⊢
  rw [this]
  congr 1
  funext j
  ring

theorem of_complex_lem_930 {w w' : Fin g → ℂ} (h : AuxNs5872 τ 4 ((4 : ℂ) • w - (4 : ℂ) • w')) :
    AuxNs5872 τ 1 (w - w') := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, smul_right_injective (Fin g → ℂ) (by norm_num : (4 : ℂ) ≠ 0) ?_⟩
  have := complex_eq_lem_429 (τ := τ) 4 fun j => ((1 : ℕ) : ℚ) * n j
  simp only
  rw [smul_sub, hn]
  push_cast at this ⊢
  rw [this]
  congr 1
  funext j
  ring

variable [Algebra aux_sym_7787 ℂ]

theorem of_alg_hom_complex_lem_11 {M : ℕ} (aux_sym_8036 : ∀ z, aux_sym_3667 M τ z ≠ 0)
    (hper : ∀ z w, (∃ κ : ℂ, aux_sym_3667 M τ z = κ • aux_sym_3667 M τ w) ↔ AuxNs5872 τ M (z - w))
    {σ : ℂ ≃ₐ[aux_sym_7787] ℂ} {z w w' : Fin g → ℂ} (h : AuxNs3684 τ M σ z w) (h' : AuxNs3684 τ M σ z w') :
    AuxNs5872 τ M (w - w') := by
  obtain ⟨κ, hκ⟩ := h
  obtain ⟨κ', hκ'⟩ := h'
  have h_step_18868 : κ ≠ 0 := by
    rintro rfl
    apply aux_sym_8036 z
    funext c
    have := congrFun hκ c
    simp only [zero_smul, Pi.zero_apply] at this
    exact (map_eq_zero_iff σ σ.injective).1 this
  refine (hper w w').1 ⟨κ⁻¹ * κ', ?_⟩
  rw [mul_smul, ← hκ', hκ, smul_smul, inv_mul_cancel₀ h_step_18868, one_smul]

theorem ring_hom_complex_eq_of_alg_hom_lem {M : ℕ} {K : Type} [Field K] {A : AuxNs6036 K} {a : K →+* aux_sym_7787} {m : ℕ}
    {u : (Fin g → ℂ) →+ A.aux_decl_252 ((algebraMap aux_sym_7787 ℂ).comp a)} (hU : AuxNs1110 A a τ m u) (hm : 0 < m)
    (hmM : m ∣ M) (h_step_43059 : ∀ z, aux_sym_3667 M τ z ≠ 0)
    (h_step_34669 : ∀ z w, (∃ κ : ℂ, aux_sym_3667 M τ z = κ • aux_sym_3667 M τ w) ↔ AuxNs5872 τ M (z - w))
    (h_step_2173 : ∀ z, aux_sym_3667 4 τ z ≠ 0)
    (h_step_35375 : ∀ z w, (∃ κ : ℂ, aux_sym_3667 4 τ z = κ • aux_sym_3667 4 τ w) ↔ AuxNs5872 τ 4 (z - w))
    (σ : ℂ ≃ₐ[aux_sym_7787] ℂ) (h_step_13865 : ∀ z, ∃ w, AuxNs3684 τ M σ z w)
    (hsum : ∀ z₁ z₂ w₁ w₂, AuxNs3684 τ M σ z₁ w₁ → AuxNs3684 τ M σ z₂ w₂ → AuxNs3684 τ M σ (z₁ + z₂) (w₁ + w₂))
    (h_step_5414 : ∀ z w, AuxNs3684 τ M σ z w → AuxNs3684 τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w))
    (h : (σ : ℂ →+* ℂ).comp ((algebraMap aux_sym_7787 ℂ).comp a) = (algebraMap aux_sym_7787 ℂ).comp a)
    {z w : Fin g → ℂ} (hzw : AuxNs3684 τ M σ z w) : A.schemeRingHomDef_20 (σ : ℂ →+* ℂ) h (u z) = u w := by
  choose W hW using h_step_13865
  have h_step_12634 : ∀ p, AuxNs5872 τ m p → u p = 0 := hU.high
  have h_step_40387 : ∀ z w, AuxNs3684 τ M σ z w → u w = u (W z) := fun z w h' => by
    rw [← sub_eq_zero, ← map_sub]
    exact h_step_12634 _ (of_complex_lem_90 hmM (of_alg_hom_complex_lem_11 h_step_43059 h_step_34669 h' (hW z)))
  let D : (Fin g → ℂ) →+ A.aux_decl_252 ((algebraMap aux_sym_7787 ℂ).comp a) :=
    AddMonoidHom.mk' (fun z => A.schemeRingHomDef_20 (σ : ℂ →+* ℂ) h (u z) - u (W z)) fun z₁ z₂ => by
      simp only [map_add]
      rw [← h_step_40387 _ _ (hsum _ _ _ _ (hW z₁) (hW z₂)), map_add]
      abel
  have hD : ∀ z, m • D z = 0 := fun z => by
    obtain ⟨w', hw', h4⟩ := hU.aux_sym_8187 σ h z
    have hp : AuxNs5872 τ 1 (w' - W z) :=
      of_complex_lem_930 (of_alg_hom_complex_lem_11 h_step_2173 h_step_35375 h4 (h_step_5414 _ _ (hW z)))
    show m • (A.schemeRingHomDef_20 (σ : ℂ →+* ℂ) h (u z) - u (W z)) = 0
    rw [hw', ← map_sub, ← map_nsmul]
    exact h_step_12634 _ (of_complex_lem_211 m hp)
  have hD0 : D z = 0 := by
    have hz : z = m • ((m : ℂ)⁻¹ • z) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
    rw [hz, map_nsmul]
    exact hD _
  have : A.schemeRingHomDef_20 (σ : ℂ →+* ℂ) h (u z) - u (W z) = 0 := hD0
  rw [sub_eq_zero] at this
  rw [this, h_step_40387 z w hzw]

end AuxNs2208

open AuxNs2208 in
public theorem aux_lem_31038 : auxDef_12261 := by
  intro h_step_50758 h_step_12801 h_step_43374 h_step_17875 h_step_50780 h_step_38548 h_step_50015 h_step_80
  intro _ g M hM τ hEven hAlg E _ _ x hx Θ K _ _ A a m u G F _ _ j hT hU hmM hG h_step_6865
  obtain ⟨h_step_43059, h_step_34669, h_step_39652, -⟩ := h_step_12801 g M hM τ hEven hAlg
  obtain ⟨h_step_2173, h_step_35375, -⟩ := h_step_12801 g 4 (by norm_num) τ ⟨2, rfl⟩ hAlg
  obtain ⟨h_step_7328, h_step_23409⟩ := h_step_17875 g M hM τ hEven hAlg E x hx
  obtain ⟨h_step_54569, -, hψ⟩ := h_step_50015 K A ((algebraMap aux_sym_7787 ℂ).comp a)
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmM hM
  have hsum : ∀ σ z₁ z₂ w₁ w₂, AuxNs3684 τ M σ z₁ w₁ → AuxNs3684 τ M σ z₂ w₂ → AuxNs3684 τ M σ (z₁ + z₂) (w₁ + w₂) := by
    intro σ z₁ z₂ w₁ w₂ h₁ h₂
    let T : (Bool → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun v => v false + v true
        map_add' := fun v v' => by simp only [Pi.add_apply]; abel
        map_smul' := fun c v => by simp only [Pi.smul_apply, smul_add, RingHom.id_apply] }
    exact h_step_43374 g M hM τ hEven hAlg g M τ Bool T hM hEven hAlg
      (fun v aux_sym_6589 => of_complex_lem_501 (aux_sym_6589 false) (aux_sym_6589 true)) σ (fun b => bif b then z₂ else z₁)
      (fun b => bif b then w₂ else w₁) (fun b => by cases b; exacts [h₁, h₂])
  have h_step_5414 : ∀ σ z w, AuxNs3684 τ M σ z w → AuxNs3684 τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w) := by
    intro σ z w h
    let T : (Unit → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun v => (4 : ℂ) • v ()
        map_add' := fun v v' => smul_add _ _ _
        map_smul' := fun c v => by simp only [Pi.smul_apply, RingHom.id_apply]; exact smul_comm _ _ _ }
    exact h_step_43374 g M hM τ hEven hAlg g 4 τ Unit T (by norm_num) ⟨2, rfl⟩ hAlg
      (fun v aux_sym_6589 => complex_lem_350 (aux_sym_6589 ())) σ (fun _ => z) (fun _ => w) (fun _ => h)
  have hσ : ∀ σ : ℂ ≃ₐ[aux_sym_7787] ℂ, (σ : ℂ →+* ℂ).comp ((algebraMap aux_sym_7787 ℂ).comp a) = (algebraMap aux_sym_7787 ℂ).comp a :=
    fun σ => RingHom.ext fun c => by simp
  have hgen : ∀ᶠ z in residual (Fin g → ℂ), (∃ ev : E →ₐ[aux_sym_7787] ℂ, AuxNs1041 τ x z ev) ∧
      ∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ O := by
    refine Filter.Eventually.and ?_ ?_
    · rw [← (Homeomorph.funUnique Unit (Fin g → ℂ)).residual_map_eq]
      exact Filter.eventually_map.2 ((h_step_23409 Unit).mono fun z ⟨ev, aux_sym_6589, _⟩ => ⟨ev (), aux_sym_6589 ()⟩)
    · haveI := h_step_54569
      refine eventually_countable_forall.2 fun O => ?_
      by_cases hO : Nonempty O
      · exact (hU.dense O hO).mono fun z hz _ => hz
      · exact Filter.Eventually.of_forall fun z h => absurd h hO
  obtain ⟨z, ⟨ev, aux_sym_6589⟩, hd⟩ := (dense_of_mem_residual hgen).nonempty
  obtain ⟨h_step_36782, h_step_56067, h_step_45523⟩ := hψ (u z) hd
  let e : F →ₐ[aux_sym_7787] ℂ := ev.comp j
  have hinj : Function.Injective e := (e : F →+* ℂ).injective
  haveI : Countable E := h_step_7328
  haveI : Countable F := Function.Injective.countable (j : F →+* E).injective
  have key : ∀ σ : ℂ ≃ₐ[aux_sym_7787] ℂ, (σ : ℂ →+* ℂ).comp h_step_36782 = h_step_36782 ↔ ∀ f, σ (e f) = e f := fun σ => by
    obtain ⟨w, hw⟩ := h_step_39652 σ z
    have aux_sym_5060 := ring_hom_complex_eq_of_alg_hom_lem hU hm hmM h_step_43059 h_step_34669 h_step_2173 h_step_35375 σ (h_step_39652 σ) (hsum σ) (h_step_5414 σ) (hσ σ) hw
    have h1 : (σ : ℂ →+* ℂ).comp h_step_36782 = h_step_36782 ↔ w - z ∈ u.ker := by
      rw [← h_step_45523 (σ : ℂ →+* ℂ) (hσ σ), aux_sym_5060, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine h1.trans ((h_step_38548 g M hM τ hEven hAlg E x hx Θ (· ∈ u.ker) G z ev σ w hT hG aux_sym_6589 hw).symm.trans ?_)
    constructor
    · intro h f
      exact h (j f) ((h_step_6865 (j f)).1 ⟨f, rfl⟩)
    · intro h y hy
      obtain ⟨f, rfl⟩ := (h_step_6865 y).2 hy
      exact h f
  have hrange : ∀ y, h_step_36782 y ∈ e.range := fun y =>
    (AlgHom.mem_range e).2 ((h_step_50758 F e).1 (h_step_36782 y) fun σ h_step_119 => RingHom.congr_fun ((key σ).2 h_step_119) y)
  let ψ : A.auxDef_212 →+* F :=
    (AlgEquiv.ofInjective e hinj).symm.toAlgHom.toRingHom.comp (h_step_36782.codRestrict e.range hrange)
  have he : ∀ y, e (ψ y) = h_step_36782 y := fun y => by
    rw [← AlgEquiv.ofInjective_apply e hinj (ψ y)]
    show ((AlgEquiv.ofInjective e hinj) ((AlgEquiv.ofInjective e hinj).symm ⟨h_step_36782 y, hrange y⟩) : ℂ) = h_step_36782 y
    rw [AlgEquiv.apply_symm_apply]
  have hcomp : ψ.comp (algebraMap K A.auxDef_212) = (algebraMap aux_sym_7787 F).comp a := by
    ext c
    apply hinj
    change e (ψ (algebraMap K A.auxDef_212 c)) = e (algebraMap aux_sym_7787 F (a c))
    rw [he, AlgHom.commutes]
    exact RingHom.congr_fun h_step_56067 c
  have hadj : IntermediateField.adjoin aux_sym_7787 (Set.range ψ) = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    set Φ := IntermediateField.adjoin aux_sym_7787 (Set.range ψ)
    haveI : Countable Φ := Subtype.countable
    obtain ⟨φ, hφ⟩ := (h_step_50758 Φ (e.comp Φ.val)).1 (e f) fun σ h_step_12393 => by
      have hfix : (σ : ℂ →+* ℂ).comp h_step_36782 = h_step_36782 := RingHom.ext fun y => by
        have := h_step_12393 ⟨ψ y, IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩⟩
        simp only [AlgHom.comp_apply, IntermediateField.val_mk, he] at this
        exact this
      exact (key σ).1 hfix f
    have : (φ : F) = f := hinj hφ
    exact this ▸ φ.2
  exact ⟨ψ, h_step_80 K A.auxDef_212 F a ψ (fun y hy => aux_sym_5167.aux_sym_6953.aux_sym_2750 K A y hy) hcomp hadj⟩

end aux_sym_5167.aux_sym_6953.Dual
