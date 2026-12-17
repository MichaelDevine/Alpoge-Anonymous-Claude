module
public import Proofs.General.AuxLemmas259

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open Filter

namespace AuxNs6306

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem complex_eq_lem_429 (c : ℚ) (q : Fin g ⊕ Fin g → ℚ) : (c : ℂ) • aux_sym_5201 τ q = aux_sym_5201 τ fun j => c * q j := by
  simp only [aux_sym_5201, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

theorem aux_eq_lem_9252 (q : Fin g ⊕ Fin g → ℚ) : aux_sym_5201 τ (fun j => -q j) = -aux_sym_5201 τ q := by
  simp only [aux_sym_5201, ← Matrix.mulVec_neg]
  congr 1
  funext j
  simp

theorem of_complex_lem_282 {M : ℕ} {p : Fin g → ℂ} (h : AuxNs5872 τ M p) : AuxNs5872 τ M (-p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨-n, ?_⟩
  rw [← aux_eq_lem_9252]
  congr 1
  funext j
  simp only [Pi.neg_apply]
  push_cast
  ring

theorem iff_of_complex_lem_63 {M : ℕ} {p q : Fin g → ℂ} : AuxNs5872 τ M (p - q) ↔ AuxNs5872 τ M (q - p) :=
  ⟨fun h => neg_sub p q ▸ of_complex_lem_282 h, fun h => neg_sub q p ▸ of_complex_lem_282 h⟩

theorem complex_iff_lem_80 {c : ℕ} (hc : 0 < c) {p : Fin g → ℂ} : AuxNs5872 τ c ((c : ℂ) • p) ↔ AuxNs5872 τ 1 p := by
  have key : ∀ n : Fin g ⊕ Fin g → ℤ, (c : ℂ) • aux_sym_5201 τ (fun j => ((1 : ℕ) : ℚ) * n j) = aux_sym_5201 τ fun j => (c : ℚ) * n j :=
    fun n => by
      have := complex_eq_lem_429 (τ := τ) (c : ℚ) fun j => (n j : ℚ)
      simp only [Rat.cast_natCast] at this
      simpa only [Nat.cast_one, one_mul] using this
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, smul_right_injective (Fin g → ℂ) (Nat.cast_ne_zero.2 hc.ne' : (c : ℂ) ≠ 0) ?_⟩
    simp only
    rw [hn, key]
  · rintro ⟨n, rfl⟩
    exact ⟨n, key n⟩

end AuxNs6306

open AuxNs6306 in
public theorem aux_lem_14011 : auxDef_6799 := by
  intro h_step_50758 h_step_12801 h_step_43374 h_step_17875 aux_sym_5794 h_step_38548
  intro _ g M hM τ hEven hAlg E _ _ x hx Θ J _ Λ G F g' R hR W T Ψ _ _ x' hT hG h_step_6865 h_step_35856 h_step_30930 hx' h_step_21680
  obtain ⟨-, -, h_step_39652, -⟩ := h_step_12801 g M hM τ hEven hAlg
  obtain ⟨h_step_7328, h_step_23409⟩ := h_step_17875 g M hM τ hEven hAlg E x hx
  obtain ⟨h_step_19498, h_step_52598⟩ := h_step_17875 g' R hR W h_step_35856 h_step_30930 Ψ x' hx'
  haveI : Countable E := h_step_7328
  haveI : Countable Ψ := h_step_19498
  have h_step_12408 : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  let T' : (J → Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ) := (R : ℂ) • T.toLinearMap
  have hT' : ∀ z, T' z = (R : ℂ) • T z := fun z => rfl
  have h_step_33016 : ∀ j p, AuxNs5872 τ M p → Λ j p := by
    rintro j p ⟨n, hn⟩
    have aux_sym_7333 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine (hG j p).2 ⟨fun k => M * M * n k, ?_, ?_⟩
    · rw [hn]
      congr 1
      funext k
      push_cast
      field_simp
    · have h0 : (fun k => (((M * M * n k : ℤ)) : ZMod (M ^ 2))) = 0 := by
        funext k
        have : ((M ^ 2 : ℕ) : ZMod (M ^ 2)) = 0 := ZMod.natCast_self _
        rw [Pi.zero_apply]
        push_cast at this ⊢
        rw [← sq, this, zero_mul]
      rw [h0]
      exact zero_mem _
  have h_step_24917 : ∀ z : J → Fin g → ℂ, (∀ j, AuxNs5872 τ M (z j)) → AuxNs5872 W R (T' z) := fun z hz => by
    rw [hT']
    exact (complex_iff_lem_80 hR).2 ((h_step_21680 z).2 fun j => h_step_33016 j _ (hz j))
  let e : (J → Fin g → ℂ) ≃ₜ (Unit → Fin g' → ℂ) :=
    (T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.smulOfNeZero (R : ℂ) h_step_12408)).trans
      (Homeomorph.funUnique Unit (Fin g' → ℂ)).symm
  have he : ∀ z, e z () = T' z := fun z => rfl
  have hgen : ∀ᶠ z in residual (J → Fin g → ℂ), (∃ ev : J → E →ₐ[aux_sym_7787] ℂ, (∀ j, AuxNs1041 τ x (z j) (ev j)) ∧
      AuxNs348 (E := fun _ => E) ev) ∧ ∃ aux_sym_6025 : Ψ →ₐ[aux_sym_7787] ℂ, AuxNs1041 W x' (T' z) aux_sym_6025 := by
    refine (h_step_23409 J).and ?_
    have hW' := h_step_52598 Unit
    rw [← e.residual_map_eq] at hW'
    exact (Filter.eventually_map.1 hW').mono fun z ⟨ev, aux_sym_6589, _⟩ => ⟨ev (), he z ▸ aux_sym_6589 ()⟩
  obtain ⟨z, ⟨ev, aux_sym_6589, hind⟩, aux_sym_6025, hv'⟩ := (dense_of_mem_residual hgen).nonempty
  have hinj : Function.Injective aux_sym_6025 := (aux_sym_6025 : Ψ →+* ℂ).injective
  have key : ∀ σ : ℂ ≃ₐ[aux_sym_7787] ℂ, (∀ y, σ (aux_sym_6025 y) = aux_sym_6025 y) ↔ ∀ j (f : F j), σ (ev j f) = ev j f := by
    intro σ
    choose w hw using fun j => h_step_39652 σ (z j)
    have h_step_25008 : AuxNs3684 W R σ (T' z) (T' w) := h_step_43374 g M hM τ hEven hAlg g' R W J T' hR h_step_35856 h_step_30930 h_step_24917 σ z w hw
    obtain ⟨-, h_step_27897, hvp, -⟩ := aux_sym_5794 g' R hR W h_step_35856 h_step_30930 Ψ x' hx' (T' z) aux_sym_6025 hv'
    have hq : AuxNs1041 W x' (T' w) ((σ : ℂ →ₐ[aux_sym_7787] ℂ).comp aux_sym_6025) := (h_step_27897 σ (T' w)).1 h_step_25008
    have h1 : (∀ y, σ (aux_sym_6025 y) = aux_sym_6025 y) ↔ AuxNs5872 W R (T' w - T' z) := by
      constructor
      · intro h
        have hc : (σ : ℂ →ₐ[aux_sym_7787] ℂ).comp aux_sym_6025 = aux_sym_6025 := AlgHom.ext h
        rw [hc] at hq
        exact iff_of_complex_lem_63.1 ((hvp (T' w)).1 hq)
      · intro h y
        have hq' : AuxNs1041 W x' (T' w) aux_sym_6025 := (hvp (T' w)).2 (iff_of_complex_lem_63.1 h)
        obtain ⟨huniq, -⟩ := aux_sym_5794 g' R hR W h_step_35856 h_step_30930 Ψ x' hx' (T' w) aux_sym_6025 hq'
        exact AlgHom.congr_fun (huniq _ hq) y
    have h2 : AuxNs5872 W R (T' w - T' z) ↔ ∀ j, Λ j (w j - z j) := by
      rw [← map_sub, hT', complex_iff_lem_80 hR, h_step_21680]
      rfl
    refine h1.trans (h2.trans (forall_congr' fun j => ?_))
    refine (h_step_38548 g M hM τ hEven hAlg E x hx Θ (Λ j) (G j) (z j) (ev j) σ (w j) hT (hG j) (aux_sym_6589 j) (hw j)).symm.trans ?_
    constructor
    · intro h f
      exact h f ((h_step_6865 j f).1 ⟨f, rfl⟩)
    · intro h y hy
      obtain ⟨f, rfl⟩ := (h_step_6865 j y).2 hy
      exact h f
  have aux_sym_7472 : ∀ j (f : F j), ev j f ∈ aux_sym_6025.range := fun j f =>
    (h_step_50758 Ψ aux_sym_6025).1 (ev j f) fun σ hσ => (key σ).1 hσ j f
  let i : ∀ j, F j →ₐ[aux_sym_7787] Ψ := fun j =>
    (AlgEquiv.ofInjective aux_sym_6025 hinj).symm.toAlgHom.comp (((ev j).comp (F j).val).codRestrict aux_sym_6025.range (aux_sym_7472 j))
  have hi : ∀ j f, aux_sym_6025 (i j f) = ev j f := fun j f => by
    rw [← AlgEquiv.ofInjective_apply aux_sym_6025 hinj (i j f)]
    show ((AlgEquiv.ofInjective aux_sym_6025 hinj) ((AlgEquiv.ofInjective aux_sym_6025 hinj).symm ⟨ev j f, aux_sym_7472 j f⟩) : ℂ) = ev j f
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨i, ?_, ?_⟩
  · intro j n y hy
    have h_step_40408 : LinearIndependent aux_sym_7787 ((F j).val.toLinearMap ∘ y) :=
      hy.map' _ (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    have hE := hind j n _ h_step_40408
    rw [linearIndependent_iff'] at hE ⊢
    intro s c hs k hk
    have hmem : ∀ b ∈ IntermediateField.adjoin aux_sym_7787 (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j')),
        aux_sym_6025 b ∈ IntermediateField.adjoin aux_sym_7787 (⋃ (j' : J) (_ : j' ≠ j), Set.range (ev j')) := by
      intro b hb
      have hb' : aux_sym_6025 b ∈ (IntermediateField.adjoin aux_sym_7787 (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))).map aux_sym_6025 :=
        ⟨b, hb, rfl⟩
      rw [IntermediateField.adjoin_map] at hb'
      refine IntermediateField.adjoin.mono _ _ _ ?_ hb'
      rintro _ ⟨a, ha, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_range] at ha ⊢
      obtain ⟨j', hj', f, rfl⟩ := ha
      exact ⟨j', hj', f, (hi j' f).symm⟩
    have := hE s (fun k => ⟨aux_sym_6025 (c k), hmem _ (c k).2⟩) (by
      have h := congrArg aux_sym_6025 hs
      simp only [map_sum, map_zero, Function.comp_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Function.comp_apply, Algebra.smul_def, map_mul, hi]
      rfl) k hk
    have h0 := congrArg Subtype.val this
    exact Subtype.ext (hinj (by simpa using h0))
  · refine eq_top_iff.2 fun a _ => ?_
    set Φ := IntermediateField.adjoin aux_sym_7787 (⋃ j, Set.range (i j))
    haveI : Countable Φ := Subtype.countable
    obtain ⟨φ, hφ⟩ := (h_step_50758 Φ (aux_sym_6025.comp Φ.val)).1 (aux_sym_6025 a) fun σ h_step_12393 => by
      have hfix : ∀ j (f : F j), σ (ev j f) = ev j f := fun j f => by
        have := h_step_12393 ⟨i j f, IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, f, rfl⟩)⟩
        simpa only [AlgHom.comp_apply, IntermediateField.val_mk, hi] using this
      exact (key σ).2 hfix a
    have : (φ : Ψ) = a := hinj hφ
    exact this ▸ φ.2

end aux_sym_5167.aux_sym_6953.Dual
