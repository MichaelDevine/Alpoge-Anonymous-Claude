import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

open Module

namespace FinrankSubmoduleNs16

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_lem_14900 (hL : AuxNs2638) (P : aux_sym_9762 k F) {a : F} (ha : P.aux_decl_218 0 a) (m : ℕ) :
    P.aux_decl_218 0 (a ^ m) := by
  induction m with
  | zero => exact Or.inr (by rw [pow_zero, P.aux_lem_603 hL.aux_sym_7194])
  | succ m ih => simpa [pow_succ] using P.aux_sym_1014 hL.aux_sym_7194 ih ha

theorem eq_zero_of_submodule_finset_lem (hL : AuxNs2638) {s s' : F} {Γ : Finset (aux_sym_9762 k F)} {W : Submodule k F}
    (hΓ : ∀ P ∈ Γ, P.aux_sym_61 s = 1 ∧ P.aux_sym_61 s' = 0) (hs' : s' ≠ 0)
    (hW : ∀ w ∈ W, (∀ P ∈ Γ, P.aux_decl_218 0 w) ∧ ((∀ P ∈ Γ, P.aux_decl_218 1 w) → w = 0))
    (n : ℕ) (w : Fin (n + 1) → F) (hw : ∀ i, w i ∈ W)
    (h : ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i = 0) : w 0 = 0 := by
  have hM := hL.aux_sym_7194
  refine (hW _ (hw 0)).2 fun P hP => ?_
  obtain ⟨h1, h0⟩ := hΓ P hP
  have hs1 : P.aux_decl_218 1 s := Or.inr h1.ge
  have hs0 : P.aux_decl_218 0 s := P.aux_lem_27824 (by norm_num) hs1
  have h_step_44136 : P.aux_decl_218 0 s' := Or.inr h0.ge
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, Fin.val_succ] at h
  have h_step_12352 : P.aux_decl_218 1 (∑ i : Fin n, s ^ ((i : ℕ) + 1) * s' ^ (n - ((i : ℕ) + 1)) * w i.succ) := by
    refine P.sum_mem_of_finset_lem_38 hL.aux_sym_3120 _ 1 _ fun i _ => ?_
    have hp : P.aux_decl_218 (0 + 1) (s ^ (i : ℕ) * s) := P.aux_sym_1014 hM (aux_lem_14900 hL P hs0 _) hs1
    rw [← pow_succ] at hp
    have := P.aux_sym_1014 hM (P.aux_sym_1014 hM hp (aux_lem_14900 hL P h_step_44136 (n - ((i : ℕ) + 1))))
      ((hW _ (hw i.succ)).1 P hP)
    exact P.aux_lem_27824 (by norm_num) this
  have hhead : P.aux_decl_218 1 (s' ^ n * w 0) := by
    rw [eq_neg_of_add_eq_zero_left h]
    exact P.aux_sym_7075 hM h_step_12352
  by_cases hw0 : w 0 = 0
  · exact Or.inl hw0
  rcases hhead with hz | hz
  · exact absurd hz (mul_ne_zero (pow_ne_zero _ hs') hw0)
  refine Or.inr ?_
  rw [hM k F P _ _ (pow_ne_zero _ hs') hw0, P.aux_lem_108 hM hs', h0, mul_zero, zero_add] at hz
  exact hz

theorem sum_eq_zero_of_submodule_finset_lem (hL : AuxNs2638) {s s' : F} {Γ : Finset (aux_sym_9762 k F)} {W : Submodule k F}
    (hΓ : ∀ P ∈ Γ, P.aux_sym_61 s = 1 ∧ P.aux_sym_61 s' = 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hW : ∀ w ∈ W, (∀ P ∈ Γ, P.aux_decl_218 0 w) ∧ ((∀ P ∈ Γ, P.aux_decl_218 1 w) → w = 0)) (n : ℕ) :
    ∀ w : Fin (n + 1) → F, (∀ i, w i ∈ W) →
      ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i = 0 → ∀ i, w i = 0 := by
  induction n with
  | zero =>
    intro w hw h i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact eq_zero_of_submodule_finset_lem hL hΓ hs' hW 0 w hw h
  | succ n ih =>
    intro w hw h
    have h0 := eq_zero_of_submodule_finset_lem hL hΓ hs' hW (n + 1) w hw h
    rw [Fin.sum_univ_succ, h0, mul_zero, zero_add] at h
    have hsum : s * ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i.succ = 0 := by
      rw [Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, Nat.add_sub_add_right, pow_succ]
      ring
    have h_step_12352 := ih (fun i => w i.succ) (fun i => hw _) ((mul_eq_zero.mp hsum).resolve_left hs)
    intro i
    exact Fin.cases h0 h_step_12352 i

def auxDef_10546 (s s' : F) (W : Submodule k F) (n : ℕ) : (Fin (n + 1) → W) →ₗ[k] F where
  toFun w := ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F)
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum]

end FinrankSubmoduleNs16

open FinrankSubmoduleNs16 in
theorem aux_lem_25950 : auxDef_3401 := by
  intro hL k F _ _ _ _ s s' Γ W n hs hs' hΓ h_step_40416 hW
  have hinj : Function.Injective (auxDef_10546 s s' W n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    change ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F) = 0 at hw
    have h0 := sum_eq_zero_of_submodule_finset_lem hL hΓ hs hs' hW n (fun i => (w i : F)) (fun i => (w i).2) hw
    funext i
    exact Subtype.ext (h0 i)
  have hmem : ∀ x ∈ ({s, s'} : Set F), x ∈ Submodule.span k {s, s'} := fun x hx =>
    Submodule.subset_span hx
  have hrange : LinearMap.range (auxDef_10546 s s' W n) ≤
      (Submodule.span k {s, s'} ^ n * W : Submodule k F) := by
    rintro _ ⟨w, rfl⟩
    change ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F) ∈ _
    refine Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul ?_ (w i).2
    have hp := Submodule.mul_mem_mul
      (Submodule.pow_mem_pow _ (hmem s (by simp)) (i : ℕ))
      (Submodule.pow_mem_pow _ (hmem s' (by simp)) (n - i))
    rwa [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp i.2)] at hp
  have : Module.Finite k (Submodule.span k {s, s'} ^ n * W : Submodule k F) :=
    Module.Finite.iff_fg.mpr ((Submodule.FG.pow (Submodule.fg_span (Set.toFinite _)) n).mul
      (Module.Finite.iff_fg.mp h_step_40416))
  calc (n + 1) * finrank k W = finrank k (Fin (n + 1) → W) := by
        simp [Module.finrank_pi_fintype]
    _ = finrank k (LinearMap.range (auxDef_10546 s s' W n)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ _ := Submodule.finrank_mono hrange

end aux_sym_5167.AuxNs6291.Pair
