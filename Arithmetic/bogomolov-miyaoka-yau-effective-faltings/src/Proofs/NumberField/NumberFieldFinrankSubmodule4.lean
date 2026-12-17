module
public import Proofs.General.AuxLemmas224
public import Proofs.IntermediateField.IntermediateFieldPolySubmodule
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly17

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs2915
open aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs4790 aux_sym_5167.V Module

variable {k : Type} [Field k] {V : AuxNs4790 k}

variable [NumberField k]

theorem aux_lem_16026 (hP : intermediateFieldLinIndepDef) (hE : auxDef_8338) (hD : auxDef_13547) (hC : AuxNs3617)
    (A : V.AuxNs84) {y : V.K} (hy : Transcendental (intermediateFieldDef_55 A) y) : ¬ A.AuxNs6264 := by
  rintro ⟨c, hc, h_step_25427⟩
  obtain ⟨q, s, 𝒜, -, h_step_12015⟩ := hE k V Unit fun _ => A
  choose a ha using h_step_12015 ()
  obtain ⟨C, h_step_8670⟩ := hP k V.K (Fin (q + 1) ⊕ Unit) V.dim 𝒜.τ
    (Sum.elim (fun i => (a i)⁻¹) fun _ : Unit => y)
    (aux_lem_26419 hD 𝒜) (intermediate_field_lem 𝒜)
  set n := V.dim
  obtain ⟨m, h_step_20972, hmM⟩ :=
    (h_step_25427.and_eventually (Filter.eventually_ge_atTop (⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1))).exists
  rw [submodule_eq_lem_36] at h_step_20972
  have hm : 0 < m := by omega
  have h_step_53201 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < c * (m : ℝ) ^ n := by positivity
  have hfin : 0 < finrank k (aux_decl_58 A m) := by exact_mod_cast hpos.trans_le h_step_20972
  have := Module.finite_of_finrank_pos hfin
  set h := finrank k (aux_decl_58 A m)
  let f : Fin h → V.K := fun i => (Module.finBasis k (aux_decl_58 A m) i : V.K)
  have hf : LinearIndependent k f :=
    (Module.finBasis k (aux_decl_58 A m)).linearIndependent.map' (aux_decl_58 A m).subtype
      (Submodule.ker_subtype _)
  have hs : ∀ i, A.AuxNs6166 m (f i) := fun i => (Module.finBasis k (aux_decl_58 A m) i).2
  have hind := lin_indep_lem_57 A hm f hf hs hy
  have hbound := h_step_8670 (2 * m) ((m + 1) * h)
    ((fun p : Fin (m + 1) × Fin h => y ^ (p.1 : ℕ) * f p.2) ∘ finProdFinEquiv.symm)
    (hind.comp _ finProdFinEquiv.symm.injective)
    fun j => aux_lem_25647 A hC 𝒜.U 𝒜.covers a ha y
      (Nat.lt_succ_iff.mp (finProdFinEquiv.symm j).1.2) (hs _)
  have h_step_1080 : ((m : ℝ) + 1) * h ≤ C * (2 * m + 1) ^ n := by exact_mod_cast hbound
  have h3 : ((2 : ℝ) * m + 1) ^ n ≤ 3 ^ n * (m : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have key : c * ((m : ℝ) + 1) ≤ C * 3 ^ n := by
    have h1 : c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (C * 3 ^ n) * (m : ℝ) ^ n := by
      calc c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (h : ℝ) * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right h_step_20972 (by positivity)
        _ = ((m : ℝ) + 1) * h := mul_comm _ _
        _ ≤ C * (2 * m + 1) ^ n := h_step_1080
        _ ≤ C * (3 ^ n * (m : ℝ) ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (C * 3 ^ n) * (m : ℝ) ^ n := by ring
    nlinarith
  have hceil : (C : ℝ) * 3 ^ n / c < m := by
    have := Nat.le_ceil ((C : ℝ) * 3 ^ n / c)
    have hM : ((⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hmM
    push_cast at hM
    linarith
  rw [div_lt_iff₀ hc] at hceil
  nlinarith

end aux_sym_5167.AuxNs416.AuxNs2915
