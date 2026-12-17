import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero2
import Proofs.Derivation.DerivationAlgHom2

noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs916
open AuxNs6291 IntermediateField AuxNs4238
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (L : AuxNs2638)

omit [AuxNs699 k K] in
theorem aux_eq_lem_14604 (a b : ℤ) (D1 D2 : AuxNs84 k K) :
    AuxNs84.aux_sym_377 (a • D1 + b • D2) = a * D1.aux_sym_377 + b * D2.aux_sym_377 := by
  unfold AuxNs84.aux_sym_377
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl)]
  simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]

omit [AuxNs699 k K] in
theorem aux_le_lem_931 (D : AuxNs84 k K) (h : 0 ≤ D) : 0 ≤ D.aux_sym_377 :=
  Finset.sum_nonneg fun P _ => by simpa using Finsupp.le_def.mp h P

include L

theorem aux_lem_27939 {P : aux_sym_9762 k K} {a : ℤ} {f : K} (h : P.aux_decl_218 a f) (m : ℕ) :
    P.aux_decl_218 (m * a) (f ^ m) := by
  induction m with
  | zero => simpa using aux_sym_1816 L P 1
  | succ m ih =>
    rw [pow_succ]
    have := aux_sym_1014 L ih h
    push_cast
    convert this using 2; ring

theorem aux_le_lem_6016 {x y : K} (hP : auxDef_4562) (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (n : ℕ) (hN : Module.finrank k⟮x⟯ K ≤ n)
    (hy : aux_sym_7568 k y ≤ n) : aux_sym_2928 k K ≤ n ^ 2 := by
  have hPl := hP k K
  obtain ⟨hrk, hpos⟩ := hPl.rank x hxc
  obtain ⟨aux_sym_2678, h_step_41043, h_step_51708, hxE⟩ := (hPl.le x (aux_sym_7568 k x)).mp le_rfl
  obtain ⟨aux_sym_9597, h_step_45560, h_step_6878, h_step_40408⟩ := (hPl.le y (aux_sym_7568 k y)).mp le_rfl
  have h_step_11128 : aux_sym_7568 k x ≤ aux_sym_2678.aux_sym_377.toNat :=
    (hPl.le x _).mpr ⟨aux_sym_2678, h_step_41043, Int.self_le_toNat _, hxE⟩
  set N := Module.finrank k⟮x⟯ K with h_step_50861
  set g := aux_sym_2928 k K with hg
  have h_step_42356 : 0 ≤ aux_sym_9597.aux_sym_377 := aux_le_lem_931 aux_sym_9597 h_step_45560
  let E : AuxNs84 k K := ((2 * g : ℕ) : ℤ) • aux_sym_2678 + ((N : ℤ) - 1) • aux_sym_9597
  have h_step_30953 : E.aux_sym_377 = ((2 * g : ℕ) : ℤ) * aux_sym_2678.aux_sym_377 + ((N : ℤ) - 1) * aux_sym_9597.aux_sym_377 := aux_eq_lem_14604 _ _ _ _
  have h_step_11403 : ∀ P, E P = ((2 * g : ℕ) : ℤ) * aux_sym_2678 P + ((N : ℤ) - 1) * aux_sym_9597 P := by
    intro P; simp [E]
  have hmem : ∀ p : Fin (2 * g + 1) × Fin N, x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) ∈ aux_sym_2217 k E := by
    intro p
    rw [L.aux_sym_3971 k K]
    intro P
    have hx := (L.aux_sym_3971 k K aux_sym_2678 x).mp hxE P
    have hy' := (L.aux_sym_3971 k K aux_sym_9597 y).mp h_step_40408 P
    have h1 := aux_sym_1014 L (aux_lem_27939 L hx p.1) (aux_lem_27939 L hy' p.2)
    apply aux_lem_27824 L h1
    have a1 : 0 ≤ aux_sym_2678 P := by simpa using Finsupp.le_def.mp h_step_41043 P
    have a2 : 0 ≤ aux_sym_9597 P := by simpa using Finsupp.le_def.mp h_step_45560 P
    have aux_sym_8407 : ((p.1 : ℕ) : ℤ) ≤ ((2 * g : ℕ) : ℤ) := by have := p.1.2; omega
    have aux_sym_6691 : ((p.2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by have := p.2.2; omega
    rw [h_step_11403]
    nlinarith
  have hli := (finrank_lin_indep_of_alg_hom_lem L hxc htop).comp (fun p : Fin (2 * g + 1) × Fin N => ((p.1 : ℕ), p.2))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2)
  haveI := L.fld_1753 k K E
  have h_step_21558 : LinearIndependent k (fun p : Fin (2 * g + 1) × Fin N =>
      (⟨x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ), hmem p⟩ : aux_sym_2217 k E)) :=
    LinearIndependent.of_comp (aux_sym_2217 k E).subtype hli
  have hcard := h_step_21558.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have c0 : (N : ℤ) ≤ aux_sym_2678.aux_sym_377 := by omega
  have aux_sym_10046 : (1 : ℤ) ≤ N := by omega
  have h_step_34892 : 2 * (g : ℤ) - 2 < E.aux_sym_377 := by
    rw [h_step_30953]; push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) g) (by linarith : (0 : ℤ) ≤ aux_sym_2678.aux_sym_377 - 1),
      mul_nonneg (by linarith : (0 : ℤ) ≤ (N : ℤ) - 1) h_step_42356]
  have h_step_10213 := L.fld_1690 k K E h_step_34892
  rw [h_step_30953] at h_step_10213
  have c1 : (aux_sym_2678.aux_sym_377 : ℤ) ≤ N := by omega
  have c2 : (N : ℤ) ≤ n := by exact_mod_cast hN
  have aux_sym_10146 : (aux_sym_9597.aux_sym_377 : ℤ) ≤ n := by omega
  have aux_sym_4544 : ((2 * g + 1) * N : ℕ) ≤ Module.finrank k (aux_sym_2217 k E) := hcard
  zify at aux_sym_4544
  push_cast at h_step_10213 aux_sym_4544 ⊢
  nlinarith

end aux_sym_5167.aux_sym_7037.AuxNs916
