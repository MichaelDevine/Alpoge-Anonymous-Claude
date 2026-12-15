module
public import Proofs.CoreArithmetic.ArtinGaloisNs3076SumExistsPred30

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs3076
open IntermediateField
open scoped NNReal

namespace ArtinGaloisNs2834

variable {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F]

theorem artin_galois_eq_lem_2268 (y : F) (n : ℕ) :
    KaehlerDifferential.D ArtinGaloisStruct462 F (y ^ n) = ((n : F) * y ^ (n - 1)) • KaehlerDifferential.D ArtinGaloisStruct462 F y := by
  rw [Derivation.leibniz_pow, mul_smul, Nat.cast_smul_eq_nsmul]

def CoreArithmeticNs3170 (v : Valuation F ℝ≥0) (N : Submodule v.integer Ω[F⁄ArtinGaloisStruct462]) (x : F) : Prop :=
  v x ≤ 1 ∧ KaehlerDifferential.D ArtinGaloisStruct462 F x ∈ N

variable {v : Valuation F ℝ≥0} {N : Submodule v.integer Ω[F⁄ArtinGaloisStruct462]}

theorem artin_galois_mem_lem_26 {x : F} (hx : v x ≤ 1) {ω : Ω[F⁄ArtinGaloisStruct462]} (hω : ω ∈ N) : x • ω ∈ N :=
  N.smul_mem (⟨x, (Valuation.mem_integer_iff v x).2 hx⟩ : v.integer) hω

theorem CoreArithmeticNs3170.add {x z : F} (hx : CoreArithmeticNs3170 v N x) (hz : CoreArithmeticNs3170 v N z) : CoreArithmeticNs3170 v N (x + z) :=
  ⟨(v.map_add x z).trans (max_le hx.1 hz.1), by rw [map_add]; exact N.add_mem hx.2 hz.2⟩

theorem CoreArithmeticNs3170.mul {x z : F} (hx : CoreArithmeticNs3170 v N x) (hz : CoreArithmeticNs3170 v N z) : CoreArithmeticNs3170 v N (x * z) :=
  ⟨by rw [map_mul]; exact mul_le_one' hx.1 hz.1,
    by rw [Derivation.leibniz]; exact N.add_mem (artin_galois_mem_lem_26 hx.1 hz.2) (artin_galois_mem_lem_26 hz.1 hx.2)⟩

theorem artin_galois_eq_lem_9084 {c : ArtinGaloisStruct462} (hc : v (algebraMap ArtinGaloisStruct462 F c) ≤ 1) : CoreArithmeticNs3170 v N (algebraMap ArtinGaloisStruct462 F c) :=
  ⟨hc, by rw [Derivation.map_algebraMap]; exact N.zero_mem⟩

theorem CoreArithmeticNs3170.pow {x : F} (hx : CoreArithmeticNs3170 v N x) (n : ℕ) : CoreArithmeticNs3170 v N (x ^ n) := by
  induction n with
  | zero => simpa using artin_galois_eq_lem_9084 (N := N) (c := 1) (by simp)
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem sum_mem_lem_1674 {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ j ∈ s, CoreArithmeticNs3170 v N (f j)) :
    CoreArithmeticNs3170 v N (∑ j ∈ s, f j) :=
  Finset.sum_induction f (CoreArithmeticNs3170 v N) (fun _ _ ha hb => ha.add hb)
    (by simpa using artin_galois_eq_lem_9084 (N := N) (c := 0) (by simp)) h

end ArtinGaloisNs2834

open ArtinGaloisNs2834 in
public theorem artin_galois_eq_lem_6628 : ArtinGaloisNs2834 := by
  intro E F _ _ _ _ _ _ v g p T i y β h_step_hyp_48964 hfin hT hy hβ heq hrep
  set MatrixLinearNs2180 : Fin g → F := algebraMap E F ∘ T with val_fld_2864
  set T' : Fin g → F := Function.update MatrixLinearNs2180 i y with hT'
  let N : Submodule v.integer Ω[F⁄ArtinGaloisStruct462] := Submodule.span v.integer (Set.range fun k => KaehlerDifferential.D ArtinGaloisStruct462 F (T' k))
  have hmem : ∀ k, v (T' k) ≤ 1 := by
    intro k
    by_cases hk : k = i
    · subst hk; simpa [hT'] using hy
    · simpa [hT', Function.update_of_ne hk, val_fld_2864, Valuation.comap_apply] using hT.mem k
  have h_step_hyp_54596 : ∀ k, CoreArithmeticNs3170 v N (T' k) := fun k => ⟨hmem k, Submodule.subset_span ⟨k, rfl⟩⟩
  have h_step_hyp_54774 : CoreArithmeticNs3170 v N y := by simpa [hT'] using h_step_hyp_54596 i
  have h_step_hyp_38048 : CoreArithmeticNs3170 v N (MatrixLinearNs2180 i) := by
    have : MatrixLinearNs2180 i = algebraMap E F (T i) := rfl
    rw [this, ← heq]
    exact (h_step_hyp_54774.pow p).add (sum_mem_lem_1674 _ _ fun j hj =>
      (artin_galois_eq_lem_9084 (hβ j (Finset.mem_range.1 hj))).mul (h_step_hyp_54774.pow j))
  have h_step_hyp_16636 : ∀ k, CoreArithmeticNs3170 v N (MatrixLinearNs2180 k) := by
    intro k
    by_cases hk : k = i
    · subst hk; exact h_step_hyp_38048
    · have := h_step_hyp_54596 k
      rwa [hT', Function.update_of_ne hk] at this
  have h_step_hyp_29666 : ∀ a : E, v (algebraMap E F a) ≤ 1 → CoreArithmeticNs3170 v N (algebraMap E F a) := by
    intro a ha
    obtain ⟨b, hb, hd⟩ := hT.span a (by simpa [Valuation.comap_apply] using ha)
    refine ⟨ha, ?_⟩
    have := congrArg (KaehlerDifferential.map ArtinGaloisStruct462 ArtinGaloisStruct462 E F) hd
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
    rw [this]
    refine N.sum_mem fun k _ => ?_
    rw [← algebraMap_smul F (b k)]
    exact artin_galois_mem_lem_26 (by simpa [Valuation.comap_apply] using hb k) (h_step_hyp_16636 k).2
  set h : F := (p : F) * y ^ (p - 1) + ∑ j ∈ Finset.range p, algebraMap ArtinGaloisStruct462 F (β j) * ((j : F) * y ^ (j - 1))
  have h_eq_hyp_6942 : KaehlerDifferential.D ArtinGaloisStruct462 F (MatrixLinearNs2180 i) = h • KaehlerDifferential.D ArtinGaloisStruct462 F y := by
    have : MatrixLinearNs2180 i = algebraMap E F (T i) := rfl
    rw [this, ← heq, map_add, map_sum, artin_galois_eq_lem_2268, add_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, artin_galois_eq_lem_2268]
    simp only [mul_smul]
  have h_step_hyp_14702 : AlgebraicIndependent ArtinGaloisStruct462 MatrixLinearNs2180 :=
    hT.basis.1.map' (f := IsScalarTower.toAlgHom ArtinGaloisStruct462 E F) (algebraMap E F).injective
  have h_step_hyp_26168 : LinearRecurrenceNs4 ArtinGaloisStruct462 MatrixLinearNs2180 := by
    refine ⟨h_step_hyp_14702, ?_⟩
    have := hT.basis.2
    have : Module.Finite (adjoin ArtinGaloisStruct462 (Set.range T)) F := Module.Finite.trans E F
    have e : (adjoin ArtinGaloisStruct462 (Set.range T)).map (IsScalarTower.toAlgHom ArtinGaloisStruct462 E F) = adjoin ArtinGaloisStruct462 (Set.range MatrixLinearNs2180) := by
      rw [adjoin_map, val_fld_2864, Set.range_comp]
      rfl
    exact Module.Finite.of_equiv_equiv (((adjoin ArtinGaloisStruct462 (Set.range T)).equivMap
      (IsScalarTower.toAlgHom ArtinGaloisStruct462 E F)).trans (equivOfEq e)).toRingEquiv (RingEquiv.refl F) (RingHom.ext fun _ => rfl)
  set d : Fin g → F := Function.update (fun _ => 1) i h
  have hrel : ∀ k, KaehlerDifferential.D ArtinGaloisStruct462 F (MatrixLinearNs2180 k) =
      ∑ j, Matrix.diagonal d k j • KaehlerDifferential.D ArtinGaloisStruct462 F (T' j) := by
    intro k
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hk : k = i
    · subst hk; simp [d, hT', h_eq_hyp_6942]
    · simp [d, hT', Function.update_of_ne hk]
  have sumDef_264 := (h_step_hyp_48964 ArtinGaloisStruct462 F g T').1 1 MatrixLinearNs2180 (Matrix.diagonal d) hrel
  have coeff_ne_zero_of_val_lem : sum_eq_lem_32 ArtinGaloisStruct462 1 MatrixLinearNs2180 ≠ 0 := (h_step_hyp_48964 ArtinGaloisStruct462 F g MatrixLinearNs2180).2.1.1 h_step_hyp_14702
  have hne' : sum_eq_lem_32 ArtinGaloisStruct462 1 T' ≠ 0 := by
    intro h0
    apply coeff_ne_zero_of_val_lem
    rw [sumDef_264]
    simp only [sum_eq_lem_32, one_smul] at h0 ⊢
    rw [h0, smul_zero]
  have h_step_hyp_33492 : AlgebraicIndependent ArtinGaloisStruct462 T' := (h_step_hyp_48964 ArtinGaloisStruct462 F g T').2.1.2 hne'
  refine ⟨((h_step_hyp_48964 ArtinGaloisStruct462 F g MatrixLinearNs2180).2.2 h_step_hyp_26168).2.1 T' h_step_hyp_33492, hmem, fun f hf => ?_⟩
  obtain ⟨a, rfl, ha⟩ := hrep f hf
  have h_step_hyp_58940 : CoreArithmeticNs3170 v N (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) :=
    sum_mem_lem_1674 _ _ fun j _ => (h_step_hyp_29666 (a j) (ha j)).mul (h_step_hyp_54774.pow j)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun v.integer).1 h_step_hyp_58940.2
  exact ⟨fun k => (c k : F), fun k => (c k).2, hc.symm⟩

end Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs3076
