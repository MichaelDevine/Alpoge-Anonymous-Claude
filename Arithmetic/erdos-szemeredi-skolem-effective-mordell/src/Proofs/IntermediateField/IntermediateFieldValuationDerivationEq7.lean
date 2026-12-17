module
public import Proofs.Valuation.ValuationPolyAlgHom

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs6686
open IntermediateField
open scoped NNReal

namespace AuxNs6140

variable {F : Type} [Field F] [Algebra aux_sym_7787 F]

theorem kaehler_eq_lem_4 (y : F) (n : ℕ) :
    KaehlerDifferential.D aux_sym_7787 F (y ^ n) = ((n : F) * y ^ (n - 1)) • KaehlerDifferential.D aux_sym_7787 F y := by
  rw [Derivation.leibniz_pow, mul_smul, Nat.cast_smul_eq_nsmul]

def aux_sym_8606 (v : Valuation F ℝ≥0) (N : Submodule v.integer Ω[F⁄aux_sym_7787]) (x : F) : Prop :=
  v x ≤ 1 ∧ KaehlerDifferential.D aux_sym_7787 F x ∈ N

variable {v : Valuation F ℝ≥0} {N : Submodule v.integer Ω[F⁄aux_sym_7787]}

theorem aux_lem_590 {x : F} (hx : v x ≤ 1) {ω : Ω[F⁄aux_sym_7787]} (hω : ω ∈ N) : x • ω ∈ N :=
  N.smul_mem (⟨x, (Valuation.mem_integer_iff v x).2 hx⟩ : v.integer) hω

theorem aux_sym_8606.add {x z : F} (hx : aux_sym_8606 v N x) (hz : aux_sym_8606 v N z) : aux_sym_8606 v N (x + z) :=
  ⟨(v.map_add x z).trans (max_le hx.1 hz.1), by rw [map_add]; exact N.add_mem hx.2 hz.2⟩

theorem aux_sym_8606.mul {x z : F} (hx : aux_sym_8606 v N x) (hz : aux_sym_8606 v N z) : aux_sym_8606 v N (x * z) :=
  ⟨by rw [map_mul]; exact mul_le_one' hx.1 hz.1,
    by rw [Derivation.leibniz]; exact N.add_mem (aux_lem_590 hx.1 hz.2) (aux_lem_590 hz.1 hx.2)⟩

theorem aux_lem_28707 {c : aux_sym_7787} (hc : v (algebraMap aux_sym_7787 F c) ≤ 1) : aux_sym_8606 v N (algebraMap aux_sym_7787 F c) :=
  ⟨hc, by rw [Derivation.map_algebraMap]; exact N.zero_mem⟩

theorem aux_sym_8606.pow {x : F} (hx : aux_sym_8606 v N x) (n : ℕ) : aux_sym_8606 v N (x ^ n) := by
  induction n with
  | zero => simpa using aux_lem_28707 (N := N) (c := 1) (by simp)
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem sum_mem_of_finset_lem_58 {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ j ∈ s, aux_sym_8606 v N (f j)) :
    aux_sym_8606 v N (∑ j ∈ s, f j) :=
  Finset.sum_induction f (aux_sym_8606 v N) (fun _ _ ha hb => ha.add hb)
    (by simpa using aux_lem_28707 (N := N) (c := 0) (by simp)) h

end AuxNs6140

open AuxNs6140 in
public theorem aux_lem_21137 : AuxNs6140 := by
  intro E F _ _ _ _ _ _ v g p T i y β h_step_43326 hfin hT hy hβ heq hrep
  set aux_sym_8380 : Fin g → F := algebraMap E F ∘ T with aux_sym_4786
  set T' : Fin g → F := Function.update aux_sym_8380 i y with hT'
  let N : Submodule v.integer Ω[F⁄aux_sym_7787] := Submodule.span v.integer (Set.range fun k => KaehlerDifferential.D aux_sym_7787 F (T' k))
  have hmem : ∀ k, v (T' k) ≤ 1 := by
    intro k
    by_cases hk : k = i
    · subst hk; simpa [hT'] using hy
    · simpa [hT', Function.update_of_ne hk, aux_sym_4786, Valuation.comap_apply] using hT.mem k
  have h_step_48352 : ∀ k, aux_sym_8606 v N (T' k) := fun k => ⟨hmem k, Submodule.subset_span ⟨k, rfl⟩⟩
  have h_step_48501 : aux_sym_8606 v N y := by simpa [hT'] using h_step_48352 i
  have h_step_33595 : aux_sym_8606 v N (aux_sym_8380 i) := by
    have : aux_sym_8380 i = algebraMap E F (T i) := rfl
    rw [this, ← heq]
    exact (h_step_48501.pow p).add (sum_mem_of_finset_lem_58 _ _ fun j hj =>
      (aux_lem_28707 (hβ j (Finset.mem_range.1 hj))).mul (h_step_48501.pow j))
  have h_step_14647 : ∀ k, aux_sym_8606 v N (aux_sym_8380 k) := by
    intro k
    by_cases hk : k = i
    · subst hk; exact h_step_33595
    · have := h_step_48352 k
      rwa [hT', Function.update_of_ne hk] at this
  have h_step_26209 : ∀ a : E, v (algebraMap E F a) ≤ 1 → aux_sym_8606 v N (algebraMap E F a) := by
    intro a ha
    obtain ⟨b, hb, hd⟩ := hT.span a (by simpa [Valuation.comap_apply] using ha)
    refine ⟨ha, ?_⟩
    have := congrArg (KaehlerDifferential.map aux_sym_7787 aux_sym_7787 E F) hd
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
    rw [this]
    refine N.sum_mem fun k _ => ?_
    rw [← algebraMap_smul F (b k)]
    exact aux_lem_590 (by simpa [Valuation.comap_apply] using hb k) (h_step_14647 k).2
  set h : F := (p : F) * y ^ (p - 1) + ∑ j ∈ Finset.range p, algebraMap aux_sym_7787 F (β j) * ((j : F) * y ^ (j - 1))
  have h_step_39816 : KaehlerDifferential.D aux_sym_7787 F (aux_sym_8380 i) = h • KaehlerDifferential.D aux_sym_7787 F y := by
    have : aux_sym_8380 i = algebraMap E F (T i) := rfl
    rw [this, ← heq, map_add, map_sum, kaehler_eq_lem_4, add_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, kaehler_eq_lem_4]
    simp only [mul_smul]
  have h_step_12957 : AlgebraicIndependent aux_sym_7787 aux_sym_8380 :=
    hT.basis.1.map' (f := IsScalarTower.toAlgHom aux_sym_7787 E F) (algebraMap E F).injective
  have h_step_23135 : AuxNs146 aux_sym_7787 aux_sym_8380 := by
    refine ⟨h_step_12957, ?_⟩
    have := hT.basis.2
    have : Module.Finite (adjoin aux_sym_7787 (Set.range T)) F := Module.Finite.trans E F
    have e : (adjoin aux_sym_7787 (Set.range T)).map (IsScalarTower.toAlgHom aux_sym_7787 E F) = adjoin aux_sym_7787 (Set.range aux_sym_8380) := by
      rw [adjoin_map, aux_sym_4786, Set.range_comp]
      rfl
    exact Module.Finite.of_equiv_equiv (((adjoin aux_sym_7787 (Set.range T)).equivMap
      (IsScalarTower.toAlgHom aux_sym_7787 E F)).trans (equivOfEq e)).toRingEquiv (RingEquiv.refl F) (RingHom.ext fun _ => rfl)
  set d : Fin g → F := Function.update (fun _ => 1) i h
  have hrel : ∀ k, KaehlerDifferential.D aux_sym_7787 F (aux_sym_8380 k) =
      ∑ j, Matrix.diagonal d k j • KaehlerDifferential.D aux_sym_7787 F (T' j) := by
    intro k
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hk : k = i
    · subst hk; simp [d, hT', h_step_39816]
    · simp [d, hT', Function.update_of_ne hk]
  have aux_sym_4336 := (h_step_43326 aux_sym_7787 F g T').1 1 aux_sym_8380 (Matrix.diagonal d) hrel
  have aux_sym_8036 : aux_sym_198 aux_sym_7787 1 aux_sym_8380 ≠ 0 := (h_step_43326 aux_sym_7787 F g aux_sym_8380).2.1.1 h_step_12957
  have hne' : aux_sym_198 aux_sym_7787 1 T' ≠ 0 := by
    intro h0
    apply aux_sym_8036
    rw [aux_sym_4336]
    simp only [aux_sym_198, one_smul] at h0 ⊢
    rw [h0, smul_zero]
  have h_step_29488 : AlgebraicIndependent aux_sym_7787 T' := (h_step_43326 aux_sym_7787 F g T').2.1.2 hne'
  refine ⟨((h_step_43326 aux_sym_7787 F g aux_sym_8380).2.2 h_step_23135).2.1 T' h_step_29488, hmem, fun f hf => ?_⟩
  obtain ⟨a, rfl, ha⟩ := hrep f hf
  have h_step_52168 : aux_sym_8606 v N (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) :=
    sum_mem_of_finset_lem_58 _ _ fun j _ => (h_step_26209 (a j) (ha j)).mul (h_step_48501.pow j)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun v.integer).1 h_step_52168.2
  exact ⟨fun k => (c k : F), fun k => (c k).2, hc.symm⟩

end aux_sym_5167.aux_sym_6953.Dual.AuxNs6686
