module

public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureGaloisNumberFieldLe298
public import Proofs.Measure.MeasureZmodPrime107

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs105
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_eq_of_zmod_prime_lem (w : AuxNs1686 L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, AuxNs5949 n (A i)) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {Θ : Type} [Fintype Θ] [DecidableEq Θ]
    {Q : aux_sym_1797 → Θ} (h_step_4984 : AuxNs2909 (aux_sym_352 (fun o i => E i o) Q)) :
    aux_sym_6129 (aux_sym_9505 (w.A.res P) (aux_sym_352 (fun o i => E i o) Q)) (w.aux_sym_345.aux_decl_413 P n A E) = ∑ i, aux_sym_9833.Cone.aux_sym_127 P n (A i) := by
  classical
  have h_step_14909 : w.aux_sym_345.aux_decl_413 P n A E =
      (w.aux_sym_345.core P).aux_decl_62 (aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P hP) n A fun o α => E α o) := by
    unfold aux_sym_9833.AuxNs1686.aux_decl_413 aux_sym_9833.Cone.aux_decl_413
    simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos hP]
    exact (aux_sym_4249.aux_sym_1256.AuxNs6342.eq_of_finset_lem_145 _ _ _ _).symm
  have hF : (w.aux_sym_345.core P).aux_decl_62 (aux_sym_9505 (w.aux_sym_345.core P).W' (aux_sym_352 (fun o i => E i o) Q)) =
      aux_sym_9505 (w.A.res P) (aux_sym_352 (fun o i => E i o) Q) := (w.aux_sym_345.core P).aux_eq_lem_12468 h_step_4984.1
  rw [h_step_14909, ← hF]
  refine (((w.aux_sym_345.core P).aux_eq_lem_14581 _ _).1).trans ?_
  have h_step_50981 : AuxNs2909 fun o i => E i o := aux_sym_9113 h_step_4984
  have h_step_23314 : ∀ α, AuxNs2909 fun ω => E α ω := fun α => ((aux_iff_lem_1763 (E := E)).1 h_step_50981).1 α
  have h_step_40667 : ∀ α, auxDef_10189 (fun ω => E α ω) (aux_sym_352 (fun o i => E i o) Q) :=
    fun α ω ω' h => congrFun (aux_sym_10186 _ _ ω ω' h) α
  have h_step_42243 : ∀ α, aux_sym_6129 (aux_sym_9505 (w.aux_sym_345.core P).W' (aux_sym_352 (fun o i => E i o) Q))
      (aux_sym_9833.zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P hP) n (A α) fun ω => E α ω) = aux_sym_9833.Cone.aux_sym_127 P n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := aux_sym_9833.Cone.aux_exists_lem_99 h_step_4984 (h_step_23314 α) (h_step_40667 α)
    rw [aux_eq_lem_12077 h₂ h₁]
    exact aux_sym_9833.Cone.aux_eq_lem_3433 (w.aux_sym_345.sys P hP) (hA α) (h_step_23314 α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, aux_sym_34 (aux_sym_352 (fun o i => E i o) Q)
      (aux_sym_9833.zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P hP) n (A α) fun ω => E α ω) :=
    fun α _ => ((aux_sym_9833.Cone.aux_sym_460 (w.aux_sym_345.sys P hP) (hA α)).eqv.aux_sym_35 (h_step_23314 α)).mono (h_step_40667 α)
  have h := (aux_sym_9833.Cone.sum_eq_of_list_lem_2 h_step_4984 (fun α => aux_sym_9833.zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P hP) n (A α) fun ω => E α ω) _
    hfix).2
  show aux_sym_6129 _ (aux_sym_4518 Finset.univ fun α => aux_sym_9833.zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P hP) n (A α) fun ω => E α ω) = _
  rw [aux_sym_4518, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => h_step_42243 α

end aux_sym_10207.AuxNs205.MeasureGaloisNs105
