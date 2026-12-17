module
public import Proofs.Polynomial.PolyMatrixDet20
public import Proofs.Derivation.DerivationMvpolyMatrixEq6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

theorem mem_of_alg_hom_complex_lem_4 {M : ℕ} {p : aux_sym_765 g → Prop}
    (root : p (algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M))) (rat : ∀ q : ℚ, p (algebraMap ℚ (aux_sym_765 g) q))
    (theta : ∀ c, p (aux_sym_3115 M c)) (gradient : ∀ E, p (matrixDetDef_33 M E))
    (add : ∀ F G, F ∈ aux_sym_7552 g M → G ∈ aux_sym_7552 g M → p F → p G → p (F + G))
    (mul : ∀ F G, F ∈ aux_sym_7552 g M → G ∈ aux_sym_7552 g M → p F → p G → p (F * G))
    (jacobian : ∀ F, F ∈ aux_sym_7552 g M → p F → ∀ (f : Frame g M) (i : optionDef_95 g),
      p (cardDef_99 (Function.update (fun s => aux_sym_3115 M (f s)) i F))) :
    ∀ F ∈ aux_sym_7552 g M, p F := by
  let S : Subalgebra ℚ (aux_sym_765 g) :=
    { carrier := {F | F ∈ aux_sym_7552 g M ∧ p F}
      mul_mem' := fun {F G} hF hG => ⟨mul_mem hF.1 hG.1, mul F G hF.1 hG.1 hF.2 hG.2⟩
      add_mem' := fun {F G} hF hG => ⟨add_mem hF.1 hG.1, add F G hF.1 hG.1 hF.2 hG.2⟩
      algebraMap_mem' := fun q => ⟨Subalgebra.algebraMap_mem _ q, rat q⟩ }
  have hS : aux_sym_7552 g M ≤ S := by
    refine sInf_le ⟨⟨alg_hom_complex_mem_lem_3 M, root⟩, fun c => ⟨aux_sym_4061 M c, theta c⟩,
      fun E => ⟨aux_mem_lem_2077 M E, gradient E⟩, fun F hF f i => ?_⟩
    exact ⟨aux_mem_lem_673 hF.1 f i, jacobian F hF.1 hF.2 f i⟩
  exact fun F hF => (hS hF).2

private def AuxNs3224 (g M : ℕ) (F : aux_sym_765 g) : Prop :=
  ∃ (D : ℕ) (G : ℕ → aux_sym_765 g),
    (∀ d, G d ∈ aux_sym_7552 g M ∧ AuxNs6355 d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

private theorem aux_lem_19659 {M k : ℕ} {H : aux_sym_765 g} (hH : H ∈ aux_sym_7552 g M)
    (hk : AuxNs6355 k H) : AuxNs3224 g M H := by
  refine ⟨k + 1, fun j => if j = k then H else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · exact ⟨hH, hj ▸ hk⟩
    · exact ⟨zero_mem _, aux_lem_19906 j⟩
  · rw [Finset.sum_ite_eq']
    simp

private theorem aux_lem_15773 (M : ℕ) : AuxNs3224 g M 0 :=
  aux_lem_19659 (zero_mem _) (aux_lem_19906 0)

private theorem finset_sum_lt_lem_8 (D E : ℕ) (G : ℕ → aux_sym_765 g) :
    ∑ d ∈ Finset.range (D + E), (if d < D then G d else 0) = ∑ d ∈ Finset.range D, G d := by
  rw [Finset.sum_range_add]
  have h : ∑ x ∈ Finset.range E, (if D + x < D then G (D + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h, add_zero]
  exact Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.mp hd]

private theorem aux_lem_30841 {M D : ℕ} {G : ℕ → aux_sym_765 g}
    (h : ∀ d, G d ∈ aux_sym_7552 g M ∧ AuxNs6355 d (G d)) (d : ℕ) :
    (if d < D then G d else 0) ∈ aux_sym_7552 g M ∧ AuxNs6355 d (if d < D then G d else 0) := by
  split_ifs
  · exact h d
  · exact ⟨zero_mem _, aux_lem_19906 d⟩

private theorem AuxNs3224.add {M : ℕ} {F G : aux_sym_765 g} (hF : AuxNs3224 g M F) (hG : AuxNs3224 g M G) :
    AuxNs3224 g M (F + G) := by
  obtain ⟨D, A, hA, rfl⟩ := hF
  obtain ⟨E, B, hB, rfl⟩ := hG
  refine ⟨D + E, fun d => (if d < D then A d else 0) + (if d < E then B d else 0), fun d => ?_, ?_⟩
  · exact ⟨add_mem (aux_lem_30841 hA d).1 (aux_lem_30841 hB d).1, (aux_lem_30841 hA d).2.add (aux_lem_30841 hB d).2⟩
  · rw [Finset.sum_add_distrib, finset_sum_lt_lem_8, add_comm D E, finset_sum_lt_lem_8]

private theorem sum_mem_of_finset_lem_35 {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → aux_sym_765 g)
    (h : ∀ i ∈ s, AuxNs3224 g M (f i)) : AuxNs3224 g M (∑ i ∈ s, f i) :=
  Finset.sum_induction f (AuxNs3224 g M) (fun _ _ => AuxNs3224.add) (aux_lem_15773 M) h

private theorem aux_lem_31529 (v : optionDef_95 g → aux_sym_765 g) (i : optionDef_95 g)
    (F G : aux_sym_765 g) : cardDef_99 (Function.update v i (F + G)) =
      cardDef_99 (Function.update v i F) + cardDef_99 (Function.update v i G) := by
  have key : ∀ H : aux_sym_765 g, AuxNs6910.aux_sym_343 (Function.update v i H) =
      (Matrix.updateRow (Matrix.of fun s t : optionDef_95 g => AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (v s))
        i (fun t => AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) H)).det := by
    intro H
    unfold AuxNs6910.aux_sym_343
    congr 1
    ext s t
    rcases eq_or_ne s i with rfl | hs
    · simp
    · simp [Matrix.updateRow_ne hs, Function.update_of_ne hs]
  have aux_sym_10077 : (fun t => AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (F + G)) =
      (fun t => AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) F) +
        fun t => AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) G := by
    ext1 t
    simp
  unfold cardDef_99
  rw [key, key, key, aux_sym_10077, Matrix.det_updateRow_add, mul_add, smul_add]

private theorem sum_mem_of_finset_lem_77 (v : optionDef_95 g → aux_sym_765 g) (i : optionDef_95 g) {ι : Type*}
    (s : Finset ι) (A : ι → aux_sym_765 g) : cardDef_99 (Function.update v i (∑ d ∈ s, A d)) =
      ∑ d ∈ s, cardDef_99 (Function.update v i (A d)) :=
  map_sum (AddMonoidHom.mk' (fun F => cardDef_99 (Function.update v i F))
    (aux_lem_31529 v i)) A s

private theorem alg_hom_lem_129 (q : ℚ) : AuxNs6355 0 (algebraMap ℚ (aux_sym_765 g) q) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℂ (aux_sym_765 g)]
  exact alg_hom_complex_lem_23 _

theorem aux_lem_2139 (g M : ℕ) : finsetSumDef_150 g M := by
  intro F hF
  refine mem_of_alg_hom_complex_lem_4 (p := AuxNs3224 g M)
    (aux_lem_19659 (alg_hom_complex_mem_lem_3 M) (alg_hom_complex_lem_23 _))
    (fun q => aux_lem_19659 (Subalgebra.algebraMap_mem _ q) (alg_hom_lem_129 q))
    (fun c => aux_lem_19659 (aux_sym_4061 M c) (aux_lem_8698 M c))
    (fun E => aux_lem_19659 (aux_mem_lem_2077 M E) (aux_lem_27246 M E))
    (fun _ _ _ _ hF hG => hF.add hG) ?_ ?_ F hF
  · rintro _ _ _ _ ⟨D, A, hA, rfl⟩ ⟨E, B, hB, rfl⟩
    rw [Finset.sum_mul_sum]
    exact sum_mem_of_finset_lem_35 _ _ fun d _ => sum_mem_of_finset_lem_35 _ _ fun e _ =>
      aux_lem_19659 (mul_mem (hA d).1 (hB e).1) ((hA d).2.mul (hB e).2)
  · rintro _ _ ⟨D, A, hA, rfl⟩ f i
    rw [sum_mem_of_finset_lem_77]
    refine sum_mem_of_finset_lem_35 _ _ fun d _ => aux_lem_19659 (aux_mem_lem_673 (hA d).1 f i)
      (sum_lem_158 (d := Function.update (fun _ => 1) i d) fun s => ?_)
    rcases eq_or_ne s i with rfl | hs
    · simpa using (hA d).2
    · simpa [Function.update_of_ne hs] using aux_lem_8698 M (f s)

def submoduleDef_18 (g M d : ℕ) : Submodule ℂ (aux_sym_765 g) :=
  Submodule.span ℂ {F | F ∈ aux_sym_7552 g M ∧ AuxNs6355 d F}

end aux_sym_5167.aux_sym_6953
