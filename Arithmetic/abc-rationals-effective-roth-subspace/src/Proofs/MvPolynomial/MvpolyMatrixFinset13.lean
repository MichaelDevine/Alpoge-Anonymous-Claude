import Proofs.NumberField.NumberFieldMvpolyFinrank128

section

noncomputable section

namespace aux_sym_4781

open MvPolynomial
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex aux_lem_6415)

def AuxNs6698 {σ : Type} (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop :=
  f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

section h_step_5404

variable {σ : Type} {f g : MvPolynomial σ ℤ} {m n n' : ℕ}

def AuxNs6712 (f : MvPolynomial σ ℤ) (n : ℕ) : Prop :=
  f ∈ MonoidHom.mrange (monomialOneHom ℤ σ) ∧ f.totalDegree ≤ n

theorem mvpoly_lem_212 (x : σ) : AuxNs6712 (X x : MvPolynomial σ ℤ) 1 :=
  ⟨⟨Multiplicative.ofAdd (Finsupp.single x 1), rfl⟩, (totalDegree_X x).le⟩

theorem AuxNs6712.mono (hf : AuxNs6712 f n) (h : n ≤ n') :
    AuxNs6712 f n' :=
  ⟨hf.1, hf.2.trans h⟩

theorem AuxNs6712.mul (hf : AuxNs6712 f m) (hg : AuxNs6712 g n) :
    AuxNs6712 (f * g) (m + n) :=
  ⟨mul_mem hf.1 hg.1, (totalDegree_mul f g).trans (add_le_add hf.2 hg.2)⟩

theorem AuxNs6712.pow (hf : AuxNs6712 f n) (e : ℕ) :
    AuxNs6712 (f ^ e) (e * n) :=
  ⟨pow_mem hf.1 e, (totalDegree_pow f e).trans (Nat.mul_le_mul_left e hf.2)⟩

theorem AuxNs6712.aux_decl_100 {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ}
    (h : ∀ i ∈ t, AuxNs6712 (F i) n) : AuxNs6712 (∏ i ∈ t, F i) (t.card * n) :=
  ⟨prod_mem fun i hi ↦ (h i hi).1, (totalDegree_finsetProd t F).trans <|
    (Finset.sum_le_card_nsmul t _ n fun i hi ↦ (h i hi).2).trans_eq (smul_eq_mul _ _)⟩

private theorem AuxNs6712.aux_lem_11368 (hf : AuxNs6712 f n) (h : n ≤ n') :
    AuxNs6698 f n' 1 := by
  classical
  obtain ⟨⟨s, rfl⟩, aux_sym_8921⟩ := hf
  refine ⟨aux_sym_8921.trans h, fun a ↦ ?_⟩
  change |(monomial s.toAdd 1 : MvPolynomial σ ℤ).coeff a| ≤ 1
  rw [coeff_monomial]
  split_ifs <;> simp

end h_step_5404

namespace AuxNs6698

variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

private theorem aux_sym_60 (hf : AuxNs6698 f n c) (hg : AuxNs6698 g n c') :
    AuxNs6698 (f - g) n (c + c') :=
  ⟨(totalDegree_sub f g).trans (max_le hf.1 hg.1), fun a ↦ by
    rw [MvPolynomial.coeff_sub]; exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))⟩

private theorem mono (hf : AuxNs6698 f n c) (hn : n ≤ n') (hc : c ≤ c') :
    AuxNs6698 f n' c' :=
  ⟨hf.1.trans hn, fun a ↦ (hf.2 a).trans hc⟩

end AuxNs6698

private theorem aux_lem_17420 {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) :
    AuxNs6712 (aux_sym_5167.aux_sym_349.aux_sym_9569 r v) (r ^ 4 + r ^ 2) := by
  have := AuxNs6712.aux_decl_100 (n := r ^ 2) Finset.univ fun j _ ↦
    ((mvpoly_lem_212 (aux_sym_5167.aux_sym_349.AuxStruct24.u v j)).pow (ex r j)).mono
      (by simpa using (aux_lem_6415 hr j).2)
  exact this.mono (le_of_eq (by simp; ring))

private theorem aux_lem_22275 {r : ℕ} (hr : 1 ≤ r) :
    AuxNs6712 (aux_sym_5167.aux_sym_349.aux_sym_5421 r) (3 * (r ^ 4 + r ^ 2)) := by
  have := AuxNs6712.aux_decl_100 Finset.univ fun v _ ↦
    (AuxNs6712.aux_decl_100 (n := r ^ 2) Finset.univ fun j _ ↦
      ((mvpoly_lem_212 (aux_sym_5167.aux_sym_349.AuxStruct24.u (r := r) v j)).pow (ex r j - 1)).mono
        (by simpa using (Nat.sub_le _ _).trans (aux_lem_6415 hr j).2))
  exact this.mono (le_of_eq (by simp; ring))

theorem aux_lem_19341 {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) :
    AuxNs6698 (aux_sym_5167.aux_sym_349.rel r i) (6 * r ^ 4) 3 := by
  have h₂ : r ≤ r ^ 2 := by nlinarith
  have h₄ : 4 * r ^ 2 ≤ r ^ 4 := by
    rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hU := aux_lem_17420 (by omega : 1 ≤ r)
  have hX := mvpoly_lem_212 (σ := aux_sym_5167.aux_sym_349.AuxStruct24 r)
  have h_step_42629 x := (hX x).aux_lem_11368 (n' := 6 * r ^ 4) (by omega)
  fin_cases i <;> simp only [aux_sym_5167.aux_sym_349.rel, Fin.reduceFinMk, Matrix.cons_val]
  · rw [mul_add, ← sub_sub]
    exact ((h_step_42629 _).aux_sym_60 (((hU 0).mul ((hU 2).mul (hX _))).aux_lem_11368 (by omega))).aux_sym_60
      (((hU 0).mul ((((hX _).pow r).mul (hU 1)).mul (hX _))).aux_lem_11368 (by omega))
  · rw [mul_sub]
    exact (h_step_42629 _).aux_sym_60 ((((hU 1).mul ((hU 2).mul (hX _))).aux_lem_11368 (by omega)).aux_sym_60
      (((hU 1).mul ((((hX _).pow r).mul (hU 0)).mul (hX _))).aux_lem_11368 (by omega)))
  · exact ((h_step_42629 _).aux_sym_60 ((((hX _).pow r).mul (hX _)).aux_lem_11368 (by omega))).mono le_rfl
      (by norm_num)
  · exact ((h_step_42629 _).aux_sym_60 ((((hX _).pow r).mul (hX _)).aux_lem_11368 (by omega))).mono le_rfl
      (by norm_num)
  · rw [← sub_sub]
    exact ((h_step_42629 _).aux_sym_60 (h_step_42629 _)).aux_sym_60 (h_step_42629 _)
  · rw [← sub_sub]
    exact ((h_step_42629 _).aux_sym_60 (((hX _).mul (hX _)).aux_lem_11368 (by omega))).aux_sym_60
      (((hX _).mul (hX _)).aux_lem_11368 (by omega))
  · exact ((h_step_42629 _).aux_sym_60 ((aux_lem_22275 (by omega)).aux_lem_11368
      (by omega))).mono le_rfl (by norm_num)

end aux_sym_4781
