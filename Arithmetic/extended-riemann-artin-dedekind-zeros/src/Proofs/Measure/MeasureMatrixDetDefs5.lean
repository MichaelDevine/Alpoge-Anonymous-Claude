module

public import Proofs.Measure.MeasurePrimeFilterDefs8

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {A B : M.Sub Unit}

structure AuxNs449 (A : M.Sub Unit) (c c' : aux_sym_10033.AuxNs66 M) : Prop where
  aux_sym_10934 : aux_sym_6440.AuxNs6352 c.z c.z' A
  aux_sym_9740 : aux_sym_6440.AuxNs6352 c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace AuxNs449
variable {c c' : aux_sym_10033.AuxNs66 M} (h : AuxNs449 A c c')
include h
theorem symm : AuxNs449 A c' c := ⟨h.aux_sym_9740, h.aux_sym_10934, (h.z · |>.symm), (h.z' · |>.symm)⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : AuxNs449 A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.aux_sym_10934.smul _, h.aux_sym_9740.smul _, fun t => ?_, fun t => ?_⟩ <;>
    simp only [aux_sym_10033.AuxNs66.smul, aux_sym_6440.aux_sym_10291 hn', h.z, h.z']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : AuxNs4727 M} (h_step_1602 : 𝔟 ≤ .const A)
include hg h_step_1602
private theorem aux_eq_lem_3404 {R j : ℕ} (hj : j < 2 * R + 1) :
    𝔟.aux_decl_164 g c.z R j ⊓ A = 𝔟.aux_decl_164 g c'.z R j ⊓ A := by
  have h_step_31635 : 𝔟.aux_sym_3864 g (2 * R + 1) ≤ aux_sym_3244 fun _ => A :=
    (AuxNs4727.le_of_matrix_lem_142 h_step_1602 g _).trans (AuxNs4727.aux_eq_lem_8431 A hg _).le
  have lead : ∀ Z : Fin (2 * R + 1) → M.Sub Unit,
      (𝔟.aux_sym_3864 g (2 * R + 1) ⊓ aux_sym_3244 Z).map (aux_sym_271 K (2 * R + 1) j) ≤ A := fun Z => by
    refine AuxStruct26.Sub.iff_of_matrix_lem_7.2 (inf_le_left.trans (h_step_31635.trans ((iInf_le _ ⟨j, hj⟩).trans_eq ?_)))
    congr 1; funext _ i; simp only [aux_sym_271]; split_ifs <;> simp_all [Fin.ext_iff]
  unfold AuxNs4727.aux_decl_164; rw [sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), h.z]
  congr 2; rw [← inf_eq_left.2 h_step_31635, inf_assoc, inf_assoc, aux_eq_lem_2707, aux_eq_lem_2707]
  simp only [inf_comm A, h.z]

private theorem aux_le_lem_8750 (hR : c.R = c'.R) : 𝔟.auxDef_6872 g c ≤ 𝔟.auxDef_6872 g c' := by
  refine iSup_le fun ⟨j, hj⟩ => le_trans ?_ (le_iSup _ ⟨j, hR ▸ hj⟩)
  have part := (le_iSup _ ⟨j, hj⟩).trans ((AuxNs4727.aux_le_lem_9353 c h_step_1602).trans_eq
    ((AuxNs4727.aux_lem_15493 hg c A).trans (c.aux_eq_lem_15472 h.aux_sym_10934)))
  dsimp only at part ⊢
  rw [← inf_eq_left.2 part, inf_inf_distrib_right, hR, h.aux_eq_lem_3404 hg h_step_1602 (hR ▸ hj), h.z']
  exact inf_le_inf inf_le_left inf_le_left

theorem aux_eq_lem_4695 : 𝔟.auxDef_6872 g c = 𝔟.auxDef_6872 g c' := by
  let c₁ : aux_sym_10033.AuxNs66 M := ⟨c.z, c.z', max c.R c'.R, c.aux_sym_2786, c.int.mono (le_max_left _ _)⟩
  let c₂ : aux_sym_10033.AuxNs66 M := ⟨c'.z, c'.z', max c.R c'.R, c'.aux_sym_2786, c'.int.mono (le_max_right _ _)⟩
  have h₁ : AuxNs449 A c₁ c₂ := ⟨h.aux_sym_10934, h.aux_sym_9740, h.z, h.z'⟩
  rw [← AuxNs4727.aux_eq_lem_9110 hg 𝔟 c hg (one_smul K _).symm c₁ 0 (by simp [c₁]) (by simp [c₁]),
    ← AuxNs4727.aux_eq_lem_9110 hg 𝔟 c' hg (one_smul K _).symm c₂ 0 (by simp [c₂]) (by simp [c₂])]
  exact le_antisymm (h₁.aux_le_lem_8750 hg h_step_1602 rfl) (h₁.symm.aux_le_lem_8750 hg h_step_1602 rfl)

end AuxNs449

private theorem aux_sym_8781 (s : OnePoint K) : (aux_sym_439 s).det ≠ 0 := by simp [det_eq_lem_43]

variable [Infinite K] {Λ : AuxNs1460 K} (j : ℕ) (s : OnePoint K)

private theorem aux_le_lem_4078 (x : aux_sym_8690 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, AuxStruct315.aux_decl_247 x (aux_sym_8690.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, h_step_1602, aux_sym_3679⟩ := x.2 ε hε
  have up : ∀ n, ∃ 𝔞 ha, aux_sym_8690.gen Λ (f + n) 𝔞 ha = aux_sym_8690.gen Λ f 𝔟 h_step_1602 := fun n =>
    n.rec ⟨𝔟, h_step_1602, rfl⟩ fun n ⟨𝔞, ha, e⟩ => ⟨_, _, (aux_sym_8690.aux_lem_31100 (f + n) ha).trans e⟩
  obtain ⟨𝔞, ha, e⟩ := up j
  exact ⟨f, 𝔞, ha, by rw [add_comm j f, e]; exact (aux_sym_8690.aux_iff_lem_1894 _ _ _).2 aux_sym_3679⟩

private theorem aux_eq_lem_1703 (A : M.Sub Unit) (f : ℕ) : aux_sym_8690.aux_sym_2745 Λ A = aux_sym_8690.gen Λ f (.const A)
    (AuxNs4727.aux_eq_zero_lem_212 A).1 := aux_sym_8690.ext fun _ => (AuxNs4727.aux_eq_lem_3140 A _).symm

private theorem aux_eq_lem_2119 {c : aux_sym_10033.AuxNs66 M} (h : aux_sym_6440.AuxNs6352 c.z c.z' A) :
    aux_sym_8690.aux_decl_811 j s c (aux_sym_8690.aux_sym_2745 Λ A) = A := by
  rw [aux_eq_lem_1703 A j]
  exact (aux_sym_8690.aux_eq_lem_4979 j s c 0 _ _).trans
    ((AuxNs4727.aux_lem_15493 (aux_sym_8781 _) _ A).trans ((c.smul _).aux_eq_lem_15472 (h.smul _)))

theorem AuxNs449.aux_decl_811 {c c' : aux_sym_10033.AuxNs66 M} (h : AuxNs449 A c c') {y : aux_sym_8690 Λ M} (hy : y ≤ aux_sym_8690.aux_sym_2745 Λ A) :
    aux_sym_8690.aux_decl_811 j s c y = aux_sym_8690.aux_decl_811 j s c' y := by
  refine AuxStruct315.aux_eq_lem_553 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (AuxStruct315.aux_le_lem_7355 ..))
  obtain ⟨i, 𝔟, h_step_1602, aux_sym_3679⟩ := aux_le_lem_4078 j y (half_pos hε)
  obtain ⟨G, h_step_23409⟩ : ∃ G, G = aux_sym_8690.gen Λ (j + i) _ (h_step_1602.aux_decl_208 (AuxNs4727.aux_eq_zero_lem_212 A).1) := ⟨_, rfl⟩
  have hG : AuxStruct315.aux_decl_247 y G ≤ ε / 2 := by
    rw [h_step_23409, aux_sym_8690.aux_eq_lem_1029 _ h_step_1602 (AuxNs4727.aux_eq_zero_lem_212 A).1, ← aux_eq_lem_1703, ← inf_eq_left.2 hy]
    exact (AuxStruct315.aux_le_lem_9678 _ _ _).trans aux_sym_3679
  have d₁ := AuxStruct315.aux_le_lem_4863 (aux_sym_8690.aux_decl_811 j s c).mono (aux_sym_8690.aux_eq_lem_15186 j s c) y G
  rw [show aux_sym_8690.aux_decl_811 j s c G = aux_sym_8690.aux_decl_811 j s c' G by
    rw [h_step_23409, aux_sym_8690.aux_eq_lem_4979, aux_sym_8690.aux_eq_lem_4979]
    exact (h.smul (pow_ne_zero _ Λ.q_pos.ne')).aux_eq_lem_4695 (aux_sym_8781 _)
      (AuxNs4727.aux_iff_lem_16.2 fun _ => inf_le_right)] at d₁
  linarith [AuxStruct315.aux_le_lem_7107 (aux_sym_8690.aux_decl_811 j s c y) (aux_sym_8690.aux_decl_811 j s c' G) (aux_sym_8690.aux_decl_811 j s c' y),
    AuxStruct315.aux_eq_lem_10867 y G, AuxStruct315.aux_le_lem_4863 (aux_sym_8690.aux_decl_811 j s c').mono (aux_sym_8690.aux_eq_lem_15186 j s c') G y]

theorem aux_eq_lem_12759 {c : aux_sym_10033.AuxNs66 M} (hAB : A ⊓ B = ⊥) (hA : aux_sym_6440.AuxNs6352 c.z c.z' A)
    (hB : aux_sym_6440.AuxNs6352 c.z c.z' B) {x : aux_sym_8690 Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    aux_sym_8690.aux_decl_811 j s c x ⊓ A = aux_sym_8690.aux_decl_811 j s c (x ⊓ aux_sym_8690.aux_sym_2745 Λ A) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  set F := aux_sym_8690.aux_decl_811 (Λ := Λ) j s c
  have aux_sym_5606 : F (x ⊓ aux_sym_8690.aux_sym_2745 Λ A) ≤ A := (F.mono inf_le_right).trans (aux_eq_lem_2119 j s hA).le
  have h_step_26308 : F (x ⊓ aux_sym_8690.aux_sym_2745 Λ B) ≤ B := (F.mono inf_le_right).trans (aux_eq_lem_2119 j s hB).le
  have split : ∀ {P Q : M.Sub Unit}, P ≤ A → Q ≤ B → val (P ⊔ Q) = val P + val Q :=
    fun {P Q} hP hQ => by
      have := AuxStruct315.aux_sym_4634 P Q
      rwa [le_bot_iff.1 ((inf_le_inf hP hQ).trans hAB.le), aux_sym_7861.val_bot, add_zero] at this
  have aux_sym_1515 : val x = val (x ⊓ aux_sym_8690.aux_sym_2745 Λ A) + val (x ⊓ aux_sym_8690.aux_sym_2745 Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((aux_sym_8690.tendsto_nhds_lem_5 x _).add (aux_sym_8690.tendsto_nhds_lem_5 x _)).congr fun t => ?_)
    show val (x.1 t ⊓ A) + val (x.1 t ⊓ B) = val x
    rw [← split inf_le_right inf_le_right, ← hx, aux_sym_8690.aux_sym_4922]
  have hsup : F (x ⊓ aux_sym_8690.aux_sym_2745 Λ A) ⊔ F (x ⊓ aux_sym_8690.aux_sym_2745 Λ B) = F x := by
    refine AuxStruct315.aux_eq_lem_1841 (sup_le (F.mono inf_le_left) (F.mono inf_le_left)) ?_
    rw [split aux_sym_5606 h_step_26308, aux_sym_8690.aux_eq_lem_15186, aux_sym_8690.aux_eq_lem_15186, aux_sym_8690.aux_eq_lem_15186, aux_sym_1515]
  rw [← hsup, sup_inf_assoc_of_le _ aux_sym_5606,
    le_bot_iff.1 ((inf_le_inf_right A h_step_26308).trans (inf_comm B A ▸ hAB).le), sup_bot_eq]

theorem aux_eq_lem_9192 {e c c' : aux_sym_10033.AuxNs66 M} (ξ : AuxNs4528 Λ M) (hξ : ∀ t, aux_sym_6440.AuxNs5301 e.z e.z' (ξ.aux_sym_347 t))
    (hc : aux_sym_6440.AuxNs5301 e.z e.z' c.z ∧ aux_sym_6440.AuxNs5301 e.z e.z' c.z')
    (hc' : aux_sym_6440.AuxNs5301 e.z e.z' c'.z ∧ aux_sym_6440.AuxNs5301 e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ aux_sym_2433 e m = c'.z.step t ⊓ aux_sym_2433 e m ∧
      c.z'.step t ⊓ aux_sym_2433 e m = c'.z'.step t ⊓ aux_sym_2433 e m) (t : ℝ) :
    (ξ.auxDef_6872 j s c).step t ⊓ aux_sym_2433 e m = (ξ.auxDef_6872 j s c').step t ⊓ aux_sym_2433 e m := by
  have aux_sym_2220 := c.aux_sym_2786.aux_lem_32928 e.aux_sym_2786 hc.1 hc.2
  have h_step_14492 := c'.aux_sym_2786.aux_lem_32928 e.aux_sym_2786 hc'.1 hc'.2
  have hx : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ aux_sym_2433 e m) ⊔ ((ξ.step t).1 u ⊓ aux_sym_5108 e m) :=
    fun u => aux_eq_lem_9082 (hξ u t) m
  have aux_sym_4870 : AuxNs449 (aux_sym_2433 e m) c c' := ⟨aux_lem_18733 c.aux_sym_2786 aux_sym_2220.1 aux_sym_2220.2 m,
    aux_lem_18733 c'.aux_sym_2786 h_step_14492.1 h_step_14492.2 m, fun u => (h u).1, fun u => (h u).2⟩
  show aux_sym_8690.aux_decl_811 j s c (ξ.step t) ⊓ _ = aux_sym_8690.aux_decl_811 j s c' (ξ.step t) ⊓ _
  rw [aux_eq_lem_12759 j s (aux_eq_lem_12229 e m) aux_sym_4870.aux_sym_10934 (aux_lem_5769 c.aux_sym_2786 aux_sym_2220.1 aux_sym_2220.2 m) hx,
    aux_eq_lem_12759 j s (aux_eq_lem_12229 e m) aux_sym_4870.aux_sym_9740 (aux_lem_5769 c'.aux_sym_2786 h_step_14492.1 h_step_14492.2 m) hx]
  exact aux_sym_4870.aux_decl_811 j s inf_le_right

theorem aux_eq_lem_4897 {e c c' : aux_sym_10033.AuxNs66 M} {cs : ℤ → aux_sym_10033.AuxNs66 M} {k : ℤ → ℤ}
    (hc : AuxNs2794 e c cs) (hc' : AuxNs2794 e c' fun m => auxDef_3852 (cs m) (k m)) (ξ : AuxNs4528 Λ M)
    (hξ : ∀ t, aux_sym_6440.AuxNs5301 e.z e.z' (ξ.aux_sym_347 t)) (hk : ∀ m, aux_sym_6440.AuxNs5301 e.z e.z' (cs m).z ∧
      aux_sym_6440.AuxNs5301 e.z e.z' (cs m).z') : ξ.auxDef_6872 j s c' = ξ.auxDef_6872 j s c := by
  refine aux_sym_6440.ext (funext fun t => aux_eq_lem_5934
    (AuxNs4528.aux_lem_29167 ξ j s c' e.aux_sym_2786 hξ hc'.aux_sym_10934.1 hc'.aux_sym_10934.2 t)
    (AuxNs4528.aux_lem_29167 ξ j s c e.aux_sym_2786 hξ hc.aux_sym_10934.1 hc.aux_sym_10934.2 t) fun m _ => ?_)
  rw [aux_eq_lem_9192 j s ξ hξ hc'.aux_sym_10934 (aux_lem_766 hc.aux_sym_10934 (k m)) (fun u =>
      ⟨(hc'.eq m u).1.trans (hc.eq m _).1.symm, (hc'.eq m u).2.trans (hc.eq m _).2.symm⟩) t,
    AuxNs4528.aux_eq_lem_9110 ξ j s c (auxDef_3852 c (k m)) (k m) rfl rfl]

end aux_sym_4249.aux_sym_1256
