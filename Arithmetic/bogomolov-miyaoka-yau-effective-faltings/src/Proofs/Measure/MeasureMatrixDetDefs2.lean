module

public import Proofs.Measure.MeasurePrimeFilterDefs4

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
theorem symm : AuxNs449 A c' c := ⟨h.aux_sym_9740, h.aux_sym_10934, fun t => (h.z t).symm, fun t => (h.z' t).symm⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : AuxNs449 A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.aux_sym_10934.smul _, h.aux_sym_9740.smul _, fun t => ?_, fun t => ?_⟩ <;> simp only [aux_sym_10033.AuxNs66.smul, aux_sym_6440.aux_sym_10291 hn']
  exacts [h.z _, h.z' _]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : AuxNs4727 M} (h_step_1602 : 𝔟 ≤ AuxNs4727.const A)
include hg h_step_1602
private theorem aux_eq_lem_3404 (R j : ℕ) : 𝔟.aux_decl_164 g c.z R j ⊓ A = 𝔟.aux_decl_164 g c'.z R j ⊓ A := by
  have aux_sym_3864 : 𝔟.aux_sym_3864 g (2 * R + 1) ≤ aux_sym_3244 fun _ => A := (AuxNs4727.le_of_matrix_lem_142 h_step_1602 g _).trans_eq (AuxNs4727.aux_eq_lem_8431 A hg _)
  have aux_sym_5846 : ∀ (z : M.F) (a : Fin (2 * R + 1) → ℝ), 𝔟.aux_sym_3864 g (2 * R + 1) ⊓ aux_sym_3244 (fun i => z.step (a i)) =
      𝔟.aux_sym_3864 g (2 * R + 1) ⊓ aux_sym_3244 fun i => z.step (a i) ⊓ A := fun z a => by
    rw [← aux_eq_lem_2707, ← inf_assoc, eq_comm, inf_eq_left]
    exact inf_le_left.trans aux_sym_3864
  have lead : ∀ X : M.Sub (Fin (2 * R + 1)), (𝔟.aux_sym_3864 g (2 * R + 1) ⊓ X).map (aux_sym_271 K _ j) ≤ A := fun X => by
    rintro _ ⟨x, hx, rfl⟩
    have : aux_sym_47 M.W (aux_sym_271 K _ j) x = ∑ i, aux_sym_271 K _ j () i • fun _ : Unit => x i := by
      funext u
      simp [aux_sym_9294]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((aux_iff_lem_857 _ x).1 (aux_sym_3864 hx.1) i)
  rw [AuxNs4727.aux_decl_164, AuxNs4727.aux_decl_164, sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), aux_sym_5846 c.z, aux_sym_5846 c'.z]
  simp only [h.z]

private theorem aux_le_lem_8750 (hR : c.R = c'.R) : 𝔟.auxDef_6872 g c ≤ 𝔟.auxDef_6872 g c' := by
  have le : 𝔟.auxDef_6872 g c ≤ A :=
    (AuxNs4727.aux_le_lem_9353 c h_step_1602).trans_eq ((AuxNs4727.aux_lem_15493 hg c A).trans (c.aux_eq_lem_15472 h.aux_sym_10934))
  refine iSup_le fun j => le_iSup_of_le (j.cast (by rw [hR])) ?_
  have le' : 𝔟.aux_decl_164 g c.z c.R j ⊓ c.z'.step (j - c.R) ≤ A :=
    (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.aux_decl_164 g c.z c.R j ⊓ c.z'.step (j - c.R)) j).trans le
  rw [← inf_eq_left.2 le', inf_inf_distrib_right, h.aux_eq_lem_3404 hg h_step_1602, h.z', ← inf_inf_distrib_right, Fin.val_cast,
    ← hR]
  exact inf_le_left

theorem aux_eq_lem_4695 : 𝔟.auxDef_6872 g c = 𝔟.auxDef_6872 g c' := by
  let wide : aux_sym_10033.AuxNs66 M → ℕ → aux_sym_10033.AuxNs66 M := fun c n => ⟨c.z, c.z', c.R + n, c.aux_sym_2786, c.int.mono (Nat.le_add_right _ _)⟩
  have e : ∀ c n, 𝔟.auxDef_6872 g (wide c n) = 𝔟.auxDef_6872 g c := fun c n =>
    AuxNs4727.aux_eq_lem_9110 hg 𝔟 c hg (a := 1) (one_smul _ _).symm _ 0 (by simp [wide]) (by simp [wide])
  have H : AuxNs449 A (wide c c'.R) (wide c' c.R) := ⟨h.aux_sym_10934, h.aux_sym_9740, h.z, h.z'⟩
  rw [← e c c'.R, ← e c' c.R]
  exact le_antisymm (H.aux_le_lem_8750 hg h_step_1602 (add_comm _ _)) (H.symm.aux_le_lem_8750 hg h_step_1602 (add_comm _ _))
end AuxNs449

private theorem aux_sym_8781 (s : OnePoint K) : (aux_sym_439 s).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero

variable [Infinite K] {Λ : AuxNs1460 K} (j : ℕ) (s : OnePoint K)

private theorem aux_le_lem_4078 (x : aux_sym_8690 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, AuxStruct315.aux_decl_247 x (aux_sym_8690.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, h, aux_sym_3679⟩ := x.2 ε hε
  have up : ∀ k, ∃ h_step_20252 h', aux_sym_8690.gen Λ (k + f) h_step_20252 h' = aux_sym_8690.gen Λ f 𝔟 h := fun k => by
    induction k with
    | zero => exact ⟨𝔟, h, by rw [zero_add]⟩
    | succ k ih =>
      obtain ⟨h_step_20252, h', e⟩ := ih
      exact ⟨h_step_20252.pull Λ, _, by rw [add_right_comm, aux_sym_8690.aux_lem_31100 _ h', e]⟩
  obtain ⟨h_step_20252, h', e⟩ := up j
  exact ⟨f, h_step_20252, h', e ▸ (aux_sym_8690.aux_iff_lem_1894 _ _ ε).2 aux_sym_3679⟩

private theorem aux_eq_lem_1703 (A : M.Sub Unit) (f : ℕ) : aux_sym_8690.aux_sym_2745 Λ A = aux_sym_8690.gen Λ f (.const A) (AuxNs4727.aux_eq_zero_lem_212 A).1 :=
  aux_sym_8690.ext fun _ => (AuxNs4727.aux_eq_lem_3140 A _).symm

private theorem aux_eq_lem_2119 {c : aux_sym_10033.AuxNs66 M} (h : aux_sym_6440.AuxNs6352 c.z c.z' A) : aux_sym_8690.aux_decl_811 j s c (aux_sym_8690.aux_sym_2745 Λ A) = A := by
  rw [aux_eq_lem_1703 A (j + 0), aux_sym_8690.aux_eq_lem_4979, AuxNs4727.aux_lem_15493 (aux_sym_8781 _)]
  exact (c.smul (Λ.q ^ 0)).aux_eq_lem_15472 (h.smul ((Λ.q ^ 0 : ℕ) : ℝ≥0))

theorem AuxNs449.aux_decl_811 {c c' : aux_sym_10033.AuxNs66 M} (h : AuxNs449 A c c') {y : aux_sym_8690 Λ M} (hy : y ≤ aux_sym_8690.aux_sym_2745 Λ A) :
    aux_sym_8690.aux_decl_811 j s c y = aux_sym_8690.aux_decl_811 j s c' y := by
  refine AuxStruct315.aux_eq_lem_553 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (AuxStruct315.aux_le_lem_7355 _ _))
  obtain ⟨i, 𝔟, fin, aux_sym_3679⟩ := aux_le_lem_4078 j y (half_pos hε)
  have aux_sym_827 : AuxStruct315.aux_decl_247 y (aux_sym_8690.gen Λ (j + i) _ (fin.aux_decl_208 (AuxNs4727.aux_eq_zero_lem_212 A).1)) ≤ ε / 2 := by
    rw [aux_sym_8690.aux_eq_lem_1029 _ fin (AuxNs4727.aux_eq_zero_lem_212 A).1, ← aux_eq_lem_1703, ← inf_eq_left.2 hy]
    exact (AuxStruct315.aux_le_lem_9678 _ _ _).trans aux_sym_3679
  have aux_sym_10973 : ∀ c : aux_sym_10033.AuxNs66 M, AuxStruct315.aux_decl_247 (aux_sym_8690.aux_decl_811 j s c y)
      (aux_sym_8690.aux_decl_811 j s c (aux_sym_8690.gen Λ (j + i) _ (fin.aux_decl_208 (AuxNs4727.aux_eq_zero_lem_212 A).1))) ≤ ε / 2 := fun c =>
    (AuxStruct315.aux_le_lem_4863 (aux_sym_8690.aux_decl_811 j s c).monotone (aux_sym_8690.aux_eq_lem_15186 j s c) _ _).trans aux_sym_827
  have h₁ := aux_sym_10973 c
  have h₂ := aux_sym_10973 c'
  rw [aux_sym_8690.aux_eq_lem_4979] at h₁ h₂
  rw [(h.smul (pow_ne_zero i Λ.q_pos.ne')).aux_eq_lem_4695 (aux_sym_8781 _) fun _ => inf_le_right] at h₁
  rw [AuxStruct315.aux_eq_lem_10867] at h₂
  linarith [AuxStruct315.aux_le_lem_7107 (aux_sym_8690.aux_decl_811 j s c y) _ (aux_sym_8690.aux_decl_811 j s c' y) |>.trans (add_le_add h₁ h₂)]

theorem aux_eq_lem_12759 {c : aux_sym_10033.AuxNs66 M} (hAB : A ⊓ B = ⊥) (hA : aux_sym_6440.AuxNs6352 c.z c.z' A) (hB : aux_sym_6440.AuxNs6352 c.z c.z' B)
    {x : aux_sym_8690 Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    aux_sym_8690.aux_decl_811 j s c x ⊓ A = aux_sym_8690.aux_decl_811 j s c (x ⊓ aux_sym_8690.aux_sym_2745 Λ A) := by
  have add : ∀ {S T : M.Sub Unit}, S ≤ A → T ≤ B → val (S ⊔ T) = val S + val T := fun {S T} hS hT => by
    rw [← AuxStruct315.aux_sym_4634, le_bot_iff.1 ((inf_le_inf hS hT).trans hAB.le), aux_sym_7861.val_bot, add_zero]
  have sum : val x = val (x ⊓ aux_sym_8690.aux_sym_2745 Λ A) + val (x ⊓ aux_sym_8690.aux_sym_2745 Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((aux_sym_8690.tendsto_nhds_lem_5 x (aux_sym_8690.aux_sym_2745 Λ A)).add (aux_sym_8690.tendsto_nhds_lem_5 x (aux_sym_8690.aux_sym_2745 Λ B))).congr fun t => ?_)
    rw [← aux_sym_8690.aux_sym_4922 t x, hx t, add inf_le_right inf_le_right, ← hx t]
    rfl
  have le : ∀ {A : M.Sub Unit}, aux_sym_6440.AuxNs6352 c.z c.z' A → aux_sym_8690.aux_decl_811 j s c (x ⊓ aux_sym_8690.aux_sym_2745 Λ A) ≤ A := fun hA =>
    ((aux_sym_8690.aux_decl_811 j s c).monotone inf_le_right).trans_eq (aux_eq_lem_2119 j s hA)
  have split : aux_sym_8690.aux_decl_811 j s c (x ⊓ aux_sym_8690.aux_sym_2745 Λ A) ⊔ aux_sym_8690.aux_decl_811 j s c (x ⊓ aux_sym_8690.aux_sym_2745 Λ B) = aux_sym_8690.aux_decl_811 j s c x :=
    AuxStruct315.aux_eq_lem_1841
      (sup_le ((aux_sym_8690.aux_decl_811 j s c).monotone inf_le_left) ((aux_sym_8690.aux_decl_811 j s c).monotone inf_le_left))
      (by rw [add (le hA) (le hB), aux_sym_8690.aux_eq_lem_15186, aux_sym_8690.aux_eq_lem_15186, aux_sym_8690.aux_eq_lem_15186, sum])
  rw [← split, sup_inf_assoc_of_le _ (le hA), le_bot_iff.1 ((inf_le_inf_right A (le hB)).trans_eq
    ((inf_comm _ _).trans hAB)), sup_bot_eq]

theorem aux_eq_lem_9192 {e c c' : aux_sym_10033.AuxNs66 M} (ξ : AuxNs4528 Λ M) (hξ : ∀ t, aux_sym_6440.AuxNs5301 e.z e.z' (ξ.aux_sym_347 t))
    (hc : aux_sym_6440.AuxNs5301 e.z e.z' c.z ∧ aux_sym_6440.AuxNs5301 e.z e.z' c.z') (hc' : aux_sym_6440.AuxNs5301 e.z e.z' c'.z ∧ aux_sym_6440.AuxNs5301 e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ aux_sym_2433 e m = c'.z.step t ⊓ aux_sym_2433 e m ∧
      c.z'.step t ⊓ aux_sym_2433 e m = c'.z'.step t ⊓ aux_sym_2433 e m) (t : ℝ) :
    (ξ.auxDef_6872 j s c).step t ⊓ aux_sym_2433 e m = (ξ.auxDef_6872 j s c').step t ⊓ aux_sym_2433 e m := by
  have k := c.aux_sym_2786.aux_lem_32928 e.aux_sym_2786 hc.1 hc.2
  have k' := c'.aux_sym_2786.aux_lem_32928 e.aux_sym_2786 hc'.1 hc'.2
  have H : AuxNs449 (aux_sym_2433 e m) c c' :=
    ⟨aux_lem_18733 c.aux_sym_2786 k.1 k.2 m, aux_lem_18733 c'.aux_sym_2786 k'.1 k'.2 m, fun t => (h t).1, fun t => (h t).2⟩
  have split : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ aux_sym_2433 e m) ⊔ ((ξ.step t).1 u ⊓ aux_sym_5108 e m) := fun u =>
    aux_eq_lem_9082 (hξ u t) m
  exact (aux_eq_lem_12759 j s (aux_eq_lem_12229 e m) H.aux_sym_10934 (aux_lem_5769 c.aux_sym_2786 k.1 k.2 m) split).trans
    ((H.aux_decl_811 j s inf_le_right).trans
      (aux_eq_lem_12759 j s (aux_eq_lem_12229 e m) H.aux_sym_9740 (aux_lem_5769 c'.aux_sym_2786 k'.1 k'.2 m) split).symm)

theorem aux_eq_lem_4897 {e c c' : aux_sym_10033.AuxNs66 M} {cs : ℤ → aux_sym_10033.AuxNs66 M} {k : ℤ → ℤ} (hc : AuxNs2794 e c cs)
    (hc' : AuxNs2794 e c' fun m => auxDef_3852 (cs m) (k m)) (ξ : AuxNs4528 Λ M) (hξ : ∀ t, aux_sym_6440.AuxNs5301 e.z e.z' (ξ.aux_sym_347 t))
    (hk : ∀ m, aux_sym_6440.AuxNs5301 e.z e.z' (cs m).z ∧ aux_sym_6440.AuxNs5301 e.z e.z' (cs m).z') : ξ.auxDef_6872 j s c' = ξ.auxDef_6872 j s c := by
  refine aux_sym_6440.ext (funext fun t => aux_eq_lem_5934 (ξ.aux_lem_29167 j s c' e.aux_sym_2786 hξ hc'.aux_sym_10934.1 hc'.aux_sym_10934.2 t)
    (ξ.aux_lem_29167 j s c e.aux_sym_2786 hξ hc.aux_sym_10934.1 hc.aux_sym_10934.2 t) fun m _ => ?_)
  rw [aux_eq_lem_9192 j s ξ hξ hc'.aux_sym_10934 (aux_lem_766 (hk m) _) (hc'.eq m),
    aux_eq_lem_9192 j s ξ hξ hc.aux_sym_10934 (hk m) (hc.eq m), ξ.aux_eq_lem_9110 j s (cs m) _ (k m) rfl rfl]

end aux_sym_4249.aux_sym_1256
