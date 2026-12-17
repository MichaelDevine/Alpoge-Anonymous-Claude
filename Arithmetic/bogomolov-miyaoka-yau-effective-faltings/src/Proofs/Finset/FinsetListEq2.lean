import Proofs.General.AuxLemmas772

namespace aux_sym_5167.aux_sym_7962.Order

open Equiv

variable {d : ℕ}

private lemma aux_sym_2502 (i : Fin d) : gen i * gen i = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma aux_eq_lem_10462 (i : Fin d) (g : aux_sym_348 d) : gen i * (gen i * g) = g := by
  rw [← mul_assoc, aux_sym_2502, one_mul]

private lemma aux_eq_lem_7166 (i : Fin d) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (aux_sym_2502 i)

private lemma list_eq_lem_9 : aux_sym_133 ([] : List (Fin d)) = 1 := rfl

private lemma aux_lem_4608 (x : Fin d) (l : List (Fin d)) : aux_sym_133 (x :: l) = gen x * aux_sym_133 l := by
  simp [aux_sym_133]

private lemma eq_of_list_lem_117 (l l' : List (Fin d)) : aux_sym_133 (l ++ l') = aux_sym_133 l * aux_sym_133 l' := by
  simp [aux_sym_133]

private def auxDef_13254 (f : Fin d → aux_sym_348 d) (hf : ∀ i, f i * f i = 1) : aux_sym_348 d →* aux_sym_348 d :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, rfl⟩; simpa using hf i)

private lemma aux_eq_lem_9341 (f : Fin d → aux_sym_348 d) (hf : ∀ i, f i * f i = 1) (i : Fin d) :
    auxDef_13254 f hf (gen i) = f i :=
  PresentedGroup.toGroup.of _

private lemma aux_eq_lem_244 {φ ψ : aux_sym_348 d →* aux_sym_348 d} (h : ∀ i, φ (gen i) = ψ (gen i)) : φ = ψ :=
  PresentedGroup.ext h

private lemma eq_of_list_lem_49 (φ : MulAut (aux_sym_348 d)) (l : List (Fin d)) (h : ∀ x ∈ l, φ (gen x) = gen x) :
    φ (aux_sym_133 l) = aux_sym_133 l := by
  induction l with
  | nil => simp [list_eq_lem_9]
  | cons x l ih =>
    rw [aux_lem_4608, map_mul, h x (by simp), ih fun y hy => h y (by simp [hy])]

private lemma list_lt_lem_9 {a b : Fin d} (hab : (b : ℕ) = a + 1) :
    ∃ l₁ l₂ : List (Fin d), List.finRange d = l₁ ++ a :: b :: l₂ ∧ (∀ x ∈ l₁, x < a) ∧
      ∀ y ∈ l₂, b < y := by
  have hb := b.isLt
  obtain ⟨l₁, l₂, e⟩ : ∃ l₁ l₂, List.finRange d = l₁ ++ a :: b :: l₂ := by
    have e := (List.take_append_drop a (List.finRange d)).symm
    rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; omega),
      List.drop_eq_getElem_cons (by simp only [List.length_finRange]; omega)] at e
    have h₁ : (List.finRange d)[(a : ℕ)]'(by simp only [List.length_finRange]; omega) = a :=
      Fin.ext (by simp)
    have h₂ : (List.finRange d)[(a : ℕ) + 1]'(by simp only [List.length_finRange]; omega) = b :=
      Fin.ext (by simp [hab])
    simp only [h₁, h₂] at e
    exact ⟨_, _, e⟩
  have hp := List.pairwise_lt_finRange d
  rw [e] at hp
  simp only [List.pairwise_append, List.pairwise_cons] at hp
  exact ⟨l₁, l₂, e, fun x hx => hp.2.2 x hx a (by simp), fun y hy => hp.2.1.2.1 y hy⟩

private def auxDef_13110 (a b i : Fin d) : aux_sym_348 d :=
  if i = a then gen b else if i = b then gen b * gen a * gen b else gen i

private def auxDef_5981 (a b i : Fin d) : aux_sym_348 d :=
  if i = a then gen a * gen b * gen a else if i = b then gen a else gen i

private lemma aux_eq_lem_11131 (x y : Fin d) : gen x * gen y * gen x * (gen x * gen y * gen x) = 1 := by
  simp only [mul_assoc, aux_eq_lem_10462, aux_sym_2502]

private lemma aux_eq_lem_16043 (a b i : Fin d) :
    auxDef_13110 a b i * auxDef_13110 a b i = 1 := by
  unfold auxDef_13110; split_ifs <;> simp only [aux_sym_2502, aux_eq_lem_11131]

private lemma aux_eq_lem_9299 (a b i : Fin d) :
    auxDef_5981 a b i * auxDef_5981 a b i = 1 := by
  unfold auxDef_5981; split_ifs <;> simp only [aux_sym_2502, aux_eq_lem_11131]

private lemma aux_ne_lem_258 {a b : Fin d} (hab : (b : ℕ) = a + 1) : a ≠ b := fun h => by
  rw [h] at hab; omega

private lemma aux_lt_lem_1276 {a b : Fin d} (hab : (b : ℕ) = a + 1) : a < b :=
  Fin.lt_def.2 (by omega)

private lemma aux_exists_lem_477 {a b : Fin d} (hab : (b : ℕ) = a + 1) : ∃ φ, auxDef_2442 a b φ := by
  have aux_sym_8036 := aux_ne_lem_258 hab
  let f := auxDef_13254 (auxDef_13110 a b) (aux_eq_lem_16043 a b)
  let g := auxDef_13254 (auxDef_5981 a b) (aux_eq_lem_9299 a b)
  have hf : ∀ i, f (gen i) = auxDef_13110 a b i := aux_eq_lem_9341 _ _
  have hg : ∀ i, g (gen i) = auxDef_5981 a b i := aux_eq_lem_9341 _ _
  have hgf : g.comp f = MonoidHom.id _ := aux_eq_lem_244 fun i => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hf, auxDef_13110]
    split_ifs with h₁ h₂
    · simp [hg, auxDef_5981, aux_sym_8036.symm, h₁]
    · simp [hg, auxDef_5981, aux_sym_8036.symm, h₂, mul_assoc, aux_eq_lem_10462, aux_sym_2502]
    · simp [hg, auxDef_5981, h₁, h₂]
  have hfg : f.comp g = MonoidHom.id _ := aux_eq_lem_244 fun i => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hg, auxDef_5981]
    split_ifs with h₁ h₂
    · simp [hf, auxDef_13110, aux_sym_8036.symm, h₁, mul_assoc, aux_eq_lem_10462, aux_sym_2502]
    · simp [hf, auxDef_13110, h₂]
    · simp [hf, auxDef_13110, h₁, h₂]
  refine ⟨f.toMulEquiv g hgf hfg, hab, ?_, ?_, ?_⟩
  · show f (gen a) = _
    simp [hf, auxDef_13110]
  · show f (gen b) = _
    simp [hf, auxDef_13110, aux_sym_8036.symm]
  · intro i h₁ h₂
    show f (gen i) = _
    simp [hf, auxDef_13110, h₁, h₂]

private lemma eq_of_finset_list_lem_2 {l₁ l₂ : List (Fin d)} {a b : Fin d}
    (e : List.finRange d = l₁ ++ a :: b :: l₂) (P : Finset (Fin d)) :
    aux_sym_160 P = aux_sym_133 (l₁.filter (· ∈ P)) *
      ((if a ∈ P then gen a else 1) * ((if b ∈ P then gen b else 1) * aux_sym_133 (l₂.filter (· ∈ P)))) := by
  rw [aux_sym_160, e, List.filter_append, eq_of_list_lem_117, List.filter_cons, List.filter_cons]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P <;> simp [ha, hb, aux_lem_4608]

private lemma iff_of_finset_lem_2 {a b x : Fin d} {P : Finset (Fin d)} :
    x ∈ P.map (swap a b).toEmbedding ↔ swap a b x ∈ P := by
  simp [Finset.mem_map_equiv]

private lemma eq_of_finset_lem_334 {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (aux_sym_348 d)}
    (hφ : auxDef_2442 a b φ) (P : Finset (Fin d)) (hP : b ∈ P → a ∈ P) :
    φ (aux_sym_160 P) = aux_sym_160 (P.map (swap a b).toEmbedding) := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := list_lt_lem_9 hab
  have hlt := aux_lt_lem_1276 hab
  have aux_sym_2855 : ∀ x ∈ l₁, x ≠ a ∧ x ≠ b := fun x hx => ⟨(h₁ x hx).ne, ((h₁ x hx).trans hlt).ne⟩
  have aux_sym_690 : ∀ y ∈ l₂, y ≠ a ∧ y ≠ b := fun y hy => ⟨(hlt.trans (h₂ y hy)).ne', (h₂ y hy).ne'⟩
  have fix : ∀ l : List (Fin d), (∀ x ∈ l, x ≠ a ∧ x ≠ b) → ∀ Q : Finset (Fin d),
      φ (aux_sym_133 (l.filter (· ∈ Q))) = aux_sym_133 (l.filter (· ∈ Q)) := fun l hl Q =>
    eq_of_list_lem_49 φ _ fun x hx => hφ.2.2.2 x (hl x (List.mem_of_mem_filter hx)).1
      (hl x (List.mem_of_mem_filter hx)).2
  have aux_sym_1626 : ∀ l : List (Fin d), (∀ x ∈ l, x ≠ a ∧ x ≠ b) →
      l.filter (· ∈ P.map (swap a b).toEmbedding) = l.filter (· ∈ P) := fun l hl =>
    List.filter_congr fun x hx => by
      simp [swap_apply_of_ne_of_ne (hl x hx).1 (hl x hx).2]
  rw [eq_of_finset_list_lem_2 e, eq_of_finset_list_lem_2 e, map_mul, map_mul, map_mul, fix l₁ aux_sym_2855,
    fix l₂ aux_sym_690, aux_sym_1626 l₁ aux_sym_2855, aux_sym_1626 l₂ aux_sym_690]
  simp only [iff_of_finset_lem_2, swap_apply_left, swap_apply_right]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
  · simp [ha, hb, hφ.2.1, hφ.2.2.1, mul_assoc, aux_eq_lem_10462]
  · simp [ha, hb, hφ.2.1]
  · exact absurd (hP hb) ha
  · simp [ha, hb]

private lemma aux_eq_lem_11816 (a b : Fin d) (π : Perm (Fin d)) (q : Fin d) :
    (swap a b * π)⁻¹ q = π⁻¹ (swap a b q) := by
  rw [mul_inv_rev, swap_inv, Perm.mul_apply]

private lemma aux_iff_lem_493 {a b c q : Fin d} (hab : (b : ℕ) = a + 1) (hc : c ≠ b)
    (hq : ¬(c = a ∧ q = a)) : swap a b c < q ↔ c < swap a b q := by
  rw [swap_apply_def, swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def, ← Fin.val_inj, not_and] at * <;> omega

private lemma finset_lt_lem_8 {a b : Fin d} (hab : (b : ℕ) = a + 1) {π : Perm (Fin d)}
    (hπ : π⁻¹ a < π⁻¹ b) {p : Fin d} (hp : π p ≠ b) :
    ({q | (swap a b * π) p < q ∧ (swap a b * π)⁻¹ q < p} : Finset (Fin d)) =
      ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)).map (swap a b).toEmbedding := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_of_finset_lem_2, Perm.mul_apply,
    aux_eq_lem_11816]
  refine and_congr_left fun hq => aux_iff_lem_493 hab hp fun h => ?_
  have hpa : p = π⁻¹ a := by rw [← h.1]; simp
  rw [h.2, swap_apply_left, hpa] at hq
  exact lt_asymm hπ hq

private lemma finset_lt_lem_3 {a b : Fin d} (hab : (b : ℕ) = a + 1) {π : Perm (Fin d)}
    (hπ : π⁻¹ a < π⁻¹ b) {p : Fin d} (hp : π p = b) :
    aux_sym_160 ({q | (swap a b * π) p < q ∧ (swap a b * π)⁻¹ q < p} : Finset (Fin d)) =
      gen b * aux_sym_160 (({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)).map (swap a b).toEmbedding) := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := list_lt_lem_9 hab
  have hlt := aux_lt_lem_1276 hab
  have hpb : p = π⁻¹ b := by rw [← hp]; simp
  have hap : π⁻¹ a < p := hpb ▸ hπ
  rw [eq_of_finset_list_lem_2 e, eq_of_finset_list_lem_2 e]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_of_finset_lem_2, Perm.mul_apply,
    aux_eq_lem_11816, hp, swap_apply_left, swap_apply_right, lt_irrefl, false_and, ite_false,
    hlt.not_gt, ← hpb, hap, hlt, and_self, ite_true, one_mul]
  have e₁ : l₁.filter (fun x => decide (a < x ∧ π⁻¹ (swap a b x) < p)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx h => ((h₁ x hx).not_gt (of_decide_eq_true h).1)
  have e₂ : l₁.filter (fun x => decide (b < swap a b x ∧ π⁻¹ (swap a b x) < p)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx h => by
      rw [swap_apply_of_ne_of_ne (h₁ x hx).ne ((h₁ x hx).trans hlt).ne] at h
      exact ((h₁ x hx).trans hlt).not_gt (of_decide_eq_true h).1
  have e₃ : l₂.filter (fun x => decide (a < x ∧ π⁻¹ (swap a b x) < p)) =
      l₂.filter (fun x => decide (b < swap a b x ∧ π⁻¹ (swap a b x) < p)) :=
    List.filter_congr fun y hy => by
      rw [swap_apply_of_ne_of_ne (hlt.trans (h₂ y hy)).ne' (h₂ y hy).ne']
      simp [h₂ y hy, hlt.trans (h₂ y hy)]
  rw [e₁, e₂, e₃, list_eq_lem_9, one_mul, one_mul]

private lemma aux_lem_19274 {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (aux_sym_348 d)}
    (hφ : auxDef_2442 a b φ) {π : Perm (Fin d)} {ψ : MulAut (aux_sym_348 d)} (hπ : π⁻¹ a < π⁻¹ b)
    (hψ : AuxNs1031 π ψ) : AuxNs1031 (swap a b * π) (φ * ψ) := by
  intro p
  have hS : b ∈ ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)) →
      a ∈ ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨h₁, h₂⟩
    have h₃ := hπ.trans h₂
    have hpa : π p ≠ a := fun h => by
      rw [← h] at h₃; simp at h₃
    refine ⟨?_, h₃⟩
    have := Fin.val_ne_of_ne hpa
    rw [Fin.lt_def] at h₁ ⊢
    omega
  rw [MulAut.mul_apply, hψ p, map_mul, map_mul, map_inv, eq_of_finset_lem_334 hab hφ _ hS]
  by_cases hp : π p = b
  · rw [finset_lt_lem_3 hab hπ hp, Perm.mul_apply, hp, swap_apply_right, hφ.2.2.1, mul_inv_rev,
      aux_eq_lem_7166]
    simp only [mul_assoc]
  · rw [finset_lt_lem_8 hab hπ hp, Perm.mul_apply]
    by_cases ha : π p = a
    · rw [ha, swap_apply_left, hφ.2.1]
    · rw [swap_apply_of_ne_of_ne ha hp, hφ.2.2.2 _ ha hp]

theorem aux_lem_11718 : auxDef_9091 := fun _ _ _ =>
  ⟨aux_exists_lem_477, fun _ hφ => ⟨eq_of_finset_lem_334 hφ.1 hφ, fun _ _ hπ hψ => aux_lem_19274 hφ.1 hφ hπ hψ⟩⟩

end aux_sym_5167.aux_sym_7962.Order
