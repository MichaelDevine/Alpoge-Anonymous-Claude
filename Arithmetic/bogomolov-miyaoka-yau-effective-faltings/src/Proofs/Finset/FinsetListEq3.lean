import Proofs.General.AuxLemmas957
import Proofs.Finset.FinsetListEq2
import Proofs.Finset.FinsetSum15

namespace aux_sym_5167.aux_sym_7962.AuxNs5779.FinsetListNs4

open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102 Equiv

variable {d : ℕ}

theorem aux_eq_lem_3296 {π : Perm (Fin d)} {φ φ' : MulAut (aux_sym_348 d)} (h : AuxNs1031 π φ) (h' : AuxNs1031 π φ') :
    φ = φ' := by
  have : φ.toMonoidHom = φ'.toMonoidHom := PresentedGroup.ext fun i => (h i).trans (h' i).symm
  exact MulEquiv.ext fun g => DFunLike.congr_fun this g

theorem aux_lem_28803 : AuxNs1031 (1 : Perm (Fin d)) 1 := by
  intro p
  have : (Finset.univ.filter fun q => (1 : Perm (Fin d)) p < q ∧ (1 : Perm (Fin d))⁻¹ q < p) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun q _ h => lt_asymm h.1 (by simpa using h.2)
  rw [this]
  simp [aux_sym_160, aux_sym_133]

private theorem aux_lt_lem_533 {a b x y : Fin d} (hab : (b : ℕ) = a + 1) (h : swap a b x < swap a b y)
    (aux_sym_8036 : ¬(x = b ∧ y = a)) : x < y := by
  rw [swap_apply_def, swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

private theorem finset_lt_lem (π : Perm (Fin d)) : ∃ φ : MulAut (aux_sym_348 d), AuxNs1031 π φ ∧
    ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
      φ (aux_sym_160 P) = aux_sym_160 (P.map π.toEmbedding) := by
  refine aux_lem_25333 d (fun π => ∃ φ : MulAut (aux_sym_348 d), AuxNs1031 π φ ∧
    ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
      φ (aux_sym_160 P) = aux_sym_160 (P.map π.toEmbedding)) ⟨1, aux_lem_28803, fun P _ => ?_⟩ ?_ π
  · have hP : P.map (1 : Perm (Fin d)).toEmbedding = P := by
      ext x
      simp only [Finset.mem_map_equiv]
      exact Iff.rfl
    rw [hP]
    rfl
  · rintro π a b hab hlt ⟨ψ, hψ, h_step_34678⟩
    obtain ⟨φ, hφ⟩ := (aux_lem_11718 d a b).1 hab
    refine ⟨φ * ψ, ((aux_lem_11718 d a b).2 φ hφ).2 π ψ hlt hψ, fun P hP => ?_⟩
    have h_step_19531 : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p := fun p hp q hq hqp => by
      refine aux_lt_lem_533 hab (hP p hp q hq hqp) ?_
      rintro ⟨h1, h2⟩
      have e1 : q = π⁻¹ b := by rw [← h1]; simp
      have e2 : p = π⁻¹ a := by rw [← h2]; simp
      rw [e1, e2] at hqp
      exact lt_asymm hqp hlt
    have hba : b ∈ P.map π.toEmbedding → a ∈ P.map π.toEmbedding := by
      intro hb
      rw [Finset.mem_map_equiv] at hb ⊢
      by_contra ha
      have := hP _ hb _ ha hlt
      simp [Perm.mul_apply] at this
      rw [Fin.lt_def] at this
      omega
    rw [MulAut.mul_apply, h_step_34678 P h_step_19531, ((aux_lem_11718 d a b).2 φ hφ).1 _ hba, Finset.map_map]
    rfl

theorem aux_exists_lem_178 (π : Perm (Fin d)) : ∃ φ : MulAut (aux_sym_348 d), AuxNs1031 π φ :=
  (finset_lt_lem π).imp fun _ h => h.1

theorem eq_of_finset_lem_245 {π : Perm (Fin d)} {φ : MulAut (aux_sym_348 d)} (h : AuxNs1031 π φ) (P : Finset (Fin d))
    (hP : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) : φ (aux_sym_160 P) = aux_sym_160 (P.map π.toEmbedding) := by
  obtain ⟨ψ, hψ, hc⟩ := finset_lt_lem π
  rw [aux_eq_lem_3296 h hψ]
  exact hc P hP

theorem aux_lem_5816 {π π' : Perm (Fin d)} {φ φ' : MulAut (aux_sym_348 d)} (h : AuxNs1031 π φ) (h' : AuxNs1031 π' φ')
    (aux_sym_1264 : auxDef_8143 π π') : AuxNs1031 (π' * π) (φ' * φ) := by
  choose lift hlift using aux_exists_lem_178 (d := d)
  have key : ∀ π' : Perm (Fin d), ∀ π, auxDef_8143 π π' → ∀ ψ, AuxNs1031 π ψ → AuxNs1031 (π' * π) (lift π' * ψ) := by
    refine aux_lem_25333 d (fun π' => ∀ π, auxDef_8143 π π' → ∀ ψ, AuxNs1031 π ψ → AuxNs1031 (π' * π) (lift π' * ψ))
      ?_ ?_
    · intro π _ ψ hψ
      rw [aux_eq_lem_3296 (hlift 1) aux_lem_28803]
      simpa using hψ
    · rintro π' a b hab hlt IH π aux_sym_1264 ψ hψ
      obtain ⟨φ, hφ⟩ := (aux_lem_11718 d a b).1 hab
      have h1 : lift (swap a b * π') = φ * lift π' :=
        aux_eq_lem_3296 (hlift _) (((aux_lem_11718 d a b).2 φ hφ).2 π' _ hlt (hlift π'))
      have h_step_10283 : auxDef_8143 π π' := fun p q hpq hinv => by
        refine aux_lt_lem_533 hab (by simpa [Perm.mul_apply] using aux_sym_1264 p q hpq hinv) ?_
        rintro ⟨h1, h2⟩
        have e1 : π q = π'⁻¹ b := by rw [← h1]; simp
        have e2 : π p = π'⁻¹ a := by rw [← h2]; simp
        rw [e1, e2] at hinv
        exact lt_asymm hinv hlt
      have hlt' : (π' * π)⁻¹ a < (π' * π)⁻¹ b := by
        rcases lt_trichotomy ((π' * π)⁻¹ a) ((π' * π)⁻¹ b) with h | h | h
        · exact h
        · have := (π' * π)⁻¹.injective h
          rw [this] at hab
          omega
        · exfalso
          have := aux_sym_1264 _ _ h (by simpa [mul_inv_rev, Perm.mul_apply] using hlt)
          simp [mul_inv_rev, Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
      rw [h1, mul_assoc, mul_assoc]
      exact ((aux_lem_11718 d a b).2 φ hφ).2 _ _ hlt' (IH π h_step_10283 ψ hψ)
  rw [aux_eq_lem_3296 h' (hlift π')]
  exact key π' π aux_sym_1264 φ h

private theorem list_lt_of_finset_lem {P Q : Finset (Fin d)} (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    ∀ l : List (Fin d), l.Pairwise (· < ·) →
      l.filter (· ∈ P ∪ Q) = l.filter (· ∈ P) ++ l.filter (· ∈ Q)
  | [], _ => rfl
  | a :: t, hl => by
    rw [List.pairwise_cons] at hl
    have ih := list_lt_of_finset_lem h t hl.2
    by_cases ha : a ∈ P
    · have h_step_26397 : a ∉ Q := fun hq => lt_irrefl a (h a ha a hq)
      simp only [List.filter_cons, ha, h_step_26397, Finset.mem_union, true_or, decide_true, ite_true, decide_false,
        Bool.false_eq_true, ite_false, List.cons_append, List.cons.injEq, true_and]
      simpa using ih
    · by_cases hb : a ∈ Q
      · have hnil : t.filter (· ∈ P) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hxP
          have := h x (by simpa using hxP) a hb
          exact lt_asymm this (hl.1 x hx)
        simp only [List.filter_cons, ha, hb, Finset.mem_union, or_true, decide_true, ite_true,
          decide_false, Bool.false_eq_true, ite_false, hnil, List.nil_append, List.cons.injEq, true_and]
        simpa [hnil] using ih
      · simp only [List.filter_cons, ha, hb, Finset.mem_union, or_self, decide_false, Bool.false_eq_true,
          ite_false]
        simpa using ih

theorem eq_of_finset_lem_22 {P Q : Finset (Fin d)} (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    aux_sym_160 (P ∪ Q) = aux_sym_160 P * aux_sym_160 Q := by
  simp only [aux_sym_160, aux_sym_133]
  rw [list_lt_of_finset_lem h _ (List.pairwise_lt_finRange d), List.map_append, List.prod_append]

theorem aux_eq_lem_11387 (i : Fin d) : aux_sym_160 {i} = gen i := by
  have h : (List.finRange d).filter (· ∈ ({i} : Finset (Fin d))) = [i] := by
    simp only [Finset.mem_singleton]
    rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange i)]
    rfl
  simp only [aux_sym_160, aux_sym_133, h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem aux_lem_24586 {col : Fin d → ℕ} (hcol : Monotone col) {ρ : Perm (Fin d)}
    (h1 : ∀ i j, col i < col j → ρ i < ρ j) (h2 : ∀ i j, col i = col j → i < j → ρ j < ρ i)
    {φ φ' : MulAut (aux_sym_348 d)} (hφ : AuxNs1031 ρ φ) (hφ' : AuxNs1031 ρ⁻¹ φ') (n : ℕ) :
    auxDef_9720 col n ((φ' * φ) ^ n) := by
  have aux_sym_8976 : ∀ a k, col k ≠ col a → ρ k < ρ a → k < a := by
    intro a k aux_sym_8036 hlt
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · by_contra hka
      exact absurd (hcol (not_lt.1 hka)) (not_le.2 h)
    · exact absurd (h1 a k h) (not_lt.2 hlt.le)
  have h_step_9568 : ∀ p q, col q ≠ col p → q < p → col q < col p := fun p q aux_sym_8036 hqp =>
    lt_of_le_of_ne (hcol hqp.le) aux_sym_8036
  have hB : ∀ i j, j ∈ aux_sym_55 col i ↔ col j = col i := fun i j => by simp [aux_sym_55]
  have h_step_38001 : ∀ P : Finset (Fin d), (P.map ρ.toEmbedding).map (ρ⁻¹ : Perm (Fin d)).toEmbedding = P := by
    intro P
    ext x
    simp [Finset.mem_map_equiv, Perm.inv_def]
  have key : ∀ i (J : Finset (Fin d)), J ⊆ aux_sym_55 col i → (∀ a ∈ J, ∀ b ∈ aux_sym_55 col i, b < a → b ∈ J) →
      (φ' * φ) (aux_sym_160 J) = (aux_sym_160 (aux_sym_55 col i))⁻¹ * aux_sym_160 J * aux_sym_160 (aux_sym_55 col i) ∧
        (φ' * φ) (aux_sym_160 (aux_sym_55 col i)) = aux_sym_160 (aux_sym_55 col i) := by
    intro i J hJB aux_sym_5952
    set B := aux_sym_55 col i with h_step_18648
    set J' := B \ J with hJ'
    have h_step_33645 : ∀ j, j ∈ B ↔ col j = col i := hB i
    have h_step_55648 : ∀ a ∈ J, ∀ b ∈ J', a < b := by
      intro a ha b hb
      rw [Finset.mem_sdiff] at hb
      rcases lt_trichotomy a b with h | h | h
      · exact h
      · exact absurd (h ▸ ha) hb.2
      · exact absurd (aux_sym_5952 a ha b hb.1 h) hb.2
    have h_step_29197 : B = J ∪ J' := (Finset.union_sdiff_of_subset hJB).symm
    have hsplit : aux_sym_160 B = aux_sym_160 J * aux_sym_160 J' := by rw [h_step_29197]; exact eq_of_finset_lem_22 h_step_55648
    have e1 : φ (aux_sym_160 J) = aux_sym_160 (J.map ρ.toEmbedding) := eq_of_finset_lem_245 hφ J fun p hp q hq hqp => by
      have h_step_21788 := (h_step_33645 p).1 (hJB hp)
      have h_step_40234 : ¬col q = col i := fun h => hq (aux_sym_5952 p hp q ((h_step_33645 q).2 h) hqp)
      exact h1 q p (h_step_9568 p q (fun h => h_step_40234 (h.trans h_step_21788)) hqp)
    have aux_sym_755 : φ (aux_sym_160 B) = aux_sym_160 (B.map ρ.toEmbedding) := eq_of_finset_lem_245 hφ B fun p hp q hq hqp => by
      have h_step_21788 := (h_step_33645 p).1 hp
      have h_step_40234 : ¬col q = col i := fun h => hq ((h_step_33645 q).2 h)
      exact h1 q p (h_step_9568 p q (fun h => h_step_40234 (h.trans h_step_21788)) hqp)
    have e2 : aux_sym_160 (B.map ρ.toEmbedding) = aux_sym_160 (J'.map ρ.toEmbedding) * aux_sym_160 (J.map ρ.toEmbedding) := by
      rw [h_step_29197, Finset.map_union, Finset.union_comm]
      refine eq_of_finset_lem_22 ?_
      rintro _ hx _ hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
      have hab := h_step_55648 b hb a ha
      have hca : col a = col i := (h_step_33645 a).1 (Finset.mem_sdiff.1 ha).1
      have hcb : col b = col i := (h_step_33645 b).1 (hJB hb)
      simpa using h2 b a (hcb.trans hca.symm) hab
    have aux_sym_7858 : φ' (aux_sym_160 (J'.map ρ.toEmbedding)) = aux_sym_160 J' := by
      rw [eq_of_finset_lem_245 hφ' _ ?_, h_step_38001]
      rintro _ hp q hq hqp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨k, rfl⟩ := ρ.surjective q
      have hk : k ∉ J' := fun hk => hq (Finset.mem_map.2 ⟨k, hk, rfl⟩)
      simp only [Equiv.toEmbedding_apply] at hqp ⊢
      simp only [Perm.inv_def, Equiv.symm_apply_apply]
      by_cases h_step_50299 : k ∈ B
      · have h_step_27728 : k ∈ J := by
          by_contra h
          exact hk (Finset.mem_sdiff.2 ⟨h_step_50299, h⟩)
        exact h_step_55648 k h_step_27728 a ha
      · have hca : col a = col i := (h_step_33645 a).1 (Finset.mem_sdiff.1 ha).1
        exact aux_sym_8976 a k (fun h => h_step_50299 ((h_step_33645 k).2 (h.trans hca))) hqp
    have h_step_15881 : φ' (aux_sym_160 (B.map ρ.toEmbedding)) = aux_sym_160 B := by
      rw [eq_of_finset_lem_245 hφ' _ ?_, h_step_38001]
      rintro _ hp q hq hqp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨k, rfl⟩ := ρ.surjective q
      have h_step_50299 : k ∉ B := fun hk => hq (Finset.mem_map.2 ⟨k, hk, rfl⟩)
      simp only [Equiv.toEmbedding_apply] at hqp ⊢
      simp only [Perm.inv_def, Equiv.symm_apply_apply]
      have hca : col a = col i := (h_step_33645 a).1 ha
      exact aux_sym_8976 a k (fun h => h_step_50299 ((h_step_33645 k).2 (h.trans hca))) hqp
    have h_step_38518 : aux_sym_160 (J.map ρ.toEmbedding) = (aux_sym_160 (J'.map ρ.toEmbedding))⁻¹ * aux_sym_160 (B.map ρ.toEmbedding) := by
      rw [e2]; group
    refine ⟨?_, ?_⟩
    · rw [MulAut.mul_apply, e1, h_step_38518, map_mul, map_inv, aux_sym_7858, h_step_15881, hsplit]
      group
    · rw [MulAut.mul_apply, aux_sym_755, h_step_15881]
  have hgen : ∀ i, (φ' * φ) (gen i) = (aux_sym_160 (aux_sym_55 col i))⁻¹ * gen i * aux_sym_160 (aux_sym_55 col i) ∧
      (φ' * φ) (aux_sym_160 (aux_sym_55 col i)) = aux_sym_160 (aux_sym_55 col i) := by
    intro i
    set aux_sym_6704 := (aux_sym_55 col i).filter (· < i)
    set aux_sym_2033 := (aux_sym_55 col i).filter (· ≤ i)
    have hi : i ∈ aux_sym_55 col i := (hB i i).2 rfl
    have hJ2 : aux_sym_2033 = aux_sym_6704 ∪ {i} := by
      ext j
      simp only [aux_sym_6704, aux_sym_2033, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hji⟩
        rcases lt_or_eq_of_le hji with h | h
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr h
      · rintro (⟨hj, h⟩ | rfl)
        · exact ⟨hj, h.le⟩
        · exact ⟨hi, le_rfl⟩
    have aux_sym_514 : aux_sym_160 aux_sym_2033 = aux_sym_160 aux_sym_6704 * gen i := by
      rw [hJ2, eq_of_finset_lem_22, aux_eq_lem_11387]
      intro p hp q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      exact (Finset.mem_filter.1 hp).2
    have aux_sym_5336 := key i aux_sym_6704 (Finset.filter_subset _ _) fun a ha b hb hba =>
      Finset.mem_filter.2 ⟨hb, hba.trans (Finset.mem_filter.1 ha).2⟩
    have aux_sym_5555 := key i aux_sym_2033 (Finset.filter_subset _ _) fun a ha b hb hba =>
      Finset.mem_filter.2 ⟨hb, hba.le.trans (Finset.mem_filter.1 ha).2⟩
    have hg : gen i = (aux_sym_160 aux_sym_6704)⁻¹ * aux_sym_160 aux_sym_2033 := by rw [aux_sym_514]; group
    refine ⟨?_, aux_sym_5336.2⟩
    rw [hg, map_mul, map_inv, aux_sym_5336.1, aux_sym_5555.1]
    group
  intro i
  obtain ⟨hg, hC⟩ := hgen i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_mul, map_inv, map_pow, hC, hg]
    group

end aux_sym_5167.aux_sym_7962.AuxNs5779.FinsetListNs4
