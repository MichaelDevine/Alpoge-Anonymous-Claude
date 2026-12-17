import Proofs.General.AuxModule69

namespace aux_sym_5167.AuxNs6225.Val.AlgHomNs

open AuxNs6291

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_lem_27824 (P : aux_sym_9762 k K) {m n : ℤ} {a : K} (h : P.aux_decl_218 n a) (hmn : m ≤ n) : P.aux_decl_218 m a := by
  unfold aux_sym_9762.aux_decl_218 at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hmn.trans h)

theorem of_alg_hom_lem_166 [AuxNs699 k K] (x : K) (hx : ∀ c : k, x ≠ algebraMap k K c) : Transcendental k x := by
  have : IsAlgClosed k := AuxNs699.fld_78 (k := k) (F := K)
  intro halg
  have hi := halg.isIntegral
  have aux_sym_8921 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x aux_sym_8921
  exact hx c hc.symm

variable [AuxNs699 k K] (L : AuxNs2638)
include L

theorem aux_sym_1816 (P : aux_sym_9762 k K) (c : k) : P.aux_decl_218 0 (algebraMap k K c) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · exact Or.inr (L.fld_124 k K P c hc).ge

theorem alg_hom_lem_170 (P : aux_sym_9762 k K) {c : k} (hc : c ≠ 0) : ¬P.aux_decl_218 1 (algebraMap k K c) := by
  unfold aux_sym_9762.aux_decl_218
  rintro (h | h)
  · exact hc ((map_eq_zero_iff _ (algebraMap k K).injective).mp h)
  · rw [L.fld_124 k K P c hc] at h
    exact absurd h (by norm_num)

theorem aux_sym_7075 (P : aux_sym_9762 k K) {n : ℤ} {a : K} (h : P.aux_decl_218 n a) : P.aux_decl_218 n (-a) := by
  by_cases ha : a = 0
  · exact Or.inl (by simp [ha])
  rcases h with h | h
  · exact absurd h ha
  right
  have hm : -a = algebraMap k K (-1) * a := by simp
  have h1 : (-1 : k) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [hm, L.aux_sym_7194 k K P _ _ ((map_ne_zero _).mpr h1) ha, L.fld_124 k K P _ h1, zero_add]
  exact h

theorem aux_sym_3675 (P : aux_sym_9762 k K) {n : ℤ} {a b : K} (ha : P.aux_decl_218 n a) (hb : P.aux_decl_218 n b) :
    P.aux_decl_218 n (a - b) := by
  rw [sub_eq_add_neg]
  exact L.aux_sym_3120 k K P n a _ ha (aux_sym_7075 L P hb)

theorem eq_of_alg_hom_lem_36 (P : aux_sym_9762 k K) (x : K) {c c' : k} (h : P.aux_decl_218 1 (x - algebraMap k K c))
    (h' : P.aux_decl_218 1 (x - algebraMap k K c')) : c' = c := by
  by_contra aux_sym_8036
  have hd := aux_sym_3675 L P h' h
  have he : x - algebraMap k K c' - (x - algebraMap k K c) = algebraMap k K (c - c') := by
    simp only [map_sub]; ring
  rw [he] at hd
  exact alg_hom_lem_170 L P (sub_ne_zero.mpr (Ne.symm aux_sym_8036)) hd

end aux_sym_5167.AuxNs6225.Val.AlgHomNs

namespace aux_sym_5167.AuxNs6225.Val

open AuxNs6291 AlgHomNs

theorem aux_lem_24089 : auxDef_13066 := by
  intro L hdx k K _ _ _ _ X s b hb
  have : Infinite (aux_sym_9762 k K) := L.fld_2430 k K
  obtain ⟨hnc, -, -⟩ := hdx k K X (Classical.arbitrary _)
  have hsub : ∀ c : k, X.x - algebraMap k K c ≠ 0 := fun c => sub_ne_zero.mpr (hnc c)
  have hfin := (L.aux_sym_5160 k K X.x hnc).1
  refine ⟨of_alg_hom_lem_166 X.x hnc, hfin, Module.finrank_pos, fun c => ?_, fun y => ⟨?_, ?_⟩⟩
  · refine (L.fld_2726 k K _ (hsub c)).subset fun y hy => ?_
    rcases hy with hy | hy
    · exact absurd hy (hsub c)
    · exact ((show (0 : ℤ) < 1 by norm_num).trans_le hy).ne'
  · obtain ⟨-, -, hK⟩ := hdx k K X y
    intro h_step_52772
    have hx0 : X.x ≠ 0 := by simpa using hsub 0
    have h_step_26621 : ∀ c : k, y.aux_sym_61 (X.x - algebraMap k K c) = -1 := by
      intro c
      have hlo : y.aux_decl_218 (-1) (X.x - algebraMap k K c) :=
        aux_sym_3675 L y (hb.inf y) (aux_lem_27824 y (aux_sym_1816 L y c) (by norm_num))
      rcases hlo with h | h
      · exact absurd h (hsub c)
      refine le_antisymm ?_ h
      by_contra hlt
      apply h_step_52772
      have h0 : y.aux_decl_218 0 (X.x - algebraMap k K c) := Or.inr (by omega)
      have := L.aux_sym_3120 k K y 0 _ _ h0 (aux_sym_1816 L y c)
      rwa [sub_add_cancel] at this
    refine ⟨?_, h_step_26621⟩
    have := hK 1 0 one_ne_zero (by simpa using (h_step_26621 0).trans_ne (by norm_num))
    have h0 := h_step_26621 0
    simp only [map_zero, sub_zero] at h0
    rw [this]
    simp only [one_smul, map_zero, add_zero]
    omega
  · intro c hc
    obtain ⟨-, -, hK⟩ := hdx k K X y
    have hc0 : y.aux_decl_218 0 (X.x - algebraMap k K c) := aux_lem_27824 y hc (by norm_num)
    have hx : y.aux_decl_218 0 X.x := by
      have := L.aux_sym_3120 k K y 0 _ _ hc0 (aux_sym_1816 L y c)
      rwa [sub_add_cancel] at this
    have aux_sym_1515 : y.val X.x = c := by
      have hex : ∃ c' : k, y.aux_decl_218 1 (X.x - algebraMap k K c') := ⟨c, hc⟩
      unfold aux_sym_9762.val
      simp only [hex, ↓reduceDIte]
      exact eq_of_alg_hom_lem_36 L y X.x hc (Classical.choose_spec hex)
    have h_step_3624 : 1 ≤ y.aux_sym_61 (X.x - algebraMap k K c) := by
      rcases hc with h | h
      · exact absurd h (hsub c)
      · exact h
    have h_step_9499 : X.K y = y.aux_sym_61 (X.x - algebraMap k K c) - 1 := by
      have he : (1 : k) • X.x + algebraMap k K (-c) = X.x - algebraMap k K c := by
        rw [one_smul, map_neg, ← sub_eq_add_neg]
      have := hK 1 (-c) one_ne_zero (by rw [he]; omega)
      rwa [he] at this
    refine ⟨hx, aux_sym_1515, h_step_9499, fun hnb => ?_, fun c' hc' => ?_⟩
    · by_contra hK0
      exact hnb (aux_sym_1515 ▸ hb.aux_sym_5212 y hx hK0)
    · have h0 : y.aux_decl_218 0 (X.x - algebraMap k K c') := by
        have := aux_sym_3675 L y hx (aux_sym_1816 L y c')
        exact this
      rcases h0 with h | h
      · exact absurd h (hsub c')
      refine le_antisymm ?_ h
      by_contra hlt
      exact hc' (eq_of_alg_hom_lem_36 L y X.x hc (Or.inr (by omega)))

end aux_sym_5167.AuxNs6225.Val
