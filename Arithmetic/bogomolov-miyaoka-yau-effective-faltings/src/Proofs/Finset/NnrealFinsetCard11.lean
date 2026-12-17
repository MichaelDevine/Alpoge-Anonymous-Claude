import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_13231 : auxDef_2641 := by
  intro hS hA hB hK hP hC h_step_54327 L _ S G e ζ lam D β hβ h1 h2
  obtain ⟨-, hcu, -, h_step_54295, h_step_20114, -, -⟩ := hS L S
  obtain ⟨-, -, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, -⟩ := hK L S G e ζ lam D
  obtain ⟨-, p2, -, aux_sym_2364⟩ := hP L S G e ζ lam D
  have hf : ∀ β ∈ S.aux_sym_1207, S.aux_sym_3399 (S.aux_sym_3399 β) = β ∧ S.aux_sym_3399 β ∈ S.aux_sym_1207 ∧ S.aux_sym_3399 β ≠ β := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (h_step_20114 D.aux_sym_1380 β hn).2 hβ
    ⟨(h_step_54295 β hn h.1).2.2.1, h.2, (h_step_54295 β hn h.1).2.1⟩
  have hπ := (h_step_54327 L S G e ζ lam D β hβ).2.1 h2
  obtain ⟨i, P⟩ := β
  obtain ⟨hn, hd⟩ := mem_filter.1 hβ
  obtain ⟨φ, hφ⟩ := aux_sym_9236 1 i (by rw [← (aux_sym_5336 1 ⟨i, P⟩).1, pow_one, hπ])
  have hact : ∀ Q, G.π ⟨i, Q⟩ = ⟨i, aux_sym_47 φ Q⟩ := hφ.2.2
  have inj : ∀ {A B : aux_sym_9762 L (S.K i)}, (⟨i, A⟩ : S.aux_sym_10325) = ⟨i, B⟩ → A = B := fun h => by simpa using h
  have hr := (hC L S G e ζ lam D _ hβ).1 1 φ 1 hπ hφ h2
  rw [((hA L _ (S.X _)).1 _).2, mul_one, one_mul] at hr
  have hp := (aux_sym_4183 1 i φ hφ).2.2 hd
  have ha := p2 i φ hφ hd
  have aux_sym_9899 : ∀ Q, S.aux_sym_5043 i Q = 1 → (⟨i, Q⟩ : S.aux_sym_10325) ∈ S.aux_sym_1207 := fun Q h =>
    mem_filter.2 ⟨by_contra fun h' => by simp [hcu, h'] at h, hd⟩
  have hmf : ∀ γ ∈ G.aux_sym_864, S.aux_sym_3399 γ ∈ G.aux_sym_864 := fun γ h => by
    obtain ⟨a, b, c⟩ := mem_filter.1 h
    refine mem_filter.2 ⟨(hf γ a).2.1, fun h => b ?_, fun h => c ?_⟩ <;>
      rw [← (hf _ ((aux_sym_5555 γ).2.2 a)).1, aux_sym_3657 γ a, h, (hf γ a).1]
  have aux_sym_3228 : ∀ s ⊆ G.aux_sym_864, (∀ γ ∈ s, S.aux_sym_3399 γ ∉ s) → (s.card : ℝ) ≤ 4 * G.A e ζ := fun s hs h => by
    have h3 : (s.image S.aux_sym_3399).card = s.card := card_image_of_injOn fun x hx y hy hxy => by
      rw [← (hf x (mem_filter.1 (hs hx)).1).1, hxy, (hf y (mem_filter.1 (hs hy)).1).1]
    have h4 : Disjoint s (s.image S.aux_sym_3399) := disjoint_right.2 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact h y hy
    have h5 := card_le_card (union_subset hs (image_subset_iff.2 fun x hx => hmf x (hs hx)))
    rw [card_union_of_disjoint h4, h3] at h5
    have aux_sym_10106 : (s.card : ℝ) + s.card ≤ G.aux_sym_864.card := by exact_mod_cast h5
    linarith
  have aux_sym_6096 : ∀ Q, aux_sym_5201 φ Q ≠ 1 → G.π ⟨i, Q⟩ ≠ ⟨i, Q⟩ := fun Q h h' =>
    h (Function.minimalPeriod_eq_one_iff_isFixedPt.2 (inj ((hact Q).symm.trans h')))
  rcases hB L _ _ _ φ e ζ _ _ hp (fun h => h1 (by rwa [h] at hφ)) P _ (by rw [hcu, if_pos hn])
    (inj ((hact P).symm.trans hπ)) hr with h | ⟨g1, d1, h⟩ | ⟨h, Q, aux_sym_1323, aux_sym_1492⟩ | ⟨h, hsq, Q, aux_sym_1323, aux_sym_1492⟩
  · exact .inl (by unfold aux_sym_3447; linarith)
  · exact .inr (.inl ⟨g1, by change S.d i = 1; omega, by unfold aux_sym_3447; linarith⟩)
  · have three : ∀ γ ∈ S.aux_sym_1207, G.π (G.π (G.π γ)) = γ → G.π γ ≠ γ →
        γ ∈ G.aux_sym_864 ∧ S.aux_sym_3399 γ ≠ γ ∧ S.aux_sym_3399 γ ≠ G.π γ ∧ S.aux_sym_3399 γ ≠ G.π (G.π γ) := fun γ a b c => by
      have h3 : ∀ γ ∈ S.aux_sym_1207, G.π (G.π (G.π γ)) = γ → G.π γ ≠ γ → G.π γ ≠ S.aux_sym_3399 γ := fun γ a b c h => by
        have : G.π (G.π γ) = γ := by rw [h, ← aux_sym_3657 γ a, h, (hf γ a).1]
        exact c (by rwa [this] at b)
      refine ⟨mem_filter.2 ⟨a, c, h3 γ a b c⟩, (hf γ a).2.2, (h3 γ a b c).symm, fun h => ?_⟩
      refine h3 _ ((aux_sym_5555 _).2.2 ((aux_sym_5555 γ).2.2 a)) (by rw [b]) (fun h' => c (G.π.injective (G.π.injective h'))) ?_
      rw [b, ← h, (hf γ a).1]
    have a := aux_sym_9899 Q aux_sym_1323
    have c := aux_sym_6096 Q (by omega)
    have b : G.π (G.π (G.π ⟨i, Q⟩)) = ⟨i, Q⟩ := by
      have := Function.isPeriodicPt_minimalPeriod (aux_sym_47 φ) Q
      rw [show Function.minimalPeriod (aux_sym_47 φ) Q = 3 from aux_sym_1492] at this
      rw [hact, hact, hact]
      exact congrArg _ this
    generalize (⟨i, Q⟩ : S.aux_sym_10325) = γ at a b c
    have a1 := (aux_sym_5555 γ).2.2 a
    have c1 : G.π (G.π γ) ≠ G.π γ := fun h => c (G.π.injective h)
    have c2 : G.π (G.π (G.π γ)) ≠ G.π (G.π γ) := fun h => c1 (G.π.injective h)
    obtain ⟨m0, t0⟩ := three γ a b c
    obtain ⟨m1, t1⟩ := three _ a1 (by rw [b]) c1
    obtain ⟨aux_sym_1112, t2⟩ := three _ ((aux_sym_5555 _).2.2 a1) (by rw [b]) c2
    rw [b] at t1 t2 c2
    have := aux_sym_3228 {γ, G.π γ, G.π (G.π γ)} (by simp [insert_subset_iff, m0, m1, aux_sym_1112]) (by simp [t0, t1, t2])
    rw [card_eq_three.2 ⟨_, _, _, c.symm, c2, c1.symm, rfl⟩] at this
    exact .inl (by unfold aux_sym_3447; push_cast at this h ⊢; linarith)
  · have a := aux_sym_9899 Q aux_sym_1323
    have c := aux_sym_6096 Q (by omega)
    have hat := (aux_sym_4183 1 i φ hφ).2.1 2
    rw [hsq] at hat
    by_cases hfl : G.π ⟨i, Q⟩ = S.aux_sym_3399 ⟨i, Q⟩
    · refine .inr (.inr ⟨h, ⟨i, Q⟩, a, rfl, by rw [← hfl, hact], ?_⟩)
      have := (hC L S G e ζ lam D _ a).2 1 hfl hat
      rw [((hA L _ (S.X _)).1 _).2] at this
      rw [aux_sym_3447, one_le_div (by exact_mod_cast D.pos)]
      exact_mod_cast Nat.le_of_dvd (Nat.add_pos_left (D.len _ (mem_filter.1 a).1).1 _)
        (D.prim.dvd_of_pow_eq_one _ this.symm)
    · have b : G.π (G.π ⟨i, Q⟩) = ⟨i, Q⟩ := by
        have := hat.2.2 Q
        rwa [((hA L _ (S.X _)).1 _).1] at this
      generalize (⟨i, Q⟩ : S.aux_sym_10325) = γ at a b c hfl
      have a1 := (aux_sym_5555 γ).2.2 a
      have t : S.aux_sym_3399 (G.π γ) ≠ γ := fun h => hfl (by rw [← (hf _ a1).1, h])
      have m0 : γ ∈ G.aux_sym_864 := mem_filter.2 ⟨a, c, hfl⟩
      have m1 : G.π γ ∈ G.aux_sym_864 := mem_filter.2 ⟨a1, by rw [b]; exact c.symm, by rw [b]; exact t.symm⟩
      have := aux_sym_3228 {γ, G.π γ} (by simp [insert_subset_iff, m0, m1])
        (by simp [t, (hf γ a).2.2, (hf _ a1).2.2, Ne.symm hfl])
      rw [card_pair c.symm] at this
      exact .inl (by unfold aux_sym_3447; push_cast at this h ⊢; linarith)

end aux_sym_5167.AuxNs6291.AuxNs3879
