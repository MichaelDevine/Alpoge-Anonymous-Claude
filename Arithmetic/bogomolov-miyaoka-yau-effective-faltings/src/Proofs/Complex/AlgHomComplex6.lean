import Proofs.MvPolynomial.MvpolyComplexAeval3
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs3890
open AuxNs6291

def aux_sym_9322 (g n : ℕ) : ℕ := g + 1 + (n + 1) ^ 2

theorem iff_of_complex_lem_107 (L : AuxNs2638) (fd : auxDef_1008) (rep : aux_sym_96) {C : AuxNs3853} {n g : ℕ} (hn : C.AuxNs6552 n)
    (hg : aux_sym_2928 ℂ C.K ≤ g) (u : C.K) :
    (∃ P : aux_sym_9762 ℂ C.K, ∀ Q, Q.aux_decl_218 1 u ↔ Q = P) ↔ Z u u ∧ ∀ y, C.aux_sym_241 (aux_sym_9322 g n) y ≠ 0 →
      Z u (C.aux_sym_241 (aux_sym_9322 g n) y) → ¬Z u (C.aux_sym_241 (aux_sym_9322 g n) y)⁻¹ ∧
        ∀ a : ℂ, a ≠ 0 → ¬Z u (C.aux_sym_241 (aux_sym_9322 g n) y - algebraMap ℂ C.K a) := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨⟨P, (hP P).2 rfl, (hP P).2 rfl⟩, fun y hy ⟨Q, h_step_37183, hQf⟩ => ⟨?_, ?_⟩⟩
    · rintro ⟨Q', h_step_52932, h_step_12215⟩
      have e : Q' = Q := ((hP Q').1 h_step_52932).trans ((hP Q).1 h_step_37183).symm
      rw [e] at h_step_12215
      rw [aux_iff_lem_29 Q hy] at hQf
      rw [aux_iff_lem_29 Q (inv_ne_zero hy), aux_eq_lem_15486 L Q hy] at h_step_12215
      omega
    · rintro a ha ⟨Q', h_step_52932, h_step_12215⟩
      have e : Q' = Q := ((hP Q').1 h_step_52932).trans ((hP Q).1 h_step_37183).symm
      rw [e] at h_step_12215
      have := aux_sym_3675 L Q hQf h_step_12215
      rw [sub_sub_cancel] at this
      exact alg_hom_lem_170 L Q ha this
  · rintro ⟨⟨P, h_step_32599, -⟩, h⟩
    refine ⟨P, fun Q => ⟨fun hQ => ?_, fun e => e ▸ h_step_32599⟩⟩
    by_contra aux_sym_8036
    obtain ⟨f, hfd, hf⟩ := (fd ℂ C.K).single P
    obtain ⟨y, rfl⟩ := (rep C n hn).2 f (aux_sym_9322 g n)
      (Nat.add_le_add_right (hfd.trans (Nat.add_le_add_right hg 1)) _)
    have aux_sym_706 : C.aux_sym_241 (aux_sym_9322 g n) y ≠ 0 := fun h0 => aux_sym_8036 ((hf Q).1 (Or.inl h0))
    obtain ⟨h1, h2⟩ := h y aux_sym_706 ⟨P, h_step_32599, (hf P).2 rfl⟩
    have hQf : ¬Q.aux_decl_218 1 (C.aux_sym_241 (aux_sym_9322 g n) y) := fun h' => aux_sym_8036 ((hf Q).1 h')
    by_cases h0 : Q.aux_decl_218 0 (C.aux_sym_241 (aux_sym_9322 g n) y)
    · have aux_sym_6589 := L.aux_sym_7926 ℂ C.K Q _ h0
      by_cases ha : Q.val (C.aux_sym_241 (aux_sym_9322 g n) y) = 0
      · rw [ha, map_zero, sub_zero] at aux_sym_6589
        exact hQf aux_sym_6589
      · exact h2 _ ha ⟨Q, hQ, aux_sym_6589⟩
    · refine h1 ⟨Q, hQ, Or.inr ?_⟩
      rw [aux_eq_lem_15486 L Q aux_sym_706]
      rw [aux_iff_lem_29 Q aux_sym_706] at h0
      omega

theorem complex_iff_lem_22 (L : AuxNs2638) (dl : MvpolyComplexAevalStruct) (aux_sym_4070 : MvpolyMatrixDetStruct2) (fd : auxDef_1008) (rep : aux_sym_96)
    (rel : AuxNs185) (kl : SubmoduleLinIndepComplexStruct) {Γ : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853} {u : ∀ π x, (C π x).K}
    (hc : AuxNs4528 Γ C) (hu : AuxNs3672 Γ C u) :
    AuxNs111 Γ fun π x => ∃ P : aux_sym_9762 ℂ (C π x).K, ∀ Q, Q.aux_decl_218 1 (u π x) ↔ Q = P := by
  obtain ⟨n, aux_sym_5630, hn⟩ := hc.1
  obtain ⟨g, tg, hg⟩ := kl.fld_779 hc
  have aux_sym_8498 : AuxNs5212 fun π => aux_sym_9322 (g π) (n π) :=
    (tg.add (.const 1)).add ((aux_sym_5630.add (.const 1)).pow (.const 2))
  refine AuxNs111.congr ?_ fun π x => iff_of_complex_lem_107 L fd rep (hn π x) (hg π x) (u π x)
  refine dl.and (aux_lem_17610 dl aux_sym_4070 rel kl hc hu hu) (dl.complex_fld_5 fun Γ' ρ a ha => ?_)
  have hc' := hc.pull ρ
  have hf := kl.el hc' (aux_sym_8498.comp ρ.aux_sym_939) ha
  refine dl.imp (dl.not (kl.eq hc' hf (kl.zero hc'))) (dl.imp (aux_lem_17610 dl aux_sym_4070 rel kl hc' (hu.pull ρ) hf)
    (dl.and (dl.not (aux_lem_17610 dl aux_sym_4070 rel kl hc' (hu.pull ρ) (kl.inv hc' hf)))
      (dl.fld_2540 fun Γ'' ρ' b hb => ?_)))
  have aux_sym_1661 := hc'.pull ρ'
  exact dl.imp (aux_sym_4070.ne hb aux_sym_4070.zero) (dl.not (aux_lem_17610 dl aux_sym_4070 rel kl aux_sym_1661 ((hu.pull ρ).pull ρ')
    (kl.sub aux_sym_1661 (hf.pull ρ') (kl.const aux_sym_1661 hb))))

end aux_sym_5167.aux_sym_7037.AuxNs3890
