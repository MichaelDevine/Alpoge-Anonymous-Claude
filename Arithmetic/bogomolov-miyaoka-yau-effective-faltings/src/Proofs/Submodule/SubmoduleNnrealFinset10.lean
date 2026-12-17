import Proofs.Valuation.ValuationMatrixDet
import Proofs.Valuation.ValuationAlgHomNnrealNeZero
import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs6143

open Module AuxNs253
open scoped Classical NNReal

theorem aux_lem_3102 : auxDef_7848 := by
  intro AuxStruct114 K aux_sym_8744 L Ω F _ _ _ _ _ _ t ht X b S M hP n E hE q hq aux_sym_6589
  have cl := AuxStruct114.aux_sym_5632
  have hM := K.fill L Ω F t ht X b S M hP
  by_cases q0 : q = 0
  · rw [show M.aux_sym_8801 X n q = 0 from funext fun i => by simp [q0, AuxStruct121.aux_sym_8801, hP.toAuxStruct159.aux_eq_zero_lem_566]]
    exact zero_mem _
  choose a1 a2 a3 u u0 u1 aux_sym_8753 aux_sym_10939 using fun β => aux_sym_8744 L Ω F t ht X b S M hP β n q
  have sg := (K.skel L S).2.2.1
  have low : ∀ β x, M.Over x β → 0 ≤ x.aux_sym_61 (q * M.gen X β ^ n) + E x := fun β x hx => by
    have := (x.aux_iff_lem_967 q0).1 ((aux_iff_lem_444 cl).1 hq x)
    rw [a3 β q0 x hx]
    omega
  have aux_sym_5432 : ∀ β ∈ S.aux_decl_114, ∀ x, M.Over x β → E x = 0 := fun β hβ x hx =>
    by_contra fun c => hE x c (hx.elim (· ▸ hβ) (· ▸ S.aux_sym_1375.2 hβ))
  have mem : ∀ β ∈ S.aux_decl_114, q * M.gen X β ^ n ∈ M.AuxStruct4 β := fun β hβ =>
    ⟨fun x hx => Or.inr (by simpa [aux_sym_5432 β hβ x hx] using low β x hx), a1 β ▸ aux_sym_6589 _, a2 β ▸ aux_sym_6589 _⟩
  have aux_sym_9748 : ∀ β : S.aux_sym_10325, M.aux_sym_8801 X n q β.1 ≠ 0 → M.red β.1 (q * M.gen X β ^ n) ≠ 0 ∧
      β.2.aux_sym_61 (M.red β.1 (q * M.gen X β ^ n)) =
        β.2.aux_sym_61 (M.aux_sym_8801 X n q β.1) + n * ((S.X β.1).K β.2 + S.aux_sym_5043 β.1 β.2) := fun β h => by
    have h1 := mul_ne_zero h (zpow_ne_zero n (sg β).1)
    rw [aux_sym_10939 β (aux_sym_6589 _), cl.aux_sym_7194 _ _ _ _ _ h1 (u0 β), cl.aux_sym_7194 _ _ _ _ _ h (zpow_ne_zero n (sg β).1),
      β.2.aux_eq_lem_11419 cl.aux_sym_7194 (sg β).1, (sg β).2, u1, add_zero]
    exact ⟨mul_ne_zero h1 (u0 β), rfl⟩
  have aux_sym_2124 : ∀ β ∈ S.aux_decl_114, β.2.val (M.aux_sym_8801 X n q β.1 * S.gen β ^ n) = β.2.val (M.red β.1 (q * M.gen X β ^ n)) :=
    fun β hβ => by
      rw [← mul_div_cancel_right₀ (_ * _) (u0 β), ← aux_sym_10939 β (aux_sym_6589 _),
        β.2.aux_lem_517 cl (hM.value β _ (mem β hβ)).1 (u0 β) (u1 β), aux_sym_8753 β hβ, div_one]
  refine Submodule.subset_span ⟨fun i => (aux_iff_lem_444 cl).2 fun P => (eq_or_ne _ 0).imp_right fun h0 => ?_, fun β hβ => ?_⟩
  · obtain ⟨aux_sym_6612, e⟩ := aux_sym_9748 ⟨i, P⟩ h0
    suffices 0 ≤ P.aux_sym_61 (M.red i (q * M.gen X ⟨i, P⟩ ^ n)) + M.aux_sym_347 ⟨i, P⟩ E by
      rw [Finsupp.add_apply, Finsupp.smul_apply, M.aux_eq_lem_8260, smul_eq_mul]
      simp only [] at e
      linarith
    by_cases hβ : (⟨i, P⟩ : S.aux_sym_10325) ∈ S.aux_decl_114
    · rw [M.aux_eq_zero_lem_2 fun x hx c => hE x (Finsupp.mem_support_iff.1 hx) (c ▸ hβ), add_zero]
      exact (P.aux_iff_lem_967 aux_sym_6612).1 (hM.value _ _ (mem _ hβ)).1
    · have v1 := (hM.toAuxStruct159.aux_iff_lem_2068 (a1 ⟨i, P⟩ ▸ aux_sym_6589 i)).2 aux_sym_6612
      replace low := low ⟨i, P⟩
      generalize q * M.gen X ⟨i, P⟩ ^ n = a at *
      have a0 : a ≠ 0 := fun h => by simp [h] at v1
      have e1 := hM.slope ⟨i, P⟩ a 1 1 (by rwa [one_smul]) (by rwa [S.aux_iff_lem_272.1 hβ, one_smul])
      have e2 := M.sum_eq_lem_873 (aux_decl_448 Ω a) ⟨i, P⟩
      simp only [if_neg hβ, add_zero, aux_sym_171 cl.fld_2726 a0, one_smul] at e1 e2
      have aux_sym_7858 : M.aux_sym_347 ⟨i, P⟩ (aux_decl_448 Ω a + E) = M.aux_sym_347 ⟨i, P⟩ (aux_decl_448 Ω a) + M.aux_sym_347 ⟨i, P⟩ E :=
        Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp
      rw [← e1, e2, ← aux_sym_7858]
      refine Finset.sum_nonneg fun x _ => ?_
      simp only [Finsupp.add_apply, aux_sym_171 cl.fld_2726 a0]
      split_ifs with c
      exacts [low x (Or.inl c), le_rfl]
  · have hβ' := S.aux_sym_1375.2 hβ
    rw [aux_sym_2124 β hβ, aux_sym_2124 _ hβ', hM.eq_of_valuation_alg_hom_lem_11 b.2.1 (mem β hβ), ← aux_sym_9762.aux_lem_119 _ cl _ (hM.value _ _ (mem _ hβ')).1,
      ← (aux_sym_925 hM (aux_sym_9106 _) (mem _ hβ').2.1).2, (K.fld_450 L Ω F t ht X b S M hP β hβ).1, Algebra.smul_def,
      map_zpow₀, map_zpow₀, mul_left_comm, ← mul_zpow]
    simp

end aux_sym_5167.AuxNs6291.AuxNs6143
