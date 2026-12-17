import Proofs.IntermediateField.IntermediateFieldMatrixAlgHomEq4

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

open AuxNs897 (aux_decl_323)

private theorem aux_sym_299 {F : Type} [Field F] {x y q ε σ l g : F} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ 0) (hy : y ≠ 0) (hq : q ≠ 0)
    (e : q = x + ε * y) : σ * (l + g / (x * y)) + σ * ε * -g / (y * (y + ε * x)) * 1 = σ * l + σ * ε * g / (x * q) * 1 := by
  rw [show y + ε * x = ε * q by rcases hε with rfl | rfl <;> rw [e] <;> ring]
  rcases hε with rfl | rfl <;> field_simp <;> rw [e] <;> ring

theorem aux_sym_3277 : AuxNs3760 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G k hF hR
  have hM := hP.model.pre
  have hC := o.k.aux_sym_5632
  have aux_sym_10060 := (o.aux_sym_3262.aux_sym_10060 L Ω F t hB E.X b S M hM).1
  have aux_sym_6713 : ∀ β, M.gen E.X β ≠ 0 := fun β => by simpa using aux_sym_10060.1.ne β
  have x0 := AuxNs163.aux_ne_zero_lem_559 (P := P) hM
  obtain ⟨J, aux_sym_7167, aux_sym_4350⟩ := AuxNs163.aux_sym_352 (P := P) o hB hM (fun β => G β / M.gen E.X β) k fun ε hε => by
    obtain ⟨g1, g2⟩ := hR.2.2 ε hε (aux_decl_323 M P ε) fun _ => rfl
    obtain ⟨m1, -, aux_sym_1112⟩ := ((o.aux_sym_3262.mul L Ω F t hB E.X b S M hM).2 _ g1).2.1 _ aux_sym_10060.1
    rw [show (fun β => G β / M.gen E.X β * aux_decl_323 M P ε β ^ k β) =
      (fun β => G β * aux_decl_323 M P ε β ^ k β) * (M.gen E.X)⁻¹ from funext fun β => by simp [div_eq_mul_inv, mul_right_comm]]
    refine ⟨m1, fun i => ?_⟩
    have := (o.twist L Ω F t hB hg E.X b S M hP.model P hP).1 i
    have := (aux_sym_1112 i).2.1
    have := (aux_sym_10060.2.2 i).1
    have := g2 i
    omega
  have key : ∀ σ ∈ J, ∃ W : Fin ρ → F, ∀ β V, aux_sym_6738 M P β V → (W, σ) - σ • (lam β, 1) ∈ aux_sym_251 V (G β * aux_sym_4166 M P β ^ k β)
      (insert ((aux_sym_4166 M P β ^ 2)⁻¹ • up F (aux_sym_68 P io (1 : Fin ρ → Ω) β)) (aux_sym_241 F (1 : Fin ρ → Ω))) := fun σ hσ => by
    obtain ⟨ε, hε, hs⟩ := aux_sym_7167 σ hσ
    have aux_sym_10744 := AuxNs163.aux_eq_lem_1505 hM hP.sub hε
    have q0 : ∀ β, aux_decl_323 M P ε β ≠ 0 := fun β h => by simpa [h] using aux_sym_10744 β
    have ite : ∀ β j, algebraMap Ω F (aux_sym_68 P io 1 β j) = if (β ∈ P ∨ S.aux_sym_2786 β ∈ P) ∧ j = io β then 1 else 0 := fun β j => by
      by_cases h : β ∈ P ∨ S.aux_sym_2786 β ∈ P <;> by_cases h' : j = io β <;> simp [aux_sym_68, h, h']
    choose W hW using fun j => AuxNs163.aux_sym_2895 o hB hM hP.sub hR hε (fun β => σ * lam β j +
      σ * ε * M.gen E.X β / (aux_sym_4166 M P β * aux_decl_323 M P ε β) * algebraMap Ω F (aux_sym_68 P io 1 β j)) (σ * f j) (fun β => by
        rw [hF.aux_sym_1727, ite, ite, hA.aux_sym_2786]
        simp only [AuxNs58.iff_of_finset_lem]
        split_ifs with h
        · have a1 := x0 β
          have a2 := x0 (S.aux_sym_2786 β)
          have a3 := q0 β
          rw [(o.k.loc.fld_450 L Ω F t hB E.X b S M hM β (AuxNs58.mem_of_finset_lem_90 hP.sub h.1)).1]
          simp only [aux_sym_4166, aux_decl_323, S.aux_sym_5386, h.1, h.1.symm, if_true] at a1 a2 a3 ⊢
          exact aux_sym_299 hε a1 a2 a3 rfl
        · simp) (fun β => by
        have a1 := (hs β).2.1
        have a2 := aux_sym_6713 β
        have a3 := hR.1.ne β
        have aux_sym_6438 := q0 β
        have e : σ * lam β j + σ * ε * M.gen E.X β / (aux_sym_4166 M P β * aux_decl_323 M P ε β) * algebraMap Ω F (aux_sym_68 P io 1 β j) -
            σ * f j = G β * (aux_decl_323 M P ε β ^ k β * (σ / (G β / M.gen E.X β * aux_decl_323 M P ε β ^ k β) *
              ((lam β j - f j) / M.gen E.X β + ε / (aux_sym_4166 M P β * aux_decl_323 M P ε β) * algebraMap Ω F (aux_sym_68 P io 1 β j)))) := by
          field_simp
          ring
        rw [e, map_mul, map_mul, map_mul, map_pow, aux_sym_10744, one_pow, one_mul]
        refine mul_le_of_le_one_right' (mul_le_one' a1 ((M.v _).map_add_le (hF.aux_sym_3679 β j) ?_))
        rw [ite]
        split_ifs <;> simp [aux_sym_10744, AuxNs163.aux_eq_lem_3369 hM, AuxNs58.aux_eq_lem_5464 _ hε])
      (((S.aux_decl_114.finite_toSet.biUnion fun β _ => AuxNs163.aux_sym_889 o.k (σ * lam β j + σ * ε * M.gen E.X β /
        (aux_sym_4166 M P β * aux_decl_323 M P ε β) * algebraMap Ω F (aux_sym_68 P io 1 β j))).union ((AuxNs163.aux_sym_889 o.k σ).union
        ((AuxNs163.aux_sym_889 o.k (E.h j)).union E.X.K.hasFiniteSupport))).subset fun x hx => by
        by_cases hn : M.sp x ∈ S.aux_decl_114
        · exact .inl (Set.mem_biUnion hn hx)
        by_contra c
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Function.mem_support, ← hC.aux_sym_1768 Ω F] at c hx
        have a1 := (hC.aux_sym_1768 Ω F x _).2 (hF.reg _ x (.inl rfl) j)
        have a2 := (hC.aux_sym_1768 Ω F x _).2 (.inr (((o.k.loc.aux_sym_1281 L Ω F t hB E.X b S M hM _).1 x (.inl rfl)).trans c.2.2.2).ge)
        have a3 : E.aux_sym_260 x.R j ∈ x.R := by
          unfold Ext.aux_sym_260
          split_ifs
          exacts [x.R.zero_mem, c.2.2.1]
        have aux_sym_6438 := sub_mem a3 (mul_mem a1 a2)
        rw [div_mul_cancel₀ _ (aux_sym_6713 _), sub_sub_cancel] at aux_sym_6438
        rw [ite, if_neg fun h => hn (AuxNs58.mem_of_finset_lem_90 hP.sub h.1), mul_zero, add_zero] at hx
        exact hx (mul_mem c.2.1 aux_sym_6438))
    refine ⟨W, fun β V hV => ?_⟩
    have a0 := mul_ne_zero (hR.1.ne β) (pow_ne_zero (k β) (x0 β))
    have m1 := Submodule.sum_mem (aux_sym_251 V (G β * aux_sym_4166 M P β ^ k β) (insert ((aux_sym_4166 M P β ^ 2)⁻¹ • up F (aux_sym_68 P io (1 : Fin ρ → Ω) β))
      (aux_sym_241 F (1 : Fin ρ → Ω)))) (t := Finset.univ) fun j _ => aux_mem_lem_2274 a0 (hW j β V hV) (.inr ⟨j, rfl⟩)
    have aux_sym_1112 : σ * ε * M.gen E.X β / (aux_sym_4166 M P β * aux_decl_323 M P ε β) * aux_sym_4166 M P β ^ 2 / (G β * aux_sym_4166 M P β ^ k β) ∈ V := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (hR.2.1 β)
      have := mul_mem (mul_mem (hV.1 _ (hs β)) (hV.1 _ (AuxNs58.aux_mem_lem_1073 M β hε))) (pow_mem (AuxNs163.aux_mem_lem_618 hM hε hV) n)
      have a1 := x0 β
      have a2 := aux_sym_6713 β
      have a3 := hR.1.ne β
      have aux_sym_6438 := q0 β
      convert this using 1
      simp only [hn, div_pow]
      field_simp
      ring
    convert add_mem m1 (aux_mem_lem_2274 a0 aux_sym_1112 (Set.mem_insert _ _)) using 1
    rw [smul_smul, mul_inv_cancel_right₀ (pow_ne_zero _ (x0 β))]
    ext j
    · simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, apply_ite (algebraMap Ω F)]
      ring
    · simp [up, Prod.snd_sum]
  choose! W hW using key
  refine ⟨J.image fun σ => (W σ, σ), fun β V hV => ⟨?_, fun g hg => ?_⟩⟩
  · rw [Finset.sup_image, ← div_mul_eq_mul_div, ← aux_sym_4350 β V hV]
    rfl
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hg
    exact hW σ hσ β V hV

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
