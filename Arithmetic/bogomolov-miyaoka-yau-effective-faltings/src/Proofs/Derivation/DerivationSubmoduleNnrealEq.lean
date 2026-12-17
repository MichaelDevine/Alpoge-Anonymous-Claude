import Proofs.Finrank.FinrankNnrealFinsetEq

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical NNReal

theorem DerivationSubmoduleNs2.aux_eq_lem_13925 (cl : AuxNs2638) (co : algHomDef_52) (la : derivationDef_52) (lo : derivationDef_15) {k F : Type} [Field k]
    [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F) {P : aux_sym_9762 k F} {z z' f : F} (hz : P.aux_sym_61 z = 1)
    (hz' : P.aux_sym_61 z' = 1) (hf : P.aux_decl_218 1 (f * X.D z)) : P.val (f * X.D z' / z') = P.aux_decl_4 z 1 (f * X.D z) := by
  have z0 : z ≠ 0 := fun h => by simp [h, P.aux_sym_210] at hz
  have h_step_49841 : z' ≠ 0 := fun h => by simp [h, P.aux_sym_210] at hz'
  obtain ⟨u, rfl⟩ : ∃ u, z' = z * u := ⟨z⁻¹ * z', by field_simp⟩
  have u0 : u ≠ 0 := right_ne_zero_of_mul h_step_49841
  have hu : P.aux_sym_61 u = 0 := by
    have := cl.aux_sym_7194 k F P z u z0 u0
    omega
  have h1 := (((lo k F X 0 _ ((la k F X).2.1 f).1).2 P z hz).1 0 (by simpa using hf) 1 _
    (P.alg_hom_lem_99 cl (Or.inr hu.ge))).1
  have h2 : P.aux_decl_218 1 (f * X.D u * u⁻¹) := by simpa using P.aux_sym_1014 cl.aux_sym_7194 h1 (P.aux_lem_32867 cl u0 hu)
  have h3 : P.aux_decl_218 0 (z ^ (-1 : ℤ) * (f * X.D z)) := by
    simpa using P.aux_sym_1014 cl.aux_sym_7194 (n := -1) (a := z⁻¹) (Or.inr (by rw [P.aux_eq_lem_15486 cl.aux_sym_7194 z0, hz])) hf
  have h4 : f * X.D (z * u) / (z * u) = z ^ (-1 : ℤ) * (f * X.D z) + f * X.D u * u⁻¹ := by
    simp only [Derivation.leibniz, smul_eq_mul, zpow_neg_one]
    field_simp
    ring
  rw [h4, P.aux_lem_530 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926 h3 (P.aux_lem_27824 zero_le_one h2),
    (P.aux_iff_lem_8 cl (P.aux_lem_27824 zero_le_one h2)).2 h2, add_zero, (co k F X P z hz).2.2.2.2.2.2.1 _ h3,
    (co k F X P z hz).2.2.1]
  rfl

theorem aux_lem_9028 : auxDef_3229 := by
  intro cl aux_sym_2765 aux_sym_6762 rr co la lo _ rc L Ω F _ _ _ _ _ _ t ht hg X b S M hM D hD
  refine ⟨2 + ∑ i, 2 * (S.d i).natAbs, fun N hN f hf hr => ?_⟩
  have hz : ∀ x ∈ D, x.aux_sym_61 (aux_sym_5619 M x) = 1 := fun x hx => (rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)).1
  have hE : ∀ x, (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) x ≠ 0 → M.sp x ∉ S.aux_decl_114 := fun x hx => by
    rw [finsupp_sum_eq_of_finset_lem] at hx
    exact hD.2.1 x (by by_contra h; exact hx (if_neg h))
  have h3 : ∀ i, 0 < (-1 - 1) * S.d i + (M.push (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) i).aux_sym_377 := fun i => by
    obtain ⟨x, hx, hi⟩ := hD.2.2 i
    have e1 := Finset.single_le_sum (f := fun x => if (M.sp x).1 = i then (N : ℤ) - 1 else 0)
      (fun _ _ => by split_ifs <;> omega) hx
    have e2 := Finset.single_le_sum (f := fun i => 2 * (S.d i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [sum_eq_lem_108, finsupp_sum_eq_of_finset_lem_7 D _ fun x => (M.sp x).1 = i]
    simp only [if_pos hi] at e1
    omega
  have h4 := Finset.sum_pos (fun i _ => h3 i) (Finset.univ_nonempty_iff.2 S.pos)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_eq_lem_840, aux_sym_2765.degree L Ω F t ht X b S M hM.pre] at h4
  obtain ⟨w, hw, aux_sym_6589, hrf⟩ := (aux_decl_159 cl aux_sym_2765 aux_sym_6762 rr ht hg hM (-1) _ ∅ hE (by simp) (by simp) (fun i _ => h3 i) h4).2 f
    (Submodule.subset_span ⟨fun i => (aux_iff_lem_444 cl).2 fun P => by
      have h := (aux_iff_lem_778 co (hf ⟨i, P⟩).1 _ _).2 (hf ⟨i, P⟩).2
      refine P.aux_lem_27824 (le_of_eq ?_) h
      rw [Finsupp.add_apply, finsupp_sum_eq_of_finset_lem_8 M hD.1 _ ⟨i, P⟩, Finsupp.smul_apply, (aux_sym_2765.skel L S).2.1]
      split_ifs with c1 c2 c2
      · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 c2
        exact absurd c1 (e ▸ hD.2.1 x hx)
      all_goals simp, fun β hβ => by
      have key : ∀ γ ∈ S.aux_decl_114, γ.2.val (f γ.1 * S.gen γ ^ (-1 : ℤ)) = aux_sym_10202 S f (auxDef_12100 M) γ := fun γ hγ => by
        have h := (hf γ).2
        rw [if_neg fun c => by
          obtain ⟨x, hx, e⟩ := Finset.mem_image.1 c
          exact hD.2.1 x hx (e ▸ hγ), if_pos hγ] at h
        rw [AuxNs5357.gen, if_pos hγ, zpow_neg_one, inv_div, ← mul_div_assoc]
        exact DerivationSubmoduleNs2.aux_eq_lem_13925 cl co la lo _ (hf γ).1 (γ.2.aux_eq_lem_12895 cl.fld_1474) h
      rw [key β hβ, key _ (S.aux_sym_1375.2 hβ), eq_neg_of_add_eq_zero_left (hr β hβ)]
      simp⟩)
  refine ⟨w, (finsupp_sum_iff_of_finset_lem cl co hz w).2 hw, fun i => by simpa [AuxStruct121.aux_sym_4658] using aux_sym_6589 i, ?_⟩
  rw [← hrf]
  funext i
  simp [derivationDef_133, AuxStruct121.aux_sym_8801]

end aux_sym_5167.AuxNs6291.AuxNs253
