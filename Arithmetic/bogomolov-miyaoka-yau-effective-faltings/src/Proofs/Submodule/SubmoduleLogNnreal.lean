import Proofs.LinearMap.LinearMapRingHomNnreal
import Proofs.Finrank.FinrankNnrealFinsetEq
import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical NNReal

theorem aux_lem_27957 : auxDef_5650 := by
  intro cl aux_sym_2765 aux_sym_6762 co lo aux_sym_6364 kl aux_sym_1168 rc aux_sym_3555 aux_sym_8801 aux_sym_3428 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a₀ hd ha₀
  obtain ⟨θ, hθ⟩ := kl Ω F X
  obtain ⟨-, -, -, -, -, -, par, -, -, mk⟩ := aux_sym_1168 L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, -⟩ := mk ∅
  obtain ⟨a, N, hI⟩ := aux_sym_3428 L Ω F t ht hg X b S M hM d D hd hD
  have le := fun i => hM.aux_sym_1508 i a (fun c => by rw [hI.lift c, hM.ext]; exact hI.log c) (hI.size i)
  have aux_sym_3679 : ∀ q ∈ X.R 2 0, aux_sym_5384 X 2 b.1 q ≤ 1 → aux_sym_7087 b.1 (aux_sym_1211 X a₀ q) (∑ x ∈ D, (M.sp x).2.aux_decl_4
      (auxDef_12100 M (M.sp x)) (-1) (M.aux_sym_8801 X 2 q _ / (S.X _).D (auxDef_12100 M (M.sp x)) ^ (2 : ℤ) * M.red _ (a (aux_sym_5619 M x)))) := by
    intro q hq h1
    rw [hθ d a₀ ha₀ ⟨q, hq⟩, ← hθ d a hI.lift, aux_sym_6364 Ω F X d a D _ N hI.lift hI.aux_sym_889 q hq]
    refine sum_mem_of_finset_lem_57 _ fun x hx => ?_
    obtain ⟨-, c2, aux_sym_10146, -, aux_sym_4544, -⟩ := rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)
    have aux_sym_6589 := (aux_lem_17857 hM aux_sym_6762 ht hg (by omega) hq 1).1 h1 (M.sp x).1
    have v1 := (par (M.sp x) 2 q).1.trans_le aux_sym_6589
    rw [← (par _ 2 q).2 aux_sym_6589, ← hM.aux_sym_6601 _ _ _ v1 ((le _ _).trans aux_sym_10146.le), c2, ← zpow_ofNat]
    refine aux_sym_4544 _ (hM.toAuxStruct159.aux_le_lem_6363 v1 ((le _ _).trans aux_sym_10146.le)) (fun y hy e => ?_) _
    have r1 := ((co Ω F X y _ ((aux_sym_2765.coord L Ω F t ht X b S M hM.pre (M.sp x)).1 y (Or.inl e)).2).2.2.2.2.2.2.2.2.1
      2 0 q).1 (by simpa using (aux_iff_lem_444 cl).1 hq y)
    have r2 := (((lo Ω F X d a hI.lift).2 y _ (y.aux_eq_lem_12895 cl.fld_1474)).2.1
      (hI.aux_sym_889.2 y fun h => hy (hD.1 h hx e)) (aux_sym_5619 M x)).1
      (y.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120 ((hM.par _).1.1 y (Or.inl e)) (y.aux_sym_1816 cl.fld_124 _))
    simpa using y.aux_sym_1014 cl.aux_sym_7194 r1 r2
  intro q hq
  refine ⟨?_, fun hf hS h1 => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.aux_sym_4658 X 2 i q
    obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ (2 : ℤ))
    have e : aux_sym_5384 X 2 b.1 q = b.1 c := by rw [(aux_sym_6762 L Ω F t ht hg X b S M hM).2.2.2.1 2 (by omega) q hq, hi, ← hc]; rfl
    by_cases c0 : c = 0
    · obtain rfl : q = 0 := by simpa [c0, (aux_sym_2765.vertex L Ω F t ht X b S M hM.pre i).2.2] using hc
      rw [show aux_sym_1211 X a₀ 0 = _ from hθ d a₀ ha₀ 0]
      simp
    have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
    have := (aux_sym_3679 _ (Submodule.smul_mem _ c⁻¹ hq) ((aux_lem_17857 hM aux_sym_6762 ht hg (by omega) (Submodule.smul_mem _ _ hq) 1).2
      fun i => by
        rw [aux_eq_lem_3380 hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
        exact (aux_lem_17857 hM aux_sym_6762 ht hg (by omega) hq _).1 e.le i)).le
    have e2 := hθ d a₀ ha₀ (c⁻¹ • ⟨q, hq⟩)
    rw [Submodule.coe_smul, map_smul, ← hθ d a₀ ha₀, smul_eq_mul] at e2
    rwa [e2, map_mul, map_inv₀, inv_mul_le_iff₀ cp, mul_one, ← e] at this
  · have sp := (aux_sym_8801 L Ω F t ht hg X b S M hM d a D N hI hf).1
    have sec := (((aux_sym_2765.skel L S).2.2.2.2.2.1 2 0 _ (by simp)).1 (aux_eq_zero_lem_553 M ▸
      ((aux_sym_6762 L Ω F t ht hg X b S M hM).2.2.2.2 2 0 (by simp)).1 q hq ((aux_lem_17857 hM aux_sym_6762 ht hg (by omega) hq 1).1 h1))).1
    choose T T1 aux_sym_1183 using fun i => cl.fld_1305 L _ (S.X i) (M.aux_sym_8801 X 2 q i * derivationDef_133 M a i)
    have := aux_sym_3679 q hq h1
    rw [Finset.sum_congr rfl (g := fun x => (S.X _).aux_sym_81 (M.sp x).2 (M.aux_sym_8801 X 2 q _ * derivationDef_133 M a _)),
      ← Finset.sum_image (f := fun β : S.aux_sym_10325 => (S.X _).aux_sym_81 β.2 (M.aux_sym_8801 X 2 q _ * derivationDef_133 M a _)) hD.1,
      Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.sigma T)),
      ← Finset.sum_subset Finset.subset_union_right, Finset.sum_sigma] at this
    · simpa [aux_sym_1183, aux_sym_7087] using this
    · exact fun β _ h => T1 _ _ (by simpa using h)
    · intro β _ h
      have h2 := (sp β).2
      have h3 := (aux_iff_lem_444 cl).1 (sec β.1) β.2
      rw [if_neg h, if_neg (by simp [hS]), ← aux_iff_lem_778 co (sp β).1] at h2
      refine cl.fld_2770 L _ _ _ _ (β.2.aux_lem_27824 (le_of_eq ?_) (β.2.aux_sym_1014 cl.aux_sym_7194 h3 h2))
      simp [(aux_sym_2765.skel L S).2.1, hS]
      ring
    · intro x hx
      obtain ⟨-, -, aux_sym_10146, aux_sym_10046, -⟩ := rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)
      have z0 := (S.X _).aux_ne_zero_lem_598 cl.fld_124 cl.aux_sym_4124 cl.fld_949 _ (sp (M.sp x)).1
      rw [(aux_sym_3555 L Ω F t ht hg X b S M hM d a _ hd hf hI.lift (hI.size _)).1 _ aux_sym_10146.le, aux_sym_10046,
        (co L _ (S.X _) _ _ (sp (M.sp x)).1).2.2.2.2.2.2.2.2.2, zpow_ofNat]
      congr 1
      field_simp

end aux_sym_5167.AuxNs6291.AuxNs253
