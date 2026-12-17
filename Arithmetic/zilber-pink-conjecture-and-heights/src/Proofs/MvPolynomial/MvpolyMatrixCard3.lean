import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix30
import Proofs.MvPolynomial.MvpolyMatrixComplexLe10
import Proofs.MvPolynomial.MvpolyMatrixSubmodule63
import Proofs.Matrix.MatrixSubmoduleComplexLe
import Proofs.MvPolynomial.MvpolyPolyMatrixLe13
import Proofs.General.AuxLemmas1515
import Proofs.Matrix.MatrixComplexFinset9
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix68

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs6561
open Matrix aux_sym_6671 AuxNs1671 Set MvPolynomial
open AuxNs1671.AuxNs6218 (aux_sym_7570 aux_sym_5787 aux_sym_179 aux_sym_1043 aux_sym_2838 AuxStruct232)
open aux_sym_2832.aux_sym_220 (aux_sym_840 aux_lem_28813 aux_lem_6636 ne_zero_of_complex_lem_74)
open aux_sym_3620 (AuxNs6792 AuxNs781 E aux_le_lem_6896)
open AuxNs893.A (aux_sym_1960 aux_sym_3433 aux_sym_2730)
open aux_sym_9078.F (aux_sym_4243)
open aux_sym_4729.K (aux_sym_6872 aux_sym_5 aux_sym_2733)

theorem aux_lem_27385 {n δ δ' : ℕ} {D : aux_sym_2482 n} {μ₀ Γ V} (h : AuxNs200 D μ₀ Γ δ V) (l : δ ≤ δ') : AuxNs200 D μ₀ Γ δ' V := h.imp fun _ u =>
  ⟨fun _ v => let ⟨k, a, s, f, b, c⟩ := u.1 v
    ⟨k, a.trans l, s, f, fun χ w => ⟨fun i => ⟨((b χ w).1 i).1.trans l, ((b χ w).1 i).2.trans l⟩, (b χ w).2⟩, c⟩, u.2⟩

theorem aux_lem_7432 (a : AuxStruct182) (x : AuxStruct44) (fx : aux_sym_3620.aux_sym_4831) (aux_sym_3836 : aux_sym_10665.AuxNs317.auxDef_7998) (l1 : finrankDef_40) (h_step_21256 : AuxNs3028) (aux_sym_10224 : complexDef_563) (aux_sym_8351 : auxDef_3621)
    (fa : ∀ S, aux_sym_6671.auxDef_37 S → AuxNs5269.aux_sym_4146 9 S) (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) (li : aux_sym_4729.B.aux_sym_556) (aux_sym_10448 : aux_sym_4729.AuxNs4685.auxDef_5249)
    (fst : AuxNs399.auxDef_1705) (sr : AuxNs399.aux_sym_1409) (aux_sym_9226 : AuxNs399.mvpolyComplexEvalDef) (aux_sym_5037 : AuxNs399.AuxNs5946) (sep : AuxNs399.auxDef_13919) : auxDef_7821 := by
  rintro F S aux_sym_3843 ⟨-, dg⟩ n D μ₀ p g r B 𝔲 e R M Γ aux_sym_3644 lv aux_sym_6506 gp δ
  have G := aux_sym_3843.aux_sym_8744.toAuxStruct114
  have h_step_33566 : 65536 ≤ R := aux_sym_3644.2.2.1.1.1
  have aux_sym_9946 := AuxNs5269.aux_sym_162 lv
  have aux_sym_2344 : AuxNs893.AuxNs34 7 g M := lv.mono (by norm_num) le_rfl
  have aux_sym_10261 := ((S.C B.D).base M lv.1 aux_sym_9946).1
  have lm := aux_sym_10224 g M aux_sym_2344 r B _ _ _ aux_sym_10261
  obtain ⟨s0, mp, -⟩ := aux_sym_8351 n D μ₀ p g r B 𝔲 e M _ _ Γ lm gp
  obtain ⟨⟨-, -, ⟨c₁, h_step_4764, go⟩, -⟩, ⟨𝒯, aux_sym_5355⟩, par, -⟩ := lm
  obtain ⟨aux_sym_10648, ⟨k, kl, bs⟩, -⟩ := aux_sym_3843.nm.nm B.D M R aux_sym_3644.2.2.1.1 ⟨lv.1, aux_sym_9946, aux_sym_6506⟩
  have r1 := (aux_lt_lem_777 G R).le
  have r2 := aux_le_lem_6896 1 (F R)
  have aux_sym_8806 : AuxNs893.aux_sym_9622 g r M (F R) := ⟨(aux_sym_3620.aux_le_lem_7464 95 aux_sym_6506).trans (aux_le_lem_461 G (m := 0) h_step_33566 le_rfl), aux_sym_3644.2.1.trans r1⟩
  obtain ⟨a₁, al, fs⟩ := fst g M r _ lv aux_sym_8806
  have aux_sym_1252 : E 3 R ≤ E 1 (F R) := (aux_le_lem_461 G (m := 0) h_step_33566 le_rfl).trans r2
  have aux_sym_3549 : Fintype.card (aux_sym_2832.aux_sym_3063 g r M) ≤ E 1 (F R) := (AuxNs893.aux_sym_220.aux_le_lem_4261 (δ := 0) (h_step_33566.trans r1) (Nat.le_of_add_right_le aux_sym_8806.2)
    (Nat.le_of_add_left_le aux_sym_8806.2) (aux_sym_6506.trans r1) (Nat.zero_le _) (AuxNs893.aux_sym_220.card_lem_145 g r M)).1
  have aux_sym_3409 : aux_sym_4729.aux_sym_6058 (δ + R) := le_add_left h_step_33566
  have n1 : aux_sym_2733 (aux_sym_6872 G aux_sym_3409) (F R) 1 := ⟨G.mono le_add_self⟩
  have aux_sym_6544 : aux_sym_2733 (aux_sym_6872 G aux_sym_3409) (E 1 (F R)) 2 := ⟨aux_le_lem_461 G (m := 1) (h_step_33566.trans r1) n1.le⟩
  generalize E 1 (F R) = b at r2 al fs aux_sym_1252 aux_sym_3549 aux_sym_6544
  have aux_sym_1749 : 65536 ≤ b := h_step_33566.trans (r1.trans r2)
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := sr n D μ₀ p g r B 𝔲 e R aux_sym_3644
  have aux_sym_6682 : AuxNs399.aux_sym_4890 e b := ⟨t1.trans aux_sym_1252, t2.trans aux_sym_1252, fun i u v => aux_sym_4729.B.aux_lem_31587 (aux_sym_9222 i u v) aux_sym_1252, fun t u A aux_sym_2105 h i =>
    (aux_sym_8421 t u A aux_sym_2105 h i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_1252) aux_sym_2105)⟩
  have sc := aux_decl_349 (b := b) x aux_sym_3836 lv.1 aux_sym_9946 (by omega) bs
  have lw : AuxNs399.Lw e M (B.D.aux_sym_5807 M) Γ := fun γ u => ⟨gp.1.1 γ u, gp.2.1 γ u⟩
  replace aux_sym_9226 := aux_sym_9226 n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ aux_sym_1749 al (by omega) (kl.trans r2) aux_sym_6682 fs sc lw δ
  replace aux_sym_5037 := aux_sym_5037 n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ aux_sym_1749 al (by omega) (kl.trans r2) aux_sym_6682 fs sc lw
    (fun μ u μ' v => (mp.sep μ u μ' v).1) δ
  have : aux_sym_2733 (aux_sym_6872 G aux_sym_3409) δ 0 := ⟨le_self_add⟩
  have aux_sym_1186 : ∀ j ≤ 999, E j (δ + b) ≤ (aux_sym_6872 G aux_sym_3409).aux_sym_326 4 := fun j l => aux_le_lem_461 G (m := 3) (le_add_left aux_sym_1749) (aux_sym_5 (aux_sym_6872 G aux_sym_3409) _ 3) l
  refine ⟨fun V v => ?_, ?_⟩
  swap
  · rintro _ ⟨𝒢, h, rfl⟩
    refine aux_lem_27385 (δ := E 2 (δ + b)) (aux_lem_6636 (X := AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) (𝓕 := complexFinsetSumDef_3 D.aux_decl_417 μ₀ Γ _) (fun _ u => u.1) fun μ u m => ?_)
      ((aux_sym_1186 2 (by norm_num)).trans ((aux_sym_6872 G aux_sym_3409).up (j := 99)))
    obtain ⟨P, i, j⟩ := not_forall₂.1 fun v => m ⟨u, mp.mem u, v⟩
    exact (ne_zero_of_complex_lem_74 (X := AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) (𝓕 := complexFinsetSumDef_3 D.aux_decl_417 μ₀ Γ _) (aux_sym_9226 P (h P i)) u fun v => j v.2).imp fun f v =>
      ⟨v.1, fun q w => v.2.1 q ⟨w.1, w.2.2 P i⟩, v.2.2⟩
  obtain ⟨⟨h_step_43110, hM⟩, -⟩ := a.b.aux_sym_4840 g r M _ _ go
  obtain ⟨𝒟, q, d1, d2⟩ := AuxNs893.aux_sym_220.aux_lem_26175 a.l.fld_1691 (a.b.aux_sym_9596 g r M _ _ go) hM
  obtain ⟨f⟩ := fa S aux_sym_3843.aux_sym_6827 g M lv ⟨r, ⊥, 𝒟, B⟩
  obtain ⟨g1, g2⟩ := dg g M aux_sym_2344 _ f b ⟨⟨⟨aux_sym_8806.1.trans r2, aux_sym_8806.2.trans r2⟩, ((Fintype.card_fin _).symm.trans (Fintype.card_congr q)).trans_le aux_sym_3549,
    fun i => (d1 i).trans_le (by omega), bot_le⟩, AuxNs5875.aux_lem_4814 aux_sym_3644.2.2.1 (r1.trans r2)⟩
  have hq : ∀ z i, f.aux_sym_251.θ z i = aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M) z (q.prodCongr (Equiv.refl _) i) := fun z i => congrArg (· * _) (d2 z.1 i.1)
  have deg : ∀ Z N, aux_sym_1043 M ⊥ Z → AuxStruct232 M Z N → AuxNs893.AuxNs6861 (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M)) (aux_sym_9078.F.dim (B.X r)
      (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M))) Z) ((N + 2) ^ F b) Z := fun Z N u v => by
    have := aux_sym_2832.aux_sym_604.of_complex_lem_849 _ hq ((g2 N).2 Z u v)
    rwa [show f.aux_sym_251.aux_sym_3558 Z = _ from congrArg (aux_sym_9078.F.dim (B.X r) · Z) (aux_sym_2832.aux_sym_604.aux_eq_lem_2414 _ hq univ)] at this
  obtain ⟨ad, -, w⟩ := (h_step_21256 n D μ₀ p g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (aux_sym_8303.aux_sym_5862.ge (mem_connectedComponentIn p))
  rw [aux_sym_8303.aux_sym_5862] at w
  have no := (((l1 g r B).2 _ _).1 ad).1
  have aux_sym_4639 := aux_sym_3644.2.2.1.2.2.1
  obtain ⟨c, cl, hc⟩ := aux_sym_10448 B.E R h_step_33566 ⟨aux_sym_4639.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (aux_sym_4639.2.1.2 i j k))⟩
  obtain ⟨N, aux_sym_10678, N2⟩ := (hc _ _ (aux_sym_4762 a aux_sym_1298 li aux_sym_3644)).1 _ no.2
  have : aux_sym_2733 (aux_sym_6872 G aux_sym_3409) R 0 := ⟨le_add_self⟩
  have : aux_sym_2733 (aux_sym_6872 G aux_sym_3409) (E 4 R) 1 := ⟨aux_le_lem_461 G (m := 0) h_step_33566 le_add_self⟩
  have : aux_sym_2733 (aux_sym_6872 G aux_sym_3409) c 4 := ⟨cl.trans ((aux_sym_4729.K.aux_sym_4136 G (n := 4) (by norm_num) R).trans (G.mono.iterate 4 le_add_self))⟩
  have : aux_sym_2733 (aux_sym_6872 G aux_sym_3409) (F b) 3 := ⟨aux_le_lem_9924 G (m := 2) aux_sym_6544.le⟩
  have : aux_sym_2733 (aux_sym_6872 G aux_sym_3409) (Fintype.card (aux_sym_2832.aux_sym_3063 g r M)) 2 := ⟨aux_sym_3549.trans aux_sym_6544.le⟩
  have : aux_sym_2733 (aux_sym_6872 G aux_sym_3409) ((S.C B.D).r M) 1 := ⟨aux_sym_10648.trans n1.le⟩
  have : aux_sym_2733 (aux_sym_6872 G aux_sym_3409) (aux_sym_2730 (Fintype.card (aux_sym_2832.aux_sym_3063 g r M × Fin ((S.C B.D).r M)))) 8 := ⟨by rw [aux_sym_2730]; exact aux_sym_5 _ _ _⟩
  have aux_sym_8799 : aux_sym_1043 M ⊥ (AuxNs6218.aux_sym_1032 M (aux_sym_179 (e.aux_sym_6587 ⊤) (e.σ μ₀))) := ⟨_, _, ad, aux_sym_8303.aux_le_lem_1857 _, rfl⟩
  have aux_sym_5654 := s0.1 _ aux_sym_8799
  have aux_sym_3954 := aux_sym_3433 (aux_sym_1960 fx aux_sym_5355 aux_sym_5654 (aux_sym_5 (aux_sym_6872 G aux_sym_3409) _ 9) (AuxNs893.A.AuxNs6861.mono (deg _ ((aux_sym_6872 G aux_sym_3409).aux_sym_326 6) aux_sym_8799
    ⟨_, _, ad, ⟨aux_lem_6211 aux_sym_1298 aux_sym_3644 (aux_sym_5 _ _ _), N, aux_sym_10678.trans (aux_sym_5 _ _ _), N2⟩, rfl⟩) (aux_sym_5 _ _ _))) (aux_sym_5 (aux_sym_6872 G aux_sym_3409) _ 11)
  have pr : ∀ Y ⊆ aux_sym_179 (e.aux_sym_6587 ⊤) (e.σ μ₀), ∀ z ∈ AuxNs6218.aux_sym_1032 M Y, ∃ y ∈ Y, aux_sym_9078.aux_sym_5591 (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M) y)
      (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M) z) ∧ z ∈ AuxNs6218.aux_sym_1032 M {y} := fun Y s z u => by
    obtain ⟨y, i, -, j⟩ := AuxNs1671.aux_mem_lem_1600 a (fun _ m => aux_sym_840 aux_sym_5654.1 (AuxNs1671.aux_mem_lem_2483 (s m))) u
    exact ⟨y, i, (par _ (aux_sym_840 aux_sym_5654.1 (AuxNs1671.aux_mem_lem_2483 (s i))) _ (aux_sym_840 aux_sym_5654.1 (AuxNs1671.aux_subset_lem_64 s u))).2 j, j⟩
  have fb := aux_sym_347 fx aux_sym_5355 (s0.1 _ f.spec.top) (aux_sym_5 (aux_sym_6872 G aux_sym_3409) _ 9) (AuxNs893.A.AuxNs6861.mono (deg _ _ f.spec.top g1) (aux_sym_5 _ _ _)) aux_sym_3954 (aux_sym_5 _ _ _) (aux_sym_5 _ _ _)
    (fun _ => AuxNs1671.aux_mem_lem_2483) fun z u => (pr _ subset_rfl z u).imp fun _ v => ⟨v.1, v.2.1⟩
  have aux_sym_10892 : V ⊆ AuxNs1671.aux_sym_94 D μ₀ := aux_sym_840 (aux_sym_8303.aux_sym_7613 (D := D.aux_decl_417) v)
  have sV : e.σ '' V ⊆ aux_sym_179 (e.aux_sym_6587 ⊤) (e.σ μ₀) := (image_mono aux_sym_10892).trans w.ge
  refine aux_lem_14664 ((AuxNs1671.aux_subset_lem_64 sV).trans (aux_sym_840 aux_sym_5654.1)) fun z u m => ?_
  by_cases o : z ∈ AuxNs6218.aux_sym_1032 M (aux_sym_179 (e.aux_sym_6587 ⊤) (e.σ μ₀))
  · obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := pr _ subset_rfl z o
    obtain ⟨μ, i, rfl⟩ := w.le aux_sym_2778
    obtain ⟨φ, f1, f2, aux_sym_2616⟩ := ne_zero_of_complex_lem_74 (X := AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) (𝓕 := complexFinsetSumDef_3 D.aux_decl_417 μ₀ Γ δ) v i fun j =>
      m (AuxNs1671.aux_subset_lem_64 (singleton_subset_iff.2 (mem_image_of_mem _ j)) h_step_28263)
    obtain ⟨j, t, aux_sym_3336, aux_sym_6436, aux_sym_5420, hb, t0, aux_sym_3795⟩ := aux_sym_5037 φ f1 μ i aux_sym_2616
    rw [← w] at aux_sym_5420 hb
    obtain ⟨P, ⟨⟨d, dl, hd⟩, p1⟩, p2, aux_sym_838⟩ := sep g r M B _ _ _ _ _ _ _ _ _ j t lv.1 aux_sym_9946 go aux_sym_10261 aux_sym_5355 no aux_sym_5654 fb aux_sym_3336 aux_sym_5420 hb _ aux_sym_2778 t0
    have : aux_sym_2733 (aux_sym_6872 G aux_sym_3409) j 4 := ⟨aux_sym_6436.trans (aux_sym_1186 1 (by norm_num))⟩
    refine ⟨P, ⟨⟨d, dl.trans (aux_sym_5 (aux_sym_6872 G aux_sym_3409) _ 99), hd⟩, p1⟩, mt (aux_lem_28813 ⟨d, P, hd, p1, rfl⟩ y2).1 p2, fun z' u' => ?_⟩
    obtain ⟨_, ⟨μ', i', rfl⟩, aux_sym_9215, -⟩ := pr _ sV z' u'
    exact (aux_lem_28813 ⟨d, P, hd, p1, rfl⟩ aux_sym_9215).2 (aux_sym_838 _ (sV (mem_image_of_mem _ i')) (aux_sym_3795 μ' (aux_sym_10892 i') (f2 μ' i')))
  · obtain ⟨𝒢, h, h'⟩ := aux_sym_3433 aux_sym_3954 ((aux_sym_6872 G aux_sym_3409).up (j := 99))
    obtain ⟨P, i, j⟩ := not_forall₂.1 fun v => o (h'.ge ⟨u, v⟩)
    exact ⟨P, h P i, j, fun z' u' => (h'.le (AuxNs1671.aux_subset_lem_64 sV u')).2 P i⟩
end AuxNs5875.AuxNs6561
