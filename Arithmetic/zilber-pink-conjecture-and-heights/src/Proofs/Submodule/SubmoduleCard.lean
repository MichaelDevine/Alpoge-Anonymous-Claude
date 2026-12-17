import Proofs.MvPolynomial.MvpolyPolyMatrix213
import Proofs.MvPolynomial.MvpolyMatrixFinrank35
import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.MvPolynomial.MvpolyMatrixComplex102

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.J
open aux_sym_6671 AuxNs1671.L AuxNs6218 aux_sym_9078.F
open aux_sym_2832 (aux_decl_215 AuxNs3229)
open aux_sym_2832.N (aux_sym_4359)
open aux_sym_4729 (aux_sym_2788 aux_sym_6058)
open aux_sym_4729.K (aux_sym_6872 aux_sym_5)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {R R' : ℕ}
theorem aux_lem_7231 {K : Type} [CommRing K] {z : K} (h : aux_sym_4729.aux_sym_1701 R z) (l : R ≤ R') : aux_sym_4729.aux_sym_1701 R' z :=
  h.imp fun _ p => ⟨p.1, p.2.1.trans l, fun i => (p.2.2.1 i).trans (Int.ofNat_le.2 l), p.2.2.2⟩
theorem aux_sym_9924 {D : AuxStruct54} (h : aux_sym_2788 D R) (l : R ≤ R') : aux_sym_2788 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => aux_lem_7231 (h.2.2 j) l⟩
theorem aux_sym_3227 {D : AuxStruct54} (h : aux_sym_2788 D R) : aux_sym_4729.AuxNs4961.aux_sym_1601 D R :=
  ⟨h.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i j k))⟩
theorem aux_lem_5321 {g : ℕ} {B : AuxNs6218 g} (h : AuxNs5875.aux_sym_8460 B R) (l : R ≤ R') : AuxNs5875.aux_sym_8460 B R' :=
  ⟨aux_sym_9924 h.1 l, aux_sym_9924 h.2.1 l, aux_sym_9924 h.2.2.1 l, fun i j k => aux_lem_7231 (h.2.2.2 i j k) l⟩
theorem aux_lem_1960 {g M : ℕ} {ι : aux_sym_6119 g M} (h : AuxNs5875.aux_sym_9622 ι R) (l : R ≤ R') : AuxNs5875.aux_sym_9622 ι R' :=
  ⟨⟨⟨h.1.1.1.trans l, h.1.1.2.trans l⟩, h.1.2.1.trans l, fun i => (h.1.2.2.1 i).trans l, h.1.2.2.2.trans (Submodule.span_mono
    fun _ ⟨u, b, v, w⟩ => ⟨u, b, fun i j => (v i j).trans (Int.ofNat_le.2 l), w⟩)⟩, aux_lem_5321 h.2 l⟩
theorem aux_lem_10451 {D : AuxStruct54} {y} (h : aux_sym_4729.aux_sym_6687 D R y) (p : 0 < R) (l : R ≤ R') : aux_sym_4729.aux_sym_6687 D R' y := h.imp fun _ u =>
  ⟨fun i j => ⟨(u.1 i j).1.trans (Int.ofNat_le.2 l), (u.1 i j).2.trans (Int.ofNat_le.2 l)⟩,
    aux_sym_4729.AuxNs3530.aux_lem_9548 u.2 (one_div_le_one_div_of_le (Nat.cast_pos.2 p) (Nat.cast_le.2 l))⟩

theorem aux_lem_33208 (a : AuxStruct182) (x₀ : AuxStruct44) (y₀ : AuxStruct119) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (aux_sym_1247 : convexMvpolyDetDef) (aux_sym_2187 : complexEventuallyNhdsDef_6) (two : aux_sym_7009) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (aux_sym_1009 : aux_sym_9078.N.aux_sym_7693)
    {aux_sym_6518 : ℕ} (hκ : aux_sym_6518 ≤ 7) (aux_sym_1573 : aux_sym_2832.auxDef_13305 aux_sym_6518) (aux_sym_1403 : AuxNs5269.auxDef_4306 aux_sym_6518) (aux_sym_10135 : AuxNs5269.finrankSubfieldComplexDef aux_sym_6518) (al : AuxNs5269.auxDef_11638 aux_sym_6518) (ju : AuxNs5269.complexDistDef_17 aux_sym_6518) : AuxNs5875.auxDef_10580 := by
  rintro Φ 𝒮 aux_sym_3843 ⟨pd, aux_sym_8248, cn, aux_sym_10088⟩ g M lv ⟨r, 𝔲, D, B⟩ φ R aux_sym_8806
  have aux_sym_3262 : AuxNs893.AuxNs34 aux_sym_6518 g M := lv.mono hκ le_rfl
  have aux_sym_6523 : AuxNs893.AuxNs34 6 g M := lv.mono (by norm_num) le_rfl
  have M0 := lv.1
  have h3 : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (aux_sym_3620.aux_le_lem_6896 7 (g + 65536)))).trans lv.2
  obtain ⟨c₀, 𝒯, hg⟩ := aux_sym_1573 g M aux_sym_3262
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hg.aux_sym_5190.2.1
  have aux_sym_6198 : AuxNs5875.aux_sym_8460 B R := aux_sym_8806.2
  have aux_sym_2561 : M ≤ R := (aux_sym_3620.aux_le_lem_6896 95 M).trans aux_sym_8806.1.1.1
  have aux_sym_8744 : g + r ≤ R := aux_sym_8806.1.1.2
  obtain ⟨𝔰, s0, s1, s2, aux_sym_7098⟩ : ∃ 𝔰 : aux_sym_4729.K.Sc, R = 𝔰.aux_sym_326 0 ∧ (∀ j, Φ (𝔰.aux_sym_326 j) = 𝔰.aux_sym_326 (j + 1)) ∧ (∀ j, aux_sym_4729.A 30 (𝔰.aux_sym_326 j) ≤ 𝔰.aux_sym_326 (4 + j)) ∧
      𝔰.aux_sym_326 99 = aux_sym_4729.aux_sym_8270 Φ R := ⟨aux_sym_6872 aux_sym_3843.aux_sym_8744.toAuxStruct114 aux_sym_6198.1.1, rfl, fun j => ((aux_sym_6872 aux_sym_3843.aux_sym_8744.toAuxStruct114 aux_sym_6198.1.1).aux_decl_289 j).symm, fun j =>
    (aux_sym_4729.K.aux_sym_4136 aux_sym_3843.aux_sym_8744.toAuxStruct114 (n := 4) (by norm_num) _).trans_eq (Function.iterate_add_apply Φ 4 j R).symm, rfl⟩
  have i : ∀ {c}, c ≤ R → aux_sym_4729.K.aux_sym_2733 𝔰 c 0 := fun h => ⟨h.trans_eq s0⟩
  have up : ∀ j, R ≤ 𝔰.aux_sym_326 j := fun j => s0.trans_le (𝔰.up j.zero_le)
  obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537⟩ := And.intro (i le_rfl) (And.intro (i aux_sym_2561) (And.intro (i (le_self_add.trans aux_sym_8744))
    (And.intro (i (le_add_self.trans aux_sym_8744)) (i aux_sym_6198.1.2.1.1))))
  obtain ⟨k₀, -, bs⟩ := (aux_sym_3843.nm.nm B.D M R aux_sym_6198.1 ⟨M0, h3, aux_sym_2561⟩).bs
  have hb := ((𝒮.C B.D).base M M0 h3).1
  obtain ⟨r1, -, r2⟩ := aux_sym_3843.red B.D _ (aux_sym_9924 aux_sym_6198.1 (up 0))
  replace r2 := (r2 M M0 (aux_sym_2561.trans (up 0))).2
  rw [s1] at r1 r2
  have red : ∀ z ∈ B.X r, ∃ γ, AuxNs3229 γ ∧ ∃ δ ∈ B.D.aux_sym_5807 3, aux_sym_7489 (𝔰.aux_sym_326 20) (aux_sym_192 γ δ z) := fun z h =>
    let ⟨γ, u, v⟩ := aux_sym_2832.aux_sym_6390.aux_lem_24070 a.G.f.fld_1768 a.l.aux_sym_1008 a.l.fld_164 a.l.fld_558 aux_sym_1009 h.1
    let ⟨δ, d, w⟩ := r1 _ h.2
    ⟨γ, u, δ, d, v, aux_lem_10451 w (M0.trans_le (aux_sym_2561.trans (up _))) 𝔰.up⟩
  obtain ⟨Γ, h_step_42444, hΓ⟩ := (aux_sym_2832.aux_sym_3964.aux_decl_285 a.G a.l a.b).finset_card_le_lem_61 (g := g) (r := r) M0 h2
  obtain ⟨T, aux_sym_10075, hT⟩ := aux_sym_4729.AuxNs3530.finset_card_iff_lem_4 B.D.n (𝔰.aux_sym_326 (0 + 1))
  obtain ⟨x₁, _, ex⟩ : ∃ x, aux_sym_4729.K.aux_sym_2733 𝔰 x 2 ∧ Fintype.card (aux_sym_9078.aux_sym_6119 g M) = x := ⟨M ^ (g + g), ⟨aux_sym_5 𝔰 _ _⟩, by simp⟩
  obtain ⟨x₂, _, aux_sym_5223⟩ : ∃ x, aux_sym_4729.K.aux_sym_2733 𝔰 x 2 ∧ Fintype.card (aux_sym_2832.aux_sym_6554 r) = x := ⟨_, ⟨le_trans (by
    rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (aux_sym_5 𝔰 (r * r + 1) _)⟩, rfl⟩
  replace h_step_42444 : Γ.card ≤ x₁.factorial * (4 * M) ^ (x₂ * x₁) := by rw [← ex, ← aux_sym_5223, ← Fintype.card_prod]; exact h_step_42444
  have aux_sym_9517 : aux_sym_4729.K.aux_sym_2733 𝔰 Γ.card 9 := ⟨h_step_42444.trans (aux_sym_5 𝔰 _ _)⟩
  have aux_sym_8646 : aux_sym_4729.K.aux_sym_2733 𝔰 T.card 9 := ⟨aux_sym_10075.trans (aux_sym_5 𝔰 _ _)⟩
  have nu : Γ.card * T.card * Fintype.card (aux_sym_2832.aux_sym_6554 r → aux_sym_9078.aux_sym_6119 g M) * 𝔰.aux_sym_326 (20 + 1) * 3 ≤ aux_sym_4729.aux_sym_8270 Φ R := by
    rw [Fintype.card_fun (α := aux_sym_2832.aux_sym_6554 r), ex, aux_sym_5223]
    exact (aux_sym_5 𝔰 _ 99).trans_eq aux_sym_7098
  have L := (l1 g r B).2
  have aux_sym_5862 := fun V (cut : aux_sym_3620.AuxNs6792 (B.X r) (aux_sym_2838 D.θ ((𝒮.C B.D).θ M)) Set.univ R V) S Q => aux_lem_4255 (S := S) (Q := Q) (C := 𝔰.aux_sym_326 (20 + 1))
    a x₀ aux_sym_8424 l1 h3 hg D M0 (aux_sym_1403 g M aux_sym_3262 r 𝔲 D h3 B _ _ _ hb).2 (fun p h =>
      (al g M aux_sym_3262 r 𝔲 D h3 B _ _ _ hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2) (aux_sym_10135 g M aux_sym_3262 r 𝔲 D h3 B _ _ _ hb).2.2
    (ju g M aux_sym_3262 r 𝔲 D h3 B _ _ _ hb) red hΓ (T := T) (fun δ d => let ⟨t, u, _, w⟩ := r2 δ (aux_sym_10111 x₀.lv _ (one_dvd 3) d)
      ⟨t, (hT t).2 u, by simpa using mul_mem d (inv_mem (aux_sym_10111 x₀.lv _ h3 w)), w⟩) nu (cut.aux_decl_184 subset_rfl)
    (complex_lem_164 a x₀ aux_sym_8424 l1 h_step_5116 M0 h2 (a.b.aux_sym_9596 g r M _ _ hg) D bs aux_sym_8806.1.2.2.1 cut (aux_sym_5 𝔰 _ _) (aux_sym_5 𝔰 _ _))
  rw [← s1 20] at aux_sym_5862
  refine ⟨fun e V e0 aux_sym_3783 cut k N F n1 hF => ?_, fun e V e0 aux_sym_3783 cut s hs k N F n1 hF => ?_⟩
  · have hV : aux_sym_223 (B.X r) (aux_sym_4243 (aux_sym_2838 D.θ ((𝒮.C B.D).θ M))) V := cut.aux_decl_184 subset_rfl
    have aux_sym_8364 := i aux_sym_3783
    refine aux_sym_5862 V cut _ _ (aux_sym_4149 a l1 cn aux_sym_6523 φ (aux_lem_1960 aux_sym_8806 (up 20))) 0 e0 (aux_sym_5 𝔰 _ _) () k N N F (Nat.one_le_cast.2 n1) le_rfl
      fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, aux_sym_5719⟩ := hF p m
    obtain ⟨aux_sym_7014, aux_sym_619, -⟩ := aux_lem_13670 a l1 D.symm (aux_sym_4359 hV v) u
    change aux_sym_251 M 𝔲 p = aux_sym_1032 M (aux_sym_179 (B := B) (r := r) l x) at aux_sym_5719
    rw [aux_sym_251, ← aux_sym_619] at aux_sym_5719
    obtain ⟨γ₀, g1, δ₀, g2, w, aux_sym_8244, aux_sym_10718⟩ := aux_sym_5719.le (aux_mem_lem_2483 ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z aux_sym_7014).1).1).1)
    obtain ⟨aux_sym_3055, aux_sym_2416, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w aux_sym_8244
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((aux_sym_8424 g r B).1 γ₀ (aux_sym_2832.aux_sym_9218 a.l g1) δ₀ (aux_sym_10111 x₀.lv _ h3 g2)) ((aux_sym_8424 g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, aux_sym_9222, aux_sym_8421⟩ := t' l'
    obtain ⟨aux_sym_9739, aux_sym_7625, aux_sym_1493, -⟩ := t2 w aux_sym_3055
    rw [← show z = aux_sym_192 γ₀ δ₀ w from aux_sym_10718] at aux_sym_9739 aux_sym_7625 aux_sym_1493
    obtain ⟨-, t8, t9, -⟩ := aux_sym_8421 z aux_sym_9739
    refine ⟨l'', t8 (aux_sym_7625 ((((L _ _).1 v2).2 w).1 aux_sym_8244)), aux_lem_27392 (aux_sym_9222 _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (aux_sym_347 a x₀ aux_sym_8424 l1 h3 aux_sym_1247 aux_sym_2187 D.symm aux_sym_9739 (aux_sym_1493.ge.trans ?_))).trans (aux_eq_lem_825 aux_sym_8424 l1 D.symm i d aux_sym_7014).2.1.le)⟩
    rintro _ ⟨o, aux_sym_9003, rfl⟩
    exact aux_sym_5719.ge ⟨γ₀, g1, δ₀, g2, o, aux_sym_2416.le aux_sym_9003, rfl⟩
  have hV : aux_sym_223 (B.X r) (aux_sym_4243 (aux_sym_2838 D.θ ((𝒮.C B.D).θ M))) V := cut.aux_decl_184 subset_rfl
  have aux_sym_8364 := i aux_sym_3783
  obtain ⟨D₂, e₁, q, d₂⟩ := pd B.D B.D _ (aux_sym_9924 aux_sym_6198.1 (up 0)) (aux_sym_9924 aux_sym_6198.1 (up 0))
  obtain ⟨E₂, e₂, q₂, d₃⟩ := pd B.E B.E _ (aux_sym_9924 aux_sym_6198.2.2.1 (up 0)) (aux_sym_9924 aux_sym_6198.2.2.1 (up 0))
  rw [s1] at d₂ d₃
  obtain ⟨B₂, rfl, h_step_25487⟩ := aux_sym_3843.aux_sym_7690 (g + g) D₂ _ (aux_sym_5 𝔰 _ _) d₂
  have h_step_41891 := aux_lem_29783 (aux_sym_3843.red B.E _ (aux_sym_9924 aux_sym_6198.2.2.1 (up 0))).1 (aux_sym_3843.red B.E _ (aux_sym_9924 aux_sym_6198.2.2.1 ((up _).trans (s1 0).ge))).2.1
  rw [s1] at h_step_25487 h_step_41891
  rw [s1] at h_step_41891
  obtain ⟨⟨a₁, aux_sym_7167, aux_sym_5336⟩, a₂, aux_sym_4350, aux_sym_5555⟩ := And.intro (aux_sym_2902.aux_sym_5562.aux_sym_4836 B.E _ (𝔰.aux_sym_8675 0) (aux_sym_3227 (aux_sym_9924 aux_sym_6198.2.2.1 (up 0)))) (aux_sym_2902.aux_sym_5562.aux_sym_4836 E₂ _ d₃.1 (aux_sym_3227 d₃))
  obtain ⟨c, aux_sym_725, aux_sym_3657⟩ := aux_lem_4652 𝔰 q₂ x₀ h_step_41891 aux_sym_5336 aux_sym_5555 ⟨𝔰.up⟩ ⟨(aux_sym_7167.trans (s2 _)).trans 𝔰.up⟩ ⟨(aux_sym_4350.trans (s2 _)).trans 𝔰.up⟩
  obtain ⟨n, aux_sym_5151, h_step_654⟩ := aux_mem_lem_209 𝔰 a l1 D.symm x₀ aux_sym_8424 q aux_sym_3657 (aux_sym_8248 g r B B B₂ e₁ E₂ e₂ _ q q₂ (aux_sym_5 𝔰 _ _) (aux_lem_5321 aux_sym_6198 (up _)) (aux_lem_5321 aux_sym_6198 (up _)) h_step_25487
    (aux_sym_9924 d₃ 𝔰.up)) aux_sym_8806.1.2.2.2 aux_sym_725 ⟨(s1 _).le⟩ aux_sym_7635
  obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
  refine aux_sym_5862 V cut _ _ (aux_sym_7057 a l1 y₀ two aux_sym_10088 aux_sym_6523 φ (aux_lem_1960 aux_sym_8806 (up 20)) q (aux_lem_5321 h_step_25487 𝔰.up)) n e0 (aux_sym_5 𝔰 _ _) ⟨_, r₁⟩ k ⌊N⌋₊ N F n1
    (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
  obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, aux_sym_5719, aux_sym_3314, v6, h_step_35123⟩ := hF p m
  exact (h_step_654 _ s hs p (aux_sym_4359 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, aux_sym_5719, aux_sym_3314, Nat.cast_le.2 (Nat.le_floor v6), h_step_35123⟩
    z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, aux_lem_27392 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
end AuxNs1671.J
