import Proofs.Matrix.MatrixSubmoduleSubgroupEq6
import Proofs.Complex.ComplexLe4
import Proofs.MvPolynomial.MvpolyMatrixSubgroup24
import Proofs.IntermediateField.IntermediateFieldMatrixDetEq7

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_8984
attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248
open Matrix aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.S AuxNs1671.aux_sym_7646
open aux_sym_9078 (aux_sym_5458 AuxNs1940 aux_sym_5591 aux_sym_345 aux_sym_472)
open aux_sym_2832 (co aux_sym_5353 AuxNs3229)
open aux_sym_3620 (E aux_sym_10407 aux_le_lem_6896)
open aux_sym_4729 (AuxStruct114 aux_sym_8270)
open aux_sym_4729.B (aux_decl_789 auxDef_6406 aux_sym_7087)

def auxDef_5091 : Prop := aux_sym_4729.B.auxDef_3007 fun D g _ c R => auxDef_6406 g R → ∀ τ, aux_sym_4729.B.aux_sym_10258 c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ M, 0 < M → 3 ∣ M → ∀ δ : aux_sym_9078.aux_sym_5458 g,
  AuxNs1940 (N * M) δ.1 1 → ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = aux_sym_9078.aux_sym_47 δ.1 (τ x) → ∃ γ ∈ D.aux_sym_5807 M, aux_decl_789 τ γ δ
theorem mono {F G : ℕ → ℕ} (h : auxDef_11598 F) (l : ∀ R, F R ≤ G R) : auxDef_11598 G := fun n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s k f p p' b v d =>
  (h n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s k f p p' b v ((Nat.factorial_dvd_factorial (l R)).trans d)).imp fun _ o =>
    ⟨o.1, ⟨o.2.1.1, o.2.1.2.imp fun _ t => ⟨t.1.trans (l _), t.2⟩⟩, o.2.2⟩
theorem aux_sym_3589 (a : AuxStruct182) (x : AuxStruct44) (pt : aux_sym_2281.auxDef_2992) (aux_sym_3452 : aux_sym_2832.aux_sym_604.aux_sym_4553) (aux_sym_1573 : AuxNs893.auxDef_9242) (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) (aux_sym_680 : aux_sym_4729.B.auxDef_13765) (aux_sym_407 : aux_sym_4729.B.auxDef_9569)
    (mul : aux_sym_4729.B.cardDef_82) (sp : auxDef_5091) {F : ℕ → ℕ} (aux_sym_10862 : AuxStruct114 F) (gp : auxDef_13947 F) : auxDef_11598 (aux_sym_8270 F) := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R aux_sym_3644 cs aux_sym_4565 q0 aux_sym_1323 aux_sym_10261 ⟨M0, _⟩ aux_sym_3308
  have sd := aux_sym_3644.2.2.1.1
  have b : aux_sym_3620.aux_sym_6058 R := sd.1
  have b' : aux_sym_3620.aux_sym_6058 (R + M) := b.mono (Nat.le_add_right _ _)
  have i0 : ∀ k R, R ≤ F^[k] R := fun k R => aux_le_lem_8743 aux_sym_10862 (Nat.zero_le k) R
  have aux_sym_6110 : 65536 ≤ F R := b.trans (i0 1 R)
  obtain ⟨L, hL⟩ : ∃ L, (F R).factorial = L := ⟨_, rfl⟩
  have h_step_43083 : 0 < L := hL ▸ Nat.factorial_pos _
  have aux_sym_7426 : ∀ G ≤ g + g', ∀ M, 0 < M → L ∣ M → AuxNs893.MvpolyComplexNormStruct G M (E 95 M) := fun G l M o d => aux_sym_1573 G M ⟨o, .trans (hL ▸
    Nat.factorial_dvd_factorial ((aux_sym_3620.aux_le_lem_7464 6 (aux_sym_10407 b (.add (.aux_sym_224 l (.add (.aux_decl_256 (le_of_add_le_left aux_sym_3644.2.1)) (.aux_decl_256 cs.1))) .aux_sym_373))).trans
      ((aux_sym_3620.aux_eq_lem_9873 6 1 R).trans_le (aux_le_lem_461 (m := 0) aux_sym_10862 b le_rfl)))) d⟩
  have aux_sym_6612 : R + 1 ≤ L := (aux_lt_lem_777 aux_sym_10862 R).trans_le (hL ▸ Nat.self_le_factorial _)
  have r1 : R + 1 ≤ E 95 L := aux_sym_6612.trans (aux_le_lem_6896 _ _)
  have r2 : E 95 L ≤ F^[3] R := aux_le_lem_461 aux_sym_10862 (b.trans (le_of_lt aux_sym_6612)) ((hL ▸ aux_sym_10407 aux_sym_6110 (.aux_lem_357 (.aux_decl_256 le_rfl))).trans (aux_le_lem_461 (m := 1) aux_sym_10862 aux_sym_6110 le_rfl))
  have n1 : aux_sym_7087 B.D (E 95 L) := aux_sym_4729.B.aux_sym_7087.mono ⟨b.mono (Nat.le_succ R), ⟨sd.2.1.1.trans (Nat.le_succ R), fun i j k =>
    (sd.2.1.2 i j k).trans (Nat.cast_le.2 (Nat.le_succ R))⟩, _, aux_sym_10665.P.aux_sym_4150, fun i => by
      obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364⟩ := sd.2.2 (i, ())
      exact ((Complex.norm_real _).ge.trans (aux_sym_1298 R _ ⟨P, p1, p2, aux_sym_838, (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom _ P).trans
        ((congrArg _ aux_sym_2364).trans (map_zero _))⟩).1).trans_eq (Nat.cast_succ R).symm⟩ r1
  have c1 := aux_sym_4729.B.aux_sym_2794 cs (le_of_lt r1)
  have aux_sym_6713 := aux_sym_7426 g' (Nat.le_add_left _ _) L h_step_43083 dvd_rfl
  have aux_sym_3555 : ∀ R', E 95 L ≤ R' → auxDef_6406 g' R' := fun R' l => ⟨_, aux_sym_6713.good.red.1, by
    rw [one_div, inv_inv]; exact_mod_cast aux_sym_6713.pure.1.1.red.2.2.trans l, aux_sym_6713.good.red.2⟩
  obtain ⟨aux_sym_5701, aux_sym_8407, aux_sym_3836⟩ := aux_sym_680 B.D g' m c _ n1 c1 q τ q0 aux_sym_10261 aux_sym_4565
  obtain ⟨N, aux_sym_3759, aux_sym_10678, sp⟩ := sp B.D g' m c _ n1 c1 (aux_sym_3555 _ le_rfl) τ aux_sym_4565
  have aux_sym_9087 := b.mono (i0 4 R)
  replace aux_sym_3308 : N * L ∣ M := ((Nat.mul_dvd_mul (Nat.dvd_factorial aux_sym_3759 (aux_sym_10678.trans (aux_le_lem_461 aux_sym_10862 n1.1 r2))) hL.symm.dvd).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ((aux_sym_10407 aux_sym_9087 (.add (.aux_decl_256 le_rfl)
      (.aux_decl_256 (aux_le_lem_8743 aux_sym_10862 (m := 1) (by norm_num) R)))).trans ((aux_le_lem_461 aux_sym_10862 aux_sym_9087 le_rfl).trans (aux_le_lem_8743 aux_sym_10862 (by norm_num) R)))))).trans aux_sym_3308
  have aux_sym_5214 : L ∣ M := dvd_of_mul_left_dvd aux_sym_3308
  have aux_sym_2187 : 3 ∣ L := hL ▸ Nat.dvd_factorial three_pos (le_trans (by norm_num) aux_sym_6110)
  have G' := (aux_sym_7426 g' (Nat.le_add_left _ _) M M0 aux_sym_5214).good
  have m0 := a.b.aux_sym_9596 g r L _ _ (aux_sym_7426 g (Nat.le_add_right _ _) L h_step_43083 dvd_rfl).good
  have m1 := a.b.aux_sym_9596 g r M _ _ (aux_sym_7426 g (Nat.le_add_right _ _) M M0 aux_sym_5214).good
  have fx : ∀ v : aux_sym_3583 B.D.n ℝ, W.aux_sym_1372 1 *ᵥ v = v := fun v => by rw [show W.aux_sym_1372 1 = 1 from aux_sym_6671.L.aux_eq_lem_4667, one_mulVec]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (aux_sym_5527 B.D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ aux_sym_472 g' M, aux_decl_789 τ γ δ :=
    ⟨(aux_sym_10278.R.aux_sym_7730 aux_sym_3836 1 ⊓ (aux_sym_472 g' M).comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x ⟨hx, fx x⟩⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  replace sp : ∀ δ ∈ aux_sym_472 g' M, ∀ x ∈ B.D.X, ∀ x' ∈ B.D.X, τ x' = aux_sym_9078.aux_sym_47 δ.1 (τ x) → ∃ γ ∈ B.D.aux_sym_5807 L, aux_decl_789 τ γ δ :=
    fun δ d x hx x' hx' e => by
      have aux_sym_3308 : ((N * L : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (aux_sym_3308.mul_left 2)
      obtain k | k := G'.base.aux_sym_6874 δ d
      · exact sp L h_step_43083 aux_sym_2187 δ (fun i j => aux_sym_3308.trans (k i j)) x hx x' hx' e
      have aux_sym_6568 := fun x hx => AuxNs383.Top.aux_eq_lem_9749 aux_sym_9078.aux_lem_15994 δ (aux_sym_4565 x hx).1.1
      obtain ⟨γ, o, t⟩ := sp L h_step_43083 aux_sym_2187 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => aux_sym_3308.trans (by
        rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (aux_sym_6568 x hx).symm)
      exact ⟨γ, o, t.1, fun x hx => (t.2 x hx).trans (aux_sym_6568 x hx)⟩
  have aux_sym_8663 : F^[4] R ≤ F^[4] (R + M) := aux_sym_10862.mono.iterate 4 (Nat.le_add_right _ _)
  have aux_sym_1726 := (r2.trans (aux_le_lem_8743 aux_sym_10862 (n := 4) (by norm_num) R)).trans aux_sym_8663
  have aux_sym_7635 := aux_sym_407 B.D g' _ τ aux_sym_5701 q (2 * M ^ 2) _ Λ (n1.mono aux_sym_1726) aux_sym_3836 (aux_sym_3555 _ aux_sym_1726) (c1.1.trans aux_sym_1726) ((aux_sym_8407.trans (aux_le_lem_461 aux_sym_10862 n1.1 r2)).trans aux_sym_8663)
    (aux_sym_1323.trans ((le_of_lt r1).trans aux_sym_1726)) (by positivity) ((aux_sym_10407 b' (.mul .aux_sym_373 (.pow (.aux_decl_256 (Nat.le_add_left _ _)) .aux_sym_373))).trans
      (aux_le_lem_461 aux_sym_10862 b' (i0 3 _))) (fun γ h => ((hΛ γ).1 h).elim fun _ k => aux_sym_10278.R.aux_decl_416 k.2.1)
    fun γ δ k t => (hΛ γ).2 ⟨δ, (mul g' M _ G'.aux_sym_5190).2 δ k, t⟩
  obtain ⟨Γ₀, g1, -⟩ := gp n D μ₀ h₀ g r B 𝔲 e R aux_sym_3644 L h_step_43083 hL.dvd
  obtain ⟨Γ₁, g2, aux_sym_4725⟩ := gp n D μ₀ h₀ g r B 𝔲 e R aux_sym_3644 M M0 (hL.dvd.trans aux_sym_5214)
  obtain ⟨aux_sym_5959, T, t1, t2⟩ := aux_sym_204 e a x.lv m1 g2 aux_sym_4725 aux_sym_7635
  have aux_sym_7089 := b'.mono (i0 5 _)
  refine ⟨aux_sym_1905 e M Λ, ⟨⟨aux_sym_5959, T, T.finite_toSet, t2⟩, fun γ ⟨β, s, δ, d, k⟩ => let ⟨δ', d1, d2⟩ := (hΛ δ).1 d; ⟨β, s, δ, δ', d1, d2, k⟩⟩,
    ⟨aux_sym_5959, T, (t1.trans (aux_sym_10407 aux_sym_7089 (.mul (.aux_decl_256 (aux_le_lem_8743 aux_sym_10862 (m := 1) (by norm_num) _)) (.aux_decl_256 (aux_le_lem_461 aux_sym_10862 (n1.1.mono aux_sym_1726) le_rfl))))).trans
      ((aux_le_lem_461 aux_sym_10862 aux_sym_7089 le_rfl).trans (aux_le_lem_8743 aux_sym_10862 (n := 99) (by norm_num) _)), t2⟩,
    aux_decl_78 e a aux_sym_4565 pt (a.b.aux_sym_9596 _ _ M _ _ (aux_sym_7426 _ le_rfl M M0 aux_sym_5214).good) h₀ (fun γ ⟨β, s, δ, d, k⟩ μ h =>
      aux_eq_lem_12438 (R := ℂ) γ ▸ (k.aux_sym_8472 a ((m1.mem β).1 s).1 (aux_sym_7635.1 δ d) h).1) fun μ h μ' h' => ?_⟩
  obtain ⟨⟨x1, aux_sym_9368⟩, -⟩ := aux_sym_653 e h
  obtain ⟨⟨aux_sym_2778, y2⟩, -⟩ := aux_sym_653 e h'
  refine (aux_decl_11 a m1 G'.aux_sym_5190 x1 aux_sym_2778 (aux_sym_4565 _ aux_sym_9368).1.1 (aux_sym_4565 _ y2).1.1).trans ⟨fun ⟨p, p'⟩ => ?_, ?_⟩
  · obtain ⟨β, s, w⟩ := m1.sep _ x1 _ aux_sym_2778 p
    obtain ⟨δ', d1, d2⟩ := G'.base.sep _ (aux_sym_4565 _ aux_sym_9368).1.1 _ (aux_sym_4565 _ y2).1.1 p'
    obtain ⟨δ, d3, aux_sym_5663⟩ := sp δ' d1 _ aux_sym_9368 _ y2 d2
    have aux_sym_6133 : (e.σ μ').2 = aux_sym_47 δ (e.σ μ).2 := aux_sym_2281.B.aux_injective_lem_323 c ((aux_sym_4565 _ y2).2.symm.trans ((congrArg _ (d2.trans (aux_sym_5663.2 _ aux_sym_9368).symm)).trans
      (aux_sym_4565 _ ((aux_sym_10278.R.aux_decl_416 aux_sym_5663.1).2.le ⟨_, aux_sym_9368, rfl⟩)).2))
    have s0 := aux_le_lem_7810 aux_sym_3452 M0 aux_sym_5214 s
    obtain ⟨γ, o, k⟩ := aux_iff_lem_1434.1 ((g1.2.2 μ h μ' h').1.1 ⟨β, s0, δ, d3, _, rfl, Prod.ext w aux_sym_6133⟩)
    obtain ⟨β', s', δ₁, aux_sym_7310, R'⟩ := g1.2.1 γ o
    have aux_sym_6129 : ∀ {β}, β ∈ aux_sym_5353 g r L → AuxNs3229 β := fun h => ((m0.mem _).1 h).1
    obtain ⟨h_step_52562, h_step_35166⟩ := ((x.lv _ L).1 _).1 aux_sym_7310
    have v := (AuxNs297.aux_sym_8472 a (aux_sym_6129 s') h_step_52562 (γ := aux_sym_5088 γ) R' h).2
    rw [aux_eq_lem_12438, ← k] at v
    have mm := mul_mem (inv_mem s0) s'
    have e1 := aux_lem_26172 a (aux_sym_6129 mm) (aux_lem_4589 e a m0 (hL ▸ Nat.dvd_factorial two_pos (le_trans (by norm_num) aux_sym_6110)) mm) x1 (by
      rw [(aux_sym_6847 a).aux_lem_31527 (aux_sym_6129 s') (aux_sym_6129 (inv_mem s0)) x1, show aux_sym_9078.aux_sym_47 β'.1 _ = _ from (congrArg Prod.fst v).trans w,
        ← (aux_sym_6847 a).aux_lem_31527 (aux_sym_6129 s0) (aux_sym_6129 (inv_mem s0)) x1, inv_mul_cancel, aux_sym_2832.aux_sym_324])
    have e2 := aux_sym_2962.AuxNs5054.aux_decl_202 x.c2 (mul_mem (inv_mem aux_sym_5663.1) (((x.lv _ 3).1 _).2 ⟨h_step_52562, fun i j =>
      (Int.natCast_dvd_natCast.2 aux_sym_2187).trans (h_step_35166 i j)⟩)) aux_sym_9368 (by
        rw [aux_sym_47, show Matrix.map _ _ = _ from aux_eq_lem_4990 _ _, ← mulVec_mulVec,
          show aux_sym_6671.L.aux_sym_7426 ℝ δ₁ *ᵥ _ = aux_sym_6671.L.aux_sym_7426 ℝ δ *ᵥ _ from (congrArg Prod.snd v).trans aux_sym_6133, mulVec_mulVec, (aux_eq_lem_10532 δ).2, one_mulVec])
    rw [← inv_mul_eq_one.1 e1, ← inv_mul_eq_one.1 e2] at R'
    exact ⟨γ, ⟨β, s, δ, (hΛ δ).2 ⟨δ', d1, aux_sym_5663⟩, R'⟩, k⟩
  · rintro ⟨γ, ⟨β, s, δ, d, R'⟩, k⟩
    obtain ⟨δ', d1, d2⟩ := (hΛ δ).1 d
    have v := (R'.aux_sym_8472 a ((m1.mem β).1 s).1 (aux_sym_7635.1 δ d) h).2
    rw [aux_eq_lem_12438, ← k] at v
    rw [← v]
    exact ⟨((m1.mem β).1 s).2 _ x1, d2.2 _ aux_sym_9368 ▸ ((a.G.f.fld_1605 g' M _ G'.aux_sym_5190).1 δ').1 d1 _ (aux_sym_4565 _ aux_sym_9368).1.1⟩
end AuxNs5875.aux_sym_8984
