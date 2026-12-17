import Proofs.Matrix.MatrixSubgroupComplex9
import Proofs.Complex.ComplexLe4
import Proofs.General.AuxDefs62
import Proofs.MvPolynomial.MvpolyMatrixSubgroup24
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix68
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleExists4

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs6554
attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248
open aux_sym_4729 (AuxStruct114 aux_sym_1701 aux_sym_2788)
open aux_sym_3620 (aux_sym_6058 E Le aux_le_lem_6896)
open aux_sym_3620.U (A)
theorem aux_sym_373 {F : ℕ → ℕ} (g : AuxStruct114 F) (hF : ∀ R, aux_sym_4729.aux_sym_6058 R → F R ≤ ack 11 R) {s g₀ g' r R M b δ : ℕ} (hR : R = E 8 (F (F (s + 65536))))
    (l : g₀ + r ≤ R) (l' : g' ≤ R) (hM : M = (E 9 (g₀ + g' + 65536) + F R).factorial)
    (hb : b ≤ ((r + 0) * (r + 0) + 1) * M ^ (g₀ + g' + (g₀ + g'))) : ack 6 (F (ack 6 (ack 8 (F (ack 6 (δ + F (R + M)) + R + M) + M +
      (r + 0)) + (b + 65536)) + R + M) + F (R + M)) ≤ ack 14 (δ + s + 1) := by
  refine le_trans ?_ ((ack_le_ack (show 12 ≤ 13 by norm_num) ((lt_ack_right 10 _).le.trans ((aux_sym_4729.B.fin (δ + s)).trans
    ((ack_succ_right_le_ack_succ_left 12 _).trans (ack_le_ack (show 13 ≤ 13 + 1 by norm_num) le_rfl))))).trans_eq (ack_succ_succ 13 _).symm)
  obtain ⟨x, hx⟩ : ∃ x, δ + s + 65536 = x := ⟨_, rfl⟩
  obtain ⟨aux_sym_3409, d, t⟩ : aux_sym_6058 x ∧ δ ≤ x ∧ s + 65536 ≤ x := ⟨(Nat.le_add_left _ _).trans_eq hx, by omega, by omega⟩
  rw [hx]
  have f : ∀ {k a}, A 6 x k a → A 6 x (k + 1) (F a) := fun h => (g.mono h).trans ((hF _ (A.aux_sym_7269 aux_sym_3409)).trans (aux_sym_3620.U.aux_le_lem_1387 11 le_rfl))
  have a0 : A 6 x 18 R := hR.trans_le (aux_sym_4729.B.aux_sym_8030 aux_sym_3409 (f (f (A.aux_decl_256 (k := 0) t))) 8)
  have aux_sym_4870 : A 6 x 20 (g₀ + g' + 65536) :=
    A.aux_sym_241 aux_sym_3409 (Le.add (Le.add (Le.aux_decl_256 ((Nat.le_of_add_right_le l).trans a0)) (Le.aux_decl_256 (l'.trans a0))) Le.aux_sym_373)
  have aux_sym_10581 : A 6 x 38 (E 9 (g₀ + g' + 65536)) := aux_sym_4729.B.aux_sym_8030 aux_sym_3409 aux_sym_4870 9
  have am : A 6 x 40 M := hM.trans_le (A.aux_sym_241 aux_sym_3409 (Le.aux_lem_357 (Le.add (Le.aux_decl_256 aux_sym_10581) (Le.aux_decl_256 (f a0).mono))))
  have ad : ∀ k {a}, A 6 x (40 + k) a → A 6 x (40 + k + 2 + 1) (F (a + R + M)) := fun k _ h =>
    f (A.aux_sym_241 aux_sym_3409 (Le.add (Le.add (Le.aux_decl_256 h) (Le.aux_decl_256 (a0.mono (by omega)))) (Le.aux_decl_256 (am.mono (by omega)))))
  have a1 : A 6 x 43 (F (R + M)) := f (A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 a0.mono) (Le.aux_decl_256 am)))
  have a3 : A 6 x 49 _ := ad 6 ((A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 (A.aux_decl_256 d)) (Le.aux_decl_256 a1))).aux_lem_217 (r := 6))
  have ar : A 6 x 40 (r + 0) := (Nat.le_of_add_left_le l).trans a0.mono
  have aux_sym_6438 : A 6 x 52 _ := (A.aux_sym_241 aux_sym_3409 (Le.add (Le.add (Le.aux_decl_256 a3) (Le.aux_decl_256 am.mono)) (Le.aux_decl_256 ar.mono))).aux_lem_217 (r := 8)
  have aux_sym_9766 : A 6 x 40 (g₀ + g') := (Nat.le_add_right _ _).trans aux_sym_4870.mono
  have aux_sym_1303 : A 6 x 42 b := hb.trans (A.aux_sym_241 aux_sym_3409 (Le.mul (Le.add (Le.mul (Le.aux_decl_256 ar) (Le.aux_decl_256 ar)) Le.aux_sym_373)
    (Le.pow (Le.aux_decl_256 am) (Le.add (Le.aux_decl_256 aux_sym_9766) (Le.aux_decl_256 aux_sym_9766)))))
  have aux_sym_1912 : A 6 x 58 _ := ad 15 ((A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 aux_sym_6438) (Le.add (Le.aux_decl_256 aux_sym_1303.mono) (Le.aux_lem_283 le_rfl)))).aux_lem_217 (r := 6))
  exact ((A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 aux_sym_1912) (Le.aux_decl_256 a1.mono))).aux_lem_217 (r := 6)).mono
open Matrix aux_sym_6671 AuxNs1671
variable {n R R' : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {Γ : Subgroup (aux_sym_5527 n)}
theorem ht {x : Fin n → ℚ} (h : aux_sym_4554 R x) (l : R ≤ R') : aux_sym_4554 R' x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem aux_sym_23 {V} (h : AuxNs200 D μ₀ Γ R V) (l : R ≤ R') : AuxNs200 D μ₀ Γ R' V := h.imp fun _ t => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := t.1 m; ⟨k, a.trans l, s, f, fun χ o => ⟨ht (b χ o).1 l, (b χ o).2⟩, c⟩, t.2⟩
theorem aux_sym_4440 {C C' : ℕ → ℕ} (h : AuxNs6479 D μ₀ Γ C) (l : ∀ δ, C δ ≤ C' δ) : AuxNs6479 D μ₀ Γ C' := fun V v => ⟨(h V v).1, fun δ c =>
  let ⟨a, b, d⟩ := (h V v).2 δ c; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z => ⟨aux_sym_23 z.1 (l δ), z.2⟩⟩⟩
theorem aux_sym_8430 (h : aux_sym_270 D R) (l : R ≤ R') : aux_sym_270 D R' := ⟨h.1.trans l, fun i j k => (h.2.1 i j k).trans (Nat.cast_le.2 l), ht h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ m => ⟨m.1, ht m.2 l⟩)⟩
theorem aux_sym_204 (h : AuxNs73 D μ₀ Γ R) (l : R ≤ R') : AuxNs73 D μ₀ Γ R' := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem aux_decl_274 {K : Type} [CommRing K] {z : K} (h : aux_sym_1701 R z) (l : R ≤ R') : aux_sym_1701 R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem sd {D : AuxStruct54} (h : aux_sym_2788 D R) (l : R ≤ R') : aux_sym_2788 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun j => aux_decl_274 (h.2.2 j) l⟩
theorem aux_sym_6198 {g : ℕ} {B : AuxNs6218 g} (h : aux_sym_8460 B R) (l : R ≤ R') : aux_sym_8460 B R' := ⟨sd h.1 l, sd h.2.1 l, sd h.2.2.1 l, fun x y z => aux_decl_274 (h.2.2.2 x y z) l⟩
theorem aux_sym_3644 {g r : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {e : AuxNs79 D μ₀ r B 𝔲} (h : aux_sym_4141 e R) (l : R ≤ R') : aux_sym_4141 e R' :=
  let ⟨a, b, c, d, f, i⟩ := h
  ⟨aux_sym_8430 a l, b.trans l, aux_sym_6198 c l, fun x y => aux_decl_274 (d x y) l, fun x y z => aux_decl_274 (f x y z) l,
    i.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ k => ⟨fun x y => (k.1 x y).trans (Nat.cast_le.2 l), k.2⟩⟩)⟩
theorem aux_sym_3679 (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) {D : AuxStruct54} (h : aux_sym_2788 D R) (l : R < R') : aux_sym_4729.B.aux_sym_7087 D R' :=
  ⟨(sd h l.le).1, (sd h l.le).2.1, D.y₀, mem_connectedComponentIn D.mem, fun i => by
    obtain ⟨P, a, b, c, d⟩ := h.2.2 (i, ())
    have := (aux_sym_1298 R (algebraMap ℝ ℂ (D.y₀ i)) ⟨P, a, b, c, by
      rw [Polynomial.aeval_algebraMap_apply, show Polynomial.aeval (D.y₀ i) P = 0 from d, map_zero]⟩).1
    rw [norm_algebraMap'] at this
    exact this.trans (by exact_mod_cast l)⟩
theorem snd (u : AuxStruct182) (go : AuxNs893.auxDef_9242) (al : aux_sym_2832.schemeFinrankDef_2 6) {g M : ℕ} (lv : AuxNs893.AuxNs34 6 g M) (r : ℕ) :
    (∃ 𝒯, aux_sym_9078.F.AuxNs400 (aux_sym_2832.aux_sym_10858 g r) (aux_sym_2832.co M) 𝒯) ∧ aux_sym_9078.F.auxDef_10868 (aux_sym_2832.aux_sym_10858 g r) (aux_sym_9078.F.aux_sym_4243 (aux_sym_2832.co M)) (aux_sym_2832.aux_sym_604.AuxNs576 M) := by
  have aux_sym_1573 := (go g M lv).good
  obtain ⟨⟨𝒯, aux_sym_5355⟩, -⟩ := u.b.aux_sym_4840 g r M _ _ aux_sym_1573
  obtain ⟨D₀, ε, -, d⟩ := AuxNs893.aux_sym_220.aux_lem_26175 u.l.fld_1691 (u.b.aux_sym_9596 g r M _ _ aux_sym_1573) aux_sym_5355
  have aux_sym_4919 : aux_sym_9078.F.auxDef_10868 _ (aux_sym_9078.F.mvpolyComplexCoeffDef_14 D₀.θ Set.univ) _ := (u.G.f.fld_2746 _ _ _ _ _ _ _ _ _ D₀.model (al g M lv r ⊥ D₀).1).1
  rw [aux_sym_2832.aux_sym_604.aux_eq_lem_2414 ε d] at aux_sym_4919
  exact ⟨⟨𝒯, aux_sym_5355⟩, aux_sym_4919⟩
theorem aux_lem_11941 (u : AuxStruct182) (go : AuxNs893.auxDef_9242) (al : aux_sym_2832.schemeFinrankDef_2 6) (on : aux_sym_2281.auxDef_3747) (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) : auxDef_12655 :=
    fun aux_sym_9119 sat aux_sym_9982 bal h_step_26191 F aux_sym_8744 hF emb aux_sym_5928 mp up aux_sym_9054 n D μ₀ Γ s h₀ h₁ h₂ h₃ => by
  have lt := aux_lt_lem_777 aux_sym_8744
  obtain ⟨g, r, B, 𝔲, e, s1⟩ := emb n D μ₀ h₀ (s + 65536) (Nat.le_add_left _ _) (aux_sym_8430 h₁ (Nat.le_add_right _ _))
  obtain ⟨m₀, c₀, s2⟩ := aux_sym_5928 n D μ₀ h₀ g r B 𝔲 e h₃ _ s1
  obtain ⟨g', m, c, q, q0, aux_sym_1323, cs, aux_sym_3452⟩ := bal B.D g m₀ c₀ _ (aux_sym_3679 aux_sym_1298 s1.2.2.1.1 (lt _)) s2
  choose! τ aux_sym_4565 using on g' _ m _ _ c B.D.mem
  replace s1 := aux_sym_3644 s1 ((lt _).le.trans (aux_le_lem_6896 8 _))
  have aux_sym_6612 := (lt (s + 65536)).le.trans ((lt _).le.trans (aux_le_lem_6896 8 _))
  generalize hR : aux_sym_3620.E 8 (F (F (s + 65536))) = R at s1 aux_sym_6612 aux_sym_1323 cs
  obtain ⟨M, hM⟩ : ∃ M, M = (aux_sym_3620.E 9 (g + g' + 65536) + F R).factorial := ⟨_, rfl⟩
  have lv : ∀ k ≤ 9, AuxNs893.AuxNs34 k (g + g') M := fun k l => ⟨(Nat.factorial_pos _).trans_eq hM.symm,
    (Nat.factorial_dvd_factorial ((aux_sym_3620.aux_le_lem_9176 l _).trans (Nat.le_add_right _ _))).trans hM.symm.dvd⟩
  obtain ⟨Λ, lb, aux_sym_7635, m1⟩ := mp n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs aux_sym_4565 q0 aux_sym_1323 aux_sym_3452 (lv 9 le_rfl)
    ((Nat.factorial_dvd_factorial (Nat.le_add_left _ _)).trans hM.symm.dvd)
  obtain ⟨⟨𝒯, aux_sym_5355⟩, aux_sym_4919⟩ := snd u go al (lv 6 (by norm_num)) (r + 0)
  have aux_sym_1403 : Monotone fun δ => F (δ + R + M) := fun _ _ l => aux_sym_8744.mono (by omega)
  have r1 : R ≤ F (R + M) := (Nat.le_add_right _ _).trans (lt _).le
  have k := aux_sym_9119 n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ (fun δ => ack 8 (δ + M + (r + 0))) lb.1 aux_sym_5355 aux_sym_4919 m1 (Nat.le_add_left _ _)
    (Nat.le_add_right _ _) aux_sym_1403 (fun x => (by omega : x ≤ x + R + M).trans (lt _).le)
    (aux_sym_9054 n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs aux_sym_4565 q0 aux_sym_1323 aux_sym_3452 (lv 9 le_rfl) Λ lb m1)
    (up n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs aux_sym_4565 q0 aux_sym_1323 aux_sym_3452 (lv 9 le_rfl) Λ lb) fun δ V v =>
      let ⟨ω, w, a, b, c⟩ := h_step_26191 _ M (lv 9 le_rfl) _ δ V v
      have w := (Nat.le_mul_self ω).trans w
      ⟨a, b.trans w, fun W o i => (c W o i).imp fun _ p => ⟨p.1, aux_sym_4729.B.aux_sym_4243 p.2.1 w, p.2.2⟩⟩
  exact aux_sym_4440 (aux_sym_9982 n D μ₀ h₀ Λ Γ _ _ ((Nat.le_add_left _ _).trans (aux_sym_6612.trans r1)) (aux_sym_8430 s1.1 r1) aux_sym_7635 (aux_sym_204 h₂ (by omega))
    (fun _ _ l => aux_sym_1403 (ack_mono_right 6 (Nat.add_le_add_right (ack_mono_right 8 (Nat.add_le_add_right (Nat.add_le_add_right (aux_sym_1403 l) _) _)) _)))
    (sat n D μ₀ h₀ Λ _ lb.1 k)) fun δ => aux_sym_373 aux_sym_8744 hF hR.symm s1.2.1 cs.1 hM (AuxNs893.aux_sym_220.card_lem_145 _ _ _)
end AuxNs5875.AuxNs6554
