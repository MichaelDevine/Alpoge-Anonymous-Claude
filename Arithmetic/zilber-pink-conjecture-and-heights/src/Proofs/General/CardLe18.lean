import Proofs.MvPolynomial.MvpolyMatrixSubmodule88
import Proofs.Polynomial.PolyMatrixDetEq54
import Proofs.MvPolynomial.MvpolyPolyMatrixLe13
import Proofs.NumberField.NumberFieldMvpolyPoly137

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_235
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218
open aux_sym_3620 (E Le)
open AuxNs893.S (ad aux_sym_255 aux_sym_6979 aux_sym_9569)
attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248

theorem aux_sym_10951 {Q n n' n'' M i x r w e c K z N B : ℕ} (hR : aux_sym_3620.aux_sym_6058 Q) (hn : n ≤ Q) (h1 : n' ≤ Q) (h2 : n'' ≤ Q) (hM : M ≤ Q) (hi : i ≤ Q)
    (hr : r ≤ Q) (hx : x ≤ r * r + 1) (he : e ≤ Q) (hc : c ≤ Q) (hK : K ≤ Q) (hz : z ≤ i.factorial * (4 * M) ^ (x * i) * (M ^ n') ^ n')
    (hw : w ≤ Q * Q) (hB : B ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n))) + (2 * c + 2) * (n'' * n''))) :
    z * B + 1 ≤ (N + 2) ^ E 1 Q ∧ (w + 1) * (K * (i ^ x * (z * B))) + 1 ≤ (N + 2) ^ E 1 Q := by
  have A : ∀ {a}, a ≤ Q → Le 0 Q a := .aux_decl_256
  have n1 : Le 0 Q 1 := .aux_sym_373
  have aux_sym_6544 : Le 0 Q 2 := .aux_sym_373
  have aux_sym_9071 : Le 0 Q 4 := .aux_sym_373
  have aux_sym_822 : Le 2 Q x := (ad (aux_sym_255 (A hr) (A hr)) n1).aux_sym_224 hx
  have cg : Le 9 Q z := ((aux_sym_255 (aux_sym_255 (A hi).aux_lem_357 (aux_sym_6979 (aux_sym_255 aux_sym_9071 (A hM)) (aux_sym_255 aux_sym_822 (A hi)))) (aux_sym_6979 (aux_sym_6979 (A hM) (A h1)) (A h1))).aux_sym_224 hz).mono (by norm_num)
  have c2 := ad (A hn) (A hn)
  have ce : Le 98 Q _ := (ad (aux_sym_255 (ad aux_sym_6544 (A he)) (aux_sym_255 (aux_sym_255 c2 c2) (aux_sym_255 c2 c2))) (aux_sym_255 (ad (aux_sym_255 aux_sym_6544 (A hc)) aux_sym_6544) (aux_sym_255 (A h2) (A h2)))).mono (by norm_num)
  have fin : ∀ a, Le 98 Q a → a * B + 1 ≤ (N + 2) ^ E 1 Q := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hB)).trans ((aux_sym_9569 _ _ _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (aux_sym_3620.aux_sym_10407 hR (h.add ce))))
  refine ⟨fin _ (cg.mono (by norm_num)), le_of_eq_of_le ?_ (fin _ ((aux_sym_255 (ad ((aux_sym_255 (A le_rfl) (A le_rfl)).aux_sym_224 hw) n1)
    (aux_sym_255 (A hK) (aux_sym_255 (aux_sym_6979 (A hi) aux_sym_822) cg))).mono (by norm_num)))⟩
  ring

theorem aux_sym_9757 (a : AuxStruct182) (x₀ : AuxStruct44) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (aux_sym_2187 : complexEventuallyNhdsDef_6) (fx : aux_sym_3620.aux_sym_4831) (aux_sym_1009 : aux_sym_9078.N.aux_sym_7693) (aux_sym_7426 : AuxNs893.auxDef_9242) (ms : aux_sym_2832.traceSubmoduleComplexDef_2)
    (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) : auxDef_7586 := by
  intro F S aux_sym_3843 cn g M lv ⟨r, 𝔲, D, B⟩ f R aux_sym_8806
  have aux_sym_8744 := aux_sym_3843.aux_sym_8744.1
  have aux_sym_6523 : AuxNs893.AuxNs34 6 g M := lv.mono (by norm_num) le_rfl
  have lt := aux_lt_lem_777 aux_sym_8744 R
  have ft' := aux_lem_9220 aux_sym_8806 lt.le
  replace cn : AuxNs195 (aux_sym_2838 (aux_sym_2832.co (r := r) M) ((S.C B.D).θ M)) (F R) (F (F R)) := cn g M aux_sym_6523 _ f _ ft'
  obtain ⟨⟨aux_sym_8806, f1, f2, -⟩, s1, -, aux_sym_7098, -⟩ := aux_sym_8806
  dsimp only at aux_sym_8806 f1 f2 s1 aux_sym_7098
  have hg := (aux_sym_7426 g M aux_sym_6523).good
  obtain ⟨m1, aux_sym_1112⟩ := (aux_sym_7426 g M aux_sym_6523).pure.1.1.le
  have hR : aux_sym_3620.aux_sym_6058 R := s1.1
  have aux_sym_7579 : 65536 ≤ R := hR
  have g1 : g ≤ R := (Nat.le_add_right _ _).trans aux_sym_8806.2
  have r1 : r ≤ R := (Nat.le_add_left _ _).trans aux_sym_8806.2
  have h3 : 3 ∣ M := lv.aux_lem_104 three_pos (aux_sym_3620.aux_sym_8093 _ (by omega))
  have hb := ((S.C B.D).base M lv.1 h3).1
  obtain ⟨e, e1, ms⟩ := AuxNs893.S.aux_lem_19148 aux_sym_1009 ms g M aux_sym_6523 r R aux_sym_8806
  obtain ⟨G, g2, hG⟩ := aux_lem_173 (r := r) (B := B) a x₀ lv.1 (dvd_trans ⟨2, rfl⟩ hg.aux_sym_5190.2.1)
  have red : ∀ z ∈ B.X r, ∃ γ, aux_sym_2832.AuxNs3229 γ ∧ ∃ δ ∈ B.D.aux_sym_5807 3, aux_sym_10910 (F R) (aux_sym_192 γ δ z) := fun z m =>
    let ⟨γ, u, v⟩ := aux_sym_2832.aux_sym_6390.aux_lem_24070 a.G.f.fld_1768 a.l.aux_sym_1008 a.l.fld_164 a.l.fld_558 aux_sym_1009 m.1
    let ⟨δ, u', v'⟩ := (aux_sym_3843.red _ R s1).1 _ m.2
    ⟨γ, u, δ, u', v, v'⟩
  have q0 : R ≤ F^[3] R := aux_le_lem_8743 (m := 0) aux_sym_8744 (by norm_num) R
  have aux_sym_1323 : F R ≤ F^[3] R := aux_le_lem_8743 (m := 1) aux_sym_8744 (by norm_num) R
  have aux_sym_1492 : F (F R) ≤ F^[3] R := aux_le_lem_8743 (m := 2) aux_sym_8744 (by norm_num) R
  have aux_sym_4257 : F (E 9 (F R)) ≤ F^[3] R := aux_le_lem_9924 aux_sym_8744 (aux_le_lem_461 (m := 1) aux_sym_8744 (hR.mono lt.le) le_rfl)
  have aux_sym_9620 : ∀ k ≤ 999, E k R ≤ F R := fun k l => aux_le_lem_461 (m := 0) aux_sym_8744 hR le_rfl l
  have up : E 1 (F^[3] R) ≤ aux_sym_4729.aux_sym_8270 F R := (aux_le_lem_461 aux_sym_8744 (hR.mono q0) le_rfl).trans (aux_le_lem_8743 (n := 99) aux_sym_8744 (by norm_num) R)
  have h_step_12556 := (aux_sym_3843.nm.nm _ M R s1 ⟨lv.1, h3, m1.trans aux_sym_8806.1⟩).r
  refine ⟨?_, fun N => ?_⟩
  · obtain ⟨𝔥, T, t1, t2, aux_sym_9222⟩ := aux_sym_2832.aux_sym_6390.aux_lem_23065 a.G a.l D hR g1 r1
    have c := ((aux_sym_9620 9 (by norm_num)).trans aux_sym_1323).trans ((aux_sym_3620.aux_le_lem_6896 1 _).trans up)
    have aux_sym_3129 : B.D.y₀ ∈ B.D.X := N.AuxNs1064.aux_sym_3129
    refine ⟨(𝔥, ⊤), (T, B.D.y₀), ⟨t1, AuxNs1671.L.aux_lem_4089 ⟨t1.1, aux_sym_3129⟩, fun _ _ _ _ => trivial, L.aux_lem_29828⟩, ⟨aux_sym_2832.aux_lem_21235 t2 c, 1,
      le_trans (by omega) ((aux_sym_3620.aux_le_lem_6896 9 R).trans c), one_pos, fun v => ⟨v, trivial, fun _ _ => by simp⟩⟩, Set.ext fun z => ⟨fun m => ?_, ?_⟩⟩
    · obtain ⟨γ, u, T', v, w⟩ := aux_sym_9222.le m.1
      exact ⟨γ, u, 1, one_mem _, (T', z.2), ⟨v, AuxNs1671.L.aux_lem_4089 ⟨v.1, m.2⟩, L.aux_lem_29828⟩, Prod.ext w (aux_eq_lem_12840 _).symm⟩
    · rintro ⟨γ, u, δ, v, y, w, rfl⟩
      exact ⟨aux_sym_2832.aux_sym_9938 a.G a.l (aux_sym_2832.aux_sym_9218 a.l u) w.1.1, AuxStruct23.aux_sym_9938 x₀.lv v (AuxNs1671.L.aux_mem_lem_1638 w.1.1 w.2.1).2⟩
  obtain ⟨𝒩, n1, h_step_34408⟩ := aux_sym_3750 (b := F R) x₀ ms (fun y q => aux_lem_27223 a aux_sym_1009 aux_sym_1298 g r B _ (g1.trans lt.le) ft'.2 y q.1 q.2)
    (aux_sym_3843.red _ _ (aux_lem_30134 aux_sym_7098 (lt.le.trans (aux_sym_3620.aux_le_lem_6896 9 _)))).2.1 N
  have nu := fun w (hw : w ≤ F^[3] R * F^[3] R) => aux_sym_10951 (i := Fintype.card (aux_sym_9078.aux_sym_6119 g M)) (x := Fintype.card (aux_sym_2832.aux_sym_6554 r)) (hR.mono q0)
    (aux_sym_8806.2.trans q0) (s1.2.1.1.trans q0) (aux_sym_7098.2.1.1.trans q0) ((m1.trans aux_sym_8806.1).trans q0)
    (le_trans (by simpa [two_mul] using aux_sym_1112.trans aux_sym_8806.1) q0) (r1.trans q0) (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp)))
    ((e1.trans (aux_sym_9620 29 (by norm_num))).trans aux_sym_1323) aux_sym_4257 aux_sym_1492 (g2.trans_eq (by rw [Fintype.card_prod])) hw n1
  replace up := Nat.pow_le_pow_right (n := N + 2) (Nat.succ_pos _) up
  refine ⟨(card_le_lem_161 a x₀ hg hb aux_sym_8424 l1 red hG h_step_34408).trans ((Nat.le_succ _).trans ((nu 0 (Nat.zero_le _)).1.trans up)), fun Z h1 h2 c => ?_⟩
  have aux_sym_8367 := (f.spec.sub Z h1).1
  obtain ⟨P, p1, ⟨⟨k, p2, aux_sym_838⟩, -⟩, aux_sym_2364⟩ := AuxNs893.S.mvpoly_complex_ne_zero_of_scheme_lem fx f.model f.spec (mem_algebraicClosure_iff.2 f.alg) h1 rfl
    (card_le_of_complex_finset_lem_2 a x₀ hg hb aux_sym_8424 l1 red hG h_step_34408 aux_sym_2187 cn D (fun i => (f2 i).trans_lt lt) (by omega) aux_sym_8367.1 h2) c
  rw [Fintype.card_fun (α := aux_sym_2832.aux_sym_6554 r)] at p2
  exact ⟨P, p1, ⟨⟨k, p2.trans ((nu _ ((aux_sym_3620.aux_sym_8411.aux_le_lem_110 fx f.model aux_sym_8367).trans (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul (f1.trans q0) (h_step_12556.trans aux_sym_1323)))).2.trans up), aux_sym_838⟩, fun _ => trivial⟩, aux_sym_2364⟩
end AuxNs5875.aux_sym_235
