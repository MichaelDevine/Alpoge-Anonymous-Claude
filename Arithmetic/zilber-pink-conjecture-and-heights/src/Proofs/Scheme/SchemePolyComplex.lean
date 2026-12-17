import Proofs.Scheme.SchemeIntermediateFieldMvpolyNeZero
import Proofs.MvPolynomial.MvpolyMatrixSubmodule87
import Proofs.General.AuxLemmas1497

set_option autoImplicit false
noncomputable section
namespace AuxNs893.S
open aux_sym_9078 aux_sym_2832 aux_sym_2832.aux_sym_3964
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248 Le)
attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248

section
variable {i j R a b : ℕ}
theorem ad (h : Le i R a) (h' : Le j R b) : Le (max i j + 1) R (a + b) :=
  (h.mono (le_max_left _ _)).add (h'.mono (le_max_right _ _))
theorem aux_sym_255 (h : Le i R a) (h' : Le j R b) : Le (max i j + 1) R (a * b) :=
  (h.mono (le_max_left _ _)).mul (h'.mono (le_max_right _ _))
theorem aux_sym_6979 (h : Le i R a) (h' : Le j R b) : Le (max i j + 2) R (a ^ b) :=
  (h.mono (le_max_left _ _)).pow (h'.mono (le_max_right _ _))
theorem aux_sym_1171 (k : ℕ) (h : Le i R a) : Le (k + i) R (aux_sym_8248 k a) := fun hR => (aux_sym_3620.aux_lem_19385 k (h hR)).trans (aux_sym_3620.aux_eq_lem_8616 _ _ _).le
theorem aux_sym_9569 (a N x : ℕ) : a * (N + 2) ^ x + 1 ≤ (N + 2) ^ (a + x) := by
  have h1 : a + 1 ≤ (N + 2) ^ a := Nat.lt_pow_self (by omega)
  have h2 : 1 ≤ (N + 2) ^ x := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  nlinarith
theorem aux_sym_2596 (n N e : ℕ) : (box n ((N + 2) ^ e)).card ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n)))) := by
  have := aux_sym_9569 2 N e
  rw [box, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, pow_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.pow_le_pow_left (by omega) _
end

def auxDef_3834 : Prop := ∀ g M, AuxNs34 6 g M → ∀ r R, aux_sym_9622 g r M R → ∃ e ≤ E 29 R, auxDef_5228 g r e
def auxDef_6252 : Prop := ∀ g M, AuxNs34 6 g M → ∀ r 𝔲 (D : AuxNs462 g r M 𝔲), D.Spec

theorem aux_lem_18042 (cn : mvpolyComplexDistDef_10) {g r M R : ℕ} (aux_sym_6523 : AuxNs34 6 g M) (aux_sym_8806 : aux_sym_9622 g r M R) (δ : ℕ) :
    mvpolyComplexDistDef_11 g r M δ (aux_sym_8248 (Fintype.card Empty + 40) (δ + 1 + Fintype.card Empty + E 9 R)) := fun L β S f Q a1 a2 a3 aux_sym_6438 => by
  obtain ⟨p, aux_sym_8407, -, -, T, d, aux_sym_6691, -, aux_sym_5404, -, -, aux_sym_9087, aux_sym_7089⟩ := cn g M aux_sym_6523 r R aux_sym_8806 δ 1 Empty L β 1 S (fun _ => Empty.elim) f Q one_pos
    le_rfl a1 a2 (fun p hp => ⟨⟨(a3 p hp).1.1, p, (a3 p hp).1, fun i j => by simp⟩, (a3 p hp).2.1, (a3 p hp).2.2 _,
      fun i => i.elim⟩) (by rw [Real.one_rpow, mul_one]; exact Nat.cast_lt.2 aux_sym_6438)
  exact ⟨p, aux_sym_8407, T, aux_sym_6691, aux_sym_5404, aux_sym_9087, fun t ht => ⟨(aux_sym_7089 t ht).1, _, (aux_sym_7089 t ht).2⟩⟩

theorem aux_lem_28877 {M : ℕ} (h : 0 < M) : ex (1 / (2 * M ^ 2)) ∈ F.aux_sym_4014 := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have hζ : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
    rw [aux_sym_2832.B.aux_lem_4512, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (mul_ne_zero two_ne_zero (pow_ne_zero 2 hM)), ex, mul_one, Complex.exp_two_pi_mul_I]
  exact mem_algebraicClosure_iff.2 ⟨_, (Polynomial.monic_X_pow_sub_C (1 : ℚ) (n := 2 * M ^ 2) (by positivity)).ne_zero, by
    rw [map_sub, map_pow, Polynomial.aeval_X, hζ, map_one, map_one, sub_self]⟩

theorem aux_sym_10951 {R R' Q n M i x r w e c z N B : ℕ} (hR : aux_sym_6058 R') (h : R ≤ R') (hQ : Q ≤ R') (hn : n ≤ R) (hM : M ≤ R) (hi : i ≤ R)
    (hr : r ≤ R) (hx : x ≤ r * r + 1) (he : e ≤ R') (hc : c ≤ i.factorial * (4 * M) ^ (x * i)) (hz : z = 0) (hw : w ≤ R)
    (hB : B ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n))))) : c * B + 1 ≤ (N + 2) ^ aux_sym_8248 99 R' ∧
      (w + 1) * (aux_sym_8248 (z + 40) (R + (4 * (n * n) + 1) * 2 + 1 + z + Q) * (i ^ x * (c * B))) + 1 ≤ (N + 2) ^ aux_sym_8248 99 R' := by
  subst hz
  have A : ∀ {a}, a ≤ R → Le 0 R' a := fun a => .aux_decl_256 (a.trans h)
  have n0 : Le 0 R' 0 := .aux_sym_373
  have n1 : Le 0 R' 1 := .aux_sym_373
  have aux_sym_6544 : Le 0 R' 2 := .aux_sym_373
  have aux_sym_9071 : Le 0 R' 4 := .aux_sym_373
  have aux_sym_822 : Le 2 R' x := (ad (aux_sym_255 (A hr) (A hr)) n1).aux_sym_224 hx
  have cg : Le 6 R' c := ((aux_sym_255 (A hi).aux_lem_357 (aux_sym_6979 (aux_sym_255 aux_sym_9071 (A hM)) (aux_sym_255 aux_sym_822 (A hi)))).aux_sym_224 hc).mono (by norm_num)
  have c2 := ad (A hn) (A hn)
  have ce : Le 98 R' _ := (aux_sym_255 (ad aux_sym_6544 (Le.aux_decl_256 (j := 0) he)) (aux_sym_255 (aux_sym_255 c2 c2) (aux_sym_255 c2 c2))).mono (by norm_num)
  have fin : ∀ a, Le 98 R' a → a * B + 1 ≤ (N + 2) ^ aux_sym_8248 99 R' := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hB)).trans ((aux_sym_9569 _ _ _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (h.add ce hR)))
  have aux_sym_1123 : Le 60 R' _ := (aux_sym_1171 (0 + 40) (ad (ad (ad (ad (A le_rfl) (aux_sym_255 (ad (aux_sym_255 aux_sym_9071 (aux_sym_255 (A hn) (A hn))) n1) aux_sym_6544)) n1) n0)
    (Le.aux_decl_256 (j := 0) hQ))).mono (by norm_num)
  generalize aux_sym_8248 (0 + 40) _ = K at aux_sym_1123 ⊢
  refine ⟨fin _ (cg.mono (by norm_num)), le_of_eq_of_le ?_
    (fin _ ((aux_sym_255 (ad (A hw) n1) (aux_sym_255 aux_sym_1123 (aux_sym_255 (aux_sym_6979 (A hi) aux_sym_822) cg))).mono (by norm_num)))⟩
  ring

theorem aux_lem_21109 (f : aux_sym_3620.aux_sym_4831) (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) (aux_sym_1009 : aux_sym_9078.N.aux_sym_7693) (aux_sym_7426 : auxDef_9242) (cn : mvpolyComplexDistDef_10) (al : auxDef_6252) (ms : auxDef_3834) :
    auxDef_13382 := fun g M lv r 𝔲 D R aux_sym_8806 N => by
  have aux_sym_6523 : AuxNs34 6 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨aux_sym_8806, f1, f2, -⟩ := aux_sym_8806
  have hg := (aux_sym_7426 g M aux_sym_6523).good
  obtain ⟨m1, aux_sym_1112⟩ := (aux_sym_7426 g M aux_sym_6523).pure.1.1.le
  have hR : aux_sym_6058 R := lv.aux_decl_868.mono (m1.trans aux_sym_8806.1)
  obtain ⟨e, e1, ms⟩ := ms g M aux_sym_6523 r R aux_sym_8806
  obtain ⟨Γ, g1, hΓ⟩ := (aux_decl_285 G l b).finset_card_le_lem_61 (g := g) (r := r) lv.1 (dvd_trans ⟨2, rfl⟩ hg.aux_sym_5190.2.1)
  have hs := al g M aux_sym_6523 r 𝔲 D
  have nu := fun w (hw : w ≤ R) => aux_sym_10951 (i := Fintype.card (aux_sym_6119 g M)) (x := Fintype.card (aux_sym_6554 r)) (hR.E 29) (aux_sym_3620.aux_le_lem_6896 29 R)
    (aux_sym_3620.aux_le_lem_9176 (show 9 ≤ 29 by norm_num) R) aux_sym_8806.2 (m1.trans aux_sym_8806.1) (by simpa [two_mul] using aux_sym_1112.trans aux_sym_8806.1)
    ((Nat.le_add_left _ _).trans aux_sym_8806.2) (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) e1
    (g1.trans_eq (by rw [Fintype.card_prod])) Fintype.card_empty hw (aux_sym_2596 (g + r) N e)
  have up : (N + 2) ^ aux_sym_8248 99 (E 29 R) ≤ (N + 2) ^ E 30 R :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (aux_sym_3620.aux_sym_302 (k := 29) hR fun _ => le_rfl)
  refine ⟨(card_le_lem_161 G l b aux_sym_1009 hg ms hΓ D N).trans ((Nat.le_succ _).trans ((nu 0 R.zero_le).1.trans up)), fun S h1 h2 c => ?_⟩
  have aux_sym_8367 := (hs.sub S h1).1
  obtain ⟨P, p1, ⟨⟨k, p2, aux_sym_838⟩, -⟩, aux_sym_2364⟩ := mvpoly_complex_ne_zero_of_scheme_lem f D.model hs (aux_lem_28877 lv.1) h1 rfl
    (card_le_of_complex_finset_lem_2 G l b aux_sym_1009 hg ms hΓ D (aux_lem_18042 cn aux_sym_6523 aux_sym_8806 _) (fun i => (f2 i).trans le_self_add) le_add_self aux_sym_8367.1 h2) c
  rw [Fintype.card_fun (α := aux_sym_6554 r)] at p2
  exact ⟨P, p1, ⟨⟨k, p2.trans ((nu _ ((aux_sym_3620.aux_sym_8411.aux_le_lem_110 f D.model aux_sym_8367).trans ((Fintype.card_fin _).trans_le f1))).2.trans up),
    aux_sym_838⟩, fun _ => trivial⟩, aux_sym_2364⟩

end AuxNs893.S
