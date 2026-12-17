import Proofs.MvPolynomial.MvpolyComplexDist2
import Proofs.Polynomial.PolyMatrixDetEq54
import Proofs.Complex.ComplexLe4

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.C
open Matrix aux_sym_6671 AuxNs1671 AuxNs1671.D AuxNs5875.aux_sym_235
open aux_sym_6671.aux_sym_2902.AuxNs2056 (eq_of_linear_map_lem_29)
open aux_sym_9078 (aux_sym_6975)
open aux_sym_4729 (aux_sym_4990 aux_sym_2788 aux_sym_6687 AuxStruct114 aux_sym_8270)
open aux_sym_3620 (E Le)
open AuxNs893.S (aux_sym_255 aux_sym_6979)
attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248
variable {F : ℕ → ℕ} {D : AuxStruct54} {R R' : ℕ}

theorem aux_lem_26632 (h : aux_sym_2788 D R) (l : R ≤ R') : aux_sym_2788 D R' := ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩,
  fun j => let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
variable (a : AuxStruct182)
include a
theorem aux_lem_20084 {P c y} (s : aux_sym_4990 R P) (h : D.aux_sym_22 P c y) (p : 0 < c) (l : c⁻¹ ≤ R) : aux_sym_6687 D R y :=
  have q := (inv_pos.2 p).trans_le l
  ⟨P, s, aux_lem_17362 a (one_div_pos.2 q) ((one_div _).le.trans (inv_le_of_inv_le₀ p l)) h⟩
theorem aux_lem_27223 (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) (G : AuxStruct114 F) : auxDef_9317 F := by
  have up : ∀ {R k y}, aux_sym_3620.aux_sym_6058 R → Le k (E 2 R) y → k ≤ 99 → y ≤ F R := fun b l o =>
    (aux_sym_3620.aux_sym_302 b (l.mono o)).trans (aux_le_lem_461 G (m := 0) b le_rfl)
  have A : ∀ {R y}, y ≤ R → Le 0 (E 2 R) y := fun l => .aux_decl_256 (aux_sym_3620.aux_sym_8093 2 l)
  have n1 : ∀ {R}, Le 0 R 1 := .aux_sym_373
  have aux_sym_6544 : ∀ {R}, Le 0 R 2 := .aux_sym_373
  refine ⟨fun D D' E' e R y y' p s s' ⟨P, u, v⟩ ⟨P', u', v'⟩ => ?_, fun g D _ π R τ s hg s2 aux_sym_9858 t => ?_⟩
  · have aux_sym_7579 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s.1)
    have ce : Le 1 (E 2 R) (Fintype.card (Fin D.n ⊕ Fin D'.n)) := (AuxNs893.S.ad (A s.2.1.1) (A s'.2.1.1)).aux_sym_224 (by simp)
    have nu := up s.1 (aux_sym_255 (AuxNs893.S.ad (aux_sym_6979 ce aux_sym_6544) n1) (A le_rfl)) (by norm_num)
    refine aux_lem_20084 a (P := ⟨aux_sym_2902.aux_sym_3452 e P.1 P'.1, aux_sym_2902.aux_sym_3452 e P⁻¹.1 P'⁻¹.1, by rw [aux_sym_2902.AuxStruct26.aux_eq_lem_13952, P.mul_inv, P'.mul_inv, aux_sym_2902.AuxStruct26.aux_eq_lem_6714],
      by rw [aux_sym_2902.AuxStruct26.aux_eq_lem_13952, P.inv_mul, P'.inv_mul, aux_sym_2902.AuxStruct26.aux_eq_lem_6714]⟩) (aux_lem_14130 (fun i j => ⟨aux_le_lem_5137 e (fun i j => (u i j).1) (fun i j => (u' i j).1) i j,
        aux_le_lem_5137 e (fun i j => (u i j).2) (fun i j => (u' i j).2) i j⟩) (aux_lt_lem_777 G R).le)
      (card_eq_lem_182 a.G.f.fld_92 p (one_div_pos.2 aux_sym_7579) P P' _ y y' rfl v v') (by positivity) ?_
    rw [inv_div, one_mul, div_div_eq_mul_div, div_one]
    exact_mod_cast nu
  · obtain ⟨b, rfl, h⟩ := eq_of_linear_map_lem_29 s
    have aux_sym_7579 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s2.1)
    obtain ⟨c₁, c1, c0, k₁⟩ := aux_sym_9078.aux_lem_20946 g (1 / R) (one_div_pos.2 aux_sym_7579) R s2.1 hg (by rw [one_div, inv_inv])
    obtain ⟨P, aux_sym_1323, aux_sym_1492⟩ := card_eq_lem_196 a h c0
    have cg : Le 2 (E 2 R) (Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) := (aux_sym_255 (AuxNs893.S.ad (A hg) (A hg)) (AuxNs893.S.ad (A hg) (A hg))).aux_sym_224 (by simp)
    have nu := up s2.1 (aux_sym_255 (aux_sym_255 (AuxNs893.S.ad (aux_sym_255 aux_sym_6544 (A hg)) aux_sym_6544) (AuxNs893.S.ad (aux_sym_6979 cg aux_sym_6544) n1)) (aux_sym_6979 (Le.aux_decl_256 (j := 0) le_rfl) aux_sym_6544)) (by norm_num)
    refine aux_lem_20084 a (aux_lem_14130 (aux_lem_28869 (x := R) P fun k i => ?_) (up s2.1 (AuxNs893.S.ad (aux_sym_255 (A s2.2.1.1).aux_lem_357
      (aux_sym_6979 (AuxNs893.S.ad (A le_rfl) n1) (A s2.2.1.1))) (AuxNs893.S.ad (A le_rfl) n1)) (by norm_num))) (aux_sym_1492 _ t.1 (k₁ _ t).1) (by positivity) ?_
    · obtain ⟨p, q, o⟩ := aux_sym_1323 k i
      obtain ⟨Q, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩ := aux_sym_9858 i p q
      rw [aux_sym_2902.AuxNs2056.aux_eq_lem_14652] at aux_sym_4882
      have := (aux_sym_1298 R (algebraMap ℚ ℂ (b i p q)) ⟨Q, aux_sym_9003, aux_sym_6212, aux_sym_2337, (Polynomial.aeval_algebraMap_apply ℂ _ Q).trans
        ((congrArg _ aux_sym_4882).trans (map_zero _))⟩).1
      rw [map_intCast, Complex.norm_intCast] at this
      rw [o]; exact_mod_cast this
    · rw [inv_div, div_eq_mul_inv, ← inv_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.2 c0).le c1 2) (by positivity)).trans (by exact_mod_cast nu)
theorem aux_lem_20726 : auxDef_12119 F := by
  rintro ms aux_sym_10256 G red ⟨r1, r2⟩ g r B R hg ⟨s1, s2, aux_sym_7098, aux_sym_9858⟩ N l p n1 h1 ⟨P, u, v⟩ h3 ⟨h4, N', h5, aux_sym_10106⟩
  have aux_sym_7579 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s1.1)
  have f1 := (aux_lt_lem_777 G R).le
  obtain ⟨e, he, ms⟩ := ms g r (1 / R) (one_div_pos.2 aux_sym_7579) R s1.1 (by omega) (by omega) (by rw [one_div, inv_inv])
  obtain ⟨H, L, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := ms _ _ N h1 h3.1 h4
  obtain ⟨w, hw⟩ := ((aux_sym_10256 _ _ _ (aux_sym_6671.L.aux_lem_4423 h3.2)).2.1 N').1 aux_sym_10106
  have aux_sym_3055 := (red B.E _ (aux_lem_26632 aux_sym_7098 (f1.trans (aux_lt_lem_777 G _).le))).2.1 _ _ N' w (r1 _ _ _ _ _ _ _ B.aux_sym_10405 (aux_lem_26632 s2 f1) (aux_lem_26632 s1 f1)
    (r2 g _ _ _ R _ B.aux_sym_10830 (by omega) s2 aux_sym_9858 h1.2.1) (aux_lem_20084 a (aux_lem_14130 u f1) v (one_div_pos.2 aux_sym_7579) (by
      rw [one_div, inv_inv]; exact Nat.cast_le.2 f1))) (aux_sym_6671.L.aux_lem_4423 h3.2) hw
  have e1 : 3 ^ e ≤ aux_sym_8270 F R := (aux_sym_3620.aux_sym_302 s1.1 ((aux_sym_6979 (Le.aux_sym_373 (j := 0)) (Le.aux_decl_256 (j := 0) he)).mono (by norm_num))).trans
    ((aux_le_lem_461 G (m := 0) s1.1 le_rfl).trans (aux_le_lem_8743 G (by norm_num) R))
  have e2 : F (F (F R)) ≤ aux_sym_8270 F R := aux_le_lem_8743 G (m := 3) (by norm_num) R
  have aux_sym_7858 : 2 ≤ aux_sym_8270 F R := le_trans (le_trans (by norm_num) s1.1) (aux_le_lem_8743 G (m := 0) (by norm_num) R)
  have aux_sym_755 := (Nat.lt_pow_self (by norm_num)).le.trans e1
  generalize aux_sym_8270 F R = C at *
  have k : ∀ (z : ℤ) (c d : ℕ), |z| ≤ (c * N ^ d : ℕ) → c ≤ C → d ≤ C → |(z : ℝ)| ≤ C * N ^ C := fun z c d h s t => by
    exact_mod_cast h.trans (Int.ofNat_le.2 (Nat.mul_le_mul s (Nat.pow_le_pow_right n1 t)))
  have y : ∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ C * N ^ C := fun z h => k z _ e (h.trans (by
    exact_mod_cast (Nat.pow_le_pow_left (show N + 2 ≤ 3 * N by omega) e).trans_eq (mul_pow _ _ _))) e1 aux_sym_755
  exact ⟨Sum.elim (fun x => H x.1 x.2.1 x.2.2) fun x => w x.1 x.2, Sum.rec (fun x => y _ (aux_sym_8407 _ _ _).1) fun x => k _ _ 2 ((aux_sym_3055 _ _).trans (by
      exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 2))) e2 aux_sym_7858,
    (congrArg (Submodule.span ℂ <| Set.range ·) (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans aux_sym_6691.symm,
    ⟨L, fun k i j => y _ (aux_sym_8407 k i j).2, aux_sym_5404⟩, N', hw⟩
end AuxNs5875.C
