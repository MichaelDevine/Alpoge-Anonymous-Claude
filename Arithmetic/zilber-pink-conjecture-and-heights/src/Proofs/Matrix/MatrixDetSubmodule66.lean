import Proofs.IntermediateField.IntermediateFieldPolyMatrix28
import Proofs.MvPolynomial.MvpolyMatrixDet191
import Proofs.MvPolynomial.MvpolyMatrixFinrank28
import Proofs.Matrix.MatrixFinrankComplex5
import Proofs.MvPolynomial.MvpolyMatrixRingHom40
import Proofs.Matrix.MatrixComplexFinset22

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_10314.AuxNs674
open aux_sym_6671 Matrix
open aux_sym_6671.W (aux_sym_816 aux_sym_8415 auxDef_194)
open K (aux_sym_2733 aux_sym_5)
open aux_sym_6445.AuxNs674 (aux_decl_721 of_complex_lem_585 aux_lem_1680)
variable {D : AuxStruct54} {R : ℕ}
theorem aux_lem_20818 (p : 0 < R) (k : |(aux_sym_9261 D.L ℤ).det| ≤ R) : aux_sym_8415 D D 1 R R :=
  ⟨⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _),
    fun x => by rw [one_mul, mul_one, one_mulVec], fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) L.aux_eq_lem_4667).trans (one_mulVec y)) m, k,
    fun x _ => Submodule.subset_span ⟨1, x, fun _ => (one_mul _).trans (mul_one _).symm, by rw [one_mulVec, one_mulVec]⟩⟩

variable [Sc] {F : ℕ → ℕ}
variable (F) in
def Top : Prop := ∀ h ≤ 104, ∀ R, aux_sym_6058 R → aux_sym_8743 (aux_sym_326 h) R ≤ F R
variable (K : Top F)
include K
theorem aux_lem_26241 (h : aux_sym_10278.AuxNs6295) : AuxNs4685.auxDef_1854 F := fun D R s a =>
  ((h D a D.n).aux_sym_249 ⟨aux_iff_lem_965.2 s, s.2.1.1⟩).imp fun _ u => ⟨le_trans u.1 (K 48 (by omega) R s.1), u.2⟩
theorem aux_sym_289 (h : aux_sym_10278.AuxNs1541) : AuxNs4685.auxDef_10588 F := fun n R b l =>
  ((h n).aux_sym_249 ⟨l, trivial⟩).imp fun _ u => ⟨le_trans u.1 (K 56 (by omega) R b), u.2⟩
variable (g : AuxStruct114 F) (emb : aux_sym_10278.AuxNs6125) (aux_sym_4091 : aux_sym_10278.AuxNs3214) (aux_sym_1754 : aux_sym_7303.AuxNs3440)
include g emb aux_sym_4091 aux_sym_1754
theorem aux_sym_3395 (c : aux_sym_5021.AuxNs363 R D) (k : |(aux_sym_9261 D.L ℤ).det| ≤ R) : aux_sym_6445.aux_sym_6222 (aux_sym_8270 F) D R := by
  obtain ⟨y, t, c⟩ := c
  obtain ⟨cr, aux_sym_3459⟩ := aux_lem_26595 c
  have aux_sym_1771 : aux_sym_10278.AuxNs200 D y t := let ⟨_, _, _, _, _, _, d⟩ := cr; d.cut
  have sd := aux_iff_lem_965.1 aux_sym_3459.1.1.1
  have n : D.n ≤ R := sd.2.1.1
  have aux_sym_8801 : R ≤ F R := (aux_sym_4729.K.P.aux_le_lem_2368 9 R).trans (g.le R)
  have aux_sym_10091 := aux_lem_20818 (lt_of_lt_of_le (by decide) sd.1) k
  have ex : W.aux_sym_2678 D 1 t t := fun i => ⟨(mul_one _).trans (one_mul _).symm, (aux_sym_1771.inv i).2.2.1⟩
  obtain ⟨c₁, l₁, h₁⟩ := (aux_sym_4091 D y t aux_sym_1771 D.n).aux_sym_249 ⟨aux_sym_3459.1, n, trivial⟩
  obtain ⟨c₃, l₃, h₃⟩ := (aux_sym_1754 D y t cr D.n).aux_sym_249 ⟨aux_sym_3459, n, trivial⟩
  obtain ⟨w₀, l₀, aux_sym_6643, h₃⟩ := h₃.aux_sym_249 ⟨aux_sym_3459, n, trivial⟩
  replace l₀ : w₀ ≤ F R := le_trans l₀ (K 104 (by omega) R sd.1)
  obtain ⟨c₂, l₂, h₂⟩ := (emb w₀ aux_sym_6643 D y t aux_sym_1771 D.n).aux_sym_249 (R := F R) ⟨(aux_sym_1100 D y t).mono aux_sym_3459.1 aux_sym_8801, n.trans aux_sym_8801, l₀⟩
  replace l₁ : c₁ ≤ F R := le_trans l₁ (K 56 (by omega) R sd.1)
  replace l₃ : c₃ ≤ F R := le_trans l₃ (K 104 (by omega) R sd.1)
  replace l₂ : c₂ ≤ F (F R) := le_trans l₂ (K 56 (by omega) _ (le_trans sd.1 aux_sym_8801))
  obtain ⟨⟨_, _, h₁⟩, _, _, h₂⟩ := And.intro h₁.aux_sym_6542 h₂.aux_sym_6542
  replace h₁ := h₁ D 1 R t aux_sym_1771.aux_sym_10990.1 le_rfl aux_sym_10091 ex
  replace h₂ := h₂ D 1 R t aux_sym_1771.aux_sym_10990.1 le_rfl aux_sym_10091 ex
  replace h₃ := h₃ D 1 R t aux_sym_1771.aux_sym_10990.1 le_rfl aux_sym_10091 ex
  have N : ∀ B, R ≤ B → ∀ a ≤ B, (R + B + a + 2) ^ c₁ ≤ aux_sym_8270 F B ∧ (R + a + 2) ^ c₂ ≤ aux_sym_8270 F B ∧ ∀ w ≤ (R + a + 2) ^ c₂,
      (R + a + w + 2) ^ c₃ ≤ aux_sym_8270 F B ∧ A 1 ((R + a + w + B + 2) ^ c₃) ≤ aux_sym_8270 F B := fun B b a l => by
    obtain ⟨s, e, -, aux_sym_6198⟩ := aux_decl_721 g (le_trans sd.1 b)
    have : aux_sym_2733 s B 0 := ⟨(e 0).ge⟩
    have : aux_sym_2733 s R 0 := ⟨b.trans (e 0).ge⟩
    have : aux_sym_2733 s a 0 := ⟨l.trans (e 0).ge⟩
    have : aux_sym_2733 s c₁ 1 := ⟨l₁.trans ((g.mono b).trans (e 1).ge)⟩
    have : aux_sym_2733 s c₃ 1 := ⟨l₃.trans ((g.mono b).trans (e 1).ge)⟩
    have : aux_sym_2733 s c₂ 2 := ⟨l₂.trans ((g.mono (g.mono b)).trans (e 2).ge)⟩
    rw [show aux_sym_8270 F B = s.aux_sym_326 99 from (e 99).symm]
    refine ⟨aux_sym_5 s _ _, aux_sym_5 s _ _, fun w u => ?_⟩
    have : aux_sym_2733 s w 3 := ⟨u.trans (aux_sym_5 s _ _)⟩
    exact ⟨aux_sym_5 s _ _, (ack_mono_right 6 (aux_sym_5 s _ 9)).trans ((aux_sym_6198 1 9 1 (by omega)).trans s.up)⟩
  refine ⟨t 0, fun B b => ⟨fun Γ j l f u v => h₁ Γ B j _ f u (N B b j l).1 v, fun M L => ?_⟩⟩
  obtain ⟨w, d, em⟩ := h₂ M L.1 L.2.1
  refine ⟨w, fun r z u v => of_complex_lem_585 (em r z u v) (N B b M L.2.2).2.1, fun B' b' => ?_⟩
  obtain ⟨r, z, w', v, li, sp, u, nz, p⟩ := h₃ M w B' L.1 L.2.1 d
  have E := em r z li sp
  have lw := le_of_add_le_left E.pos.2.2.2.2
  refine ⟨r, z, w', v, li, sp, u.trans ((N B b M L.2.2).2.2 w lw).1, nz, fun l x a1 a2 a3 aux_sym_6438 => ?_⟩
  obtain ⟨z0, s, s0, q⟩ := p l x a1 a2 a3 aux_sym_6438 (aux_sym_7188.K.aux_sym_1398 E a3.1.1)
  exact aux_lem_1680 ⟨z0, s, s0, fun i => aux_sym_7303.P.aux_decl_274 (q i) (le_of_eq (by push_cast; rfl))⟩ ((N B' (le_trans b b') M (L.2.2.trans b')).2.2 w lw).2
theorem aux_lem_9555 {E : ℕ → ℕ} (e : ∀ R, E R ≤ F R) (aux_sym_4837 : aux_sym_5021.auxDef_479 E) : aux_sym_6445.auxDef_5586 (aux_sym_8270 F) := fun D R s h => by
  have l : E R ≤ aux_sym_8270 F R :=
    (e R).trans (Function.monotone_iterate_of_id_le (fun x => (aux_sym_4729.K.P.aux_le_lem_2368 9 x).trans (g.le x)) (show 1 ≤ 99 by omega) R)
  by_cases c : ∃ g m, Nonempty (aux_sym_2281.aux_sym_280 D.L D.y₀ g m)
  · obtain ⟨a, a1, m, m1, c, c1, c2, aux_sym_10146⟩ := aux_sym_4837.2 D R s h c
    exact .inl ⟨a, a1.trans l, m, m1.trans l, c, fun i j k => aux_sym_8505 (c1 i j k) l, fun i j k => aux_sym_8505 (c2 i j k) l,
      fun i => aux_sym_8505 (aux_sym_10146 i) l⟩
  obtain ⟨D', ι, X, x, ⟨-, -, _, ⟨sd, -⟩, -⟩, cr, b, q⟩ := aux_sym_4837.1 D R s h c
  have k := b.2.2.2.2.1.trans (Nat.cast_le.2 x)
  obtain ⟨t, z⟩ := aux_sym_3395 K g emb aux_sym_4091 aux_sym_1754 cr k
  obtain ⟨_, _, _, _, _, _, _, _, ⟨d, -⟩, -⟩ := cr
  exact .inr ⟨D', ι, aux_iff_lem_965.1 ((aux_sym_10453 D').mono (aux_iff_lem_965.2 sd) l), d.cut.aux_sym_10990.1, fun i j => aux_sym_8505 (q i j) l,
    ⟨aux_sym_6529.aux_sym_7990.aux_lem_9774 b.1 (le_trans (le_trans (by decide) sd.1) l), b.2.1, b.2.2.1, b.2.2.2.1, k.trans (Nat.cast_le.2 l), b.2.2.2.2.2⟩,
    t, fun B u => z B (le_trans l u)⟩

omit K g emb aux_sym_4091 aux_sym_1754 [Sc]
theorem aux_lem_10807 (g : AuxStruct114 F) (i : ℕ) : AuxStruct114 (aux_sym_8270^[i] F) ∧ ∀ R, F R ≤ aux_sym_8270^[i] F R := by
  have l : ∀ R, F R ≤ F^[99 ^ i] R :=
    Function.monotone_iterate_of_id_le (fun x => (aux_sym_4729.K.P.aux_le_lem_2368 9 x).trans (g.le x)) (Nat.one_le_pow i 99 (by decide))
  rw [aux_lem_14892]
  exact ⟨⟨g.mono.iterate _, fun R => (g.le R).trans (l R)⟩, l⟩
theorem aux_lem_4439 (g : AuxStruct114 F) {i : ℕ} (l : 728 ≤ i) : @Top (aux_sym_43 g) (aux_sym_8270^[i] F) := fun _ _ R _ => aux_le_lem_1290 g (by omega) R
theorem aux_lem_6310 (g : AuxStruct114 F) (h : @aux_sym_10278.AuxNs6295 (aux_sym_43 g)) : AuxNs4685.auxDef_1854 (aux_sym_8270^[784] F) := @aux_lem_26241 (aux_sym_43 g) _ (aux_lem_4439 g (by omega)) h
theorem aux_lem_27772 (g : AuxStruct114 F) (h : @aux_sym_10278.AuxNs1541 (aux_sym_43 g)) : AuxNs4685.auxDef_10588 (aux_sym_8270^[784] F) := @aux_sym_289 (aux_sym_43 g) _ (aux_lem_4439 g (by omega)) h
theorem aux_lem_23629 (g : AuxStruct114 F) (emb : @aux_sym_10278.AuxNs6125 (aux_sym_43 g)) (aux_sym_4091 : @aux_sym_10278.AuxNs3214 (aux_sym_43 g)) (aux_sym_1754 : @aux_sym_7303.AuxNs3440 (aux_sym_43 g)) (aux_sym_4837 : aux_sym_5021.auxDef_479 F) :
    aux_sym_6445.auxDef_5586 (aux_sym_8270^[784] F) := (congrArg aux_sym_6445.auxDef_5586 (Function.iterate_succ_apply' aux_sym_8270 783 F)).mpr
  (@aux_lem_9555 (aux_sym_43 g) _ (aux_lem_4439 g (by omega)) (aux_lem_10807 g 783).1 emb aux_sym_4091 aux_sym_1754 _ (aux_lem_10807 g 783).2 aux_sym_4837)

end aux_sym_4729.aux_sym_10314.AuxNs674
