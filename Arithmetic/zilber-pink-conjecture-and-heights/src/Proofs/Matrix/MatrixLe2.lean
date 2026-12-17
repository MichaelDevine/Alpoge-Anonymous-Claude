import Proofs.Matrix.MatrixMod43
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.MvPolynomial.MvpolyPolyFinset31
import Proofs.Matrix.MatrixSubmoduleComplex15
import Proofs.Polynomial.PolyMatrixDet93
import Proofs.Matrix.MatrixDetLinIndep8
import Proofs.Matrix.MatrixMod31
import Proofs.Matrix.MatrixDetNeZero
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5441
open Matrix AuxStruct26 AuxNs5161
open W (aux_sym_816 aux_sym_1372 aux_sym_11009 aux_sym_4831 matrixDef_334 auxDef_194 aux_sym_8415)
open aux_sym_10278 (aux_sym_9049 AuxNs2478 aux_sym_10258 aux_sym_3395 auxDef_3028 AuxNs6013)
variable {m X Y B : ℕ} {D D₀ : AuxStruct54} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ} {z : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ}
  {y : aux_sym_3583 D.n ℝ} {q : ℚ} {α : aux_sym_5046 D.n ℚ} {γ : aux_sym_5527 D.n} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}
theorem aux_le_lem_5163 (C : ℕ) : ∃ (u : ℕ → ℕ), aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 C) (aux_sym_4729.aux_sym_10314.aux_sym_326 3) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => C ≤ c ∧ Monotone u ∧ (∀ Y, C ≤ u Y ∧ Y + Y ≤ u Y ∧ Y * (Y * Y) * Y ≤ u Y ∧
    u (u (u (u Y))) ≤ (Y + 2) ^ c) ∧ ∀ {A Y c'}, A ≤ Y + Y → c' ≤ C → (A + 2) ^ c' ≤ u Y := by
  have p : ∀ {Y Y' a : ℕ}, Y' ≤ (Y + 2) ^ a → (Y' + Y' + 2) ^ (C + 4) ≤ (Y + 2) ^ ((a + 2) * (C + 4)) := fun {Y Y' a} h => by
    have : 0 < (Y + 2) ^ a := by positivity
    rw [pow_mul, pow_add (Y + 2) a]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (Y * Y), Nat.zero_le ((Y + 2) ^ a * (Y * Y + 4 * Y))]) _
  refine ⟨fun Y => (Y + Y + 2) ^ (C + 4), ((((1 + 2) * (C + 4) + 2) * (C + 4) + 2) * (C + 4) + 2) * (C + 4), ?_, fun a b h => Nat.pow_le_pow_left (by omega) _, fun Y => ⟨le_trans (by omega) (aux_sym_7990.aux_le_lem_10351 _ _),
    le_trans (by omega) (Nat.le_self_pow (by omega) _), le_trans ?_ (Nat.pow_le_pow_right (i := 4) (by omega) (by omega)),
    p (p (p (p (a := 1) (by rw [pow_one]; omega))))⟩, fun h k => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  · exact le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_left (show Y ≤ _ by omega) 4)
theorem aux_lem_22923 (aux_sym_9570 : auxDef_4023) (aux_sym_4960 : AuxNs6013) (aux_sym_6979 : auxDef_2938) (aux_sym_8370 : AuxNs1398) (aux_sym_7063 : AuxNs3838) (aux_sym_3984 : AuxNs2695) (aux_sym_7902 : auxDef_7525) (aux_sym_8229 : AuxNs1856) (aux_sym_3217 : AuxNs5313) (aux_sym_10903 : aux_sym_532.AuxNs1328) :
    AuxNs2844 := by
  intro D₀ y₀ t₀ cr
  obtain ⟨m₀, ρ₀, h_step_36782, a₀, z₀, e₀, aux_sym_10990, h_step_31829, sub⟩ := aux_sym_4729.aux_sym_10314.aux_exists_lem_378 cr
  choose H φ₀ c₀ y' s₀ h1 h2 h_step_39726 H₁ φ₁ c₁ e₁ h4 h5 aux_sym_10106 h7 h_step_6302 using sub
  replace h_step_31829 := h_step_31829.le
  replace h_step_39726 := fun i => (h_step_39726 i).le
  replace h_step_6302 := fun i j => (h_step_6302 i j).le
  refine .intro ⟨H, φ₀, c₀, y', s₀, fun i => ⟨h1 i, h2 i, fun j => ⟨_, _, _, h4 i j⟩⟩⟩ (b := aux_sym_4729.aux_sym_10314.aux_sym_6738.mono (j := 0) ⟨fun R s i =>
    ⟨h_step_39726 i R s.2, fun j => ⟨R, le_rfl, _, _, _, h4 i j, (h_step_6302 i j R s.2).1⟩⟩⟩ (Nat.zero_le _)) fun n => ?_
  have h_step_18614 : aux_sym_4729.aux_sym_10314.aux_sym_5701 ((aux_sym_4729.aux_sym_10314.aux_sym_5085 D₀ y₀ t₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)) (aux_sym_4729.aux_sym_10314.aux_sym_9732 ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀) 0 := ⟨fun R s => h_step_31829 R s.1.2⟩
  have h_step_37974 : aux_sym_4729.aux_sym_10314.aux_sym_5701 ((aux_sym_4729.aux_sym_10314.aux_sym_5085 D₀ y₀ t₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)) (aux_sym_4729.aux_sym_10314.aux_sym_10453 m₀) 0 := ⟨fun R s => (h_step_31829 R s.1.2).2.1⟩
  obtain ⟨c1, q, aux_sym_8370⟩ := aux_sym_8370 _ _ _ _ _ _ _ _ _ aux_sym_10990 (aux_sym_6979 _ _ _ _ _ _ _ _ _ aux_sym_10990) n
  obtain ⟨η, aux_sym_5940, aux_sym_3984⟩ := aux_sym_3984 _ _ _ _ _ _ _ _ _ aux_sym_10990
  obtain ⟨c2, _, -, aux_sym_3217⟩ := aux_sym_3217 _ _ _ aux_sym_10990.cut n
  choose aux_sym_10146 h_step_25928 aux_sym_7063 using fun m => (aux_sym_7063 n m).ex
  choose aux_sym_10046 h_step_30728 aux_sym_8229 using fun m => (aux_sym_8229 m).ex
  choose aux_sym_4544 h_step_33127 aux_sym_4960 using fun m => (det_ne_zero_lem_29 aux_sym_4960 m).ex
  choose aux_sym_6327 h_step_33965 aux_sym_10903 using fun i j => (aux_sym_10903 _ _ _ _ _ _ _ _ _ i _ _ _ _ _ j _ _ _ _ aux_sym_10990 (h1 i) (h2 i) (h4 i j) (h5 i j) (aux_sym_10106 i j) (h7 i j) n).ex
  replace h_step_33965 : ∀ i j, aux_sym_4729.aux_sym_10314.aux_sym_5701 ((aux_sym_4729.aux_sym_10314.aux_sym_5085 D₀ y₀ t₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_6327 i j)) (aux_sym_4729.aux_sym_10314.aux_sym_326 72) := fun i j => ⟨fun R s => (h_step_33965 i j).le R
    ⟨h_step_31829 R s.1.2, (h_step_39726 i R s.1.2).1, (h_step_39726 i R s.1.2).2.2.1, (h_step_6302 i j R s.1.2).1.1, (h_step_6302 i j R s.1.2).1.2.1, (h_step_6302 i j R s.1.2).2, s.2⟩⟩
  obtain ⟨C, hC⟩ := aux_sym_4729.aux_sym_10314.AuxNs1994.aux_le_lem_10215 ((aux_sym_4729.aux_sym_10314.aux_sym_5085 D₀ y₀ t₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)) (aux_sym_4729.aux_sym_10314.aux_sym_326 73) (fun x : Fin (m₀ * n + 1) × Fin 2 × Fin 2 =>
    c1 + c2 + aux_sym_10146 x.1 + aux_sym_10046 x.1 + aux_sym_4544 x.1 + aux_sym_6327 x.2.1 x.2.2 + (2 * (x.1 * (1 + x.1) + x.1) + 6) + 8 * x.1) fun _ => inferInstance
  obtain ⟨u, c, aux_sym_2428, aux_sym_1403, u1, aux_sym_8753⟩ := aux_le_lem_5163 C
  refine ⟨c, q, η, aux_sym_5940, fun D ι X t B s l aux_sym_10091 ex => ?_⟩
  clear h_step_31829 h_step_39726 h_step_6302 h_step_18614 h_step_37974 h_step_25928 h_step_30728 h_step_33127 h_step_33965
  obtain ⟨m, ρ, ψ, a, z, e, R, aux_sym_3262⟩ := aux_sym_8370 D ι X t s l aux_sym_10091 ex
  replace hC := fun i j => hC (⟨m, Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero fun z => aux_sym_10990.cut.aux_sym_10990.1.1
    (funext fun i => (i.cast z).elim0))).trans (aux_sym_3262.elim fun _ k => k.2.le.trans (Nat.mul_le_mul_left _ l)))⟩, i, j)
  have hc := hC 0 0
  simp only at hC hc
  obtain ⟨-, -, aux_sym_5955, aux_sym_3217⟩ := aux_sym_3217 D ι X t s l aux_sym_10091 ex
  have aux_sym_2778 := (u1 (X + B)).2.1
  have y2 := (u1 (u (X + B))).2.1
  have h_step_28263 := (u1 (u (u (X + B)))).2.1
  have aux_sym_9215 := (u1 (u (X + B))).1
  have fin : ∀ T {k}, k ≤ C → (u (u (u (X + B))) + 2) ^ k ≤ (X + B + T + 2) ^ c := fun T k h => (aux_sym_8753 (Nat.le_add_right _ _) h).trans
    ((aux_sym_1403 (aux_sym_1403 (aux_sym_1403 (aux_sym_1403 (Nat.le_add_right _ T))))).trans (u1 _).2.2.2)
  replace R := aux_lem_32763 R (aux_sym_8753 (Y := X + B) (by omega) (by omega))
  replace aux_sym_3262 := aux_lem_13528 aux_sym_3262 (aux_sym_8753 (Y := X + B) (by omega) (by omega))
  replace aux_sym_10091 := aux_lem_22153 aux_sym_10091 (show X ≤ u (X + B) by omega)
  have p := R.pair.1
  obtain ⟨-, -, h_step_24563, h_step_4896⟩ := aux_sym_7063 m D _ _ _ _ _ _ _ _ _ l R
  obtain ⟨w, aux_sym_3055, aux_sym_7902⟩ := (aux_sym_7902 n m).choose_spec D _ _ _ _ _ _ _ _ _ l R aux_sym_5955
  obtain ⟨g', aux_sym_7426, σ, Z, aux_sym_7014, aux_sym_8229⟩ := aux_sym_8229 m ψ a _ w p.cm.1 p.cm.2.1 p.cm.2.2.1 p.cm.2.2.2.1 R.den.2.1 R.den.2.2.1 R.den.2.2.2.1
    R.den.2.2.2.2.1 aux_sym_3055 ⟨_, aux_sym_6886 R R.cut.2.1, (aux_sym_6480 R R.cut.2.1).trans (mul_neg _ _)⟩
  obtain ⟨g, hg⟩ := aux_lem_368 (p.inv 0).2.2.2.1 p.cm.1 p.cm.2.1 (p.inv 0).2.2.2.2.1
  have rk : ∀ i, (e i).rank = 2 * g := Fin.forall_fin_two.2 ⟨by omega, by rw [← p.cross.1]; omega⟩
  have aux_sym_9866 := rank_le_width (e 0)
  choose α hα using fun i => aux_decl_327 aux_sym_9570 s B (t i)
  have key : ∀ i l, aux_sym_10258 D B (t i) l → ∃ e' S S', aux_sym_1065 ρ ψ a (aux_sym_1372 (α i l)) (e i) e' ∧ matrixDef_334 (u (u (X + B))) e' ∧ (∀ γ ∈ D.aux_sym_5807 3,
      aux_sym_3395 γ * α i l * t i * (α i l)⁻¹ = α i l * t i * (α i l)⁻¹ * aux_sym_3395 γ → aux_sym_1065 ρ ψ a (aux_sym_1372 (aux_sym_3395 γ * α i l)) (e i) e') ∧
      AuxNs34 ρ ψ a e' z e (aux_sym_816 ι y₀) q i l ∧ aux_sym_7528 (g := g + g') (g' := g') ψ e' S S' ∧ aux_sym_9049 (u (u (u (X + B)))) S ∧ aux_sym_9049 (u (u (u (X + B)))) S' :=
    fun i l h => by
    obtain ⟨e', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h_step_24563 B _ i (hα i l h).1
    have o := ((aux_sym_3217 i).2.2.2.2 B l h).1
    have V := aux_sym_326 R (hα i l h).1 (hα i l h).2.1 ⟨⟨isUnit_det_of_right_inverse (aux_sym_7990.aux_lem_153 o).e, (aux_sym_7990.aux_lem_153 o).h⟩, o.2.2.2⟩ aux_sym_8407
    replace aux_sym_6691 := aux_lem_17863 aux_sym_6691 (aux_sym_8753 (Y := u (X + B)) (by omega) (by omega))
    obtain ⟨S, S', F, d, d'⟩ := aux_sym_4960 m ψ e' g g' _ p.cm.1 p.cm.2.1 (aux_lem_17863 R.den.2.1 (by omega)) (aux_lem_17863 R.den.2.2.1 (by omega)) aux_sym_6691 V.id.1
      V.id.2.1 (V.id.2.2.2.trans (rk i))
    exact ⟨e', S, S', aux_sym_8407, aux_sym_6691, aux_sym_5404, V, F, aux_lem_17863 d (aux_sym_8753 (by omega) (by omega)), aux_lem_17863 d' (aux_sym_8753 (by omega) (by omega))⟩
  choose! e' S S' aux_sym_5336 aux_sym_5555 aux_sym_3657 V F aux_sym_9236 aux_sym_4183 using key
  refine ⟨g + g', by omega, α, fun i l k => aux_sym_5344 (S i l) (S' i l) (ρ k, 0), fun i l => aux_sym_323 ρ z (S i l) (S' i l) (σ i), fun l T x h k => ?_,
    fun i l h => ⟨(hα i l h).1, (hα i l h).2.1, ?_, fun γ aux_sym_8265 T y f k => ?_, fun H' φ ι' s' B' j l' aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 aux_sym_4226 => ?_⟩⟩
  · have hx : ∀ i, x ∈ aux_sym_4831 D (aux_sym_1372 (l i)) := fun i => ⟨k.1.1.1, k.2.1 i⟩
    have r := aux_sym_3984 D ι _ t m ρ ψ a z e q aux_sym_10091 ex R aux_sym_3262 B T (fun i => α i (l i)) l (fun i => e' i (l i)) x
      (fun i => ⟨(hα i _ (h i)).1, (hα i _ (h i)).2.1, aux_sym_5336 i _ (h i)⟩) k
    choose f f1 using fun i => ((V i _ (h i)).mv x (hx i)).1
    obtain ⟨φ, φ', a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := aux_sym_8229 _ _ (fun i => e' i (l i)) _ (aux_sym_6886 R k.1.1.1) (aux_lem_18619 p (.refl _) (aux_lem_7826 p x).symm).symm
      (aux_iff_lem_1478.1 (aux_lem_1717 p x)) (fun i => let ⟨_, b, c, d, _⟩ := (V i _ (h i)).mv x (hx i); let ⟨b', c', d', _⟩ := (V i _ (h i)).id
        ⟨b', c', d', aux_sym_5555 i _ (h i), c.symm, b, d⟩) (by rw [(V _ _ (h 0)).id.2.2.2, (V _ _ (h 1)).id.2.2.2, rk, rk]) r (aux_sym_7902 f _ x f1 r)
    have aux_sym_2758 : ∀ i, fromBlocks (e' i (l i)) 0 0 (1 : aux_sym_9078.AuxNs196 g' ℚ) * fromBlocks (e' i (l i)) 0 0 1 = fromBlocks (e' i (l i)) 0 0 1 :=
      fun i => by simp [fromBlocks_multiply, (V i _ (h i)).id.1]
    have b := aux_sym_8753 (A := u (X + B) + u (u (X + B))) (Y := u (u (X + B))) (c' := aux_sym_10046 m) (by omega) (by omega)
    refine ⟨_, aux_lem_19258 R (V _ _ (h 0)) (F _ _ (h 0)) (aux_sym_7014 0).1 (V _ _ (h 1)) (F _ _ (h 1)) (aux_sym_7014 1).1 (hx 0) (hx 1) (aux_sym_9236 _ _ (h 1)) (aux_sym_4183 _ _ (h 0))
      (aux_lem_17863 a1 b) a2 (by rw [a3, ← mul_assoc, ← mul_assoc, aux_sym_2758]) (by rw [a3, mul_assoc, aux_sym_2758]) aux_sym_6438 ?_
      (aux_sym_6135.trans (by exact_mod_cast b)) (fin T (by omega))⟩
    rw [aux_sym_3866, mul_assoc, mul_nonsing_inv_cancel_left _ _ (by
      rw [det_fromBlocks_zero₂₁, ← J_transpose, det_transpose]; exact p.cm.2.1.isUnit.mul (isUnit_det_J _ _))]
  · obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := (aux_sym_3217 i).2.2.2.2 B l h
    have := aux_sym_8753 (A := X + B) (Y := X + B) (c' := c2) (by omega) (by omega)
    have b := aux_sym_8753 (A := u (X + B)) (Y := u (u (X + B))) (c' := aux_sym_10046 m) (by omega) (by omega)
    exact aux_sym_3836 R (V i l h) (F i l h) (aux_sym_7014 i).1 ⟨aux_sym_9003, aux_sym_6212, aux_lem_17863 aux_sym_2337 (by omega)⟩ (aux_sym_9236 i l h) (aux_sym_4183 i l h) (by omega) (aux_sym_7014 i).2.1
      (fun A v => ⟨((aux_sym_7014 i).2.2 A v).1.trans (by exact_mod_cast b), ((aux_sym_7014 i).2.2 A v).2⟩) (fin 0 (by omega))
  · have h' := aux_lem_31219 aux_sym_10278.A.aux_decl_187 aux_sym_9570 s aux_sym_8265 h
    obtain ⟨γ', m', v⟩ := (hα i l h).2.2 γ aux_sym_8265
    obtain ⟨A, a1, a2, a3, aux_sym_6438⟩ := h_step_4896 γ aux_sym_8265
    have o := aux_sym_7990.aux_decl_695 (hα i _ h').1.1
    have b := aux_sym_8753 (A := u (X + B)) (Y := u (X + B)) (c' := aux_sym_10146 m) (by omega) (by omega)
    have := aux_sym_3657 i _ h' γ' m' (by
      rw [← (hα i _ h').2.1, mul_assoc _ (α i _) _⁻¹, o, mul_one, ← v, mul_assoc (aux_sym_3395 γ) (α i l), ← (hα i l h).2.1, ← mul_one (aux_sym_3395 γ'), ← o,
        ← mul_assoc (aux_sym_3395 γ'), ← v]
      simp only [mul_assoc, ← mul_assoc (aux_sym_3395 γ⁻¹), (aux_eq_lem_12538 γ).2, one_mul])
    rw [← v, aux_eq_lem_1740] at this
    have hy := aux_mem_lem_43 aux_sym_8265 (show y ∈ aux_sym_4831 D (aux_sym_1372 l) from ⟨k.1, f⟩)
    rw [← aux_sym_6759] at hy ⊢
    exact aux_sym_9676 R (V i l h) (F i l h) (aux_sym_7014 i).1 (V i _ h') (F i _ h') ⟨k.1, f⟩ hy (aux_sym_9236 i _ h') (aux_sym_4183 i l h) (aux_lem_17863 (aux_sym_5555 i l h) (by omega)) a1
      ((add_le_add_left a2 _).trans (by exact_mod_cast (by omega : (u (X + B) + 2) ^ aux_sym_10146 m + (g' + g') ≤ u (u (u (X + B)))))) a3
      (fun x => (aux_sym_6438 x).trans (by rw [← aux_sym_6759]; rfl)) (aux_sym_5336 i l h) this (fin T (by omega))
  obtain ⟨d₀, d0, d1, aux_sym_10903⟩ := aux_sym_10903 i j D ι (u (u (X + B)) + B') t m ρ ψ a z e q _ l _ H' φ ι' s' l' ‹_› (aux_lem_22153 aux_sym_10091 (by omega)) ex
    (aux_lem_32763 R (by omega)) (aux_lem_13528 aux_sym_3262 (by omega)) ⟨(hα i l h).1.1, (hα i l h).1.2.1, aux_lem_17863 (hα i l h).1.2.2 (by omega)⟩ (hα i l h).2.1
    (aux_sym_5336 i l h) (aux_lem_17863 (aux_sym_5555 i l h) (by omega)) aux_sym_8407 aux_sym_6691 aux_sym_5404 (aux_lem_22153 aux_sym_9087 (by omega)) aux_sym_7089 (aux_lem_30871 aux_sym_4226 (by omega))
  obtain ⟨d, d2, d3⟩ := aux_decl_321 R (V i l h) (F i l h) (aux_sym_7014 i).1 (aux_sym_9236 i l h) (aux_sym_4183 i l h) ((Set.image_mono fun _ v => And.left v).trans aux_sym_8407.aux_sym_4418.le) d0
    fun N G n0 => aux_sym_10903 N G _ n0 rfl
  have v1 := aux_sym_1403 (aux_sym_1403 (Nat.le_add_right (X + B) B'))
  have v2 := (u1 (X + B + B')).2.1
  have v3 := (u1 (u (X + B + B'))).2.1
  have aux_sym_5719 := (u1 (u (u (X + B + B')))).1
  have := hC i j
  exact ⟨d, d2.trans ((Nat.mul_le_mul (Nat.mul_le_mul (d1.trans (aux_sym_8753 (by omega) (by omega))) (Nat.mul_le_mul (aux_sym_1403 v1) (aux_sym_1403 v1)))
    (by omega)).trans ((u1 _).2.2.1.trans (u1 _).2.2.2)), d3⟩
end aux_sym_6671.aux_sym_6529.AuxNs5441
