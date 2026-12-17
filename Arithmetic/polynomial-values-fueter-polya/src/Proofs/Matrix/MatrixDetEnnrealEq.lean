module

public import Proofs.Measure.MeasureMatrixFilter4
public import Proofs.Matrix.MatrixEnnrealCard
import Proofs.Matrix.MatrixDetLocalizationNeZero

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs2181
open AuxStruct26 AuxStruct26.Sub
variable (A : aux_sym_279) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem matrix_eq_lem_122 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toAuxStruct26.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) :
    X ⊓ aux_sym_254 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have hK := (A.pl ℓ).T.aux_sym_1331 (q • (1 : Matrix ι ι ℤ)) X hX ⊥ ((A.pl ℓ).T.bot_mem' ι)
  refine le_bot_iff.1 ((aux_iff_lem_1139 (padicValInt ℓ q) hK ((A.pl ℓ).T.bot_mem' ι)).1 ?_)
  rw [← A.aux_sym_3447 ℓ _ hK q hq, aux_eq_lem_13946]
  exact iff_of_matrix_lem_2.2 inf_le_right
theorem eq_of_matrix_lem_573 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X : (A.pl ℓ).T.toAuxStruct26.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ aux_sym_254 t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, e⟩ := matrix_lem_147 ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (matrix_eq_lem_122 A ℓ hq hX).le)
  rw [← e, ← aux_eq_lem_255]
  exact aux_lem_427 t bot_le
theorem eq_of_matrix_lem_924 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X Y : (A.pl ℓ).T.toAuxStruct26.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.eq_of_matrix_lem_661 t (eq_of_matrix_lem_573 A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem matrix_injective_of_det_lem {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := fun v w h =>
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [Matrix.mulVec_sub, h, sub_self]))
theorem of_matrix_det_lem_5 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toAuxStruct26.Sub ι} (hY : Y ∈ (A.pl ℓ).T.C ι)
    (h : Y ≤ (A.pl ℓ).T.o.pow ι) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) + (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (aux_lem_91 p h) (le_of_matrix_lem_94 p _),
    eq_of_matrix_lem_924 A ℓ (matrix_injective_of_det_lem hp) (aux_mem_lem_2553 _) hY]
theorem matrix_eq_lem_161 {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.aux_sym_3447 ℓ _ (aux_mem_lem_2553 _) q hq, ennreal_card_eq_lem_2 _ (Nat.cast_nonneg _)]
  simp
theorem matrix_lem_55 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} (U : M.Sub Unit) (i : ι) (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).aux_sym_254 (matrixDef_26 R fun _ => i) := by
  have hact : ∀ x : ι → M.W,
      aux_sym_47 M.W (Matrix.diagonal (Function.update 1 i q)) x = Function.update x i (q • x i) := fun x => by
    funext k
    by_cases hk : k = i <;> simp [aux_sym_9294, Matrix.diagonal_apply, hk]
  refine le_antisymm (le_inf (le_of_matrix_lem_94 _ _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun _ => x i, aux_lem_614.2 fun _ => aux_lem_614.1 hx i, ?_⟩
    funext u
    simp [aux_eq_lem_12521, aux_sym_324, aux_eq_lem_2384, hact]
  · rintro y ⟨hy, z, hz, e⟩
    refine ⟨Function.update y i (z ()), aux_lem_614.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · simpa [hk] using aux_lem_614.1 hz ()
      · simpa [hk] using aux_lem_614.1 hy k
    · have := congrFun e ()
      simp only [aux_eq_lem_12521, aux_sym_324, aux_eq_lem_2384, Pi.smul_apply] at this
      simp [hact, this]
theorem det_of_matrix_lem_15 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) = (padicValInt ℓ p.det : ℕ) := by
  have := Fact.mk ℓ.2
  have hmul : ∀ a b : Matrix ι ι ℤ, a.det ≠ 0 →
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map (a * b)) =
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a) +
          (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map b) := fun a b ha => by
    rw [← aux_eq_lem_195, of_matrix_det_lem_5 A ℓ ha ((A.pl ℓ).T.matrix_fld_28 b _ (aux_mem_lem_2553 _)) (le_of_matrix_lem_94 b _)]
  refine of_matrix_det_lem_34 (fun p => (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
    (padicValInt ℓ p.det : ℕ)) ?_ (fun i q hq => ?_) (fun i j c hij => ?_) (fun a b ha hb h h' => ?_)
    (fun c a hc ha h h' => ?_) hp
  · simp [Sub.aux_lem_78, AuxStruct318.aux_eq_zero_lem_1373]
  · have hsplit : matrixDef_26 ℤ (fun _ : Unit => i) * (matrixDef_26 ℤ fun _ : Unit => i).transpose = 1 :=
      matrix_eq_lem_219 (Function.injective_of_subsingleton _)
    rw [matrix_lem_55, AuxStruct318.fld_2898, ← AuxStruct318.eq_of_matrix_lem_12, aux_eq_lem_240 hsplit, matrix_eq_lem_161 A ℓ hq]
    simp [Finset.prod_update_of_mem]
  · have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    simp [aux_eq_lem_240 hinv, AuxStruct318.aux_eq_zero_lem_1373, Matrix.det_transvection_of_ne i j hij]
  · rw [hmul a b ha, h, h', Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have hc' : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    rw [← one_mul a, ← smul_mul_assoc, hmul _ a hc', h, Matrix.det_mul, padicValInt.mul hc' ha, Nat.cast_add] at h'
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h'

end aux_sym_4249.AuxNs2181
