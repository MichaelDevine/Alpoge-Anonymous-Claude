module

public import Proofs.Measure.MeasureMatrixFilter4
public import Proofs.Matrix.MatrixEnnrealCard2
import Proofs.Matrix.MatrixDetRingHomNeZero4

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs2181
open AuxStruct26 AuxStruct26.Sub
variable (A : aux_sym_279) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem matrix_eq_lem_122 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toAuxStruct26.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ aux_sym_254 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have h0 := (A.pl ℓ).T.bot_mem' ι
  have hK := (A.pl ℓ).T.aux_sym_1331 (q • (1 : Matrix ι ι ℤ)) X hX ⊥ h0
  refine le_bot_iff.1 ((aux_iff_lem_1139 (padicValInt ℓ q) hK h0).1 ?_)
  rw [← A.aux_sym_3447 ℓ _ hK q hq, aux_eq_lem_13946]
  exact (aux_lem_91 _ inf_le_right).trans (le_of_matrix_lem_3 _ _)

theorem eq_of_matrix_lem_573 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X : (A.pl ℓ).T.toAuxStruct26.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ aux_sym_254 t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, hst⟩ := matrix_lem_147 ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (matrix_eq_lem_122 A ℓ hq hX).le)
  rw [← hst, ← aux_eq_lem_255]
  exact aux_lem_427 t bot_le

theorem eq_of_matrix_lem_924 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X Y : (A.pl ℓ).T.toAuxStruct26.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.eq_of_matrix_lem_661 t (eq_of_matrix_lem_573 A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem matrix_injective_of_det_lem {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := by
  intro v w h
  by_contra hvw
  refine hp (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v - w, sub_ne_zero.2 hvw, ?_⟩)
  rw [Matrix.mulVec_sub, h, sub_self]

theorem of_matrix_det_lem_5 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toAuxStruct26.Sub ι}
    (hY : Y ∈ (A.pl ℓ).T.C ι) (h : Y ≤ (A.pl ℓ).T.o.pow ι) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) +
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (aux_lem_91 p h) (le_of_matrix_lem_94 p _),
    eq_of_matrix_lem_924 A ℓ (matrix_injective_of_det_lem hp) (aux_mem_lem_2553 _) hY]

theorem matrix_eq_lem_161 {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.aux_sym_3447 ℓ _ (aux_mem_lem_2553 _) q hq, ennreal_card_eq_lem_2 _ (Nat.cast_nonneg _)]
  simp

theorem matrix_lem_55 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} (U : M.Sub Unit) (i : ι)
    (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).aux_sym_254 (matrixDef_26 R fun _ => i) := by
  have hd : ∀ x : ι → M.W, aux_sym_47 M.W (Matrix.diagonal (Function.update 1 i q)) x =
      fun k => Function.update (1 : ι → R) i q k • x k := fun x => funext fun k => by
    simp [aux_sym_9294, Matrix.diagonal_apply, ite_smul]
  refine aux_eq_lem_16641 fun y => ⟨?_, fun ⟨hy, u, hu, e⟩ => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨le_of_matrix_lem_94 _ U ⟨x, hx, rfl⟩, fun _ => x i, aux_lem_614.2 fun _ => aux_lem_614.1 hx i, ?_⟩
    funext; simp [aux_eq_lem_12521, aux_eq_lem_2384, hd]
  · refine ⟨Function.update y i (u ()), aux_lem_614.2 fun k => ?_, funext fun k => ?_⟩
    · by_cases hk : k = i
      · subst hk; simpa using aux_lem_614.1 hu ()
      · simpa [hk] using aux_lem_614.1 hy k
    · by_cases hk : k = i
      · subst hk; simpa [hd, aux_eq_lem_12521, aux_eq_lem_2384] using congrFun e ()
      · simp [hd, hk]

theorem det_of_matrix_lem_15 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
      (padicValInt ℓ p.det : ℕ) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  let f (a : Matrix ι ι ℤ) := (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a)
  have split (a b : Matrix ι ι ℤ) (ha : a.det ≠ 0) : f (a * b) = f a + f b := by
    simp only [f]
    rw [← aux_eq_lem_195, (A.pl ℓ).T.rel_add (aux_lem_91 a (le_of_matrix_lem_94 b _)) (le_of_matrix_lem_94 a _),
      eq_of_matrix_lem_924 A ℓ (matrix_injective_of_det_lem ha) (aux_mem_lem_2553 _)
        ((A.pl ℓ).T.matrix_fld_28 b _ (aux_mem_lem_2553 _))]
  refine of_matrix_det_lem_34 (fun a => f a = (padicValInt ℓ a.det : ℕ)) ?_ (fun i q hq => ?_)
    (fun i j c hij => ?_) (fun a b ha hb aux_sym_10896 aux_sym_8738 => ?_) (fun c a hc ha aux_sym_4538 h_step_51617 => ?_) hp
  · simp [f, (A.pl ℓ).T.aux_sym_7315]
  · simp only [f]
    rw [matrix_lem_55, (A.pl ℓ).T.fld_2898, ← (A.pl ℓ).T.eq_of_matrix_lem_12,
      Sub.aux_eq_lem_240 (matrix_eq_lem_219 fun _ _ _ => Subsingleton.elim _ _), matrix_eq_lem_161 A ℓ hq]
    simp [Matrix.det_diagonal, Finset.prod_update_of_mem]
  · have e : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      simp [Matrix.transvection_mul_transvection_same, hij]
    simp [f, Sub.aux_eq_lem_240 e, (A.pl ℓ).T.aux_sym_7315, Matrix.det_transvection_of_ne i j hij]
  · rw [split a b ha, aux_sym_10896, aux_sym_8738, Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have h1 : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hc
    rw [← Matrix.one_mul a, ← Matrix.smul_mul, split _ _ h1, aux_sym_4538, Matrix.det_mul,
      padicValInt.mul h1 ha, Nat.cast_add] at h_step_51617
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h_step_51617

end aux_sym_4249.AuxNs2181
