module

public import Proofs.Measure.MeasureMatrixTendsto7
public import Proofs.Measure.MeasureIntegrableIntegral45
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq2
public import Proofs.General.AuxModule21

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

theorem eq_of_matrix_lem_461 {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : aux_sym_9362 R s * aux_sym_9362 R t = 1 := by
  have := Matrix.map_mul (L := s) (M := t) (f := Int.castRingHom R)
  rw [h, Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this.symm

theorem aux_eq_lem_14830 {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : aux_sym_9362 R (aux_sym_2775 ℤ e) = aux_sym_2775 R e := by
  ext k i
  simp [aux_sym_2775]

theorem aux_eq_lem_9111 {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : aux_sym_2775 ℤ e.symm * aux_sym_2775 ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [aux_sym_2775, hk.symm]) (by simp)]
  simp [aux_sym_2775, Matrix.one_apply, eq_comm]

theorem AuxStruct26.Sub.finset_eq_lem_155 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (AuxStruct26.Sub.aux_decl_151 U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  refine (AuxStruct26.Sub.eq_of_matrix_lem_548 (fun (_ : Unit) (_ : J) => (1 : R)) U).symm.trans ?_
  refine Finset.sup_congr rfl fun j _ => ?_
  have one : (fun _ _ => 1 : Matrix Unit Unit R) = 1 := by ext; simp
  exact (congrArg (fun t : Matrix Unit Unit R => (U j).map t) one).trans (AuxStruct26.Sub.aux_lem_78 _)

namespace aux_sym_279
variable {A : aux_sym_279} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem eq_of_matrix_lem_100 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    aux_decl_255 t S = ⊥ := by
  rw [aux_decl_255, AuxStruct26.Sub.eq_of_matrix_lem_11 (eq_of_matrix_lem_461 ℚ h), inf_bot_eq]

theorem aux_eq_zero_lem_1641 (n : A.X ℓ) : A.aux_sym_7820 ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [aux_sym_7820, aux_eq_lem_7196, aux_sym_223.aux_eq_zero_lem_1671 n.pt.2]

theorem aux_eq_zero_lem_800 {n : A.X ℓ} (hn : (A.pl ℓ).aux_sym_10069 n = 0) : A.aux_sym_7820 ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [aux_sym_7820, aux_eq_lem_9487, aux_sym_223.card_eq_lem_13 n.pt.2, ← aux_sym_9762.aux_sym_10069, hn, mul_zero]

theorem aux_eq_lem_16328 (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.aux_sym_7820 ℓ (aux_decl_764 S S') n = A.aux_sym_7820 ℓ S n + A.aux_sym_7820 ℓ S' n := by
  rw [aux_sym_7820, aux_decl_764, A.fld_2377, aux_sym_223.aux_eq_lem_6471 (A.fld_288 ℓ S).1 (A.fld_288 ℓ S').1 n.pt.2, aux_sym_7820, aux_sym_7820]

theorem eq_of_matrix_lem_33 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.aux_sym_7820 ℓ (aux_sym_4418 t S) n = A.aux_sym_7820 ℓ S n := by
  rw [aux_sym_7820, eq_of_matrix_lem_125 ℓ h, aux_sym_223.eq_of_matrix_lem_79 h (A.fld_288 ℓ S).1 n.pt.2, aux_sym_7820]

theorem aux_eq_lem_4305 (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.aux_sym_7820 ℓ (aux_decl_290 e S) n = A.aux_sym_7820 ℓ S n := by
  classical
  rw [← eq_of_matrix_lem_33 ℓ (aux_eq_lem_9111 e) S n, aux_sym_4418, aux_eq_lem_14830]

theorem sum_eq_lem_389 (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.aux_sym_7820 ℓ (aux_sym_10033.aux_sym_3244 U) n = ∑ j, A.aux_sym_7820 ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ U : ι → A.M.Sub Unit,
    A.aux_sym_7820 ℓ (aux_sym_10033.aux_sym_3244 U) n = ∑ j, A.aux_sym_7820 ℓ (U j) n) (fun α β _ e ih U => ?_) (fun U => ?_) (fun α _ ih U => ?_) ι
  · let : Fintype α := .ofEquiv β e.symm
    have h := aux_eq_lem_4305 ℓ e (aux_sym_10033.aux_sym_3244 (U ∘ e)) n
    rw [aux_sym_10005.aux_eq_lem_13813, Function.comp_assoc, e.self_comp_symm, Function.comp_id, ih] at h
    rw [h, ← e.sum_comp]
    rfl
  · rw [aux_sym_10005.aux_eq_lem_13290 (aux_sym_10033.aux_sym_3244 U) ⊥, aux_eq_zero_lem_1641, Fintype.sum_empty]
  · have h := aux_eq_lem_4305 ℓ (Equiv.optionEquivSumPUnit α) (aux_sym_10033.aux_sym_3244 U) n
    have e : U ∘ (Equiv.optionEquivSumPUnit α).symm = Sum.elim (U ∘ some) fun _ : Unit => U none := by
      funext j
      cases j <;> rfl
    rw [aux_sym_10005.aux_eq_lem_13813, e, aux_sym_10005.aux_eq_lem_9513, aux_sym_10005.aux_eq_lem_13057, aux_eq_lem_16328, ih] at h
    rw [← h, Fintype.sum_option, add_comm]
    rfl

theorem integral_eq_lem_46 {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).aux_sym_10069 n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.aux_sym_7820 ℓ (y.step a) n := by
  simp only [(A.pl ℓ).integral_eq_lem_105 y hy n hn, aux_sym_7820, A.fld_2772]

theorem matrix_lem_48 [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (aux_decl_764 S S') =
      (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (S ⊔ S')) (A.aux_sym_2528 ℓ S ⊔ A.aux_sym_2528 ℓ S') := by
  have cast : aux_sym_9362 ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [Matrix.one_apply]
  simp only [matrixEnnrealNnrealDef_2, aux_decl_764, cast, A.fld_2377, AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78]

theorem aux_le_lem_8079 (d : AuxNs273 A) {S S' : A.M.Sub ι} (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (n : A.X ℓ) :
    A.aux_sym_7820 ℓ S n + A.aux_sym_7820 ℓ S' n - A.auxDef_9267 ℓ S S' ≤ A.aux_sym_7820 ℓ (S ⊔ S') n + A.aux_sym_7820 ℓ (S ⊓ S') n := by
  classical
  have fin := aux_ne_lem_227 ℓ (d.summable (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) _ (aux_lem_33532 hS hS'))
  rw [matrix_lem_48] at fin
  simp only [aux_sym_7820, aux_eq_lem_9675]
  exact aux_sym_223.aux_le_lem_8383 (A.fld_288 ℓ S).1 (A.fld_288 ℓ S').1 (A.fld_288 ℓ _).1 ((A.aux_sym_2528 ℓ).mono.le_map_sup S S') fin n.pt.2

theorem le_of_finset_lem_139 (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.aux_sym_2528 P (s.sup S)) (s.sup fun j => A.aux_sym_2528 P (S j)) := by
  have h := (A.aux_sym_8319 P (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (AuxStruct26.Sub.aux_decl_151 fun j : s => S j)).2
  have cast : ∀ (R : Type) [CommRing R],
      aux_sym_9362 R (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 := fun R _ => by
    funext _ _
    exact Int.cast_one
  rw [aux_eq_lem_15439, aux_eq_lem_6194, cast, cast, AuxStruct26.Sub.finset_eq_lem_155, AuxStruct26.Sub.finset_eq_lem_155, AuxStruct26.Sub.finset_eq_lem_155] at h
  simpa only [Finset.univ_eq_attach, Finset.sup_attach s S, Finset.sup_attach s fun j => A.red P (S j),
    Finset.sup_attach s fun j => A.aux_sym_2528 P (S j)] using h

theorem aux_lem_4015 (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : AuxNs3783 y δ R) : AuxNs3783 (A.auxDef_6224 P y) δ R :=
  hy.aux_decl_211 _ _ _

end aux_sym_279

namespace AuxNs273
open aux_sym_279
variable {A : aux_sym_279} (d : AuxNs273 A) {y z : A.M.F} {δ R : ℝ}
include d

theorem finset_le_lem_10 (hδ : 0 < δ) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R)
    (P : Nat.Primes) (i : ℤ) :
    AuxStruct315.rel ((A.auxDef_6224 P (y ⊞₂ z)).step (i * δ)) ((A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z).step (i * δ)) ≤
      ((A.pl P).T.rel (A.aux_sym_2528 P ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.aux_sym_2528 P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  have fin := d.finset_ne_lem_4 hδ aux_sym_10730 aux_sym_403 hy hz P i
  rw [aux_sym_4084, (aux_lem_4015 P hy).aux_lem_27740 hδ (aux_lem_4015 P hz)]
  rw [hy.aux_lem_27740 hδ hz] at fin ⊢
  set s := Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊
  set S : ℤ → A.M.Sub Unit := fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)
  have low : (s.sup fun j => A.red P (S j)) ≤ A.red P (s.sup S) :=
    Finset.sup_le fun j hj => (A.red P).mono (Finset.le_sup hj)
  refine (AuxStruct315.aux_le_lem_9646 _ (b := s.sup fun j => A.red P (S j))
    (Finset.sup_mono_fun fun j _ => (A.red P).mono.map_inf_le _ _)).trans ?_
  rw [AuxStruct315.rel, inf_eq_right.2 low, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, ← aux_sym_3844.aux_eq_lem_7888 low]
  exact ENNReal.toReal_mono fin (le_of_finset_lem_139 P s S)

theorem integral_le_lem_41 (hδ : 0 < δ) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂aux_sym_6440.aux_decl_825 (A.auxDef_6224 P (y ⊞₂ z)) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z) ≤ 2 * A.aux_sym_139 P y z := by
  have hw := aux_lem_4015 P ((hy.aux_lem_26789 hδ).box hδ (hz.aux_lem_26789 hδ))
  have hw' := (aux_lem_4015 P (hy.aux_lem_26789 hδ)).box hδ (aux_lem_4015 P (hz.aux_lem_26789 hδ))
  have two : ((2 * ⌊R / δ⌋₊ : ℕ) : ℝ) * δ = ⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ := by push_cast; ring
  rw [aux_sym_6440.integral_eq_lem_40 (by simp only [aux_eq_lem_3563, aux_sym_6440.aux_eq_lem_2289]), finset_sum_eq_lem_149 P hδ hy hz,
    integral_finset_eq_lem_2 hδ (r := 2 * ⌊R / δ⌋₊) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => AuxStruct315.aux_sym_7315 (by rw [hw'.aux_sym_7862.low a (two ▸ ha)]; exact le_top))
      (fun a ha => AuxStruct315.aux_sym_7315 (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hδ.le) zero_le_two
  push_cast
  exact Finset.sum_le_sum fun i _ => by exact_mod_cast d.finset_le_lem_10 hδ aux_sym_10730 aux_sym_403 hy hz P i

end AuxNs273
end aux_sym_4249
