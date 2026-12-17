module
public import Proofs.Measure.MeasureMatrixTendsto15
public import Proofs.Measure.MeasureIntegrableIntegral102
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq7
public import Proofs.General.AuxModule21

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

theorem eq_of_matrix_lem_461 {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : aux_sym_9362 R s * aux_sym_9362 R t = 1 := by
  exact Matrix.map_mul.symm.trans
    ((congrArg (Matrix.map · (Int.castRingHom R)) h).trans (Matrix.map_one _ (map_zero _) (map_one _)))

theorem aux_eq_lem_14830 {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : aux_sym_9362 R (aux_sym_2775 ℤ e) = aux_sym_2775 R e := by
  ext k i; by_cases h : e i = k <;> simp [aux_sym_9362, aux_sym_2775, h]

theorem aux_eq_lem_9111 {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : aux_sym_2775 ℤ e.symm * aux_sym_2775 ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [aux_sym_2775, Ne.symm hk]) (by simp)]
  by_cases hij : i = j <;> simp [aux_sym_2775, Matrix.one_apply, hij, eq_comm]

theorem AuxStruct26.Sub.finset_eq_lem_155 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (AuxStruct26.Sub.aux_decl_151 U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  classical
  show (AuxStruct26.Sub.aux_decl_151 U).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : R)) = _
  refine le_antisymm (AuxStruct26.Sub.iff_of_matrix_lem_7.2 fun v aux_sym_6589 => ?_) (Finset.sup_le fun j _ w hw => ?_)
  · show aux_sym_47 M.W _ v ∈ (Finset.univ.sup U).1
    rw [show aux_sym_47 M.W (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : R)) v = ∑ j, fun _ => v ((), j) by
      funext ⟨⟩; simp [aux_sym_9294, Fintype.sum_prod_type, Finset.sum_apply], AuxStruct26.Sub.eq_of_finset_lem_355]
    exact Submodule.sum_mem _ fun j _ =>
      Finset.le_sup (f := fun j => (U j).1) (Finset.mem_univ j) (AuxStruct26.Sub.aux_sym_46.1 aux_sym_6589 j)
  · refine AuxStruct26.Sub.aux_sym_206.2 ⟨fun p => if p.2 = j then w p.1 else 0, AuxStruct26.Sub.aux_sym_46.2 fun k => ?_, ?_⟩
    · obtain rfl | hk := eq_or_ne k j; exacts [by simpa using hw, by simp only [hk, ite_false]; exact zero_mem _]
    · funext ⟨⟩; simp [aux_sym_9294, Fintype.sum_prod_type]

namespace aux_sym_279
variable {A : aux_sym_279} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem eq_of_matrix_lem_100 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    aux_decl_255 t S = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℚ).2 ?_
  simpa [← aux_sym_10662, eq_of_matrix_lem_461 ℚ h, aux_sym_324] using
    congrArg (aux_sym_47 A.M.W (aux_sym_9362 ℚ s)) ((Submodule.mem_bot ℚ).1 hx.2)

theorem aux_eq_zero_lem_1641 (n : A.X ℓ) : A.aux_sym_7820 ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [aux_sym_279.aux_sym_7820, aux_eq_lem_7196]; exact (A.pl ℓ).T.aux_eq_zero_lem_1671 n.pt.2

theorem aux_eq_zero_lem_800 {n : A.X ℓ} (hn : (A.pl ℓ).aux_sym_10069 n = 0) : A.aux_sym_7820 ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [aux_sym_7820, aux_eq_lem_9487, (A.pl ℓ).T.card_eq_lem_13 n.pt.2, show (A.pl ℓ).T.toAuxStruct262.aux_sym_10069 n.pt.1 = 0 from hn, mul_zero]

theorem aux_eq_lem_16328 (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.aux_sym_7820 ℓ (aux_decl_764 S S') n = A.aux_sym_7820 ℓ S n + A.aux_sym_7820 ℓ S' n := by
  rw [aux_sym_7820, aux_sym_7820, aux_sym_7820, aux_decl_764, A.fld_2377]; exact aux_sym_223.aux_eq_lem_6471 (A.fld_288 ℓ S).1 (A.fld_288 ℓ S').1 n.pt.2

theorem eq_of_matrix_lem_33 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.aux_sym_7820 ℓ (aux_sym_4418 t S) n = A.aux_sym_7820 ℓ S n := by
  rw [aux_sym_7820, aux_sym_7820, eq_of_matrix_lem_125 ℓ h]; exact aux_sym_223.eq_of_matrix_lem_79 h (A.fld_288 ℓ S).1 n.pt.2

theorem aux_eq_lem_4305 (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.aux_sym_7820 ℓ (aux_decl_290 e S) n = A.aux_sym_7820 ℓ S n := by
  classical
  rw [aux_decl_290, ← aux_eq_lem_14830]; exact eq_of_matrix_lem_33 ℓ (aux_eq_lem_9111 e) S n

theorem sum_eq_lem_389 (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.aux_sym_7820 ℓ (aux_sym_10033.aux_sym_3244 U) n = ∑ j, A.aux_sym_7820 ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ U : ι → A.M.Sub Unit, A.aux_sym_7820 ℓ (aux_sym_10033.aux_sym_3244 U) n = ∑ j, A.aux_sym_7820 ℓ (U j) n) ?_ ?_ ?_ ι
  · intro α β _ e ih U
    let : Fintype α := Fintype.ofEquiv β e.symm
    rw [show aux_sym_10033.aux_sym_3244 U = aux_decl_290 e (aux_sym_10033.aux_sym_3244 (U ∘ e)) by rw [aux_sym_10005.aux_eq_lem_13813]; congr 1; funext b; simp, aux_eq_lem_4305, ih]
    exact e.sum_comp (fun b => A.aux_sym_7820 ℓ (U b) n)
  · intro U; rw [show U = fun _ => ⊥ from funext (·.elim), aux_sym_10005.aux_eq_lem_12432, aux_eq_zero_lem_1641]; simp
  · intro α _ ih U
    rw [show aux_sym_10033.aux_sym_3244 U = aux_decl_290 (Equiv.optionEquivSumPUnit α).symm (aux_sym_10033.aux_sym_3244 (Sum.elim (U ∘ some) fun _ => U none))
      by rw [aux_sym_10005.aux_eq_lem_13813]; congr 1; funext o; cases o <;> rfl, aux_eq_lem_4305, aux_sym_10005.aux_eq_lem_9513, aux_eq_lem_16328, ih,
      aux_sym_10005.aux_eq_lem_13057, Fintype.sum_option, add_comm]
    rfl

theorem integral_eq_lem_46 {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).aux_sym_10069 n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.aux_sym_7820 ℓ (y.step a) n := by
  rw [(A.pl ℓ).integral_eq_lem_105 y hy n hn]; simp only [aux_sym_279.aux_sym_7820, A.fld_2772]

theorem matrix_lem_48 [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (aux_decl_764 S S') =
      (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (S ⊔ S')) (A.aux_sym_2528 ℓ S ⊔ A.aux_sym_2528 ℓ S') := by
  simp [matrixEnnrealNnrealDef_2, aux_sym_9362, Matrix.fromCols_map, Matrix.map_one, AuxStruct26.Sub.matrix_eq_lem_72, A.fld_2377]

theorem aux_le_lem_8079 (d : AuxNs273 A) {S S' : A.M.Sub ι} (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (n : A.X ℓ) :
    A.aux_sym_7820 ℓ S n + A.aux_sym_7820 ℓ S' n - A.auxDef_9267 ℓ S S' ≤ A.aux_sym_7820 ℓ (S ⊔ S') n + A.aux_sym_7820 ℓ (S ⊓ S') n := by
  classical
  simpa only [aux_sym_279.aux_sym_7820, auxDef_9267, aux_eq_lem_9675] using (A.pl ℓ).T.aux_le_lem_8383 (A.fld_288 ℓ S).1 (A.fld_288 ℓ S').1
    (A.fld_288 ℓ (S ⊔ S')).1 (sup_le ((A.aux_sym_2528 ℓ).monotone le_sup_left) ((A.aux_sym_2528 ℓ).monotone le_sup_right))
    (by rw [← matrix_lem_48]; exact aux_ne_lem_227 ℓ (d.summable _ _ (aux_lem_33532 hS hS'))) n.pt.2

theorem le_of_finset_lem_139 (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.aux_sym_2528 P (s.sup S)) (s.sup fun j => A.aux_sym_2528 P (S j)) := by
  have c : ∀ (K : Type) [CommRing K], aux_sym_9362 K (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) =
      fun _ _ => 1 := fun K _ => by ext; simp [aux_sym_9362]
  have key := (A.aux_sym_8319 P (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (AuxStruct26.Sub.aux_decl_151 fun j : s => S j)).2
  rw [c, c, aux_eq_lem_15439, aux_eq_lem_6194, show (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 from rfl,
    AuxStruct26.Sub.finset_eq_lem_155, AuxStruct26.Sub.finset_eq_lem_155, AuxStruct26.Sub.finset_eq_lem_155, Finset.univ_eq_attach, Finset.sup_attach] at key
  convert key using 2 <;> exact le_antisymm
    (Finset.sup_le fun j hj => Finset.le_sup_of_le (Finset.mem_attach s ⟨j, hj⟩) le_rfl)
    (Finset.sup_le fun j _ => Finset.le_sup_of_le j.2 le_rfl)

theorem aux_lem_4015 (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : AuxNs3783 y δ R) : AuxNs3783 (A.auxDef_6224 P y) δ R :=
  ⟨fun a => by simp only [aux_sym_4084, hy.1 a], by rw [aux_sym_4084, hy.2.1, aux_sym_8649],
    fun a ha => by rw [aux_sym_4084, hy.2.2 a ha, aux_eq_lem_8812]⟩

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
  have hfin := d.finset_ne_lem_4 hδ aux_sym_10730 aux_sym_403 hy hz P i
  simp only [AuxNs3783.aux_lem_27740 hδ (aux_lem_4015 P hy) (aux_lem_4015 P hz) i, aux_sym_4084]
  refine (AuxStruct315.aux_le_lem_9646 _ (Finset.sup_mono_fun
    (f := fun j : ℤ => A.red P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))
    fun j _ => (A.red P).monotone.map_inf_le _ _)).trans ?_
  rw [AuxNs3783.aux_lem_27740 hδ hy hz i] at hfin ⊢; rw [← aux_sym_3844.aux_eq_lem_6490]
  exact ENNReal.toReal_mono hfin (le_of_finset_lem_139 P _ _)

theorem integral_le_lem_41 (hδ : 0 < δ) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂aux_sym_6440.aux_decl_825 (A.auxDef_6224 P (y ⊞₂ z)) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z) ≤ 2 * A.aux_sym_139 P y z := by
  have hX := aux_lem_4015 P (AuxNs3783.box hδ (AuxNs3783.aux_lem_26789 hδ hy) (AuxNs3783.aux_lem_26789 hδ hz))
  have hY := AuxNs3783.box hδ (aux_lem_4015 P (AuxNs3783.aux_lem_26789 hδ hy)) (aux_lem_4015 P (AuxNs3783.aux_lem_26789 hδ hz))
  have hI := integral_finset_eq_lem_2 (r := 2 * ⌊R / δ⌋₊)
    (f := fun a => AuxStruct315.rel ((A.auxDef_6224 P (y ⊞₂ z)).step a) ((A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z).step a)) hδ
    (fun a => by simp only [← hX.1 a, ← hY.1 a])
    (fun a ha => by
      have h : a ≤ -(⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ) := by push_cast at ha; linarith
      simp [top_unique (hX.2.1.symm.trans_le (aux_sym_6440.anti _ h)), top_unique (hY.2.1.symm.trans_le (aux_sym_6440.anti _ h)),
        AuxStruct315.rel])
    (fun a ha => by simp [hX.2.2 a (by push_cast at ha; linarith), AuxStruct315.rel])
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hI
  rw [aux_sym_6440.integral_eq_lem_40 (by simp only [aux_eq_lem_3563, aux_sym_6440.aux_eq_lem_2289]), hI, finset_sum_eq_lem_149 P hδ hy hz]
  gcongr with i; exact finset_le_lem_10 d hδ aux_sym_10730 aux_sym_403 hy hz P i

end AuxNs273
end aux_sym_4249
