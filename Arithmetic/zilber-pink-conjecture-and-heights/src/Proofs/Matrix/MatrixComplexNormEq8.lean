import Proofs.MvPolynomial.MvpolyMatrixDet245
import Proofs.Matrix.MatrixDetComplexEq42

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs1197
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}
variable {D : AuxStruct54} {N : Fin a → aux_sym_3583 D.n ℚ} {R : ℕ} {x y y' w : aux_sym_3583 D.n ℝ}

theorem aux_lem_24962 (z : V a) : ad D.L ℂ (aux_sym_4347 N z) = ∑ j, z j • (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) := by
  simp only [aux_sym_4347, sum_eq_of_finset_lem_161, aux_sym_8511]
  refine sum_congr rfl fun j _ => congrArg _ (Matrix.ext fun p q => ?_)
  simp [ad, aux_sym_135, aux_sym_8218, Matrix.sum_apply]
theorem aux_sym_9222 (h : auxDef_2385 R N) (z z' h_step_48239 : V a) : ad D.L ℂ (aux_sym_4347 N z) * ad D.L ℂ (aux_sym_4347 N z') * ad D.L ℂ (aux_sym_4347 N h_step_48239) = 0 := by
  simp only [aux_lem_24962, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (h.2.2 _ _ _).2, map_zero, smul_zero, sum_const_zero]
theorem add (h : auxDef_2385 R N) (z z' : V a) : D.e2 (aux_sym_4347 N (z + z')) = D.e2 (aux_sym_4347 N z) * D.e2 (aux_sym_4347 N z') := by
  have k : Commute (ad D.L ℂ (aux_sym_4347 N z)) (ad D.L ℂ (aux_sym_4347 N z')) := by
    rw [aux_lem_24962, aux_lem_24962]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← aux_eq_lem_5927, (h.2.2 i j i).1, aux_eq_zero_lem_1359])
  show aux_sym_7377 _ = aux_sym_7377 _ * aux_sym_7377 _
  rw [← aux_eq_lem_7702 k (aux_sym_9222 h _ _ _) (aux_sym_9222 h _ _ _)]
  simp only [aux_lem_24962, Pi.add_apply, add_smul, sum_add_distrib]
theorem aux_sym_158 (h : auxDef_2385 R N) (hx : x ∈ D.X) {z z' : V a} (t : D.aux_sym_1065 (aux_sym_4347 N z) x y) : D.aux_sym_1065 (aux_sym_4347 N z') y y' ↔ D.aux_sym_1065 (aux_sym_4347 N (z' + z)) x y' := by
  have aux_sym_1524 := fun z => (aux_lem_11768 D).1 (aux_sym_4347 N z) ((pow_three' _).trans (aux_sym_9222 h z z z))
  have := (((aux_lem_11768 D).2.2 x hx).2.2.2 _ y (aux_sym_1524 z) t).2.1 _ y' (aux_sym_1524 z')
  rwa [← add h] at this
theorem aux_sym_1558 (hx : x ∈ D.X) : D.aux_sym_1065 (aux_sym_4347 N 0) x x := ⟨hx, by simp [aux_sym_4347, e2, aux_eq_zero_lem_1359]⟩
theorem ex (h : auxDef_2385 R N) (aux_sym_6886 : ∀ j, AuxNs11 (aux_sym_8218 (N j))) (hx : x ∈ D.X) (z : V a) (i : ∀ j, 0 ≤ (z j).im) : ∃ y, D.aux_sym_1065 (aux_sym_4347 N z) x y := by
  rw [← univ_sum_single z]
  refine Finset.induction_on univ ⟨x, aux_sym_1558 hx⟩ fun j s u ⟨y, t⟩ => ?_
  obtain ⟨y', t'⟩ := aux_sym_6886 j _ (i j) y t.1
  exact ⟨y', sum_insert (f := fun j => Pi.single j (z j)) u ▸ (aux_sym_158 h hx t).1 (by simpa [aux_sym_4347, Pi.single_apply] using t')⟩
theorem aux_sym_2279 (c : ℂ) (r : Fin a → ℝ) : (aux_sym_4347 N fun j => c * r j) = c • aux_sym_135 (U (aux_sym_8218 ∘ N) r) := funext fun i => by
  simp [aux_sym_4347, U, aux_sym_135, mul_sum, mul_assoc]
theorem aux_sym_8463 {r : Fin a → ℝ} : aux_sym_5961 (aux_sym_8218 ∘ N) r x y ↔ D.aux_sym_1065 (aux_sym_4347 N fun j => I * r j) x y := by rw [aux_sym_2279, aux_sym_5961]
theorem aux_sym_10062 (l : D.n ≤ X) (h : aux_sym_5701 X k (D.aux_sym_6532 y)) (v : aux_sym_3583 D.n ℂ) : aux_sym_228 D y v ≤ (X : ℝ) ^ (k + 2) * ‖v‖ ^ 2 := by
  have s : ∀ (f : Fin D.n → ℂ) (c : ℝ), 0 ≤ c → (∀ i, ‖f i‖ ≤ c) → ‖∑ i, f i‖ ≤ X * c := fun f c c0 u =>
    (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ c fun i _ => u i).trans (by simp; gcongr))
  refine (Complex.re_le_norm _).trans ((s _ (‖v‖ * (X * (X ^ k * ‖v‖))) (by positivity) fun i => ?_).trans_eq (by ring))
  rw [norm_mul, Pi.star_apply, norm_star]
  refine mul_le_mul (norm_le_pi_norm v i) (s _ _ (by positivity) fun j => ?_) (norm_nonneg _) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul ((Complex.norm_real _).trans_le (h i j)) (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
theorem aux_eq_lem_2024 : aux_sym_228 D y (aux_sym_135 w) = w ⬝ᵥ D.aux_sym_6532 y *ᵥ w := by rw [aux_sym_228, ← eq_of_matrix_lem_759]; simp [dotProduct, aux_sym_135]
theorem aux_sym_1211 (aux_sym_5336 : AuxNs249) (s1 : AuxNs238) (g : AuxStruct92 D R) (r : R ≤ X) {e h f : aux_sym_3583 D.n ℝ} (aux_sym_4982 : AuxNs2322 e h f) (aux_sym_6979 : AuxNs11 e) (n1 : ‖e‖ ≤ X) (aux_sym_6544 : ‖h‖ ≤ X)
    (aux_sym_1186 : ‖f‖ ≤ X) (hx : x ∈ D.X) (m : aux_sym_5701 X 5 (D.aux_sym_6532 x)) {t : ℝ} (t0 : 0 ≤ t) (tr : D.aux_sym_1065 (I • aux_sym_135 (t • e)) x y) {c : ℤ} (aux_sym_9138 : aux_sym_5957 h c w)
    (aux_sym_9071 : aux_sym_1942 X 1 w) : (w ⬝ᵥ D.aux_sym_6532 y *ᵥ w) * (1 + t) ^ c ≤ aux_sym_8248 6 X := by
  rw [show I • aux_sym_135 (t • e) = (I * t) • aux_sym_135 e from funext fun i => by simp [aux_sym_135, mul_assoc]] at tr
  have b : aux_sym_6058 X := le_trans g.aux_sym_10448.1 r
  have aux_sym_8301 : X ≤ X ^ 8 := (pow_one X).symm.trans_le (aux_sym_8905 b (by decide))
  have aux_sym_651 : (X : ℝ) ≤ (X ^ 8 : ℕ) := Nat.cast_le.2 aux_sym_8301
  have aux_sym_7089 := aux_le_lem_8309 5 X
  have nb : aux_sym_8248 4 (X ^ 8) * X ^ 2 ≤ aux_sym_8248 6 X := ((Nat.mul_le_mul ((aux_le_lem_6580 4 (aux_sym_9482 b)).trans_eq (aux_eq_lem_7971 4 1 X).symm)
    (Nat.pow_le_pow_left aux_sym_7089 2)).trans_eq (pow_succ' ..).symm).trans ((aux_sym_8905 (le_trans b aux_sym_7089) (by decide)).trans (aux_sym_9482 (le_trans b aux_sym_7089)))
  rw [← aux_eq_lem_2024]
  refine (s1 D _ _ _ _ _ t (le_trans b aux_sym_8301) (aux_lem_16413 g.aux_sym_10448.2 (r.trans aux_sym_8301)) (aux_sym_10142 tr.1) aux_sym_4982 (n1.trans aux_sym_651) (aux_sym_6544.trans aux_sym_651) (aux_sym_1186.trans aux_sym_651) t0
    (fun v => ((aux_sym_5336 D R _ g aux_sym_4982.1 aux_sym_6979 t t0 _ hx _ tr).1 v).trans ((mul_le_mul_of_nonneg_left (aux_sym_10062 (g.aux_sym_10448.2.1.trans r) m v) R.cast_nonneg).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 r) (by positivity)).trans_eq (by push_cast; ring)))) _ _ aux_sym_9138).trans
    (le_trans ?_ (Nat.cast_le.2 nb))
  rw [Nat.cast_mul, Nat.cast_pow]
  gcongr
  exact (pi_norm_le_iff_of_nonneg X.cast_nonneg).2 fun r => (aux_sym_9071 r).trans_eq (pow_one _)
theorem aux_sym_9805 {e h f : aux_sym_3583 D.n ℚ} (t : AuxNs2322 e h f) : AuxNs2322 (aux_sym_8218 e) (aux_sym_8218 h) (aux_sym_8218 f) :=
  ⟨aux_sym_1134 t.1, by rw [aux_eq_lem_7051, t.2.1], by rw [aux_eq_lem_7051, t.2.2.1]; ext; simp [aux_sym_8218], by rw [aux_eq_lem_7051, t.2.2.2]; ext; simp [aux_sym_8218]⟩
theorem aux_lem_14176 (aux_sym_5336 : AuxNs249) (s1 : AuxNs238) (hg : aux_sym_4730) (sl : sumDef_87) (g : AuxStruct92 D R) (aux_sym_1545 : auxDef_2385 R N) (aux_sym_6886 : ∀ j, AuxNs11 (aux_sym_8218 (N j)))
    {t : Fin a → ℝ} (aux_sym_5420 : Antitone t) (t0 : ∀ j, 0 ≤ t j) (hx : x ∈ D.X) (aux_sym_9032 : ‖x‖ ≤ R) (tr : D.aux_sym_1065 (aux_sym_4347 N fun j => I * t j) x y) :
    aux_sym_10910 (A 3 R) y := by
  obtain ⟨h, f, P, l, sh, sf, d, sp, H⟩ := sl D R a N g.aux_sym_10448.1 g.aux_sym_10448.2 aux_sym_1545 aux_sym_6886
  have r : R < A 1 R := lt_ack_right 6 R
  have aux_sym_1252 : ack 6 (A 1 R) ≤ A 3 R := (lt_ack_right 6 _).le
  generalize A 1 R = X at *
  have b : aux_sym_6058 X := le_trans g.aux_sym_10448.1 r.le
  have b' : 65536 ≤ X := b
  have aux_sym_10448 : aux_sym_270 D.L X := aux_lem_16413 g.aux_sym_10448.2 r.le
  have n := aux_sym_10448.1
  have r' : (R : ℝ) + 1 ≤ X := by exact_mod_cast r
  have aux_sym_9368 : (X : ℝ) ^ 2 ≤ aux_sym_8248 2 X := aux_decl_287 b (by nlinarith)
  have x1 : (X : ℝ) + 1 ≤ aux_sym_8248 2 X := by nlinarith [aux_sym_105 b]
  have bp : aux_sym_5701 X 1 (aux_sym_9078.matrixDef_73 P) := fun i j => aux_sym_364 (sp i j)
  have aux_sym_6979 : ∀ k, AuxNs11 (U (aux_sym_8218 ∘ N) (aux_sym_78 k)) := fun k w i x hx => aux_sym_2279 w (aux_sym_78 k) ▸ ex aux_sym_1545 aux_sym_6886 hx _ fun j => by
    rw [aux_sym_78]; split_ifs <;> simpa using i
  have aux_sym_4982 : ∀ k, AuxNs2322 (U (aux_sym_8218 ∘ N) (aux_sym_78 k)) (aux_sym_8218 (h k)) (aux_sym_8218 (f k)) := fun k => aux_sym_538 N k ▸ aux_sym_9805 (H k).1
  have aux_sym_9138 : ∀ m i, aux_sym_5957 (aux_sym_8218 (h m)) (l m i) ((aux_sym_9078.matrixDef_73 P)ᵀ i) := fun m i => by
    convert ((H m).2.2.2 i).1 using 1; ext; simp [aux_sym_8218, aux_sym_7755, aux_sym_9078.matrixDef_73]
  have x0 := aux_le_lem_8309 2 X
  have s : AuxStruct50 (aux_sym_8248 2 X) (aux_sym_8218 ∘ N) (fun k => aux_sym_8218 (h k)) (aux_sym_9078.matrixDef_73 P) (aux_sym_9078.matrixDef_73 P)⁻¹ fun i k => l k i :=
    ⟨le_trans b x0, aux_lem_16413 aux_sym_10448 x0, mul_nonsing_inv _ (by rw [aux_decl_179]; exact (Int.cast_ne_zero.2 d).isUnit), aux_sym_9138, fun i k j => ((H k).2.2.2 i).2 j,
      fun k => (H k).2.1, ⟨bp.up (aux_decl_287 b (by nlinarith)), (bp.aux_decl_130 b n d).up (aux_decl_287 b (by nlinarith)),
      (aux_lem_12640 b aux_sym_10448).up (aux_decl_287 b (by nlinarith)),
      fun k => (aux_sym_8639 (sh k)).trans x1⟩, fun x hx r => ⟨fun aux_sym_6612 => (ex aux_sym_1545 aux_sym_6886 hx (fun j => I * r j) fun j => by simpa using aux_sym_6612 j).imp
        fun _ t => aux_sym_8463.2 t, fun y t r' y' => by simpa only [aux_sym_8463, Pi.add_def, Complex.ofReal_add, mul_add] using aux_sym_158 aux_sym_1545 hx (aux_sym_8463.1 t)⟩,
      fun Y c k x hx m t t0 y tr i => have c' : (aux_sym_8248 2 X : ℝ) ≤ Y := Nat.cast_le.2 c
        le_of_eq_of_le (by rw [q, Matrix.mul_assoc]; rfl) (aux_sym_1211 aux_sym_5336 s1 g (r.le.trans (x0.trans c)) (aux_sym_4982 k) (aux_sym_6979 k) ((aux_sym_344 (aux_sym_1545.1.trans r.le) (fun j => (aux_sym_8639 (aux_sym_1545.2.1 j)).trans r') k).trans (aux_sym_9368.trans c'))
         
          (((aux_sym_8639 (sh k)).trans x1).trans c') (((aux_sym_8639 (sf k)).trans x1).trans c') hx m t0 (by rwa [aux_sym_5961, aux_decl_79] at tr) (aux_sym_9138 k i)
            fun r => bp.up ((aux_decl_287 b (by nlinarith)).trans c') r i),
      fun k => hg D _ _ _ (aux_sym_4982 k) (aux_sym_6979 k)⟩
  have v := s.all hx ((aux_sym_9084 b aux_sym_10448 bp (aux_sym_9032.trans (by linarith))).up (aux_decl_287 b (by nlinarith))) (aux_sym_19 aux_sym_5420 t0) (fun k c => dif_neg (by omega))
    a 0 (zero_add a) y (aux_sym_8463.2 (by simpa using tr))
  refine ⟨tr.1, P, d, fun i j => (sp i j).trans (Nat.cast_le.2 ((lt_ack_right 6 X).le.trans aux_sym_1252)), (s.up (aux_le_lem_8309 _ _)).fin v ?_⟩
  rw [← aux_eq_lem_7971, ← aux_eq_lem_7971]
  exact (aux_le_lem_7395 (by have := aux_sym_1545.1; omega)).trans aux_sym_1252
theorem aux_sym_1032 (aux_sym_5336 : AuxNs249) (s1 : AuxNs238) (hg : aux_sym_4730) (sl : sumDef_87) : auxDef_13518 := fun D R a N g aux_sym_1545 aux_sym_6886 t t0 x hx aux_sym_9032 y tr =>
  aux_lem_14176 (N := N ∘ Tuple.sort (-t)) aux_sym_5336 s1 hg sl g ⟨aux_sym_1545.1, fun _ => aux_sym_1545.2.1 _, fun _ _ _ => aux_sym_1545.2.2 _ _ _⟩ (fun _ => aux_sym_6886 _)
    (t := t ∘ Tuple.sort (-t)) (fun _ _ e => neg_le_neg_iff.1 (Tuple.monotone_sort (-t) e)) (fun _ => t0 _) hx aux_sym_9032
    (by rw [aux_sym_4347] at tr ⊢; rwa [← Equiv.sum_comp (Tuple.sort (-t))] at tr)

end aux_sym_4729.AuxNs475.AuxNs1197
