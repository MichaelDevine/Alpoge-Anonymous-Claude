import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe13
import Proofs.Polynomial.PolyMatrixTraceEq3
import Proofs.Matrix.MatrixDetTraceNeZero
import Proofs.Polynomial.PolyMatrixDetLe3
import Proofs.Matrix.MatrixFinsetSumEq2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_5562
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509)
open aux_sym_2859 (aux_sym_3395)
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
variable {n : ℕ} {U V W : aux_sym_5898 n} {X Y : ℕ}
theorem aux_lem_2913 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (l : n ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 3 aux_sym_6930, ∀ (W : aux_sym_5898 n) X, AuxNs200 W X → AuxNs4273 W ((X + 2) ^ c) := by
  obtain ⟨c, c1, H⟩ := aux_sym_2859.Z.aux_lem_9389 (Fin n) aux_sym_6930 aux_sym_8675 (by simpa)
  refine ⟨c, aux_sym_4729.AuxNs4685.aux_sym_253 aux_sym_8675 c1, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : aux_sym_5046 n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (aux_sym_7755 s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ aux_sym_2859.aux_sym_1099 _ from fun _ => aux_sym_2859.Z.trace_eq_zero_of_matrix_submodule_lem_2 (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (aux_sym_3395 z) (aux_sym_7755 s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
theorem aux_lem_13829 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (l : n ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 3 aux_sym_6930, ∀ (V : aux_sym_5898 n) X, AuxNs4273 V X → AuxNs200 V ((X + 2) ^ c) := by
  obtain ⟨c, c1, H⟩ := aux_lem_2913 aux_sym_8675 l
  refine ⟨c, c1, fun V X h => ?_⟩
  have m : ∀ w, w ∈ ⨅ x ∈ V, aux_decl_262 x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | aux_sym_7755 a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (aux_sym_294 (W := aux_decl_262 w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (aux_sym_7755 a ∈ ⨅ x ∈ V, aux_decl_262 x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (aux_sym_294 (W := aux_decl_262 x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))
theorem aux_le_lem_8467 {D : AuxStruct54} {C : ℕ} (h : aux_sym_4729.AuxNs4961.aux_sym_1601 D C) (a : aux_sym_3583 D.n ℤ) (X : ℕ) (b : ∀ i, |a i| ≤ X) (i j) : |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  rw [ad, Matrix.sum_apply]
  exact aux_sym_2926 b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h.2 l i j))
theorem aux_lem_9661 {C : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 C) {D : AuxStruct54} (s : aux_sym_4729.AuxNs4961.aux_sym_1601 D C) : ∃ c ≤ aux_sym_4729.A 3 C, ∀ U X y, AuxNs4273 U X → D.aux_sym_5787 U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (aux_sym_9261 D.L ℤ).det.natAbs ^ 2, D.AuxNs313 U N := by
  have hC := aux_le_lem_8467 s
  obtain ⟨c, c1, H⟩ := aux_sym_2859.Z.aux_lem_9389 (Fin D.n) C aux_sym_8675 (by simpa using s.1)
  refine ⟨c, aux_sym_4729.AuxNs4685.aux_sym_253 aux_sym_8675 c1, fun U X y h o => ?_⟩
  obtain ⟨N, ⟨aux_sym_3759, d⟩, b⟩ := (H (U.map (aux_sym_5248 D.L ℚ)) (D.n * (X * C) : ℕ) (Nat.cast_nonneg _) (Submodule.map_le_iff_le_comap.2
    (aux_sym_294 h fun a m b => Submodule.subset_span ⟨⟨_, m, rfl⟩, _, aux_eq_lem_12982 a, fun i j => by exact_mod_cast hC a X b i j⟩))).2 (by
      rintro _ ⟨w, m, rfl⟩ k
      rw [aux_sym_122.aux_sym_5360 o m fun a q => (trace_eq_lem_82 _ _).trans (k _ ⟨a, q, rfl⟩), map_zero])
  have aux_sym_5270 : ((aux_sym_9261 D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (det_ne_zero_lem_7 (R := ℚ) D.mem)
  refine ⟨N * _, Nat.mul_le_mul_right _ (by exact_mod_cast b),
    mul_pos aux_sym_3759 (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 aux_sym_5270)) 2), fun a => ?_⟩
  obtain ⟨B, ⟨w, m, e⟩, k⟩ := d (ad D.L ℤ a)
  have e1 : aux_sym_7755 (fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) = aux_sym_3395 (aux_sym_9261 D.L ℤ) *ᵥ w := funext fun i => by
    have := trace_eq_lem_82 (L := D.L) (aux_sym_7755 (Pi.single i 1)) w
    rw [aux_eq_lem_12982, aux_eq_lem_15803 w, e, aux_sym_2859.Z.trace_eq_of_matrix_lem_2, show aux_sym_7755 (Pi.single i 1) = Pi.single i 1 from funext fun j => by
      simp [aux_sym_7755, Pi.single_apply], single_one_dotProduct] at this
    exact this.symm
  have e2 : aux_sym_7755 (((aux_sym_9261 D.L ℤ).det • (aux_sym_9261 D.L ℤ).adjugate) *ᵥ fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) =
      ((aux_sym_9261 D.L ℤ).det : ℚ) ^ 2 • w := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix (smul_mul_assoc (aux_sym_9261 D.L ℤ).det (aux_sym_9261 D.L ℤ).adjugate (aux_sym_9261 D.L ℤ))
    rw [adjugate_mul, map_mul, map_zsmul _ _ (_ • 1), map_zsmul _ _ 1, map_one] at this
    rw [aux_eq_lem_11509, e1, mulVec_mulVec]
    refine (congrArg (· *ᵥ w) this).trans ?_
    simp only [smul_mulVec, one_mulVec, pow_two, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨_, e2 ▸ U.smul_mem _ m, fun x q => ?_⟩
  have := k _ ⟨x, q, rfl⟩
  rw [← aux_eq_lem_12982, ← e, aux_eq_lem_15803, ← map_smul, ← map_sub, ← aux_eq_lem_15803, ← aux_eq_lem_15803, ← trace_eq_lem_82] at this
  rw [e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm, mul_smul, ← smul_sub, smul_dotProduct,
    this, smul_zero]
theorem aux_sym_4836 : aux_sym_4729.AuxNs4685.auxDef_5249 := fun D e aux_sym_8675 s => by
  obtain ⟨a, _, ha⟩ := aux_lem_2913 aux_sym_8675 s.1
  obtain ⟨b, _, hb⟩ := aux_lem_13829 aux_sym_8675 s.1
  have he := aux_le_lem_8467 s
  obtain ⟨g, _, hd⟩ := aux_lem_9661 aux_sym_8675 s
  have := s.1
  have := aux_sym_4729.AuxNs4961.det_le_lem_20 aux_sym_8675 s
  have : e ≤ e := le_rfl
  have H : ∀ X, (D.n * (X * e) + 2) ^ g * (aux_sym_9261 D.L ℤ).det.natAbs ^ 2 + ((X + 2) ^ b + 2) ^ a +
    (D.n * ((X + 2) ^ b * (D.n * (X * e))) + 2) ^ a ≤ (X + 2) ^ aux_sym_4729.A 30 e := fun X => by repeat' first | exact aux_sym_4729.AuxNs4685.aux_le_lem_56 aux_sym_8675 | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.aux_sym_151 ‹_›) | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.up ‹_›) | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)) | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4685.aux_sym_4055 aux_sym_8675 | apply aux_sym_4729.AuxNs4685.aux_sym_7848 aux_sym_8675 | apply aux_sym_4729.AuxNs4685.aux_decl_331 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675
  refine ⟨_, le_rfl, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
  obtain ⟨S, s1, s2⟩ := hb U X h
  obtain ⟨T, t1, t2⟩ := hb V X h'
  refine ⟨mono (ha _ ((X + 2) ^ b) ⟨S ∪ T, fun s m => m.elim (s1 s) (t1 s), fun x => ?_⟩) (by have := H X; omega),
    mono (ha _ (D.n * ((X + 2) ^ b * (D.n * (X * e)))) ⟨Set.image2 (fun s a => s ᵥ* ad D.L ℤ a) T
      {a | aux_sym_7755 a ∈ U ∧ ∀ i, |a i| ≤ X}, ?_, fun z => ?_⟩) (by have := H X; omega)⟩
  · rw [Submodule.mem_inf, s2, t2, Set.forall_mem_union]
  · rintro _ ⟨s, m, a, q, rfl⟩ i
    exact aux_sym_2926 (t1 s m) fun l => he a X q.2 l i
  · have : ∀ s a, z ⬝ᵥ aux_sym_7755 (s ᵥ* ad D.L ℤ a) = (ad D.L ℚ (aux_sym_7755 a) *ᵥ z) ⬝ᵥ aux_sym_7755 s := fun s a => by
      rw [← mulVec_transpose, aux_eq_lem_11509, dotProduct_mulVec, ← mulVec_transpose, aux_eq_lem_12982]
      rfl
    simp only [aux_iff_lem_523, Set.forall_mem_image2, this]
    refine ⟨fun k s m a q => (t2 _).1 (k _ q.1) s m, fun k x q => ?_⟩
    rw [aux_eq_lem_10312]
    exact neg_mem (aux_sym_294 (W := V.comap (ad D.L ℚ z).mulVecLin) h (fun a p r => by
      rw [Submodule.mem_comap, mulVecLin_apply, aux_eq_lem_10312]; exact neg_mem ((t2 _).2 fun s m => k s m a ⟨p, r⟩)) q)
end aux_sym_6671.aux_sym_2902.aux_sym_5562
namespace aux_sym_6671.aux_sym_2902.aux_sym_463
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2902.aux_sym_5562
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509 aux_lem_31129)
open aux_sym_9078 (matrixDef_73)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_sym_352 aux_decl_110 aux_decl_297)
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
variable {n : ℕ} {D : AuxStruct54} {U W : aux_sym_5898 D.n} {x y w z : aux_sym_3583 D.n ℝ} {N : ℕ} {v : aux_sym_5046 D.n ℤ} {t : aux_sym_3583 D.n ℤ} {γ : aux_sym_5527 D.n}
def auxDef_1335 (D : AuxStruct54) (P P' : aux_sym_5527 D.n) (c : ℝ) := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : aux_sym_2288 ∧ 0 < c => h.1 D P P' c h.2
def auxDef_10664 (D : AuxStruct54) (P : aux_sym_5527 D.n) (c : ℝ) := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : auxDef_1901 ∧ 0 < c => h.1 D P c h.2
theorem aux_lem_8803 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {P P' : aux_sym_5527 D.n} {c : ℝ} (hc : 0 < c) (_ : D.n ≤ aux_sym_6930) (l : c⁻¹ ≤ aux_sym_6930) (s : aux_sym_4729.aux_sym_4990 aux_sym_6930 P) (s' : aux_sym_4729.aux_sym_4990 aux_sym_6930 P') {b : ℕ}
    (u : aux_sym_4729.A 12 aux_sym_6930 ≤ b) : auxDef_1335 D P P' c b := by
  obtain ⟨C, c1, H⟩ := aux_sym_9078.aux_sym_7320.T.aux_lem_20393 (κ := Fin D.n) aux_sym_9078.aux_lem_22147 hc (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675 (j := 1)) (by simpa using aux_sym_4729.AuxNs4961.ad aux_sym_8675 (j := 0) (aux_sym_4729.AuxNs4961.aux_sym_151 ‹_›) (aux_sym_4729.AuxNs4961.aux_sym_151 ‹_›))
    (l.trans (Nat.cast_le.2 (aux_sym_4729.AuxNs4961.aux_sym_151 le_rfl)))
  have hp : ∀ q : Fin D.n × Fin D.n, |(P'.1 q.1 q.2 : ℝ)| ≤ aux_sym_6930 := fun q => by exact_mod_cast (s' _ _).1
  have hp' : ∀ q : Fin D.n × Fin D.n, |(P⁻¹.1 q.1 q.2 : ℝ)| ≤ aux_sym_6930 := fun q => by exact_mod_cast (s _ _).2
  have := (aux_sym_4729.AuxNs4685.aux_sym_253 (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675 (j := 1)) (j := 5) le_rfl).trans_eq aux_sym_4729.AuxNs4961.aux_eq_lem_6854
  have : aux_sym_6930 ≤ aux_sym_6930 := le_rfl
  have k : D.n * (D.n * (aux_sym_6930 * (aux_sym_3620.E 5 (aux_sym_4729.A 1 aux_sym_6930) * 2)) * aux_sym_6930) ≤ aux_sym_4729.A 12 aux_sym_6930 := by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  rintro x x' A B ν ⟨hx, χ, w⟩ ⟨hx', χ', w'⟩ e n0 t i j
  have b' := H _ _ χ χ' (P'⁻¹.1 * A * P.1) (P⁻¹.1 * B * P'.1) (2 * ν) w w' (by positivity) (by
    have c : ∀ (γ : aux_sym_5527 D.n) (Z : aux_sym_5046 D.n ℝ), matrixDef_73 γ.1 * (matrixDef_73 γ⁻¹.1 * Z) = Z := fun γ Z => by
      rw [← mul_assoc, show matrixDef_73 γ.1 * matrixDef_73 γ⁻¹.1 = 1 from (aux_eq_lem_10532 γ).1, one_mul]
    change (matrixDef_73 P.1)ᵀ * _ * matrixDef_73 P.1 * _ = ((matrixDef_73 P'.1)ᵀ * _ * matrixDef_73 P'.1 * _)ᵀ
    simp only [aux_eq_lem_13430, mul_assoc, c]
    simp only [transpose_mul, transpose_transpose, aux_sym_4960 hx', mul_assoc]
    rw [← mul_assoc (D.aux_sym_6532 x), ← e, mul_assoc]) (by
    rw [← aux_eq_lem_13430, trace_eq_lem_80, ← mul_assoc, trace_mul_comm]
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    linarith)
  have := aux_le_lem_10267 (B := P⁻¹.1) (aux_le_lem_10267 (A := P'.1) (fun i j => hp (i, j)) b') (fun i j => hp' (i, j)) i j
  rw [show P'.1 * (P'⁻¹.1 * A * P.1) * P⁻¹.1 = A by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]] at this
  refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (k.trans u)) n0.le))
  rw [Fintype.card_fin]
  push_cast
  refine le_of_le_of_eq (b := D.n * (D.n * (aux_sym_6930 * (aux_sym_3620.E 5 (aux_sym_4729.A 1 aux_sym_6930) * (2 * ν))) * aux_sym_6930)) (by gcongr) (by ring)
theorem aux_le_lem_4688 {P : aux_sym_5527 D.n} {c : ℝ} {C : ℕ} (H : auxDef_10664 D P c C) : ∀ U y N, D.aux_sym_22 P c y → D.aux_sym_5787 U y → D.AuxNs313 U N →
    AuxNs4273 U (C * N ^ 2) ∧ ∃ v, D.AuxNs244 U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  intro U y N r o d
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by push_cast; rfl)
  refine ⟨aux_sym_5684 ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
theorem aux_lem_6485 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_9828 : auxDef_11408) (s : aux_sym_4729.AuxNs4961.aux_sym_1601 D aux_sym_6930) {P P' : aux_sym_5527 D.n} {c : ℝ}
    (h1 : auxDef_10664 D P c aux_sym_6930) (h2 : auxDef_10664 D P' c aux_sym_6930) (h3 : auxDef_1335 D P P' c aux_sym_6930) (h4 : auxDef_1335 D P' P' c aux_sym_6930) : aux_sym_4729.AuxNs4685.auxDef_8928 D P P' c (aux_sym_4729.A 50 aux_sym_6930) := by
  obtain ⟨a, _, ha⟩ := aux_sym_4836 D aux_sym_6930 aux_sym_8675 s
  replace h1 := aux_le_lem_4688 h1
  replace h2 := aux_le_lem_4688 h2
  have := s.1
  have : aux_sym_6930 ≤ aux_sym_6930 := le_rfl
  have : ⌈(aux_sym_6930 : ℝ)⌉₊ ≤ aux_sym_6930 := (Nat.ceil_natCast aux_sym_6930).le
  have : Fintype.card (Fin 3 × Fin D.n × Fin D.n) ≤ aux_sym_4729.A 2 aux_sym_6930 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  have hk : ∀ X, (2 * (aux_sym_6930 * X ^ 2 + ⌈(aux_sym_6930 : ℝ)⌉₊ * (X + 1) + ⌈(aux_sym_6930 : ℝ)⌉₊ * (D.n * (((aux_sym_6930 * X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n) ≤ (X + 2) ^ aux_sym_4729.A 50 aux_sym_6930 := fun X => by repeat' first | exact aux_sym_4729.AuxNs4685.aux_le_lem_56 aux_sym_8675 | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.aux_sym_151 ‹_›) | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.up ‹_›) | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)) | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4685.aux_sym_4055 aux_sym_8675 | apply aux_sym_4729.AuxNs4685.aux_sym_7848 aux_sym_8675 | apply aux_sym_4729.AuxNs4685.aux_decl_331 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675
  intro y U X Y r aux_sym_1530 d
  obtain ⟨-, -, ⟨u, hu, hz⟩, aux_sym_1860, -⟩ := aux_sym_10256 D U y aux_sym_1530.1
  obtain ⟨N, nb, aux_sym_9322⟩ := (ha (D.aux_sym_5619 U) _ ((ha U _ (h1 U y X r aux_sym_1530.1 d).1).2 ⊥ (show (⊥ : aux_sym_5898 D.n) ≤ _ from bot_le)).2).1 y aux_sym_1860
  obtain ⟨v, aux_sym_2167⟩ := ((aux_sym_10256 D _ y aux_sym_1860).2.1 N).1 aux_sym_9322
  obtain ⟨S, S1, aux_sym_7370⟩ := aux_decl_297 (aux_sym_6930 * X ^ 2 + ⌈(aux_sym_6930 : ℝ)⌉₊ * (Y + 1) + ⌈(aux_sym_6930 : ℝ)⌉₊ * (D.n * N ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : aux_sym_3583 D.n ℝ) => ∃ V t, D.aux_sym_5787 V p ∧ D.AuxNs244 V X (of fun i j => d (0, i, j)) ∧
      AuxNs2409 D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (N : ℝ) • p - matrixDef_73 (of fun i j => d (2, i, j)) *ᵥ y ∈ aux_sym_4713 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ ⟨V', t', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩
    obtain rfl := le_antisymm (aux_sym_5684 a2 a1 fun _ => (aux_sym_6691.2 _).1) (aux_sym_5684 aux_sym_6691 aux_sym_8407 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (aux_injective_lem_139 D.mem
      (by rw [aux_eq_lem_12982, aux_eq_lem_12982, aux_sym_6438, aux_sym_9087] : ad D.L ℚ (aux_sym_7755 t) = ad D.L ℚ (aux_sym_7755 t'))) i)
    refine aux_eq_lem_4048 aux_sym_5791 aux_sym_8407 ⟨a1.1, ((aux_sym_4713 V).smul_mem_iff (aux_decl_421 aux_sym_2167).ne').1 ?_⟩ a3 aux_sym_5404
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem aux_sym_6135 aux_sym_7089)
  refine ⟨S, S1.trans (le_trans ?_ (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  · have := X.le_add_right Y
    have := Y.le_add_left X
    have : N ≤ ((aux_sym_6930 * (X + Y) ^ 2 + 2) ^ a + 2) ^ a := nb.trans (by gcongr)
    gcongr
  have g := (((lv D 3).1 γ).1 hγ).1
  have h_step_8300 := ((aux_sym_5791 D U y aux_sym_1530.1).1 x m).1
  have o' := (aux_sym_122.aux_sym_79 lv aux_sym_6849 g h_step_8300).1
  obtain ⟨-, v', h_step_7448, aux_sym_8407⟩ := h2 _ _ X r' o' (aux_sym_122.aux_lem_17073 g d)
  have p' := aux_lem_30875 g pi
  have aux_sym_6691 := h4 _ _ _ _ (Y + 1 : ℕ) r' r' (aux_sym_3752 (aux_lem_313 p')) (by positivity) (by
    have : (γ.1 *ᵥ t) ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ γ.1 *ᵥ t = aux_decl_12 D t t := by
      conv_rhs => rw [aux_decl_12, ← aux_eq_lem_15457 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [neg_mul, trace_neg, ← trace_eq_lem_82, this]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have aux_sym_5404 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * N ^ 2 + 1 : ℕ) r r' (by
    rw [aux_eq_lem_13430, aux_eq_lem_13430, transpose_mul, mul_assoc, aux_eq_lem_12043 g, ← mul_assoc, aux_sym_2364 aux_sym_2167 (aux_sym_10256 D U x h_step_8300).2.2.2.1, ← mul_assoc]
    refine congrArg (· * _) (aux_lem_10768 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, aux_lem_31129, aux_lem_31129, aux_sym_122.aux_eq_lem_5950 aux_sym_1860 m.2 (aux_decl_233 aux_sym_2167 b)]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact aux_sym_7726 aux_sym_2167 aux_sym_1860)
  refine aux_sym_7370 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_step_7448, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(aux_sym_8407 i j).trans (Nat.cast_le.2 (by omega)), (aux_sym_119 (aux_sym_6691 i j)).trans (Nat.cast_le.2 (by omega)),
      (aux_sym_119 (aux_sym_5404 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := aux_sym_838 aux_sym_2167 aux_sym_1860 hz
    rw [mulVec_sub, aux_sym_115 aux_sym_1860 (aux_decl_233 aux_sym_2167 u) fun z k => (aux_decl_287 aux_sym_2167 u k).trans (mul_eq_zero_of_right _
      (((aux_sym_9828 D).2 y aux_sym_1530.1.1).2.2 U ((aux_sym_5655 D U y).2 aux_sym_1530).2.1 u hu z k)), sub_zero] at e
    change (N : ℝ) • matrixDef_73 γ.1 *ᵥ x - matrixDef_73 (γ.1 * v) *ᵥ y ∈ _
    rw [aux_eq_lem_13430, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add]
    exact aux_sym_122.aux_mem_lem_127 (Submodule.smul_mem _ _ (add_mem m.2 hu))
theorem aux_lem_33176 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (lv : F.aux_sym_3085) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_9739 : AuxNs81) (s : aux_sym_4729.AuxNs4961.aux_sym_1601 D aux_sym_6930) (aux_sym_3555 : aux_sym_4729.AuxNs5415.finsetCardDef_20 D aux_sym_6930) : aux_sym_4729.AuxNs4685.auxDef_9022 D (aux_sym_4729.A 50 aux_sym_6930) := by
  obtain ⟨c, PP, ⟨hc, R⟩, -, h1⟩ := aux_sym_3555
  obtain ⟨a, _, ha⟩ := aux_sym_4836 D aux_sym_6930 aux_sym_8675 s
  have : aux_sym_6930 ≤ aux_sym_6930 := le_rfl
  have hk : ∀ X, (((aux_sym_6930 * X ^ 2 + 2) ^ a + aux_sym_6930 * X ^ 2 + 2) ^ a + aux_sym_6930 * X ^ 2 + 2) ^ a ≤ (X + 2) ^ aux_sym_4729.A 50 aux_sym_6930 := fun X => by repeat' first | exact aux_sym_4729.AuxNs4685.aux_le_lem_56 aux_sym_8675 | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.aux_sym_151 ‹_›) | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.up ‹_›) | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)) | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4685.aux_sym_4055 aux_sym_8675 | apply aux_sym_4729.AuxNs4685.aux_sym_7848 aux_sym_8675 | apply aux_sym_4729.AuxNs4685.aux_decl_331 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675
  intro U y x X N₁ o hm m d aux_sym_822
  obtain ⟨γ, hγ, P, hP, r⟩ := R x m.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (aux_sym_122.aux_sym_79 lv aux_sym_6849 g ((aux_sym_5791 D U y o).1 x m).1).1
  have e := (aux_sym_6849 D D _ U y ((lv D 1).2 γ g) o).2.2.2.1
  rw [aux_sym_122.aux_eq_lem_9447] at e
  obtain ⟨V, a1, a2, d'⟩ := (((aux_sym_9739 D).2 x m.1).2 N₁ aux_sym_822).1 γ hγ
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_decl_282 o' (aux_sym_122.aux_sym_7798 g o.1) (e ▸ Submodule.map_mono hm) ((aux_sym_122.aux_sym_79 lv aux_sym_6849 g o).2.1.le ⟨x, m, rfl⟩).2 a1 a2
  have s1 := mono (Y := aux_sym_6930 * (X + N₁) ^ 2) (aux_le_lem_4688 (h1 P hP).1 _ _ X r o' (aux_sym_122.aux_lem_17073 g d)).1 (by gcongr; omega)
  have s2 := mono (Y := aux_sym_6930 * (X + N₁) ^ 2) (aux_le_lem_4688 (h1 P hP).1 _ _ N₁ r (aux_lem_4423 a1) d').1 (by gcongr; omega)
  obtain ⟨N, nb, aux_sym_9054⟩ := (ha _ _ (aux_decl_213 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ (mono s2 (Nat.le_add_left _ _))).2 _
    (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))).1 (Nat.le_add_right _ _)))).1 _ (aux_lem_4423 aux_sym_8407)
  have := (((aux_sym_9739 D).2 _ aux_sym_8407.1).2 N ⟨_, aux_sym_8407, aux_sym_6691, aux_sym_9054⟩).1 γ⁻¹ (inv_mem hγ)
  rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324] at this
  exact ⟨N, this, nb.trans (hk _)⟩
theorem aux_lem_19898 (aux_sym_10256 : F.aux_sym_3740) : aux_sym_4729.AuxNs4685.auxDef_1151 := fun F g re D R b s u => by
  classical
  have s' := aux_sym_4729.AuxNs4685.aux_lem_30134 s (aux_sym_4729.AuxNs4685.aux_sym_10656 g R)
  have aux_sym_8675 := s'.1
  have p : (0 : ℝ) < F R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) aux_sym_8675)
  have := s'.2.1.1
  have : F R ≤ F R := le_rfl
  obtain ⟨S, S1, aux_sym_7370⟩ := aux_decl_297 (F R) (fun (d : Fin D.n × Fin D.n → ℤ) (P : aux_sym_5527 D.n) => P.1 = of fun i j => d (i, j))
    fun d p q a b => Units.ext (a.trans b.symm)
  refine ⟨1 / F R, S.filter (aux_sym_4729.aux_sym_4990 (F R)), ⟨one_div_pos.2 p, fun y m => ?_⟩, ((Finset.card_filter_le _ _).trans S1).trans
    ((aux_sym_4729.AuxNs4685.aux_sym_249 g (i := 1) (j := 9) (by simp only [Fintype.card_prod, Fintype.card_fin, Function.iterate_one]; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)).trans u),
    fun P a => ⟨fun U y N r o d => ?_, fun P' a' => aux_lem_8803 aux_sym_8675 (one_div_pos.2 p) ‹_› (by rw [one_div, inv_inv])
      (Finset.mem_filter.1 a).2 (Finset.mem_filter.1 a').2 ((aux_sym_4729.AuxNs4685.aux_sym_249 g (i := 1) le_rfl).trans u)⟩⟩
  · obtain ⟨γ, a, P, k, r⟩ := (re D R s).1 y m
    exact ⟨γ, a, P, Finset.mem_filter.2 ⟨aux_sym_7370 (fun q => P.1 q.1 q.2) P (fun q => by exact_mod_cast (k _ _).1) rfl, k⟩, r⟩
  · obtain ⟨v, aux_sym_2167⟩ := ((aux_sym_10256 D U y o).2.1 N).1 d
    refine ⟨v, fun i j => ?_, aux_sym_2167.2⟩
    have := ((re D _ s').2.1 U y N v ⟨P, (Finset.mem_filter.1 a).2, r⟩ o aux_sym_2167 i j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((aux_sym_4729.AuxNs4685.aux_sym_249 g (i := 2) (j := 0) (aux_sym_4729.AuxNs4961.aux_sym_151 le_rfl)).trans u)) (sq_nonneg _))
    exact_mod_cast this
theorem aux_lem_31264 {b : ℕ} (h : aux_sym_4729.AuxNs5415.finsetCardDef_20 D b) : aux_sym_4729.AuxNs4961.auxDef_1026 D b := fun x m => by
  obtain ⟨c, PP, ⟨-, R⟩, -, h⟩ := h
  obtain ⟨γ, a, P, k, r⟩ := R x m
  exact ⟨γ, a, fun U N o d => (aux_le_lem_4688 (h P k).1 U _ N r o d).2⟩
end aux_sym_6671.aux_sym_2902.aux_sym_463
