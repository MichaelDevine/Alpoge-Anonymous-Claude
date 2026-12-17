import Proofs.Matrix.MatrixSubmoduleLinearMapLt2
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_6270
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A
open NormedSpace (exp)
open W (auxDef_194 aux_sym_4831 aux_sym_1372 aux_sym_816 matrixDef_334)
open aux_sym_10665.P (aux_sym_4150)
open aux_sym_9078 (AuxNs196 toR matrixDef_73 aux_sym_2941)

variable {H D : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : aux_sym_3583 D.n ℝ} {l l' : aux_sym_5046 D.n ℚ} {g : ℕ}
theorem aux_sym_3390 {n : ℕ} {S : Submodule ℝ (aux_sym_3583 n ℝ)} {A : aux_sym_5046 n ℝ} {x : aux_sym_3583 n ℝ} (h : ∀ t : ℝ, exp (t • A) *ᵥ x - x ∈ S) : A *ᵥ x ∈ S :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S _).1 fun f m => (aux_sym_2962.AuxNs4467.aux_sym_3501 A x f).unique (by
    simpa only [fun t => sub_eq_zero.1 ((map_sub f _ _).symm.trans ((Submodule.mem_dualAnnihilator f).1 m _ (h t)))]
      using hasDerivAt_const (0 : ℝ) (f x))
theorem aux_lem_27367 (s : auxDef_194 H) {U : aux_sym_5898 H.n} (h : ∀ y ∈ H.X, ∀ x ∈ H.X, x - y ∈ aux_sym_4713 U) (v : aux_sym_3583 H.n ℚ) : v ∈ U :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun f m => aux_sym_3853 f (fun u v => (Submodule.mem_dualAnnihilator f).1 m _
    ((top s (U := U.comap (ad H.L ℚ u).mulVecLin) fun y p => comap_iff_of_matrix_lem.2 (aux_eq_lem_11692 (L := H.L) u ▸ aux_sym_3390 fun t =>
      h y p _ (aux_sym_8511 (L := H.L) t _ ▸ exp_mem_lem_9 _ p))).ge (Submodule.mem_top (x := v)))) v
variable (s : MatrixStruct4 D l' H φ z)
include s
theorem aux_lem_11875 (f : aux_sym_4831 D (aux_sym_1372 l') ⊆ aux_sym_4831 D (aux_sym_1372 l)) : (∀ x, aux_sym_1372 l *ᵥ aux_sym_4062 φ *ᵥ x = aux_sym_4062 φ *ᵥ x) ∧ aux_sym_1372 l *ᵥ z = z := by
  have a : ∀ y ∈ H.X, aux_sym_4062 l *ᵥ (aux_sym_4062 φ *ᵥ y + z) = aux_sym_4062 φ *ᵥ y + z := fun y m => (f (s.aux_sym_4418.subset ⟨y, m, rfl⟩)).2
  have b : l * φ = φ := mulVec_injective (funext (aux_lem_27367 s.hom.1 (U := LinearMap.eqLocus (l * φ).mulVecLin φ.mulVecLin) fun y p x r =>
    aux_lem_33201.2 fun t => show (l * φ) *ᵥ _ = φ *ᵥ _ by
      rw [← eq_of_matrix_linear_map_lem_13, ← eq_of_matrix_linear_map_lem_13, aux_eq_lem_15563, ← mulVec_mulVec, mulVec_sub, ← add_sub_add_right_eq_sub _ _ z, mulVec_sub, a x r, a y p]))
  have c : ∀ x, aux_sym_4062 l *ᵥ aux_sym_4062 φ *ᵥ x = aux_sym_4062 φ *ᵥ x := fun x => by rw [mulVec_mulVec, ← aux_eq_lem_15563, b]
  exact ⟨c, add_left_cancel (((congrArg (· + aux_sym_4062 l *ᵥ z) (c _)).symm.trans (mulVec_add _ _ _).symm).trans (a _ aux_sym_4150))⟩
theorem aux_sym_7989 (i : D.AuxNs199 D l') {v : aux_sym_3583 D.n ℚ} (f : aux_sym_1372 l' *ᵥ aux_sym_8218 v = aux_sym_8218 v) : ad D.L ℝ (aux_sym_8218 v) *ᵥ z = 0 := by
  obtain ⟨q, q0, k⟩ := s.aux_sym_9261
  have h := aux_lem_28567 s k
  have a : ∀ y ∈ H.X, ad D.L ℝ (aux_sym_8218 v) *ᵥ (aux_sym_4062 φ *ᵥ y + z) ∈ aux_sym_4713 (Submodule.map φ.mulVecLin ⊤) := fun y m => aux_sym_3390 fun t => by
    have e : exp _ * aux_sym_4062 l' = aux_sym_4062 l' * exp _ := exp_mem_of_subalgebra_lem (AuxNs1221 _) (aux_eq_lem_2081 t (show ad D.L ℝ (aux_sym_8218 v) * aux_sym_4062 l' = aux_sym_4062 l' * ad D.L ℝ (aux_sym_8218 v) by
      rw [aux_eq_lem_6556 i.2.2, show aux_sym_4062 l' *ᵥ aux_sym_8218 v = _ from f]))
    obtain ⟨x, -, r⟩ := s.aux_sym_4418.superset (show exp (t • ad D.L ℝ (aux_sym_8218 v)) *ᵥ (aux_sym_4062 φ *ᵥ y + z) ∈ aux_sym_4831 D (aux_sym_1372 l') from
      ⟨aux_sym_8511 (L := D.L) t _ ▸ exp_mem_lem_9 _ (h.mem y m), (aux_sym_6373 e _).symm.trans (congrArg _ (s.aux_sym_4418.subset ⟨y, m, rfl⟩).2)⟩)
    exact aux_lem_7492 φ ▸ ⟨x - y, aux_lem_29828, by rw [← r, map_sub, add_sub_add_right_eq_sub]; rfl⟩
  have e : ∀ y, aux_sym_4062 (ad D.L ℚ v * φ) *ᵥ y = ad D.L ℝ (aux_sym_8218 v) *ᵥ aux_sym_4062 φ *ᵥ y := fun y => by rw [aux_eq_lem_15563, aux_eq_lem_11692, mulVec_mulVec]
  have b := comap_iff_of_matrix_lem.1 (aux_lem_33201.2 fun t => aux_lem_27367 s.hom.1 (U := (Submodule.map φ.mulVecLin ⊤).comap (ad D.L ℚ v * φ).mulVecLin)
    (fun y p x r => comap_iff_of_matrix_lem.2 (by
      rw [e, mulVec_sub, ← add_sub_add_right_eq_sub _ _ z, mulVec_sub]; exact sub_mem (a x r) (a y p))) (t ∘ H.y₀))
  obtain ⟨u, -, r⟩ := (aux_lem_7492 φ).le (sub_mem (a _ aux_sym_4150) b)
  rw [e, mulVec_add, add_sub_cancel_left, mulVecLin_apply] at r
  rw [← r, eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_7 (R := ℝ) H.mem) (dotProduct_eq_zero (u ᵥ* _) fun x => ?_), mulVec_zero]
  refine (smul_eq_zero_iff_right (Rat.cast_ne_zero.2 q0.ne' : (q : ℝ) ≠ 0)).1 ?_
  rw [← dotProduct_mulVec, ← dotProduct_smul, ← smul_mulVec, ← h.aux_sym_9261, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u,
    vecMul_transpose, r, aux_eq_lem_10312, neg_dotProduct, aux_eq_lem_8861, mulVec_mulVec x, h.aux_sym_7755]
  simp
omit s
theorem sum_eq_lem_774 (r : Fin D.n → AuxNs196 g ℚ) (x : aux_sym_3583 H.n ℝ) : aux_sym_74 H (fun k => ∑ i, φ i k • r i) x = aux_sym_74 D r (aux_sym_4062 φ *ᵥ x) := Matrix.ext fun a b => by
  simp only [aux_sym_74, toR, aux_sym_4062, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
theorem aux_lem_21590 {A : AuxNs196 g ℤ} (h : aux_sym_2941 (matrixDef_73 A)) : aux_sym_2941 A ∧ ((aux_decl_777 A : ℤ) : ℝ) = -(matrixDef_73 A ^ 2).trace := by
  let f : AuxNs196 g ℤ →+* AuxNs196 g ℝ := (Int.castRingHom ℝ).mapMatrix
  have a : aux_sym_2941 A := Matrix.map_injective (Int.cast_injective (α := ℝ)) (show f _ = f 0 by
    rw [map_add, map_mul, map_mul, map_zero, show f (J _ ℤ) = J _ ℝ from Matrix.map_J _ _]; exact h)
  refine ⟨a, ?_⟩
  rw [aux_decl_777, mul_assoc _ Aᵀ, eq_neg_of_add_eq_zero_left a, mul_neg, ← mul_assoc, J_squared, neg_mul, neg_mul, one_mul, neg_mul, neg_neg,
    ← sq, show matrixDef_73 A ^ 2 = f (A ^ 2) from (map_pow f A 2).symm]
  simp [f, trace, -map_pow]
theorem aux_sym_4363 (w : auxDef_4082) (aux_sym_7392 : auxDef_961) (aux_sym_5344 : auxDef_5048) : sumDef_34 := fun q' n g q => by
  obtain ⟨c₁, aux_sym_5344⟩ := aux_sym_5344 n
  obtain ⟨c₂, aux_sym_1771⟩ := U.aux_sym_2728 w aux_sym_7392 n
  refine ⟨n * 2 + 1 + (2 * c₁ + 2) * c₂ + ⌈q'⌉₊, fun D l r τ B aux_sym_9054 s d C l' H φ z f i _ dl S ⟨o, aux_sym_543, aux_sym_9003, h_step_7180⟩ k => ?_⟩
  have h := aux_lem_28567 S k
  have fx : ∀ y ∈ H.X, aux_sym_4062 φ *ᵥ y + z ∈ aux_sym_4831 D (aux_sym_1372 l') := fun y m => S.aux_sym_4418.subset ⟨y, m, rfl⟩
  obtain ⟨⟨f1, f2⟩, aux_sym_2616, aux_sym_9157⟩ := aux_lem_11875 S f, aux_lem_11875 S subset_rfl
  choose e e0 e1 e2 using C.inv.2.2.2.1
  choose R hR using fun i a b => ((e2 i a b).trans (Finset.dvd_prod_of_mem e (Finset.mem_univ i)))
  have aux_sym_5432 : 0 < ∏ i, e i := Finset.prod_pos fun i _ => e0 i
  have aux_sym_10280 : ∏ i, e i ≤ (B + 2) ^ n := (Finset.prod_le_pow_card _ _ (B + 2) fun i _ => (e1 i).trans (by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by simpa using aux_sym_9054))
  generalize ∏ i, e i = E at hR aux_sym_5432 aux_sym_10280
  replace hR : ∀ i a b, (E : ℚ) * r i a b = (R i a b * (r i a b).num : ℤ) := fun i a b => by
    rw [hR i a b]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  have aux_sym_9569 : ∀ {a b}, a ≤ b → (B + 2) ^ a ≤ (B + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have aux_sym_8407 : B ≤ (B + 2) ^ 1 := by simp
  obtain ⟨ζ, Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := C.aux_sym_5619
  obtain ⟨y, aux_sym_2778, y2, -⟩ := aux_sym_5344 D B aux_sym_9054 s d B l' _ i dl (fx _ aux_sym_4150)
  obtain ⟨v, a, a1, a2⟩ := aux_sym_1771 D B aux_sym_9054 s d ((B + B + 2) ^ c₁ + B) ![l, l'] y (by positivity) (Fin.forall_fin_two.2
    ⟨⟨C.inv.1, aux_sym_7990.aux_lem_9774 C.inv.2.2.1 le_add_self, (f aux_sym_2778).2⟩, i, aux_sym_7990.aux_lem_9774 dl le_add_self, aux_sym_2778.2⟩) (aux_sym_7990.aux_lem_18024 y2 le_self_add)
  simp only [Fin.forall_fin_two, cons_val_zero, cons_val_one] at a1 a2
  let ρ : aux_sym_3583 D.n ℝ →ₗ[ℝ] AuxNs196 g ℝ := Fintype.linearCombination ℝ fun k => toR (r k)
  have A1 : ∀ j, ∃ A : AuxNs196 g ℤ, matrixDef_73 A = (E : ℝ) • ρ (aux_sym_3459 (a j)) := fun j => ⟨of fun b c => ∑ i, a j i * (R i b c * (r i b c).num),
    Matrix.ext fun b c => by
      simp only [ρ, matrixDef_73, toR, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul,
        Finset.mul_sum, Int.cast_sum, Int.cast_mul (a j _)]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]; exact congrArg₂ _ (Rat.cast_intCast _).symm (by exact_mod_cast (hR i b c).symm)⟩
  choose A A1 using A1
  have cm : ∀ j u, aux_sym_1372 l *ᵥ u = u → aux_sym_1372 l' *ᵥ u = u → matrixDef_73 (A j) * ρ u = ρ u * matrixDef_73 (A j) := fun j u p p' => by
    have := (C.lie u _ p (a1 j).1.1.2).2
    rw [(a2 u ⟨p, p'⟩).1 j, show aux_sym_74 D r 0 = 0 from ρ.map_zero, sub_eq_zero] at this
    rw [A1, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this.symm
  have aux_sym_2279 : ∀ M N : AuxNs196 g ℤ, matrixDef_73 M * matrixDef_73 N = matrixDef_73 N * matrixDef_73 M → M * N = N * M := fun M N e => Matrix.map_injective
    (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans (e.trans (Matrix.map_mul (f := Int.castRingHom ℝ)).symm))
  have aux_sym_3384 : ∀ M ∈ Z, ∀ j, M * A j = A j * M := fun M m j => aux_sym_2279 _ _ (by
    rw [A1, smul_mul_assoc, mul_smul_comm]; exact congrArg _ ((aux_sym_619 M m).2.2.2 _ (a1 j).1.1.2))
  have nn : ∀ y v, aux_sym_8639 D (aux_sym_4062 φ *ᵥ y + z) (aux_sym_4062 φ *ᵥ v) = q' * aux_sym_8639 H y v := fun y v => by
    rw [aux_sym_8639, ← vecMul_transpose _ v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec,
      show (aux_sym_4062 φ)ᵀ * D.aux_sym_6532 (aux_sym_4062 φ *ᵥ y + z) * aux_sym_4062 φ = _ from h.aux_sym_9137 y, smul_mulVec, dotProduct_smul]; rfl
  refine ⟨⟨⟨by simp, rfl, by simp, fun y m => by simpa using m⟩, mul_one _, ⟨1, one_pos, aux_sym_9569 (Nat.zero_le _), fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, fun k => ⟨E, aux_sym_5432, aux_sym_10280.trans (aux_sym_9569 (by omega)), fun b c => ?_⟩, mul_pos C.inv.2.2.2.2 (aux_sym_3213 S k)⟩,
    fun x x' _ _ => ?_, ⟨ζ + (2 : ℝ) • ρ z, Z ∪ Set.range A, add_mem (Submodule.span_mono (Set.image_mono Set.subset_union_left) aux_sym_7014)
      (Submodule.smul_mem _ _ (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ ((a2 z ⟨f2, aux_sym_9157⟩).2 fun j => aux_sym_7989 S i (a1 j).1.2.1)))), ?_,
      fun y m => ⟨(aux_sym_2634 _ (f (fx y m.1))).1, ?_⟩⟩, fun y m u _ => ⟨?_, fun t => ?_⟩⟩
  · obtain rfl : o = 1 := by omega
    rw [← Int.natCast_dvd_natCast, show (∑ i, φ i k • r i) b c = Rat.divInt (∑ i, (φ i k).num * (R i b c * (r i b c).num)) E by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast aux_sym_5432.ne'), Matrix.sum_apply, Finset.sum_mul, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Int.cast_mul, ← hR, Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 (h_step_7180 i k))]; simp; ring]
    exact Rat.den_dvd _ _
  · simp only [sum_eq_lem_774, ← aux_sym_6373 (h.hom x)]
    exact C.lie _ _ (f1 x) (f1 x')
  · rintro _ ⟨j, rfl⟩
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 aux_sym_5432.ne' : (E : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨_, .inr ⟨j, rfl⟩,
      (A1 j).trans (ρ.map_smul _ _).symm⟩)
  · rintro M (m | ⟨j, rfl⟩)
    · exact ⟨(aux_sym_619 M m).1.trans (Nat.cast_le.2 (aux_sym_8407.trans (aux_sym_9569 (by omega)))), (aux_sym_619 M m).2.1, by
        rintro N (t | ⟨j, rfl⟩); exacts [(aux_sym_619 M m).2.2.1 N t, aux_sym_3384 M m j], fun x _ => sum_eq_lem_774 r x ▸ (aux_sym_619 M m).2.2.2 _ (f1 x)⟩
    obtain ⟨p1, p2⟩ := aux_lem_21590 (A := A j) (by
      rw [A1, aux_sym_2941, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add]
      exact smul_eq_zero_of_right _ (C.lie _ _ (a1 j).1.1.2 f2).1)
    refine ⟨Int.cast_le (R := ℝ).1 ?_, p1, ?_, fun x _ => sum_eq_lem_774 r x ▸ cm j _ (f1 x) (aux_sym_2616 x)⟩
    · have t := ((C.aux_sym_752 y (f aux_sym_2778) _ (a1 j).1.1.2).2 ((a2 y ⟨(f aux_sym_2778).2, aux_sym_2778.2⟩).1 j)).trans (mul_le_mul_of_nonneg_left (a1 j).2 B.cast_nonneg)
      rw [p2, A1, smul_pow, trace_smul, ← smul_neg, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans ?_
      have u : (B + B + 2) ^ c₁ ≤ (B + 2) ^ (2 * c₁) := (Nat.pow_le_pow_left (by nlinarith) _).trans_eq (pow_mul _ 2 _).symm
      have : E ^ 2 * (B * (B + ((B + B + 2) ^ c₁ + B) + 2) ^ c₂) ≤ _ := (Nat.mul_le_mul (Nat.pow_le_pow_left aux_sym_10280 2) (Nat.mul_le_mul aux_sym_8407
        (Nat.pow_le_pow_left (show _ ≤ (B + 2) ^ (2 * c₁ + 2) by
          rw [pow_add]; nlinarith [Nat.le_mul_of_pos_right B (show 0 < (B + 2) ^ (2 * c₁) by positivity), Nat.one_le_pow (2 * c₁) (B + 2)
            (by omega), Nat.zero_le (B * B * (B + 2) ^ (2 * c₁))]) _))).trans
        ((le_of_eq (by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc])).trans (aux_sym_9569 (Nat.le_add_right _ ⌈q'⌉₊)))
      exact_mod_cast this
    · rintro N (t | ⟨j', rfl⟩)
      exacts [(aux_sym_3384 N t j).symm, aux_sym_2279 _ _ (by rw [A1 j', mul_smul_comm, smul_mul_assoc, cm j _ (a1 j').1.1.2 (a1 j').1.2.2])]
  · rw [sum_eq_lem_774]
    exact (aux_sym_2634 _ (f (fx y m.1))).2.trans ((congrArg ((2 : ℝ) • · + ζ) (ρ.map_add _ _)).trans (by
      rw [smul_add, add_assoc, add_comm _ ζ]; rfl))
  · rintro ⟨u, rfl⟩
    rw [sum_eq_lem_774, mulVecLin_apply, (C.aux_sym_752 _ (f (fx y m.1)) _ (f1 _)).1 ⟨_, aux_sym_6373 (h.aux_sym_2692 y) u⟩, nn, Rat.cast_mul, mul_assoc]
  · rw [sum_eq_lem_774]
    refine ((C.aux_sym_752 _ (f (fx y m.1)) _ (f1 _)).2 (by rw [aux_sym_6373 (h.aux_sym_2692 y), t, mulVec_zero])).trans ?_
    rw [nn, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (show (q' : ℝ) ≤ (⌈q'⌉₊ : ℕ) by exact_mod_cast Nat.le_ceil q')
      B.cast_nonneg).trans ?_) (aux_sym_7990.aux_le_lem_9115 m.1 u)
    exact_mod_cast (Nat.mul_le_mul aux_sym_8407 (aux_sym_7990.aux_le_lem_10351 _ B)).trans ((pow_add _ _ _).ge.trans (aux_sym_9569 (by omega)))
end aux_sym_6671.aux_sym_6529.aux_sym_6270
