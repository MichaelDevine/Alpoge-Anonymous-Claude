import Proofs.Galois.GaloisIntermediateFieldNumberField60
import Proofs.Matrix.MatrixSubmoduleLinearMapIff13
import Proofs.Galois.GaloisPolyTrace
import Proofs.Galois.GaloisIntermediateFieldPolyEq10
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq7
import Proofs.Galois.GaloisIntermediateFieldNumberField53

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_10271
open Matrix Module Complex aux_sym_6671.L aux_sym_6671.Top.U
open AuxNs5964 (aux_sym_5908 aux_sym_638)
open aux_sym_7836 (AuxNs5604)
variable {n : ℕ} {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {U V : aux_sym_5898 D.n} {a b : aux_sym_3583 D.n ℂ}

theorem of_complex_lem_4 {R : Subring ℂ} {G : aux_sym_5046 n ℤ} {e : ℂ} {w : aux_sym_3583 n ℂ} (h : ∀ i, e * (G.map (Int.cast : ℤ → ℂ) *ᵥ w) i ∈ R) (i) :
    e * G.det * w i ∈ R := by
  have : G.adjugate.map (Int.castRingHom ℂ) *ᵥ G.map (Int.castRingHom ℂ) *ᵥ w = (G.det : ℂ) • w := by
    rw [mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, ← RingHom.mapMatrix_apply, map_zsmul, map_one, smul_mulVec, one_mulVec,
      Int.cast_smul_eq_zsmul]
  rw [mul_assoc, show (G.det : ℂ) * w i = _ from (congrFun this i).symm, mulVec, dotProduct, Finset.mul_sum]
  exact sum_mem fun j _ => by rw [mul_left_comm]; exact mul_mem (intCast_mem R _) (h j)
def aux_sym_7508 {ν : AbsoluteValue ℂ ℝ} (aux_sym_2268 : IsNonarchimedean ν) : Subring ℂ where
  carrier := {a | ν a ≤ 1}
  mul_mem' a b := (ν.map_mul _ _).trans_le (mul_le_one₀ a (ν.nonneg _) b)
  one_mem' := ν.map_one.le
  add_mem' a b := (aux_sym_2268 _ _).trans (max_le a b)
  zero_mem' := ν.map_zero.trans_le zero_le_one
  neg_mem' a := (ν.map_neg _).trans_le a
theorem coprime_lem_18 {p : ℕ} (v : AuxNs5604 p) {t : ℚ} (h : v.ν t ≤ 1) : t.den.Coprime p := ((Nat.Prime.coprime_iff_not_dvd v.hp.1).2 fun ⟨s, e⟩ => by
  have u := Top.AuxNs6648.aux_sym_303 v.aux_sym_2268 v.hp.1 (AuxNs5964.aux_lem_102 v) (t := t.num) fun d => v.hp.1.one_lt.ne'
    (Nat.eq_one_of_dvd_coprimes t.reduced (Int.natCast_dvd.1 d) ⟨s, e⟩)
  rw [show (t.num : ℂ) = p * (s * t) by rw [← mul_assoc, ← Nat.cast_mul, ← e]; exact_mod_cast t.den_mul_eq_num.symm, map_mul] at u
  exact ((mul_le_of_le_one_right (v.ν.nonneg _) ((aux_sym_7508 v.aux_sym_2268).mul_mem (natCast_mem (aux_sym_7508 v.aux_sym_2268) s) h)).trans_lt (AuxNs5964.aux_lem_102 v)).ne u).symm
theorem aux_sym_8326 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) {η : aux_sym_5046 n ℚ} {H : aux_sym_5046 n ℂ} (s : (minpoly ℚ η).Separable) (u : ∀ a ∈ aux_sym_638 η, ‖a‖ = 1) {p p' j : ℕ}
    (v : AuxNs5604 p) (v' : AuxNs5604 p') (h : ∀ a ∈ aux_sym_638 η, v.ν (p * a) ≤ 1) (h' : ∀ a ∈ aux_sym_638 η, v'.ν (p' * a) ≤ 1) {A : aux_sym_5046 n ℤ}
    (hA : A.map (Int.cast : ℤ → ℂ) = ((p * p' : ℕ) : ℂ) ^ j • η.map (Rat.cast : ℚ → ℂ)) {κ : ℂ → ℤ}
    (e : ∀ (a : ℂ) z, η.map (Rat.cast : ℚ → ℂ) *ᵥ z = a • z → H *ᵥ z = (κ a : ℂ) • z) :
    ∃ E : ℤ, E ≠ 0 ∧ E.natAbs ≤ ((p * p' * 2) ^ n) ^ n ∧ ∀ i k, E * H i k ∈ AuxNs4330 (p * p') := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ, ∀ a, a ∈ T ↔ a ∈ aux_sym_638 η := ⟨_, fun _ => ((minpoly ℚ η).rootSet_finite ℂ).mem_toFinset⟩
  have aux_sym_10075 : T.card ≤ n := by
    rw [← Set.ncard_coe_finset, show (T : Set ℂ) = aux_sym_638 η from Set.ext hT]
    exact (Polynomial.ncard_rootSet_le _ ℂ).trans ((Polynomial.natDegree_le_of_dvd η.minpoly_dvd_charpoly
      η.charpoly_monic.ne_zero).trans_eq (η.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n)))
  have t : ∀ a ∈ T, a ∈ AuxNs4330 (p * p') := fun a m =>
    let ⟨z, z0, w⟩ := aux_lem_29810.1 ((hT a).1 m); ⟨j, aux_lem_6541 ⟨z, z0, by rw [hA, smul_mulVec, w, smul_smul]⟩⟩
  have l := aux_sym_9907 s (fun a m => (hT a).2 (aux_lem_29810.2 m)) t (fun i k => ⟨j, (congrArg (IsIntegral ℤ) (congrFun₂ hA i k)).mp
    (isIntegral_intCast _)⟩) (p * p') e
  have m : ∀ R : Subring ℂ, (∀ a ∈ T, ((p * p' : ℕ) : ℂ) * a ∈ R) → ∏ a ∈ T, ∏ b ∈ T.erase a, (((p * p' : ℕ) : ℂ) * (a - b)) ∈ R :=
    fun R h => prod_mem fun a m => prod_mem fun b m' => mul_sub (α := ℂ) _ a b ▸ sub_mem (h a m) (h b (Finset.mem_of_mem_erase m'))
  have q0 := mul_pos v.hp.1.pos v'.hp.1.pos
  obtain ⟨r, hr⟩ := aux_sym_2962.AuxNs5446.eq_of_complex_lem_251 a2 (c := ∏ a ∈ T, ∏ b ∈ T.erase a, (((p * p' : ℕ) : ℂ) * (a - b))) fun σ => by
    have w : ∀ a, a ∈ T ↔ σ a ∈ T := fun a => by
      rw [hT, hT]; exact ⟨AuxNs5964.aux_decl_216 σ, fun m => σ.symm_apply_apply a ▸ AuxNs5964.aux_decl_216 σ.symm m⟩
    simp only [map_prod]
    exact Finset.prod_equiv σ.toEquiv w fun a _ => Finset.prod_equiv σ.toEquiv (fun b => by simp [← w]) fun b _ => by simp
  have d := aux_lem_969 (hr ▸ m _ fun a b => mul_mem (natCast_mem _ _) (t a b)) (Nat.Coprime.mul_right
    (coprime_lem_18 v (hr ▸ m (aux_sym_7508 v.aux_sym_2268) fun a b => by
      rw [Nat.cast_mul, mul_right_comm]; exact mul_mem (h a ((hT a).1 b)) (natCast_mem _ _)))
    (coprime_lem_18 v' (hr ▸ m (aux_sym_7508 v'.aux_sym_2268) fun a b => by
      rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (h' a ((hT a).1 b)))))
  rw [← Rat.coe_int_num_of_den_eq_one d, Rat.cast_intCast] at hr
  refine ⟨r.num, Int.cast_ne_zero (α := ℂ).1 (hr ▸ Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b m =>
    mul_ne_zero (Nat.cast_ne_zero.2 q0.ne') (sub_ne_zero.2 (Finset.ne_of_mem_erase m).symm)), ?_, hr ▸ l⟩
  have k : ∀ (S : Finset ℂ) (f : ℂ → ℂ) (B : ℕ), 0 < B → S.card ≤ n → (∀ a ∈ S, ‖f a‖ ≤ B) → ‖∏ a ∈ S, f a‖ ≤ (B ^ n : ℕ) :=
    fun S f B b c g => by
      rw [norm_prod, Nat.cast_pow]
      refine le_trans ?_ (pow_le_pow_right₀ (Nat.one_le_cast.2 b) c)
      rw [← Finset.prod_const]
      gcongr with a m
      exact g a m
  have := k T _ _ (by positivity) aux_sym_10075 fun a m => k (T.erase a) (fun b => ((p * p' : ℕ) : ℂ) * (a - b)) (p * p' * 2) (by positivity)
    (Finset.card_erase_le.trans aux_sym_10075) fun b m' => by
      rw [norm_mul, norm_natCast, Nat.cast_mul (p * p')]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by
        rw [u a ((hT a).1 m), u b ((hT b).1 (Finset.mem_of_mem_erase m'))]; norm_num)) (Nat.cast_nonneg _)
  rw [← hr, norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this

def aux_sym_260 (x : aux_sym_3583 n ℝ) (σ : aux_sym_5908) : aux_sym_3583 n ℂ := σ ∘ (I • aux_sym_135 x)
theorem complex_eq_lem_159 (σ : aux_sym_5908) : ad D.L ℂ (aux_sym_260 x σ) = σ.toRingHom.mapMatrix (aux_decl_427 D.L (aux_sym_135 x)) := by
  rw [aux_decl_427, ← aux_sym_8511]; exact (H.AuxNs3977.aux_eq_lem_10227 σ.toRingHom (I • aux_sym_135 x)).symm
theorem complex_eq_lem_272 (h : x ∈ D.X) (σ : aux_sym_5908) : ad D.L ℂ (aux_sym_260 x σ) * ad D.L ℂ (aux_sym_260 x σ) * ad D.L ℂ (aux_sym_260 x σ) = ad D.L ℂ (aux_sym_260 x σ) := by
  rw [complex_eq_lem_159, ← map_mul, ← map_mul]; exact congrArg _ (aux_lem_30361 (aux_sym_122.aux_sym_4841 h))
theorem aux_mem_lem_1622 (h : x ∈ aux_sym_4713 U) (σ : aux_sym_5908) : aux_sym_260 x σ ∈ aux_sym_13 U := aux_lem_3956.2 fun φ => aux_lem_33201.1 h (φ ∘ₗ σ.toRingHom.toRatAlgHom.toLinearMap ∘ₗ
  LinearMap.mulLeft ℚ I ∘ₗ ofRealHom.toRatAlgHom.toLinearMap)
theorem complex_mem_lem_3 {u} (h : u ∈ U) : aux_sym_10744 ℂ u ∈ aux_sym_13 U := Submodule.subset_span ⟨u, h, rfl⟩
theorem aux_lem_9387 (h : ∀ u ∈ U, ∀ v ∈ V, ad D.L ℚ u *ᵥ v = 0) (m : a ∈ aux_sym_13 U) (m' : b ∈ aux_sym_13 V) : ad D.L ℂ a *ᵥ b = 0 := by
  have k : ∀ {W : aux_sym_5898 D.n} {a b}, (∀ v ∈ W, ad D.L ℂ a *ᵥ aux_sym_10744 ℂ v = 0) → b ∈ aux_sym_13 W → ad D.L ℂ a *ᵥ b = 0 := fun {W a b} e c =>
    Submodule.span_le (p := LinearMap.ker (ad D.L ℂ a).mulVecLin).2 (Set.forall_mem_image.2 e) c
  refine k (fun v c => ?_) m'
  rw [aux_eq_lem_10312, k (fun u d => ?_) m, neg_zero]
  rw [aux_eq_lem_10312, aux_eq_lem_13835, aux_sym_2247, h u d v c, neg_eq_zero]
  exact funext fun _ => Rat.cast_zero
theorem aux_sym_1126 (h : ad D.L ℂ a *ᵥ b = 0) : ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a :=
  sub_eq_zero.1 ((aux_eq_lem_5927 a b).symm.trans (by rw [h, aux_eq_zero_lem_1359]))
theorem aux_eq_lem_13213 : aux_sym_9261 D.L ℂ = aux_sym_3042 ℂ (aux_sym_9261 D.L ℚ) := Matrix.ext fun i j => by simp [aux_sym_9261, aux_sym_3042]
theorem aux_eq_lem_13760 : aux_sym_9261 D.L ℂ = (aux_sym_9261 D.L ℤ).map Int.cast := Matrix.ext fun i j => by simp [aux_sym_9261]
theorem complex_eq_zero_of_submodule_lem {S : Set (aux_sym_3583 D.n ℂ)} (h : ∀ u ∈ S, a ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ u = 0) (m : b ∈ Submodule.span ℂ S) : a ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ b = 0 :=
  (toBilin'_apply' _ _ _).symm.trans (Submodule.span_le (p := LinearMap.ker (toBilin' (aux_sym_9261 D.L ℂ) a)).2
    (fun u c => (toBilin'_apply' _ _ _).trans (h u c)) m)
theorem complex_eq_zero_lem_58 {w} (h : ∀ u ∈ U, w ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ u = 0) (m : b ∈ aux_sym_13 U) : aux_sym_10744 ℂ w ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ b = 0 :=
  complex_eq_zero_of_submodule_lem (Set.forall_mem_image.2 fun u c => show _ ⬝ᵥ _ *ᵥ aux_sym_10744 ℂ u = _ by
    rw [aux_eq_lem_13213, aux_sym_2247, ← Rat.cast_zero, ← h u c]; simp [aux_sym_10744, dotProduct]) m
theorem eq_zero_of_complex_lem_109 (h : D.aux_sym_5787 U y) (m : b ∈ aux_sym_13 U) (o : ∀ a ∈ aux_sym_13 U, b ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ a = 0) : b = 0 := funext fun i =>
  (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (aux_sym_122.aux_sym_5360 h (aux_lem_3956.1 m φ) fun u c => by
    have := congrArg φ (o _ (complex_mem_lem_3 c))
    rw [aux_eq_lem_13213, aux_sym_2247, map_zero] at this
    simpa only [dotProduct, aux_sym_10744, map_sum, mul_comm (b _), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm _ (φ _),
      Function.comp_apply] using this) i
theorem aux_eq_lem_1482 (u : aux_sym_3583 D.n ℤ) : ad D.L ℂ (aux_sym_10744 ℂ (aux_sym_7755 u)) = (ad D.L ℤ u).map Int.cast :=
  ((H.AuxNs3977.aux_eq_lem_10227 (Int.castRingHom ℂ) u).trans (congrArg _ (funext fun _ => (Rat.cast_intCast _).symm))).symm
theorem complex_eq_lem_153 (i : Fin n) : aux_sym_10744 ℂ (aux_sym_7755 (Pi.single i 1)) = Pi.single i 1 := funext fun j => by
  by_cases d : j = i <;> simp [aux_sym_10744, aux_sym_7755, d]
theorem complex_eq_lem_613 {N : ℕ} {u u' : aux_sym_3583 D.n ℤ} (h : ∀ z ∈ U, ((N : ℚ) • aux_sym_7755 u - aux_sym_7755 u') ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ z = 0) (m : b ∈ aux_sym_13 U) :
    N * (aux_sym_10744 ℂ (aux_sym_7755 u) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ b) = aux_sym_10744 ℂ (aux_sym_7755 u') ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ b := by
  have := complex_eq_zero_lem_58 h m
  rwa [show aux_sym_10744 ℂ ((N : ℚ) • aux_sym_7755 u - aux_sym_7755 u') = (N : ℂ) • aux_sym_10744 ℂ (aux_sym_7755 u) - aux_sym_10744 ℂ (aux_sym_7755 u') from funext fun _ => by simp [aux_sym_10744],
    sub_dotProduct, smul_dotProduct, sub_eq_zero] at this
theorem det_lem_24 (D : AuxStruct54) : (aux_sym_9261 D.L ℤ).det ≠ 0 := fun z => det_ne_zero_lem_7 (R := ℂ) D.mem (by rw [aux_eq_lem_13760, ← Int.cast_det, z, Int.cast_zero])

variable (c : D.aux_sym_3590 x)
include c
theorem complex_eq_lem_720 (m : a ∈ aux_sym_13 (D.aux_decl_364 x)) (m' : b ∈ aux_sym_13 (D.aux_decl_364 x)) : ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a :=
  aux_sym_1126 (aux_lem_9387 (fun u d v e => c.2.le (Submodule.subset_span ⟨u, d, v, e, rfl⟩)) m m')
theorem aux_sym_41 (σ : aux_sym_5908) : aux_sym_260 x σ ∈ aux_sym_13 (D.aux_decl_364 x) := aux_mem_lem_1622 (aux_lem_32166 c.1).2.2 σ
theorem submodule_complex_le_lem_3 : aux_sym_13 (D.aux_decl_364 x) ≤ Submodule.span ℂ (Set.range (aux_sym_260 x)) := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (I • aux_sym_135 x))) := IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_range.2 fun i => (IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)).mul (H.AuxNs3977.aux_lem_18585 c i))
  have : D.aux_decl_364 x ≤ D.aux_decl_364 x ⊓ ((Submodule.span ℂ (Set.range (aux_sym_260 x))).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _) :=
    sInf_le ⟨fun u d v e => bot_le (α := aux_sym_5898 D.n) (c.2.le (Submodule.subset_span ⟨u, d.1, v, e.1, rfl⟩)),
      aux_lem_33201.2 fun φ => ⟨aux_lem_33201.1 (aux_lem_32166 c.1).2.2 φ, (congrArg (· ∈ Submodule.span ℂ (Set.range (aux_sym_260 x)))
        (funext fun i => by simp [aux_sym_135])).mp (aux_decl_209 (z := I • aux_sym_135 x) _ (ext' _)
          (fun i => IntermediateField.subset_adjoin ℚ (Set.range (I • aux_sym_135 x)) ⟨i, rfl⟩) (φ ∘ₗ imLm.restrictScalars ℚ))⟩⟩
  exact Submodule.span_le.2 (Set.forall_mem_image.2 fun u d => (this d).2)
theorem aux_decl_33 : ∃ s ≤ D.n, ∃ τ : Fin s → aux_sym_5908, LinearIndependent ℂ (aux_sym_260 x ∘ τ) ∧ aux_sym_13 (D.aux_decl_364 x) ≤ Submodule.span ℂ (Set.range (aux_sym_260 x ∘ τ)) ∧
    ∀ b ∈ aux_sym_13 (D.aux_decl_364 x), (∀ i, aux_sym_260 x (τ i) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ b = 0) → b = 0 := by
  obtain ⟨f, f1, f2, aux_sym_2616⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range (aux_sym_260 x))
  choose τ hτ using f1
  obtain rfl : aux_sym_260 x ∘ τ = f := funext hτ
  have := (submodule_complex_le_lem_3 c).trans f2.ge
  exact ⟨_, (Submodule.finrank_le _).trans_eq (finrank_fin_fun ℂ), τ, aux_sym_2616, this, fun b m o => eq_zero_of_complex_lem_109 (aux_lem_4423 (aux_lem_32166 c.1)) m
    fun a d => complex_eq_zero_of_submodule_lem (Set.forall_mem_range.2 fun i => (aux_eq_lem_3627 _ _).trans (o i)) (this d)⟩
theorem aux_decl_156 (σ τ : aux_sym_5908) : ∃ t : ℤ, |t| ≤ D.n ∧ aux_sym_260 x σ ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ aux_sym_260 x τ = t :=
  trace_eq_lem_82 (aux_sym_260 x σ) (aux_sym_260 x τ) ▸ aux_lem_7705 (complex_eq_lem_272 c.1 σ) (complex_eq_lem_272 c.1 τ) (complex_eq_lem_720 c (aux_sym_41 c σ) (aux_sym_41 c τ))
theorem aux_lem_23118 : (Set.range (aux_sym_260 x)).Finite ∧ (Set.range (aux_sym_260 x)).ncard ≤ (2 * D.n + 1) ^ D.n := by
  classical
  obtain ⟨s, l, τ, -, -, sp⟩ := aux_decl_33 c
  choose g g1 g2 using aux_decl_156 c
  have m : Set.MapsTo (fun w i => aux_sym_260 x (τ i) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ w) (Set.range (aux_sym_260 x))
      ((Fintype.piFinset fun _ : Fin s => Finset.Icc (-D.n : ℤ) D.n).image fun t i => (t i : ℂ)) := by
    rintro _ ⟨σ, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨fun i => g (τ i) σ, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (g1 _ _)),
      funext fun i => (g2 _ _).symm⟩)
  have i : Set.InjOn (fun w i => aux_sym_260 x (τ i) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ w) (Set.range (aux_sym_260 x)) := by
    rintro _ ⟨σ, rfl⟩ _ ⟨ρ, rfl⟩ e
    exact sub_eq_zero.1 (sp _ (sub_mem (aux_sym_41 c σ) (aux_sym_41 c ρ)) fun i => by
      rw [mulVec_sub, dotProduct_sub]; exact sub_eq_zero.2 (congrFun e i))
  refine ⟨(Finset.finite_toSet _).of_injOn m i, (Set.ncard_le_ncard_of_injOn _ m i).trans ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le.trans ?_))⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fin]
  exact (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) l)
variable {N : ℕ} (d : D.AuxNs313 (D.aux_decl_364 x) N)
include d
theorem det_lem_9 (σ : aux_sym_5908) (i) : IsIntegral ℤ (N * (aux_sym_9261 D.L ℤ).det * aux_sym_260 x σ i) :=
  of_complex_lem_4 (R := (integralClosure ℤ ℂ).toSubring) (fun j => by
    obtain ⟨u, u1, aux_sym_8753⟩ := d.2 (Pi.single j 1)
    have := complex_eq_lem_613 aux_sym_8753 (aux_sym_41 c σ)
    rw [complex_eq_lem_153, single_dotProduct, one_mul, aux_eq_lem_3627, trace_eq_lem_82] at this
    rw [← aux_eq_lem_13760, this]
    exact aux_mem_lem_2491 (complex_eq_lem_272 c.1 σ) (complex_eq_lem_720 c (aux_sym_41 c σ) (complex_mem_lem_3 u1)) fun a e => aux_lem_6541 (aux_eq_lem_1482 u ▸ e)) i
theorem det_eq_lem_71 : AuxNs4222 {a | ∃ σ i, aux_sym_260 x σ i = a} ((2 * D.n).factorial * (N * (aux_sym_9261 D.L ℤ).det).natAbs) := by
  refine ⟨mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2 (mul_ne_zero (Nat.cast_ne_zero.2 d.1.ne') (det_lem_24 D))), ?_⟩
  rintro l O σ p v e z _ ⟨ρ, i, rfl⟩
  obtain ⟨s, -, τ, -, -, sp⟩ := aux_decl_33 c
  refine congrFun (sub_eq_zero.1 (sp _ (sub_mem (aux_sym_41 c (ρ.trans σ)) (aux_sym_41 c ρ)) fun j => ?_)) i
  obtain ⟨t, t1, t2⟩ := aux_decl_156 c (τ j) (ρ.trans σ)
  obtain ⟨t', h_step_20771, h_step_41731⟩ := aux_decl_156 c (τ j) ρ
  have i := det_lem_9 c d
  rw [← Int.cast_natCast, ← Int.cast_mul] at i
  generalize N * (aux_sym_9261 D.L ℤ).det = m at *
  have k : aux_sym_260 x (τ j) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ (aux_sym_260 x (ρ.trans σ) - aux_sym_260 x ρ) = (t - t' : ℤ) := by
    rw [mulVec_sub, dotProduct_sub, t2, h_step_41731, Int.cast_sub]
  have := aux_lem_319 O p v (t := m * (m * (t - t'))) (by
    rw [Int.cast_mul, Int.cast_mul, ← k, ← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul (m : ℂ) (aux_sym_260 x (τ j)), ← smul_dotProduct,
      ← mulVec_smul, dotProduct_mulVec]
    refine O.valuation.map_sum_lt one_ne_zero fun a _ => ?_
    rw [map_mul]
    refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (sum_mem fun b _ =>
      mul_mem (aux_mem_lem_276 O (i _ b)) (intCast_mem O _)))).trans_lt ?_
    simpa [aux_sym_260, mul_sub] using aux_sym_8025 e (i ρ a))
  have q := Nat.prime_iff_prime_int.1 p
  have z' : ¬ (l : ℤ) ∣ m := fun w => z ((Int.natCast_dvd.1 w).mul_left _)
  rw [k, Int.eq_zero_of_abs_lt_dvd ((q.dvd_or_dvd ((q.dvd_or_dvd this).resolve_left z')).resolve_left z') (by
    have := not_le.1 fun w => z ((p.dvd_factorial.2 w).mul_right _)
    have := abs_sub t t'
    omega), Int.cast_zero]
theorem den {q : ℕ} (co : N.Coprime q) {E : ℤ} (aux_sym_5432 : E ≠ 0) (h : ∀ i j, E * aux_decl_427 D.L (aux_sym_135 x) i j ∈ AuxNs4330 q) :
    ∃ N' ≤ D.n.factorial * (D.n + 1) ^ D.n * (aux_sym_9261 D.L ℤ).det.natAbs * E.natAbs ^ 2, D.AuxNs313 (D.aux_decl_364 x) N' := by
  obtain ⟨s, l, τ, li, sp, h_step_34343⟩ := aux_decl_33 c
  choose g g1 g2 using aux_decl_156 c
  have kw : ∀ σ u, E * (aux_sym_10744 ℂ (aux_sym_7755 u) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ aux_sym_260 x σ) ∈ AuxNs4330 q := fun σ u => by
    simp only [trace_eq_lem_82, aux_eq_lem_1482, complex_eq_lem_159, trace, diag_apply, mul_apply, Finset.mul_sum, mul_left_comm (E : ℂ)]
    exact sum_mem fun i _ => sum_mem fun j _ => mul_mem (intCast_mem _ _) (by simpa using aux_lem_33416 σ (h j i))
  have ww := fun σ => of_complex_lem_4 (G := aux_sym_9261 D.L ℤ) (w := aux_sym_260 x σ) fun j => by
    simpa only [complex_eq_lem_153, single_dotProduct, one_mul, aux_eq_lem_13760] using kw σ (Pi.single j 1)
  have G : ∀ t i, ((of fun i j => g (τ i) (τ j)).map (Int.cast : ℤ → ℂ) *ᵥ t) i =
      aux_sym_260 x (τ i) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ ∑ j, t j • (aux_sym_260 x ∘ τ) j := fun t i => by
    simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, Function.comp_apply, g2, smul_eq_mul, mul_comm (t _)]
    rfl
  have aux_sym_10825 : |(of fun i j => g (τ i) (τ j)).det| ≤ _ := det_le (abv := AbsoluteValue.abs) fun i j => g1 (τ i) (τ j)
  generalize (of fun i j => g (τ i) (τ j)) = Γ at G aux_sym_10825
  have aux_sym_4746 : Γ.det ≠ 0 := fun z => by
    obtain ⟨t, t0, e⟩ := (exists_mulVec_eq_zero_iff (M := Γ.map (Int.cast : ℤ → ℂ))).2 (by rw [← Int.cast_det, z, Int.cast_zero])
    exact t0 (funext (Fintype.linearIndependent_iff.1 li t (h_step_34343 _ (sum_mem fun j _ => Submodule.smul_mem _ _ (aux_sym_41 c _))
      fun i => (G t i).symm.trans (congrFun e i))))
  have aux_sym_3759 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
  refine ⟨(E * Γ.det * (E * (aux_sym_9261 D.L ℤ).det)).natAbs, ?_, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero aux_sym_5432 aux_sym_4746) (mul_ne_zero aux_sym_5432 (det_lem_24 D))),
    fun u => ?_⟩
  · have : Γ.det.natAbs ≤ D.n.factorial * (D.n + 1) ^ D.n := le_trans (by
      rw [Fintype.card_fin, ← Int.natCast_natAbs, nsmul_eq_mul] at aux_sym_10825; exact_mod_cast aux_sym_10825) (Nat.mul_le_mul (Nat.factorial_le l)
        ((Nat.pow_le_pow_left D.n.le_succ s).trans (Nat.pow_le_pow_right D.n.succ_pos l)))
    simp only [Int.natAbs_mul]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  obtain ⟨u', u1, aux_sym_8753⟩ := d.2 u
  obtain ⟨t, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp (complex_mem_lem_3 ((D.aux_decl_364 x).smul_mem (N : ℚ)⁻¹ u1)))
  have t1 := of_complex_lem_4 (R := AuxNs4330 q) (G := Γ) (e := E) (w := t) fun i => by
    rw [G, e, aux_eq_lem_3627, show aux_sym_10744 ℂ ((N : ℚ)⁻¹ • aux_sym_7755 u') = (N : ℂ)⁻¹ • aux_sym_10744 ℂ (aux_sym_7755 u') from funext fun _ => by simp [aux_sym_10744], smul_dotProduct,
      ← complex_eq_lem_613 aux_sym_8753 (aux_sym_41 c _), smul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 d.1.ne')]
    exact kw _ u
  have t2 : ∀ i, ((E * Γ.det * (E * (aux_sym_9261 D.L ℤ).det) : ℤ) : ℂ) * aux_sym_10744 ℂ ((N : ℚ)⁻¹ • aux_sym_7755 u') i ∈ AuxNs4330 q := fun i => by
    rw [← e, Finset.sum_apply, Finset.mul_sum]
    exact sum_mem fun j _ => by
      convert mul_mem (t1 j) (ww (τ j) i) using 1
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]; push_cast; ring
  generalize E * Γ.det * (E * (aux_sym_9261 D.L ℤ).det) = m at t2
  have aux_sym_9222 : aux_sym_7755 (fun i => (((m.natAbs : ℚ) • (N : ℚ)⁻¹ • aux_sym_7755 u') i).num) = (m.natAbs : ℚ) • (N : ℚ)⁻¹ • aux_sym_7755 u' := funext fun i =>
    Rat.coe_int_num_of_den_eq_one (aux_lem_969 (q := q) (by
      rw [Nat.cast_natAbs]
      rcases abs_choice m with w | w <;> rw [w]
      · simpa [aux_sym_10744] using t2 i
      · simpa [aux_sym_10744] using t2 i) (co.coprime_dvd_left (aux_lem_460 (by
        convert isIntegral_intCast (R := ℤ) (B := ℂ) (m.natAbs * u' i) using 1
        have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
        simp only [aux_sym_7755, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_inv, Rat.cast_intCast, Int.cast_mul,
          Int.cast_natCast]
        field_simp))))
  refine ⟨_, aux_sym_9222 ▸ (D.aux_decl_364 x).smul_mem _ ((D.aux_decl_364 x).smul_mem _ u1), fun z w => ?_⟩
  rw [aux_sym_9222, ← smul_sub, ← inv_smul_smul₀ aux_sym_3759 (aux_sym_7755 u), ← smul_sub, smul_dotProduct, smul_dotProduct, aux_sym_8753 z w, smul_zero, smul_zero]
end aux_sym_6671.aux_sym_10271
