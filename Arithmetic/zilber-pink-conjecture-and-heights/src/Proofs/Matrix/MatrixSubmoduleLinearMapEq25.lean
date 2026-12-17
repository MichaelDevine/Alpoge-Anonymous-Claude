import Proofs.Matrix.MatrixTraceRingHom5
import Proofs.Matrix.MatrixDetFinrankEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxNs4837
open Matrix aux_sym_6671.L
variable {D : AuxStruct54}

theorem aux_eq_lem_7136 {n : ℕ} (A : aux_sym_5046 n ℤ) (a : aux_sym_3583 n ℤ) : aux_sym_8218 (aux_sym_7755 (A *ᵥ a)) = aux_sym_3459 A *ᵥ aux_sym_8218 (aux_sym_7755 a) := funext fun i => by
  simp [aux_sym_8218, aux_sym_7755, mulVec, dotProduct]
theorem aux_eq_lem_3001 (g : aux_sym_3583 D.n ℤ) : aux_sym_3459 (ad D.L ℤ g) = ad D.L ℝ (aux_sym_8218 (aux_sym_7755 g)) := Matrix.ext fun i j => by
  simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul,
    Int.cast_id, eq_intCast, aux_sym_8218, aux_sym_7755, Rat.cast_intCast]
theorem sum_eq_lem_89 (t : aux_sym_3583 D.n ℝ) : ad D.L ℝ t = ∑ i, t i • aux_sym_3459 (ad D.L ℤ (Pi.single i 1)) := by
  rw [congrArg (ad D.L ℝ) (pi_eq_sum_univ' t), sum_eq_of_finset_lem_161]
  exact Finset.sum_congr rfl fun i _ => by
    rw [aux_sym_8511, aux_eq_lem_3001, aux_eq_lem_6205]
    exact congrArg (t i • ad D.L ℝ ·) (funext fun j => by simp [aux_sym_8218, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])
theorem aux_eq_lem_3720 {z : aux_sym_5046 D.n ℤ} (h : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) (t : aux_sym_3583 D.n ℝ) :
    aux_sym_3459 z * ad D.L ℝ t = ad D.L ℝ t * aux_sym_3459 z := by
  simp only [sum_eq_lem_89 t, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mul, h]
theorem aux_eq_lem_3348 {z : aux_sym_5046 D.n ℝ} (h : ∀ t, z * ad D.L ℝ t = ad D.L ℝ t * z) (y : aux_sym_3583 D.n ℝ) :
    zᵀ * aux_sym_9137 D.L y = aux_sym_9137 D.L y * z := by
  have e : ∀ t, ad D.L ℝ (z *ᵥ t) = z * ad D.L ℝ t := fun t => ext_iff_mulVec.2 fun w => by
    rw [aux_eq_lem_10312, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 t, mulVec_neg]
  have k : zᵀ * aux_sym_9261 D.L ℝ = aux_sym_9261 D.L ℝ * z := aux_lem_10768 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, e, e, h a, mul_assoc]
  simp only [aux_sym_9137, aux_sym_2332, two_smul]
  linear_combination (norm := noncomm_ring) -(2 * (aux_sym_9261 D.L ℝ * (h y * ad D.L ℝ y + ad D.L ℝ y * h y))) -
    k * (1 + 2 * ad D.L ℝ y ^ 2)
theorem aux_lem_30252 {x : aux_sym_3583 D.n ℝ} (c : D.aux_sym_3590 x) (I : Submodule ℤ (aux_sym_3583 D.n ℤ)) (h1 : ∀ a, aux_sym_8701 D x (aux_sym_7755 a) → a ∈ I)
    (h2 : ∀ g, ∀ a ∈ I, ad D.L ℤ g *ᵥ a ∈ I) (a : aux_sym_3583 D.n ℤ) : ∃ t : ℤ, t ≠ 0 ∧ t • a ∈ I := by
  let ι : aux_sym_3583 D.n ℤ →ₗ[ℤ] aux_sym_3583 D.n ℚ := ((Int.castAddHom ℚ).compLeft (Fin D.n)).toIntLinearMap
  obtain ⟨V, hV⟩ : ∃ V : aux_sym_5898 D.n, V = Submodule.span ℚ (I.map ι : Set _) := ⟨_, rfl⟩
  have m : ∀ a ∈ I, aux_sym_7755 a ∈ V := fun a k => hV ▸ Submodule.subset_span ⟨a, k, rfl⟩
  have aux_sym_10448 : ∀ (r : ℚ) (w : aux_sym_3583 D.n ℚ), aux_sym_8218 (r • w) = (r : ℝ) • aux_sym_8218 w := fun r w => funext fun i => Rat.cast_mul _ _
  have hd : ∀ w, aux_sym_8701 D x w → w ∈ V := fun w k => by
    obtain ⟨⟨d, d0⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) w
    choose A e using e
    replace e : aux_sym_7755 A = (d : ℚ) • w := funext fun i => (e i).trans (zsmul_eq_mul _ _)
    exact (V.smul_mem_iff (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0))).1 (e ▸ m A (h1 A (by
      rw [aux_sym_8701, e, aux_sym_10448, mulVec_smul, k, smul_zero])))
  have id : ∀ t, ∀ w ∈ V, ad D.L ℝ t *ᵥ aux_sym_8218 w ∈ aux_sym_4713 V := fun t w k => by
    rw [hV] at k
    induction k using Submodule.span_induction with
    | mem w k =>
      obtain ⟨a, k, rfl⟩ := k
      rw [sum_eq_lem_89, sum_mulVec]
      refine sum_mem fun i _ => ?_
      rw [smul_mulVec]
      exact (aux_sym_4713 V).smul_mem _ ((congrArg (· ∈ aux_sym_4713 V) (aux_eq_lem_7136 _ a)).mp (aux_sym_7515 (m _ (h2 _ a k))))
    | zero => rw [show aux_sym_8218 (0 : aux_sym_3583 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]; exact zero_mem _
    | add v w _ _ a b => rw [aux_eq_lem_16176, mulVec_add]; exact add_mem a b
    | smul r w _ a => rw [aux_sym_10448, mulVec_smul]; exact (aux_sym_4713 V).smul_mem _ a
  have M := aux_lem_32166 c.1
  have x1 : x ∈ aux_sym_4713 V := aux_sym_2070.2 (fun w k => hd w (aux_eq_zero_lem_1726 c.2 x M.2.2 _ (aux_sym_7515 k))) M.2.2
  have z : ∀ w, (∀ v ∈ V, w ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ v = 0) → w = 0 := fun w k => funext fun j => Rat.cast_eq_zero.1 (congrFun
    (aux_eq_zero_lem_1310 ⟨c.1, fun a _ b e => aux_iff_lem_1369.1 (aux_eq_lem_7051 a b ▸ id _ b e), id x⟩ _ (aux_sym_7515 (hd w (aux_eq_zero_lem_1310 (U := ⊤)
      ⟨c.1, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩ _ aux_lem_29828 fun t _ => by
        rw [aux_eq_lem_8861, aux_eq_lem_10312, mulVec_neg, dotProduct_neg, neg_neg, aux_eq_zero_lem_1400 k _ (aux_sym_10238 (id t) x x1)]))) (aux_eq_zero_lem_1400 k)) j)
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := eq_zero_of_submodule_lem_9 V (fun w _ => z w) (aux_sym_7755 a)
  rw [← sub_eq_zero.1 (z _ aux_sym_6691), hV] at aux_sym_8407
  obtain ⟨⟨t, t0⟩, e⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ aux_sym_8407
  rw [Submodule.span_eq] at e
  obtain ⟨A, k, e⟩ := e
  exact ⟨t, nonZeroDivisors.ne_zero t0, (show A = t • a from funext fun i => Int.cast_injective (α := ℚ)
    ((congrFun e i).trans (congrFun (ι.map_smul t a) i).symm)) ▸ k⟩

theorem aux_sym_4415 (aux_sym_2616 : aux_sym_10335) (m0 : aux_sym_67) (aux_sym_3262 : aux_sym_7836) (pc : aux_sym_5976) (aux_sym_1338 : auxDef_6274) (aux_sym_1033 : F.auxDef_6035) : auxDef_306 := by
  intro D C σ y y' u h z hz N p
  have h_step_28449 : ∀ σ x x' v a, C.AuxNs1714 σ x x' v → aux_sym_8701 D x (aux_sym_7755 a) → ∃ a', aux_sym_8701 D x' (aux_sym_7755 a') ∧
      ∀ N, 0 < N → aux_sym_7081 N (v N) *ᵥ aux_sym_6534 N a = aux_sym_6534 N a' := fun σ x x' v a k H => by
    obtain ⟨v', w, -⟩ := (m0 D (auxDef_13783 C) σ x x' v k).1
    obtain ⟨a', H', l⟩ := aux_sym_1338 D (auxDef_13783 C) σ x x' v _ (pc D D C C) k H
    obtain ⟨a', rfl, e⟩ := ((aux_sym_3262 D v v' w).1 _ _ l).2.2.2.2.2 a rfl
    exact ⟨a', H', fun N p => aux_eq_lem_11427.symm.trans (aux_iff_lem_1919.1 (e N p))⟩
  obtain ⟨x, -, c⟩ := closure_nonempty_iff.1 ⟨y, (aux_sym_1033 D).2.2 ⊤ y ⟨(C.wf _ _ _ _ h).1, fun _ _ _ _ => trivial, aux_lem_29828⟩⟩
  have q : 0 < 3 * N := by omega
  obtain ⟨x', v, k, e⟩ := (auxDef_13783 C).tot _ σ y y' u q (dvd_mul_right _ _) h x c.1
  obtain ⟨v', w, k', -⟩ := (m0 D (auxDef_13783 C) σ x x' v k).1
  have aux_sym_7635 := fun N p => aux_iff_lem_1224.1 (w.inv N p).1
  have aux_sym_4725 := fun N p => aux_iff_lem_1224.1 (w.inv N p).2
  simp only [map_mul, map_one] at aux_sym_7635 aux_sym_4725
  have st : ∀ z ∈ {z : aux_sym_5046 D.n ℤ | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z}, (aux_sym_3459 z)ᵀ * aux_sym_9137 D.L x = aux_sym_9137 D.L x * aux_sym_3459 z ∧
      ∃ z' ∈ {z : aux_sym_5046 D.n ℤ | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z}, aux_sym_3535 v' z z' := fun z hz => by
    have cm : ∀ N, 0 < N → ∀ g, aux_sym_7081 N (v' N * z * v N) * aux_sym_7081 N (ad D.L ℤ g) = aux_sym_7081 N (ad D.L ℤ g) * aux_sym_7081 N (v' N * z * v N) :=
      fun N p g => by
        have a := aux_iff_lem_1224.1 (w.aux_sym_1028 N p g).1
        have b := congrArg (aux_sym_7081 N) (hz (v N *ᵥ g))
        have aux_sym_7167 := aux_sym_7635 N p
        have aux_sym_4350 := aux_sym_4725 N p
        simp only [map_mul] at a b ⊢
        generalize aux_sym_7081 N (v N) = V, aux_sym_7081 N (v' N) = V', aux_sym_7081 N z = Z, aux_sym_7081 N (ad D.L ℤ g) = G,
          aux_sym_7081 N (ad D.L ℤ (v N *ᵥ g)) = G' at a b aux_sym_7167 aux_sym_4350 ⊢
        linear_combination (norm := noncomm_ring) V' * Z * a + V' * b * V - V' * G' * aux_sym_4350 * Z * V - V' * a * V' * Z * V +
          aux_sym_7167 * G * V' * Z * V
    let I : Submodule ℤ (aux_sym_3583 D.n ℤ) := AddSubgroup.toIntSubmodule
      { carrier := {a | ∃ b, ∀ N, 0 < N → aux_sym_7081 N (v' N * z * v N) *ᵥ aux_sym_6534 N a = aux_sym_6534 N b}
        add_mem' := fun ⟨a, s⟩ ⟨b, t⟩ => ⟨a + b, fun N p => by rw [map_add, map_add, mulVec_add, s N p, t N p]⟩
        zero_mem' := ⟨0, fun N p => by rw [map_zero, mulVec_zero]⟩
        neg_mem' := fun ⟨a, s⟩ => ⟨-a, fun N p => by rw [map_neg, map_neg, mulVec_neg, s N p]⟩ }
    have s : ∀ i j, ∃ c, ∀ N : ℕ, 0 < N → (N : ℤ) ∣ (v' N * z * v N) i j - c := fun i j => by
      obtain ⟨t, t0, b, hb⟩ := aux_lem_30252 c I (fun a H => by
        obtain ⟨a', H', s⟩ := h_step_28449 _ _ _ _ a k H
        obtain ⟨b, -, t⟩ := h_step_28449 _ _ _ _ (z *ᵥ a') k' (by
          rw [aux_sym_8701, aux_eq_lem_7136, mulVec_mulVec, ← aux_eq_lem_3720 hz, ← mulVec_mulVec, H', mulVec_zero])
        exact ⟨b, fun N p => by rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, s N p, ← t N p, aux_eq_lem_11427]⟩)
        (fun g a ⟨b, s⟩ => ⟨ad D.L ℤ g *ᵥ b, fun N p => by
          rw [aux_eq_lem_11427, aux_eq_lem_11427, mulVec_mulVec, cm N p, ← mulVec_mulVec, s N p]⟩) (Pi.single j 1)
      exact (aux_decl_279 (f := fun N => (v' N * z * v N) i j) (c := b i) (fun N N' p d => (aux_iff_lem_1224.2 (by
        simp only [map_mul, aux_iff_lem_1224.1 (w.aux_sym_6375 N N' p d).1, aux_iff_lem_1224.1 (w.aux_sym_6375 N N' p d).2]) :
          aux_sym_2711 N (v' N * z * v N) (v' N' * z * v N')) i j) t0 fun N p => by
            have := aux_iff_lem_1919.2 (aux_eq_lem_11427.trans (hb N p)) i
            rwa [mulVec_smul, mulVec_single_one] at this).imp fun _ => And.right
    choose z' s using s
    replace s : ∀ N, 0 < N → aux_sym_7081 N (v' N * z * v N) = aux_sym_7081 N (of z') := fun N p => aux_iff_lem_1224.1 fun i j => s i j N p
    exact ⟨aux_eq_lem_3348 (aux_eq_lem_3720 hz) x, of z', fun g => aux_eq_lem_16642 fun N p => by rw [map_mul, map_mul, ← s N p, cm N p],
      fun N p => by rw [← s N p, map_mul, map_mul, mul_assoc _ (aux_sym_7081 N (v N)), aux_sym_4725 N p, mul_one]⟩
  obtain ⟨z', -, r⟩ := (st z hz).2
  obtain rfl := aux_eq_lem_15107 aux_sym_2616 (aux_lem_13689 (connectedComponentIn_subset _ _ c.1)) (fun N N' p d => (w.aux_sym_6375 N N' p d).2)
    (fun N p => (w.inv N p).1) (C.wf _ _ _ _ k').2.2.1 _ st z hz z' r
  have d := dvd_mul_left N 3
  rw [aux_iff_lem_1224, map_mul, map_mul, aux_iff_lem_1224.1 ((C.wf _ _ _ _ h).2.2.2.1 N _ q d),
    ← aux_iff_lem_1224.1 fun i j => (Int.natCast_dvd_natCast.2 d).trans (e i j), ← aux_iff_lem_1224.1 (w.aux_sym_6375 N _ q d).1]
  linear_combination (norm := noncomm_ring) aux_sym_4725 N p * aux_sym_7081 N z' * aux_sym_7081 N (v N) - aux_sym_7081 N (v N) * r N p * aux_sym_7081 N (v N) -
    aux_sym_7081 N (v N) * aux_sym_7081 N z' * aux_sym_7635 N p

end aux_sym_6671.aux_sym_2902.AuxNs4837
