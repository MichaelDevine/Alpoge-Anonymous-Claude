import Proofs.Matrix.MatrixSubmoduleLinIndep16

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs1277
open aux_sym_6671 aux_sym_6671.L Matrix Finset aux_sym_4729.AuxNs924
open aux_sym_6671.Top.U hiding aux_sym_10453
open aux_sym_6671.W (aux_sym_816)
variable {F G : Sc} {R n m k : ℕ}
theorem aux_sym_713 (x : aux_sym_3583 n ℚ) : ∃ (d : ℚ) (z : aux_sym_3583 n ℤ), d ≠ 0 ∧ aux_sym_7755 z = d • x := by
  obtain ⟨⟨d, p⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose z e using h
  exact ⟨d, z, Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero p), funext fun i => (e i).trans (zsmul_eq_mul _ _)⟩
theorem aux_sym_364 (φ : Matrix (Fin n) (Fin m) ℤ) (z : aux_sym_3583 m ℤ) : aux_sym_7755 (φ *ᵥ z) = φ.map (Int.cast : ℤ → ℚ) *ᵥ aux_sym_7755 z :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec φ z i
theorem aux_lem_24962 (L : MatrixSumStruct n) (x : aux_sym_3583 n ℤ) : ad L ℚ (aux_sym_7755 x) = (ad L ℤ x).map (Int.cast : ℤ → ℚ) :=
  Matrix.ext fun _ _ => by
    simp only [ad, aux_sym_7755, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem inj {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] {φ : Matrix (Fin n) (Fin m) S} (h : φ.rank = m) :
    LinearMap.ker φ.mulVecLin = ⊥ := by
  have := (LinearMap.ker φ.mulVecLin).finrank_quotient_add_finrank
  rw [φ.mulVecLin.quotKerEquivRange.finrank_eq, ← rank, h, Module.finrank_fin_fun] at this
  exact Submodule.finrank_eq_zero.1 (by omega)
theorem aux_sym_7063 {φ : Matrix (Fin n) (Fin m) ℚ} (h : LinearMap.ker φ.mulVecLin = ⊥) : ∃ ψ : Matrix (Fin m) (Fin n) ℚ, ψ * φ = 1 :=
  (φ.mulVecLin.exists_leftInverse_of_injective h).elim fun ψ e => ⟨LinearMap.toMatrix' ψ, ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e _⟩
theorem aux_sym_111 {φ : Matrix (Fin n) (Fin m) ℚ} {χ : Matrix (Fin n) (Fin k) ℚ} {ψ : Matrix (Fin m) (Fin n) ℚ} (e : ψ * φ = 1)
    (h : ∀ i, ∃ y, φ *ᵥ y = χ *ᵥ Pi.single i 1) :
    φ * (ψ * χ) = χ := ext_of_mulVec_single fun i => (h i).elim fun y q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← q, mulVec_mulVec y, e, one_mulVec]
theorem aux_lem_26327 (l : aux_sym_556 F) (h : aux_sym_10637 F G) (aux_sym_9323 : aux_sym_8373 F) : matrixLinearMapDef_8 G := by
  intro D H R φ y s h_step_26823 aux_sym_2211 aux_sym_6786 aux_sym_4960 e
  have g := h.1
  have b := s.1
  obtain ⟨m, χ, h_step_36644, h_step_31992, hχ⟩ := ((aux_sym_9323 D R _ ⊥ s).2.2.2 aux_sym_6786).2.2.2.2.2
  obtain ⟨ψ, a⟩ := aux_sym_7063 (inj h_step_26823)
  obtain ⟨ω, a'⟩ : ∃ ω : Matrix (Fin m) (Fin D.n) ℚ, ω * χ.map (Int.cast : ℤ → ℚ) = 1 := aux_sym_7063 (LinearMap.ker_eq_bot'.2 fun x q => by
    obtain ⟨d, z, d0, p⟩ := aux_sym_713 x
    obtain rfl := LinearMap.ker_eq_bot'.1 (inj h_step_36644) z (funext fun i => Int.cast_eq_zero.1 (congrFun
      ((aux_sym_364 χ z).trans (show _ = (0 : aux_sym_3583 _ ℚ) by rw [p, mulVec_smul]; exact smul_eq_zero_of_right d q)) i))
    exact (smul_eq_zero_iff_right d0).1 (p.symm.trans (funext fun _ => Int.cast_zero)))
  have c1 : ∀ i, aux_sym_7755 (Pi.single i 1 : aux_sym_3583 m ℤ) = Pi.single i 1 := fun i => funext fun j => by simp [aux_sym_7755, Pi.single_apply]
  have f1 : φ * (ψ * χ.map (Int.cast : ℤ → ℚ)) = χ.map (Int.cast : ℤ → ℚ) := aux_sym_111 a fun i => by rw [← c1, ← aux_sym_364]; exact (hχ _).2 ⟨_, rfl⟩
  have f2 : χ.map (Int.cast : ℤ → ℚ) * (ω * φ) = φ := aux_sym_111 a' fun i => by
    obtain ⟨d, z, d0, p⟩ := aux_sym_713 (φ *ᵥ Pi.single i 1)
    obtain ⟨w, rfl⟩ := (hχ z).1 ⟨d • Pi.single i 1, (mulVec_smul _ _ _).trans p.symm⟩
    exact ⟨d⁻¹ • aux_sym_7755 w, by rw [mulVec_smul, ← aux_sym_364, p, inv_smul_smul₀ d0]⟩
  have a1 : ψ * χ.map (Int.cast : ℤ → ℚ) * (ω * φ) = 1 := by rw [Matrix.mul_assoc, f2, a]
  have a2 : ω * φ * (ψ * χ.map (Int.cast : ℤ → ℚ)) = 1 := by rw [Matrix.mul_assoc, f1, a']
  generalize ψ * χ.map (Int.cast : ℤ → ℚ) = β at f1 a1 a2
  have w : ∀ i, φ *ᵥ β *ᵥ Pi.single i 1 = aux_sym_7755 (χ *ᵥ Pi.single i 1) := fun i => by rw [mulVec_mulVec, f1, aux_sym_364, c1]
  have aux_sym_5578 : ∀ i k j, ∃ z : ℤ, (z : ℚ) = ((ω * φ) *ᵥ ad H.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := fun i k j => by
    have q : φ *ᵥ ad H.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1 = aux_sym_7755 (ad D.L ℤ (χ *ᵥ Pi.single i 1) *ᵥ χ *ᵥ Pi.single j 1) := by
      rw [aux_sym_10518.aux_sym_1028 aux_sym_2211, w, w, aux_sym_364 (ad _ _ _), aux_lem_24962]
    obtain ⟨z, u⟩ := (hχ _).1 ⟨_, q⟩
    exact ⟨z k, by rw [← mulVec_mulVec, q, u, aux_sym_364, mulVec_mulVec, a', one_mulVec]; rfl⟩
  obtain ⟨L, p, aux_sym_7635, aux_sym_4725, aux_sym_3129, -, -⟩ := aux_sym_7737 H a1 a2 aux_sym_5578
  have aux_sym_6506 : m ≤ R := (aux_sym_332 a').2.trans s.2.1
  have lq : aux_sym_10518 L D.L (φ * β) := aux_sym_10518.mul (L' := H.L) aux_sym_7635.2.2.1 aux_sym_2211
  have lc : aux_sym_10518 L D.L (aux_sym_3042 ℂ (φ * β)) := lq.aux_decl_221 ℂ
  have sc : aux_sym_10453 (F R) (aux_sym_3042 ℂ (φ * β)) := by rw [f1]; exact (h_step_31992.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ)
  have nR : Fintype.card (Fin D.n) ≤ F^[2] R := aux_decl_138 (s.2.1.trans (up g R 0 2))
  have u : ∀ w w', aux_sym_8288 (F R) w' → aux_sym_3042 ℂ (φ * β) * ad L ℂ w = ad D.L ℂ w' * aux_sym_3042 ℂ (φ * β) → aux_sym_10453 (F^[4] R) (ad L ℂ w) := fun w w' o q i j =>
    aux_sym_1952 (F := F) l (aux_sym_3013 g b 3) (aux_sym_6506.trans (up g R 0 3)) (x := (ad L ℂ w · j)) (Function.LeftInverse.injective (g := (aux_sym_3042 ℂ ω).mulVec) fun z => by
      rw [mulVec_mulVec, ← eq_of_matrix_lem_643, f1, a', aux_eq_lem_9661, one_mulVec]) (sc.mono (up g R 1 3)) (fun t => (congrArg (aux_sym_1701 _) (congrFun (congrFun q t) j)).mpr
        (aux_lem_2140 (F := F) g (aux_sym_3013 g b 2) nR (aux_sym_8405 (F := F) g (s.mono (aux_sym_4613 g R)) o) (sc.mono (up g R 1 2)) t j)) i
  have sl : aux_sym_9112 (F^[4] R) L := ⟨aux_sym_3013 g b _, aux_sym_6506.trans (up g R 0 4), fun i k j => aux_le_lem_3384 (aux_sym_7484 (Int.castRingHom ℂ) Int.cast_injective (by
    simpa [ad, Pi.single_apply] using u (Pi.single i 1) _ (by rw [mulVec_single_one]; exact fun t => sc t i) (lc _) k j))⟩
  have r : aux_sym_3042 ℝ (φ * β) * ad L ℝ (aux_sym_4062 (ω * φ) *ᵥ H.y₀) = ad D.L ℝ y * aux_sym_3042 ℝ (φ * β) := by
    rw [aux_sym_6328, Matrix.sub_mul, sub_eq_zero] at e
    rw [lq.aux_decl_221 ℝ, eq_of_matrix_lem_643, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact congrArg (· * aux_sym_3042 ℝ β) ((congrArg (fun v => ad D.L ℝ (aux_sym_3042 ℝ φ *ᵥ v) * aux_sym_3042 ℝ φ) aux_sym_3129).trans e.symm)
  have r' : aux_sym_3042 ℂ (φ * β) * ad L ℂ (aux_sym_135 (aux_sym_4062 (ω * φ) *ᵥ H.y₀)) = ad D.L ℂ (aux_sym_135 y) * aux_sym_3042 ℂ (φ * β) := by
    rw [complex_eq_lem_106, complex_eq_lem_106, show aux_sym_3042 ℂ (φ * β) = (aux_sym_3042 ℝ (φ * β)).map Complex.ofRealHom from Matrix.ext fun _ _ => by simp [aux_sym_3042]]
    exact Matrix.map_mul.symm.trans ((congrArg (fun M => M.map Complex.ofRealHom) r).trans Matrix.map_mul)
  have h_step_4574 : aux_sym_8288 (G R) (aux_sym_135 (aux_sym_4062 (ω * φ) *ᵥ H.y₀)) := (aux_sym_483 l sl p (u _ _ (aux_sym_8288.mono (aux_sym_4613 g R) fun t => aux_sym_2284 Complex.ofRealHom (aux_sym_4960 t)) r')).mono
    (h.aux_sym_333 R 5)
  have sd : aux_sym_2788 ⟨m, L, _, p⟩ (G R) := aux_iff_lem_965.2 ⟨sl.mono (h.aux_sym_333 R 4), fun i => aux_sym_7484 Complex.ofRealHom Complex.ofReal_injective (h_step_4574 i)⟩
  exact ⟨⟨m, L, _, p⟩, β, ω * φ, χ, aux_sym_7635, aux_sym_4725, a1, a2, aux_sym_3129, sd, h_step_31992.mono (h.aux_sym_333 R 1), f1.symm, hχ⟩
theorem aux_lem_19550 (h : aux_sym_10637 F G) : auxDef_3916 G := by
  intro R m H b hm s
  have g := h.1
  obtain ⟨D, ι, π, d⟩ := aux_exists_lem_358 H
  let e := (finSigmaFinEquiv (n := fun j => (H j).n)).symm
  obtain ⟨β, β', e1, e2⟩ : ∃ (β : Matrix _ _ ℚ) (β' : Matrix _ _ ℚ), (∀ x a, β x a = ι (e a).1 x (e a).2) ∧ ∀ a x, β' a x = π (e a).1 (e a).2 x :=
    ⟨of _, of _, fun _ _ => rfl, fun _ _ => rfl⟩
  have o : ∀ i j k l, (π i * ι j) k l = if (⟨i, k⟩ : Σ j, Fin (H j).n) = ⟨j, l⟩ then 1 else 0 := fun i j k l => by
    obtain rfl | q := eq_or_ne j i
    · simp [(d.aux_sym_10448 j).one, one_apply]
    · rw [d.aux_sym_4253 i j q, if_neg fun u => q (congrArg Sigma.fst u).symm]; rfl
  have a : β * β' = 1 := d.sum ▸ Matrix.ext fun x y => by
    simp only [mul_apply, e1, e2, Matrix.sum_apply]
    exact (e.sum_comp fun p => ι p.1 x p.2 * π p.1 p.2 y).trans (Fintype.sum_sigma _)
  have a' : β' * β = 1 := Matrix.ext fun x y => by
    simp only [mul_apply, e1, e2, one_apply, ← e.injective.eq_iff]; exact o _ _ _ _
  have z : ∀ P : ℚ → Prop, P 0 → P 1 → ∀ j x k, P ((β' * ι j) x k) ∧ P ((π j * β) k x) := fun P p q j x k => by
    simp only [mul_apply, e1, e2]
    constructor <;> rw [← mul_apply, o] <;> split_ifs <;> assumption
  have c : ∀ i k j, (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k =
      (β' * ι (e i).1 * ((H (e i).1).L.c (e i).2).map (Int.cast : ℤ → ℚ) * (π (e i).1 * β) : Matrix _ _ ℚ) k j := fun i k j => by
    rw [show β *ᵥ Pi.single i 1 = ι (e i).1 *ᵥ Pi.single (e i).2 1 from funext fun x => by simp [e1], (d.aux_sym_10448 _).inc,
      show ad (H (e i).1).L ℚ (Pi.single (e i).2 1) = ((H (e i).1).L.c (e i).2).map Int.cast by simp [ad, Pi.single_apply],
      mulVec_mulVec, mulVec_mulVec, mulVec_single_one]
    simp only [Matrix.mul_assoc]; rfl
  have aux_sym_2279 := z (· ∈ (Int.castRingHom ℚ).range) (zero_mem _) (one_mem _)
  have aux_sym_9445 := z (aux_sym_1701 R) (aux_sym_738 (aux_sym_6691 b)) (aux_lem_14744 b)
  obtain ⟨L, p, -, -, y, t, hc⟩ := aux_sym_7737 D a a' fun i k j => by
    rw [c, mul_apply]
    refine (Int.castRingHom ℚ).mem_range.1 (sum_mem fun u _ => mul_mem ?_ (aux_sym_2279 _ _ _).2)
    rw [mul_apply]
    exact sum_mem fun v _ => mul_mem (aux_sym_2279 _ _ _).1 ((Int.castRingHom ℚ).mem_range_self _)
  refine ⟨⟨_, L, _, p⟩, fun j => β' * ι j, fun j => π j * β, ⟨fun j => ⟨?_, fun x => ?_, t.aux_sym_3763.mul (d.aux_sym_10448 j).aux_sym_3763⟩, ?_, fun i j q => ?_,
    fun j => ?_⟩, aux_lem_32202 (h.aux_sym_333 R 2) (aux_iff_lem_965.2 ⟨⟨aux_sym_3013 g b _, ?_, fun i k j => aux_sym_3395 ((hc i k j).trans (c i k j)) ?_⟩, fun i => ?_⟩),
    fun j => ⟨fun x k => aux_sym_8505 (aux_sym_9445 j x k).1 (h.aux_sym_333 R 0), fun k x => aux_sym_8505 (aux_sym_9445 j x k).2 (h.aux_sym_333 R 0)⟩⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, a, Matrix.one_mul, (d.aux_sym_10448 j).one]
  · simp only [← mulVec_mulVec, t.inc, (d.aux_sym_10448 j).inc, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc, ← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, d.sum, Matrix.one_mul, Matrix.mul_one, a']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, a, Matrix.one_mul, d.aux_sym_4253 i j q]
  · exact (congrArg (· *ᵥ _) (eq_of_matrix_lem_643 (R := ℝ) _ _)).trans ((mulVec_mulVec _ _ _).symm.trans ((congrArg _ y).trans (d.aux_sym_3129 j)))
  · exact (Finset.sum_le_card_nsmul _ _ R fun j _ => (s j).2.1.1).trans ((aux_sym_351 (aux_decl_138 hm) le_rfl).trans ((aux_le_lem_6280 g b (k := 1)).trans (up g R 1 2)))
  · exact aux_lem_2140 (F := F) g (aux_sym_8675 g b) (aux_decl_138 ((s _).2.1.1.trans (aux_sym_4613 g R))) (aux_lem_2140 g b (aux_decl_138 (s _).2.1.1) (fun x k => (aux_sym_9445 _ x k).1)
      fun u v => aux_lem_17504 ((s _).2.1.2 _ u v) (aux_sym_6691 b)) (fun k x => aux_sym_8505 (aux_sym_9445 _ x k).2 (aux_sym_4613 g R)) k j
  · have : (aux_sym_4062 β' *ᵥ D.y₀) i = (H (e i).1).y₀ (e i).2 := by
      rw [← d.aux_sym_3129 (e i).1]; simp only [mulVec, dotProduct, aux_sym_4062, map_apply, e2]
    exact (congrArg (aux_sym_1701 _) this).mpr (aux_sym_8505 ((aux_iff_lem_965.1 (s _)).2 _) (up g R 0 2))
end aux_sym_4729.aux_sym_5021.AuxNs1277
