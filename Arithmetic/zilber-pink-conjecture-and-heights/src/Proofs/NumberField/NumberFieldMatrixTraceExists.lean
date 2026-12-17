import Proofs.NumberField.NumberFieldMatrixTrace9
import Proofs.NumberField.NumberFieldMatrixComplexIff
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 linear_map_iff_of_matrix_submodule_lem mem_of_matrix_submodule_lem_8 mem_of_matrix_submodule_lem_16 aux_decl_596 aux_sym_10238 aux_iff_lem_2036 aux_sym_4684 aux_sym_154 pp aux_sym_7290)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem exists_of_matrix_lem_7 {m n : Type} [Fintype m] [Fintype n] (α : Matrix m n ℚ) : ∃ q, aux_sym_10647 q α :=
  ⟨∏ p : m × n, (α p.1 p.2).den, aux_iff_lem_142.2 ⟨Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun p : m × n => (α p.1 p.2).den) (Finset.mem_univ (i, j))
    exact ⟨c * (α i j).num, by rw [e]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩⟩⟩
theorem aux_sym_10647.add {m n : Type} {D : ℕ} {α β : Matrix m n ℚ} (h : aux_sym_10647 D α) (h' : aux_sym_10647 D β) : aux_sym_10647 D (α + β) := by
  simpa using h.aux_sym_60 h'.aux_sym_191
theorem aux_sym_10647.aux_sym_6869 {a b : ℕ} {p q : aux_sym_2832.aux_sym_8656 g r ℚ} (h : aux_sym_10647 a p) (h' : aux_sym_10647 b q) : aux_sym_10647 (a * b) (matrixLinearMapDef_5 ℚ p q) :=
  (((h'.aux_sym_79.mul aux_lem_17979).mul h).aux_sym_148 (Nat.mul_pos h.1 h'.1) ⟨1, by ring⟩).aux_sym_60
    (((h.aux_sym_79.mul aux_lem_17979).mul h').aux_sym_148 (Nat.mul_pos h.1 h'.1) ⟨1, by ring⟩)
theorem aux_sym_10647.trace {a : ℕ} {Y : AuxNs4330 r ℚ} (h : aux_sym_10647 a Y) (χ : AuxNs4330 r ℤ) :
    ∃ z : ℤ, (z : ℚ) = a * (χ.map (Int.cast : ℤ → ℚ) * Y).trace := by
  obtain ⟨-, A, e⟩ := h
  refine ⟨(χ * A).trace, (aux_sym_1426 (Int.castRingHom ℚ) χ A).trans ?_⟩
  erw [e]
  rw [Matrix.mul_smul, trace_smul]; rfl
theorem aux_eq_lem_14730 {K : Type} [Field K] [CharZero K] (p q : aux_sym_2832.aux_sym_8656 g r ℚ) : aux_sym_3549 K (matrixLinearMapDef_5 ℚ p q) = matrixLinearMapDef_5 K (aux_sym_3549 K p) (aux_sym_3549 K q) :=
  aux_eq_lem_9871 (Rat.castHom K) p q

theorem trace_eq_zero_of_matrix_ring_hom_lem (E : Ext) {σ : ℂ ≃+* ℂ} {T T' : aux_sym_3628 (g + r)} {u} (mm : RingHomComplexStruct2 σ T T' u) {𝔨 B L} (t : AuxNs2322 𝔨 B L)
    (ad : aux_sym_2832.aux_sym_7570 (mk true 𝔨 B L) T) {D : ℕ} {P P' : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ} (pp : P * P = (D : ℤ) • P)
    (hB : ∀ w, w ∈ B ↔ aux_sym_4831 D P w) (hP : ∀ N : ℕ, 0 < N → aux_sym_6091.aux_sym_4569 N (aux_sym_2926 (Fin r) (aux_sym_8626 (u N)) * P - P' * aux_sym_2926 (Fin r) (aux_sym_8626 (u N))))
    (aux_sym_1531 : 0 < D) : (∀ χ : AuxNs4330 r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → ∀ x y, aux_sym_4831 D P' x → aux_sym_4831 D P' y →
      (χ.map (Int.cast : ℤ → ℚ) * matrixLinearMapDef_5 ℚ x y).trace = 0) ∧ ∀ (c : ℤ) v X, aux_sym_241 (c : ℚ) 0 v X ∈ aux_sym_2974 ⊥ T' → ∀ N : ℕ, 0 < N →
      ∃ (b z : aux_sym_2832.aux_sym_8656 g r ℚ) (n : AuxNs4330 r ℚ), aux_sym_10647 1 b ∧ aux_sym_10647 1 z ∧ aux_sym_10647 1 n ∧
        (D : ℚ) • (v - (c : ℚ) • b) - AuxNs283 (P'.map (Int.castRingHom ℚ)) (v - (c : ℚ) • b) = (N : ℚ) • z ∧ ∀ χ : AuxNs4330 r ℤ,
        (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) →
          ∃ s : ℤ, (χ.map (Int.cast : ℤ → ℚ) * (X + matrixLinearMapDef_5 ℚ v b - (c : ℚ) • n)).trace = (N : ℚ) * (s : ℚ) := by
  have k := aux_sym_1390 E mm t ad pp hB hP
  let ψ := Int.castRingHom ℚ
  refine ⟨fun χ h x y hx hy => ?_, fun c v X h N aux_sym_3759 => ?_⟩
  · obtain ⟨a, a0, x', ex⟩ := exists_of_matrix_lem_7 x
    obtain ⟨b, aux_sym_3389, y', aux_sym_5223⟩ := exists_of_matrix_lem_7 y
    have z : ψ (χ * auxDef_12835 (AuxNs283 P' x') (AuxNs283 P' y')).trace = 0 :=
      aux_eq_zero_lem_815 fun N aux_sym_3759 => ((k N aux_sym_3759).1 χ h x' y').imp fun s e => by rw [e]; simp
    rw [aux_sym_1426, aux_eq_lem_9871, aux_eq_lem_10686, aux_eq_lem_10686, show x'.map ψ = _ from ex, show y'.map ψ = _ from aux_sym_5223, map_smul, map_smul,
      iff_of_matrix_lem_22.1 hx, iff_of_matrix_lem_22.1 hy] at z
    change (_ * matrixLinearMapDef_5 ℚ _ _).trace = 0 at z
    simp only [map_smul, LinearMap.smul_apply, Matrix.mul_smul, trace_smul, smul_eq_zero, Nat.cast_eq_zero, a0.ne', aux_sym_3389.ne',
      aux_sym_1531.ne', false_or] at z
    exact z
  obtain ⟨a, ha⟩ := exists_of_matrix_lem_7 v
  obtain ⟨a', ha'⟩ := exists_of_matrix_lem_7 X
  obtain ⟨q0, V, aux_sym_10544⟩ := ha.up ha'.1
  obtain ⟨-, X', aux_sym_4936⟩ := ha'.aux_sym_148 q0 (dvd_mul_left _ _)
  generalize a * a' = q at q0 aux_sym_10544 aux_sym_4936
  replace aux_sym_10544 : V.map ψ = _ := aux_sym_10544
  replace aux_sym_4936 : X'.map ψ = _ := aux_sym_4936
  have aux_sym_1323 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  have qc : ψ (q * c) = q * c := by simp
  obtain ⟨-, b, n, k⟩ := k (q * N) (Nat.mul_pos q0 aux_sym_3759)
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := k (q * c) V X' (by
    have := (aux_sym_2974 ⊥ T').smul_mem (q : ℚ) h
    rw [aux_sym_7385 _ _ _ _ _ E.aux_sym_2765.1, smul_zero] at this
    rwa [show aux_sym_345 (auxDef_9916 _ V X') = aux_sym_241 _ 0 _ _ from aux_eq_lem_10075 ψ _ V X', aux_sym_10544, aux_sym_4936, qc])
  choose z hz using aux_sym_5336
  refine ⟨b.map ψ, (of z).map ψ, n.map ψ, aux_sym_10647.int _, aux_sym_10647.int _, aux_sym_10647.int _, smul_right_injective _ aux_sym_1323 ?_,
    fun χ h => (aux_sym_5555 χ h).imp fun s e => mul_left_cancel₀ aux_sym_1323 ?_⟩
  · have := congrArg (·.map ψ) (show _ = ((q * N : ℕ) : ℤ) • of z from Matrix.ext hz)
    have e1 : (V - ((q : ℤ) * c) • b).map ψ = (q : ℚ) • (v - (c : ℚ) • b.map ψ) := by
      rw [Matrix.map_sub _ (map_sub ψ), eq_of_matrix_lem_712, aux_sym_10544, qc, smul_sub, smul_smul]
    clear * - this e1
    beta_reduce at this
    rwa [Matrix.map_sub _ (map_sub ψ), eq_of_matrix_lem_712, aux_eq_lem_10686, e1, eq_of_matrix_lem_712, map_natCast, map_natCast, map_smul, smul_comm,
      ← smul_sub, Nat.cast_mul, mul_smul] at this
  · have := congrArg ψ e
    clear * - this aux_sym_10544 aux_sym_4936 qc
    rw [aux_sym_1426, Matrix.map_sub _ (map_sub ψ), Matrix.map_add _ (map_add ψ), eq_of_matrix_lem_712, aux_eq_lem_9871, aux_sym_10544, aux_sym_4936, qc] at this
    change (_ * (_ + matrixLinearMapDef_5 ℚ _ _ - _)).trace = _ at this
    rw [map_smul, LinearMap.smul_apply, mul_smul, ← smul_add, ← smul_sub, Matrix.mul_smul, trace_smul] at this
    exact this.trans (by simp [mul_assoc])

theorem aux_sym_4145 {b v w z b₁ v₁ : aux_sym_2832.aux_sym_8656 g r ℚ} {x y : ℚ} (h : b = w - x • y • z + b₁) (e : v - v₁ = w) (S n : AuxNs4330 r ℚ) :
    S + matrixLinearMapDef_5 ℚ v w = (S + matrixLinearMapDef_5 ℚ v b - n) + (n + x • matrixLinearMapDef_5 ℚ (y • v) z - matrixLinearMapDef_5 ℚ w b₁) - matrixLinearMapDef_5 ℚ v₁ b₁ := by
  rw [h, ← e]
  simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply]
  abel
theorem aux_sym_8404 {p w v₁ : aux_sym_2832.aux_sym_8656 g r ℚ} {s X c : AuxNs4330 r ℚ} {v : aux_sym_2832.aux_sym_8656 g r ℝ} (e : -p - v₁ = w)
    (aux_sym_4936 : -((2 : ℚ) • s) + matrixLinearMapDef_5 ℚ (-p) w = X) : aux_sym_267 (aux_sym_4062 (-c) + (2 : ℝ)⁻¹ • matrixLinearMapDef_5 ℝ (aux_sym_3549 ℝ (-w)) v) =
      aux_sym_267 (aux_sym_4062 s + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 p) v) + aux_sym_267 (aux_sym_3549 ℝ ((2 : ℚ)⁻¹ • X - c) + (2 : ℝ)⁻¹ • matrixLinearMapDef_5 ℝ (aux_sym_3549 ℝ v₁) (v + aux_sym_3549 ℝ (-w))) := by
  have aux_sym_6568 : ∀ {m n : Type} (a : Matrix m n ℚ), aux_sym_3549 ℝ (-a) = -aux_sym_3549 ℝ a := fun a => by ext; simp
  rw [aux_sym_267, aux_sym_267, aux_sym_267, ← Matrix.map_add _ ofReal_add, ← aux_sym_4936, show v₁ = -p - w by rw [← e]; abel]
  congr 1
  change aux_sym_3549 ℝ _ + _ = aux_sym_3549 ℝ s + _ • matrixLinearMapDef_5 ℝ (aux_sym_3549 ℝ p) _ + _
  simp only [aux_sym_7288.G.eq_of_matrix_lem_234, aux_sym_7288.G.eq_of_matrix_lem_646, aux_sym_7288.G.eq_of_matrix_lem_400, aux_eq_lem_14730, aux_sym_6568, map_add, map_sub, map_neg, LinearMap.sub_apply,
    LinearMap.neg_apply, aux_eq_zero_lem_964, Rat.cast_inv, Rat.cast_ofNat]
  module

theorem aux_lem_22065 : auxDef_3882 := by
  intro E hO hR hS hK g r
  obtain ⟨h_step_42461, hO⟩ := hO r
  obtain ⟨aux_sym_2847, hR⟩ := hR g r
  obtain ⟨cS, hS⟩ := hS g r
  have aux_sym_8407 := aux_sym_6091.aux_sym_5345.aux_sym_5800.aux_decl_6.pow aux_sym_2847
  have aux_sym_6691 := ((aux_sym_6091.aux_sym_5345.aux_sym_5800.const 2).mul (aux_sym_6091.aux_sym_5345.aux_sym_5800.aux_decl_6.pow h_step_42461)).mul (aux_sym_8407.mul aux_sym_8407)
  obtain ⟨c, hc⟩ := ((((aux_sym_6091.aux_sym_5345.aux_sym_5800.const 2).mul aux_sym_6691).mul aux_sym_6691).add ((aux_sym_8407.add (aux_sym_6091.aux_sym_5345.aux_sym_5800.const 2)).pow cS)).add aux_sym_6091.aux_sym_5345.aux_sym_5800.aux_decl_6
  clear aux_sym_8407 aux_sym_6691
  refine ⟨c, fun σ T T' u Y 𝔨 B L mm t ad => ?_⟩
  replace hc := hc (Y + 2) (by omega)
  beta_reduce at hc
  obtain ⟨m1, -, -, -, aux_sym_8362, aux_sym_4723, aux_sym_6905⟩ := E.aux_sym_2765
  obtain ⟨D₀, χ, h_step_37084, h_step_2347, hχ, ho⟩ := hO L Y t.1.2.1 t.2.2.2
  obtain ⟨D, P, aux_sym_10601, pj, hB⟩ := hR (aux_sym_358 T) mm.src.2 B Y t.2.2.1 fun w h => mem_of_matrix_submodule_lem_21 (U := 𝔨.toSubmodule)
    (mulRightLinearMap _ ℝ (aux_sym_4062 w)) _ (fun a x => by
      have := aux_sym_8489 (K := ℝ) (t.1.2.2.1 a x w h)
      rwa [aux_sym_7288.G.aux_sym_9370] at this) _ (((aux_sym_6905 g r T mm.src).2.1 _ _ _ t.1).1.1 ad).1.2.2
  obtain ⟨P', pj', hP⟩ := hK g r σ _ _ _ D P mm.pure pj
  obtain ⟨γ, h_step_22272, B', aux_sym_7403, st, s1, s2, hB'⟩ := hS (aux_sym_358 T') mm.tgt.2 D P' pj'
  obtain ⟨aux_sym_7014, k⟩ := trace_eq_zero_of_matrix_ring_hom_lem E mm t.1 ad pj.2.1 hB hP pj.1
  clear hO hR hS hK hP hB
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pj.1.ne'
  have D2 : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_step_37084.ne'
  have hq : ∀ X : AuxNs4330 r ℚ, X.IsSymm → (D₀ : ℚ) • X - (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) ∈ L :=
    fun X x => mem_of_matrix_submodule_lem_8 (K := ℚ) (ho ℚ X x)
  have aux_sym_9241 : ∀ X : AuxNs4330 r ℚ, X.IsSymm → (∀ i j, ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace = 0) → X ∈ L := fun X x h => by
    have := hq X x
    rwa [show (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = 0 from Matrix.ext h, sub_zero,
      Submodule.smul_mem_iff _ D2] at this
  have aux_sym_4960 : ∀ a b : aux_sym_2832.aux_sym_8656 g r ℚ, (matrixLinearMapDef_5 ℚ a b).IsSymm := fun a b => ((m1 g r).1 ℚ 0 0 0 0 0 a b 0 0).2.2.2.1
  have bL : ∀ a b, aux_sym_4831 D P' a → aux_sym_4831 D P' b → matrixLinearMapDef_5 ℚ a b ∈ L := fun a b x y =>
    aux_sym_9241 _ (aux_sym_4960 a b) fun i j => aux_sym_7014 _ (hχ i j).2.2.2 a b x y
  obtain ⟨pr, r1, r2, aux_sym_1252⟩ : ∃ pr : aux_sym_2832.aux_sym_8656 g r ℚ →ₗ[ℚ] aux_sym_2832.aux_sym_8656 g r ℚ, (∀ w, aux_sym_4831 D P' (pr w)) ∧
      (∀ w, AuxNs283 (P'.map (Int.castRingHom ℚ)) w = (D : ℚ) • pr w) ∧ ∀ w, aux_sym_10647 1 w → aux_sym_10647 D (pr w) :=
    ⟨(D : ℚ)⁻¹ • AuxNs283 (P'.map (Int.castRingHom ℚ)), fun w => by
      rw [LinearMap.smul_apply, ← map_smul]; exact of_matrix_lem_190 pj'.2.1 _, fun w => (smul_inv_smul₀ D1 _).symm,
      fun w ⟨_, W, e⟩ => ⟨pj.1, AuxNs283 P' W, by
        rw [Nat.cast_one, one_smul] at e
        rw [LinearMap.smul_apply, smul_inv_smul₀ D1, ← e]; exact aux_eq_lem_10686 (Int.castRingHom ℚ) P' W⟩⟩
  obtain ⟨p, s, hs, hw⟩ := (aux_sym_6905 g r T' mm.tgt).1
  obtain ⟨n₁, -, v1, aux_sym_1344⟩ := aux_eq_lem_13894 E (one_mem _) p hs mm.tgt
  have aux_sym_4629 := (aux_sym_4723 g r _ (aux_lem_23128 E (one_mem _) p hs)).2.2.1 ⊥ T' mm.tgt
  rw [show toR (1 : AuxNs196 g ℚ) = 1 from aux_sym_7288.G.matrix_eq_lem_314, Matrix.one_mul] at v1 aux_sym_1344
  generalize complexDef_601 (aux_sym_175 1 p s) T' = T₁ at hw n₁ v1 aux_sym_1344 aux_sym_4629
  have a₁ := ((aux_sym_8362 g r).2.2 T₁ n₁).1
  obtain ⟨t₁, le₁, e₁, -⟩ := (aux_sym_6905 g r T₁ n₁).2.2.1 _ a₁.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, aux_sym_6589, hss⟩ := ((aux_sym_6905 g r T₁ n₁).2.1 _ _ _ t₁).1.1 (by rw [← e₁ hw]; exact a₁)
  have mem : ∀ (c : ℤ) v X, aux_sym_241 (c : ℚ) 0 (v + (c : ℚ) • p) (X + matrixLinearMapDef_5 ℚ p v + (2 * c : ℚ) • s) ∈ aux_sym_2832.aux_decl_364 T₁ →
      aux_sym_241 (c : ℚ) 0 v X ∈ aux_sym_2974 ⊥ T' := fun c v X h => (aux_sym_4629 _).2 (by
    rw [aux_lem_19807 E (one_mem _) p hs c aux_sym_7288.G.aux_lem_26010]
    simpa [aux_eq_lem_16168, aux_sym_2974] using le_sup_left (b := aux_decl_215 g ⊥) h)
  have h_step_51756 : aux_decl_233 (aux_sym_2832.aux_decl_364 T₁) ≤ B'.comap (mulLeftLinearMap _ ℚ (aux_sym_345 γ.1)) := fun v h => (hB' v).2 (iff_of_matrix_lem_22.2
    (sub_eq_zero.1 (Matrix.ext fun i j => aux_eq_zero_lem_815 fun N aux_sym_3759 => by
      obtain ⟨b, z, n, -, hz, -, e, -⟩ := k 0 v (-matrixLinearMapDef_5 ℚ p v) (mem _ _ _ (by
        simpa using le₁ ((aux_iff_lem_156 E t₁).2 ⟨0, zero_mem _, v, h, 0, zero_mem _, rfl⟩))) N aux_sym_3759
      obtain ⟨x, hx⟩ := (aux_iff_lem_142.1 hz).2 i j
      simp only [Int.cast_zero, zero_smul, sub_zero] at e
      exact ⟨x, by rw [e, hx]; simp⟩)).symm)
  have lL : aux_decl_287 (aux_sym_2832.aux_decl_364 T₁) ≤ L := fun S h => aux_sym_9241 S (t₁.2.1 S h) fun i j => aux_eq_zero_lem_815 fun N aux_sym_3759 => by
    obtain ⟨b, z, n, -, -, -, -, e⟩ := k 0 0 S (mem _ _ _ (by
      simpa using le₁ ((aux_iff_lem_156 E t₁).2 ⟨0, zero_mem _, 0, zero_mem _, S, h, rfl⟩))) N aux_sym_3759
    simpa using e _ (hχ i j).2.2.2
  have aux_sym_6713 := k 1 (-p) (-((2 : ℚ) • s)) (mem _ _ _ (by simpa [aux_eq_zero_lem_964, aux_sym_237] using hw))
  simp only [Int.cast_one, one_smul, r2, ← smul_sub] at aux_sym_6713
  obtain ⟨w, aux_sym_8790⟩ : ∃ w, -p - pr (-p) = w := ⟨_, rfl⟩
  have aux_sym_9191 : ∀ b z (N : ℕ), (D : ℚ) • (-p - b - pr (-p - b)) = (N : ℚ) • z → b = w - (D : ℚ)⁻¹ • (N : ℚ) • z + pr b :=
    fun b z N e => by rw [← e, inv_smul_smul₀ D1, ← aux_sym_8790, map_sub]; abel
  have aux_sym_1254 : aux_sym_10647 D w := by
    obtain ⟨b, z, -, hb, hz, -, e, -⟩ := aux_sym_6713 1 one_pos
    have := ((hb.aux_sym_148 pj.1 (one_dvd _)).aux_sym_60 (aux_sym_1252 b hb)).add ((hz.aux_decl_448 pj.1).aux_sym_148 pj.1 (by simp))
    nth_rewrite 1 [aux_sym_9191 b z 1 e] at this
    simpa using this
  have aux_sym_687 := Nat.mul_pos pj.1 pj.1
  obtain ⟨X, aux_sym_4936⟩ : ∃ X, -((2 : ℚ) • s) + matrixLinearMapDef_5 ℚ (-p) w = X := ⟨_, rfl⟩
  have aux_sym_7779 : X.IsSymm := aux_sym_4936 ▸ (hs.smul _).neg.add (aux_sym_4960 _ _)
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = Ω := ⟨_, rfl⟩
  have h_step_19559 : aux_sym_10647 (D * D) Ω := eΩ ▸ aux_iff_lem_142.2 ⟨aux_sym_687, fun i j => by
    obtain ⟨q, q0, V, aux_sym_10544⟩ := exists_of_matrix_lem_7 (-p)
    obtain ⟨b, z, n, hb, hz, hn, e, e'⟩ := aux_sym_6713 q q0
    obtain ⟨x, hx⟩ := e' _ (hχ i j).2.2.2
    obtain ⟨y, hy⟩ := (((hn.aux_sym_148 aux_sym_687 (one_dvd _)).add ((((aux_sym_10647.int V).aux_sym_6869 hz).aux_decl_448 pj.1).aux_sym_148 aux_sym_687 (by simp))).aux_sym_60
      (aux_sym_1254.aux_sym_6869 (aux_sym_1252 b hb))).trace (χ i j)
    have : X = (-((2 : ℚ) • s) + matrixLinearMapDef_5 ℚ (-p) b - n) + (n + (D : ℚ)⁻¹ • matrixLinearMapDef_5 ℚ (V.map Int.cast) z - matrixLinearMapDef_5 ℚ w (pr b)) -
        matrixLinearMapDef_5 ℚ (pr (-p)) (pr b) := by
      rw [← aux_sym_4936, aux_sym_10544]
      exact aux_sym_4145 (aux_sym_9191 b z q e) aux_sym_8790 _ _
    refine ⟨(D * D : ℕ) * (q * x) + y, ?_⟩
    rw [of_apply, this, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, hx, aux_sym_7014 _ (hχ i j).2.2.2 _ _ (r1 _) (r1 _),
      sub_zero, mul_add, ← hy]
    push_cast
    rfl⟩
  obtain ⟨c₀, sc, aux_sym_7769, aux_sym_4538⟩ : ∃ c₀ : AuxNs4330 r ℚ, c₀.IsSymm ∧ aux_sym_10647 (2 * D₀ * (D * D)) c₀ ∧ (2 : ℚ)⁻¹ • X - c₀ ∈ L := by
    refine ⟨((2 * D₀ : ℕ) : ℚ)⁻¹ • Ω, IsSymm.smul (eΩ ▸ IsSymm.ext fun i j => by rw [of_apply, of_apply, (hχ i j).2.1]) _,
      h_step_19559.aux_decl_448 (by omega), ?_⟩
    have := L.smul_mem ((2 * D₀ : ℕ) : ℚ)⁻¹ (hq X aux_sym_7779)
    rwa [eΩ, smul_sub, smul_smul, show ((2 * D₀ : ℕ) : ℚ)⁻¹ * D₀ = 2⁻¹ by push_cast; field_simp] at this
  have h_step_27162 := ((E.fr.hL2 g).2.1 γ).1
  have h_step_27108 := SymplecticGroup.mem_iff'.1 h_step_27162
  have aux_sym_9805 : AuxNs2322 h_step_22272 B' L := ⟨aux_sym_7403.2.1, t.1.2.1, st, fun a x b y => by
    rw [← mul_nonsing_inv_cancel_left _ a (SymplecticGroup.symplectic_det h_step_27162)] at x ⊢
    rw [← mul_nonsing_inv_cancel_left _ b (SymplecticGroup.symplectic_det h_step_27162)] at y ⊢
    change auxDef_12835 _ _ ∈ L
    rw [aux_eq_lem_14233 (h_step_27108.trans (one_smul ℚ _).symm), one_smul]
    exact bL _ _ ((hB' _).1 x) ((hB' _).1 y)⟩
  obtain ⟨n₂, t2, v2, aux_sym_756⟩ := aux_eq_lem_13894 E h_step_27162 (aux_sym_345 γ.1 * -w) sc.neg mm.tgt
  have aux_sym_3129 : aux_sym_4028 T' + aux_sym_3549 ℝ (-w) ∈ aux_sym_9204 ℝ (B'.comap (mulLeftLinearMap _ ℚ (aux_sym_345 γ.1))) := by
    have := add_mem (le_of_matrix_submodule_lem_2 h_step_51756 aux_sym_6589) (aux_sym_8489 (A := pr (-p)) ((hB' _).2 (r1 _)))
    rwa [v1, add_assoc, show aux_sym_4062 p = aux_sym_3549 ℝ p from rfl, ← aux_sym_7288.G.eq_of_matrix_lem_646, show p + pr (-p) = -w by rw [← aux_sym_8790]; abel] at this
  have aux_sym_1323 : aux_sym_4062 (aux_sym_345 γ.1 * -w) = toR (aux_sym_345 γ.1) * aux_sym_3549 ℝ (-w) := aux_sym_7288.G.aux_sym_9370 _ _
  have up : (D + 2) ^ cS ≤ (Y + 2) ^ c := le_trans (by gcongr) ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc))
  refine ⟨_, _, h_step_22272, B', aux_lem_23128 E h_step_27162 _ sc.neg, aux_lem_14029 ((aux_sym_10647.int γ.1).aux_sym_148 aux_sym_7769.1 (one_dvd _))
    (((aux_sym_10647.int γ.1).mul aux_sym_1254.aux_sym_191).aux_sym_148 aux_sym_7769.1 ⟨2 * D₀ * D, by ring⟩) aux_sym_7769.aux_sym_191,
    le_trans (by gcongr) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc)),
    ⟨aux_sym_9805, of_matrix_lem_315 s1 up, of_matrix_lem_315 s2 up, of_matrix_lem_315 t.2.2.2 (by omega)⟩, ((aux_sym_6905 g r _ n₂).2.1 _ _ _ aux_sym_9805).1.2
      ⟨by rw [t2, ← (E.fr.hL2 g).1]; exact aux_sym_7403, ?_, ?_⟩⟩
  · rw [v2, aux_sym_1323, ← Matrix.mul_add]
    exact mem_of_matrix_submodule_lem_21 (mulLeftLinearMap _ ℝ (toR (aux_sym_345 γ.1))) _ (fun a x => by
      have := aux_sym_8489 (K := ℝ) (U := B') (A := aux_sym_345 γ.1 * a) x
      rwa [aux_sym_7288.G.aux_sym_9370] at this) _ aux_sym_3129
  · have aux_sym_8407 : matrixLinearMapDef_5 ℝ (aux_sym_3549 ℝ (pr (-p))) (aux_sym_4028 T' + aux_sym_3549 ℝ (-w)) ∈ aux_sym_9204 ℝ L := mem_of_matrix_submodule_lem_21 (matrixLinearMapDef_5 ℝ _) _
      (fun a x => aux_eq_lem_14730 (K := ℝ) _ a ▸ aux_sym_8489 (bL _ a (r1 _) ((hB' a).1 x))) _ aux_sym_3129
    have aux_sym_6691 := add_mem (le_of_matrix_submodule_lem_2 lL hss) (aux_sym_7288.G.complex_of_matrix_lem_11.2 (add_mem (aux_sym_8489 (K := ℝ) aux_sym_4538) (Submodule.smul_mem _ (2 : ℝ)⁻¹ aux_sym_8407)))
    have aux_sym_5404 : aux_sym_6869 (toR (aux_sym_345 γ.1) * aux_sym_3549 ℝ (-w)) (toR (aux_sym_345 γ.1) * aux_sym_4028 T') = matrixLinearMapDef_5 ℝ (aux_sym_3549 ℝ (-w)) (aux_sym_4028 T') :=
      (aux_eq_lem_14233 (k := 1) (by
        have := congrArg (aux_sym_3549 ℝ) h_step_27108
        rw [aux_sym_7288.G.aux_sym_9370, aux_sym_7288.G.aux_sym_9370, aux_sym_7288.G.aux_eq_lem_13394] at this
        exact this.trans (one_smul _ _).symm) _ _).trans (one_smul _ _)
    rwa [aux_sym_756, aux_sym_1323, aux_sym_5404, aux_sym_8404 aux_sym_8790 aux_sym_4936, ← add_assoc, ← aux_sym_1344]
end aux_sym_2832.aux_sym_6662
