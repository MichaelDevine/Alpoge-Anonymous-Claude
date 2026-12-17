import Proofs.Valuation.ValuationPolyMatrixEq4
import Proofs.IntermediateField.IntermediateFieldPolyMatrix40
import Proofs.Polynomial.PolyMatrixDetEq50
import Proofs.Galois.GaloisNumberFieldValuation8
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly29
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.A
open Matrix Finset Polynomial aux_sym_6671.L Module NumberField H IntermediateField
variable {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ}
theorem aux_sym_4440 (k : ℕ) : ∃ K : ℕ, ∀ S : Finset ℂ, S.card ≤ k → ∃ w : ℂ → ℤ, (∀ b, w b ∈ I K) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b = c ↔ w a + w b = w c := by
  classical
  choose! V hV using fun (s : Set (Fin k × Fin k × Fin k)) (h : ∃ v : Fin k → ℤ, ∀ t, t ∈ s ↔ v t.1 + v t.2.1 = v t.2.2) => h
  obtain ⟨K, hK⟩ := (Set.finite_range fun a : _ × Fin k => (V a.1 a.2).natAbs).bddAbove
  refine ⟨K, fun S c => ?_⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_coe S).trans_le (c.trans_eq (Fintype.card_fin k).symm))
  obtain ⟨y, hy⟩ : ∃ y : Fin k → ℂ, ∀ a, y (e a) = a := ⟨_, e.injective.extend_apply Subtype.val 0⟩
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun t : {t : Fin k × Fin k × Fin k // y t.1 + y t.2.1 - y t.2.2 ≠ 0} => y t.1.1 + y t.1.2.1 - y t.1.2.2) fun t => t.2
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun a => φ (y a)
  choose w hw using hd
  have := hV {t | y t.1 + y t.2.1 = y t.2.2} ⟨w, fun t => ⟨fun m => (algebraMap ℤ ℚ).injective_int (by
    rw [map_add, hw, hw, hw, ← smul_add, ← map_add, m]), fun q => by_contra fun z => hφ ⟨t, sub_ne_zero.2 z⟩ (by
      have := congrArg (algebraMap ℤ ℚ) q
      rw [map_add, hw, hw, hw, ← smul_add, ← sub_eq_zero, ← smul_sub, ← map_add, ← map_sub] at this
      exact (smul_eq_zero.1 this).resolve_left (nonZeroDivisors.coe_ne_zero d))⟩⟩
  refine ⟨fun b => if h : b ∈ S then V {t | y t.1 + y t.2.1 = y t.2.2} (e ⟨b, h⟩) else 0, fun b => ?_, fun a aux_sym_9440 b aux_sym_9404 c aux_sym_9701 => ?_⟩
  · beta_reduce
    split_ifs with h
    · exact mem_Icc.2 (abs_le.1 ((Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.2 (hK ⟨(_, _), rfl⟩))))
    · exact aux_sym_8230
  · simpa only [dif_pos aux_sym_9440, dif_pos aux_sym_9404, dif_pos aux_sym_9701, Set.mem_setOf_eq, hy] using this (e ⟨a, aux_sym_9440⟩, e ⟨b, aux_sym_9404⟩, e ⟨c, aux_sym_9701⟩)
variable (𝔱) in
def aux_sym_1158 (π : aux_sym_5046 D.n ℚ) : Prop := (∀ z, π *ᵥ z ∈ 𝔱) ∧ (∀ z ∈ 𝔱, π *ᵥ z = z) ∧ ∀ t ∈ 𝔱, π * ad D.L ℚ t = ad D.L ℚ t * π
theorem complex_eq_lem_533 (wr : polyFinrankDef_3) (D : AuxStruct54) : ∃ c, ∀ 𝔱 x π, AuxNs6081 D 𝔱 x → aux_sym_1158 𝔱 π → ∃ h E, aux_sym_4159 D.L c h E ∧ E 0 = aux_sym_8633 ℂ π := by
  classical
  refine (aux_sym_4440 (D.n + 1)).imp fun c hc 𝔱 x π mt ⟨p1, p2, aux_sym_838⟩ => ?_
  obtain ⟨t, m, l⟩ := (wr D 𝔱 x mt).2
  have aux_sym_1303 : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a u b v => (mt.2 b).1 v a u
  have s := aux_lem_2174 (connectedComponentIn_subset _ _ mt.1.1) (aux_lem_21089 mt.1.2.2 fun a u => aux_sym_1303 a u _ m)
  have pc := congrArg (aux_sym_8633 ℂ) (aux_sym_838 _ m)
  have aux_sym_1197 := alg_hom_eq_lem_45 (L := D.L) ℂ (aux_sym_7755 t)
  have hU := aux_sym_1303 _ m
  generalize ad D.L ℚ (aux_sym_7755 t) = A at s l pc aux_sym_1197 hU
  have h := (aux_lem_3426 s).mono (insert_erase_subset 0 _)
  have aux_sym_6612 : ∀ b ∈ (aux_sym_676 A).erase 0, ∃ v ≠ 0, aux_sym_8633 ℂ A *ᵥ v = b • v := fun b u => complex_ne_zero_lem_53 (mem_of_mem_erase u)
  have c1 := pred_card_le_card_erase (s := aux_sym_676 A) (a := 0)
  have c0 := (card_erase_le (a := 0)).trans (card_le_lem_426 (A := A))
  have n0 := notMem_erase 0 (aux_sym_676 A)
  rw [← poly_card_eq_lem_5 s] at l
  generalize (aux_sym_676 A).erase 0 = T at h aux_sym_6612 c1 c0 n0
  obtain ⟨w, aux_sym_7732, hw⟩ := hc (insert 0 T) ((card_insert_le _ _).trans (by omega))
  have z0 := mem_insert_self 0 T
  have aux_sym_6643 : w 0 = 0 := by simpa using (hw 0 z0 0 z0 0 z0).1 (add_zero _)
  have wi : ∀ a ∈ insert 0 T, ∀ b ∈ insert 0 T, w a = w b → a = b := fun a u b v e => by
    simpa using (hw a u 0 z0 b v).2 (by rw [aux_sym_6643, add_zero, e])
  have le : ∀ b, aux_sym_8633 ℂ A * aux_sym_297 (insert 0 T) A b = b • aux_sym_297 _ A b := fun b => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, h.aux_sym_7358, smul_mulVec])
  have R : aux_sym_5292 (aux_sym_8633 ℂ A) (insert 0 T) id (aux_sym_297 (insert 0 T) A) := ⟨fun _ _ => id, h.aux_sym_62, le, fun b => by
    have := ((commute_X (Lagrange.basis (insert 0 T) id b)).map (aeval (aux_sym_8633 ℂ A))).eq
    rw [aeval_X] at this
    exact this.symm.trans (le b)⟩
  let V : M D.n ℚ → ℂ → Submodule ℂ (Fin D.n → ℂ) := fun g b => LinearMap.eqLocus (toLin' (aux_sym_8633 ℂ g)) (b • LinearMap.id)
  have aux_sym_6617 : ∀ g b v, v ∈ V g b ↔ aux_sym_8633 ℂ g *ᵥ v = b • v := fun _ _ _ => Iff.rfl
  have tt : ∑ b ∈ insert 0 T, finrank ℂ (V A b) = D.n := Nat.cast_injective (R := ℂ) (by
    have := congrArg trace h.aux_sym_62
    rw [trace_sum, trace_one, Fintype.card_fin] at this
    rw [← this, Nat.cast_sum]
    exact sum_congr rfl fun b m => (LinearMap.IsProj.trace ⟨h.aux_sym_7358 b, fun v => eq_of_complex_lem_257 m⟩).symm.trans (trace_toLin'_eq _))
  have r1 : ∀ b ∈ T, 1 ≤ finrank ℂ (V A b) := fun b m =>
    let ⟨v, v0, e⟩ := aux_sym_6612 b m; finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, e⟩, fun z => v0 (congrArg Subtype.val z)⟩
  have s1 := sum_le_sum r1
  have u1 : finrank ℚ 𝔱 ≤ finrank ℂ ↥(V A 0 ⊓ V π 1) := aux_sym_8621 fun a m => ⟨(aux_sym_6617 _ _ _).2 (by
    rw [alg_hom_complex_eq_lem_22, hU a m, zero_smul]; exact funext fun _ => map_zero _), (aux_sym_6617 _ _ _).2 (by rw [alg_hom_complex_eq_lem_22, p2 a m, one_smul])⟩
  have aux_sym_8753 := Submodule.finrank_mono (inf_le_left (a := V A 0) (b := V π 1))
  have c2 := card_eq_sum_ones T
  rw [sum_insert n0] at tt
  have e0 : aux_sym_297 (insert 0 T) A 0 = aux_sym_8633 ℂ π := by
    have := Submodule.eq_of_le_of_finrank_le (inf_le_left (a := V A 0) (b := V π 1)) (by omega)
    rw [map_mul, map_mul] at pc
    refine Eq.trans (mulVec_injective (funext fun v => ?_)) ((R.aux_lem_290 pc 0).trans (mulVec_injective (funext fun v => ?_)))
    · rw [← mulVec_mulVec, (aux_sym_6617 _ _ _).1 (this.ge (h.aux_sym_7358 0 v)).2, one_smul]
    · rw [← mulVec_mulVec, eq_of_complex_lem_257 z0 (by rw [mulVec_mulVec, ← map_mul, show A * π = 0 from mulVec_injective (funext fun z => by
        rw [← mulVec_mulVec, hU _ (p1 z),  zero_mulVec]), map_zero, zero_mulVec, zero_smul])]
  obtain ⟨δ, d1⟩ : ∃ δ, ∀ b ∈ insert 0 T, δ * aux_sym_297 (insert 0 T) A b = (w b : ℂ) • aux_sym_297 (insert 0 T) A b :=
    ⟨∑ b ∈ insert 0 T, (w b : ℂ) • aux_sym_297 _ A b, fun b u => by
      rw [sum_mul, sum_eq_single_of_mem b u fun a _ z => by rw [smul_mul_assoc, R.aux_lem_4925 z, smul_zero], smul_mul_assoc, R.aux_decl_110]⟩
  have d2 := R.aux_lem_290 (κ := δ) (R.ext fun b u => by rw [mul_assoc, mul_assoc, le, d1 b u, mul_smul_comm, mul_smul_comm, le, d1 b u, smul_comm])
  have d3 : ∀ b ∈ insert 0 T, ∀ v, aux_sym_8633 ℂ A *ᵥ v = b • v → δ *ᵥ v = (w b : ℂ) • v := fun b u v e => by
    rw [← eq_of_complex_lem_257 u e, mulVec_mulVec, d1 b u, smul_mulVec]
  obtain ⟨y, rfl⟩ := eq_of_matrix_lem_467 D.mem (δ := δ) (h.ext (f := aux_sym_5248 D.L ℂ ∘ₗ toLin' δ)
    (f' := (LinearMap.mulLeft ℂ δ - LinearMap.mulRight ℂ δ) ∘ₗ aux_sym_5248 D.L ℂ) fun a aux_sym_9440 u aux_sym_538 => mulVec_injective (funext (h.ext
      (f := toLin' (ad D.L ℂ (δ *ᵥ u))) (f' := toLin' (δ * ad D.L ℂ u - ad D.L ℂ u * δ)) fun b aux_sym_9404 v ev => by
        have e : aux_sym_8633 ℂ A *ᵥ ad D.L ℂ u *ᵥ v = (a + b) • ad D.L ℂ u *ᵥ v := by
          rw [aux_sym_1197] at aux_sym_538 ev ⊢
          rw [aux_sym_211, aux_sym_538, ev, aux_sym_8511, smul_mulVec, mulVec_smul, add_smul]
        rw [toLin'_apply, toLin'_apply, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, d3 a aux_sym_9440 u aux_sym_538, d3 b aux_sym_9404 v ev, aux_sym_8511, smul_mulVec,
          mulVec_smul]
        by_cases z : ad D.L ℂ u *ᵥ v = 0
        · simp [z]
        · rw [d3 _ (h.aux_sym_208 e z) _ e, ← (hw a aux_sym_9440 b aux_sym_9404 _ (h.aux_sym_208 e z)).1 rfl, Int.cast_add, add_smul, add_sub_cancel_right])))
  have fb : ∀ b ∈ insert 0 T, ∑ a ∈ insert 0 T with w a = w b, aux_sym_297 (insert 0 T) A a = aux_sym_297 _ A b := fun b u =>
    sum_eq_single_of_mem b (mem_filter.2 ⟨u, rfl⟩) fun a v z => absurd (wi a (mem_filter.1 v).1 b u (mem_filter.1 v).2) z
  have aux_sym_1305 := (fb 0 z0).trans e0
  rw [aux_sym_6643] at aux_sym_1305
  refine ⟨y, fun i => ∑ a ∈ insert 0 T with w a = i, aux_sym_297 (insert 0 T) A a, ⟨⟨Int.cast_injective,
    (sum_fiberwise_of_maps_to (fun b _ => aux_sym_7732 b) _).trans h.aux_sym_62, fun i => ?_, fun i => ?_⟩, fun i z => ?_, fun a => ?_⟩, aux_sym_1305⟩
  · rw [mul_sum, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ d1 a (mem_filter.1 v).1
  · rw [sum_mul, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ (d2 a).symm.trans (d1 a (mem_filter.1 v).1)
  · by_cases o : ∃ b ∈ insert 0 T, w b = i
    swap
    · rw [filter_false_of_mem fun b u e => o ⟨b, u, e⟩]
      simp
    obtain ⟨b, u, rfl⟩ := o
    have m := (mem_insert.1 u).resolve_left fun e => z (e ▸ aux_sym_6643)
    obtain ⟨v, -, k⟩ := finrank_eq_one_iff'.1 ((sum_eq_sum_iff_of_le r1).1 (by omega) b m).symm
    choose r hr using fun a => k ⟨_, h.aux_sym_7358 b (Pi.single a 1)⟩
    have : ∀ a a', aux_sym_297 (insert 0 T) A b a a' = r a' * v.1 a := fun a a' => by simpa using (congrFun (congrArg Subtype.val (hr a')) a).symm
    intro a a' b b'
    rw [fb _ u, this, this, this, this]
    ring
  · rw [aux_sym_1305, show (aux_sym_8633 ℂ π)ᵀ a = algebraMap ℚ ℂ ∘ (π *ᵥ Pi.single a 1) by rw [mulVec_single_one]; rfl, ← alg_hom_eq_lem_45, ← map_mul,
      show _ * π = 0 from mulVec_injective (funext fun z => by rw [← mulVec_mulVec, aux_sym_1303 _ (p1 _) _ (p1 z), zero_mulVec]), map_zero]
theorem aux_sym_8785 {z : ℂ} {B : ℝ} (m : ℕ) : ∀ P : ℂ[X], P.Monic → P.natDegree = m → (∀ b, P.eval b = 0 → ‖z - b‖ ≤ B) →
    ‖P.eval z‖ ≤ B ^ m := by
  induction m with
  | zero => exact fun P u d _ => by simp [u.natDegree_eq_zero.1 d]
  | succ m ih =>
    intro P u d h
    obtain ⟨b, r⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    have l := h b r
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 r
    have v := (monic_X_sub_C b).of_mul_monic_left u
    rw [(monic_X_sub_C b).natDegree_mul v, natDegree_X_sub_C] at d
    rw [eval_mul, norm_mul, pow_succ', eval_sub, eval_X, eval_C]
    exact mul_le_mul l (ih Q v (by omega) fun a e => h a (by rw [eval_mul, e, mul_zero])) (norm_nonneg _) ((norm_nonneg _).trans l)
theorem proj (aux_sym_1524 : AuxNs5964.detNormAevalDef) (mt : AuxNs6081 D 𝔱 x) {δ : aux_sym_5046 D.n ℚ} (i : AuxNs742 D 𝔱 δ) (f : ∀ z, δ *ᵥ z = z → z ∈ 𝔱) {N : ℕ} (aux_sym_3759 : 0 < N)
    (g : IsIntegral ℤ ((N : ℚ) • δ)) : ∃ (π : aux_sym_5046 D.n ℚ) (R : ℤ) (ν : ℤ[X]), aux_sym_1158 𝔱 π ∧ R ≠ 0 ∧ R.natAbs ≤ (2 * N) ^ D.n ∧
      aeval ((N : ℚ) • δ) ν = (R : ℚ) • π := by
  obtain ⟨-, s, aux_sym_638, -⟩ := aux_sym_1524 D x mt.1.1 δ i.1.1 i.2.1 (aux_lem_19745 mt.1.2.2 i.2.2)
  obtain ⟨g, aux_sym_7426, hg⟩ := g
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  obtain ⟨ν, d1, n1, d2⟩ : ∃ ν, ν ∣ minpoly ℚ δ ∧ ν.eval 1 ≠ 0 ∧ minpoly ℚ δ ∣ (X - C 1) * ν := by
    by_cases r : (minpoly ℚ δ).eval 1 = 0
    · obtain ⟨ν, e⟩ := dvd_iff_isRoot.2 r
      exact ⟨ν, Dvd.intro_left _ e.symm, fun z => not_isUnit_X_sub_C _ (s.squarefree _
        (e ▸ mul_dvd_mul_left _ (dvd_iff_isRoot.2 z))), e.dvd⟩
    · exact ⟨_, dvd_rfl, r, dvd_mul_left _ _⟩
  have d3 := map_dvd (compRingHom (C (N : ℚ)⁻¹ * X)) (d1.trans (minpoly.dvd ℚ δ (p := (g.map (algebraMap ℤ ℚ)).comp (C (N : ℚ) * X)) (by
    rw [aeval_comp, aeval_map_algebraMap, map_mul, aeval_C, aeval_X, ← Algebra.smul_def]; exact hg)))
  rw [coe_compRingHom_apply, coe_compRingHom_apply, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ n, C_1,
    one_mul, comp_X] at d3
  obtain ⟨μ, e⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ aux_sym_7426 d3
  have aux_sym_7933 := leadingCoeff_ne_zero.2 (ne_zero_of_dvd_ne_zero (aux_sym_7426.map _).ne_zero d3)
  have mm : (μ.map (algebraMap ℤ ℚ)).Monic := mul_right_cancel₀ aux_sym_7933 (by
    rw [one_mul, ← leadingCoeff_C (leadingCoeff (comp _ _)), ← leadingCoeff_mul, e, leadingCoeff_C])
  have dg : (μ.map (algebraMap ℤ ℚ)).natDegree ≤ D.n := by
    rw [← natDegree_mul_C aux_sym_7933, e, natDegree_comp, natDegree_C_mul_X _ (inv_ne_zero n), mul_one]
    exact (natDegree_le_of_dvd (d1.trans (minpoly_dvd_charpoly δ)) (charpoly_monic δ).ne_zero).trans_eq (by simp)
  generalize (ν.comp (C (N : ℚ)⁻¹ * X)).leadingCoeff = l at e aux_sym_7933
  have k : ∀ {B : Type} [Ring B] [Algebra ℚ B] (b : B), aeval b ν = l • aeval ((N : ℚ) • b) μ := fun b => by
    have := congrArg (aeval ((N : ℚ) • b)) e
    rw [mul_comm, map_mul, aeval_map_algebraMap, aeval_comp, map_mul, aeval_C, aeval_C, aeval_X, ← Algebra.smul_def, ← Algebra.smul_def,
      inv_smul_smul₀ n] at this
    exact this.symm
  have R : ∀ (B : Type) [Ring B], aeval (N : B) μ = (μ.eval (N : ℤ) : ℤ) := fun B _ => by
    simpa using aeval_algebraMap_apply_eq_algebraMap_eval (A := B) (N : ℤ) μ
  have aux_sym_5336 := k (1 : ℚ)
  rw [smul_eq_mul, smul_eq_mul, mul_one, R, coe_aeval_eq_eval] at aux_sym_5336
  have aux_sym_7579 : ((μ.eval (N : ℤ) : ℤ) : ℚ) ≠ 0 := right_ne_zero_of_mul (aux_sym_5336 ▸ n1)
  refine ⟨(ν.eval 1)⁻¹ • aeval δ ν, _, μ, ⟨fun z => f _ ?_, fun z m => ?_, fun t m => ?_⟩, Int.cast_ne_zero.1 aux_sym_7579, ?_, ?_⟩
  · have := minpoly.dvd_iff.1 d2
    rw [map_mul, map_sub, aeval_X, C_1, map_one, sub_mul, one_mul, sub_eq_zero] at this
    rw [mulVec_mulVec, mul_smul_comm, this]
  · rw [smul_mulVec, aeval_eq_of_poly_lem_2 ((i.2.2 z m).trans (one_smul ℚ z).symm), coe_aeval_eq_eval, inv_smul_smul₀ n1]
  · have : Commute (ad D.L ℚ t) δ := by rw [Commute, SemiconjBy, i.1.1, i.2.2 t m]
    exact ((Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℚ δ) this).smul_right _).eq.symm
  · have := aux_sym_8785 (z := N) (B := 2 * N) _ _ (mm.map (algebraMap ℚ ℂ)) rfl fun b r => by
      have := aux_sym_638 ((N : ℚ)⁻¹ • b) (mem_rootSet.2 ⟨aux_lem_8853 δ, aeval_eq_zero_of_dvd_aeval_eq_zero d1 (by
        rw [k, smul_inv_smul₀ n, ← aeval_map_algebraMap ℚ, ← eval_map_algebraMap, r, smul_zero])⟩)
      rw [Rat.smul_def, norm_mul, Rat.cast_inv, norm_inv, inv_mul_eq_one₀ (by simpa using aux_sym_3759.ne'), Rat.cast_natCast] at this
      exact (norm_sub_le _ _).trans_eq (by rw [← this, Complex.norm_natCast, two_mul])
    rw [eval_map_algebraMap, aeval_map_algebraMap, R, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs] at this
    exact (by exact_mod_cast this : _ ≤ (2 * N) ^ _).trans (Nat.pow_le_pow_right (by omega) (natDegree_map_le.trans dg))
  · rw [k, aux_sym_5336, smul_smul, smul_smul, mul_right_comm, mul_comm _ l, mul_inv_cancel₀ (mul_ne_zero aux_sym_7933 aux_sym_7579), one_smul]
    exact congrArg (eval₂ · _ μ) (RingHom.ext_int _ _)
open E.AuxNs4533 in
theorem aux_sym_240 {K : Type} [Field K] [NumberField K] {q : ℕ} [hq : Fact q.Prime] {Q : Ideal (𝓞 K)} (hd : ¬ (q : ℤ) ∣ discr K)
    (hQ : Q.IsMaximal) (hn : Ideal.absNorm Q = q) : Nonempty (K →+* ℚ_[q]) := by
  have h2 : Nat.card (𝓞 K ⧸ Q) = q := (Submodule.cardQuot_apply _).symm.trans hn
  obtain ⟨ι, hι⟩ := aux_lem_17536 (Ω := PadicAlgCl q) hq.out (by simpa using (norm_lem_9 q q).2 dvd_rfl) hQ (hn ▸ Ideal.absNorm_mem Q)
  have h4 : ∀ (g : Gal(PadicAlgCl q/ℚ_[q])) a, g (ι a) = ι a := fun g =>
    DFunLike.congr_fun (aux_eq_lem_6075 (ι := (g.toRingEquiv.toRingHom.comp ι.toRingHom).toRatAlgHom) (ι' := ι) (fun a => by
        haveI := Ideal.Quotient.nontrivial_iff.2 hQ.ne_top
        obtain ⟨m, hm⟩ := mem_zmultiples_of_prime_card h2 (g' := Ideal.Quotient.mk _ a) one_ne_zero
        have := (hι _).2 (Ideal.Quotient.eq.1 (hm.symm.trans ((zsmul_one m).trans (map_intCast _ m).symm)))
        rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_sub, map_intCast, map_intCast] at this
        exact aux_sym_9805 (c := m) (by rw [← map_intCast g m]; exact ((congrArg norm (map_sub g _ _).symm).trans
          (norm_eq_lem_73 q g _)).trans_lt this) this) ((norm_lem_9 q _).not.2 hd))
  exact ⟨(algebraMap ℚ_[q] (PadicAlgCl q)).rangeRestrictFieldEquiv.symm.toRingHom.comp (ι.toRingHom.codRestrict _ fun a =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[q]) _).2 fun g => h4 g a)⟩

end aux_sym_6671.aux_sym_4504.A
