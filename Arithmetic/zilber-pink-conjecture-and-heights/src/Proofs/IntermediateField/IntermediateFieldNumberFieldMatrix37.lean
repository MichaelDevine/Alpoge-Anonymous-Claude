import Proofs.Matrix.MatrixRingHomComplex14
import Proofs.Complex.ComplexLe4
import Proofs.Matrix.MatrixFinrankComplex4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixMem3
import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.aux_sym_6599
open aux_sym_6671 AuxNs6218
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht of_complex_lem_926 eq_of_ring_hom_complex_lem_67 aux_sym_10014)
open aux_sym_4729 (aux_sym_1701 A aux_sym_6058 aux_sym_8270)
open aux_sym_2832 (AuxNs6062)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : aux_sym_2832.Sub r} {B : AuxNs6218 g}

theorem of_complex_lem_602 {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → ℂ} {x' : κ' → ℂ} (h : x' ≠ 0) {d t}
    (a : AuxNs893.aux_sym_6599 (aux_sym_638 fun i : κ × κ' => x i.1 * x' i.2) d t) : AuxNs893.aux_sym_6599 (aux_sym_638 x) d t := by
  obtain ⟨j, t0⟩ := Function.ne_iff.1 h
  obtain ⟨k, _, y, hd, hy, hh⟩ := a
  exact ⟨k, _, fun i => y ((i.1, j), (i.2, j)), hd, fun i => (hy _).trans (mul_div_mul_right _ _ t0),
    le_trans (div_le_div_of_nonneg_right ((Finset.sum_map Finset.univ ⟨fun i : κ × κ => ((i.1, j), (i.2, j)), fun a b e =>
      Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e)⟩ fun i => Height.logHeight₁ (y i)).ge.trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Height.zero_le_logHeight₁ _)) (Nat.cast_nonneg _)) hh⟩
theorem aux_lem_33346 (a : AuxStruct182) (b : AuxStruct44) (S : aux_sym_10109) (hu : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) {p : B.P r} {T N N₁} (pm : p ∈ B.X r) (aux_sym_6157 : T ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) p.1)
    (sz : aux_sym_2832.aux_sym_1601 (aux_sym_2832.aux_decl_215 g 𝔲 ⊔ aux_sym_10014 ⊥ T) N) (aux_sym_6544 : B.E.auxDef_2384 (B.E.aux_sym_3023 (B.aux_decl_311 p)) N₁) : AuxStruct232 M (aux_sym_251 M 𝔲 p) (N + N₁) := by
  have e1 : B.aux_decl_311 (T, p.2) = B.aux_decl_311 p := by
    obtain ⟨s, -, rfl⟩ := (((a.l.fld_1691 g r).2.2 _ pm.1).2.2.2.2.2 𝔲 hu).2.2.2.le aux_sym_6157
    exact congrArg (fun τ => aux_sym_2902.aux_sym_297 B.e (B.π τ) p.2) (Matrix.ext fun i j => by simp [aux_sym_2832.aux_sym_358, aux_sym_2832.aux_sym_161])
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := (((aux_sym_122.aux_sym_4850 b.lv b.aux_sym_10256 b.aux_sym_5791 b.aux_sym_6849 b.alg _ 3 _ _ _ three_pos dvd_rfl (Z.AuxNs34.aux_sym_5404 (S.C B.E)) rfl).2 _ (aux_sym_1943 pm)).2.2 _).1 aux_sym_6544
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := aux_lem_15110 a.l hu pm.1 aux_sym_6157 (aux_sym_2832.aux_sym_7288.aux_le_lem_5655 a.l aux_sym_2832.aux_sym_7288.aux_lem_21913 aux_sym_6157.1).1 le_rfl
  have aux_sym_9490 := ((b.aux_sym_5791 _ _ _ (aux_sym_8411.aux_lem_13982 (b.aux_sym_10256 _ _ _ (aux_sym_8411.aux_lem_13982 u1)).2.2.2.2.1)).2.1 U (aux_sym_8411.aux_lem_13982 u1)
    fun y m => ⟨m.1, aux_sym_8411.aux_sym_7129 (sInf_le u1.2) m.2⟩).2 aux_sym_8753.le
  refine ⟨(_, U), (T, p.2), ⟨aux_sym_3055, e1 ▸ u1⟩, ⟨aux_sym_2832.aux_lem_21235 sz (by omega), N₁, by omega, aux_sym_10939⟩, ?_⟩
  simp only [aux_sym_251, aux_sym_179, aux_sym_2974, aux_sym_2416, aux_sym_9490, e1]
theorem number_field_finrank_le_lem_7 (fl : aux_sym_4729.K.auxDef_9620) {R : ℕ} (b : aux_sym_6058 R) (k : AuxStruct297) [NumberField k] : ∃ (K : AuxStruct297) (_ : NumberField K), k ≤ K ∧
    (∀ z, aux_sym_1701 R z → z ∈ K) ∧ finrank ℚ K ≤ finrank ℚ k * A 1 R := by
  obtain ⟨-, -, ζ, -, aux_sym_7502, aux_sym_3994, -, aux_sym_9322⟩ := fl R {z | aux_sym_1701 R z} b fun _ u => u
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z : ℂ | aux_sym_1701 R z}) :=
    aux_sym_3994 ▸ IntermediateField.adjoin.finiteDimensional aux_sym_7502.tower_top
  haveI := aux_sym_2832.aux_sym_6662.aux_sym_1319 (IntermediateField.adjoin ℚ {z : ℂ | aux_sym_1701 R z})
  exact ⟨k ⊔ _, aux_sym_2832.aux_sym_6662.aux_sym_1319 _, le_sup_left, fun z u => le_sup_right (a := k) (IntermediateField.subset_adjoin ℚ {z : ℂ | aux_sym_1701 R z} u),
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ aux_sym_9322.1)⟩
theorem aux_le_lem_5520 {b c e : ℕ} (aux_sym_8675 : aux_sym_6058 b) (h : e ≤ b) (h' : c ≤ A 1 b) : ∃ n ≤ A 20 b, ∀ X : ℝ, 2 ≤ X →
    0 ≤ X ^ e + b * (X * c) ^ b ∧ X ^ e + b * (X * c) ^ b ≤ X ^ n :=
  have : b ≤ b := le_rfl
  ((AuxNs6062.aux_decl_6.pow e).add ((AuxNs6062.const b).mul ((AuxNs6062.aux_decl_6.mul (AuxNs6062.const c)).pow b))).aux_sym_249 (by
    repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675)

theorem aux_sym_8875 (a : AuxStruct182) (b : AuxStruct44) (fl : aux_sym_4729.K.auxDef_9620) (X : aux_sym_2832.aux_sym_2594.Ext) (aux_sym_7426 : AuxNs893.auxDef_9242) (lc : AuxNs893.L.numberFieldFinrankDef_91) : AuxNs5875.aux_sym_10509 AuxNs5875.ringHomComplexDef_37 AuxNs5875.auxDef_1058 := by
  intro F S aux_sym_3843 mk g M lv i f R h p pm d t ar
  replace pm : p ∈ i.B.X i.r := pm
  have aux_sym_8744 := aux_sym_3843.aux_sym_8744.toAuxStruct114
  have h_step_33566 : 65536 ≤ R := h.2.1.1
  have aux_sym_6110 : aux_sym_6058 (F R) := h_step_33566.trans (AuxNs5875.aux_lt_lem_777 aux_sym_8744 R).le
  have aux_sym_2187 : aux_sym_4729.AuxNs34 3 R := ⟨three_pos, dvd_rfl, by omega⟩
  have n1 := i.𝒟.model.ne _ pm.1
  have aux_sym_6544 := ((S.C i.B.D).base M lv.1
    ((Nat.dvd_factorial three_pos (le_trans (by omega) (aux_sym_3620.aux_le_lem_6896 8 (g + 65536)))).trans lv.2)).1.model.ne _ pm.2
  obtain ⟨N, n, T, aux_sym_6157, sz⟩ := AuxNs893.L.aux_lem_21821 a.G a.l a.b X a.h0 aux_sym_7426 lc g M
    ⟨lv.1, (Nat.factorial_dvd_factorial (aux_sym_3620.aux_le_lem_9176 (by norm_num) _)).trans lv.2⟩ _ _ i.𝒟 R h.1 p.1 pm.1 d t (of_complex_lem_602 aux_sym_6544 ar)
  obtain ⟨k, _, y, hd, hy, hh⟩ := ar
  obtain ⟨K, _, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := number_field_finrank_le_lem_7 fl aux_sym_6110 k
  obtain ⟨h1, h2⟩ := of_complex_lem_627 n1 aux_sym_6544 (P := (· ∈ k)) fun j => Set.mem_of_eq_of_mem (hy j).symm (y j).2
  obtain ⟨N₁, c1, c2⟩ := aux_sym_3843.aux_sym_822 _ _ 3 R h.2.2.2.1 (aux_sym_3843.aux_sym_6833 _) aux_sym_2187 _ _ (aux_sym_1943 pm) (aux_lem_32774 K fun j => mem_of_ring_hom_lem_14 a.G K fun σ s => by
    have q : ∀ {κ : Type} {v : κ → ℂ}, v ≠ 0 → (∀ i, aux_sym_638 v i ∈ k) → aux_sym_5591 (fun i => σ (v i)) v := fun n u =>
      of_complex_lem_926 (fun z => n (funext fun i => by simpa using congrFun z i)) (funext fun i => (s _ (aux_sym_5336 (u i))).symm.trans (map_div₀ σ _ _))
    obtain ⟨u, hu⟩ := mk g M lv i f R h σ (fun z u => s z (aux_sym_5555 z u)) p p ⟨pm, pm, aux_lem_18609 σ (q n1 h1) (q aux_sym_6544 h2)⟩
    exact (congrFun (eq_of_ring_hom_complex_lem_67 (((S.C i.B.E).ex 3 σ three_pos dvd_rfl (s _ (aux_sym_5555 _ (aux_sym_3843.nm.nm _ 3 R h.2.2.2.1 aux_sym_2187).ζ))).2 _ _ _ hu
      ((S.C i.B.E).wf _ _ _ _ hu).2.2.1)) j).symm)
  refine ⟨N + N₁, ?_, aux_lem_33346 a b S i.𝒟.symm pm aux_sym_6157 sz c2⟩
  obtain ⟨m, m1, aux_sym_1112⟩ := aux_le_lem_5520 aux_sym_6110 ((AuxNs5875.aux_le_lem_10503 (k := 45) (by omega) (by omega)).trans
    ((AuxNs5875.aux_le_lem_6523 (m := 1) (n := 9) (by omega) R).trans (aux_sym_8744.le R))) le_rfl
  have t0 : 0 ≤ t := (aux_sym_2832.aux_sym_7288.aux_sym_6339 y).trans hh
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have aux_sym_10146 : (N₁ : ℝ) ≤ F R * (d * A 1 (F R)) ^ F R := by
    exact_mod_cast c1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (aux_sym_3657.trans (Nat.mul_le_mul_right _ hd)) _))
  have aux_sym_9368 : (2 : ℝ) ≤ d + t + 2 := le_add_of_nonneg_left (add_nonneg d0 t0)
  rw [Nat.cast_add]
  exact (add_le_add n (aux_sym_10146.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg d0 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right t0).trans (le_add_of_nonneg_right zero_le_two)) (Nat.cast_nonneg _)) _)
      (Nat.cast_nonneg _)))).trans ((aux_sym_1112 _ aux_sym_9368).2.trans (pow_le_pow_right₀ (one_le_two.trans aux_sym_9368) (m1.trans (aux_sym_4729.AuxNs4961.aux_le_lem_6760 aux_sym_8744 (by decide)))))
end AuxNs1671.aux_sym_6599
