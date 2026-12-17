import Proofs.Matrix.MatrixCardSumDefs
import Proofs.Matrix.MatrixFinrankSubmoduleEq6
import Proofs.Norm.NormLe3

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_463
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2902.aux_sym_5562
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509 aux_lem_31129)
open aux_sym_9078 (matrixDef_73)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_sym_352 aux_decl_110 aux_decl_297)
variable {D : AuxStruct54}
theorem aux_sym_7465 {P : aux_sym_5527 D.n} {c : ℝ} {C : ℕ} (H : aux_sym_4729.AuxNs301.auxDef_10664 D P c C) : ∀ U y N, D.aux_sym_22 P c y → D.aux_sym_5787 U y → D.AuxNs313 U N →
    AuxNs4273 U (C * N ^ 2) ∧ ∃ v, D.AuxNs244 U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  intro U y N r o d
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by push_cast; rfl)
  refine ⟨aux_sym_5684 ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
end aux_sym_6671.aux_sym_2902.aux_sym_463
namespace aux_sym_6671.aux_sym_2902.aux_sym_6501
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_9078 (aux_sym_5591)
theorem aux_le_lem_3352 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {D : AuxStruct54} (sz : aux_sym_4729.AuxNs4961.aux_sym_1601 D aux_sym_6930) (t : aux_sym_3583 D.n ℤ) (ht : ∀ i, |t i| ≤ aux_sym_6930) : ∃ B ≤ aux_sym_4729.A 9 aux_sym_6930, ∀ (v : aux_sym_5046 D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |aux_decl_12 D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (aux_sym_9261 D.L ℤ i j))
  have := sz.1
  have : aux_sym_6930 ≤ aux_sym_6930 := le_rfl
  have : T ≤ aux_sym_4729.A 1 aux_sym_6930 := (Int.ofNat_le.1 (hT.symm.trans_le (aux_sym_4729.AuxNs301.sum_lem_195 ht))).trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  have : K ≤ aux_sym_4729.A 6 aux_sym_6930 := (Int.ofNat_le.1 (hK.symm.trans_le ((Finset.sum_le_sum fun i _ => le_abs_self _).trans (aux_sym_4729.AuxNs301.sum_lem_195 fun i =>
    (abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)).trans_le (aux_sym_4729.AuxNs301.sum_lem_195 (aux_sym_4729.AuxNs301.aux_le_lem_670 sz i)))))).trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  refine ⟨T ^ 2 * K, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ aux_le_lem_5930 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(aux_sym_9261 D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (aux_le_lem_5930 w _ a)
  refine (aux_le_lem_5930 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring
end aux_sym_6671.aux_sym_2902.aux_sym_6501
namespace aux_sym_6671.aux_sym_2639.R
open Matrix Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.E aux_sym_6671.E.AuxNs2752 aux_sym_9078.aux_sym_3096
open Top (AuxNs781 AuxNs3660)
theorem aux_le_lem_1777 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (t1 : AuxNs475) {D : AuxStruct54} (aux_sym_9322 : aux_sym_4729.AuxNs301.aux_sym_1382 D aux_sym_6930) (p0 : aux_sym_4729.AuxNs5415.auxDef_5478 D aux_sym_6930) {P : aux_sym_5527 D.n} {c : ℝ}
    {C : ℕ} (_ : C ≤ aux_sym_6930) (aux_sym_2767 : aux_sym_4729.AuxNs301.auxDef_10664 D P c C) : ∃ k ≤ aux_sym_4729.A 40 aux_sym_6930, ∀ y U W (B : ℕ), 2 ≤ B → D.aux_sym_22 P c y → y ∈ aux_sym_4713 W → AuxNs781 D W → U ≤ W → AuxNs5436 D U y → (∃ N ≤ B, D.AuxNs313 (aux_sym_251 D U) N) →
      (∃ N ≤ B, D.AuxNs313 W N) → ∃ t x, x ∈ D.aux_sym_179 (D.aux_sym_5619 U) y ∧ x ∈ aux_sym_4713 W ∧ aux_sym_11009 D x U t (B ^ k) ∧ |aux_sym_2902.aux_decl_12 D t t| ≤ (B ^ k : ℕ) := by
  have hC := aux_sym_463.aux_sym_7465 aux_sym_2767
  obtain ⟨a, _, aux_sym_10448⟩ := aux_sym_9322.aux_sym_10448
  obtain ⟨t₀, t0, p0⟩ := p0
  obtain ⟨K, _, hK⟩ := aux_sym_6501.aux_le_lem_3352 aux_sym_8675 aux_sym_9322.sz 1 fun _ => Int.ofNat_le.2 (le_trans (by decide : 1 ≤ 65536) aux_sym_8675)
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t₀ i))
  have := aux_sym_9322.sz.1
  have : T ≤ aux_sym_4729.A 1 aux_sym_6930 := (Int.ofNat_le.1 (hT.symm.trans_le (aux_sym_4729.AuxNs301.sum_lem_195 t0))).trans (aux_sym_4729.AuxNs4961.aux_sym_255 (j := 0) aux_sym_8675 this le_rfl)
  have s2 : ∀ {A V X}, AuxNs4273 A X → AuxNs4273 V X → AuxNs4273 (D.aux_sym_5619 A ⊓ V) (((X + 2) ^ a + X + 2) ^ a) := fun h h' => ((aux_sym_10448 _ _ (aux_sym_5562.mono
    ((aux_sym_10448 _ _ h).2 ⊥ bot_le).2 le_self_add)).2 _ (aux_sym_5562.mono h' le_add_self)).1
  obtain ⟨c₁, _, aux_sym_8407⟩ := aux_sym_4729.AuxNs301.aux_le_lem_9808 (f := fun B => ((C * B ^ 2 + 2) ^ a + C * B ^ 2 + 2) ^ a) (b := aux_sym_4729.A 9 aux_sym_6930)
    (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply AuxNs3977.aux_sym_207.add | apply AuxNs3977.aux_sym_207.mul | apply AuxNs3977.aux_sym_207.pow) (by beta_reduce; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  obtain ⟨c₂, _, aux_sym_6691⟩ := aux_sym_4729.AuxNs301.aux_le_lem_9808 (f := fun B => C * ((B ^ c₁ + 2) ^ a) ^ 2 * T + B ^ c₁) (b := aux_sym_4729.A 18 aux_sym_6930)
    (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply AuxNs3977.aux_sym_207.add | apply AuxNs3977.aux_sym_207.mul | apply AuxNs3977.aux_sym_207.pow) (by beta_reduce; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  obtain ⟨c₃, _, aux_sym_5404⟩ := aux_sym_4729.AuxNs301.aux_le_lem_9808 (f := fun B => D.n * (D.n * ((B ^ c₂ + 2) ^ a + B ^ c₂ + 2) ^ a)) (b := aux_sym_4729.A 28 aux_sym_6930)
    (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply AuxNs3977.aux_sym_207.add | apply AuxNs3977.aux_sym_207.mul | apply AuxNs3977.aux_sym_207.pow) (by beta_reduce; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  obtain ⟨k, _, aux_sym_9087⟩ := aux_sym_4729.AuxNs301.aux_le_lem_9808 (f := fun B => K * (B ^ c₃) ^ 2 + B ^ c₃ + B) (b := aux_sym_4729.A 40 aux_sym_6930)
    (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply AuxNs3977.aux_sym_207.add | apply AuxNs3977.aux_sym_207.mul | apply AuxNs3977.aux_sym_207.pow) (by beta_reduce; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  refine ⟨k, ‹_›, fun y U W B b r m f l ex ⟨N, n1, aux_sym_6544⟩ ⟨N', aux_sym_1186, aux_sym_9071⟩ => ?_⟩
  have aux_sym_9003 := aux_lem_4423 (U := W) ⟨r.1, f.1, m⟩
  have aux_sym_6212 := (aux_sym_10256 D U y ex.1.1).2.2.2.1
  have aux_sym_2337 := aux_lem_24833 aux_sym_6212 aux_sym_9003
  have sq : ∀ {N M : ℕ}, N ≤ M → C * N ^ 2 ≤ C * M ^ 2 := fun h => Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 2)
  have aux_sym_7098 : AuxNs4273 (D.aux_sym_5619 U ⊓ W) (B ^ c₁) := aux_sym_5562.mono (aux_lem_5183 (U := U) ▸ s2 (aux_sym_5562.mono (hC _ y N r (aux_lem_12019 ex.1.1) aux_sym_6544).1 (sq n1))
    (aux_sym_5562.mono (hC _ y N' r aux_sym_9003 aux_sym_9071).1 (sq aux_sym_1186))) (aux_sym_8407 B b)
  obtain ⟨M, m1, aux_sym_1112⟩ := (aux_sym_10448 _ _ aux_sym_7098).1 y aux_sym_2337
  obtain ⟨-, v, v1, v2⟩ := hC _ y M r aux_sym_2337 aux_sym_1112
  obtain ⟨x, x1, aux_sym_9368⟩ := t1 D t₀ _ y M v p0 aux_sym_2337 v1
  have aux_sym_9858 : AuxNs4273 (.span ℚ {aux_sym_7755 (v *ᵥ t₀)}) (B ^ c₂) := Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, _, rfl, fun i => (aux_sym_6501.aux_le_lem_5930 (v i) t₀ (s := (C * M ^ 2 : ℕ)) fun j => by
      exact_mod_cast v2 i j).trans (by
        rw [hT]; exact_mod_cast (Nat.mul_le_mul_right T (sq m1)).trans (le_self_add.trans (aux_sym_6691 B b)))⟩)
  have h1 : ∀ a ∈ D.aux_sym_5619 (.span ℚ {aux_sym_7755 (v *ᵥ t₀)}) ⊓ (D.aux_sym_5619 U ⊓ W), aux_sym_8701 D x a := fun a u => aux_sym_9368.2 a u.2 (aux_sym_6501.submodule_iff_lem_14.1 u.1)
  obtain ⟨t, g1, g2, aux_sym_8244⟩ := aux_sym_10436 x1.1 (s2 aux_sym_9858 (aux_sym_5562.mono aux_sym_7098 (le_add_self.trans (aux_sym_6691 B b)))) h1
  replace g1 : ∀ i, |t i| ≤ (B ^ c₃ : ℕ) := fun i => (g1 i).trans (Int.ofNat_le.2 (aux_sym_5404 B b))
  have aux_sym_9616 : x ∈ D.aux_sym_179 (D.aux_sym_5619 U) y := ⟨x1.1, (aux_eq_lem_7561.le x1.2).1⟩
  have aux_sym_647 : x ∈ aux_sym_4713 W := sub_add_cancel x y ▸ add_mem (aux_eq_lem_7561.le x1.2).2 m
  have aux_sym_3929 := aux_sym_8566.linear_map_mem_lem_7 (h1 _ g2)
  have al : ∀ {a b : aux_sym_3583 D.n ℚ}, ad D.L ℚ a *ᵥ b = 0 → ad D.L ℚ b *ᵥ a = 0 := fun h => (aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 h)
  have aux_sym_10718 : aux_sym_6077 D U t ≤ D.aux_sym_5619 (LinearMap.ker (ad D.L ℚ (aux_sym_7755 t)).mulVecLin) := (aux_le_lem_180 f (aux_lem_4423 ⟨x1.1, f.1, aux_sym_647⟩)
    (aux_lem_24833 (aux_lem_1286 aux_sym_6212 aux_sym_9616) (aux_lem_4423 ⟨x1.1, aux_sym_8566.linear_map_lem_18 _, aux_sym_3929⟩)) (A := insert (aux_sym_7755 t) U) (Set.insert_subset g2.2.2 l) fun v =>
      ⟨fun u => Set.forall_mem_insert.2 ⟨u.2, aux_iff_lem_1823.1 u.1⟩, fun k => ⟨aux_iff_lem_1823.2 fun a m => k a (.inr m), k _ (.inl rfl)⟩⟩).trans
      (aux_lem_25008 fun a u => aux_iff_lem_1823.2 fun d w => al
        (aux_sym_8244 a ⟨aux_sym_6501.submodule_iff_lem_14.2 (al (aux_sym_8244 _ ⟨aux_sym_6501.submodule_iff_lem_14.2 (aux_sym_6513 _), aux_sym_9368.1⟩ (al (aux_sym_6501.submodule_iff_lem_14.1 g2.1)) a u.1.2)), u.1.1, u.2⟩ (al u.1.2) d w))
  have aux_sym_1654 : aux_sym_2902.AuxNs2409 D (D.aux_sym_5619 U) t x := ⟨g2.2.1, fun a u w => aux_iff_lem_1689.1 (aux_sym_7515 (aux_sym_10718 ⟨u, al w⟩)) x aux_sym_3929⟩
  have aux_sym_4651 : ∀ a ∈ aux_sym_6077 D U t, ∀ b, ad D.L ℚ (aux_sym_7755 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := fun a u d w => al (aux_iff_lem_1823.1 (aux_sym_10718 u) d w)
  have aux_sym_421 := (aux_lem_14204 aux_sym_9616).aux_sym_3986 ex fun a _ u => (one_mulVec a).symm.trans u
  rw [mulVecLin_one, Submodule.map_id] at aux_sym_421
  have aux_sym_9160 := hK (diagonal t) (B ^ c₃) fun i j => by
    rw [diagonal_apply]
    split_ifs
    exacts [g1 i, by positivity]
  rw [show diagonal t *ᵥ 1 = t from funext fun i => (mulVec_diagonal _ _ i).trans (mul_one _)] at aux_sym_9160
  exact ⟨t, x, aux_sym_9616, aux_sym_647, ⟨⟨aux_sym_421 (aux_le_lem_5757 ((aux_sym_5655 D U y).2 ex.1).2.1 ex.2.1 r.1 (aux_lem_1286 aux_sym_6212 aux_sym_9616) aux_sym_9616.2 aux_sym_1654 aux_sym_4651), N, n1.trans
    (le_add_self.trans (aux_sym_9087 B b)), aux_sym_6544⟩, aux_sym_1654, fun i => (g1 i).trans (Int.ofNat_le.2 ((le_add_self.trans le_self_add).trans (aux_sym_9087 B b))),
    aux_sym_4651⟩, aux_sym_9160.trans (Int.ofNat_le.2 ((le_self_add.trans le_self_add).trans (aux_sym_9087 B b)))⟩
end aux_sym_6671.aux_sym_2639.R
namespace aux_sym_6671.aux_sym_2639.R
open Matrix Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.E aux_sym_6671.LT aux_sym_9078.aux_sym_3096
open Top (AuxNs3660)
open aux_sym_10278 (aux_sym_9701 AuxNs363)
variable {S : aux_sym_10109} {D D' D'' : AuxStruct54}
theorem finrank_eq_zero_lem_2 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (ty : finrankSubmoduleLinearMapDef_2) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (t1 : AuxNs475) (aux_sym_8421 : aux_sym_3388) {α : aux_sym_3340 D D'} {𝒰 R₀}
    (aux_sym_3994 : aux_sym_4729.AuxNs301.aux_sym_9597 S 𝒰 R₀ α) (lR : R₀ ≤ aux_sym_6930) (r1 : ∀ W ∈ 𝒰, ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_11189 S D' W c) : ∃ c ≤ aux_sym_4729.A 60 aux_sym_6930,
      ∀ y k η U (Z B : ℕ), (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → AuxNs5436 D U y → finrank ℚ k + η + 2 ≤ Z → Z ^ c ≤ B →
        ∃ γ ∈ D'.aux_sym_5807 3, (∀ a ∈ U, α *ᵥ a = 0 → a = 0) → AuxNs236 S U y 𝒰 (aux_sym_5088 γ * α) B := by
  obtain ⟨⟨h, U₀, s, l, ⟨N₀, aux_sym_9989, n0⟩, cl⟩, ⟨aux_sym_9322, p0⟩, ⟨c₁, l₁, hm⟩, c₄, l₄, aux_sym_5344⟩ := aux_sym_3994
  have := aux_sym_9989.trans lR; have := l₁.trans lR; have := l₄.trans lR
  have a0 : ∀ y ∈ D.X, D'.aux_sym_7570 U₀ (aux_sym_4062 α *ᵥ y) := fun y u => ⟨h.2 y u, s.1.1, aux_lem_33201.2 fun φ => eq_of_matrix_linear_map_lem_13 φ α y ▸ l _⟩
  obtain ⟨c₀, PP, ⟨-, aux_sym_3555⟩, -, aux_sym_2767⟩ := aux_sym_9322.red
  obtain ⟨c₂, _, r1⟩ : ∃ c₂ ≤ aux_sym_6930, ∀ W ∈ 𝒰, ∃ c' ≤ c₂, aux_sym_4729.AuxNs4961.auxDef_11189 S D' W c' := ⟨_, le_rfl, r1⟩
  have aux_sym_2030 := fun P (m : P ∈ PP) => aux_le_lem_1777 aux_sym_9322.aux_sym_7269 aux_sym_10256 aux_sym_5655 t1 aux_sym_9322 p0 le_rfl (aux_sym_2767 P m).1
  generalize h3 : aux_sym_4729.A 40 R₀ = c₃ at aux_sym_2030
  replace h3 : c₃ ≤ aux_sym_4729.A 40 aux_sym_6930 := h3.ge.trans ((ack_mono_right 6).iterate 40 lR)
  obtain ⟨e₁, _, aux_sym_8407⟩ := aux_sym_4729.AuxNs301.aux_le_lem_9808 (f := fun Z => (c₁ * Z + Z ^ c₁ + 2) ^ c₂ + N₀ + 2) (b := aux_sym_4729.A 9 aux_sym_6930)
    (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply AuxNs3977.aux_sym_207.add | apply AuxNs3977.aux_sym_207.mul | apply AuxNs3977.aux_sym_207.pow) (by beta_reduce; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  obtain ⟨c, _, aux_sym_6691⟩ := aux_sym_4729.AuxNs301.aux_le_lem_9808 (f := fun Z => (c₁ * Z + Z ^ c₁ + (Z ^ e₁) ^ c₃ * Z ^ e₁ + 2) ^ c₄ + (Z ^ e₁) ^ c₃) (b := aux_sym_4729.A 60 aux_sym_6930)
    (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply AuxNs3977.aux_sym_207.add | apply AuxNs3977.aux_sym_207.mul | apply AuxNs3977.aux_sym_207.pow) (by beta_reduce; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  refine ⟨c, ‹_›, fun y k η U Z B aux_sym_7635 h1 ex z b => ?_⟩
  have aux_sym_5940 := h1.1
  have aux_sym_7014 : finrank ℚ k + 2 ≤ Z := Nat.cast_le.1 (show ((_ + 2 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  replace aux_sym_8407 := aux_sym_8407 Z (by omega)
  replace aux_sym_6691 := (aux_sym_6691 Z (by omega)).trans b
  beta_reduce at aux_sym_8407 aux_sym_6691
  obtain ⟨k₁, -, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := hm y k η aux_sym_7635 h1
  replace aux_sym_5336 := aux_sym_5336.trans (Nat.mul_le_mul_left c₁ (le_self_add.trans aux_sym_7014))
  obtain ⟨γ, g1, P, g2, aux_sym_8244⟩ := aux_sym_3555 _ aux_sym_5555.1
  refine ⟨γ, g1, fun i => ?_⟩
  have aux_sym_1524 := (((lv D' 3).1 γ).1 g1).1
  have h' := aux_lem_4254 h ((lv D' 3).2 γ aux_sym_1524).2.2
  have i' : ∀ a ∈ U, (aux_sym_5088 γ * α) *ᵥ a = 0 → a = 0 := fun a u v => i a u (by rw [← aux_lem_692 γ (α *ᵥ a), mulVec_mulVec a, v, mulVec_zero])
  have w := aux_lem_6514 (U := U) h' aux_sym_7635.1
  have e' := w.aux_sym_3986 ex i' ((Submodule.map_mono ex.2.1).trans (aux_le_lem_10163 h' aux_sym_7635.1))
  rw [show aux_sym_4062 (aux_sym_5088 γ * α) *ᵥ y = aux_sym_47 γ (W.aux_sym_816 α y) by rw [aux_eq_lem_15563, ← mulVec_mulVec, aux_sym_122.aux_eq_lem_9447]; rfl] at w e'
  have o := (aux_sym_122.aux_sym_79 lv aux_sym_6849 aux_sym_1524 (aux_lem_4423 (a0 y aux_sym_7635.1))).1
  have m := aux_sym_122.aux_mem_lem_127 (γ := γ) (a0 y aux_sym_7635.1).2.2
  have u := And.intro (aux_sym_10754 aux_sym_1524 s o.2.1) (cl γ g1 o.2.1 (aux_sym_5562.mono (aux_sym_463.aux_sym_7465 (aux_sym_2767 P g2).1 _ _ _ aux_sym_8244 o (aux_sym_122.aux_lem_17073 aux_sym_1524 n0)).1
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aux_sym_9989 2))))
  replace aux_sym_3657 := aux_lem_30694 g1 aux_sym_5555.1 aux_sym_8244.1 (aux_sym_7599 (η' := (Z ^ c₁ : ℕ)) aux_sym_3657 le_rfl ((pow_le_pow_left₀ (by positivity) z c₁).trans_eq
    (Nat.cast_pow _ _).symm))
  replace aux_sym_5555 := (aux_sym_8421 D' _ k₁ _ aux_sym_5555).1 γ g1
  obtain ⟨c', aux_sym_1323, aux_sym_1492⟩ := r1 _ u.2
  obtain ⟨N, n1, aux_sym_6544⟩ := aux_sym_1492 _ m k₁ _ _ aux_sym_5555 aux_sym_3657 e'
  replace aux_sym_6544 : N ≤ Z ^ e₁ := (show N ≤ (finrank ℚ k₁ + Z ^ c₁ + 2) ^ c' by exact_mod_cast aux_sym_6544).trans
    ((pow_le_pow (by omega) (by omega) aux_sym_1323).trans ((le_self_add.trans le_self_add).trans aux_sym_8407))
  obtain ⟨c'', aux_sym_4257, aux_sym_9620⟩ := aux_sym_2030 P g2
  obtain ⟨t, x, x1, aux_sym_9368, aux_sym_9616, aux_sym_647⟩ := aux_sym_9620 _ (U.map (aux_sym_5088 γ * α).mulVecLin) _ (Z ^ e₁) (by omega) aux_sym_8244 m u.1.1 (aux_lem_22471 fun a _ =>
    ⟨_, l a, mulVec_mulVec a (aux_sym_5088 γ) α⟩) e' ⟨N, aux_sym_6544, n1⟩ ⟨N₀, by omega, aux_sym_122.aux_lem_17073 aux_sym_1524 n0⟩
  have aux_sym_4065 := Nat.pow_le_pow_right (show 0 < Z ^ e₁ by omega) aux_sym_4257
  obtain ⟨k', -, aux_sym_7167, aux_sym_4350, aux_sym_725, -⟩ := aux_sym_5344 _ k₁ _ _ t x _ aux_sym_5555 aux_sym_3657 (aux_lem_8251 e'.1) (aux_lem_296 n1 (pow_pos (show 0 < Z ^ e₁ by omega) c₃))
    (ty _ _ _ e').1 (aux_lem_5183.symm ▸ x1) (aux_lem_5183.symm ▸ aux_sym_9616.aux_sym_6069.1) (aux_sym_647.trans (Int.ofNat_le.2 (aux_sym_4065.trans (Nat.le_mul_of_pos_right _ n1.1))))
  have aux_sym_3922 : ((finrank ℚ k₁ : ℝ) + (Z ^ c₁ : ℕ) + ((Z ^ e₁) ^ c₃ * N : ℕ) + 2) ^ c₄ ≤ B := by
    have := Nat.mul_le_mul_left ((Z ^ e₁) ^ c₃) aux_sym_6544
    exact_mod_cast (Nat.pow_le_pow_left (by omega) c₄).trans (le_self_add.trans aux_sym_6691)
  have h_step_35026 := aux_sym_4065.trans (le_add_self.trans aux_sym_6691)
  exact ⟨i', _, u.2, x, aux_sym_9368, k', t, aux_sym_4350, aux_sym_7599 aux_sym_725 le_rfl aux_sym_3922, Nat.cast_le.1 (aux_sym_7167.trans aux_sym_3922), ⟨⟨aux_sym_9616.aux_sym_3986.1, aux_sym_9616.aux_sym_3986.2.imp fun _ v =>
    ⟨v.1.trans h_step_35026, v.2⟩⟩, aux_sym_9616.aux_sym_6069.1, fun j => (aux_sym_9616.aux_sym_6069.2.1 j).trans (Int.ofNat_le.2 h_step_35026), aux_sym_9616.aux_sym_6069.2.2⟩,
    Matrix.one_mul (aux_sym_5088 γ * α) ▸ w.comp (aux_lem_14204 x1) fun a v => ⟨a, v, rfl⟩⟩
theorem aux_lem_16460 (aux_sym_2616 : aux_sym_10335) (aux_sym_10256 : F.aux_sym_3740) (m0 : aux_sym_67) (k : K) (aux_sym_1771 : aux_sym_9258) (aux_sym_2096 : auxDef_9101) (pc : aux_sym_5976) {𝒰 : Set _} {𝒰' : Set _} {c : ℕ}
    (pa : ∀ W ∈ 𝒰, ∀ W' ∈ 𝒰', ∃ c' ≤ c, aux_sym_4729.AuxNs301.auxDef_14013 S D' D'' W W' c') : ∃ h_step_15014 ≤ 4 * c, ∀ U y (α : aux_sym_3340 D D')
      (α' : aux_sym_3340 D D'') B e e' (ψ : aux_sym_2902.aux_sym_9930 D''.n D'.n ℂ), 2 ≤ B → D.aux_sym_5787 U y → AuxNs236 S U y 𝒰 α B → AuxNs236 S U y 𝒰' α' B →
      aux_sym_6941 D'.L (aux_sym_13 (aux_sym_251 D' (U.map α.mulVecLin))) e → aux_sym_6941 D''.L (aux_sym_13 (aux_sym_251 D'' (U.map α'.mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ aux_sym_13 U, ψ *ᵥ aux_sym_9701 α *ᵥ a = (e' * aux_sym_9701 α') *ᵥ a) → aux_sym_4528 (B ^ h_step_15014) ψ := by
  refine ⟨4 * c, le_rfl, fun U y α α' B e e' ψ b o ⟨i, W, w, x, m, k₁, t, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩
    ⟨i', W', w', x', m', k₂, _, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ h h' p1 p2 => ?_⟩
  obtain ⟨c', c1, pa⟩ := pa W w W' w'
  obtain ⟨β, d1, d2⟩ := aux_sym_6135.symm o i
  have d3 : ∀ a ∈ U, (α' * β) *ᵥ α.mulVecLin a = α' *ᵥ a := fun a u => by rw [← mulVec_mulVec, mulVecLin_apply, d1 a u]
  have aux_sym_5663 := d2.comp aux_sym_7089 (aux_lem_22471 fun a u => (d1 a u).symm ▸ u)
  haveI := a1.2.1
  haveI := aux_sym_8407.2.1
  obtain ⟨N, ⟨n1, j, aux_sym_6544⟩, aux_sym_1186⟩ := pa x m x' m' (k₁ ⊔ k₂) B _ _ t B (α' * β) e e' ψ (aux_lem_15314 a1 le_sup_left inferInstance)
    (aux_sym_7599 a2 le_sup_left le_rfl) (aux_lem_15314 aux_sym_8407 le_sup_right inferInstance) (aux_sym_7599 aux_sym_6691 le_sup_right le_rfl) aux_sym_6438 aux_sym_9087.aux_sym_3986.1 aux_sym_9087.aux_sym_3986.2
    ⟨⟨iff_of_complex_lem_116.2 h, iff_of_complex_lem_116.2 h'⟩, ⟨le_antisymm (aux_lem_22471 (aux_lem_22471 fun a u => ⟨a, u, (d3 a u).symm⟩)) (aux_lem_22471 fun a u =>
      ⟨_, ⟨a, u, rfl⟩, d3 a u⟩), fun a u => ⟨aux_lem_22471 (P := fun a => (α' * β) *ᵥ a = 0 → a = 0) (fun a u z => by
        rw [i' a u ((d3 a u).symm.trans z), map_zero]) a u, (aux_sym_5663.2 a u).1⟩⟩, p1, fun a u => (eq_of_complex_lem_866 (B := e' * aux_sym_9701 (α' * β))
          (aux_lem_22471 fun a u => by rw [← mulVec_mulVec, eq_of_matrix_lem_336, d3 a u, mulVecLin_apply, ← eq_of_matrix_lem_336, ← eq_of_matrix_lem_336, p2 _ (aux_lem_15541 u), mulVec_mulVec])
            a u).trans (mulVec_mulVec _ _ _).symm⟩ fun σ u u' _ => aux_lem_24179 aux_sym_2616 aux_sym_10256 m0 k aux_sym_1771 aux_sym_2096 pc ⟨aux_sym_6438.aux_sym_3986.1.1, aux_sym_5663⟩
  have := (IntermediateField.finrank_sup_le k₁ k₂).trans (Nat.mul_le_mul a3 aux_sym_5404)
  refine ⟨N, n1, (show N ≤ (finrank ℚ ↥(k₁ ⊔ k₂) + B + B + 2) ^ c' by exact_mod_cast aux_sym_1186).trans ((pow_le_pow (b := B ^ 4) ?_
    (Nat.one_le_pow _ _ (by omega)) c1).trans_eq (pow_mul _ _ _).symm), fun i l => by simpa using aux_sym_6544 i l⟩
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' b
  ring_nf at this ⊢
  omega
end aux_sym_6671.aux_sym_2639.R
namespace aux_sym_6671.aux_sym_2639.R
open Matrix Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.E aux_sym_6671.LT aux_sym_9078.aux_sym_3096
open aux_sym_10278 (aux_sym_9701)
theorem aux_le_lem_1624 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {m n : ℕ} {β : aux_sym_2902.aux_sym_9930 m n ℚ} (h : aux_sym_4729.AuxNs4330 aux_sym_6930 β) : ∃ B ≤ aux_sym_4729.A 1 aux_sym_6930, aux_sym_4528 B (aux_sym_9701 β) :=
  ⟨_, aux_sym_4729.AuxNs4961.aux_sym_3081 (j := 0) aux_sym_8675 le_rfl, _, aux_sym_6930.factorial_pos, le_rfl, fun i j =>
    (aux_sym_4729.K.AuxNs366.aux_sym_1298 aux_sym_6930 _ (aux_sym_4729.K.AuxNs6209.aux_sym_2284 (Rat.castHom ℂ) (h i j))).2.2.2.2.1⟩
theorem aux_le_lem_1277 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {D : AuxStruct54} (h : aux_sym_4729.AuxNs4961.aux_sym_1601 D aux_sym_6930) : ∃ B ≤ aux_sym_4729.A 6 aux_sym_6930, aux_sym_4528 B (aux_sym_9701 (aux_sym_9261 D.L ℚ)⁻¹) := by
  refine ⟨_, (one_mul _).trans_le (aux_sym_4729.AuxNs4961.det_le_lem_20 aux_sym_8675 h), (aux_lem_28457 ((aux_sym_9261 D.L ℤ).det.sign • (aux_sym_9261 D.L ℤ).adjugate)).aux_decl_448 (b := 1) (aux_sym_4729.AuxNs4961.det_lt_lem_2 D) ?_⟩
  have e : aux_sym_9261 D.L ℂ * ((aux_sym_9261 D.L ℤ).det.sign • (aux_sym_9261 D.L ℤ).adjugate).map Int.cast = ((aux_sym_9261 D.L ℤ).det.natAbs : ℂ) • 1 := by
    refine (Matrix.map_mul (L := aux_sym_9261 D.L ℤ) (f := Int.castRingHom ℂ)).symm.trans ?_
    rw [mul_smul_comm, mul_adjugate, smul_smul, Int.sign_mul_self_eq_natAbs]
    generalize (aux_sym_9261 D.L ℤ).det.natAbs = a
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [Nat.cast_one, one_smul, ← Matrix.mul_one (aux_sym_9701 _), ← mul_smul_comm, ← e, ← Matrix.mul_assoc, mul_eq_one_comm.1 (complex_eq_lem_42 D),
    Matrix.one_mul]
theorem _root_.aux_sym_4729.AuxNs301.aux_sym_27 (ty : finrankSubmoduleLinearMapDef_2) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_2616 : aux_sym_10335) (m0 : aux_sym_67) (k : K)
    (aux_sym_1771 : aux_sym_9258) (aux_sym_2096 : auxDef_9101) (pc : aux_sym_5976) (sp : auxDef_11408) (t1 : AuxNs475) (aux_sym_8421 : aux_sym_3388) (S : aux_sym_10109) : aux_sym_4729.AuxNs301.cardSumDef_15 S := fun D R₀ aux_sym_6930 ι _ E α β 𝒰 aux_sym_3389 lR ln lc a0 a2 => by
  have aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930 := aux_sym_3389.trans lR
  have := ln.trans lR; have := lc.trans lR
  have m : ∀ j, aux_sym_4729.A j R₀ ≤ aux_sym_4729.A j aux_sym_6930 := fun j => (ack_mono_right 6).iterate j lR
  have a1 := fun j => (a0 j).1.hom
  choose c₁ l1 aux_sym_10939 using fun j => finrank_eq_zero_lem_2 aux_sym_8675 ty lv aux_sym_10256 aux_sym_5655 aux_sym_6849 t1 aux_sym_8421 (a0 j).1 lR fun W w => ((a0 j).2.2 W w).1
  choose c₂ aux_sym_1247 u4 using fun p : ι × ι => aux_lem_16460 (D := D) aux_sym_2616 aux_sym_10256 m0 k aux_sym_1771 aux_sym_2096 pc fun W w => ((a0 p.1).2.2 W w).2 p.2
  choose c₃ aux_sym_2187 h_step_45198 using fun j => aux_le_lem_1624 aux_sym_3389 (a0 j).2.1
  choose c₄ aux_sym_3490 h_step_16111 using fun j => aux_le_lem_1277 aux_sym_3389 (a0 j).1.aux_sym_9322.1.sz
  obtain ⟨n, _, hn⟩ : ∃ n ≤ aux_sym_4729.A 65 aux_sym_6930, ∀ j j', c₁ j + c₂ (j, j') + c₃ j + c₄ j + (E j).n ≤ n := ⟨_, le_rfl, fun j j' => by
    have := l1 j; have := (aux_sym_1247 (j, j')).trans (aux_sym_4729.AuxNs4961.aux_sym_255 (j := 0) aux_sym_8675 (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)) le_rfl); have := (aux_sym_2187 j).trans (m _); have := (aux_sym_3490 j).trans (m _)
    have := (a0 j).1.aux_sym_9322.1.sz.1.trans lR
    exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675⟩
  obtain ⟨e, _, aux_sym_8407⟩ := aux_sym_4729.AuxNs301.aux_le_lem_9808 (f := fun Z => (Z ^ (n + 1)) ^ n + n) (b := aux_sym_4729.A 70 aux_sym_6930)
    (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply AuxNs3977.aux_sym_207.add | apply AuxNs3977.aux_sym_207.mul | apply AuxNs3977.aux_sym_207.pow) (by beta_reduce; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  obtain ⟨c, _, aux_sym_6691⟩ := aux_sym_4729.AuxNs301.aux_le_lem_9808 (f := fun Z => ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * Z ^ e * ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * 1) *
    (D.n * (2 * D.n) ^ 2) + 1) ^ D.n) (b := aux_sym_4729.A 85 aux_sym_6930)
    (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply AuxNs3977.aux_sym_207.add | apply AuxNs3977.aux_sym_207.mul | apply AuxNs3977.aux_sym_207.pow) (by beta_reduce; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  refine ⟨2 * (c * D.n), by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun y k η U i h ex => ?_⟩
  have aux_sym_9368 : (2 : ℝ) ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by have := h.1; positivity)
  obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ : ∃ Z : ℕ, finrank ℚ k + η + 2 ≤ Z ∧ 2 ≤ Z ∧ Z ≤ (finrank ℚ k + η + 2) ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans aux_sym_9368)
    exact ⟨_, Nat.le_ceil _, Nat.cast_le.1 (aux_sym_9368.trans (Nat.le_ceil _) :), by nlinarith⟩
  have z0 : 0 < Z := by omega
  have aux_sym_6281 : ∀ U, AuxNs5436 D U y → aux_sym_10920 D y U → ∃ N ≤ Z ^ c, D.AuxNs313 U N := fun U ex m => by
    choose γ g1 g2 using fun j => aux_sym_10939 j y k η U Z (Z ^ (n + 1)) i h ex aux_sym_7014 (Nat.pow_le_pow_right z0 (by have := hn j j; omega))
    have aux_sym_8244 : ∀ j, (¬ ∀ a ∈ U, (aux_sym_5088 (γ j) * α j) *ᵥ a = 0) → AuxNs236 S U y (𝒰 j) (aux_sym_5088 (γ j) * α j) (Z ^ (n + 1)) := fun j d =>
      g2 j ((aux_sym_8619 aux_sym_10256 aux_sym_5791 aux_sym_5655 sp (a1 j).1 m).resolve_right fun z => d fun a u => by rw [← mulVec_mulVec, z a u, mulVec_zero])
    have aux_sym_10718 : n ≤ Z ^ e := le_add_self.trans (aux_sym_8407 Z aux_sym_619)
    refine (aux_lem_23574 ex.1.1 (aux_lem_3347 ex.1.1 ((aux_sym_5655 D U y).2 ex.1).2.1.ge) (Nat.succ_pos _) fun P p => (card_of_complex_sum_lem aux_sym_5655 (n := n) (B := Z ^ e)
      (α := fun j => aux_sym_5088 (γ j) * α j) (β := fun j => β j * aux_sym_5088 (γ j)⁻¹) ex.1 (fun j => ⟨aux_lem_4254 (a1 j).1 ((lv _ 3).2 _
        (((lv _ 3).1 _).1 (g1 j)).1).2.2, ?_, (h_step_16111 j).le (by have := hn j j; omega)⟩) (fun j => le_add_self.trans (hn j j))
      (by positivity) (fun a u => by simpa only [← mulVec_mulVec, aux_lem_692] using a2 U y ex m a u) (fun j j' e e' ψ d d' f f' p1 p2 =>
        (u4 (j, j') U y _ _ _ e e' ψ (aux_sym_619.trans (Nat.le_self_pow n.succ_ne_zero Z)) ex.1.1 (aux_sym_8244 j d) (aux_sym_8244 j' d') f f' p1 p2).le
          ((Nat.pow_le_pow_right (by positivity) (by have := hn j j'; omega)).trans (le_self_add.trans (aux_sym_8407 Z aux_sym_619)))) p).le
        (Nat.le_succ _)).imp fun N u => ⟨u.1.trans (aux_sym_6691 Z aux_sym_619), u.2⟩
    rw [aux_eq_lem_11993, show aux_sym_9701 (aux_sym_5088 (γ j)⁻¹) = (γ j)⁻¹.1.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _]
    exact ((h_step_45198 j).mul (aux_lem_28457 _)).le (by have := hn j j; omega)
  obtain ⟨N, n1, aux_sym_6544⟩ : ∃ N ≤ (Z ^ c) ^ finrank ℚ U, D.AuxNs313 U N := by
    induction U using WellFoundedLT.induction with | _ U ih =>
    by_cases d : U = ⊥
    · exact ⟨1, Nat.one_le_pow _ _ (by positivity), one_pos, fun a => ⟨0, aux_lem_11929 ▸ zero_mem U, fun x u => by
        rw [show x = 0 from d.le u, mulVec_zero, dotProduct_zero]⟩⟩
    obtain ⟨V, V', v1, v2, v3, rfl, aux_sym_3314⟩ := split aux_sym_10256 aux_sym_5791 aux_sym_5655 ex.1 ex.2.1 d
    obtain ⟨N, n1, aux_sym_6544⟩ := aux_sym_6281 V (aux_lem_3925 ex v1.1.1 le_sup_left) v1
    obtain ⟨N', aux_sym_1186, aux_sym_9071⟩ := ih V' aux_sym_3314 (aux_lem_3925 ex v2 aux_sym_3314.le)
    exact ⟨N' * N, (Nat.mul_le_mul aux_sym_1186 n1).trans (Nat.pow_le_pow_right (i := _ + 1) (by positivity) (Submodule.finrank_lt_finrank_of_lt aux_sym_3314)),
      aux_lem_26717 (aux_lem_296 aux_sym_6544 aux_sym_9071.1) (mul_comm N N' ▸ aux_lem_296 aux_sym_9071 aux_sym_6544.1) ((aux_sym_5655 D V y).2 v1.1.1).2.1 v3⟩
  refine ⟨N, aux_sym_6544, le_trans ?_ ((pow_le_pow_left₀ Z.cast_nonneg aux_sym_2634 _).trans_eq (pow_mul _ _ _).symm)⟩
  exact_mod_cast n1.trans ((Nat.pow_le_pow_right (by positivity) (U.finrank_le.trans_eq (finrank_fin_fun ℚ))).trans_eq
    (pow_mul _ _ _).symm)
end aux_sym_6671.aux_sym_2639.R
