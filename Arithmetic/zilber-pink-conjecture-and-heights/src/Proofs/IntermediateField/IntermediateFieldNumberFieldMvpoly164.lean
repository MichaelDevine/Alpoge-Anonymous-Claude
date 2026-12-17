import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixMem3

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace AuxNs1671.aux_sym_6599
open MvPolynomial aux_sym_6671 AuxNs6218
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_9078.F (AuxNs39 mvpolyComplexCoeffDef_14)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht finrankLogDef_3 complexDef_221 AuxNs3849 aux_sym_7939 aux_sym_10014 eq_of_complex_lem_200 eq_of_ring_hom_complex_lem_67)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {κ κ' : Type}
def _root_.AuxNs5269.numberFieldFinrankDef_112 (aux_sym_6518 : ℕ) : Prop := ∀ g, AuxNs893.AuxNs873 aux_sym_6518 g fun M => ∀ r, ∃ c : ℕ, ∀ (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y, aux_sym_7939 M T k y →
  ∃ (𝔥 : aux_sym_9078.Lie (g + r)) (N : ℕ), aux_sym_2832.aux_sym_7570 𝔥 T ∧ 𝔥 ≤ aux_sym_10014 ⊥ T ∧ aux_sym_2832.aux_sym_1601 𝔥 N ∧ (N : ℝ) ≤ (finrank ℚ k + ht y + 2) ^ c
end AuxNs1671.aux_sym_6599
end
noncomputable section
namespace AuxNs1671.aux_sym_6599
open aux_sym_6671 AuxNs6218
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_9078.F (AuxNs39 mvpolyComplexCoeffDef_14 aux_sym_4243)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht finrankLogDef_3 complexDef_221 aux_sym_7418 aux_sym_7939 auxDef_11161 auxDef_12950 AuxNs104 aux_sym_8668 aux_sym_9820 eq_of_complex_lem_200 of_complex_lem_926 eq_of_ring_hom_complex_lem_67 aux_sym_6339 aux_sym_8026 aux_lem_16176 intermediate_field_number_field_of_complex_lem)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : aux_sym_2832.Sub r} {B : AuxNs6218 g}
variable (𝒟 : aux_sym_2832.AuxNs462 g r M 𝔲) (C : B.D.AuxNs171) (C' : B.E.AuxNs171)
variable {𝒟 C C'} {K : AuxStruct297} (a : AuxStruct182) (F : aux_sym_789 𝒟 C C' K) {x x' : B.P r}
include F
include a
omit a
omit F
set_option maxHeartbeats 400000 in
theorem _root_.AuxNs5269.aux_lem_3536 {aux_sym_6518 : ℕ} (lb : AuxNs5269.aux_sym_1288 aux_sym_6518) (a : AuxStruct182) (b : AuxStruct44) (aux_sym_6549 : AuxNs5269.auxDef_3423 aux_sym_6518) (lc : AuxNs5269.numberFieldFinrankDef_112 aux_sym_6518) (hb : AuxNs5269.numberFieldMvpolyFinrankDef_86 aux_sym_6518) (aux_sym_806 : complexDef_158) (aux_sym_1403 : AuxNs5269.auxDef_4306 aux_sym_6518) (h_step_52678 : AuxNs5269.auxDef_13669 aux_sym_6518) (aux_sym_7872 : AuxNs5269.finsetCardDef_58 aux_sym_6518) (S : aux_sym_10109)
    (mk : AuxNs5269.ringHomComplexDef_7 aux_sym_6518 S) (aux_sym_6591 : AuxNs5269.schemeDef_63 aux_sym_6518 S) (aux_sym_5138 : numberFieldDef_88 S) (aux_sym_10231 : numberFieldFinrankDef_115 S) (aux_sym_3105 : numberFieldFinrankDef_58 S) (aux_sym_822 : aux_sym_7375 S) : AuxNs5269.ringHomSubfieldComplexDef_4 aux_sym_6518 S := by
  classical
  intro g
  refine AuxNs893.AuxNs873.mono (AuxNs893.AuxNs873.aux_decl_400 (lb.good g) (AuxNs893.AuxNs873.aux_decl_400 (aux_sym_1403 g) (AuxNs893.AuxNs873.aux_decl_400 (h_step_52678 g) (AuxNs893.AuxNs873.aux_decl_400 (aux_sym_7872 g) (AuxNs893.AuxNs873.aux_decl_400 (hb g)
    (AuxNs893.AuxNs873.aux_decl_400 (aux_sym_6549 g) (AuxNs893.AuxNs873.aux_decl_400 (lc g) (AuxNs893.AuxNs873.aux_decl_400 (mk g) (aux_sym_6591 g))))))))) ?_
  rintro M M0 ⟨⟨c₀, 𝒯, hg⟩, aux_sym_1403, h_step_52678, aux_sym_7872, hb, aux_sym_6549, lc, mk, aux_sym_6591⟩ r 𝔲 𝒟 aux_sym_7414 B E V aux_sym_9634 hV
  have A := aux_sym_9078.aux_sym_6397.aux_lem_11536 a.G.f.fld_1436
  have hu : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲 := 𝒟.symm
  have bs := ((S.C B.D).base M M0 aux_sym_7414).1
  have hV' := aux_sym_2832.of_complex_lem_416 (Set.subset_univ _) hV
  obtain ⟨⟨_, aux_sym_5355⟩, -⟩ := aux_sym_1403 r 𝔲 𝒟 aux_sym_7414 B _ _ _ bs
  obtain ⟨ζ, h_step_46274, aux_sym_6591⟩ := aux_sym_6591 r 𝔲 𝒟 aux_sym_7414 B
  obtain ⟨ζ', h_step_4048, mk⟩ := mk r 𝔲 𝒟 aux_sym_7414 B
  have aux_sym_7320 := (a.G.f.fld_2746 _ _ _ _ _ _ _ _ _ aux_sym_5355 aux_sym_6591).2.2
  replace h_step_52678 := h_step_52678 r 𝔲 𝒟 aux_sym_7414 B _ _ _ bs V hV'
  obtain ⟨K, _, aux_sym_4099, h_step_53987, F⟩ : ∃ (K : AuxStruct297) (_ : NumberField K), (∀ ⦃t⦄, t ∈ E → t ∈ K) ∧ ζ ∈ K ∧ aux_sym_789 𝒟 (S.C B.D) (S.C B.E) K := by
    let E₀ : AuxStruct297 := E.toIntermediateField fun q => SubfieldClass.ratCast_mem E q
    have aux_sym_7388 : NumberField E := ⟨⟩
    have : NumberField E₀ := aux_sym_7388
    have m := aux_lem_16176 E₀ ![aux_sym_9820 M, ζ, ζ', (S.C B.D).ζ 3, (S.C B.D).ζ M, (S.C B.E).ζ 3]
    exact ⟨_, intermediate_field_number_field_of_complex_lem E₀ fun i => by
      fin_cases i
      exacts [aux_sym_2832.aux_sym_7288.aux_lem_28877 M0, h_step_46274, h_step_4048, ((S.C B.D).base 3 three_pos dvd_rfl).2, ((S.C B.D).base M M0 aux_sym_7414).2,
        ((S.C B.E).base 3 three_pos dvd_rfl).2], le_sup_left (a := E₀), m 1, M0, aux_sym_7414, hg.aux_sym_7594, m 0, m 3, m 4, m 5,
      fun σ s x x' c => (mk σ (s _ (m 2)) x c.1).2 x' c⟩
  obtain ⟨n, hn⟩ := aux_sym_2832.aux_sym_7288.aux_lem_5195 a.G a.l a.b hg 𝒟
  obtain ⟨c1, aux_sym_6549⟩ := aux_sym_6549 r
  obtain ⟨c2, aux_sym_5138⟩ := aux_sym_5138 B.D
  obtain ⟨aux_sym_10146, aux_sym_3105⟩ := aux_sym_3105 B.E
  obtain ⟨c, l1, aux_sym_1247, aux_sym_2187⟩ : ∃ c, c1 ≤ c ∧ c2 ≤ c ∧ aux_sym_10146 ≤ c := ⟨c1 + c2 + aux_sym_10146, by omega⟩
  obtain ⟨aux_sym_6769, lc⟩ := lc r
  obtain ⟨aux_sym_6010, aux_sym_10231⟩ := aux_sym_10231 B.D
  obtain ⟨aux_sym_9065, aux_sym_1420, h_step_43083, aux_sym_806⟩ := aux_sym_806 _ (S.C B.D) M M0 aux_sym_7414
  obtain ⟨C, aux_sym_7872⟩ := aux_sym_7872 r 𝔲 𝒟 aux_sym_7414 B _ _ _ bs V ((2 * (c + 1) : ℕ) : ℝ)⁻¹ hV' (by positivity)
  obtain ⟨μ, _, α, 𝒢, g1, g2⟩ := aux_sym_347 (K := K) (aux_sym_2832.of_complex_lem_416 aux_sym_4099 hV)
  obtain ⟨aux_sym_8136, hb⟩ := hb r 𝔲 𝒟 _ 𝒢 g1
  obtain ⟨aux_sym_10316, aux_sym_6495⟩ := aux_sym_2832.aux_sym_7288.AuxNs444.aux_sym_8326 a.G.f.fld_1436 K
  obtain ⟨N, aux_sym_3759, aux_sym_4763⟩ := aux_sym_2832.aux_sym_7288.AuxNs444.aux_sym_4763 K
  obtain ⟨aux_sym_8599, aux_sym_4936, aux_sym_822⟩ := number_field_finrank_le_lem_20 (B := B) (M := M) a b aux_sym_822 hu
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 1 + |aux_sym_8136| + |aux_sym_6010| + |aux_sym_9065| + n ^ 3 * (1 + 4 * |C|) + n := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 14 * P ^ 4 := ⟨_, rfl⟩
  have aux_sym_7296 : 2 ≤ β := by
    linarith [one_le_pow₀ (show 1 ≤ P by rw [hP]; simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (n := 4)]
  have aux_sym_2105 : 2 ≤ (β * 2 ^ 0) ^ 2 := by nlinarith
  obtain ⟨aux_sym_10649, h_step_34310⟩ := aux_sym_6549 _ aux_sym_2105
  have aux_sym_9989 := Real.log_natCast_nonneg N
  have lL := Real.log_natCast_nonneg aux_sym_1420
  have α0 := aux_sym_6339 α
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (4 * β ^ 2 + 1) ^ c := ⟨_, rfl⟩
  have aux_sym_5737 : 0 ≤ W := by rw [hW]; positivity
  refine ⟨⌈((n + 14 * P ^ 4 * (|aux_sym_10316| + Real.log N + n ^ 3 * (Real.log aux_sym_1420 + W) + (n + 1) * W + 1 + ht α + |aux_sym_9065|) + 2) *
    finrank ℚ K ^ (2 * c + 2)) ^ aux_sym_6769⌉₊ + aux_sym_8599 * finrank ℚ K ^ aux_sym_4936 + (aux_sym_10649 + ⌈((β * 2 ^ 0) ^ 2) ^ c2⌉₊), (2 * c + 2) * aux_sym_6769 + aux_sym_4936,
    fun d p hp dl aux_sym_9867 => or_iff_not_imp_right.2 fun h_step_14895 => ?_⟩
  have pm : p ∈ B.X r := by obtain ⟨_, -, rfl⟩ := hV; exact hp.1
  obtain ⟨T, aux_sym_6157, nm, hn⟩ := hn p.1 pm.1
  obtain ⟨x, rfl, ex⟩ : ∃ x : B.P r, x.1 = T ∧ x.2 = p.2 := ⟨(T, p.2), rfl, rfl⟩
  have aux_sym_8863 : x ∈ B.X r := ⟨aux_sym_6157.1, ex ▸ pm.2⟩
  have aux_sym_8801 : ∀ {κ : Type} (v : κ → ℂ), aux_sym_5591 v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have aux_sym_5665 : aux_sym_5591 (aux_sym_2838 𝒟.θ ((S.C B.D).θ M) p) (aux_sym_2838 𝒟.θ ((S.C B.D).θ M) x) :=
    aux_lem_12394 ((𝒟.sep _ pm.1 _ aux_sym_6157.1).2 (aux_sym_2832.aux_mem_lem_2483 _ aux_sym_6157)) (ex ▸ aux_sym_8801 _)
  obtain ⟨aux_sym_6776, aux_sym_3524⟩ := (((aux_sym_7320 (RingEquiv.refl ℂ) rfl).2 p x ⟨pm, aux_sym_8863, aux_sym_5665⟩).2 E fun _ _ => rfl).2 V hV
  obtain ⟨d1, k, _, hk, aux_sym_6987⟩ := aux_sym_2832.aux_sym_7288.aux_sym_2988 A E K aux_sym_4099 dl (eq_of_complex_lem_200 aux_sym_5665)
  have aux_sym_5781 : K ≤ k := hk ▸ le_sup_left
  obtain ⟨m1, aux_sym_1112⟩ := F.aux_sym_208 a aux_sym_8863 aux_sym_5781 fun i => hk ▸ aux_lem_16176 K _ i
  obtain ⟨h_step_51675, aux_sym_5835⟩ := hn k (aux_sym_5781 F.z) m1
  have h_step_14608 : ∀ (σ : ℂ ≃+* ℂ) x', (∀ t ∈ K, σ t = t) → AuxNs39 (B.X r) (aux_sym_2838 𝒟.θ ((S.C B.D).θ M)) σ x x' →
      ¬ auxDef_12950 𝔲 aux_sym_10649 x'.1 ∧ ¬ H.aux_sym_270 B.D x'.2 (((β * 2 ^ 0) ^ 2) ^ c2) := fun σ x' s aux_sym_4629 => not_or.1 fun u => by
    refine h_step_14895 ⟨σ, x', fun t m => s t (aux_sym_4099 m), ⟨pm, aux_sym_4629.2.1, of_complex_lem_926 (fun z => aux_sym_5355.ne p pm (funext fun i => by
      simpa using congrFun z i)) (by rw [eq_of_ring_hom_complex_lem_67 aux_sym_4629, eq_of_complex_lem_200 aux_sym_5665]; ext i; simp [aux_sym_638])⟩, u.imp
      (fun ⟨𝔫, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ => ⟨𝔫, n1, aux_sym_6544, aux_sym_1186, aux_sym_2832.aux_lem_21235 aux_sym_9071 (le_add_left le_self_add)⟩) fun ⟨U, Y, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ =>
        ⟨U, Y, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_add_left le_add_self)))⟩⟩
  obtain ⟨aux_sym_7974, aux_sym_1793⟩ := h_step_14608 (RingEquiv.refl ℂ) x (fun _ _ => rfl) ⟨aux_sym_8863, aux_sym_8863, aux_sym_8801 _⟩
  clear h_step_14895
  replace h_step_51675 : ∀ i, IsAlgebraic ℚ (aux_sym_4369 𝒟 (S.C B.D) (S.C B.E) x i) := Sum.rec h_step_51675 fun i =>
    IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, aux_sym_1112 i⟩ : k))
  obtain ⟨k₁, _, h_step_55162, h_step_18492, aux_sym_5835, h_step_5384⟩ : ∃ (k₁ : AuxStruct297) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, aux_sym_4369 𝒟 (S.C B.D) (S.C B.E) x i ∈ k₁) ∧
      (aux_sym_8668 k (aux_sym_4369 𝒟 (S.C B.D) (S.C B.E) x)).ncard ≤ n ∧ finrank ℚ k₁ ≤ n * finrank ℚ k := by
    have := intermediate_field_number_field_of_complex_lem k h_step_51675
    have u : (aux_sym_8668 k (aux_sym_4369 𝒟 (S.C B.D) (S.C B.E) x)).ncard ≤ n := (Set.ncard_le_ncard_of_injOn (· ∘ Sum.inl)
      (by rintro _ ⟨σ, s, rfl⟩; exact ⟨σ, s, rfl⟩) (by
        rintro _ ⟨σ, s, rfl⟩ _ ⟨σ', s', rfl⟩ e
        exact funext (Sum.rec (congrFun e) fun i => (s _ (aux_sym_1112 i)).trans (s' _ (aux_sym_1112 i)).symm))
      (aux_sym_2832.aux_sym_7288.finrank_le_of_number_field_complex_lem k _ fun i => aux_lem_16176 k (aux_sym_4369 𝒟 (S.C B.D) (S.C B.E) x) (Sum.inl i)).1).trans aux_sym_5835
    exact ⟨_, this, le_sup_left, aux_lem_16176 k _, u, aux_sym_2832.aux_sym_7288.aux_lem_17749 A k h_step_51675 u⟩
  obtain ⟨y, aux_sym_8060⟩ : ∃ y, aux_sym_7939 M x.1 k₁ y := ⟨_, (F.aux_sym_8060 aux_sym_8863 (aux_sym_5781.trans h_step_55162) h_step_18492).1⟩
  obtain ⟨ω, hω⟩ : ∃ ω : _ → k, ∀ i, (ω i : ℂ) = aux_sym_638 ((S.C B.D).θ M x.2) i := ⟨fun i => ⟨_, aux_sym_1112 (.inr (.inl i))⟩, fun _ => rfl⟩
  obtain ⟨⟨z, aux_sym_874, aux_sym_755⟩, lv⟩ := aux_sym_806 _ aux_sym_8863.2 k ω (aux_sym_5781 F.aux_sym_2634) (aux_sym_5781 F.aux_sym_10683) hω
  obtain ⟨h_step_48474, h_step_24269⟩ := aux_sym_2832.aux_sym_7288.finrank_le_of_number_field_complex_lem K k fun i => aux_sym_1112 (.inl i)
  obtain ⟨𝒮, h_step_2388, cS⟩ : ∃ 𝒮 : Finset _, ↑𝒮 = aux_sym_8668 K (aux_sym_638 (aux_sym_2838 𝒟.θ ((S.C B.D).θ M) x)) \ {aux_sym_638 (aux_sym_2838 𝒟.θ ((S.C B.D).θ M) x)} ∧
      𝒮.card ≤ finrank ℚ k := ⟨h_step_48474.diff.toFinset, Set.Finite.coe_toFinset _, by
    rw [← Set.ncard_eq_toFinset_card _ h_step_48474.diff]; exact (Set.ncard_le_ncard Set.diff_subset h_step_48474).trans h_step_24269⟩
  have h_step_52365 : 1 ≤ finrank ℚ k := Module.finrank_pos
  obtain ⟨I, aux_sym_8671, aux_sym_10340⟩ : ∃ I : ℕ, (finrank ℚ k : ℝ) ≤ 2 ^ I ∧ (2 : ℝ) ^ I ≤ 2 * finrank ℚ k := ⟨Nat.log 2 (finrank ℚ k) + 1,
    by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le,
    by rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  obtain ⟨j, hj, sj⟩ := aux_sym_2832.aux_sym_7288.aux_sym_5878 𝒮 (fun i aux_sym_444 => ∃ x', (∃ σ : ℂ ≃+* ℂ, (∀ t ∈ K, σ t = t) ∧
      AuxNs39 (B.X r) (aux_sym_2838 𝒟.θ ((S.C B.D).θ M)) σ x x') ∧ aux_sym_638 (aux_sym_2838 𝒟.θ ((S.C B.D).θ M) x') = aux_sym_444 ∧
      auxDef_11161 𝔲 (((β * 2 ^ i) ^ 2) ^ c) x.1 x'.1 ∧ aux_sym_2733 B.E (((β * 2 ^ i) ^ 2) ^ c) (B.aux_decl_311 x') (B.aux_decl_311 x)) |C| β I (by linarith)
    (abs_nonneg C) (fun i s _ hS => by
      have aux_sym_5471 : 2 ≤ β * 2 ^ i := aux_sym_7296.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
      refine aux_sym_3750 aux_sym_5471 (fun f => aux_sym_7872 x aux_sym_8863 (aux_sym_9078.F.dim (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ ((S.C B.D).θ M))) (aux_sym_251 M 𝔲 x)) _ f
        (one_le_pow₀ (one_le_pow₀ (one_le_two.trans aux_sym_5471)))) s fun t ht => ?_
      obtain ⟨x', ⟨σ, hσ, aux_sym_4629⟩, e, nb⟩ := hS t ht
      obtain ⟨e', aux_sym_10075⟩ := (aux_sym_7320 σ (hσ _ h_step_53987)).2 x _ aux_sym_4629
      obtain ⟨v, j⟩ := (aux_sym_10075 E fun t m => hσ t (aux_sym_4099 m)).2 V hV
      exact ⟨x', ⟨v.1 (aux_sym_6776.1 hp), e', nb⟩, fun u => aux_sym_9867 (aux_sym_3524 (j u)), e⟩)
    ((Nat.cast_le.2 cS).trans (aux_sym_8671.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have aux_sym_3129 := aux_sym_6339 y
  have z0 := aux_sym_6339 z
  have aux_sym_8942 : 0 ≤ finrankLogDef_3 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (finrank ℚ k : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have aux_sym_3415 : 0 ≤ Y := by rw [hY]; positivity
  have le : ∀ i ≤ I, ∀ c' ≤ c, ∀ u s : ℝ, u ≤ ht y + ht z + finrankLogDef_3 k → 0 ≤ s → s ≤ finrank ℚ k ^ 2 → u / (β * 2 ^ i) ^ 2 +
      ((β * 2 ^ i) ^ 2 + s) ^ c' ≤ (ht y + ht z + finrankLogDef_3 k) * (1 / (β * 2 ^ i) ^ 2) + Y := fun i u c' v w s aux_sym_3055 aux_sym_2416 aux_sym_9490 => by
    rw [mul_one_div, hY, hW]
    exact add_le_add (div_le_div_of_nonneg_right aux_sym_3055 (sq_nonneg _)) ((aux_sym_43 aux_sym_7296 aux_sym_10340 u v).2.2.2 s aux_sym_2416 aux_sym_9490)
  have aux_sym_7842 := fun i u c' v w aux_sym_3055 => le i u c' v w 0 aux_sym_3055 le_rfl (sq_nonneg _)
  simp only [add_zero] at aux_sym_7842
  have e1 := aux_sym_6495 _ _ k 𝒮 (fun t => Real.log N + n ^ 3 * ((ht y + ht z + finrankLogDef_3 k) * (1 / (β * 2 ^ j t) ^ 2) + (Real.log aux_sym_1420 + Y)))
    hk h_step_2388 fun aux_sym_444 h' k' _ aux_sym_2730 h_step_38658 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := h_step_2388.le h'
      obtain ⟨aux_sym_7167, aux_sym_4350⟩ := hj fun i => σ₀ (aux_sym_638 (aux_sym_2838 𝒟.θ ((S.C B.D).θ M) x) i)
      refine aux_sym_2832.aux_sym_7288.log_of_intermediate_field_number_field_lem A a.wt K k k' hk aux_sym_3759 aux_sym_4763 h_step_51675 aux_sym_5835 s0 aux_sym_2730 h_step_38658 (by positivity) fun σ s1 s2 k₃ _ h_step_8740 aux_sym_9946 aux_sym_3185 => ?_
      generalize j _ = i at aux_sym_7167 aux_sym_4350 ⊢
      obtain ⟨x', aux_sym_4629, e⟩ := F.aux_sym_4629 a s1 aux_sym_8863
      have e' := (eq_of_ring_hom_complex_lem_67 aux_sym_4629).trans (funext s2)
      obtain ⟨p1, aux_sym_1323⟩ := F.aux_sym_8060 aux_sym_8863 (aux_sym_5781.trans h_step_8740) aux_sym_9946
      obtain ⟨p2, aux_sym_1492⟩ := F.aux_sym_8060 aux_sym_4629.2.1 (aux_sym_5781.trans h_step_8740) (e ▸ aux_sym_3185)
      have hy := (aux_sym_8026 a.h0 fun i => (p1.2.2 i).trans (aux_sym_8060.2.2 i).symm).trans_le (show ht y ≤ ht y + ht z + finrankLogDef_3 k by linarith)
      have hz := (aux_sym_8026 a.h0 fun i => (aux_sym_1323.2 i).trans (aux_sym_874.2 i).symm).trans_le (show ht z ≤ ht y + ht z + finrankLogDef_3 k by linarith)
      have A2 := (aux_sym_43 aux_sym_7296 aux_sym_10340 aux_sym_7167 l1).2.1.trans' aux_sym_7296
      rw [← e]
      rcases aux_sym_4350 with rfl | aux_sym_8639
      · by_cases o : x'.1 ∈ aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) x.1)
        · refine aux_sym_2832.aux_sym_7288.aux_sym_7418.mono (aux_lem_30394 a.wt h_step_43083 ((aux_sym_5138 _ aux_sym_2105 _ _ k₃ _ aux_sym_1323 aux_sym_1492.1).resolve_left aux_sym_1793) ?_) (fun _ u => u) ?_
          · exact fun O v m => or_iff_not_imp_left.2 fun nb => ⟨of_complex_lem_447 m (.inr ∘ .inr ∘ .inr ∘ .inl), fun u =>
              F.aux_sym_3399 aux_sym_8863 aux_sym_4629.2.1 (e'.trans_ne ne) o ((lv _ aux_sym_4629.2.1.2 O v (of_complex_lem_447 m (.inr ∘ .inr ∘ .inl))).2 nb u)⟩
          linarith [aux_sym_7842 0 aux_sym_7167 _ aux_sym_1247 _ hz]
        · exact ((h_step_34310 𝔲 _ _ k₃ _ _ hu p1 p2).2.resolve_right (h_step_14608 _ _ s1 aux_sym_4629).1).mono (fun O m => ⟨of_complex_lem_447 m .inl, trivial, .inl o⟩)
            (by linarith [aux_sym_7842 0 aux_sym_7167 _ l1 _ hy])
      obtain ⟨_, aux_sym_4077⟩ := aux_sym_6549 _ A2
      rcases (aux_sym_4077 𝔲 _ _ k₃ _ _ hu p1 p2).1 with w | ⟨𝔮, N₁, aux_sym_3055, w⟩
      · exact w.mono (fun O m => ⟨of_complex_lem_447 m .inl, trivial⟩) (by linarith [aux_sym_7842 i aux_sym_7167 _ l1 _ hy])
      obtain ⟨k₀, _, _, f1, f2, aux_sym_2616, aux_sym_9157⟩ := number_field_finrank_le_of_intermediate_field_lem_2 σ hk (k₃ := k₃) (fun t u => (s1 t u).symm ▸ h_step_8740 (aux_sym_5781 u)) fun i => aux_sym_3185 (.inr (.inl i))
      rcases aux_sym_3105 _ A2 _ _ k₀ (k ⊔ k₀) ⟨aux_sym_1943 aux_sym_4629.2.1, inferInstance, s1 _ F.h_step_6189 ▸ aux_sym_2616 _ (aux_sym_5781 F.h_step_6189), fun s t => Set.mem_of_eq_of_mem
        (congrFun (F.aux_sym_9789 s1 aux_sym_4629) (s, t)) (aux_sym_2616 _ (aux_sym_1112 (.inr (.inr (.inr (s, t))))))⟩ le_sup_right ⟨aux_sym_1943 aux_sym_8863, inferInstance,
          le_sup_left (a := k) (aux_sym_5781 F.h_step_6189), fun s t => le_sup_left (a := k) (aux_sym_1112 (.inr (.inr (.inr (s, t)))))⟩ with ⟨U, N₂, v⟩ | v
      · exact (aux_sym_8639 ⟨x', ⟨σ, s1, aux_sym_4629⟩, e', ⟨𝔮, N₁, aux_sym_3055.trans (aux_sym_43 aux_sym_7296 aux_sym_10340 aux_sym_7167 l1).2.2.1, w⟩, U, N₂, v.1, v.2.1, v.2.2.1,
          v.2.2.2.1.trans (aux_sym_43 aux_sym_7296 aux_sym_10340 aux_sym_7167 aux_sym_2187).2.2.1, v.2.2.2.2⟩).elim
      · exact (((a.wt _).2.2.2 k₃ _ _ 1 (sup_le h_step_8740 aux_sym_9157)).1 v).mono (fun O m => of_complex_lem_36 (of_complex_lem_447 m (.inr ∘ .inr ∘ .inr ∘ .inr)))
          (by linarith [le i aux_sym_7167 _ aux_sym_2187 (finrankLogDef_3 k₀) _ (by linarith) (Nat.cast_nonneg _) f2])
  have aux_sym_4613 : ∀ c' ≤ c, ∀ u ≤ ht y + ht z + finrankLogDef_3 k, u / (β * 2 ^ 0) ^ 2 + ((β * 2 ^ 0) ^ 2) ^ c' ≤ (ht y + ht z + finrankLogDef_3 k) / β + Y :=
    fun c' v u w => (aux_sym_7842 0 (Nat.zero_le _) c' v u w).trans (add_le_add (by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by linarith) (by linarith) (aux_sym_43 aux_sym_7296 aux_sym_10340 (Nat.zero_le _) v).2.1) le_rfl)
  have e2 := aux_sym_10231 _ k z _ aux_sym_874 (((aux_sym_5138 _ aux_sym_2105 _ _ k z aux_sym_874 aux_sym_874.1).resolve_left aux_sym_1793).mono (fun _ => .inl) (aux_sym_4613 _ aux_sym_1247 _ (by linarith)))
  have aux_sym_7858 := hb k k₁ (Sum.elim (fun i => ⟨_, aux_sym_5781 (α i).2⟩) ω) {T | (T, x.2) ∈ V} ((g2 _ aux_sym_8863.2 (bs.model.ne _ aux_sym_8863.2)).trans (by
      rw [show Sum.elim (fun i => (α i : ℂ)) (aux_sym_638 ((S.C B.D).θ M x.2)) = fun i => ((Sum.elim (fun i => ⟨_, aux_sym_5781 (α i).2⟩) ω : _ → k) i : ℂ)
        from funext (Sum.rec (fun _ => rfl) fun i => (hω i).symm)])) x.1 (aux_sym_6776.1 hp) y _ (aux_sym_5781 F.z) m1 aux_sym_8060 nm
    (h_step_52678 x (aux_sym_6776.1 hp) fun u => aux_sym_9867 (aux_sym_3524 u)) (((a.wt k).2.2.2 k₁ _ _ n h_step_55162).2 h_step_5384 (((h_step_34310 𝔲 _ _ k₁ y y hu aux_sym_8060 aux_sym_8060).2.resolve_right aux_sym_7974).mono
      (fun O u => ⟨⟨RingEquiv.refl ℂ, fun t _ _ => by simp, rfl⟩, trivial, .inr u⟩) (aux_sym_4613 _ l1 _ (by linarith))))
  rw [show ht (Sum.elim (fun i => ⟨_, aux_sym_5781 (α i).2⟩) ω : _ → k) = ht α + ht ω by
    rw [← aux_sym_8026 a.h0 (y := α) (y' := fun i => (⟨_, aux_sym_5781 (α i).2⟩ : k)) fun _ => rfl]
    simp only [ht, Fintype.sum_sum_type, add_div, Sum.elim_inl, Sum.elim_inr]] at aux_sym_7858
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add (𝒮.card : ℝ)] at e1
  have aux_sym_2499 : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 h_step_52365
  have aux_sym_6595 := aux_sym_373 (Z := (finrank ℚ k : ℝ) ^ (2 * c + 2)) (W := W) aux_sym_3129 z0 (aux_sym_6339 ω) aux_sym_8942 (Nat.cast_nonneg n) aux_sym_2499 aux_sym_9989 lL α0 aux_sym_3415
    (Nat.cast_le.2 cS) (pow_le_pow_right₀ aux_sym_2499 le_add_self) (by
      rw [hY, mul_left_comm, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_2499 (by omega)) aux_sym_5737) hP (sj.trans_eq (by rw [hβ])) e1 (hβ ▸ e2) aux_sym_755 (hβ ▸ aux_sym_7858)
  obtain ⟨𝔥, N', s1, s2, aux_sym_7098, aux_sym_9858⟩ := lc _ k₁ y aux_sym_8060
  refine aux_sym_822 p x.1 𝔥 N' k pm aux_sym_6157 s1 s2 aux_sym_7098 (fun i => ex ▸ aux_sym_1112 (.inr (.inr (.inr i)))) _ (aux_le_lem_10215 d1 (by positivity) aux_sym_6987 (aux_sym_9858.trans
    (pow_le_pow_left₀ (by positivity) (le_trans ?_ aux_sym_6595) _)))
  have : (finrank ℚ k₁ : ℝ) ≤ n * finrank ℚ k := by exact_mod_cast h_step_5384
  linarith
end AuxNs1671.aux_sym_6599
end
