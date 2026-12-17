module
public import Proofs.NumberField.NumberFieldMvpolyMatrix82
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation29
public import Proofs.NumberField.NumberFieldDerivationMvpoly30
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLe3
public import Proofs.Matrix.MatrixDetSubmoduleNeZero10
import Proofs.MvPolynomial.MvpolyMatrixDetEq37
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq42
import Proofs.Norm.NormMod3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037 IntermediateFieldMvpolyNs6

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem mvpoly_alg_hom_ne_zero_of_number_field_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_53332 : AuxNs32.AuxNs263 G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {deg : ι → ℕ} (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : AuxNs2798 ρ)
    (h_step_15124 : AuxNs4373 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ}
    (hs : (aux_sym_9076 θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (aux_sym_2965 : aeval z (aux_sym_9076 θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (aux_sym_5538 : AuxNs6080 G θ ρ μ qs e z o B m₀)
    (aux_sym_5102 : Field.finsetDef_420 G) :
    ∃ (N : ℕ) (𝒢 : Finset aux_sym_5538.Z.K) (S : Finset k) (R : ℕ), 0 < N ∧ N ≤ G^[8] aux_sym_5538.m ∧
      R ≤ G^[11] aux_sym_5538.m ∧ S.card ≤ G^[11] aux_sym_5538.m ∧
      (∀ c ∈ S, ∃ p : MvPolynomial Unit ℤ,
        p ≠ 0 ∧ aux_sym_388 (G^[11] aux_sym_5538.m) p ∧ aeval (fun _ => c) p = 0) ∧
      Field.AuxNs1384 (G^[11] aux_sym_5538.m) (fun t : aux_sym_5538.T => aux_sym_5538.w t) 𝒢 ∧
      ∀ φ : aux_sym_5167.V.AuxStruct13 aux_sym_5538.Z.K F, aux_sym_5538.Z.AuxNs5610 𝒢 z φ →
      (∀ i, aux_sym_5538.w i ∈ φ.A ∧ φ.val (aux_sym_5538.w i) = mvpolyAlgHomOptionDef θ qs e z o i) →
        (fun I => φ.val (aux_sym_5538.Z.aux_sym_14 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) I)) ≠ 0 ∧
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          (e : ℝ) * Real.log (⨆ l, v (z l / z o)) +
              N * Real.log (⨆ I, v (φ.val (aux_sym_5538.Z.aux_sym_14 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) I))) -
              Real.log (v (aeval (fun l => z l / z o) (aux_sym_9076 θ qs))) ≤
            N * Real.log (numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ v b) +
              Real.log ((if IsNonarchimedean v then 1 else (R : ℝ)) *
                max 1 (⨆ c : S, v (algebraMap k F c))) := by
  have hgm : g < aux_sym_5538.m := (hG.aux_sym_117 g).trans_le (hm₀.trans aux_sym_5538.aux_sym_4744)
  have hr : r + 1 ≤ aux_sym_5538.m := h_step_15124.aux_le_lem_9187.trans hgm.le
  have h_step_39204 : ω.g ≤ aux_sym_5538.m := h_step_15124.aux_lem_3013.trans hgm.le
  have hθ := h_step_15124.aux_sym_5582
  have hc := h_step_15124.aux_eq_lem_12386
  have hg : g ≤ G aux_sym_5538.m := hgm.le.trans (hG.aux_sym_117 _).le
  set t := aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs) with ht
  set W := numberFieldMvpolyDef_13 aux_sym_5538.Z ω with hW
  set N := G^[6] aux_sym_5538.m with hN
  obtain ⟨I₀, hI₀⟩ : ∃ I, aux_sym_5538.Z.aux_sym_14 W I ≠ 0 :=
    aux_ne_zero_lem_465 W (aux_lem_22285 k r ι ρ deg hρ ω aux_sym_5538.Z aux_sym_5538.eqns).2.1
  have h_step_19501 : ∀ (b : Fin (r + 1)) I, aux_sym_5538.Z.aux_sym_14 W I ∈ aux_sym_5538.Z.finsetDef_178 W t e b := fun b I =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  let quot : B → aux_sym_5538.Z.K → (Fin aux_sym_5538.Z.n → Fin ω.g) → aux_sym_5538.Z.K := fun b f₀ I =>
    (aux_sym_5538.Z.aux_sym_14 W I / f₀) ^ N / aux_sym_5538.w (aux_sym_4987.aux_decl_265 b)
  have hquot : ∀ (b : B) (f₀ : aux_sym_5538.Z.finsetDef_178 W t e b) (I : Fin aux_sym_5538.Z.n → Fin ω.g),
      ∃ S : Finset aux_sym_5538.Z.K, f₀.1 ≠ 0 →
      Field.AuxNs1384 (G^[8] aux_sym_5538.m) aux_sym_5538.auxDef_4941.y S ∧ (∀ a ∈ S, a ∈ gen aux_sym_5538.auxDef_5128) ∧
      ∀ (F' : Type) [Field F'] (p : aux_sym_5167.V.AuxStruct13 aux_sym_5538.Z.K F'), (∀ a ∈ S, a ∈ p.A) →
        (∀ i, aux_sym_5538.aevalDef_20 ω b f₀.1 i ∈ p.A) → quot b f₀.1 I ∈ p.A →
        ∀ (w : AbsoluteValue F' ℝ) (μ' : ℝ), 1 ≤ μ' → (∀ a ∈ S, w (p.val a) ≤ μ') →
        (∀ i, w (p.val (aux_sym_5538.aevalDef_20 ω b f₀.1 i)) ≤ 1) →
        w (p.val (quot b f₀.1 I)) ≤ G^[8] aux_sym_5538.m * μ' ∧
          (IsNonarchimedean w → w (p.val (quot b f₀.1 I)) ≤ μ') := by
    intro b f₀ I
    by_cases h0 : f₀.1 = 0
    · exact ⟨∅, fun h => absurd h0 h⟩
    · have h_step_28065 : G^[5] aux_sym_5538.m ≤ G^[7] aux_sym_5538.m := hG.aux_sym_3857 (by norm_num) le_rfl
      obtain ⟨S, hS⟩ := aux_sym_5102 aux_sym_5538.auxDef_4941 (G^[7] aux_sym_5538.m) Unit _ aux_sym_5538.auxDef_5128 (aux_sym_5538.aevalDef_20 ω b f₀.1)
        (quot b f₀.1 I) (aux_lem_9547 h_step_28065 (aux_sym_5538.aux_lem_31267 hG hr))
        (aux_lem_9547 h_step_28065 (aux_sym_5538.card_aeval_le_lem hG h_step_53332 hr hg h_step_39204 hc hs aux_sym_2965 hB b f₀.2 h0).1)
        (aux_sym_5538.of_aeval_lem_3 hG h_step_53332 hr hg hc hs aux_sym_2965 hB b f₀.2 h0 I)
        (aux_sym_5538.of_intermediate_field_aeval_lem hG h_step_53332 hr hθ hρ hg h_step_39204 hc hs aux_sym_2965 hB b f₀.2 h0 I)
      exact ⟨S, fun _ => hS⟩
  choose aux_sym_3465 h_step_558 using hquot
  have aux_sym_3375 : ∀ a : aux_sym_5538.Z.K, ∃ c : k, a ∈ gen aux_sym_5538.auxDef_5128 → algebraMap k aux_sym_5538.Z.K c = a :=
    fun a => by
      by_cases ha : a ∈ gen aux_sym_5538.auxDef_5128
      · obtain ⟨c, hc⟩ := aux_sym_5538.alg_hom_eq_lem_324 ha
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h ha⟩
  choose pull aux_sym_3375 using aux_sym_3375
  let nonzero : ∀ b : B, Finset (aux_sym_5538.Z.finsetDef_178 W t e b) := fun b =>
    Finset.univ.filter fun f₀ => f₀.1 ≠ 0
  let S : Finset k := Finset.univ.biUnion fun b : B => (nonzero b).biUnion fun f₀ =>
    Finset.univ.biUnion fun I => (aux_sym_3465 b f₀ I).image pull
  let 𝒢 : Finset aux_sym_5538.Z.K := insert (aux_sym_5538.Z.aux_sym_14 W I₀)⁻¹ (Finset.univ.biUnion fun b : B =>
    aux_sym_5538.Z.finsetDef_178 W t e b ∪ (nonzero b).biUnion fun f₀ =>
      (aux_sym_5538.Z.finsetDef_178 W t e b).image (· / f₀.1) ∪ Finset.univ.image fun I => quot b f₀.1 I)
  have h_step_31403 : (aux_sym_5538.Z.aux_sym_14 W I₀)⁻¹ ∈ 𝒢 := Finset.mem_insert_self _ _
  have h_step_34453 : ∀ (b : B) {f}, f ∈ aux_sym_5538.Z.finsetDef_178 W t e b → f ∈ 𝒢 := fun b f hf =>
    Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_union_left _ hf⟩)
  have h_step_39753 : ∀ (b : B) (f₀ : aux_sym_5538.Z.finsetDef_178 W t e b) {f}, f₀.1 ≠ 0 →
      f ∈ aux_sym_5538.Z.finsetDef_178 W t e b → f / f₀.1 ∈ 𝒢 :=
    fun b f₀ f h0 hf => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)⟩)⟩)
  have h_step_52607 : ∀ (b : B) (f₀ : aux_sym_5538.Z.finsetDef_178 W t e b) (I), f₀.1 ≠ 0 → quot b f₀.1 I ∈ 𝒢 :=
    fun b f₀ I h0 => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))⟩)⟩)
  have hI : Fintype.card (Fin aux_sym_5538.Z.n → Fin ω.g) ≤ G aux_sym_5538.m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.aux_sym_32 (i := 0) h_step_39204 ((Nat.le_succ_of_le aux_sym_5538.aux_sym_9024).trans hr)
  have h_step_53061 : ∀ b : B, (nonzero b).card ≤ G^[3] aux_sym_5538.m := fun b =>
    (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_univ, Fintype.card_coe]
      exact aux_sym_5538.card_le_lem_274 hG hr h_step_39204 t b)
  have aux_sym_6184 : (Finset.univ : Finset B).card ≤ aux_sym_5538.m := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact (Finset.card_le_univ B).trans (by simpa using hr)
  refine ⟨N, 𝒢, S, G^[8] aux_sym_5538.m, lt_of_lt_of_le (by omega) (hG.aux_sym_582 6 _),
    hG.aux_sym_3857 (by norm_num) le_rfl, hG.aux_sym_3857 (by norm_num) le_rfl, ?_, ?_, ?_, ?_⟩
  · have h_step_46110 : ∀ b f₀ I, f₀ ∈ nonzero b → (aux_sym_3465 b f₀ I).card ≤ G^[8] aux_sym_5538.m :=
      fun b f₀ I h => (h_step_558 b f₀ I (Finset.mem_filter.mp h).2).1.1
    have h_step_256 : G aux_sym_5538.m * G^[8] aux_sym_5538.m ≤ G^[9] aux_sym_5538.m :=
      hG.aux_sym_351 (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl) le_rfl
    have h_step_42554 : G^[3] aux_sym_5538.m * (G aux_sym_5538.m * G^[8] aux_sym_5538.m) ≤ G^[10] aux_sym_5538.m :=
      hG.aux_sym_351 (hG.aux_sym_3857 (by norm_num) le_rfl) h_step_256
    have h_step_11541 : aux_sym_5538.m * (G^[3] aux_sym_5538.m * (G aux_sym_5538.m * G^[8] aux_sym_5538.m)) ≤ G^[11] aux_sym_5538.m :=
      hG.aux_sym_351 (hG.aux_sym_582 10 _) h_step_42554
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
      ((Nat.mul_le_mul aux_sym_6184 le_rfl).trans h_step_11541)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ hf₀ => ?_).trans
      (Nat.mul_le_mul (h_step_53061 b) le_rfl)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun I _ =>
      Finset.card_image_le.trans (h_step_46110 b f₀ I hf₀)).trans (Nat.mul_le_mul ?_ le_rfl)
    simpa using hI
  · intro c hc'
    simp only [S, nonzero, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc'
    obtain ⟨b, f₀, hf₀, I, a, ha, rfl⟩ := hc'
    obtain ⟨h_step_44751, hgen, -⟩ := h_step_558 b f₀ I hf₀
    have hac := aux_sym_3375 a (hgen a ha)
    have halg : IsAlgebraic ℚ a :=
      hac ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (pull a)).algebraMap
    obtain ⟨p, hp0, hpb, hpa⟩ := mvpoly_aeval_ne_zero_lem_5 aux_sym_5538.indep (h_step_44751.2 a ha) halg
    refine ⟨p, hp0, aux_sym_388.mono (hG.aux_sym_3857 (by norm_num) le_rfl) hpb,
      (algebraMap k aux_sym_5538.Z.K).injective ?_⟩
    rw [map_zero, ← hpa]
    conv_rhs => rw [← hac]
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  · have hsize := fun (b : B) {f} (hf : f ∈ aux_sym_5538.Z.finsetDef_178 W t e b) =>
      aux_sym_5538.of_aeval_lem_6 hG h_step_53332 hr hg hc hs aux_sym_2965 hB b hf
    have h_step_24143 : 1 ≤ G^[4] aux_sym_5538.m := le_trans (by omega) (hr.trans (hG.aux_sym_582 4 _))
    refine ⟨?_, fun y hy => ?_⟩
    · have h4 : G^[3] aux_sym_5538.m + G aux_sym_5538.m ≤ G^[4] aux_sym_5538.m :=
        hG.aux_sym_266 le_rfl (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl)
      have h5 : G^[3] aux_sym_5538.m * G^[4] aux_sym_5538.m ≤ G^[5] aux_sym_5538.m :=
        hG.aux_sym_351 (hG.aux_sym_3857 (by norm_num) le_rfl) le_rfl
      have aux_sym_10106 : G^[3] aux_sym_5538.m + G^[3] aux_sym_5538.m * G^[4] aux_sym_5538.m ≤ G^[6] aux_sym_5538.m :=
        hG.aux_sym_266 (hG.aux_sym_3857 (by norm_num) le_rfl) h5
      have h7 : aux_sym_5538.m * G^[6] aux_sym_5538.m ≤ G^[7] aux_sym_5538.m := hG.aux_sym_351 (hG.aux_sym_582 6 _) le_rfl
      have h_step_21241 : G^[7] aux_sym_5538.m + 1 ≤ G^[11] aux_sym_5538.m :=
        (Nat.add_le_add_right (hG.aux_sym_3857 (i := 7) (j := 10) (by norm_num) le_rfl) 1).trans
          ((hG.aux_sym_117 _).trans_le (by rw [← Function.iterate_succ_apply' G 10 aux_sym_5538.m]))
      refine (Finset.card_insert_le _ _).trans (le_trans (Nat.add_le_add_right ?_ 1) h_step_21241)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
        ((Nat.mul_le_mul aux_sym_6184 le_rfl).trans h7)
      refine (Finset.card_union_le _ _).trans
        (le_trans (Nat.add_le_add (aux_sym_5538.card_le_lem_274 hG hr h_step_39204 t b) ?_) aux_sym_10106)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ _ => ?_).trans
        (Nat.mul_le_mul (h_step_53061 b) le_rfl)
      refine (Finset.card_union_le _ _).trans (le_trans (Nat.add_le_add
        (Finset.card_image_le.trans (aux_sym_5538.card_le_lem_274 hG hr h_step_39204 t b))
        (Finset.card_image_le.trans ?_)) h4)
      simpa using hI
    · simp only [𝒢, nonzero, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨b, hy | ⟨f₀, aux_sym_706, ⟨f, hf, rfl⟩ | ⟨I, rfl⟩⟩⟩
      · have h := hsize ⟨o, (hB o).mpr aux_sym_5538.aux_ne_zero_lem_154⟩ (h_step_19501 o I₀)
        exact aux_sym_9536.mono (hG.aux_sym_3857 (i := 5) (by norm_num) le_rfl)
          (h_step_53332.aux_sym_5779.aux_decl_130 h)
      · exact aux_sym_9536.mono (hG.aux_sym_3857 (by norm_num) le_rfl) (hsize b hy)
      · exact aux_sym_9536.mono (hG.aux_sym_3857 (i := 5) (by norm_num) le_rfl)
          (aux_lem_29283 h_step_53332 _ h_step_24143 (hsize b hf) (hsize b f₀.2) aux_sym_706)
      · exact aux_sym_9536.mono (hG.aux_sym_3857 (by norm_num) le_rfl)
          (aux_sym_5538.of_aeval_lem_3 hG h_step_53332 hr hg hc hs aux_sym_2965 hB b f₀.2 aux_sym_706 I)
  · intro φ h_step_31185 h_step_37626
    have h_step_55695 := AuxNs455.AuxNs5610.aux_sym_63 _ h_step_31185
      (h_step_34453 ⟨o, (hB o).mpr aux_sym_5538.aux_ne_zero_lem_154⟩ (h_step_19501 o I₀)) h_step_31403 hI₀
    refine ⟨fun h => h_step_55695.1 (congrFun h I₀), fun v b hb => ?_⟩
    have h_step_31879 : 0 < v (z o) := v.pos aux_sym_5538.aux_ne_zero_lem_154
    have hzb : z b ≠ 0 := fun h => by
      have h1 := hb o
      rw [h, map_zero] at h1
      exact absurd h1 (not_le.mpr h_step_31879)
    let aux_sym_5718 : B := ⟨b, (hB b).mpr hzb⟩
    obtain ⟨f₀, hf₀, hmax⟩ :=
      Finset.exists_max_image (aux_sym_5538.Z.finsetDef_178 W t e b) (fun f => v (φ.val f)) ⟨_, h_step_19501 b I₀⟩
    obtain ⟨I₁, -, h_step_36687⟩ := Finset.exists_max_image Finset.univ
      (fun I => v (φ.val (aux_sym_5538.Z.aux_sym_14 W I))) ⟨I₀, Finset.mem_univ _⟩
    have h_step_39270 : 0 < v (φ.val (aux_sym_5538.Z.aux_sym_14 W I₀)) := v.pos h_step_55695.1
    have hY : 0 < v (φ.val f₀) := h_step_39270.trans_le (hmax _ (h_step_19501 b I₀))
    have hX : 0 < v (φ.val (aux_sym_5538.Z.aux_sym_14 W I₁)) := h_step_39270.trans_le (h_step_36687 _ (Finset.mem_univ _))
    have aux_sym_706 : f₀ ≠ 0 := fun h => by
      rw [h, aux_sym_5167.V.AuxStruct13.aux_sym_290, map_zero] at hY
      exact lt_irrefl _ hY
    obtain ⟨-, hgen, hbound⟩ := h_step_558 aux_sym_5718 ⟨f₀, hf₀⟩ I₁ aux_sym_706
    have hSA : ∀ a ∈ aux_sym_3465 aux_sym_5718 ⟨f₀, hf₀⟩ I₁, a ∈ φ.A ∧ φ.val a = algebraMap k F (pull a) :=
      fun a ha => by
        have h := h_step_31185.2.2.2 (pull a)
        rw [aux_sym_3375 a (hgen a ha)] at h
        exact h
    have h_step_50922 : ∀ a ∈ aux_sym_3465 aux_sym_5718 ⟨f₀, hf₀⟩ I₁, pull a ∈ S := fun a ha =>
      Finset.mem_biUnion.mpr ⟨aux_sym_5718, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨⟨f₀, hf₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, aux_sym_706⟩,
        Finset.mem_biUnion.mpr ⟨I₁, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩⟩⟩
    have hζ : ∀ l, v (z l / z o) ≤ v (z b / z o) := fun l => by
      rw [map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right (hb l) h_step_31879.le
    have aux_sym_4691 : 0 < v (z b / z o) := v.pos (div_ne_zero hzb aux_sym_5538.aux_ne_zero_lem_154)
    have aux_sym_7917 := hbound F φ (fun a ha => (hSA a ha).1) (fun i => ?_)
      (h_step_31185.2.1 _ (h_step_52607 aux_sym_5718 ⟨f₀, hf₀⟩ I₁ aux_sym_706)) v (max 1 (⨆ c : S, v (algebraMap k F c)))
      (le_max_left _ _) (fun a ha => ?_) (fun i => ?_)
    rotate_left
    · rcases i with l | ⟨f, hf⟩
      · exact (h_step_37626 _).1
      · exact h_step_31185.2.1 _ (h_step_39753 aux_sym_5718 ⟨f₀, hf₀⟩ aux_sym_706 hf)
    · rw [(hSA a ha).2]
      exact le_max_of_le_right (le_ciSup (f := fun c : S => v (algebraMap k F c))
        (Finite.bddAbove_range _) (⟨pull a, h_step_50922 a ha⟩ : S))
    · rcases i with l | ⟨f, hf⟩
      · change v (φ.val (aux_sym_5538.w (aux_sym_4987.aux_decl_310 l aux_sym_5718))) ≤ 1
        rw [(h_step_37626 _).2]
        change v ((z l / z o) / (z b / z o)) ≤ 1
        rw [map_div₀]
        exact div_le_one_of_le₀ (hζ l) aux_sym_4691.le
      · change v (φ.val (f / f₀)) ≤ 1
        have h1 : φ.val (f / f₀ * f₀) = φ.val (f / f₀) * φ.val f₀ :=
          φ.aux_lem_585 (h_step_31185.2.1 _ (h_step_39753 aux_sym_5718 ⟨f₀, hf₀⟩ aux_sym_706 hf)) (h_step_31185.2.1 _ (h_step_34453 aux_sym_5718 hf₀))
        rw [div_mul_cancel₀ _ aux_sym_706] at h1
        have h2 : v (φ.val f) ≤ v (φ.val f₀) := hmax f hf
        rw [h1, map_mul] at h2
        exact (mul_le_iff_le_one_left hY).mp h2
    have h_step_9961 : ⨆ l, v (z l / z o) = v (z b / z o) :=
      le_antisymm (ciSup_le hζ)
        (le_ciSup (f := fun l => v (z l / z o)) (Finite.bddAbove_range _) b)
    have : Nonempty (Fin aux_sym_5538.Z.n → Fin ω.g) := ⟨I₀⟩
    have h_step_53931 : ⨆ I, v (φ.val (aux_sym_5538.Z.aux_sym_14 W I)) = v (φ.val (aux_sym_5538.Z.aux_sym_14 W I₁)) :=
      le_antisymm (ciSup_le fun I => h_step_36687 I (Finset.mem_univ _))
        (le_ciSup (f := fun I => v (φ.val (aux_sym_5538.Z.aux_sym_14 W I))) (Finite.bddAbove_range _) I₁)
    have h_step_9445 : numberFieldMvpolyISupDef aux_sym_5538.Z ω t e φ v b = v (φ.val f₀) := by
      have : Nonempty (aux_sym_5538.Z.finsetDef_178 W t e b) := ⟨⟨f₀, hf₀⟩⟩
      exact le_antisymm (ciSup_le fun f => hmax f f.2)
        (le_ciSup (f := fun f : aux_sym_5538.Z.finsetDef_178 W t e b => v (φ.val f)) (Finite.bddAbove_range _)
          ⟨f₀, hf₀⟩)
    have hs0 := aux_sym_5538.ne_zero_of_aeval_lem_5 hs aux_sym_2965 hB aux_sym_5718
    have hσ : 0 < v (aeval (fun l => z l / z o) (aux_sym_9076 θ qs)) :=
      v.pos (aux_sym_5538.aeval_ne_zero_lem_8 hs aux_sym_2965)
    have hxK : quot aux_sym_5718 f₀ I₁ * aux_sym_5538.w (aux_sym_4987.aux_decl_265 aux_sym_5718) * f₀ ^ N = aux_sym_5538.Z.aux_sym_14 W I₁ ^ N := by
      simp only [quot]
      field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ aux_sym_706)]
    have h_step_54988 := h_step_31185.2.1 _ (h_step_52607 aux_sym_5718 ⟨f₀, hf₀⟩ I₁ aux_sym_706)
    have h_step_13487 := h_step_31185.2.1 _ (h_step_34453 aux_sym_5718 hf₀)
    have h_step_24723 := h_step_31185.2.1 _ (h_step_34453 aux_sym_5718 (h_step_19501 b I₁))
    have aux_sym_4750 := h_step_37626 (aux_sym_4987.aux_decl_265 aux_sym_5718)
    have h_step_32504 : φ.val (quot aux_sym_5718 f₀ I₁) * φ.val (aux_sym_5538.w (aux_sym_4987.aux_decl_265 aux_sym_5718)) * φ.val f₀ ^ N =
        φ.val (aux_sym_5538.Z.aux_sym_14 W I₁) ^ N := by
      rw [← φ.aux_lem_531 h_step_13487, ← φ.aux_lem_585 h_step_54988 aux_sym_4750.1,
        ← φ.aux_lem_585 (φ.A.mul_mem h_step_54988 aux_sym_4750.1) (pow_mem h_step_13487 N), hxK, φ.aux_lem_531 h_step_24723]
    have h_step_1297 : mvpolyAlgHomOptionDef (B := B) θ qs e z o (aux_sym_4987.aux_decl_265 aux_sym_5718) =
        aeval (fun l => z l / z o) (aux_sym_9076 θ qs) / (z b / z o) ^ e := rfl
    rw [aux_sym_4750.2, h_step_1297] at h_step_32504
    have hrel := congrArg v h_step_32504
    simp only [map_mul] at hrel
    rw [map_div₀ v (aeval (fun l => z l / z o) (aux_sym_9076 θ qs)) ((z b / z o) ^ e)] at hrel
    simp only [map_pow] at hrel
    have hQ : v (φ.val (quot aux_sym_5718 f₀ I₁)) ≤ (if IsNonarchimedean v then 1 else (G^[8] aux_sym_5538.m : ℝ)) *
        max 1 (⨆ c : S, v (algebraMap k F c)) := by
      split_ifs with hna
      · rw [one_mul]
        exact aux_sym_7917.2 hna
      · exact aux_sym_7917.1
    rw [h_step_9961, h_step_53931, h_step_9445]
    exact log_le_lem_488 hX hY hσ aux_sym_4691 hrel hQ

end aux_sym_7037

end AuxNs3019.AuxNs4389
