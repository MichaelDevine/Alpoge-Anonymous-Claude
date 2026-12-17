import Proofs.NumberField.NumberFieldMatrixFinrankEq41
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe23
import Proofs.Scheme.SchemeNumberFieldMvpoly9

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078 NumberField
open AuxNs893 (AuxNs34 aux_sym_9622 AuxNs2627 auxDef_9514 aux_sym_6599 AuxNs2430 AuxNs473 auxDef_13760)
open AuxNs893.P (aux_sym_260 aux_sym_235 aux_sym_5258 aux_le_lem_3008 aux_lem_26564 aux_lem_25812 aux_sym_196 of_mvpoly_subfield_lem_4 of_mvpoly_lem_48 aux_lem_28525)
open aux_sym_3620 (E aux_sym_6058 Le aux_sym_302 aux_sym_10407 aux_le_lem_6896 up aux_eq_lem_9873)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def numberFieldDef_223 : Prop := auxDef_9514 6 fun g r M 𝔲 D R => ∀ p ∈ aux_sym_10858 g r, ∃ T ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p, AuxStruct196 M 𝔲 T ∧
  ∀ (k : AuxStruct297) [NumberField k], aux_sym_7288.aux_sym_9820 M ∈ k → (∀ i, aux_sym_638 (D.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (aux_sym_638 (aux_sym_2832.co M T) i)) ∧ (aux_sym_8668 k (aux_sym_638 (aux_sym_2832.co M T))).ncard ≤ E 9 R
def auxDef_5043 : Prop := ∀ g r (𝔲 : Sub r) R, AuxNs4273 𝔲 R → ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, auxDef_2505 A) → aux_sym_1601 𝔩 N →
  aux_sym_1601 (aux_decl_215 g 𝔲 ⊔ 𝔩) (N + R)

lemma aux_lem_3443 {g r M R R' : ℕ} {𝔲 : Sub r} {D : AuxNs462 g r M 𝔲} (h : AuxNs2627 D R) (l : R ≤ R') : AuxNs2627 D R' :=
  ⟨⟨h.1.1.trans l, h.1.2.trans l⟩, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, h.2.2.2.trans (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩
lemma aux_le_lem_809 {R c : ℕ} (h_step_33566 : aux_sym_6058 R) (h : c ≤ E 130 R) : 2 * (c + 1) ≤ E 131 R ∧ E 130 R ≤ E 30 (E 131 R) ∧
    E 170 (E 1 (E 30 (E 131 R))) + R ≤ E 350 R ∧ E 1 (E 1 (E 30 (E 131 R))) ≤ E 350 R := by
  simp only [aux_eq_lem_9873, Nat.reduceAdd]
  exact ⟨aux_sym_302 h_step_33566 (Le.mul Le.aux_sym_373 (Le.add (Le.aux_decl_256 h) Le.aux_sym_373)), up le_rfl,
    up (aux_sym_302 h_step_33566 (Le.add (Le.aux_decl_256 le_rfl) (Le.aux_decl_256 (aux_le_lem_6896 _ _)))), up le_rfl⟩
lemma aux_le_lem_1618 {U c M μ n B : ℕ} (h_step_5063 : aux_sym_6058 U) (h1 : c ≤ U) (h2 : M ≤ U) (h3 : μ ≤ U) (h4 : n ≤ U)
    (hB : B = 2 + 2 * U * (U ^ 3 * (1 + 4 * U) + U)) : B ^ 2 ≤ E 1 U ∧ 8 * M ^ 2 ≤ E 1 U ∧ 2 * c + 2 + 1 ≤ E 1 U ∧
      μ + n * n ≤ E 1 U ∧ U + 2 * U * (5 + ((U ^ 3 + U) * ((2 * B) ^ 2) ^ c + 1)) + 2 ≤ E 1 U := by
  subst hB
  have h5 := le_refl U
  refine ⟨aux_sym_10407 h_step_5063 ?_, aux_sym_10407 h_step_5063 ?_, aux_sym_10407 h_step_5063 ?_, aux_sym_10407 h_step_5063 ?_, aux_sym_10407 h_step_5063 ?_⟩ <;>
  repeat' first | exact Le.aux_decl_256 (by assumption) | (apply Le.aux_lem_283; decide) | apply Le.add | apply Le.mul | apply Le.pow

set_option maxHeartbeats 600000 in
attribute [local irreducible] aux_sym_3620.E in
theorem aux_lem_32693 (G : AuxStruct184) (l : aux_sym_3875) (gc : aux_sym_5553) (wt : aux_sym_10314) (h0 : auxDef_6) (go : auxDef_13305 8) (al : schemeFinrankDef_2 8) (h_step_52678 : complexDistDef_10 8)
    (li : numberFieldDef_223) (aux_sym_7318 : auxDef_5043) : auxDef_13760 := by
  classical
  intro aux_sym_7872 hb aux_sym_6549 g M lv r 𝔲 D R aux_sym_8806 μ hμ 𝒢 pr a d H t p hp A1 A2 aux_sym_9867
  have M0 := lv.1
  have aux_sym_2344 : AuxNs34 7 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨c₀, 𝒯, hg⟩ := go g M lv
  have aux_sym_2561 : M ≤ R := (aux_le_lem_6896 95 M).trans aux_sym_8806.1.1
  have h_step_33566 : aux_sym_6058 R := lv.aux_decl_868.mono aux_sym_2561
  have A := aux_sym_9078.aux_sym_6397.aux_lem_11536 G.f.fld_1436
  have hu : aux_sym_9860 𝔲 := D.symm
  have cut := of_mvpoly_subfield_lem_4 (aux_sym_10858 g r) D.θ pr (aux_le_lem_6896 131 R) (a := a) (K := ⊤) fun _ => trivial
  have hV' : F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 (AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a) := cut.aux_decl_184 (Set.subset_univ _)
  let a' : Option (Fin μ) → ℂ := fun o => o.elim (aux_sym_7288.aux_sym_9820 M) a
  have h_step_386 : ∀ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) → σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) := fun σ h => by
    rw [aux_eq_lem_630 M0, map_zpow₀]; exact congrArg (· ^ (4 : ℤ)) (h none)
  have cf : ∀ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) → ∀ q q', F.AuxNs39 (aux_sym_10858 g r) D.θ σ q q' → q ∈ AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a →
      ¬ D.AuxNs156 (AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a) q → q' ∈ AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a ∧ D.aux_sym_3558 (D.aux_sym_251 q') = D.aux_sym_3558 (D.aux_sym_251 q) ∧
        ¬ D.AuxNs156 (AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a) q' := fun σ s q q' c m n => by
    obtain ⟨aux_sym_7167, aux_sym_4350⟩ := ((G.f.fld_2746 _ _ _ D.θ D.𝒯 _ _ _ _ D.model (al g M lv r 𝔲 D).1).2.2 σ (h_step_386 σ s)).2 q q' c
    obtain ⟨aux_sym_725, aux_sym_5151⟩ := (aux_sym_4350 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
      ((of_mvpoly_subfield_lem_4 _ _ pr le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun i => s (some i)).aux_decl_184 subset_rfl)
    exact ⟨aux_sym_725.1 m, aux_sym_7167, fun k => n (aux_sym_5151 k)⟩
  obtain ⟨c, aux_sym_9789, aux_sym_6549⟩ := aux_sym_6549 g M lv r R aux_sym_8806.1
  obtain ⟨aux_sym_1305, f1, f2, aux_sym_2616⟩ := aux_le_lem_809 h_step_33566 aux_sym_9789
  have aux_sym_7872 := aux_sym_7872 g M aux_sym_2344 r 𝔲 D _ (aux_lem_3443 aux_sym_8806 (aux_le_lem_6896 131 R)) g r (2 * (c + 1)) _ le_rfl le_rfl (by omega) aux_sym_1305 cut
  have hb := hb g M aux_sym_2344 r 𝔲 D _ (aux_lem_3443 aux_sym_8806 (aux_le_lem_6896 131 R)) μ (hμ.trans (aux_le_lem_6896 131 R)) 𝒢
    fun F h => ⟨of_mvpoly_lem_48 (pr F h).1 (aux_le_lem_6896 131 R) (aux_le_lem_6896 131 R), (pr F h).2⟩
  have pm : p ∈ aux_sym_10858 g r := hp.1
  obtain ⟨T, aux_sym_6157, nm, hn⟩ := li g M (lv.mono (by norm_num) le_rfl) r 𝔲 D R aux_sym_8806 p pm
  have aux_sym_6170 : E 9 R ≤ E 30 (E 131 R) := (up le_rfl).trans f1
  have aux_sym_2295 := (aux_le_lem_6896 130 R).trans f1
  have h_step_24890 := aux_sym_9789.trans f1
  clear aux_sym_1305 f1 aux_sym_9789 cut
  generalize E 30 (E 131 R) = U at *
  have h_step_5063 := h_step_33566.mono aux_sym_2295
  obtain ⟨q0, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := aux_le_lem_1618 h_step_5063 h_step_24890 (aux_sym_2561.trans aux_sym_2295) (hμ.trans aux_sym_2295) (aux_sym_8806.2.1.trans aux_sym_2295) rfl
  have aux_sym_3376 := aux_sym_2295.trans (aux_le_lem_6896 1 U)
  have bQ := h_step_5063.E 1
  generalize E 1 U = Q at *
  obtain ⟨B, aux_sym_7296, hB, q0, aux_sym_9620⟩ : ∃ B : ℝ, 2 ≤ B ∧ 2 * |(U : ℝ)| * (U ^ 3 * (1 + 4 * |(U : ℝ)|) + U) ≤ B ∧ (B * 2 ^ 0) ^ 2 ≤ Q ∧
      U + 2 * U * (5 + ((U ^ 3 + U) * ((2 * B) ^ 2) ^ c + 1)) + 2 ≤ Q :=
    ⟨2 + 2 * U * (U ^ 3 * (1 + 4 * U) + U), le_add_of_nonneg_right (by positivity), by rw [Nat.abs_cast]; linarith,
      by rw [pow_zero, mul_one]; exact_mod_cast q0, by exact_mod_cast aux_sym_9620⟩
  have h_step_20998 : ∀ i : ℕ, 2 ≤ B * 2 ^ i ∧ 2 ≤ (B * 2 ^ i) ^ 2 := fun i => by
    have : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    exact ⟨by linarith, by nlinarith⟩
  have h_step_34310 := aux_sym_6549 _ (h_step_20998 0).2 Q aux_sym_3376 q0
  refine or_iff_not_imp_right.2 fun h_step_14895 => ?_
  have hT := aux_sym_6157.1
  have aux_sym_5665 : aux_sym_5591 (D.θ p) (D.θ T) := (D.sep p pm T hT).2 (aux_mem_lem_2483 _ aux_sym_6157)
  obtain ⟨aux_sym_6776, -, aux_sym_3524⟩ := cf (RingEquiv.refl ℂ) (fun _ => rfl) p T ⟨pm, hT, aux_sym_5665⟩ hp aux_sym_9867
  obtain ⟨dg, -, -⟩ := aux_le_lem_3008 h0 A2
  obtain ⟨-, Ha, H0⟩ := aux_le_lem_3008 h0 A1
  rw [← eq_of_complex_lem_200 aux_sym_5665] at dg ⊢
  have aux_sym_8374 := aux_sym_196 h0 (n := 8 * M ^ 2) (by positivity)
  rw [show ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = aux_sym_7288.aux_sym_9820 M by rw [aux_sym_7288.aux_sym_9820]; push_cast; rfl] at aux_sym_8374
  have h_step_25543 : ∀ o, aux_sym_260 (a' o) ≤ H := by
    rintro (_ | i)
    exacts [aux_sym_8374.2.trans_le H0, Ha i]
  let ξ := Sum.elim a' (aux_sym_638 (D.θ T))
  let η := aux_sym_638 (aux_sym_2832.co M T)
  have nb : NumberField (⊥ : AuxStruct297) := NumberField.of_module_finite ℚ _
  obtain ⟨k, _, hk, aux_sym_6987⟩ : ∃ (k : AuxStruct297) (_ : NumberField k), k = ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧
      Module.finrank ℚ k ≤ Q * d := by
    obtain ⟨k₀, _, d0, m0⟩ := aux_sym_8374.1.elim dg
    have h_step_55555 : ∀ i, ξ i ∈ k₀ := by
      rintro ((_ | i) | i)
      exacts [m0 (.inl ()), m0 (.inr (.inl i)), m0 (.inr (.inr i))]
    exact ⟨_, intermediate_field_number_field_of_complex_lem ⊥ fun i => aux_sym_9078.aux_sym_6397.of_complex_lem_325 k₀ (h_step_55555 i), rfl, (IntermediateField.finrank_le_of_le_right (sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_step_55555)))).trans (d0.trans (Nat.mul_le_mul_right d aux_sym_1323))⟩
  have aux_sym_4763 : ∀ (O : ValuationSubring ℂ) σ, O.valuation ((1 : ℕ) : ℂ) = 1 → AuxNs3849 O σ → ∀ a ∈ (⊥ : AuxStruct297), σ a = a :=
    fun O σ _ _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      simp
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ aux_lem_16176 ⊥ ξ i
  have aux_sym_10749 : aux_sym_7288.aux_sym_9820 M ∈ k := mk (.inl none)
  obtain ⟨h_step_51675, aux_sym_5835⟩ := hn k aux_sym_10749 fun i => mk (.inr i)
  replace aux_sym_5835 := aux_sym_5835.trans aux_sym_6170
  obtain ⟨k₁, _, h_step_55162, h_step_18492, h_step_5384⟩ : ∃ (k₁ : AuxStruct297) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, η i ∈ k₁) ∧
      Module.finrank ℚ k₁ ≤ U * Module.finrank ℚ k := ⟨_, intermediate_field_number_field_of_complex_lem k h_step_51675, le_sup_left, aux_lem_16176 k η, aux_lem_17749 A k h_step_51675 aux_sym_5835⟩
  obtain ⟨y, aux_sym_8060⟩ : ∃ y, aux_sym_7939 M T k₁ y := ⟨fun i => ⟨η i, h_step_18492 i⟩, hT, h_step_55162 aux_sym_10749, fun _ => rfl⟩
  have h_step_14608 : ∀ (σ : ℂ ≃+* ℂ) T', (∀ o, σ (a' o) = a' o) → F.AuxNs39 (aux_sym_10858 g r) (aux_sym_2832.co M) σ T T' → ¬ auxDef_12950 𝔲 (E 170 Q) T' := by
    rintro σ T' hσ aux_sym_4629 ⟨𝔫, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩
    obtain ⟨s1, s2, aux_sym_7098⟩ := finrank_lt_lem_10 l hu n1 aux_sym_6544
    refine h_step_14895 ⟨σ, T', _, fun i => hσ (some i), h_step_386 σ hσ, ⟨pm, aux_sym_4629.2.1, of_complex_lem_926 (fun z => D.aux_sym_82 pm (funext fun i => by
      simpa using congrFun z i)) ?_⟩, s1, le_sup_left, s2, aux_sym_7098 aux_sym_1186, aux_lem_21235 (aux_sym_7318 g r 𝔲 R aux_sym_8806.2.2.2 𝔫 _ n1.2.1 aux_sym_9071) f2⟩
    rw [eq_of_ring_hom_complex_lem_67 (of_ring_hom_complex_lem_41 D aux_sym_4629), eq_of_complex_lem_200 aux_sym_5665]; ext i; simp [aux_sym_638]
  obtain ⟨h_step_48474, h_step_24269⟩ := finrank_le_of_number_field_complex_lem ⊥ k mk
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Module.finrank ℚ k := ⟨_, rfl⟩
  have h_step_52365 : 1 ≤ δ := hδ ▸ Module.finrank_pos
  let 𝒮 := (h_step_48474.diff (t := {ξ})).toFinset
  have cS : 𝒮.card ≤ δ := by
    rw [← Set.ncard_eq_toFinset_card _ (h_step_48474.diff (t := {ξ})), hδ]; exact (Set.ncard_le_ncard Set.diff_subset h_step_48474).trans h_step_24269
  let I := Nat.log 2 δ + 1
  have aux_sym_8671 : (δ : ℝ) ≤ 2 ^ I := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two δ).le
  have aux_sym_10340 : (2 : ℝ) ^ I ≤ 2 * δ := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj, sj⟩ := aux_sym_5878 𝒮 (fun i aux_sym_444 => ∃ T', (∃ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) ∧
      F.AuxNs39 (aux_sym_10858 g r) (aux_sym_2832.co M) σ T T') ∧ Sum.elim a' (aux_sym_638 (D.θ T')) = aux_sym_444 ∧ auxDef_11161 𝔲 (((B * 2 ^ i) ^ 2) ^ c) T T') |(U : ℝ)| B I
    (by linarith) (abs_nonneg _) (fun i S _ hS => by
      rw [← Finset.card_image_of_injOn (f := fun x => x ∘ Sum.inr) fun x hx x' hx' e => by
        obtain ⟨_, -, rfl, -⟩ := hS x hx
        obtain ⟨_, -, rfl, -⟩ := hS x' hx'
        exact congrArg _ e]
      refine aux_sym_4293 D hT (h_step_20998 i).1 (fun s hs k N S a b c d => aux_sym_7872 s hs k N S a b c (by rwa [one_div])) _
        (Finset.forall_mem_image.2 fun x hx => ?_)
      obtain ⟨T', ⟨σ, hσ, aux_sym_4629⟩, rfl, nb⟩ := hS x hx
      obtain ⟨v1, v2, v3⟩ := cf σ hσ T T' (of_ring_hom_complex_lem_41 D aux_sym_4629) aux_sym_6776 aux_sym_3524
      exact ⟨T', v1, v2, v3, rfl, nb⟩)
    ((Nat.cast_le.2 cS).trans (aux_sym_8671.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have h_step_51736 := aux_sym_6339 y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * B) ^ 2) ^ c * (δ : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have aux_sym_3415 : 0 ≤ Y := by rw [hY]; positivity
  have aux_sym_6397 : ∀ i ≤ I, ((B * 2 ^ i) ^ 2) ^ c ≤ Y := fun i hi => by
    rw [hY, pow_mul (δ : ℝ), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith [(h_step_20998 i).1]) ?_ 2) c
    nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hi]
  obtain ⟨aux_sym_9989, hl⟩ : ∃ aux_sym_9989, aux_sym_9989 = 3 * H + 1 := ⟨_, rfl⟩
  have e1 := AuxNs444.finrank_log_le_of_intermediate_field_lem_3 G.f.fld_1436 ⊥ 1 one_pos aux_sym_4763 _ ξ k 𝒮 (fun t => aux_sym_9989 + U ^ 3 * (ht y * (1 / (B * 2 ^ j t) ^ 2) + Y)) hk
    (Set.Finite.coe_toFinset _) fun aux_sym_444 h' k' _ aux_sym_2730 h_step_38658 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := (Set.Finite.mem_toFinset _).1 h'
      obtain ⟨aux_sym_7167, aux_sym_4350⟩ := hj fun a => σ₀ (ξ a)
      show aux_sym_7418 k' _ (aux_sym_9989 + U ^ 3 * (ht y * (1 / (B * 2 ^ j fun a => σ₀ (ξ a)) ^ 2) + Y))
      generalize j _ = i at aux_sym_7167 aux_sym_4350 ⊢
      by_cases fx : ∀ o, σ₀ (a' o) = a' o
      swap
      · obtain ⟨o, ho⟩ := not_forall.1 fx
        exact (eq_of_number_field_ring_hom_lem_10 wt h0 k' (aux_sym_2730 (mk (.inl o))) (h_step_38658 (.inl o)) ho (h_step_25543 o)).mono
          (fun O ⟨σ, s1, s2⟩ => ⟨σ, s1, congrFun s2 (.inl o)⟩) (hl ▸ le_add_of_nonneg_right (by positivity))
      refine (log_of_intermediate_field_number_field_lem A wt ⊥ k k' hk one_pos aux_sym_4763 h_step_51675 aux_sym_5835 s0 aux_sym_2730 h_step_38658 (t := ht y * (1 / (B * 2 ^ i) ^ 2) + Y) (by positivity)
        fun σ _ s2 k₃ _ aux_sym_2187 aux_sym_1112 aux_sym_9946 => ?_).mono (fun _ x => x) (add_le_add (by rw [Nat.cast_one, Real.log_one]; linarith) le_rfl)
      have s1 : ∀ o, σ (a' o) = a' o := fun o => (s2 (.inl o)).trans (fx o)
      obtain ⟨T', -, -, aux_sym_4629⟩ := gc g r M M0 hg.aux_sym_7594 _ (h_step_386 _ s1) T hT
      have e' : Sum.elim a' (aux_sym_638 (D.θ T')) = fun a => σ₀ (ξ a) := funext (by
        rintro (o | i)
        exacts [(fx o).symm, (congrFun (eq_of_ring_hom_complex_lem_67 (of_ring_hom_complex_lem_41 D aux_sym_4629)) i).trans (s2 (.inr i))])
      have e'' : aux_sym_638 (aux_sym_2832.co M T') = fun a => σ (η a) := eq_of_ring_hom_complex_lem_67 aux_sym_4629
      have p1 : aux_sym_7939 M T k₃ fun a => ⟨η a, aux_sym_1112 a⟩ := ⟨hT, aux_sym_2187 aux_sym_10749, fun _ => rfl⟩
      have p2 : aux_sym_7939 M T' k₃ fun a => ⟨_, aux_sym_9946 a⟩ := ⟨aux_sym_4629.2.1, aux_sym_2187 aux_sym_10749, fun a => (congrFun e'' a).symm⟩
      have le : ht (k := k₃) (fun a => ⟨η a, aux_sym_1112 a⟩) / (B * 2 ^ i) ^ 2 + ((B * 2 ^ i) ^ 2) ^ c ≤
          ht y * (1 / (B * 2 ^ i) ^ 2) + Y := by
        rw [mul_one_div, (aux_sym_8026 h0 fun i => (aux_sym_8060.2.2 i).symm : ht (k := k₃) (fun a => ⟨η a, aux_sym_1112 a⟩) = ht y)]
        exact add_le_add le_rfl (aux_sym_6397 i aux_sym_7167)
      rw [← e'']
      rcases aux_sym_4350 with rfl | aux_sym_8639
      · exact ((h_step_34310 𝔲 T T' k₃ _ _ hu p1 p2).2.resolve_right (h_step_14608 _ _ s1 aux_sym_4629)).mono (fun O x => ⟨x,
          .inl fun o => ne (e'.symm.trans (congrArg _ (eq_of_complex_lem_200 ((D.sep T hT T' aux_sym_4629.2.1).2 o))))⟩) le
      · exact ((aux_sym_6549 _ (h_step_20998 i).2 (R + ⌈(B * 2 ^ i) ^ 2⌉₊) (Nat.le_add_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.2
          (Nat.le_add_left _ _))) 𝔲 T T' k₃ _ _ hu p1 p2).1.resolve_right fun x => aux_sym_8639 ⟨T', ⟨_, s1, aux_sym_4629⟩, e', x⟩).mono
          (fun O x => x) le
  have aux_sym_9577 : 0 < B := by linarith
  have e2 : aux_sym_7418 k (AuxNs104 M 𝔲 T) (U * (ht y / B + Y)) := ((wt k).2.2.2 k₁ _ _ U h_step_55162).2 h_step_5384
    (((h_step_34310 𝔲 T T k₁ y y hu aux_sym_8060 aux_sym_8060).2.resolve_right (h_step_14608 (RingEquiv.refl ℂ) T (fun _ => rfl) ⟨hT, hT, 1, one_ne_zero,
      (one_smul _ _).symm⟩)).mono (fun O x => ⟨⟨RingEquiv.refl ℂ, fun a _ _ => by simp, rfl⟩, .inr x⟩)
      (add_le_add (div_le_div_of_nonneg_left h_step_51736 aux_sym_9577 (by rw [pow_zero, mul_one]; nlinarith)) (aux_sym_6397 0 (Nat.zero_le _))))
  have aux_sym_7858 := hb k k₁ (fun i => ⟨a i, mk (.inl (some i))⟩) T aux_sym_6776 y _ aux_sym_10749 (fun i => mk (.inr i)) aux_sym_8060 nm (fun Φ a1 a2 a3 aux_sym_6438 => by
    by_contra! x
    have := h_step_52678 g M lv r 𝔲 D _ Φ hV' a1 a3 aux_sym_6438 (by rwa [a2])
    exact aux_sym_3524 (by rwa [a2] at this)) e2
  have ha : ht (k := k) (fun i => ⟨a i, mk (.inl (some i))⟩) ≤ H := by
    obtain ⟨_, _, _, -, b, c⟩ := A1
    exact (aux_sym_8026 h0 fun i => (b i).symm).trans_le c
  have aux_sym_8942 : 0 ≤ finrankLogDef_3 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at e1
  rw [hY, ← hδ] at e1 aux_sym_7858
  have h_step_54863 : (1 : ℝ) ≤ δ := Nat.one_le_cast.2 h_step_52365
  have aux_sym_6595 := aux_sym_373 (L := finrankLogDef_3 k + H) (aux_sym_10316 := Real.log 4 + Real.log (1 : ℕ) + H) (W := ((2 * B) ^ 2) ^ c) (c := c) (aux_sym_9989 := aux_sym_9989) h_step_51736
    (add_nonneg aux_sym_8942 H0) (Nat.cast_nonneg U) aux_sym_9577 h_step_54863 (by linarith) (by positivity) (Nat.cast_le.2 cS) sj hB
    (by rw [add_mul _ H, add_right_comm]; exact add_le_add e1 (le_mul_of_one_le_right H0 (one_le_pow₀ h_step_54863)))
    (aux_sym_7858.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg U)))
  rw [hl] at aux_sym_6595
  have aux_sym_8197 := aux_lem_805 H0 (by positivity) aux_sym_9620 (hδ ▸ aux_sym_6987) aux_sym_1492 aux_sym_6595
  have aux_sym_5471 : (2 : ℝ) ≤ d + H + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have aux_sym_7695 : H ≤ d + H + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  generalize d + H + 2 = X at aux_sym_5471 aux_sym_7695 aux_sym_8197 ⊢
  have aux_sym_4884 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have h_step_41888 : X ≤ (Q * X) ^ Q := (le_mul_of_one_le_left (by linarith) aux_sym_4884).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le aux_sym_4884 (by linarith)) (by omega))
  obtain ⟨_, cc, -, n0, -⟩ := nm
  obtain ⟨m1, aux_sym_1112⟩ := of_complex_lem_795 h0 D.α (x := F.aux_sym_138 (aux_sym_2832.co M) (none, cc none) T) ⟨k₁, inferInstance, le_rfl, fun i => h_step_18492 (i, _)⟩
    (fun i => ((aux_le_lem_3008 h0 ⟨k₁, inferInstance, y, le_rfl, aux_sym_8060.2.2, aux_sym_8197⟩).2.1 (i, _) :)) (by linarith)
    fun i => (aux_sym_8806.2.2.1 i).trans aux_sym_3376
  have aux_sym_9946 := aux_lem_25812 h0 m1 aux_sym_1112
  rw [eq_of_complex_lem_888 D (aux_lem_28525 n0)] at aux_sym_9946
  obtain ⟨k₂, n₂, z, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_lem_26564 h0 dg (t := 2 * (Q * (Q * X) ^ Q)) (U := Q) (by
    rintro (i | i)
    exacts [(Ha i).trans (by nlinarith), aux_sym_9946 i]) (by positivity) (by simpa using aux_sym_4257)
  exact ⟨k₂, n₂, z, aux_sym_8407, aux_sym_6691, aux_sym_5404.trans ((AuxNs893.P.aux_sym_373 bQ aux_sym_5471 (by linarith)).trans (pow_le_pow_right₀ (by linarith) aux_sym_2616))⟩
end aux_sym_2832.aux_sym_7288
