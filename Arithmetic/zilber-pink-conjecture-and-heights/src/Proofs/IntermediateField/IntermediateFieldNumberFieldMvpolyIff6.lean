import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankDefs
import Proofs.Polynomial.PolyRingHomComplexExists
import Proofs.MvPolynomial.MvpolyPolyMatrixLe13
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix30

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs6568
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 AuxNs1671.aux_sym_6599
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_9078.F (AuxNs39 aux_sym_4243 AuxNs156)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht finrankLogDef_3 complexDef_221 aux_sym_7418 aux_sym_7939 auxDef_11161 auxDef_12950 AuxNs104 aux_sym_8668 AuxNs3849 aux_sym_9820 eq_of_complex_lem_200 of_complex_lem_926 eq_of_ring_hom_complex_lem_67 aux_sym_6339 aux_sym_8026 aux_lem_16176 intermediate_field_number_field_of_complex_lem)
open AuxNs893 (aux_sym_6599 AuxNs2430 AuxNs473)
open AuxNs893.P (aux_sym_260 aux_le_lem_3008 aux_lem_26564 aux_lem_25812 aux_eq_lem_16543)
open aux_sym_3620 (E Le aux_sym_10407)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MvPolynomial hiding funext
open aux_sym_4729 (aux_sym_1701 AuxStruct114 aux_sym_8270)

theorem mvpoly_complex_iff_lem_8 {μ κ κ' : Type} [Fintype μ] [Fintype κ] [Fintype κ'] {m R : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ × κ') ℤ)} (h : AuxNs2430 R 𝒢)
    (c : κ') (e : μ ⊕ κ' × κ' ≃ Fin m) : ∃ 𝒢' : Set (MvPolynomial (Fin m ⊕ κ) ℤ), AuxNs2430 (2 * R) 𝒢' ∧
      ∀ (a : μ → ℂ) (x : κ → ℂ) (y : κ' → ℂ), y c ≠ 0 → ((∀ G ∈ 𝒢', aeval (Sum.elim (Sum.elim a (aux_sym_638 y) ∘ e.symm) x) G = 0) ↔
        ∀ G ∈ 𝒢, aeval (Sum.elim a fun i => x i.1 * y i.2) G = 0) := by
  let s : μ ⊕ κ × κ' → MvPolynomial (Fin m ⊕ κ) ℤ :=
    Sum.elim (fun i => .X (.inl (e (.inl i)))) fun i => .X (.inr i.1) * .X (.inl (e (.inr (i.2, c))))
  refine ⟨bind₁ s '' 𝒢, ?_, fun a x y n => Set.forall_mem_image.trans (forall₂_congr fun G m => ?_)⟩
  · rintro _ ⟨G, m, rfl⟩
    obtain ⟨p, k, q⟩ := h G m
    refine ⟨fun t ρ u v => ?_, k, ?_⟩
    · rw [aeval_bind₁, pow_mul ρ]
      refine (p _ (ρ ^ 2) (one_le_pow₀ u) ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity))
      rintro (i | i)
      · exact (congrArg _ (aeval_X _ _)).trans_le ((v _).trans (le_self_pow₀ u two_ne_zero))
      · rw [show s (.inr i) = .X _ * .X _ from rfl, map_mul, aeval_X, aeval_X, norm_mul, sq]
        exact mul_le_mul (v _) (v _) (norm_nonneg _) (zero_le_one.trans u)
    · rw [← aeval_eq_bind₁, aeval_def, eval₂_eq']
      refine IsWeightedHomogeneous.sum _ _ _ fun d w => ?_
      rw [← q (mem_support_iff.1 w), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← zero_add (∑ _, _)]
      refine (isWeightedHomogeneous_C _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun i _ => IsWeightedHomogeneous.pow ?_ (d i))
      rcases i with i | i
      exacts [isWeightedHomogeneous_X ℤ _ _, (isWeightedHomogeneous_X ℤ _ (Sum.inr i.1)).mul (isWeightedHomogeneous_X ℤ _ (Sum.inl _))]
  · obtain ⟨-, k, q⟩ := h G m
    rw [aeval_bind₁, ← AuxNs893.P.aeval_iff_of_mvpoly_complex_lem_2 a q ⟨(y c)⁻¹, inv_ne_zero n, rfl⟩]
    refine iff_of_eq (congrArg (fun z => aeval z G = 0) (funext ?_))
    rintro (i | i) <;> simp [s, aux_sym_638, div_eq_inv_mul, mul_left_comm]

theorem aux_lem_17697 {μ κ : Type} [Fintype μ] [Fintype κ] {m : ℕ} (e : μ ⊕ κ ≃ Fin m) {k : AuxStruct297} [NumberField k] (a : μ → k) (b : κ → k) :
    ht (Sum.elim a b ∘ e.symm) = ht a + ht b := by
  rw [ht, ht, ht, ← add_div, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [Function.comp_apply, e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

theorem aux_lem_3225 {c R r : ℕ} (b : aux_sym_3620.aux_sym_6058 c) (h1 : R ≤ c) (h2 : r ≤ c) : 8 * R ^ 2 ≤ E 1 c ∧ 2 * (c + 1) ≤ E 1 c ∧ 2 * R ≤ E 1 c ∧
    R + r * r ≤ E 1 c ∧ R + R * r * (R * r) ≤ E 1 c ∧ c.factorial ≤ E 1 c := by
  have h5 := le_refl c
  refine ⟨aux_sym_10407 b ?_, aux_sym_10407 b ?_, aux_sym_10407 b ?_, aux_sym_10407 b ?_, aux_sym_10407 b ?_, (Nat.factorial_le_pow c).trans (aux_sym_10407 b ?_)⟩ <;>
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (apply Le.aux_lem_283; decide) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow

attribute [local irreducible] aux_sym_3620.E in
theorem aux_lem_8227 (a : AuxStruct182) (y : AuxStruct119) (aux_sym_4629 : finrankDef_51) (l1 : finrankDef_40) (fl : aux_sym_4729.K.auxDef_9620) (aux_sym_9687 : ringHomComplexCardDef) (go : aux_sym_2832.auxDef_13305 8) (al : AuxNs5269.auxDef_11638 8)
    (h_step_52678 : AuxNs5269.auxDef_13669 8) (li : aux_sym_2832.aux_sym_7288.numberFieldDef_223) (hb : AuxNs893.auxDef_2190) (aux_sym_6549 : AuxNs893.auxDef_4151) {F : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_8744 : AuxStruct114 F) (nm : aux_sym_4729.AuxNs3439 F S)
    (mk : ringHomComplexDef_37 F S) (aux_sym_806 : numberFieldComplexDef_2 F S) (aux_sym_7872 : finsetCardDef_3 F S) (aux_sym_5138 : auxDef_4151 F S) (aux_sym_10231 : auxDef_7254 F S) (aux_sym_3105 : numberFieldFinrankDef_106 F S) : auxDef_10423 (aux_sym_8270 F) S := by
  intro g M lv i f R aux_sym_8806 μ hμ 𝒢 pr α d H t p hp A1 A2 aux_sym_9867
  have aux_sym_7414 := AuxNs6376.aux_sym_862 lv
  have aux_sym_2344 : AuxNs893.AuxNs34 7 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨c₀, 𝒯, hg⟩ := go g M lv
  obtain ⟨f', z'⟩ := AuxNs6376.aux_exists_lem_549 aux_sym_8744 nm a y aux_sym_4629 l1 fl go al lv f
  replace z' := z' R aux_sym_8806
  have h_step_33566 := aux_sym_8806.2.1.1
  have aux_sym_2561 : M ≤ R := (aux_sym_3620.aux_le_lem_6896 95 M).trans aux_sym_8806.1.1.1
  have aux_sym_3872 : aux_sym_4729.AuxNs34 M R := ⟨lv.1, aux_sym_7414, aux_sym_2561⟩
  have aux_sym_6390 : aux_sym_4729.AuxNs34 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) h_step_33566⟩
  have up := fun (m n : ℕ) (h : m ≤ n) => aux_le_lem_8743 aux_sym_8744 h R
  have aux_sym_8675 : ∀ n, aux_sym_4729.aux_sym_6058 (F^[n] R) := fun n => h_step_33566.trans (up 0 n n.zero_le)
  have rc := (nm.nm _ M R aux_sym_8806.2.1 aux_sym_3872).r
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150⟩ := aux_lem_3225 (aux_sym_8675 1) (up 0 1 zero_le_one) rc
  have E2 : E 1 (F^[1] R) ≤ F^[2] R := aux_le_lem_461 aux_sym_8744 (aux_sym_8675 1) le_rfl
  replace aux_sym_5336 := aux_sym_5336.trans E2
  replace aux_sym_5555 := aux_sym_5555.trans E2
  replace aux_sym_3657 := aux_sym_3657.trans E2
  replace aux_sym_9236 := aux_sym_9236.trans E2
  replace aux_sym_4183 := (aux_sym_4183.trans E2).trans (up 2 5 (by norm_num))
  replace aux_sym_7150 := (aux_sym_7150.trans E2).trans (up 2 5 (by norm_num))
  obtain ⟨ρ, h_step_53863, h_step_55824, -⟩ := aux_sym_9687 _ (aux_sym_8675 2)
  have h_step_1718 : aux_sym_4729.A 20 (F^[2] R) ≤ F^[5] R := (aux_le_lem_6523 (show 20 ≤ 9 * 3 by norm_num) _).trans (aux_le_lem_3118 aux_sym_8744 3 _)
  obtain ⟨c1, aux_sym_9789, aux_sym_6549⟩ := aux_sym_6549 g M lv i.r R aux_sym_8806.1.1
  have h_step_28344 := aux_lem_9220 aux_sym_8806 (up 0 2 zero_le_two)
  have cut := AuxNs893.P.of_mvpoly_subfield_lem_4 f.aux_sym_251.X f.aux_sym_251.θ pr (up 0 2 zero_le_two) (a := α) (K := ⊤) fun _ => trivial
  have bs := ((S.C i.B.D).base M lv.1 aux_sym_7414).1
  have nb : NumberField (⊥ : AuxStruct297) := NumberField.of_module_finite ℚ _
  have J : aux_decl_639 i.𝒟 (S.C i.B.D) (S.C i.B.E) (F^[5] R) (F R) c1 (F R).factorial α ρ (AuxNs473 f.aux_sym_251.X f.aux_sym_251.θ 𝒢 α) := by
    refine ⟨aux_sym_8675 5, ⟨aux_sym_9789.trans (aux_le_lem_461 (m := 0) aux_sym_8744 h_step_33566 le_rfl), up 1 5 (by norm_num), (Real.log_le_self (Nat.cast_nonneg _)).trans
      (Nat.cast_le.2 aux_sym_7150), Nat.factorial_pos _, fun j => (aux_sym_8806.1.2.2.1 j).trans (up 0 5 (by norm_num)), le_trans ?_ aux_sym_4183⟩, ?_, ?_,
      fun q u => ⟨u.1, f.model.ne q u.1⟩, fun σ s s' q q' c m n => ?_, fun q u => ?_,
      fun A u R' v w T T' k _ z z' => aux_sym_6549 A u R' ((up 0 5 (by norm_num)).trans v) w _ T T' k z z' i.𝒟.symm,
      aux_sym_5138 _ R aux_sym_8806.2.1, aux_sym_3105 _ R aux_sym_8806.2.2.2.1, aux_sym_10231 _ R aux_sym_8806.2.1, aux_sym_806 _ M R aux_sym_8806.2.1 aux_sym_3872, fun s u k N T aux_sym_10678 v w o => ?_,
      fun x u n k k₁ _ _ α' ω e1 e2 z t t0 v1 v2 v3 aux_sym_5719 aux_sym_3314 => ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_right ((S.C i.B.D).r M) aux_sym_8806.1.2.1
      exact add_le_add hμ (Nat.mul_le_mul this this)
    · obtain ⟨k₀, _, _, m0⟩ := (aux_le_lem_3008 a.h0 h_step_53863).1
      have := intermediate_field_number_field_of_complex_lem ⊥ fun j => aux_sym_9078.aux_sym_6397.of_complex_lem_325 k₀ (m0 j)
      have m := aux_lem_16176 ⊥ (fun _ : Unit => ρ) ()
      have le : ∀ k : AuxStruct297, ρ ∈ k → ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range fun _ : Unit => ρ) ≤ k := fun k u =>
        sup_le bot_le (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun _ => u))
      have w := fun x (u : aux_sym_1701 (F^[2] R) x) => mem_of_ring_hom_lem_14 a.G _ fun σ s => h_step_55824 σ (s _ m) x u
      have aux_sym_3055 := fun x (u : aux_sym_1701 (F R) x) => aux_lem_27089 u (up 1 2 one_le_two)
      refine ⟨_, le, fun σ s => le (((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField
        fun q => SubfieldClass.ratCast_mem _ q) s, lv.1, aux_sym_7414, hg.aux_sym_7594, w _ ?_, w _ (aux_sym_3055 _ (nm.nm _ 3 R aux_sym_8806.2.1 aux_sym_6390).ζ),
        w _ (aux_sym_3055 _ (nm.nm _ M R aux_sym_8806.2.1 aux_sym_3872).ζ), w _ (aux_sym_3055 _ (nm.nm _ 3 R aux_sym_8806.2.2.2.1 aux_sym_6390).ζ),
        fun σ s => mk g M lv i f R aux_sym_8806 σ fun x u => h_step_55824 σ (s _ m) x (aux_sym_3055 x u)⟩
      have := aux_lem_7498 (n := 8 * M ^ 2) (by have := lv.1; positivity)
      rw [show aux_sym_9078.ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = aux_sym_9820 M by rw [aux_sym_9820]; push_cast; rfl] at this
      exact aux_lem_27089 this ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left aux_sym_2561 2)).trans aux_sym_5336)
    · obtain ⟨k, n, x, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h_step_53863
      exact ⟨k, n, x, aux_sym_8407.trans h_step_1718, aux_sym_6691, aux_sym_5404.trans (Nat.cast_le.2 h_step_1718)⟩
    · obtain ⟨aux_sym_7167, aux_sym_4350⟩ := ((a.G.f.fld_2746 _ _ _ _ _ _ _ _ _ f'.model f'.spec).2.2 σ (h_step_55824 σ s _ z')).2 q q' c
      obtain ⟨aux_sym_725, aux_sym_5151⟩ := (aux_sym_4350 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
        ((AuxNs893.P.of_mvpoly_subfield_lem_4 _ _ pr le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s').aux_decl_184 subset_rfl)
      exact ⟨aux_sym_725.1 m, aux_sym_7167, fun k => n (aux_sym_5151 k)⟩
    · obtain ⟨T, t1, t2, aux_sym_9222⟩ := li g M (lv.mono (by norm_num) le_rfl) _ _ _ R aux_sym_8806.1 q u
      exact ⟨T, t1, t2, fun k _ v w => (aux_sym_9222 k v w).imp_right fun o => o.trans ((aux_le_lem_461 (m := 0) aux_sym_8744 h_step_33566 le_rfl).trans (up 1 5 (by norm_num)))⟩
    · refine (aux_sym_7872 g M aux_sym_2344 i f _ h_step_28344).2 _ _ (by omega) aux_sym_5555 cut s u k N T aux_sym_10678 v w (lt_of_le_of_lt ?_ o)
      rw [one_div]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (up 3 5 (by norm_num))) (by positivity)
    · obtain ⟨c, hc⟩ := Function.ne_iff.1 (bs.model.ne _ u.1.2)
      let e := Fintype.equivFin (Fin μ ⊕ Fin ((S.C i.B.D).r M) × Fin ((S.C i.B.D).r M))
      obtain ⟨𝒢', g1, g2⟩ := mvpoly_complex_iff_lem_8 pr c e
      have aux_sym_7858 : (AuxNs473 (aux_sym_2832.aux_sym_10858 g i.r) i.𝒟.θ 𝒢' fun j => ((Sum.elim α' ω ∘ e.symm) j : ℂ)) = {T | (T, x.2) ∈ AuxNs473 f.aux_sym_251.X f.aux_sym_251.θ 𝒢 α} := by
        rw [show (fun j => ((Sum.elim α' ω ∘ e.symm) j : ℂ)) = Sum.elim α (aux_sym_638 ((S.C i.B.D).θ M x.2)) ∘ e.symm from funext fun j => by
          rw [Function.comp_apply, Function.comp_apply]
          rcases e.symm j with o | o
          exacts [e1 o, e2 o]]
        exact Set.ext fun T => and_congr (and_iff_left u.1.2).symm (g2 _ _ _ hc)
      have := hb g M aux_sym_2344 _ _ _ _ h_step_28344.1 _ (by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact (add_le_add hμ le_rfl).trans aux_sym_9236) 𝒢'
        (fun G o => ⟨AuxNs893.P.of_mvpoly_lem_48 (g1 G o).1 aux_sym_3657 aux_sym_3657, (g1 G o).2⟩) k k₁ _ x.1 (aux_sym_7858.ge u) z t v1 v2 v3 aux_sym_5719
        (aux_sym_7858 ▸ h_step_52678 g M lv _ _ _ aux_sym_7414 _ _ _ _ bs _ (cut.aux_decl_184 (Set.subset_univ _)) x u n) aux_sym_3314
      rw [aux_lem_17697] at this
      have := aux_le_lem_3006 k
      have := aux_sym_6339 α'
      have := aux_sym_6339 ω
      exact le_trans ‹ht z ≤ _› (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((aux_le_lem_461 aux_sym_8744 (aux_sym_8675 2) le_rfl).trans (up 3 5 (by norm_num))))
        (by positivity))
  have aux_sym_4884 : E 1 (F^[5] R) ≤ F^[6] R := aux_le_lem_461 aux_sym_8744 (aux_sym_8675 5) le_rfl
  have aux_sym_6486 : ∀ k ≤ 999, E k (E 1 (F^[5] R)) ≤ aux_sym_8270 F R := fun k o => (aux_le_lem_461 aux_sym_8744 (aux_sym_3620.aux_sym_6058.E (aux_sym_8675 5) 1) aux_sym_4884 o).trans (up 7 99 (by norm_num))
  refine (aux_sym_216 a J hp A1 A2 aux_sym_9867).imp (fun ⟨k, n, x, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ => ⟨k, n, x, aux_sym_8407, aux_sym_6691, aux_sym_5404.trans (pow_le_pow_right₀ ?_ (aux_sym_6486 1 (by norm_num)))⟩)
    fun ⟨σ, p', s, c, u⟩ => ⟨σ, p', s, c, u.imp (fun ⟨𝔫, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ => ⟨𝔫, n1, aux_sym_6544, aux_sym_1186, aux_sym_2832.aux_lem_21235 aux_sym_9071 (aux_sym_6486 170 (by norm_num))⟩)
      fun ⟨U, Y, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ => ⟨U, Y, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878.trans (Nat.cast_le.2 (aux_sym_4884.trans (up 6 99 (by norm_num))))⟩⟩
  linarith [(aux_le_lem_3008 a.h0 A1).2.2, Nat.cast_nonneg (α := ℝ) d]
end AuxNs5875.AuxNs6568
