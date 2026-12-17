import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank5
import Proofs.IntermediateField.IntermediateFieldSubmoduleAlgHom2
import Proofs.Valuation.ValuationIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs2221
open IntermediateField GT aux_sym_10583 Submodule Set Filter
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5267.aux_sym_9203.aux_sym_3759 (eventually_eq_lem_48 alg_hom_eq_lem_127 aux_lem_27184 aux_eq_lem_8509 prime_eventually_lem)
open AuxNs5946 (aux_sym_7787)
open aux_sym_9017.AuxNs6253 (aux_lem_24147 mem_of_submodule_alg_hom_lem aux_decl_124)
theorem iff_of_derivation_lem_6 {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {O : ValuationSubring K} {m q : ℕ} {g π : K} (n : π ≠ 0) :
    aux_sym_6738 D O m (g * π ^ q) 1 ↔ aux_sym_6738 D O m g (O.valuation (π⁻¹ ^ q)) := exists_congr fun _ => and_congr_right fun _ => aux_iff_lem_978 _ n g q _
theorem aux_sym_2668 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1168 : aux_sym_9017.auxDef_3761) (lim : aux_sym_9017.AuxNs5132) : aux_sym_9017.auxDef_2703 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_step_24963 tb aux_sym_10730 _ _ W hW m m1 N ρ V K aux_sym_3082 hV hK
  have aux_sym_6199 : AuxNs5267.aux_sym_9203.auxDef_10206 aux_sym_7787 := AuxNs5267.aux_sym_9203.aux_sym_6199
  have aux_sym_10732 : AuxNs15 aux_sym_7787 R := h_step_24963.trans aux_sym_10730.fg
  have _b := aux_lem_24147 h_step_24963
  have _c := aux_lem_24147 aux_sym_10732
  obtain ⟨D', aux_sym_403, -⟩ := (aux_sym_7649 aux_sym_7787 R aux_sym_10732 (τ ⊕ κ) _ (alg_hom_lem_93 tb aux_sym_10730.tb)).1
  obtain ⟨D₀, f₀, -⟩ := (aux_sym_7649 aux_sym_7787 Ω h_step_24963 τ t tb).1
  have rel := (aux_sym_1168 aux_sym_7787 Ω R (τ ⊕ κ) κ _ D' D Function.Embedding.inr aux_sym_403 aux_sym_10730 (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  obtain ⟨v, aux_sym_6865, rfl⟩ := Submodule.fg_def.1 aux_sym_3082
  have aux_sym_3610 := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have key : ∀ i ∈ Iic ρ, ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)] C j J, AuxNs720 p (aux_sym_4713 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = (a + 1) * j + 1 → J + N = (a + 1 - 1) * j + 1 →
      ∀ g ∈ aux_sym_2528 (W Ω p) (W R p) (span Ω v) ^ (J - i) * aux_sym_2528 _ _ (K i), C g ∈ aux_sym_2528 (W Ω p) (W R p) (span Ω v) := fun i hi => by
    obtain ⟨w, aux_sym_7538, hw⟩ := Submodule.fg_def.1 (hK i hi).1
    obtain ⟨e, he⟩ : ∃ e, e + (N + i) = a * (N + ρ) + 1 := by
      have h1 : N + ρ ≤ a * (N + ρ) := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : i ≤ ρ := hi
      exact ⟨a * (N + ρ) + 1 - (N + i), by omega⟩
    generalize N + ρ = A at he
    obtain ⟨r, hr⟩ : ∃ r, r = (a + 1) * A + 1 := ⟨_, rfl⟩
    have f1 := fun n => (fg_span (R := aux_sym_7787) aux_sym_3610).pow n
    have f2 := fun n => (fg_span (R := aux_sym_7787) aux_sym_6865).pow n
    have aux_sym_2616 := (f2 e).mul (fg_span aux_sym_7538)
    obtain ⟨M, -, aux_sym_1573, -, hM⟩ := lim W hW R (τ ⊕ κ) _ (a + 1) r _ _ (Nat.succ_pos a) ((f1 (Fintype.card τ * (a + 1))).mul (f2 a)) ((f1 (Fintype.card τ * r)).mul aux_sym_2616) D' aux_sym_403
    have aux_sym_7961 : ∀ g ∈ M, g ∈ span Ω v := fun g hg => (hV g).2 fun O o π u => (iff_of_derivation_lem_6 u.1).2 ((rel O o _ _ _).1 (by
      have o' : aux_sym_10287 aux_sym_7787 O := o.aux_decl_44
      have t0 : span aux_sym_7787 (insert 1 (range (algebraMap Ω R ∘ t))) ≤ submoduleDef_60 D' 0 1 aux_sym_7787 o'.2 := span_le.2 (by
        rintro _ (rfl | ⟨l, rfl⟩)
        exacts [aux_sym_7083.2 (map_one _).le, aux_sym_7083.2 ((O.valuation_le_one_iff _).2 (o.2 _))])
      have v0 : span aux_sym_7787 v ≤ submoduleDef_60 D' (a + 1) (O.valuation (π⁻¹ ^ (a + 1 - (a + 1) ⌈/⌉ μ.aux_sym_62 O))) aux_sym_7787 o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((iff_of_derivation_lem_6 u.1).1 ((hV x).1 (subset_span hx) O o π u))
      have aux_sym_6643 : span aux_sym_7787 w ≤ submoduleDef_60 D' ((a + 1) * (N + i)) (O.valuation (π⁻¹ ^ ((a + 1) * (N + i) - ((a + 1) * (N + i)) ⌈/⌉ μ.aux_sym_62 O))) aux_sym_7787 o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((iff_of_derivation_lem_6 u.1).1 ((hK i hi).2 x (hw.le (subset_span hx)) O o π u))
      have g1 := aux_le_lem_6657 (aux_le_lem_6545 t0 (Fintype.card τ * (a + 1))) (aux_le_lem_6545 v0 a)
      have g2 := aux_le_lem_6657 (aux_le_lem_6545 t0 (Fintype.card τ * r)) (aux_le_lem_6657 (aux_le_lem_6545 v0 e) aux_sym_6643)
      simp only [mul_zero, zero_add, one_pow, one_mul] at g1 g2
      rw [mul_comm a] at g1
      rw [show e * (a + 1) + (a + 1) * (N + i) = r * a + 1 by rw [mul_comm e, ← mul_add, he, hr]; ring] at g2
      refine hM O o' a _ (pow_ne_zero _ (inv_ne_zero u.1)) ?_ g hg
      by_cases z : a + 1 - (a + 1) ⌈/⌉ μ.aux_sym_62 O = 0
      · simp only [aux_lem_14080 (by omega) z, pow_zero, map_one, one_pow, one_mul] at g1 g2 ⊢
        exact .inr ⟨fun x hx => g1 hx, fun x hx => g2 hx⟩
      · exact .inl ⟨_, aux_lem_32747 _ u.1 u.2.1 z a, fun x hx => g1 hx⟩))
    filter_upwards [aux_sym_1573, (aux_sym_6199 W hW aux_sym_7787 R).1, (aux_sym_6199 W hW aux_sym_7787 Ω).1, (AuxNs5267.aux_sym_9203.aux_sym_6815 W hW Ω R).2 τ t D₀ ⟨f₀.dual, f₀.tb.1, f₀.fin, f₀.aux_decl_321⟩, prime_eventually_lem,
      (eventually_ge_atTop r).filter_mono (inf_le_left : aux_sym_8188 ≤ atTop), ((aux_sym_6199 W hW aux_sym_7787 R).2.2.2 _ _ (f1 (Fintype.card τ * (a + 1))) (f2 a)).1,
      ((aux_sym_6199 W hW aux_sym_7787 R).2.2.2 _ _ (f1 (Fintype.card τ * r)) aux_sym_2616).1, ((aux_sym_6199 W hW aux_sym_7787 R).2.2.2 _ _ (f2 e) (fg_span aux_sym_7538)).1, eventually_eq_lem_48 aux_sym_6199 hW aux_sym_7787 aux_sym_3610 (Fintype.card τ * (a + 1)),
      eventually_eq_lem_48 aux_sym_6199 hW aux_sym_7787 aux_sym_3610 (Fintype.card τ * r), eventually_eq_lem_48 aux_sym_6199 hW aux_sym_7787 aux_sym_6865 a, eventually_eq_lem_48 aux_sym_6199 hW aux_sym_7787 aux_sym_6865 e, (aux_sym_6199 W hW aux_sym_7787 R).2.2.1 w aux_sym_7538, (aux_sym_6199 W hW Ω R).2.2.1 v aux_sym_6865,
      (aux_sym_6199 W hW Ω R).2.2.1 w aux_sym_7538] with p aux_sym_1573 aux_sym_9003 aux_sym_6212 fr hp pr aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 aux_sym_4226 aux_sym_3940 h_step_40029 c1 c2 _ C j J hC hj aux_sym_5952 g hg
    obtain ⟨⟨_⟩, _, _⟩ := aux_sym_9003
    obtain ⟨⟨_⟩, -⟩ := aux_sym_6212
    obtain ⟨D₁, fr, -⟩ := fr
    obtain ⟨C₀, hC₀⟩ := AuxNs5267.aux_sym_2504.aux_sym_646 p _ _ τ _ D₁ hp fr
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + A := ⟨j - A, (Nat.sub_add_cancel (Nat.le_of_mul_le_mul_left (show (a + 1) * A ≤ (a + 1) * j by omega) (Nat.succ_pos a))).symm⟩
    have p1 : p = (a + 1) * j + r := by rw [hj, hr]; ring
    have aux_sym_6704 : J - i = a * j + e := by
      rw [Nat.add_sub_cancel, mul_add] at aux_sym_5952
      omega
    have e1 : aux_sym_4713 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) ∘ aux_sym_4713 _ ∘ t)) := by
      rw [image_insert_eq, aux_eq_lem_8509, ← range_comp]
      exact congrArg (fun f => insert 1 (range f)) (funext fun l => (alg_hom_eq_lem_127 _ _).symm)
    rw [← hw, c1.1, c2.1] at hg
    refine mem_of_submodule_alg_hom_lem (k := aux_sym_5292 (W aux_sym_7787 p)) p C hC.lin (aux_sym_4713 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
    obtain ⟨x', hx', ex⟩ := aux_sym_1573 C hC j r (Finset.mem_singleton_self _) p1 x (by
      rw [aux_sym_8407.1, aux_sym_6691.1, aux_sym_5404.1, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029.1, aux_decl_124, e1, ← p1, ← aux_sym_6704]
      exact hx)
    exact subset_span ⟨x', aux_sym_7961 x' hx', ex⟩
  exact ((eventually_all_finite (finite_Iic ρ)).2 key).mono fun p h _ C j J a b c i hi => h i hi C j J a b c
end aux_sym_9017.AuxNs2221
