import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEq2
set_option autoImplicit false

namespace AuxNs2186.AuxNs490
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set Filter aux_sym_9017 aux_sym_9017.AuxNs2987
open AuxNs5267.aux_sym_2504 (aux_sym_8188 aux_sym_4713 aux_sym_2528)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22 aux_sym_6199 aux_sym_6815)
open AuxNs5267.aux_sym_9203.aux_sym_10644 (aux_eq_lem_2952 aux_eq_lem_8509)
open aux_sym_9017.AuxNs2015 (aux_sym_5923 aux_sym_53 nz aux_sym_9404)
open AuxNs5946 (aux_sym_7787)

theorem card_prod_le_lem_4 {Γ σ τ : Type} [LinearOrderedCommGroupWithZero Γ] [Fintype σ] [Fintype τ] {h ν : Γ} (h1 : 1 ≤ h) {Z : τ ⊕ σ → Γ} (a : ∀ i, Z (.inl i) ≤ 1) (b : ∀ i, Z (.inr i) ≤ h)
    {l s : ℕ} (n : ν ≤ h ^ l) {α : τ ⊕ σ → ℕ} (c : ∀ i, α i ≤ s) : (∏ i, Z i ^ α i) * ν * 1 ≤ h ^ (s * Fintype.card σ + l) := by
  have p : ∏ i, Z i ^ α i ≤ 1 * (h ^ s) ^ Fintype.card σ := by
    rw [Fintype.prod_sum_type]
    exact mul_le_mul' (Finset.prod_le_one' fun i _ => pow_le_one' (a i) _)
      (Finset.prod_le_pow_card _ _ _ fun i _ => (pow_le_pow_left' (b i) _).trans (pow_le_pow_right' h1 (c _)))
  refine (mul_le_mul' (mul_le_mul' p n) le_rfl).trans_eq ?_
  rw [one_mul, mul_one, ← pow_mul, ← pow_add]

theorem aux_sym_2159 {W : aux_sym_7879 aux_sym_7787} (red : aux_sym_22 W) {E K σ ι : Type} [Field E] [Field K] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 K] [aux_sym_7723 aux_sym_7787 E] [aux_sym_7723 aux_sym_7787 K] [Algebra E K]
    [IsScalarTower aux_sym_7787 E K] [Fintype σ] [DecidableEq σ] [Finite ι] {z : σ → E} {D₀ : σ → Derivation aux_sym_7787 E E} {D : σ → Derivation aux_sym_7787 K K} (f₀ : AuxStruct153 z D₀)
    (f : AuxStruct153 (algebraMap E K ∘ z) D) {μ : ι → K} (top : span E (range μ) = ⊤) {ω : K} (aux_sym_3848 : ω ≠ 0) {s e : ℕ} (s0 : 0 < s) {G H M : Submodule aux_sym_7787 K} (aux_sym_6060 : M.FG)
    (aux_sym_1573 : AuxNs5267.aux_sym_9203.aux_sym_8606 W (algebraMap E K ∘ z) s G {1} (fun _ => H) M) (hH : 1 ∈ H)
    (hG : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ o : Option ι, ω ^ e * (∏ i, algebraMap E K (z i) ^ α i) * o.elim 1 μ ∈ G) : span E (M : Set K) = ⊤ := by
  have : aux_sym_7723 aux_sym_7787 aux_sym_7787 := aux_sym_5923 (fg_top_iff.2 inferInstance)
  obtain ⟨aux_sym_5336, -, aux_sym_5555, aux_sym_3657⟩ := aux_sym_6199 W red E K
  have e0 : ∃ᶠ p in aux_sym_8188, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨o⟩, -⟩, ⟨⟨o₁⟩, _, _⟩, ⟨⟨o₂⟩, -⟩, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, m1, n1, aux_sym_1112, aux_sym_9946⟩ := (e0.and_eventually (aux_sym_5336.and ((aux_sym_6199 W red aux_sym_7787 K).1.and ((aux_sym_6199 W red aux_sym_7787 E).1.and
    ((aux_sym_5555 _ (finite_range μ)).and ((aux_sym_3657 _ _ (fg_span (finite_range μ)) (aux_lem_26887 aux_sym_6060)).1.and (((aux_sym_6815 W red E E).2 σ z D₀ (aux_sym_53 f₀)).and (((aux_sym_6815 W red K K).2 σ _ D (aux_sym_53 f)).and
      (Eventually.and aux_sym_1573 ((red.mem K ω).and ((nz red aux_sym_3848).and ((eventually_all.2 fun i => red.mem K (algebraMap E K (z i))).and
        (eventually_all.2 fun i => red.mem K (μ i)))))))))))))).exists
  obtain ⟨j, hj⟩ : ∃ j, p = s * (j + 1) + 1 := by
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' pp.one_le).1 p1.symm
    have := pp.two_le
    rcases j with _ | j
    · omega
    · exact ⟨j, by omega⟩
  obtain ⟨h_step_8770, h_step_35887, -⟩ := aux_sym_4257
  obtain ⟨D', fr', -⟩ := aux_sym_9620
  obtain ⟨C₀, c₀⟩ := AuxNs5267.aux_sym_2504.aux_sym_646 _ _ _ σ _ h_step_8770 pp h_step_35887
  obtain ⟨C, c⟩ := AuxNs5267.aux_sym_2504.aux_sym_646 _ _ _ σ _ D' pp fr'
  refine top_le_iff.1 (top.ge.trans (aux_sym_1492.2.2 (le_top.trans (aux_sym_4680 (aux_sym_4713 (W E p) ∘ z) (aux_sym_4713 (W K p) ∘ μ) C c₀.gen c.lin
    ⟨_, (c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le)⟩ ?_
      (c := (aux_sym_4713 (W K p) ω ^ e) ^ (j + 1) * aux_sym_4713 (W K p) 1) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ n1)) ((aux_eq_lem_8509 (W := W K p)).trans_ne one_ne_zero)) _ fun α i => ?_))))
  · rw [range_comp, ← aux_sym_1323.1, top]
    intro x _
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := W K p) x
    exact subset_span ⟨a, trivial, aux_eq_lem_2952 a⟩
  have hb : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ u : Option ι, u.elim 1 μ ∈ W K p →
      aux_sym_4713 (W K p) ω ^ e * (∏ i, aux_sym_4713 (W K p) (algebraMap E K (z i)) ^ α i) * aux_sym_4713 (W K p) (u.elim 1 μ) ∈ aux_sym_2528 (W aux_sym_7787 p) (W K p) G := fun α l u q => by
    rw [← aux_eq_lem_16047 m1 q aux_sym_1112]
    exact aux_sym_9404 (hG α l u)
  have x := aux_sym_4065 C c (j + 1) 1 (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (aux_sym_9828 (aux_sym_2528 (W aux_sym_7787 p) (W K p) G) (aux_sym_4713 (W K p) ω ^ e) (aux_sym_4713 (W K p) (μ i))
    (fun i => aux_sym_4713 (W K p) (algebraMap E K (z i))) s (fun α l => by rw [← aux_eq_lem_8509 (W := W K p)]; exact hb α l none (one_mem _)) (fun α l => hb α l (some i) (aux_sym_9946 i)) j (fun i => α i)
    fun i => Nat.le_of_lt_succ ((α i).2.trans_eq hj)) (aux_sym_9404 (W := W aux_sym_7787 p) (W' := W K p) hH))
  refine subset_span (image_mono subset_span (mem_of_eq_of_mem (congrArg C ?_) x))
  rw [Finset.prod_congr rfl fun j _ => congrArg (· ^ (α j).1)
    (show algebraMap (AuxNs5267.aux_sym_2504.aux_sym_5292 (W E p)) (AuxNs5267.aux_sym_2504.aux_sym_5292 (W K p)) ((aux_sym_4713 (W E p) ∘ z) j) = aux_sym_4713 (W K p) (algebraMap E K (z j)) from o.aux_sym_2756.2 _), Function.comp_apply]
  ring

theorem aux_sym_5932 (lim : aux_sym_9017.AuxNs5132) (rel : aux_sym_9017.auxDef_3761) (aux_sym_5807 : aux_sym_9017.AuxNs4880) (aux_sym_7649 : aux_sym_9017.auxDef_12162) : AuxNs2186.cardDef_34 := by
  intro k K _ _ _ _ aux_sym_4889 σ _ _ z D f _ aux_sym_3939 c c0 ne m m0
  obtain ⟨g, aux_sym_1573, aux_sym_6713⟩ := (Submodule.ne_bot_iff _).1 ne
  replace aux_sym_1573 := aux_iff_lem_279.1 aux_sym_1573
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  classical
  let _ : Algebra aux_sym_7787 K := ((algebraMap k K).comp (algebraMap aux_sym_7787 k)).toAlgebra
  have : IsScalarTower aux_sym_7787 k K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨τ, _, t, aux_sym_3823⟩ := aux_decl_19 aux_sym_3939
  obtain ⟨aux_sym_9634, aux_sym_2622⟩ := aux_sym_9017.AuxNs2987.aux_sym_60 f.tb
  have := f.fin
  have : IsScalarTower aux_sym_7787 (adjoin k (range z)) K := .of_algebraMap_eq fun _ => rfl
  have h_step_43305 : AuxNs15 aux_sym_7787 (adjoin k (range z)) := AuxNs15.trans aux_sym_3939 aux_sym_9634
  have fK' : AuxNs15 aux_sym_7787 K := AuxNs15.trans aux_sym_3939 aux_sym_4889
  have := aux_sym_5923 h_step_43305
  have := aux_sym_5923 fK'
  obtain ⟨Z, h_step_29746, aux_sym_7014, aux_sym_619⟩ : ∃ Z : τ ⊕ σ → adjoin k (range z), IsTranscendenceBasis aux_sym_7787 Z ∧ (∀ i, algebraMap _ K (Z (.inl i)) = algebraMap k K (t i)) ∧
      (algebraMap _ K ∘ Z) ∘ Function.Embedding.inr = z := ⟨_, alg_hom_lem_93 aux_sym_3823 aux_sym_2622, fun _ => rfl, rfl⟩
  obtain ⟨D₀, f₀, -⟩ := (aux_sym_7649 aux_sym_7787 _ h_step_43305 _ Z h_step_29746).1
  obtain ⟨D₁, f₁, -⟩ := (aux_sym_7649 aux_sym_7787 K fK' _ (algebraMap _ K ∘ Z) (by
    rw [show algebraMap _ K ∘ Z = Sum.elim (algebraMap k K ∘ t) z from funext (Sum.forall.2 ⟨aux_sym_7014, congrFun aux_sym_619⟩)]
    exact alg_hom_lem_93 aux_sym_3823 f.tb)).1
  have r := (rel aux_sym_7787 k K _ σ _ D₁ D Function.Embedding.inr f₁ (by rw [aux_sym_619]; exact f) (Sum.forall.2 ⟨fun i _ => ⟨_, (aux_sym_7014 i).symm⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) (adjoin k (range z)) K) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨d, d0, l, hl⟩ := aux_sym_5807 k K σ _ z b fun i => f.tb.isAlgebraic_field.isAlgebraic _
  obtain ⟨W, red⟩ := AuxNs5267.aux_sym_9203.aux_lem_87 (k := aux_sym_7787)
  obtain ⟨s, hs⟩ : ∃ s, s = c * (l + 1) := ⟨_, rfl⟩
  have aux_sym_2767 : l < s := hs ▸ Nat.le_mul_of_pos_left _ c0
  obtain ⟨M, aux_sym_6060, aux_sym_3479, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) s 1 (span aux_sym_7787 (range fun q : (τ ⊕ σ → Fin (s + 1)) × Option (Fin n) =>
    g ^ (a * (l + 1)) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ (Nat.zero_lt_of_lt aux_sym_2767) (fg_span (finite_range _))
      (fg_span_singleton 1) D₁ f₁
  have top := aux_sym_2159 red f₀ f₁ (aux_decl_721 b d0) aux_sym_6713 (Nat.zero_lt_of_lt aux_sym_2767) aux_sym_6060 aux_sym_3479 (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩
  obtain ⟨x, aux_sym_4537, x0⟩ : ∃ x ∈ M, x ≠ 0 := by
    by_contra h
    exact bot_ne_top ((span_eq_bot.2 fun x aux_sym_4537 => by_contra fun n => h ⟨x, aux_sym_4537, n⟩).symm.trans top)
  refine ⟨x, x0, fun O o => ?_⟩
  have o' : aux_sym_10287 aux_sym_7787 O := o.aux_decl_44
  have h1 := aux_le_lem_338 z O
  have w : aux_sym_6738 D₁ O (s * a) (g ^ (a * (l + 1))) 1 := by
    have := ((r O o _ _ _).2 (aux_sym_1573 O o)).pow (a * (l + 1))
    rwa [one_pow, show a * (l + 1) * c = s * a by rw [hs]; ring] at this
  have hG := (span_le (p := submoduleDef_60 D₁ (s * a) (ht z O ^ (s * Fintype.card σ + l)) aux_sym_7787 o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (s + 1)) × Option (Fin n) =>
    show aux_sym_6738 D₁ O _ (g ^ (a * (l + 1)) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (a * (l + 1)))]
      refine w.smul ?_
      simp only [map_mul, map_prod, map_pow]
      refine card_prod_le_lem_4 h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (aux_sym_7014 i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun aux_sym_619 i)).trans_le (aux_le_lem_7029 z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (aux_le_lem_7029 b O i))).trans (hl O o.2))
  obtain ⟨β, -, h_step_31829, hβ⟩ := aux_ne_zero_lem_662 z O
  refine (r O o _ _ _).1 ((lm O o' a (β ^ (Fintype.card σ + 1)) (pow_ne_zero _ h_step_31829) ?_ x aux_sym_4537).mono (by rw [map_pow, hβ]))
  rw [map_pow, hβ, ← pow_mul, pow_one, one_mul]
  have lt : s * Fintype.card σ + l < (Fintype.card σ + 1) * s := by rw [add_mul, mul_comm s, one_mul]; exact Nat.add_lt_add_left aux_sym_2767 _
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, pow_lt_pow_right₀ h lt, fun y q => hG q⟩
  refine .inr ⟨fun y q => aux_sym_6738.mono (hG q) (pow_le_pow_right' h1 lt.le), fun y q => aux_sym_6738.mono ((span_le (p := submoduleDef_60 D₁ _ 1 aux_sym_7787 o'.2)).2 (singleton_subset_iff.2 ?_) q) (one_le_pow₀ h1)⟩
  have u : aux_sym_6738 D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((aux_le_lem_7029 z O i).trans h.ge), by
    rw [show aux_sym_7980 D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := ((r O o _ _ _).2 u).pow (a + 1)
  rw [mul_one, one_pow, one_pow] at v
  exact v
end AuxNs2186.AuxNs490
