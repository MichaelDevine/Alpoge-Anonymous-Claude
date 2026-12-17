import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule5

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs5053
open Submodule Set Filter
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528 aux_sym_1872 aux_sym_646)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22 aux_sym_6199 aux_sym_6815)
open AuxNs5267.aux_sym_9203.aux_sym_10644 (aux_iff_lem_1205 prod_eq_lem_56)
open AuxNs5267.aux_sym_9203.aux_sym_3759 (alg_hom_eq_lem_127 aux_lem_27184 eventually_prod_eq_of_submodule_lem prime_eventually_lem prod_mem_of_submodule_finset_lem_2 aux_eq_lem_8509)
open AuxNs5946 (aux_sym_7787)
theorem aux_decl_221 {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {O : ValuationSubring K} {m m' : ℕ} {g : K}
    {γ γ' : O.ValueGroup} (a : aux_sym_6738 D O m g γ) (e : m = m') (l : γ ≤ γ') : aux_sym_6738 D O m' g γ' := e ▸ a.mono l
theorem aux_sym_373 {c c' q m : ℕ} (a : c ≤ c' + 1) (b : (q + 1) * (m + 2) ≤ c') : c * (m + 1) + q * (m + 2) < c' * (m + 2) := by
  nlinarith [Nat.mul_le_mul_right (m + 1) a]
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra aux_sym_7787 Ω] [Algebra Ω R] [Algebra aux_sym_7787 R] [Algebra Ω L] [Algebra aux_sym_7787 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I] {W : aux_sym_7879 aux_sym_7787} {ι : I → R →ₐ[Ω] L} [IsScalarTower aux_sym_7787 Ω R] [IsScalarTower aux_sym_7787 Ω L] [aux_sym_7723 aux_sym_7787 Ω] [aux_sym_7723 aux_sym_7787 R] [aux_sym_7723 aux_sym_7787 L]
theorem aux_sym_110 (hW : aux_sym_22 W) (t : τ → Ω) {M 𝒦 B : Submodule aux_sym_7787 L} (aux_sym_6060 : M.FG) (h_step_7539 : 𝒦.FG) (hB : B = span aux_sym_7787 (insert 1 (range (algebraMap Ω L ∘ t)))) (m q N i : ℕ) :
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W aux_sym_7787 p) (W L p)] [aux_sym_9773 (W Ω p) (W L p)] j J, p = (m + 2) * j + (1 + (m + 2) * (N + i)) → J + N = (m + 1) * (j + (N + i)) + 1 →
      aux_sym_2528 (W aux_sym_7787 p) (W L p) (M ^ (m + 1) * B ^ (q * (m + 2))) ^ j * aux_sym_2528 _ _ (M ^ (1 + (N + i) * m) * 𝒦 * B ^ (q * (m + 2) * (N + i))) =
      span (aux_sym_5292 (W aux_sym_7787 p)) (insert 1 (range (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W L p)) ∘ aux_sym_4713 _ ∘ t))) ^ (q * (p - 1)) * (aux_sym_2528 _ _ M ^ (J - i) * aux_sym_2528 _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have aux_sym_10569 : B.FG := hB ▸ fg_span f
  have mu := fun U U' a b => ((aux_sym_6199 W hW aux_sym_7787 L).2.2.2 U U' a b).1
  filter_upwards [mu _ _ (aux_sym_6060.pow (m + 1)) (aux_sym_10569.pow (q * (m + 2))), mu _ _ ((aux_sym_6060.pow (1 + (N + i) * m)).mul h_step_7539) (aux_sym_10569.pow (q * (m + 2) * (N + i))), mu _ _ (aux_sym_6060.pow (1 + (N + i) * m)) h_step_7539,
    eventually_eq_of_submodule_lem hW aux_sym_6060 (m + 1), eventually_eq_of_submodule_lem hW aux_sym_6060 (1 + (N + i) * m), eventually_eq_of_submodule_lem hW aux_sym_10569 (q * (m + 2)), eventually_eq_of_submodule_lem hW aux_sym_10569 (q * (m + 2) * (N + i)), (aux_sym_6199 W hW aux_sym_7787 L).2.2.1 _ f]
    with p a1 a2 a3 aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 c _ _ j J hp aux_sym_5952
  have e1 : p - 1 = (m + 2) * (j + (N + i)) := Nat.sub_eq_of_eq_add (hp.trans (by ring))
  have e2 : J - i = (m + 1) * j + (1 + (N + i) * m) := Nat.sub_eq_of_eq_add (Nat.add_right_cancel (aux_sym_5952.trans (by ring : _ = (m + 1) * j + (1 + (N + i) * m) + i + N)))
  have aux_sym_7858 : aux_sym_2528 (W aux_sym_7787 p) (W L p) B = span (aux_sym_5292 (W aux_sym_7787 p)) (insert 1 (range (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W L p)) ∘ aux_sym_4713 _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, aux_eq_lem_8509, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (alg_hom_eq_lem_127 _ _).symm)
  rw [e1, e2, a1.1, a2.1, a3.1, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7858]
  exact aux_sym_299 _ _ _ _ _ _ _
theorem aux_sym_62 (aux_sym_8058 : submoduleAlgHomCardDef) (lim : AuxNs5132) (hW : aux_sym_22 W) {t : τ → Ω} {y : κ → R} {D₀ D₁ D₂} (f₀ : AuxStruct153 (k := aux_sym_7787) t D₀) (f₁ : AuxStruct153 (k := aux_sym_7787) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : AuxStruct153 (k := aux_sym_7787) (Z t y ι) D₂) (un : ∀ D, AuxStruct153 (k := aux_sym_7787) (Z t y ι) D → D = D₂) {V K : Submodule Ω R} {M 𝒦 : Submodule aux_sym_7787 L} (aux_sym_3082 : V.FG) (aux_sym_4889 : K.FG) (aux_sym_6060 : M.FG)
    (h_step_7539 : 𝒦.FG) {m N i c c' l : ℕ} {b : Fin l → Ω} (hb : range t ⊆ range b)
    (aux_sym_9845 : aux_sym_9184 W t y (m + 2) N fun p _ C J => ∀ g ∈ aux_sym_2528 (W Ω p) (W R p) V ^ (J - i) * aux_sym_2528 _ _ K, C g ∈ aux_sym_2528 (W Ω p) (W R p) V) (h_step_45517 : span Ω (𝒦 : Set L) = pm ι K)
    (h_step_28793 : ∀ g ∈ 𝒦, aux_sym_8606 aux_sym_7787 t y ι ((m + 2) * (N + i)) c' b g) (hM : ∀ g ∈ M, aux_sym_8606 aux_sym_7787 t y ι (m + 2) c b g ∧ g ∈ pm ι V) : ∃ M' : Submodule aux_sym_7787 L, M'.FG ∧
      (∀ g ∈ M', aux_sym_8606 aux_sym_7787 t y ι (m + 2) (max (c - 1) ((Fintype.card τ + 1) * (m + 2))) b g ∧ g ∈ pm ι V) ∧
      aux_sym_9184 W t y (m + 2) N fun p _ C J => ∀ F ≤ aux_sym_2528 (W Ω p) (W R p) V, ∀ F' ≤ aux_sym_2528 (W Ω p) (W R p) V, AuxNs3403 p (aux_sym_4713 _ ∘ y) C (F ^ (J - i) * aux_sym_2528 _ _ K) F' →
        AuxNs4273 W ι p (aux_decl_159 W V p F) M → AuxNs4273 W ι p (aux_decl_159 W V p F') M' := by
  obtain ⟨B, hB⟩ : ∃ B, B = span aux_sym_7787 (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  have aux_sym_10569 : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have aux_sym_10871 := aux_sym_110 hW t aux_sym_6060 h_step_7539 hB m (Fintype.card τ) N i
  have cr := aux_sym_1814 aux_sym_8058 hW f₀ f₁ f₂
  obtain ⟨M', h_step_28312, h_step_34016, aux_sym_6281, val⟩ := lim W hW L _ (Z t y ι) (m + 2) (1 + (m + 2) * (N + i)) _ _ (Nat.succ_pos _) ((aux_sym_6060.pow (m + 1)).mul (aux_sym_10569.pow (Fintype.card τ * (m + 2))))
    (((aux_sym_6060.pow (1 + (N + i) * m)).mul h_step_7539).mul (aux_sym_10569.pow (Fintype.card τ * (m + 2) * (N + i)))) D₂ f₂
  unfold aux_sym_9184 at aux_sym_9845 ⊢
  have h_step_731 := aux_sym_6281 Ω (pm ι V) (prod_mem_of_submodule_finset_lem_2 Finset.univ fun i => aux_sym_3082.map (ι i).toLinearMap) (by
    unfold AuxNs5267.aux_sym_9203.aux_sym_8606
    filter_upwards [eventually_nonempty_lem Ω R L hW, hom ι hW, cr, aux_sym_10871, aux_sym_9845, alg_hom_eventually_eq_of_submodule_lem ι hW aux_sym_3082, alg_hom_eventually_eq_of_submodule_lem ι hW aux_sym_4889, eventually_eq_of_submodule_lem_2 Ω hW h_step_7539] with p o hm cr aux_sym_10871 aux_sym_9845 bV aux_sym_9925 aux_sym_3409 _ C' hC' j r hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    obtain rfl := Finset.mem_singleton.1 hr
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := aux_sym_8248 (W aux_sym_7787 p) (W Ω p) (W L p)
    have aux_sym_5952 : (m + 1) * j + (1 + (N + i) * m) + i + N = (m + 1) * (j + (N + i)) + 1 := by ring
    have a := (sec ι' h C C' hC hC' _ _ (aux_sym_9845 C (j + (N + i)) _ hC (hp.trans (by ring)) aux_sym_5952)).1 g (aux_sym_216 ι' (aux_sym_4713 _ ∘ t) (M := aux_sym_2528 (W aux_sym_7787 p) (W L p) M)
      ((span_le.2 fun a x => by
        obtain ⟨g, a1, a2, a3⟩ := aux_iff_lem_1205.1 x
        exact aux_iff_lem_1205.2 ⟨g, (hM g a1).2, a2, a3⟩).trans (bV ι' h).le) (Eq.trans aux_sym_3409 (by rw [h_step_45517]; exact aux_sym_9925 ι' h)) ((aux_sym_10871 j _ hp aux_sym_5952).le hg))
    obtain ⟨g', a1, -, a2⟩ := aux_iff_lem_1205.1 ((bV ι' h).ge a)
    exact ⟨g', a1, a2⟩)
  refine ⟨M', h_step_28312, fun g hg => ⟨fun D aux_sym_9992 O aux_sym_8177 => ?_, h_step_731 hg⟩, ?_⟩
  · rw [un D aux_sym_9992]
    obtain ⟨β, -, h_step_31829, hβ⟩ := aux_ne_zero_lem_662 (algebraMap Ω L ∘ b) O
    have h1 := aux_le_lem_338 (algebraMap Ω L ∘ b) O
    have aux_sym_2996 : M ≤ submoduleDef_60 D₂ (m + 2) (ht (algebraMap Ω L ∘ b) O ^ c) aux_sym_7787 aux_sym_8177.2 := fun g x => (hM g x).1 D₂ f₂ O aux_sym_8177
    have h_step_42480 : 𝒦 ≤ submoduleDef_60 D₂ ((m + 2) * (N + i)) (ht (algebraMap Ω L ∘ b) O ^ c') aux_sym_7787 aux_sym_8177.2 := fun g x => h_step_28793 g x D₂ f₂ O aux_sym_8177
    have aux_sym_2081 : B ≤ submoduleDef_60 D₂ 0 (ht (algebraMap Ω L ∘ b) O) aux_sym_7787 aux_sym_8177.2 := hB.le.trans (span_le.2 (by
      rintro _ (rfl | ⟨a, rfl⟩)
      · exact aux_sym_7083.2 ((map_one _).trans_le h1)
      · obtain ⟨x, e⟩ := hb ⟨a, rfl⟩
        have := aux_le_lem_7029 (algebraMap Ω L ∘ b) O x
        rw [Function.comp_apply, e] at this
        exact aux_sym_7083.2 this))
    have aG := aux_le_lem_6657 (aux_le_lem_6545 aux_sym_2996 (m + 1)) (aux_le_lem_6545 aux_sym_2081 (Fintype.card τ * (m + 2)))
    have aH := aux_le_lem_6657 (aux_le_lem_6657 (aux_le_lem_6545 aux_sym_2996 (1 + (N + i) * m)) h_step_42480) (aux_le_lem_6545 aux_sym_2081 (Fintype.card τ * (m + 2) * (N + i)))
    have nm := aux_sym_373 (c := c) (q := Fintype.card τ) (m := m) (c' := max (c - 1) ((Fintype.card τ + 1) * (m + 2))) (Nat.le_add_of_sub_le (le_max_left _ _)) (le_max_right _ _)
    show aux_sym_6738 D₂ O (m + 2) g (ht (algebraMap Ω L ∘ b) O ^ max (c - 1) ((Fintype.card τ + 1) * (m + 2)))
    generalize max (c - 1) ((Fintype.card τ + 1) * (m + 2)) = e at nm ⊢
    generalize ht (algebraMap Ω L ∘ b) O = h at aG aH h1 hβ ⊢
    have aux_sym_6589 : O.valuation (β ^ e) = h ^ e := by rw [map_pow, hβ]
    refine aux_decl_221 (val O aux_sym_8177 (m + 1) (β ^ e) (pow_ne_zero _ h_step_31829) ?_ g hg) rfl aux_sym_6589.le
    rw [aux_sym_6589]
    rcases h1.eq_or_lt with rfl | u
    · exact .inr ⟨fun g x => aux_decl_221 (aG x) (by ring) (by simp), fun g x => aux_decl_221 (aH x) (by ring) (by simp)⟩
    · refine .inl ⟨_, ?_, fun g x => aux_decl_221 (aG x) (by ring) le_rfl⟩
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact pow_lt_pow_right₀ u nm
  · unfold AuxNs5267.aux_sym_9203.aux_sym_8606 at h_step_34016
    filter_upwards [eventually_nonempty_lem Ω R L hW, hom ι hW, cr, aux_sym_10871, alg_hom_eventually_eq_of_submodule_lem ι hW aux_sym_4889, eventually_eq_of_submodule_lem_2 Ω hW h_step_7539, h_step_34016, (eventually_ge_atTop (1 + (m + 2) * (N + i))).filter_mono (inf_le_left : aux_sym_8188 ≤ atTop)]
      with p o hm cr aux_sym_10871 aux_sym_9925 aux_sym_3409 aux_sym_7426 ge _ C j J hC hp aux_sym_5952 F lF F' h_step_45442 on sp _ T hT
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show N + i ≤ j from Nat.le_of_mul_le_mul_left (show (m + 2) * (N + i) ≤ (m + 2) * j by omega) (Nat.succ_pos _))
    obtain ⟨ι', h, h'⟩ := hm
    obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
    have := aux_sym_8248 (W aux_sym_7787 p) (W Ω p) (W L p)
    obtain rfl : T = pm ι' F' := hT.trans (prod_eq_of_submodule_alg_hom_lem h h' h_step_45442)
    have hp' : p = (m + 2) * j + (1 + (m + 2) * (N + i)) := hp.trans (by ring)
    obtain ⟨M₀, l₀, e₀⟩ : ∃ M₀ ≤ aux_sym_2528 (W aux_sym_7787 p) (W L p) M, span (aux_sym_5292 (W Ω p)) (M₀ : Set (aux_sym_5292 (W L p))) = pm ι' F :=
      ⟨(pm ι' F).restrictScalars _ ⊓ aux_sym_2528 _ _ M, inf_le_right, le_antisymm (span_le.2 fun _ a => a.1)
        ((sp (pm ι' F) (prod_eq_of_submodule_alg_hom_lem h h' lF).symm).trans (span_mono fun a x => ⟨x.1, subset_span x.2⟩))⟩
    have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (M₀ ^ (J - i) * aux_sym_2528 _ _ 𝒦) on.2 (by rw [submodule_eq_lem_33, e₀, aux_sym_3409, h_step_45517, aux_sym_9925 ι' h, eq_of_submodule_lem_52])
    refine e1.ge.trans (span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), aux_sym_7426 C' hC' j _ (Finset.mem_singleton_self _) hp' g
      ((aux_sym_10871 j J hp' aux_sym_5952).ge (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' l₀ _) le_rfl) hg))⟩
end
theorem aux_sym_412 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (pow : aux_sym_9017.auxDef_12860) (aux_sym_8058 : aux_sym_9017.submoduleAlgHomCardDef) (lim : aux_sym_9017.AuxNs5132) : aux_sym_9017.submoduleEventuallyCardDef_2 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_24963 tb aux_sym_4243 aux_sym_3431 _ W hW I _ _ L _ _ _ _ ι aux_sym_9569 V M aux_sym_3082 aux_sym_6060
  have := aux_sym_7755 aux_sym_7787 Ω
  obtain ⟨fL, -, -, h_step_43351, -⟩ := pow.2 Ω R aux_sym_4243.fg aux_sym_3431 L I ι aux_sym_9569
  have aux_sym_10732 := AuxNs15.trans h_step_24963 aux_sym_4243.fg
  replace fL := AuxNs15.trans h_step_24963 fL
  have := aux_sym_5923 h_step_24963
  have := aux_sym_5923 aux_sym_10732
  have := aux_sym_5923 fL
  obtain ⟨⟨D₀, f₀, -⟩, -⟩ := aux_sym_7649 aux_sym_7787 Ω h_step_24963 τ t tb
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := aux_sym_7649 aux_sym_7787 R aux_sym_10732 _ _ (alg_hom_lem_93 tb aux_sym_4243.tb)
  obtain ⟨⟨D₂, f₂, un⟩, -⟩ := aux_sym_7649 aux_sym_7787 L fL _ (Z t y ι) (alg_hom_lem_93 tb (h_step_43351 κ y aux_sym_4243.tb))
  refine ⟨fun E lE aux_sym_8077 => ?_, fun m hm N ρ c l b K 𝒦 hb aux_sym_9845 hK hM => ?_⟩
  · obtain ⟨s, rfl⟩ := aux_sym_6060
    rw [span_span_of_tower] at aux_sym_8077
    filter_upwards [hom ι hW, alg_hom_eventually_eq_of_submodule_lem ι hW (aux_sym_3082.of_le lE), (aux_sym_6199 W hW Ω L).2.2.1 s s.finite_toSet] with p hm aux_sym_2622 bs _ _ T hT
    obtain ⟨ι', h, h'⟩ := hm
    obtain rfl : T = span _ (aux_sym_4713 (W L p) '' s) := hT.trans ((prod_eq_of_submodule_alg_hom_lem h h' (show aux_sym_2528 _ _ E ≤ aux_sym_2528 _ _ V from span_mono (image_mono lE))).trans
      ((aux_sym_2622 ι' h).symm.trans ((congrArg _ aux_sym_8077.symm).trans bs.1)))
    exact span_mono fun a x => ⟨subset_span x, image_mono subset_span x⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m from hm)
    have le := fun i : Fin (ρ + 1) => Nat.lt_succ_iff.1 i.2
    choose c' hc using fun i : Fin (ρ + 1) => (hK i (le i)).2.2.2
    unfold AuxNs2883 aux_sym_9184 at aux_sym_9845
    choose M' a1 a2 a3 using fun i : Fin (ρ + 1) => aux_sym_62 aux_sym_8058 lim hW f₀ f₁ f₂ un aux_sym_3082 (hK i (le i)).1 aux_sym_6060 (hK i (le i)).2.1 (m := m) (N := N) (i := i) hb
      (by
        unfold aux_sym_9184
        filter_upwards [aux_sym_9845] with p h _ C j J x y z using h C j J x y z i (le i)) (hK i (le i)).2.2.1 (hc i) hM
    refine ⟨⨆ i, M' i, fg_iSup _ a1, fun g hg => ?_, ?_⟩
    · have : ⨆ i, M' i ≤ submoduleAlgHomIInfDef aux_sym_7787 (m + 2) t y ι (max (c - 1) ((Fintype.card τ + 1) * (m + 2))) b ⊓ (pm ι V).restrictScalars aux_sym_7787 :=
        iSup_le fun i g x => ⟨aux_iff_lem_545.2 (a2 i g x).1, (a2 i g x).2⟩
      exact ⟨aux_iff_lem_545.1 (this hg).1, (this hg).2⟩
    · unfold aux_sym_9184 at a3 ⊢
      filter_upwards [eventually_all.2 a3] with p h _ C j J x y z i hi F lF F' h_step_45442 on sp _ T hT
      exact (h ⟨i, Nat.lt_succ_of_le hi⟩ C j J x y z F lF F' h_step_45442 on sp T hT).trans (span_mono fun a u => ⟨u.1, u.2.imp fun _ v => ⟨mem_iSup_of_mem _ v.1, v.2⟩⟩)
end aux_sym_9017.AuxNs5053
