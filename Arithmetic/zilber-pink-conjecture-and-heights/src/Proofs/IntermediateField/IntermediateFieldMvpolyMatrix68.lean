import Proofs.MvPolynomial.MvpolyMatrixSubfield5
import Proofs.NumberField.NumberFieldMvpolyFinrankLe70
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldLe4
import Proofs.MvPolynomial.MvpolyPolyMatrixEq4

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_604
open aux_sym_9078 MvPolynomial Finset AuxNs893 aux_sym_3620 aux_sym_3620.U.AuxNs6788

theorem aux_sym_4711 {A κ : Type} {θ : A → κ → ℂ} {w ω : ℕ} {W : Set A} (h : aux_sym_6401 θ w ω W) : AuxNs6861 θ w ω W := fun c =>
  let ⟨_, P, p1, p2, ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, aux_sym_838⟩, aux_sym_2364⟩ := h c; ⟨P, p2, ⟨⟨k, aux_sym_5336.trans (Nat.cast_le.1 p1), aux_sym_5555⟩, aux_sym_838⟩, aux_sym_2364⟩

theorem top (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (l : aux_sym_3875) (g r M : ℕ) (lm : aux_sym_8736 g M) : aux_sym_8288 M (aux_sym_10858 g r) := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  obtain ⟨𝔭, -, h⟩ := (l.fld_1691 g r).2.1
  obtain ⟨a, b, -⟩ := h _ ((l.fld_558 g r).2.1 τ hτ 0 0 Matrix.isSymm_zero).1
  have s := (lm.aux_sym_6591 r 𝔭 _ a).1
  rw [b] at s
  obtain ⟨T, -, e⟩ := s.1
  exact (Set.Subset.antisymm (fun _ m => (e.le m).1) fun p m => ⟨1, one_mem _, p, m, (aux_sym_5125.aux_eq_lem_2299 aux_sym_1247 p).symm⟩ :
    aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_10858 g r) = aux_sym_10858 g r) ▸ s

theorem aux_sym_8235 (fx : aux_sym_4831) (l1 : AuxNs382) (l : aux_sym_3875) (aux_sym_5355 : aux_sym_2832.auxDef_229) : AuxNs6788 := by
  rintro g r M b f lv hb hn hd f1 aux_sym_1305 aux_sym_8905 δ V ⟨𝒢, g1, hV⟩
  obtain ⟨⟨𝒯, hM⟩, -⟩ := aux_sym_5355 g r M _ _ lv.good
  have hE := A.card_lem_120 fx hM (top l1 fx.fld_1768 l g r M lv) (Nat.add_le_add_right hn 2) (A.AuxNs6861.mono hd (Nat.le_add_right b 2))
  have aux_sym_8407 : (b + 2) ^ A.aux_sym_2730 (Fintype.card (aux_sym_3063 g r M)) + 1 ≤ E 1 b := aux_sym_10407 hb (Le.add (Le.pow (Le.add (.aux_decl_256 le_rfl) .aux_sym_373)
    (Le.mul (Le.pow .aux_sym_373 (Le.mul (Le.add (.aux_decl_256 hn) .aux_sym_373) (Le.add (.aux_decl_256 hn) .aux_sym_373))) (Le.pow (Le.add (.aux_decl_256 hn) .aux_sym_373) .aux_sym_373))) .aux_sym_373)
  generalize (b + 2) ^ A.aux_sym_2730 (Fintype.card (aux_sym_3063 g r M)) = b₀ at hE aux_sym_8407
  have e := Fintype.equivFin (aux_sym_3063 g r M)
  generalize Fintype.card (aux_sym_3063 g r M) = n at e hn
  have h_step_34432 : Monotone fun e => f (E 1 e) := fun _ _ h => f1 (aux_le_lem_7464 1 h)
  have f2 : ∀ x, x ≤ f (E 1 x) := fun x => (aux_le_lem_6896 1 x).trans (aux_sym_1305 _)
  have aux_sym_6691 := aux_le_lem_6896 1 b
  have u := aux_sym_373 hb hn h_step_34432 f2 (aux_sym_6691.trans (Nat.le_add_left _ δ))
  have aux_sym_3389 : 65536 ≤ b := hb
  have sY : ∀ W, aux_sym_4123 M V W → W ⊆ aux_sym_10858 g r := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun W (h : aux_sym_4123 M V W) => aux_decl_194 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f (E 1 d) → 1 ≤ d → (∀ W, aux_sym_4123 M V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f (E 1 d) ∧ (∀ F ∈ Fs, AuxNs3786.aux_sym_7508 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f (E 1 d))
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | aux_sym_4123 M V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 aux_sym_6438 =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, aux_sym_6438 W h l⟩⟩
  obtain ⟨t1, t2, aux_sym_9222⟩ := AuxNs3786.aux_lem_14579 (AuxNs3786.aux_lem_3640 AuxNs3786.AuxNs1677 AuxNs3786.AuxNs3448) n (δ + E 1 b) ⊤ (fun e => f (E 1 e))
    (q '' {W | aux_sym_4123 M V W}) (by omega) (by omega) h_step_34432 f2 (Set.forall_mem_image.2 aux_sym_1323) fun d p hd hp hR => by
      by_cases ex : ∃ W, aux_sym_4123 M V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, aux_sym_3055, aux_sym_2416⟩ := ex
      obtain ⟨τ, hτ⟩ := aux_sym_3055.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := aux_sym_118 fx hM hE (aux_sym_8407.trans ((Nat.le_add_left _ _).trans hd)) e hp hR hτ (sY _ aux_sym_3055 hτ) aux_sym_2416.le
        (aux_sym_4257 _ aux_sym_3055)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (aux_sym_1492 W h) (aux_sym_4257 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, -⟩, ⟨σ, s1, s2⟩, aux_sym_7098⟩ := aux_sym_8905 _ V' v1 (A.AuxNs6861.mono (aux_sym_4711 v3) (aux_le_lem_6896 1 d))
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k aux_sym_5555).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (aux_sym_5555.totalDegree_le.trans aux_sym_5336)) (by omega) fun W h l => (aux_sym_4257 W h Θ k aux_sym_5555).2 ?_
        have c1 : W ⊆ V' := of_complex_lem_571 v1.1 h.1.1 fun Q k a b => (aux_sym_4257 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine aux_sym_7098 W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (aux_sym_8340 (aux_sym_1492 W h) (aux_sym_4257 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, aux_sym_5555⟩, -⟩ := g1 P a
        exact (v2 P k aux_sym_5555).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (aux_sym_5555.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (aux_sym_4257 W h P k aux_sym_5555).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, aux_sym_8288 M W → aux_sym_8288 M W' → AuxNs346 (co M) e r W → AuxNs346 (co M) e r W' → W = W' := fun a b c d =>
    (of_complex_lem_571 b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (of_complex_lem_571 a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | aux_sym_4123 M V W} := fun W h W' h' z => eq h.1 h'.1 (aux_sym_4257 W h) (z ▸ aux_sym_4257 W' h')
  have aux_sym_8753 : δ + E 1 b ≤ (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f (E 1 e)))
    (fun e => (f2 e).trans (aux_le_lem_6896 1 _)) (Nat.zero_le (b + 2)) (δ + E 1 b)
  generalize (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) = ω at u aux_sym_8753 ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := aux_sym_118 fx hM hE (aux_sym_8407.trans ((Nat.le_add_left _ _).trans aux_sym_8753)) e (aux_sym_1323 W h) (AuxNs3786.R.of_mvpoly_ideal_lem_37
    ((Nat.le_self_pow (by positivity) _).trans u) (aux_sym_9222 _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (aux_sym_4257 W h)
  · exact absurd (a3 _ W (sY W h) (aux_sym_1492 W h) (aux_sym_4257 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (aux_sym_4257 W h) v2
    exact aux_sym_4711 v3

theorem aux_eq_lem_2414 {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ) (h : ∀ p i, θ' p i = θ p (e i)) (K : Set ℂ) :
    F.mvpolyComplexCoeffDef_14 θ' K = F.mvpolyComplexCoeffDef_14 θ K := by
  have k : ∀ {κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ), (∀ p i, θ' p i = θ p (e i)) →
      F.mvpolyComplexCoeffDef_14 θ' K ⊆ F.mvpolyComplexCoeffDef_14 θ K := by
    rintro κ κ' θ θ' e h _ ⟨k, P, a, b, rfl⟩
    refine ⟨k, rename e P, a.rename_isHomogeneous, fun m => ?_, _root_.funext fun p => by
      rw [eval_rename]; exact congrArg (eval · P) (_root_.funext (h p))⟩
    obtain ⟨m, rfl⟩ := Finsupp.mapDomain_surjective e.surjective m
    rw [coeff_rename_mapDomain _ e.injective]; exact b m
  exact (k e h).antisymm (k e.symm fun p i => by rw [h, e.apply_symm_apply])
theorem of_complex_lem_849 {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ) (h : ∀ p i, θ' p i = θ p (e i)) {w ω : ℕ}
    {W : Set A} (d : AuxNs6861 θ' w ω W) : AuxNs6861 θ w ω W := fun c =>
  let ⟨P, a, b, z⟩ := d (e.symm ∘ c)
  ⟨P, a, b, fun p m => (congrArg (eval · P) (_root_.funext fun i => by simp [h])).trans (z p m)⟩
theorem aux_eq_lem_8080 (l : aux_sym_3875) (b : aux_sym_10213) {g r M R : ℕ} (lm : aux_sym_8736 g M) (h_step_33566 : aux_sym_6058 R) (aux_sym_8806 : aux_sym_9622 g r M R) :
    ∃ (D : AuxNs462 g r M ⊥) (e : Fin D.n ≃ aux_sym_3063 g r M), AuxNs2627 D (E 1 R) ∧ ∀ T i, D.θ T i = co M T (e i) := by
  obtain ⟨⟨𝒯, hM⟩, -⟩ := b.aux_sym_4840 g r M _ _ lm.good
  obtain ⟨D, e, d1, d2⟩ := AuxNs893.aux_sym_220.aux_lem_26175 l.fld_1691 (b.aux_sym_9596 g r M _ _ lm.good) hM
  refine ⟨D, e, ⟨⟨aux_sym_8806.1.trans (aux_le_lem_6896 1 R), aux_sym_8806.2.trans (aux_le_lem_6896 1 R)⟩, (AuxNs893.aux_sym_220.aux_le_lem_4261 (δ := 0) h_step_33566 (Nat.le_of_add_right_le aux_sym_8806.2)
    (Nat.le_of_add_left_le aux_sym_8806.2) ((aux_le_lem_6896 95 M).trans aux_sym_8806.1) (Nat.zero_le _) ?_).1,
    fun i => (d1 i).trans_le (le_trans (by norm_num) (h_step_33566.E 1)), bot_le⟩, d2⟩
  exact ((Fintype.card_fin _).symm.trans (Fintype.card_congr e)).trans_le (AuxNs893.aux_sym_220.card_lem_145 g r M)

theorem box (σ : Type) [Fintype σ] (Z : ℕ) : ∃ s : Finset (MvPolynomial σ ℤ),
    s.card ≤ (2 ^ Z + 1 + 2 ^ Z) ^ (Z + 1) ^ Fintype.card σ ∧ ∀ f, aux_sym_8115 Z f → f ∈ s := by
  classical
  let φ : MvPolynomial σ ℤ → (σ → Fin (Z + 1)) → ℤ := fun f m => f.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  have inj : Set.InjOn φ {f | aux_sym_8115 Z f} := fun f hf f' hf' h => MvPolynomial.ext _ _ fun m => by
    by_cases z : ∀ i, m i < Z + 1
    · simpa [φ] using congrFun h fun i => ⟨m i, z i⟩
    · obtain ⟨i, hi⟩ := not_forall.1 z
      have : ∀ f : MvPolynomial σ ℤ, aux_sym_8115 Z f → f.coeff m = 0 := fun f h => by_contra fun n => hi (Nat.lt_succ_of_le
        ((monomial_le_degreeOf i (mem_support_iff.2 n)).trans ((degreeOf_le_totalDegree f i).trans h.1)))
      rw [this f hf, this f' hf']
  have mp : ∀ f ∈ {f | aux_sym_8115 Z f}, φ f ∈ ((Fintype.piFinset fun _ => Icc (-2 ^ Z : ℤ) (2 ^ Z) :
      Finset ((σ → Fin (Z + 1)) → ℤ)) : Set ((σ → Fin (Z + 1)) → ℤ)) :=
    fun f h => mem_coe.2 <| Fintype.mem_piFinset.2 fun m => mem_Icc.2 (abs_le.1 (h.2 _))
  have fin := Set.Finite.of_injOn mp inj (finite_toSet _)
  refine ⟨fin.toFinset, ?_, fun f h => fin.mem_toFinset.2 h⟩
  rw [← Set.ncard_eq_toFinset_card _ fin]
  refine (Set.ncard_le_ncard_of_injOn φ mp inj (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin, Int.card_Icc]
  exact Nat.pow_le_pow_left (Int.toNat_le.2 (by push_cast; omega)) _

theorem aux_le_lem_4275 {R w : ℕ} (h_step_33566 : aux_sym_6058 R) (hw : w ≤ R) :
    (R + R * (w + 2)) * (2 ^ R + 1 + 2 ^ R) ^ (R + 1) ^ (w + 2) ≤ E 1 R := by
  have a : ∀ i, Le i R R := fun _ => Le.aux_decl_256 le_rfl
  have c : ∀ i, Le (i + 1) R (w + 2) := fun _ => Le.add (.aux_decl_256 hw) .aux_sym_373
  have d : ∀ i, Le (i + 2) R (2 ^ R) := fun i => Le.pow .aux_sym_373 (a i)
  have h : Le 7 R _ := ((a 5).add ((a 4).mul (c 3))).mul
    ((((d 0).add (Le.aux_sym_373 (a := 1))).add (d 1)).pow (((a 1).add (Le.aux_sym_373 (a := 1))).pow (c 1)))
  exact aux_sym_10407 h_step_33566 h.mono

theorem aux_sym_403 (l : aux_sym_3875) (b : aux_sym_10213) (p2 : aux_sym_3096.aux_sym_3199) : aux_sym_9505 := by
  intro z g M lv lm r w R aux_sym_8806 hw
  classical
  have h_step_33566 : aux_sym_6058 R := (lv.aux_decl_868.E 95).mono aux_sym_8806.1
  obtain ⟨D, e, aux_sym_1480, d2⟩ := aux_eq_lem_8080 l b lm h_step_33566 aux_sym_8806
  obtain ⟨s₀, s1, s2⟩ := box (Fin (w + 2)) R
  obtain ⟨s, aux_sym_7098, aux_sym_9858⟩ : ∃ s : Finset (MvPolynomial (Fin (w + 2)) ℤ), s.card ≤ s₀.card ∧
      ∀ f, f ∈ s ↔ f ≠ 0 ∧ aux_sym_8115 R f ∧ ∃ k, f.IsHomogeneous k :=
    ⟨s₀.filter _, card_filter_le _ _, fun f => mem_filter.trans (and_iff_right_of_imp fun h => s2 f h.2.1)⟩
  choose! k hk using fun f (h : f ∈ s) => ((aux_sym_9858 f).1 h).2.2
  let 𝒢 := Set.range fun c : Fin (w + 2) → aux_sym_3063 g r M =>
    (rename (Sum.inr ∘ e.symm ∘ c) (∏ f ∈ s, f) : MvPolynomial (Fin 0 ⊕ Fin D.n) ℤ)
  have pr : AuxNs2430 (E 1 R) 𝒢 := by
    rintro _ ⟨c, rfl⟩
    refine ⟨aux_sym_2248 (b := (R + R * (w + 2)) * s.card) (fun t ρ r1 r2 => ?_) ((Nat.mul_le_mul_left _ (aux_sym_7098.trans s1)).trans ?_),
      ∑ f ∈ s, k f, fun m' hm => ?_⟩
    · rw [aeval_rename, map_prod, norm_prod, pow_mul, pow_mul, ← mul_pow, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun f hf => (p2 _ f R (2 ^ R) ((aux_sym_9858 f).1 hf).2.1.1
        (fun m => by exact_mod_cast ((aux_sym_9858 f).1 hf).2.1.2 m) _ ρ r1 fun i => r2 _).trans ?_
      have : (R : ℝ) + 1 ≤ 2 ^ R := by exact_mod_cast Nat.lt_two_pow_self
      rw [Fintype.card_fin, pow_add (2 : ℝ), pow_mul, mul_comm ((2 : ℝ) ^ R)]
      have p : (0 : ℝ) ≤ 2 ^ R := pow_nonneg zero_le_two R
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg R) zero_le_one) this _) p)
        (pow_le_pow_right₀ r1 (Nat.le_add_right _ _)) (pow_nonneg (zero_le_one.trans r1) R) (mul_nonneg (pow_nonneg p _) p)
    · rw [Fintype.card_fin]
      exact aux_le_lem_4275 h_step_33566 hw
    · obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
      rw [← IsHomogeneous.prod s (fun f => f) k hk h₀, Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
      rfl
  have eZ : ∀ a, AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a = aux_sym_7681 g r M w R := fun a => Set.ext fun T => and_congr_right fun _ => by
    refine Set.forall_mem_range.trans (forall_congr' fun c => ?_)
    rw [aeval_rename, map_prod, prod_eq_zero_iff, show Sum.elim a (D.θ T) ∘ Sum.inr ∘ e.symm ∘ c = co M T ∘ c from
      _root_.funext fun i => by simp [d2]]
    simp only [aux_sym_9858, and_assoc]
  refine ⟨aux_eq_lem_2414 e d2 _ ▸ eZ _ ▸ (A.of_mvpoly_subfield_lem_4 pr F.aux_sym_4014 Fin.elim0).aux_decl_184 subset_rfl, ?_⟩
  obtain ⟨ω, a1, a2, a3, aux_sym_6438⟩ := z g M lv r ⊥ D _ aux_sym_1480 0 (Nat.zero_le _) 𝒢 pr Fin.elim0 1 0
    ⟨⊥, {}, Fin.elim0, IntermediateField.finrank_bot.le, fun i => i.elim0, by simp [aux_sym_7288.ht]⟩
  rw [eZ, show F.aux_sym_4243 D.θ = F.aux_sym_4243 (co M) from aux_eq_lem_2414 e d2 _] at a2 a3 aux_sym_6438
  rw [aux_eq_lem_9873] at a1
  have h : ω ≤ E (700 * ((g + r) ^ 2 + 3)) R := by
    refine le_trans ?_ ((aux_sym_302 h_step_33566 (Le.pow (Le.aux_sym_373 (a := 3)) (Le.aux_decl_256 (le_refl (E (600 * ((g + r) ^ 2 + 3) + 1) R))))).trans
      (aux_le_lem_9176 (by omega) R))
    generalize E (600 * ((g + r) ^ 2 + 3) + 1) R = c at a1
    norm_num at a1
    exact_mod_cast a1
  exact ⟨a2, a3.trans h, fun W m => A.AuxNs6861.mono (of_complex_lem_849 e d2 (aux_sym_6438 W m).1) h⟩

end aux_sym_2832.aux_sym_604
