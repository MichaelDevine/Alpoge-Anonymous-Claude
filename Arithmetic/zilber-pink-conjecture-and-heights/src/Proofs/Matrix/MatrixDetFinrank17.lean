import Proofs.IntermediateField.IntermediateFieldPolyMatrix24

set_option autoImplicit false
open aux_sym_4729.AuxNs619 (aux_sym_9563 aux_sym_3759 aux_sym_3147 aux_sym_7410 aux_le_lem_1436 aux_sym_4611 aux_sym_5202)
variable {R₀ : ℕ} (B₀ : aux_sym_4729.aux_sym_6058 R₀)
include B₀

section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.Ab
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4958 aux_sym_6671.AuxNs2111.M
open aux_sym_9078 (AuxNs196 aux_sym_345 aux_sym_6975)
open E (AuxStruct297)
variable {g : ℕ} {D : AuxStruct54} {C : D.AuxNs171} {y : aux_sym_3583 D.n ℝ} {U V : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_9078.aux_sym_3628 g} {k k' : AuxStruct297}
  {O : ValuationSubring ℂ}
theorem of_det_lem_8 (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) (base : aux_sym_9078.auxDef_369) (a1 : aux_sym_9078.auxDef_7294) (aux_sym_3338 : aux_sym_9078.aux_sym_7320.auxDef_7556) (c2 : aux_sym_2859.auxDef_11752) (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_10256 : F.aux_sym_3740)
    (aux_sym_5655 : F.AuxNs5713) (t1 : auxDef_10135) {S : aux_sym_10109} (pl : auxDef_6416) (aux_sym_8463 : aux_sym_2902.auxDef_10222) (ge : aux_sym_8992 S) {D : AuxStruct54} {U₀ : aux_sym_5898 D.n} {c₀ aux_sym_2847 aux_sym_9789 aux_sym_10075 cF R₁ : ℕ}
    (aux_sym_6786 : aux_sym_4729.AuxNs619.auxDef_9656 D c₀) (re : aux_sym_4729.AuxNs619.auxDef_11944 D aux_sym_2847) (aux_sym_4847 : aux_sym_4729.AuxNs619.auxDef_6674 S D aux_sym_9789) (tor : aux_sym_4729.AuxNs619.auxDef_8302 S D U₀ aux_sym_10075) (fl : aux_sym_4729.AuxNs619.auxDef_5195 S D U₀ cF)
    (aux_sym_7835 : ∀ g ≤ aux_sym_2847, aux_sym_3759 R₁ (aux_sym_4729.AuxNs619.auxDef_4318 S D g)) (sp : ∀ g ≤ R₁, aux_sym_3759 R₀ (aux_sym_4729.AuxNs619.auxDef_12930 g)) (lc : ∀ g ≤ R₁, aux_sym_3759 R₀ (aux_sym_4729.AuxNs619.auxDef_2843 D g c₀))
    (r₀ : R₁ ≤ R₀) (_ : aux_sym_9789 ≤ R₀) (_ : aux_sym_10075 ≤ R₀) (_ : cF ≤ R₀) (_ : (aux_sym_9261 D.L ℤ).det.natAbs ≤ R₀) : aux_sym_9563 30 R₀ (aux_sym_4729.AuxNs619.auxDef_2971 S D U₀) := by
  classical
  choose! aux_sym_10311 A₀ aux_sym_7835 using aux_sym_7835
  choose! cS S₀ sp using sp
  choose! aux_sym_9065 L₀ lc using lc
  obtain ⟨E, E₀, hE⟩ : ∃ E ≤ aux_sym_4729.A 20 R₀, ∀ p ≤ aux_sym_2847, ∀ q ≤ aux_sym_10311 p, ((aux_sym_9065 q).factorial + (aux_sym_10075 + aux_sym_10075 + (1 + aux_sym_10311 p +
      (cF + 2) * aux_sym_10311 p + (q + q + 1) + 2) * cS q + (aux_sym_10311 p).factorial + ((aux_sym_9261 D.L ℤ).det.natAbs + aux_sym_9789))) * aux_sym_9065 q ≤ E :=
    ⟨_, le_rfl, fun p p₀ q q₀ => by
      have := (A₀ p p₀).trans r₀
      have := q₀.trans this
      have := S₀ q (q₀.trans (A₀ p p₀))
      have := L₀ q (q₀.trans (A₀ p p₀))
      exact (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))⟩
  refine ⟨E * 2 + (4 ^ E + 1) ^ (4 ^ E + 1), (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide)), fun y hy k η i h U V d => ?_⟩
  have ex := (aux_sym_10256 D U y d.2.1.1).1
  have aux_sym_9054 := Nat.find_spec ex
  have aux_sym_6281 := fun M => Nat.find_min' ex (m := M)
  generalize Nat.find ex = N at aux_sym_9054 aux_sym_6281
  have aux_sym_5471 : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) h.1)
  refine ⟨N, aux_sym_9054, aux_sym_5701.fin aux_sym_5471 aux_sym_9054.1 ?_⟩
  obtain ⟨g₀, aux_sym_6713, ρ₀, τ₀, i₀, -, u₀, -⟩ := re y U V d
  obtain ⟨r, r1, r2⟩ := fl y hy k η i h U V g₀ ρ₀ τ₀ d u₀.re
  obtain ⟨g, g1, ρ, τ, i', k', u, le, f, dg, hm, aux_sym_7835⟩ := aux_sym_7835 g₀ aux_sym_6713 y k U N ρ₀ τ₀ i₀ r i u₀ r1 aux_sym_9054
  obtain ⟨N', n1, aux_sym_6544⟩ := aux_sym_4847 y k η V i h d.1
  obtain ⟨p, t, _, p1, -, t0, t2, -, aux_sym_9222⟩ := tor y hy k η i h 0
  obtain ⟨p', t', _, p2, pp, h_step_32677, h_step_41731, -, h_step_37955⟩ := tor y hy k η i h p
  have := Fact.mk p1
  replace aux_sym_7835 : ∀ σ ∈ aux_sym_2949 k', ∃ u v, (S.C D).AuxNs1714 σ y y u ∧ aux_sym_9078.AuxNs1714 σ τ τ v ∧ aux_sym_9078.AuxNs1940 3 (v 3) 1 ∧ AuxNs449 U ρ u v := fun σ m => by
    obtain ⟨_, u, q, -⟩ := exists_of_subfield_complex_lem (p := p) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z q => m z (le q)
    exact ⟨u, (aux_sym_7835 σ u m q).imp fun _ h => ⟨q, h⟩⟩
  have aux_sym_7136 : ∀ k₂, k' ≤ k₂ → FiniteDimensional ℚ k₂ → Over k₂ τ := fun k₂ l f => ⟨f, fun σ m =>
    (aux_sym_7835 σ fun z q => m z (l q)).elim fun _ h => h.imp fun _ h => h.2.1⟩
  obtain ⟨-, s1, s2, aux_sym_7098⟩ := aux_sym_6786 y i.1
  have lm : V ⊔ U ≤ D.aux_decl_364 y := d.2.2.1.trans_le (le_sup_right.trans s1.ge)
  have key : ∀ l : N.primeFactors, ∃ (H : Subgroup (aux_sym_2949 k')) (k₁ : AuxStruct297), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ AuxNs200 H k₁ ∧
      ∃ (_ : Fact l.1.Prime) (P : aux_sym_360 l), ∀ k₂ b, k' ≤ k₂ → AuxNs200 H k₂ → b ≤ (Module.finrank ℚ k' * (g + g + 1) ^ N.primeFactors.card + 2) ^ cS g →
        aux_sym_5458 U ρ τ k₂ b → AuxNs882 D.L P.O (((aux_sym_9065 g).factorial * (t * t' * b * (aux_sym_10311 g₀).factorial * ((aux_sym_9261 D.L ℤ).det.natAbs * N') : ℕ)) ^ aux_sym_9065 g)
          (aux_sym_13 U) := fun l => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors l.2)
    obtain ⟨P⟩ := (pl l).1
    obtain ⟨aux_sym_8407, -, aux_sym_6691, -⟩ := ge D y k l P i U V d
    obtain ⟨t₁, e, d1, tr⟩ : ∃ t₁ : ℕ, ∃ e, t₁ ∣ t * t' ∧ AuxNs104 D.L P.O t₁ (aux_sym_13 (aux_sym_5578 y)) (aux_sym_9323 (S.C D) k y P) e := by
      by_cases c : l.1 = p
      exacts [(h_step_37955 l P (c.trans_ne pp.symm)).elim fun e h => ⟨t', e, dvd_mul_left _ _, h.1⟩,
        (aux_sym_9222 l P c).elim fun e h => ⟨t, e, dvd_mul_right _ _, h.1⟩]
    obtain ⟨H, k₁, h1, h2, h3, h4⟩ := aux_decl_367 l1 aux_sym_1247 aux_sym_8463 t1 P i le d u.re (Nat.factorial_ne_zero _) hm aux_sym_7835
      (fun N => aux_mem_lem_705 l1 aux_sym_1247 base a1 aux_sym_3338 c2 f1 (aux_sym_7136 _ le_rfl f)) (lc g (g1.trans (A₀ _ aux_sym_6713)) P.O) ⟨⟨(aux_sym_7098 V U d).1, (aux_sym_7098 V U d).2.1, aux_sym_8407,
        inf_le_left.trans (by rw [← d.2.2.1, aux_lem_30431])⟩, ⟨fun a m b q => aux_lem_24311 inf_le_right a m b (by
          rwa [s1, ← d.2.2.1, aux_lem_30431, aux_lem_30431, ← sup_assoc]), aux_lem_24311 d.2.2.2.1⟩, s2, aux_sym_6691⟩ tr n1 _
    exact ⟨H, k₁, h1, h2, h3, this, P, fun k₂ b aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 => h4 k₂ b _ aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 (((d1.mul_right _).mul_right _).mul_right _)
      (((dvd_mul_left _ _).mul_right _).mul_right _) ((dvd_mul_left _ _).mul_right _) (dvd_mul_left _ _)⟩
  choose H k₁ h1 h2 h3 h4 using key
  have := fun l => (h3 l).1
  obtain ⟨k₂, le', aux_sym_1771, aux_sym_1464⟩ := finrank_le_of_subgroup_lem f1 (k₁ := ⨆ l, k₁ l) (Subgroup.index_iInf_ne_zero h1) ⟨inferInstance, fun σ m =>
    Subgroup.mem_iInf.2 fun l => (h3 l).2 σ fun z q => m z (le_iSup k₁ l q)⟩
  replace aux_sym_1464 := aux_sym_1464.trans (Nat.mul_le_mul_left _ ((Subgroup.index_iInf_le H).trans (Finset.prod_le_pow_card _ _ _ fun l _ => h2 l)))
  rw [Finset.card_univ, Fintype.card_coe] at aux_sym_1464
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := sp g (g1.trans (A₀ _ aux_sym_6713)) k₂ τ _ (aux_sym_7136 _ le' aux_sym_1771.1) (aux_lem_27770 l1 u.re) (aux_le_lem_6702 aux_sym_10256 u ((aux_sym_5655 D U y).2 d.2.1).2.1 (le_sup_right.trans lm))
  replace aux_sym_8407 := aux_sym_8407.trans (Nat.pow_le_pow_left (Nat.add_le_add_right aux_sym_1464 2) _)
  have aux_sym_3389 := aux_sym_6691.1.1
  have d0 := (Int.natAbs_pos (a := (aux_sym_9261 D.L ℤ).det)).2 fun z => det_ne_zero_lem_7 (R := ℚ) D.mem (by rw [aux_sym_8706 ℚ, ← RingHom.map_det, z, map_zero])
  have n0 := n1.1
  have o : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ one_le_two
  have aux_sym_797 := le_mul_of_one_le_right (zero_le_two.trans aux_sym_5471) o
  have aux_sym_10151 := aux_sym_5471.trans aux_sym_797
  have aux_sym_2567 : aux_sym_5701 _ (2 ^ N.primeFactors.card) 1 := (Nat.cast_pow _ _).trans_le ((le_mul_of_one_le_left (by positivity)
    (one_le_two.trans aux_sym_5471)).trans_eq (pow_one _).symm)
  have bp : ∀ a, aux_sym_5701 _ (a ^ N.primeFactors.card) a := fun a => (one_mul a ▸ aux_sym_2567.pow a :).aux_decl_157 (by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have up : ∀ {x e : ℕ}, (x : ℝ) ≤ _ ^ e → aux_sym_5701 _ x e := fun h => h.trans (pow_le_pow_left₀ (zero_le_two.trans aux_sym_5471) aux_sym_797 _)
  refine le_trans (aux_sym_5701.aux_decl_157 (((aux_sym_5701.aux_sym_2745 aux_sym_10151 _).mul (((((up (x := p * t) ((Nat.cast_mul p t).trans_le t2)).aux_decl_157 (Nat.le_mul_of_pos_left _ p1.pos)).mul
    ((up (x := p' * t') ((Nat.cast_mul p' t').trans_le h_step_41731)).aux_decl_157 (Nat.le_mul_of_pos_left _ p2.pos))).mul (((((((up (e := 1) (by
      linarith [h.1, pow_one (Module.finrank ℚ k + η + 2)])).mul (bp _)).mul (((up r2).aux_sym_105 aux_sym_10151).pow _)).aux_decl_157 dg).mul (bp _)).aux_sym_105 aux_sym_10151).pow _ |>.aux_decl_157 aux_sym_8407)).mul
        (aux_sym_5701.aux_sym_2745 aux_sym_10151 _) |>.mul ((aux_sym_5701.aux_sym_2745 aux_sym_10151 _).mul (up aux_sym_6544)))).pow _) (aux_sym_6281 _ (aux_sym_7617 aux_sym_9054 (by positivity) fun l m => ?_)))
    (pow_le_pow_right₀ (one_le_two.trans aux_sym_10151) (hE g₀ aux_sym_6713 g g1))
  obtain ⟨_, P, q⟩ := h4 ⟨l, m⟩
  exact ⟨_, P, by
    rw [Nat.cast_pow, Nat.cast_mul]
    exact q k₂ b le' ⟨aux_sym_1771.1, fun σ s => Subgroup.mem_iInf.1 (aux_sym_1771.2 σ s) _⟩ aux_sym_8407 aux_sym_6691⟩
end aux_sym_6671.aux_sym_3199.Ab
end
end
